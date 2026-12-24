import OMAReductions.R_mo_424812_R1
import Mathlib

/-!
# Surface Poisson Density for Bounded Smooth Domains

We prove `OMA.R_mo_424812_R1.H2`: for every positive `n`, every bounded connected
smooth domain `Ω ⊆ ℂ^n`, and every interior point `z ∈ Ω`, there exists a boundary
density `d ∈ L^2(surface Ω)` with `Integrable (fun x => ‖d x‖) (surface Ω)`,
`∫ x, ‖d x‖ ∂(surface Ω) ≤ 1`, and reproducing `f z` for every function `f`
holomorphic on `Ω` and continuous on `closure Ω`.

The proof transfers `Ω` isometrically to `ℝ^(2n)` and constructs harmonic measure
`ω_z` via Perron's method with uniform exterior-sphere barriers, bounds `ω_z` by a
constant multiple of `(2n - 1)`-dimensional Hausdorff measure on `frontier Ω` using
Green's function and box integration by parts on collar cutoffs, and applies the
Radon-Nikodym theorem to obtain a bounded nonnegative density `d`.
-/

namespace OMA.MO424812H2

open MeasureTheory Filter Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal NNReal BigOperators Pointwise

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)


private lemma fin_div2_lt {n : ℕ} (j : Fin (2 * n)) : j.1 / 2 < n := by
  omega

/-- Real-linear isometric equivalence between `Space n = EuclideanSpace ℂ (Fin n)` and
`EuclideanSpace ℝ (Fin (2 * n))`, sending `z` to `(Re(z 0), Im(z 0), Re(z 1), Im(z 1), ...)`. -/
private noncomputable def toRealEquiv (n : ℕ) :
    OMA.S_mo_424812.Space n ≃ₗᵢ[ℝ] E (2 * n) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun z => WithLp.toLp 2 (fun j : Fin (2 * n) =>
        if j.1 % 2 = 0 then (z ⟨j.1 / 2, fin_div2_lt j⟩).re
        else (z ⟨j.1 / 2, fin_div2_lt j⟩).im)
      invFun := fun x => WithLp.toLp 2 (fun k : Fin n =>
        ⟨x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩⟩)
      map_add' := fun z w => by
        ext j
        by_cases hj : j.1 % 2 = 0 <;> simp [hj]
      map_smul' := fun c z => by
        ext j
        by_cases hj : j.1 % 2 = 0 <;> simp [hj]
      left_inv := fun z => by
        ext k
        apply Complex.ext
        · simp [Nat.mul_mod_right, Nat.mul_div_right _ (by decide : 0 < 2)]
        · have h2 : (2 * k.1 + 1) / 2 = k.1 := by omega
          simp [h2]
      right_inv := fun x => by
        ext j
        by_cases hj : j.1 % 2 = 0
        · have h2 : 2 * (j.1 / 2) = j.1 := by omega
          simp only [hj, ↓reduceIte]
          exact congrArg (WithLp.ofLp x) (Fin.ext h2)
        · have h2 : 2 * (j.1 / 2) + 1 = j.1 := by omega
          simp only [hj, ↓reduceIte]
          exact congrArg (WithLp.ofLp x) (Fin.ext h2) }
    (fun z => by
      have hsq : ‖WithLp.toLp 2 (fun j : Fin (2 * n) =>
          if j.1 % 2 = 0 then (z ⟨j.1 / 2, fin_div2_lt j⟩).re
          else (z ⟨j.1 / 2, fin_div2_lt j⟩).im)‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hsum : ∑ j : Fin (2 * n),
            (if j.1 % 2 = 0 then (z ⟨j.1 / 2, fin_div2_lt j⟩).re
             else (z ⟨j.1 / 2, fin_div2_lt j⟩).im) ^ 2 =
            ∑ k : Fin n, ((z k).re ^ 2 + (z k).im ^ 2) := by
          let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
            { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
              invFun := fun j => (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
              left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ => by
                ext <;> dsimp <;> omega
              right_inv := fun ⟨j, hj⟩ => by
                ext; dsimp; omega }
          rw [← e.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Fin.sum_univ_two]
          have h0 : (2 * k.1 + 0) % 2 = 0 := by omega
          have h0d : (2 * k.1 + 0) / 2 = k.1 := by omega
          have h1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
          have h1d : (2 * k.1 + 1) / 2 = k.1 := by omega
          simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, h0, h1, ↓reduceIte]
          have hf0 : (⟨(2 * k.1 + 0) / 2, fin_div2_lt ⟨2 * k.1 + 0, by omega⟩⟩ : Fin n) = k :=
            Fin.ext h0d
          have hf1 : (⟨(2 * k.1 + 1) / 2, fin_div2_lt ⟨2 * k.1 + 1, by omega⟩⟩ : Fin n) = k :=
            Fin.ext h1d
          rw [hf0, hf1]
        have hreal : ∀ x : ℝ, ‖x‖ ^ 2 = x ^ 2 := fun x => by rw [Real.norm_eq_abs, sq_abs]
        simp_rw [hreal]
        rw [hsum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hnorm : ‖WithLp.toLp 2 (fun j : Fin (2 * n) =>
          if j.1 % 2 = 0 then (z ⟨j.1 / 2, fin_div2_lt j⟩).re
          else (z ⟨j.1 / 2, fin_div2_lt j⟩).im)‖ = ‖z‖ := by
        nlinarith [norm_nonneg z, norm_nonneg (WithLp.toLp 2 (fun j : Fin (2 * n) =>
          if j.1 % 2 = 0 then (z ⟨j.1 / 2, fin_div2_lt j⟩).re
          else (z ⟨j.1 / 2, fin_div2_lt j⟩).im))]
      exact hnorm.le)
    (fun x => by
      have hsq : ‖(WithLp.toLp 2 (fun k : Fin n =>
          (⟨x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩⟩ : ℂ)) : OMA.S_mo_424812.Space n)‖ ^ 2 =
          ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
          { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
            invFun := fun j => (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
            left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ => by ext <;> dsimp <;> omega
            right_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega }
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
        simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Nat.add_zero, Real.norm_eq_abs,
          sq_abs]
        ring
      have hnorm : ‖(WithLp.toLp 2 (fun k : Fin n =>
          (⟨x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩⟩ : ℂ)) : OMA.S_mo_424812.Space n)‖ =
          ‖x‖ := by
        nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (fun k : Fin n =>
          (⟨x ⟨2 * k.1, by omega⟩, x ⟨2 * k.1 + 1, by omega⟩⟩ : ℂ)) : OMA.S_mo_424812.Space n)]
      exact hnorm.le)

/-- Standard `i`-th coordinate basis vector in `E N`. -/
private noncomputable def stdBasis {N : ℕ} (i : Fin N) : E N :=
  EuclideanSpace.single i (1 : ℝ)

private lemma norm_stdBasis {N : ℕ} (i : Fin N) : ‖stdBasis i‖ = 1 := by
  simp [stdBasis]

private lemma inner_stdBasis_right {N : ℕ} (x : E N) (i : Fin N) :
    inner ℝ x (stdBasis i) = x i := by
  simp [stdBasis, EuclideanSpace.inner_single_right]

private lemma inner_stdBasis_left {N : ℕ} (x : E N) (i : Fin N) :
    inner ℝ (stdBasis i) x = x i := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

/-- Coordinate directional derivative along `stdBasis i`. -/
private noncomputable def pderiv {N : ℕ} (i : Fin N) (u : E N → ℝ) (x : E N) : ℝ :=
  deriv (fun t : ℝ => u (x + t • stdBasis i)) 0

/-- Euclidean Laplacian `∑ i, ∂_i^2 u`. -/
private noncomputable def laplacian {N : ℕ} (u : E N → ℝ) (x : E N) : ℝ :=
  ∑ i : Fin N, pderiv i (pderiv i u) x

private lemma hasDerivAt_coordLine {N : ℕ} {u : E N → ℝ} {u' : E N →L[ℝ] ℝ} {x : E N}
    (hu : HasFDerivAt u u' x) (i : Fin N) :
    HasDerivAt (fun t : ℝ => u (x + t • stdBasis i)) (u' (stdBasis i)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • stdBasis i) (stdBasis i) (0 : ℝ) := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (stdBasis i)
    simpa only [id_eq, one_smul] using h1.const_add x
  have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
  exact (h0.symm ▸ hu).comp_hasDerivAt (0 : ℝ) hline

private lemma pderiv_eq_fderiv {N : ℕ} {u : E N → ℝ} {x : E N}
    (hu : DifferentiableAt ℝ u x) (i : Fin N) :
    pderiv i u x = fderiv ℝ u x (stdBasis i) :=
  (hasDerivAt_coordLine hu.hasFDerivAt i).deriv

private lemma hasDerivAt_along_coord {N : ℕ} {u : E N → ℝ} {x : E N} (i : Fin N) (t : ℝ)
    (hu : DifferentiableAt ℝ u (x + t • stdBasis i)) :
    HasDerivAt (fun s : ℝ => u (x + s • stdBasis i)) (pderiv i u (x + t • stdBasis i)) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • stdBasis i) (stdBasis i) t := by
    have h1 := (hasDerivAt_id t).smul_const (stdBasis i)
    simpa using h1.const_add x
  have hcomp := hu.hasFDerivAt.comp_hasDerivAt t hline
  rwa [pderiv_eq_fderiv hu i]

private lemma contDiffOn_pderiv {N : ℕ} {U : Set (E N)} (hU : IsOpen U) {u : E N → ℝ} {k : ℕ}
    (hu : ContDiffOn ℝ (k + 1) u U) (i : Fin N) :
    ContDiffOn ℝ k (pderiv i u) U := by
  have hfd : ContDiffOn ℝ k (fderiv ℝ u) U :=
    hu.fderiv_of_isOpen hU (by norm_cast)
  have hev : ContDiffOn ℝ k (fun x => fderiv ℝ u x (stdBasis i)) U :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).contDiff.comp_contDiffOn hfd
  refine hev.congr fun x hx => ?_
  have hdiff : DifferentiableAt ℝ u x :=
    (hu.differentiableOn (by positivity : ((k : WithTop ℕ∞) + 1) ≠ 0)).differentiableAt
      (hU.mem_nhds hx)
  exact pderiv_eq_fderiv hdiff i

private lemma continuousOn_laplacian {N : ℕ} {U : Set (E N)} (hU : IsOpen U) {u : E N → ℝ}
    (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (laplacian u) U := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have h1 : ContDiffOn ℝ 1 (pderiv i u) U := contDiffOn_pderiv hU hu i
  have h2 : ContDiffOn ℝ 0 (pderiv i (pderiv i u)) U := contDiffOn_pderiv hU h1 i
  exact h2.continuousOn

private lemma pderiv_add {N : ℕ} {u v : E N → ℝ} {x : E N}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin N) :
    pderiv i (fun y => u y + v y) x = pderiv i u x + pderiv i v x := by
  have h1 := hasDerivAt_coordLine hu.hasFDerivAt i
  have h2 := hasDerivAt_coordLine hv.hasFDerivAt i
  have h3 : HasDerivAt (fun t : ℝ => u (x + t • stdBasis i) + v (x + t • stdBasis i))
      (fderiv ℝ u x (stdBasis i) + fderiv ℝ v x (stdBasis i)) 0 := h1.add h2
  rw [pderiv, h3.deriv, pderiv_eq_fderiv hu i, pderiv_eq_fderiv hv i]

private lemma pderiv_mul {N : ℕ} {u v : E N → ℝ} {x : E N}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin N) :
    pderiv i (fun y => u y * v y) x = pderiv i u x * v x + u x * pderiv i v x := by
  have h1 := hasDerivAt_coordLine hu.hasFDerivAt i
  have h2 := hasDerivAt_coordLine hv.hasFDerivAt i
  have h3 : HasDerivAt (fun t : ℝ => u (x + t • stdBasis i) * v (x + t • stdBasis i))
      (fderiv ℝ u x (stdBasis i) * v (x + (0 : ℝ) • stdBasis i) +
        u (x + (0 : ℝ) • stdBasis i) * fderiv ℝ v x (stdBasis i)) 0 := h1.mul h2
  rw [pderiv, h3.deriv, zero_smul, add_zero, pderiv_eq_fderiv hu i, pderiv_eq_fderiv hv i]

/-- Product rule for the Laplacian on an open set. -/
private lemma laplacian_mul {N : ℕ} {U : Set (E N)} (hU : IsOpen U) {u v : E N → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) {x : E N} (hx : x ∈ U) :
    laplacian (fun y => u y * v y) x =
      laplacian u x * v x + 2 * (∑ i : Fin N, pderiv i u x * pderiv i v x) + u x * laplacian v x := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v U := hv.of_le (by norm_num)
  have hpu : ∀ i, ContDiffOn ℝ 1 (pderiv i u) U := fun i => contDiffOn_pderiv hU hu i
  have hpv : ∀ i, ContDiffOn ℝ 1 (pderiv i v) U := fun i => contDiffOn_pderiv hU hv i
  have hterm : ∀ i : Fin N,
      pderiv i (pderiv i (fun y => u y * v y)) x =
        pderiv i (pderiv i u) x * v x + 2 * (pderiv i u x * pderiv i v x) +
          u x * pderiv i (pderiv i v) x := by
    intro i
    have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
    have hcongr : pderiv i (fun y => u y * v y) =ᶠ[𝓝 x]
        fun y => pderiv i u y * v y + u y * pderiv i v y := by
      filter_upwards [hmem] with y hy
      exact pderiv_mul ((hu1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy))
        ((hv1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)) i
    have heq : pderiv i (pderiv i (fun y => u y * v y)) x =
        pderiv i (fun y => pderiv i u y * v y + u y * pderiv i v y) x := by
      unfold pderiv
      apply Filter.EventuallyEq.deriv_eq
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      exact hline.continuousAt.eventually (h0.symm ▸ hcongr)
    rw [heq]
    have hdu : DifferentiableAt ℝ u x := (hu1.differentiableOn one_ne_zero).differentiableAt hmem
    have hdv : DifferentiableAt ℝ v x := (hv1.differentiableOn one_ne_zero).differentiableAt hmem
    have hdpu : DifferentiableAt ℝ (pderiv i u) x := ((hpu i).differentiableOn one_ne_zero).differentiableAt hmem
    have hdpv : DifferentiableAt ℝ (pderiv i v) x := ((hpv i).differentiableOn one_ne_zero).differentiableAt hmem
    have hd1 : DifferentiableAt ℝ (fun y => pderiv i u y * v y) x := hdpu.mul hdv
    have hd2 : DifferentiableAt ℝ (fun y => u y * pderiv i v y) x := hdu.mul hdpv
    rw [pderiv_add hd1 hd2, pderiv_mul hdpu hdv, pderiv_mul hdu hdpv]
    ring
  simp only [laplacian, hterm, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

/-- Integral of a coordinate directional derivative of a compactly supported `C^1` function vanishes. -/
private lemma integral_pderiv_eq_zero {N : ℕ} {f : E N → ℝ}
    (hf : ContDiff ℝ 1 f) (hcomp : HasCompactSupport f) (i : Fin N) :
    ∫ x : E N, pderiv i f x = 0 := by
  classical
  have hpf_cont : Continuous (pderiv i f) := by
    have h1 : ContDiffOn ℝ 0 (pderiv i f) Set.univ :=
      contDiffOn_pderiv isOpen_univ hf.contDiffOn i
    exact continuousOn_univ.mp h1.continuousOn
  have hpf_supp : HasCompactSupport (pderiv i f) := by
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => ?_
    by_contra hnot
    have hmem : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hnot
    have hzero : pderiv i f x = 0 := by
      unfold pderiv
      have hev : (fun t : ℝ => f (x + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
        have hcont : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
        have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
        filter_upwards [hcont.continuousAt.eventually (h0.symm ▸ hmem)] with t ht
        exact image_eq_zero_of_notMem_tsupport ht
      rw [hev.deriv_eq, deriv_const]
    exact hx hzero
  have hpf_int : Integrable (pderiv i f) volume :=
    hpf_cont.integrable_of_hasCompactSupport hpf_supp
  let eLp : (Fin N → ℝ) ≃ᵐ E N := MeasurableEquiv.toLp 2 (Fin N → ℝ)
  have hmpLp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_toLp (Fin N)
  rw [← hmpLp.integral_comp' (g := pderiv i f)]
  let p : Fin N → Prop := fun j => j = i
  let eSplit : (Fin N → ℝ) ≃ᵐ (({j : Fin N // p j} → ℝ) × ({j : Fin N // ¬ p j} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p
  let _ : Unique {j : Fin N // p j} :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨j, hj⟩ => Subtype.ext hj }
  let eUniq : ({j : Fin N // p j} → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique _ ℝ
  let eFull : (Fin N → ℝ) ≃ᵐ (ℝ × ({j : Fin N // ¬ p j} → ℝ)) :=
    eSplit.trans (eUniq.prodCongr (MeasurableEquiv.refl _))
  have hmpSplit : MeasurePreserving eSplit volume (volume.prod volume) := by
    have h := measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin N => ℝ)
      (fun _ : Fin N => (volume : Measure ℝ)) p
    rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi, MeasureTheory.volume_pi]
    convert h <;> rfl
  have hmpFull : MeasurePreserving eFull volume (volume.prod volume) :=
    ((volume_preserving_funUnique {j : Fin N // p j} ℝ).prod (MeasurePreserving.id volume)).comp
      hmpSplit
  have hcomp_int : Integrable (fun y : Fin N → ℝ => pderiv i f (eLp y)) volume :=
    (hmpLp.integrable_comp_emb eLp.measurableEmbedding).mpr hpf_int
  rw [← hmpFull.symm.integral_comp' (g := fun y => pderiv i f (eLp y))]
  have hprod_int : Integrable (fun z : ℝ × ({j : Fin N // ¬ p j} → ℝ) =>
      pderiv i f (eLp (eFull.symm z))) (volume.prod volume) :=
    (hmpFull.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr hcomp_int
  rw [MeasureTheory.integral_prod_symm _ hprod_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun rest => ?_)
  let base : E N := eLp (eFull.symm (0, rest))
  have hline_eq : ∀ t : ℝ, eLp (eFull.symm (t, rest)) = base + t • stdBasis i := by
    intro t
    ext j
    change (eSplit.symm (eUniq.symm t, rest)) j =
      (eSplit.symm (eUniq.symm 0, rest)) j + t * (stdBasis i) j
    by_cases hj : j = i
    · subst hj
      simp [eSplit, eUniq, p, stdBasis,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    · simp [eSplit, eUniq, p, hj, stdBasis,
        MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
  have hcompact_t : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, M ≤ |t| → f (base + t • stdBasis i) = 0 := by
    obtain ⟨R, hR⟩ := hcomp.isBounded.subset_ball (0 : E N)
    refine ⟨max R 0 + ‖base‖ + 1, by positivity, fun t ht => ?_⟩
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hR hmem
    rw [mem_ball_zero_iff] at h1
    have h2 : ‖t • stdBasis i‖ ≤ ‖base + t • stdBasis i‖ + ‖base‖ := by
      have := norm_sub_le (base + t • stdBasis i) base
      simpa using this
    rw [norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs] at h2
    linarith [le_max_left R 0]
  obtain ⟨M, hM, hzeroM⟩ := hcompact_t
  have hzero_deriv : ∀ t : ℝ, M < |t| → pderiv i f (base + t • stdBasis i) = 0 := by
    intro t ht
    have hnhds : Set.Ioo (t - (|t| - M)) (t + (|t| - M)) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hev : (fun s : ℝ => f (base + s • stdBasis i)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hnhds] with s hs
      apply hzeroM s
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at ht hs
        rw [abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.1]
      · rw [abs_of_neg ht0] at ht hs
        rw [abs_of_neg (by linarith [hs.2])]
        linarith [hs.2]
    have hder := hasDerivAt_along_coord (x := base) i t (hf.differentiable one_ne_zero _)
    have h0 := hev.deriv_eq
    rw [hder.deriv, deriv_const] at h0
    exact h0
  simp_rw [hline_eq]
  have hsupp_Icc : Function.support (fun t : ℝ => pderiv i f (base + t • stdBasis i)) ⊆
      Set.Icc (-M) M := by
    intro t ht
    by_contra hnot
    have hgt : M < |t| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact ht (hzero_deriv t hgt)
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Set.Icc (-M) M) (fun t ht => by
        by_contra hne; exact ht (hsupp_Icc hne))]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcont_line : Continuous (fun t : ℝ => pderiv i f (base + t • stdBasis i)) :=
    hpf_cont.comp (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => f (base + t • stdBasis i))
      (fun t _ => hasDerivAt_along_coord i t (hf.differentiable one_ne_zero _))
      (hcont_line.intervalIntegrable _ _)]
  rw [hzeroM M (by rw [abs_of_pos hM]), hzeroM (-M) (by rw [abs_neg, abs_of_pos hM])]
  simp

/-- First-order integration by parts along a single coordinate for `C^1` functions when `v` has
compact support inside `U`. -/
private lemma box_ibp_pderiv {N : ℕ} {U : Set (E N)} (hU : IsOpen U) {u v : E N → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hv : ContDiff ℝ 1 v)
    (hcomp : HasCompactSupport v) (hsupp : tsupport v ⊆ U) (i : Fin N) :
    ∫ x : E N, pderiv i u x * v x = - ∫ x : E N, u x * pderiv i v x := by
  let w : E N → ℝ := fun x => u x * v x
  have hw_contDiff : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport v
    · have hxU : x ∈ U := hsupp hx
      exact (hu.contDiffAt (hU.mem_nhds hxU)).mul (hv.contDiffAt)
    · have hmem : (tsupport v)ᶜ ∈ 𝓝 x := (isClosed_tsupport v).isOpen_compl.mem_nhds hx
      have hev : w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with y hy
        simp [w, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_comp : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => by
      by_contra hnot
      exact hx (by simp [w, image_eq_zero_of_notMem_tsupport hnot])
  have hzero := integral_pderiv_eq_zero hw_contDiff hw_comp i
  have hsplit : ∀ x : E N, pderiv i w x = pderiv i u x * v x + u x * pderiv i v x := by
    intro x
    by_cases hx : x ∈ tsupport v
    · have hxU : x ∈ U := hsupp hx
      have hdu : DifferentiableAt ℝ u x :=
        (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
      exact pderiv_mul hdu (hv.differentiable one_ne_zero x) i
    · have hmem : (tsupport v)ᶜ ∈ 𝓝 x := (isClosed_tsupport v).isOpen_compl.mem_nhds hx
      have hvx : v x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      have hpvx : pderiv i v x = 0 := by
        unfold pderiv
        have hev : (fun t : ℝ => v (x + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [hline.continuousAt.eventually (h0.symm ▸ hmem)] with t ht
          exact image_eq_zero_of_notMem_tsupport ht
        rw [hev.deriv_eq, deriv_const]
      have hpw : pderiv i w x = 0 := by
        unfold pderiv
        have hev : (fun t : ℝ => w (x + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [hline.continuousAt.eventually (h0.symm ▸ hmem)] with t ht
          simp [w, image_eq_zero_of_notMem_tsupport ht]
        rw [hev.deriv_eq, deriv_const]
      rw [hpw, hvx, hpvx]; ring
  have hcont1 : Continuous (fun x => pderiv i u x * v x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport v
    · have h1 : ContDiffOn ℝ 0 (pderiv i u) U := contDiffOn_pderiv hU hu i
      exact (h1.continuousOn.continuousAt (hU.mem_nhds (hsupp hx))).mul hv.continuous.continuousAt
    · have hmem : (tsupport v)ᶜ ∈ 𝓝 x := (isClosed_tsupport v).isOpen_compl.mem_nhds hx
      have hev : (fun y => pderiv i u y * v y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact continuousAt_const.congr hev.symm
  have hsupp1 : HasCompactSupport (fun x => pderiv i u x * v x) :=
    HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => by
      by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
  have hcont2 : Continuous (fun x => u x * pderiv i v x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport v
    · have h1 : ContDiffOn ℝ 0 (pderiv i v) Set.univ :=
        contDiffOn_pderiv isOpen_univ hv.contDiffOn i
      exact (hu.continuousOn.continuousAt (hU.mem_nhds (hsupp hx))).mul
        (h1.continuousOn.continuousAt Filter.univ_mem)
    · have hmem : (tsupport v)ᶜ ∈ 𝓝 x := (isClosed_tsupport v).isOpen_compl.mem_nhds hx
      have hev : (fun y => u y * pderiv i v y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with y hy
        have hline : Continuous (fun t : ℝ => y + t • stdBasis i) := by fun_prop
        have h0 : y + (0 : ℝ) • stdBasis i = y := by simp
        have hpvy : pderiv i v y = 0 := by
          unfold pderiv
          have hev' : (fun t : ℝ => v (y + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
            filter_upwards [hline.continuousAt.eventually (h0.symm ▸
              (isClosed_tsupport v).isOpen_compl.mem_nhds hy)] with t ht
            exact image_eq_zero_of_notMem_tsupport ht
          rw [hev'.deriv_eq, deriv_const]
        simp [hpvy]
      exact continuousAt_const.congr hev.symm
  have hsupp2 : HasCompactSupport (fun x => u x * pderiv i v x) :=
    HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => by
      by_contra hnot
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      have hpvx : pderiv i v x = 0 := by
        unfold pderiv
        have hev' : (fun t : ℝ => v (x + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [hline.continuousAt.eventually (h0.symm ▸
            (isClosed_tsupport v).isOpen_compl.mem_nhds hnot)] with t ht
          exact image_eq_zero_of_notMem_tsupport ht
        rw [hev'.deriv_eq, deriv_const]
      exact hx (by simp [hpvx])
  have hint1 : Integrable (fun x => pderiv i u x * v x) volume :=
    hcont1.integrable_of_hasCompactSupport hsupp1
  have hint2 : Integrable (fun x => u x * pderiv i v x) volume :=
    hcont2.integrable_of_hasCompactSupport hsupp2
  have hsum : ∫ x : E N, pderiv i w x =
      (∫ x : E N, pderiv i u x * v x) + ∫ x : E N, u x * pderiv i v x := by
    simp_rw [hsplit]
    exact MeasureTheory.integral_add hint1 hint2
  linarith

/-- Green's second identity on `E N` when `v` is `C^2` with compact support inside open `U`. -/
private lemma box_ibp_laplacian {N : ℕ} {U : Set (E N)} (hU : IsOpen U) {u v : E N → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiff ℝ 2 v)
    (hcomp : HasCompactSupport v) (hsupp : tsupport v ⊆ U) :
    ∫ x : E N, laplacian u x * v x = ∫ x : E N, u x * laplacian v x := by
  have hterm : ∀ i : Fin N,
      ∫ x : E N, pderiv i (pderiv i u) x * v x = ∫ x : E N, u x * pderiv i (pderiv i v) x := by
    intro i
    have hpu : ContDiffOn ℝ 1 (pderiv i u) U := contDiffOn_pderiv hU hu i
    have hpv : ContDiff ℝ 1 (pderiv i v) := by
      have h1 : ContDiffOn ℝ 1 (pderiv i v) Set.univ :=
        contDiffOn_pderiv isOpen_univ hv.contDiffOn i
      exact contDiffOn_univ.mp h1
    have hpv_supp_sub : tsupport (pderiv i v) ⊆ tsupport v := by
      refine closure_minimal ?_ (isClosed_tsupport v)
      intro x hx
      by_contra hnot
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      have hpvx : pderiv i v x = 0 := by
        unfold pderiv
        have hev' : (fun t : ℝ => v (x + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [hline.continuousAt.eventually (h0.symm ▸
            (isClosed_tsupport v).isOpen_compl.mem_nhds hnot)] with t ht
          exact image_eq_zero_of_notMem_tsupport ht
        rw [hev'.deriv_eq, deriv_const]
      exact hx hpvx
    have hpv_comp : HasCompactSupport (pderiv i v) :=
      HasCompactSupport.of_support_subset_isCompact hcomp (subset_closure.trans hpv_supp_sub)
    have h1 := box_ibp_pderiv hU hpu (hv.of_le (by norm_num)) hcomp hsupp i
    have h2 := box_ibp_pderiv hU (hu.of_le (by norm_num)) hpv hpv_comp
      (hpv_supp_sub.trans hsupp) i
    rw [h1, h2, neg_neg]
  have hintL : ∀ i : Fin N, Integrable (fun x => pderiv i (pderiv i u) x * v x) volume := by
    intro i
    have hcont : Continuous (fun x => pderiv i (pderiv i u) x * v x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport v
      · have h1 := contDiffOn_pderiv hU (contDiffOn_pderiv hU hu i) i
        exact (h1.continuousOn.continuousAt (hU.mem_nhds (hsupp hx))).mul
          hv.continuous.continuousAt
      · have hmem : (tsupport v)ᶜ ∈ 𝓝 x := (isClosed_tsupport v).isOpen_compl.mem_nhds hx
        have hev : (fun y => pderiv i (pderiv i u) y * v y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hmem] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hintR : ∀ i : Fin N, Integrable (fun x => u x * pderiv i (pderiv i v) x) volume := by
    intro i
    have h2v : Continuous (pderiv i (pderiv i v)) :=
      continuousOn_univ.mp
        (contDiffOn_pderiv isOpen_univ (contDiffOn_pderiv isOpen_univ hv.contDiffOn i) i).continuousOn
    have hsupp2 : tsupport (pderiv i (pderiv i v)) ⊆ tsupport v := by
      refine closure_minimal ?_ (isClosed_tsupport v)
      intro x hx
      by_contra hnot
      have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      have hpv_eq : pderiv i v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hnot] with y hy
        have hliney : Continuous (fun t : ℝ => y + t • stdBasis i) := by fun_prop
        have h0y : y + (0 : ℝ) • stdBasis i = y := by simp
        unfold pderiv
        have hev : (fun t : ℝ => v (y + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
          filter_upwards [hliney.continuousAt.eventually (h0y.symm ▸ hopen.mem_nhds hy)] with t ht
          exact image_eq_zero_of_notMem_tsupport ht
        rw [hev.deriv_eq, deriv_const]
      have hpp : pderiv i (pderiv i v) x = 0 := by
        change deriv (fun t : ℝ => pderiv i v (x + t • stdBasis i)) 0 = 0
        have hev : (fun t : ℝ => pderiv i v (x + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
          have h1 := hline.continuousAt.eventually (h0.symm ▸ hpv_eq)
          filter_upwards [h1] with t ht
          exact ht
        rw [hev.deriv_eq, deriv_const]
      exact hx hpp
    have hcont : Continuous (fun x => u x * pderiv i (pderiv i v) x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ tsupport v
      · exact (hu.continuousOn.continuousAt (hU.mem_nhds (hsupp hx))).mul h2v.continuousAt
      · have hmem : (tsupport v)ᶜ ∈ 𝓝 x := (isClosed_tsupport v).isOpen_compl.mem_nhds hx
        have hev : (fun y => u y * pderiv i (pderiv i v) y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hmem] with y hy
          have : pderiv i (pderiv i v) y = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hm => hy (hsupp2 hm))
          simp [this]
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => by
        by_contra hnot
        have : pderiv i (pderiv i v) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hnot (hsupp2 hm))
        exact hx (by simp [this]))
  simp_rw [laplacian, Finset.sum_mul, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => hintL i,
      MeasureTheory.integral_finsetSum _ fun i _ => hintR i]
  exact Finset.sum_congr rfl fun i _ => hterm i

/-- Normalized rotation-invariant probability measure on the unit sphere of `E N`. -/
private noncomputable def sphereProb (N : ℕ) : Measure (sphere (0 : E N) 1) :=
  ((volume : Measure (E N)).toSphere Set.univ)⁻¹ • (volume : Measure (E N)).toSphere

private lemma sphereProb_isProbabilityMeasure {N : ℕ} [NeZero N] :
    IsProbabilityMeasure (sphereProb N) := by
  constructor
  have _ : Nontrivial (E N) := by
    refine ⟨⟨stdBasis ⟨0, NeZero.pos N⟩, 0, ?_⟩⟩
    intro h
    have := congrArg norm h
    simp [norm_stdBasis] at this
  have hne0 : (volume : Measure (E N)).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hdim : Module.finrank ℝ (E N) ≠ 0 := by simp [NeZero.ne N]
    have hball : (volume : Measure (E N)) (ball 0 1) ≠ 0 :=
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)).ne'
    exact mul_ne_zero (by exact_mod_cast hdim) hball
  have hnetop : (volume : Measure (E N)).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  rw [sphereProb, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hnetop]

/-- Any linear isometry of `E N` preserves the normalized spherical probability measure. -/
private lemma sphereProb_measurePreserving_isometry {N : ℕ} [NeZero N]
    (O : E N ≃ₗᵢ[ℝ] E N) :
    MeasurePreserving
      (fun w : sphere (0 : E N) 1 => (⟨O w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩ :
        sphere (0 : E N) 1))
      (sphereProb N) (sphereProb N) := by
  have _ : Nontrivial (E N) := by
    refine ⟨⟨stdBasis ⟨0, NeZero.pos N⟩, 0, ?_⟩⟩
    intro h
    have := congrArg norm h
    simp [norm_stdBasis] at this
  let f : sphere (0 : E N) 1 ≃ₜ sphere (0 : E N) 1 :=
    { toFun := fun w => ⟨O w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩
      invFun := fun w => ⟨O.symm w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩
      left_inv := fun w => Subtype.ext (O.symm_apply_apply w.1)
      right_inv := fun w => Subtype.ext (O.apply_symm_apply w.1)
      continuous_toFun := Continuous.subtype_mk (O.continuous.comp continuous_subtype_val)
        (fun w => by simp [mem_sphere_zero_iff_norm.mp w.2])
      continuous_invFun := Continuous.subtype_mk (O.symm.continuous.comp continuous_subtype_val)
        (fun w => by simp [mem_sphere_zero_iff_norm.mp w.2]) }
  have hO_vol : MeasurePreserving O (volume : Measure (E N)) volume :=
    O.measurePreserving
  have htoSphere : MeasurePreserving f (volume : Measure (E N)).toSphere
      (volume : Measure (E N)).toSphere := by
    refine ⟨f.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply f.continuous.measurable hs,
        Measure.toSphere_apply' (volume : Measure (E N)) hs,
        Measure.toSphere_apply' (volume : Measure (E N)) (f.continuous.measurable hs)]
    congr 1
    have himg : O ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E N) 1 → E N) '' s)) =
        Set.Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E N) 1 → E N) '' (f ⁻¹' s)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
      constructor
      · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hEq⟩
        refine ⟨r, hr, O.symm w.1, ⟨⟨O.symm w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩, ?_, rfl⟩, ?_⟩
        · simpa [f, O.apply_symm_apply] using hw
        · apply O.injective
          rw [map_smul, O.apply_symm_apply, hEq]
      · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨r, hr, O w.1, ⟨⟨O w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩, hw, rfl⟩,
          (map_smul O r w.1).symm⟩
    rw [← himg]
    exact hO_vol.measure_preimage_emb O.toHomeomorph.measurableEmbedding
      (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : sphere (0 : E N) 1 → E N) '' s))
  exact htoSphere.smul_measure (((volume : Measure (E N)).toSphere Set.univ)⁻¹)


/-- `‖x - c‖^2` expressed as sum of coordinate squares. -/
private lemma norm_sub_sq_eq_sum {N : ℕ} (x c : E N) :
    ‖x - c‖ ^ 2 = ∑ j : Fin N, (x j - c j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Partial derivative of `x ↦ ‖x - c‖^2` along coordinate `i`. -/
private lemma hasDerivAt_norm_sub_sq_coord {N : ℕ} (x c : E N) (i : Fin N) :
    HasDerivAt (fun t : ℝ => ‖(x + t • stdBasis i) - c‖ ^ 2) (2 * (x i - c i)) 0 := by
  have heq : (fun t : ℝ => ‖(x + t • stdBasis i) - c‖ ^ 2) =
      fun t : ℝ => ‖x - c‖ ^ 2 + 2 * (x i - c i) * t + t ^ 2 := by
    funext t
    rw [norm_sub_sq_eq_sum, norm_sub_sq_eq_sum]
    have hsplit : ∀ j : Fin N, ((x + t • stdBasis i) j - c j) ^ 2 =
        (x j - c j) ^ 2 + (if j = i then 2 * (x i - c i) * t + t ^ 2 else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp [stdBasis]
        ring
      · simp [stdBasis, hj]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => ‖x - c‖ ^ 2 + 2 * (x i - c i) * t + t ^ 2)
      (0 + 2 * (x i - c i) * 1 + (2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
    ((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).const_mul _)).add
      (hasDerivAt_pow 2 (0 : ℝ))
  convert h1 using 1
  ring

/-- Laplacian of a radial function `u(x) = φ(‖x - c‖^2)` where `φ` is `C^2` near `‖x - c‖^2`. -/
private lemma laplacian_comp_norm_sq {N : ℕ} {φ : ℝ → ℝ} {c x : E N}
    (hφ : ContDiffAt ℝ 2 φ (‖x - c‖ ^ 2)) :
    laplacian (fun y => φ (‖y - c‖ ^ 2)) x =
      2 * (N : ℝ) * deriv φ (‖x - c‖ ^ 2) +
        4 * ‖x - c‖ ^ 2 * deriv (deriv φ) (‖x - c‖ ^ 2) := by
  have hsq_cont : Continuous (fun y : E N => ‖y - c‖ ^ 2) := by fun_prop
  have hopen : ∃ U : Set ℝ, IsOpen U ∧ ‖x - c‖ ^ 2 ∈ U ∧ ContDiffOn ℝ 2 φ U := by
    obtain ⟨U, hU_nhds, hU_cd⟩ := hφ.contDiffOn (m := 2) (by norm_num) (by simp)
    obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact ⟨V, hVopen, hxV, hU_cd.mono hVU⟩
  obtain ⟨U, hUopen, hxU, hφU⟩ := hopen
  have hφ1 : ContDiffOn ℝ 1 φ U := hφU.of_le (by norm_num)
  have hφ' : ContDiffOn ℝ 1 (deriv φ) U := by
    have h := hφU.deriv_of_isOpen hUopen (m := 1) (by norm_num)
    simpa using h
  have hp1 : ∀ (i : Fin N) (y : E N), ‖y - c‖ ^ 2 ∈ U →
      pderiv i (fun z => φ (‖z - c‖ ^ 2)) y = 2 * (y i - c i) * deriv φ (‖y - c‖ ^ 2) := by
    intro i y hy
    have hdy : HasDerivAt φ (deriv φ (‖y - c‖ ^ 2)) (‖y - c‖ ^ 2) :=
      ((hφ1.differentiableOn one_ne_zero).differentiableAt (hUopen.mem_nhds hy)).hasDerivAt
    have h0 : ‖(y + (0 : ℝ) • stdBasis i) - c‖ ^ 2 = ‖y - c‖ ^ 2 := by simp
    have hcomp : HasDerivAt (fun t : ℝ => φ (‖(y + t • stdBasis i) - c‖ ^ 2))
        (deriv φ (‖y - c‖ ^ 2) * (2 * (y i - c i))) 0 :=
      HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hdy) (hasDerivAt_norm_sub_sq_coord y c i)
    rw [pderiv, hcomp.deriv]
    ring
  have hp2 : ∀ i : Fin N,
      pderiv i (pderiv i (fun z => φ (‖z - c‖ ^ 2))) x =
        2 * deriv φ (‖x - c‖ ^ 2) +
          4 * (x i - c i) ^ 2 * deriv (deriv φ) (‖x - c‖ ^ 2) := by
    intro i
    have hmem : (fun y : E N => ‖y - c‖ ^ 2) ⁻¹' U ∈ 𝓝 x :=
      hsq_cont.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hxU)
    have hcongr : pderiv i (fun z => φ (‖z - c‖ ^ 2)) =ᶠ[𝓝 x]
        fun y => 2 * (y i - c i) * deriv φ (‖y - c‖ ^ 2) := by
      filter_upwards [hmem] with y hy
      exact hp1 i y hy
    have heq : pderiv i (pderiv i (fun z => φ (‖z - c‖ ^ 2))) x =
        pderiv i (fun y => 2 * (y i - c i) * deriv φ (‖y - c‖ ^ 2)) x := by
      change deriv (fun t : ℝ => pderiv i (fun z => φ (‖z - c‖ ^ 2)) (x + t • stdBasis i)) 0 =
        deriv (fun t : ℝ => 2 * ((x + t • stdBasis i) i - c i) *
          deriv φ (‖(x + t • stdBasis i) - c‖ ^ 2)) 0
      apply Filter.EventuallyEq.deriv_eq
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      exact hline.continuousAt.eventually (h0.symm ▸ hcongr)
    rw [heq]
    have hd1 : HasDerivAt (fun t : ℝ => 2 * ((x + t • stdBasis i) i - c i)) 2 0 := by
      have hfun : (fun t : ℝ => 2 * ((x + t • stdBasis i) i - c i)) =
          fun t : ℝ => 2 * (x i - c i) + 2 * t := by
        funext t
        simp [stdBasis]
        ring
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => 2 * (x i - c i) + 2 * t) (0 + 2 * 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (2 * (x i - c i))).add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      convert h1 using 1
      ring
    have hdφ' : HasDerivAt (deriv φ) (deriv (deriv φ) (‖x - c‖ ^ 2)) (‖x - c‖ ^ 2) :=
      ((hφ'.differentiableOn one_ne_zero).differentiableAt (hUopen.mem_nhds hxU)).hasDerivAt
    have h0 : ‖(x + (0 : ℝ) • stdBasis i) - c‖ ^ 2 = ‖x - c‖ ^ 2 := by simp
    have hdφ'0 : HasDerivAt (deriv φ) (deriv (deriv φ) (‖x - c‖ ^ 2))
        (‖(x + (0 : ℝ) • stdBasis i) - c‖ ^ 2) := by
      rwa [h0]
    have hd2 : HasDerivAt (fun t : ℝ => deriv φ (‖(x + t • stdBasis i) - c‖ ^ 2))
        (deriv (deriv φ) (‖x - c‖ ^ 2) * (2 * (x i - c i))) 0 := by
      exact HasDerivAt.comp (0 : ℝ) hdφ'0 (hasDerivAt_norm_sub_sq_coord x c i)
    have hmul : HasDerivAt
        (fun t : ℝ => 2 * ((x + t • stdBasis i) i - c i) *
          deriv φ (‖(x + t • stdBasis i) - c‖ ^ 2))
        (2 * deriv φ (‖(x + (0 : ℝ) • stdBasis i) - c‖ ^ 2) +
          2 * ((x + (0 : ℝ) • stdBasis i) i - c i) *
            (deriv (deriv φ) (‖x - c‖ ^ 2) * (2 * (x i - c i)))) 0 :=
      hd1.mul hd2
    rw [pderiv, hmul.deriv]
    simp only [zero_smul, add_zero]
    ring
  simp only [laplacian, hp2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← norm_sub_sq_eq_sum]
  ring

/-- Householder reflection in `E N` sending `a` to `b` whenever `‖a‖ = ‖b‖`. -/
private noncomputable def householderRefl {N : ℕ} (a b : E N) :
    E N ≃ₗᵢ[ℝ] E N := by
  classical
  by_cases hab : a = b
  · exact LinearIsometryEquiv.refl ℝ (E N)
  · let v : E N := a - b
    have hv0 : v ≠ 0 := sub_ne_zero.mpr hab
    have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)
    let T : E N →ₗ[ℝ] E N :=
      { toFun := fun x => x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v
        map_add' := fun x y => by
          rw [inner_add_left, mul_add, add_div, add_smul]
          abel
        map_smul' := fun r x => by
          change r • x - (2 * inner ℝ (r • x) v / ‖v‖ ^ 2) • v =
            r • (x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v)
          rw [inner_smul_left, RCLike.conj_to_real, smul_sub r x, smul_smul]
          congr 2
          ring }
    have hT_norm : ∀ x : E N, ‖T x‖ = ‖x‖ := by
      intro x
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
        have h1 : (|2 * inner ℝ x v / ‖v‖ ^ 2| * ‖v‖) ^ 2 =
            (2 * inner ℝ x v / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 := by
          rw [mul_pow, sq_abs]
        rw [h1]
        field_simp [hvn]
        ring
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    have hT_inv : ∀ x : E N, T (T x) = x := by
      intro x
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hcoef : 2 * (inner ℝ x v - 2 * inner ℝ x v / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ x v / ‖v‖ ^ 2) := by
        field_simp [hvn]
        ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact
      { toFun := T
        invFun := T
        left_inv := hT_inv
        right_inv := hT_inv
        map_add' := T.map_add
        map_smul' := T.map_smul
        norm_map' := hT_norm }

private lemma householderRefl_apply {N : ℕ} (a b : E N) (h : ‖a‖ = ‖b‖) :
    householderRefl a b a = b := by
  classical
  unfold householderRefl
  split_ifs with hab
  · simpa using hab
  · change a - (2 * inner ℝ a (a - b) / ‖a - b‖ ^ 2) • (a - b) = b
    have hvn : ‖a - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
    have hinner : 2 * inner ℝ a (a - b) = ‖a - b‖ ^ 2 := by
      have h1 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 := norm_sub_sq_real a b
      rw [inner_sub_right, real_inner_self_eq_norm_sq, h1, h]
      ring
    rw [hinner, div_self hvn, one_smul, sub_sub_cancel]

/-- Integral invariance on the unit sphere under any linear isometry. -/
private lemma integral_sphereProb_isometry {N : ℕ} [NeZero N] (O : E N ≃ₗᵢ[ℝ] E N)
    (g : sphere (0 : E N) 1 → ℝ) :
    ∫ w : sphere (0 : E N) 1,
        g ⟨O w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩ ∂(sphereProb N) =
      ∫ w : sphere (0 : E N) 1, g w ∂(sphereProb N) := by
  let e : sphere (0 : E N) 1 ≃ₜ sphere (0 : E N) 1 :=
    { toFun := fun w => ⟨O w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩
      invFun := fun w => ⟨O.symm w.1, by simp [mem_sphere_zero_iff_norm.mp w.2]⟩
      left_inv := fun w => Subtype.ext (O.symm_apply_apply w.1)
      right_inv := fun w => Subtype.ext (O.apply_symm_apply w.1)
      continuous_toFun := Continuous.subtype_mk (O.continuous.comp continuous_subtype_val)
        (fun w => by simp [mem_sphere_zero_iff_norm.mp w.2])
      continuous_invFun := Continuous.subtype_mk (O.symm.continuous.comp continuous_subtype_val)
        (fun w => by simp [mem_sphere_zero_iff_norm.mp w.2]) }
  have hmp : MeasurePreserving e.toMeasurableEquiv (sphereProb N) (sphereProb N) :=
    sphereProb_measurePreserving_isometry O
  exact hmp.integral_comp' g

/-- Local subharmonicity: continuous on `U` and dominated by small spherical averages. -/
private def IsSubharmonicOn {N : ℕ} (U : Set (E N)) (u : E N → ℝ) : Prop :=
  ContinuousOn u U ∧ ∀ c ∈ U, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ → closedBall c r ⊆ U →
    u c ≤ ∫ w : sphere (0 : E N) 1, u (c + r • w.1) ∂(sphereProb N)

/-- Global mean value property on `U`. -/
private def HasMVPOn {N : ℕ} (U : Set (E N)) (u : E N → ℝ) : Prop :=
  ContinuousOn u U ∧ ∀ c ∈ U, ∀ r : ℝ, 0 < r → closedBall c r ⊆ U →
    u c = ∫ w : sphere (0 : E N) 1, u (c + r • w.1) ∂(sphereProb N)

private lemma HasMVPOn.isSubharmonicOn {N : ℕ} {U : Set (E N)} {u : E N → ℝ}
    (h : HasMVPOn U u) : IsSubharmonicOn U u :=
  ⟨h.1, fun c hc => ⟨1, one_pos, fun r hr _ hsub => (h.2 c hc r hr hsub).le⟩⟩

private lemma HasMVPOn.neg {N : ℕ} {U : Set (E N)} {u : E N → ℝ}
    (h : HasMVPOn U u) : HasMVPOn U (fun x => -u x) := by
  refine ⟨h.1.neg, fun c hc r hr hsub => ?_⟩
  dsimp only
  rw [MeasureTheory.integral_neg (f := fun w : sphere (0 : E N) 1 => u (c + r • w.1)),
    h.2 c hc r hr hsub]

/-- Average of `‖x + r • w‖^2` over the unit sphere is `‖x‖^2 + r^2`. -/
private lemma integral_sphereProb_norm_add_sq {N : ℕ} [NeZero N] (x : E N) (r : ℝ) :
    ∫ w : sphere (0 : E N) 1, ‖x + r • w.1‖ ^ 2 ∂(sphereProb N) = ‖x‖ ^ 2 + r ^ 2 := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  have hexp : ∀ w : sphere (0 : E N) 1,
      ‖x + r • w.1‖ ^ 2 = (‖x‖ ^ 2 + r ^ 2) + (2 * r) * inner ℝ x w.1 := by
    intro w
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp w.2,
      mul_one, sq_abs, inner_smul_right]
    ring
  simp_rw [hexp]
  have hint1 : Integrable (fun _ : sphere (0 : E N) 1 => ‖x‖ ^ 2 + r ^ 2) (sphereProb N) :=
    integrable_const _
  have hcont2 : Continuous (fun w : sphere (0 : E N) 1 => inner ℝ x w.1) :=
    continuous_const.inner continuous_subtype_val
  have hint2 : Integrable (fun w : sphere (0 : E N) 1 => (2 * r) * inner ℝ x w.1) (sphereProb N) :=
    (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const,
    MeasureTheory.integral_const_mul]
  have hzero : ∫ w : sphere (0 : E N) 1, inner ℝ x w.1 ∂(sphereProb N) = 0 := by
    let negO : E N ≃ₗᵢ[ℝ] E N := LinearIsometryEquiv.neg ℝ
    have heq : (∫ w : sphere (0 : E N) 1, inner ℝ x (-w.1) ∂(sphereProb N)) =
        ∫ w : sphere (0 : E N) 1, inner ℝ x w.1 ∂(sphereProb N) := by
      simpa [negO] using
        integral_sphereProb_isometry negO (fun w : sphere (0 : E N) 1 => inner ℝ x w.1)
    have hneg : (∫ w : sphere (0 : E N) 1, inner ℝ x (-w.1) ∂(sphereProb N)) =
        - ∫ w : sphere (0 : E N) 1, inner ℝ x w.1 ∂(sphereProb N) := by
      simp_rw [inner_neg_right, MeasureTheory.integral_neg]
    linarith
  simp [hzero]

/-- Maximum principle on any bounded open set `U` for locally subharmonic functions. -/
private lemma max_principle_bounded {N : ℕ} [NeZero N] {U : Set (E N)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) {u : E N → ℝ}
    (hcont : ContinuousOn u (closure U)) (hsub : IsSubharmonicOn U u) {M : ℝ}
    (hbdr : ∀ p ∈ frontier U, u p ≤ M) :
    ∀ x ∈ closure U, u x ≤ M := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  obtain ⟨R, hR⟩ := hU_bdd.closure.subset_ball (0 : E N)
  have hR_nonneg : 0 ≤ max R 0 := le_max_right R 0
  have hcomp : IsCompact (closure U) := hU_bdd.closure.isCompact_closure.of_isClosed_subset
    isClosed_closure subset_closure
  intro x hx
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (u x - M) / (2 * ((max R 0) ^ 2 + 1))
  have hε : 0 < ε := by
    have hden : 0 < 2 * ((max R 0) ^ 2 + 1) := by positivity
    exact div_pos (by linarith) hden
  let v : E N → ℝ := fun y => u y + ε * ‖y‖ ^ 2
  have hv_cont : ContinuousOn v (closure U) :=
    hcont.add (continuousOn_const.mul ((continuous_norm.pow 2).continuousOn))
  obtain ⟨p, hp_mem, hp_max⟩ := hcomp.exists_isMaxOn ⟨x, hx⟩ hv_cont
  by_cases hpU : p ∈ U
  · obtain ⟨r₀, hr₀, havg⟩ := hsub.2 p hpU
    obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hU_open p hpU
    let r : ℝ := min (r₀ / 2) (r₁ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hr₁)
    have hr_lt : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
    have hcb : closedBall p r ⊆ U :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁))).trans hball
    have hu_le := havg r hr_pos hr_lt hcb
    have hu_cont_sph : Continuous (fun w : sphere (0 : E N) 1 => u (p + r • w.1)) := by
      refine hcont.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) ?_
      intro w
      exact subset_closure (hcb (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp w.2, mul_one]))
    have hnorm_cont_sph : Continuous (fun w : sphere (0 : E N) 1 => ε * ‖p + r • w.1‖ ^ 2) := by
      fun_prop
    have hint_u : Integrable (fun w : sphere (0 : E N) 1 => u (p + r • w.1)) (sphereProb N) :=
      hu_cont_sph.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_n : Integrable (fun w : sphere (0 : E N) 1 => ε * ‖p + r • w.1‖ ^ 2) (sphereProb N) :=
      hnorm_cont_sph.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hv_avg : v p + ε * r ^ 2 ≤
        ∫ w : sphere (0 : E N) 1, v (p + r • w.1) ∂(sphereProb N) := by
      have h1 : (∫ w : sphere (0 : E N) 1, v (p + r • w.1) ∂(sphereProb N)) =
          (∫ w : sphere (0 : E N) 1, u (p + r • w.1) ∂(sphereProb N)) +
            ε * (∫ w : sphere (0 : E N) 1, ‖p + r • w.1‖ ^ 2 ∂(sphereProb N)) := by
        simp only [v]
        rw [MeasureTheory.integral_add hint_u hint_n, MeasureTheory.integral_const_mul]
      rw [h1, integral_sphereProb_norm_add_sq]
      simp only [v]
      linarith
    have hv_le_max : (∫ w : sphere (0 : E N) 1, v (p + r • w.1) ∂(sphereProb N)) ≤ v p := by
      have hle : ∀ w : sphere (0 : E N) 1, v (p + r • w.1) ≤ v p := fun w =>
        hp_max (subset_closure (hcb (by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp w.2, mul_one])))
      calc ∫ w : sphere (0 : E N) 1, v (p + r • w.1) ∂(sphereProb N)
          ≤ ∫ _ : sphere (0 : E N) 1, v p ∂(sphereProb N) :=
            MeasureTheory.integral_mono (hint_u.add hint_n) (integrable_const _) hle
        _ = v p := by simp
    have hεr : 0 < ε * r ^ 2 := by positivity
    linarith
  · have hp_fr : p ∈ frontier U := by
      rw [frontier, hU_open.interior_eq]
      exact ⟨hp_mem, hpU⟩
    have hup : u p ≤ M := hbdr p hp_fr
    have hp_norm : ‖p‖ ≤ max R 0 := by
      have h1 := hR hp_mem
      rw [mem_ball_zero_iff] at h1
      exact le_trans h1.le (le_max_left R 0)
    have hvx_le : v x ≤ v p := hp_max hx
    have hux_le : u x ≤ v x := by
      simp only [v]
      have : 0 ≤ ε * ‖x‖ ^ 2 := by positivity
      linarith
    have hvp_le : v p ≤ M + ε * (max R 0) ^ 2 := by
      simp only [v]
      have hsq : ‖p‖ ^ 2 ≤ (max R 0) ^ 2 := by nlinarith [norm_nonneg p]
      nlinarith
    have hε_bound : ε * (max R 0) ^ 2 < u x - M := by
      simp only [ε]
      have hden : 0 < 2 * ((max R 0) ^ 2 + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    linarith

/-- Polar coordinate integration formula on `E N` in terms of `sphereProb N`. -/
private lemma integral_eq_polar {N : ℕ} [NeZero N] {F : E N → ℝ}
    (hF : Integrable F volume) :
    ∫ x : E N, F x =
      ((volume : Measure (E N)).toSphere Set.univ).toReal *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) *
          (∫ w : sphere (0 : E N) 1, F (r • w.1) ∂(sphereProb N)) := by
  have _ : Nontrivial (E N) := by
    refine ⟨⟨stdBasis ⟨0, NeZero.pos N⟩, 0, ?_⟩⟩
    intro h
    have := congrArg norm h
    simp [norm_stdBasis] at this
  have hzero : (volume : Measure (E N)) ({0} : Set (E N)) = 0 := measure_singleton 0
  have hcompl : ∫ x : E N, F x = ∫ x in ({0} : Set (E N))ᶜ, F x := by
    rw [MeasureTheory.setIntegral_compl (measurableSet_singleton 0) hF,
        MeasureTheory.setIntegral_measure_zero _ hzero, sub_zero]
  rw [hcompl, ← MeasureTheory.integral_subtype_comap (measurableSet_singleton (0 : E N)).compl]
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E N))
  have hdim : Module.finrank ℝ (E N) = N := by simp
  rw [hdim] at hmp
  let e := (homeomorphUnitSphereProd (E N)).toMeasurableEquiv
  have hmp' : MeasurePreserving e (Measure.comap Subtype.val (volume : Measure (E N)))
      ((volume : Measure (E N)).toSphere.prod (Measure.volumeIoiPow (N - 1))) := hmp
  have hF_sub : Integrable (fun x : ↑({0} : Set (E N))ᶜ => F x.1)
      (Measure.comap Subtype.val (volume : Measure (E N))) := by
    have hs : MeasurableSet ({0} : Set (E N))ᶜ := (measurableSet_singleton (0 : E N)).compl
    have hmp_sub : MeasurePreserving (Subtype.val : ↑({0} : Set (E N))ᶜ → E N)
        (Measure.comap Subtype.val (volume : Measure (E N)))
        ((volume : Measure (E N)).restrict ({0} : Set (E N))ᶜ) := by
      refine ⟨measurable_subtype_coe, ?_⟩
      ext t ht
      rw [Measure.map_apply measurable_subtype_coe ht,
          Measure.comap_apply Subtype.val Subtype.val_injective
            (fun u hu => (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr hu)
            _ (measurable_subtype_coe ht),
          Measure.restrict_apply ht, Subtype.image_preimage_coe, Set.inter_comm]
    exact (hmp_sub.integrable_comp_emb (MeasurableEmbedding.subtype_coe hs)).mpr hF.integrableOn
  have hF_prod : Integrable
      (fun p : ↑(sphere (0 : E N) 1) × ↑(Set.Ioi (0 : ℝ)) => F (p.2.1 • p.1.1))
      ((volume : Measure (E N)).toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
    have h1 := (hmp'.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_sub
    convert h1 using 1
    funext p
    simp [e, homeomorphUnitSphereProd_symm_apply_coe]
  have hstep1 : ∫ x : ↑({0} : Set (E N))ᶜ, F x.1 ∂(Measure.comap Subtype.val volume) =
      ∫ p : ↑(sphere (0 : E N) 1) × ↑(Set.Ioi (0 : ℝ)), F (p.2.1 • p.1.1)
        ∂((volume : Measure (E N)).toSphere.prod (Measure.volumeIoiPow (N - 1))) := by
    have h1 := hmp'.symm.integral_comp' (g := fun x : ↑({0} : Set (E N))ᶜ => F x.1)
    rw [← h1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [e, homeomorphUnitSphereProd_symm_apply_coe]
  rw [hstep1, MeasureTheory.integral_prod_symm _ hF_prod]
  have hne0 : (volume : Measure (E N)).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    have hdim0 : Module.finrank ℝ (E N) ≠ 0 := by simp [NeZero.ne N]
    have hball : (volume : Measure (E N)) (ball 0 1) ≠ 0 :=
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)).ne'
    exact mul_ne_zero (by exact_mod_cast hdim0) hball
  have hnetop : (volume : Measure (E N)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _
  have htoSphere_eq : (volume : Measure (E N)).toSphere =
      ((volume : Measure (E N)).toSphere Set.univ) • sphereProb N := by
    rw [sphereProb, smul_smul, ENNReal.mul_inv_cancel hne0 hnetop, one_smul]
  have hinner' : ∀ r : ↑(Set.Ioi (0 : ℝ)),
      (∫ w : sphere (0 : E N) 1, F (r.1 • w.1) ∂(volume : Measure (E N)).toSphere) =
        ((volume : Measure (E N)).toSphere Set.univ).toReal *
          ∫ w : sphere (0 : E N) 1, F (r.1 • w.1) ∂(sphereProb N) := by
    intro r
    conv_lhs => rw [htoSphere_eq]
    rw [MeasureTheory.integral_smul_measure, smul_eq_mul]
  simp_rw [hinner', MeasureTheory.integral_const_mul]
  congr 1
  let G : ℝ → ℝ := fun r => ∫ w : sphere (0 : E N) 1, F (r • w.1) ∂(sphereProb N)
  change ∫ r : ↑(Set.Ioi (0 : ℝ)), G r.1 ∂(Measure.volumeIoiPow (N - 1)) =
    ∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) * G r
  let wPow : ↑(Set.Ioi (0 : ℝ)) → ℝ≥0 := fun r => ⟨r.1 ^ (N - 1), pow_nonneg (le_of_lt r.2) _⟩
  have hwPow_meas : Measurable wPow :=
    (measurable_subtype_coe.pow_const (N - 1)).subtype_mk
  have hwPow_eq : (fun r : ↑(Set.Ioi (0 : ℝ)) => ENNReal.ofReal (r.1 ^ (N - 1))) =
      fun r => (wPow r : ℝ≥0∞) := by
    funext r
    exact ENNReal.ofReal_eq_coe_nnreal (pow_nonneg (le_of_lt r.2) _)
  rw [Measure.volumeIoiPow, hwPow_eq,
      integral_withDensity_eq_integral_smul hwPow_meas]
  have heq_sub : (fun r : ↑(Set.Ioi (0 : ℝ)) => (wPow r : ℝ≥0) • G r.1) =
      fun r : ↑(Set.Ioi (0 : ℝ)) => r.1 ^ (N - 1) * G r.1 := rfl
  rw [heq_sub]
  exact MeasureTheory.integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ (N - 1) * G r)

/-- Smooth nonnegative 1D bump supported in `[-1, 1]` with integral `1`. -/
private lemma exists_bump_integral_one :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ tsupport ρ ⊆ Set.Icc (-1) 1 ∧
      (∀ t, 0 ≤ ρ t) ∧ ∫ t : ℝ, ρ t = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hpos : 0 < ∫ t : ℝ, (b t : ℝ) := b.integral_pos
  refine ⟨fun t => (∫ s : ℝ, (b s : ℝ))⁻¹ * b t,
    contDiff_const.mul b.contDiff, ?_, fun t => mul_nonneg (inv_nonneg.mpr hpos.le) (b.nonneg), ?_⟩
  · have hsub : tsupport (fun t => (∫ s : ℝ, (b s : ℝ))⁻¹ * b t) ⊆ tsupport (b : ℝ → ℝ) :=
      tsupport_mul_subset_right
    rw [b.tsupport_eq] at hsub
    refine hsub.trans ?_
    intro t ht
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at ht
    exact ht
  · rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- 1D du Bois-Reymond lemma on `(0, R)`: continuous `g` orthogonal to all `ψ'` (`ψ ∈ C_c^2(0, R)`)
is constant on `(0, R)`. -/
private lemma eq_const_of_integral_mul_deriv_eq_zero {R : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ioo 0 R))
    (horth : ∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 R →
      ∫ r in Set.Ioi (0 : ℝ), g r * deriv ψ r = 0) :
    ∀ r₁ ∈ Set.Ioo 0 R, ∀ r₂ ∈ Set.Ioo 0 R, g r₁ = g r₂ := by
  obtain ⟨ρ, hρ_cd, hρ_supp, hρ_nn, hρ_int⟩ := exists_bump_integral_one
  have hρ_cont : Continuous ρ := hρ_cd.continuous
  have hρ_comp : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_closure.trans hρ_supp)
  have hρ_intble : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_comp
  intro r₁ hr₁ r₂ hr₂
  let δ₀ : ℝ := (min (min r₁ (R - r₁)) (min r₂ (R - r₂))) / 2
  have hδ₀ : 0 < δ₀ := by
    have h1 : 0 < r₁ := hr₁.1
    have h2 : 0 < R - r₁ := sub_pos.mpr hr₁.2
    have h3 : 0 < r₂ := hr₂.1
    have h4 : 0 < R - r₂ := sub_pos.mpr hr₂.2
    have hmin : 0 < min (min r₁ (R - r₁)) (min r₂ (R - r₂)) :=
      lt_min (lt_min h1 h2) (lt_min h3 h4)
    dsimp only [δ₀]; linarith
  have hδ_le_r1 : δ₀ < r₁ := by
    have : min (min r₁ (R - r₁)) (min r₂ (R - r₂)) ≤ r₁ :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [δ₀] at hδ₀ ⊢; linarith
  have hδ_le_Rr1 : δ₀ < R - r₁ := by
    have : min (min r₁ (R - r₁)) (min r₂ (R - r₂)) ≤ R - r₁ :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [δ₀] at hδ₀ ⊢; linarith
  have hδ_le_r2 : δ₀ < r₂ := by
    have : min (min r₁ (R - r₁)) (min r₂ (R - r₂)) ≤ r₂ :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [δ₀] at hδ₀ ⊢; linarith
  have hδ_le_Rr2 : δ₀ < R - r₂ := by
    have : min (min r₁ (R - r₁)) (min r₂ (R - r₂)) ≤ R - r₂ :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [δ₀] at hδ₀ ⊢; linarith
  have hmol_eq : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      (∫ s : ℝ, g (r₁ + δ * s) * ρ s) = ∫ s : ℝ, g (r₂ + δ * s) * ρ s := by
    intro δ hδ hδle
    let f1 : ℝ → ℝ := fun t => δ⁻¹ * ρ ((t - r₁) / δ)
    let f2 : ℝ → ℝ := fun t => δ⁻¹ * ρ ((t - r₂) / δ)
    let η : ℝ → ℝ := fun t => f1 t - f2 t
    let ψ : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, η t
    have hf1_cd : ContDiff ℝ ∞ f1 :=
      contDiff_const.mul (hρ_cd.comp ((contDiff_id.sub contDiff_const).div_const δ))
    have hf2_cd : ContDiff ℝ ∞ f2 :=
      contDiff_const.mul (hρ_cd.comp ((contDiff_id.sub contDiff_const).div_const δ))
    have hη_cd : ContDiff ℝ ∞ η := hf1_cd.sub hf2_cd
    have hη_cont : Continuous η := hη_cd.continuous
    have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (η r) r := fun r =>
      intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable _ _)
        (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
    have hderiv_ψ : deriv ψ = η := funext fun r => (hψ_deriv r).deriv
    have hψ_cd2 : ContDiff ℝ 2 ψ := by
      have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨fun r => (hψ_deriv r).differentiableAt, ?_⟩
        rw [hderiv_ψ]
        exact ⟨fun h => absurd h (by simp), hη_cd.of_le (WithTop.coe_le_coe.mpr le_top)⟩
      convert h2 using 1
      norm_num
    have hf1_zero : ∀ t : ℝ, t ∉ Set.Icc (r₁ - δ) (r₁ + δ) → f1 t = 0 := by
      intro t ht
      have hnot : (t - r₁) / δ ∉ tsupport ρ := by
        intro hm
        have hmem := hρ_supp hm
        rw [Set.mem_Icc, le_div_iff₀ hδ, div_le_iff₀ hδ] at hmem
        exact ht ⟨by linarith, by linarith⟩
      simp [f1, image_eq_zero_of_notMem_tsupport hnot]
    have hf2_zero : ∀ t : ℝ, t ∉ Set.Icc (r₂ - δ) (r₂ + δ) → f2 t = 0 := by
      intro t ht
      have hnot : (t - r₂) / δ ∉ tsupport ρ := by
        intro hm
        have hmem := hρ_supp hm
        rw [Set.mem_Icc, le_div_iff₀ hδ, div_le_iff₀ hδ] at hmem
        exact ht ⟨by linarith, by linarith⟩
      simp [f2, image_eq_zero_of_notMem_tsupport hnot]
    have hfi_int : ∀ (r0 : ℝ), ∫ t : ℝ, δ⁻¹ * ρ ((t - r0) / δ) = 1 := by
      intro r0
      rw [MeasureTheory.integral_const_mul]
      have hsub : ∫ t : ℝ, ρ ((t - r0) / δ) = ∫ t : ℝ, ρ (δ⁻¹ * (t - r0)) := by
        simp_rw [div_eq_inv_mul]
      rw [hsub, MeasureTheory.integral_sub_right_eq_self (fun t => ρ (δ⁻¹ * t)) r0,
          Measure.integral_comp_mul_left ρ δ⁻¹, inv_inv, abs_of_pos hδ, smul_eq_mul, hρ_int,
          mul_one, inv_mul_cancel₀ hδ.ne']
    let a : ℝ := min (r₁ - δ) (r₂ - δ)
    let b : ℝ := max (r₁ + δ) (r₂ + δ)
    have ha_pos : 0 < a := lt_min (by linarith) (by linarith)
    have hb_lt : b < R := max_lt (by linarith) (by linarith)
    have hψ_supp_Icc : tsupport ψ ⊆ Set.Icc a b := by
      refine closure_minimal ?_ isClosed_Icc
      intro r hr
      by_contra hnot
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      apply hr
      rcases hnot with hlt | hgt
      · -- `r < a`: `η = 0` on `uIcc 0 r`
        have hzero_seg : ∀ t ∈ Set.uIcc (0 : ℝ) r, η t = 0 := by
          intro t ht
          have ht_lt : t < a := by
            rw [Set.mem_uIcc] at ht
            rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
          have h1 : f1 t = 0 := hf1_zero t (fun h => by linarith [h.1, min_le_left (r₁ - δ) (r₂ - δ)])
          have h2 : f2 t = 0 := hf2_zero t (fun h => by linarith [h.1, min_le_right (r₁ - δ) (r₂ - δ)])
          simp [η, h1, h2]
        change ∫ t in (0 : ℝ)..r, η t = 0
        rw [intervalIntegral.integral_congr hzero_seg, intervalIntegral.integral_zero]
      · -- `b < r`: `∫ 0..r η = ∫ f1 - ∫ f2 = 1 - 1 = 0`
        have hcomp1 : HasCompactSupport f1 :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc
            fun t ht => by by_contra h; exact ht (hf1_zero t h)
        have hcomp2 : HasCompactSupport f2 :=
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc
            fun t ht => by by_contra h; exact ht (hf2_zero t h)
        have hint1 : Integrable f1 volume := hf1_cd.continuous.integrable_of_hasCompactSupport hcomp1
        have hint2 : Integrable f2 volume := hf2_cd.continuous.integrable_of_hasCompactSupport hcomp2
        have hsupp_in : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) r → η t = 0 := by
          intro t ht
          have h1 : f1 t = 0 := hf1_zero t fun hm => ht ⟨by linarith [hm.1], by linarith [hm.2, le_max_left (r₁ + δ) (r₂ + δ)]⟩
          have h2 : f2 t = 0 := hf2_zero t fun hm => ht ⟨by linarith [hm.1], by linarith [hm.2, le_max_right (r₁ + δ) (r₂ + δ)]⟩
          simp [η, h1, h2]
        have hr_pos : 0 ≤ r := by linarith [le_max_left (r₁ + δ) (r₂ + δ)]
        calc ψ r = ∫ t in Set.Ioc (0 : ℝ) r, η t := intervalIntegral.integral_of_le hr_pos
          _ = ∫ t in Set.Icc (0 : ℝ) r, η t := (MeasureTheory.integral_Icc_eq_integral_Ioc).symm
          _ = ∫ t : ℝ, η t :=
              MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_in
          _ = (∫ t : ℝ, f1 t) - ∫ t : ℝ, f2 t := MeasureTheory.integral_sub hint1 hint2
          _ = 1 - 1 := by rw [hfi_int r₁, hfi_int r₂]
          _ = 0 := sub_self 1
    have hψ_comp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_closure.trans hψ_supp_Icc)
    have hψ_supp : tsupport ψ ⊆ Set.Ioo 0 R :=
      hψ_supp_Icc.trans (fun t ht => ⟨lt_of_lt_of_le ha_pos ht.1, lt_of_le_of_lt ht.2 hb_lt⟩)
    have h0 := horth ψ hψ_cd2 hψ_comp hψ_supp
    rw [hderiv_ψ] at h0
    have hg_term : ∀ (r0 : ℝ), δ < r0 → r0 + δ < R →
        Integrable (fun t : ℝ => g t * (δ⁻¹ * ρ ((t - r0) / δ))) volume ∧
        (∫ t in Set.Ioi (0 : ℝ), g t * (δ⁻¹ * ρ ((t - r0) / δ))) =
          ∫ s : ℝ, g (r0 + δ * s) * ρ s := by
      intro r0 hr0_lo hr0_hi
      have hsub_ioo : Set.Icc (r0 - δ) (r0 + δ) ⊆ Set.Ioo 0 R :=
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hzero_out : ∀ t : ℝ, t ∉ Set.Icc (r0 - δ) (r0 + δ) →
          g t * (δ⁻¹ * ρ ((t - r0) / δ)) = 0 := by
        intro t ht
        have hnot : (t - r0) / δ ∉ tsupport ρ := by
          intro hm
          have hmem := hρ_supp hm
          rw [Set.mem_Icc, le_div_iff₀ hδ, div_le_iff₀ hδ] at hmem
          exact ht ⟨by linarith, by linarith⟩
        simp [image_eq_zero_of_notMem_tsupport hnot]
      have hcont_prod : Continuous (fun t : ℝ => g t * (δ⁻¹ * ρ ((t - r0) / δ))) := by
        rw [continuous_iff_continuousAt]
        intro t
        by_cases ht : t ∈ Set.Ioo 0 R
        · exact (hg.continuousAt (isOpen_Ioo.mem_nhds ht)).mul
            ((continuous_const.mul (hρ_cont.comp ((continuous_id.sub continuous_const).div_const δ))).continuousAt)
        · have hopen_c : IsOpen (Set.Icc (r0 - δ) (r0 + δ))ᶜ := isClosed_Icc.isOpen_compl
          have ht_c : t ∈ (Set.Icc (r0 - δ) (r0 + δ))ᶜ := fun hm => ht (hsub_ioo hm)
          have hev : (fun y => g y * (δ⁻¹ * ρ ((y - r0) / δ))) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds ht_c] with y hy
            exact hzero_out y hy
          exact continuousAt_const.congr hev.symm
      have hcomp_prod : HasCompactSupport (fun t : ℝ => g t * (δ⁻¹ * ρ ((t - r0) / δ))) :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
          by_contra hnot; exact ht (hzero_out t hnot)
      have hint_prod : Integrable (fun t : ℝ => g t * (δ⁻¹ * ρ ((t - r0) / δ))) volume :=
        hcont_prod.integrable_of_hasCompactSupport hcomp_prod
      refine ⟨hint_prod, ?_⟩
      have hioi : ∫ t in Set.Ioi (0 : ℝ), g t * (δ⁻¹ * ρ ((t - r0) / δ)) =
          ∫ t : ℝ, g t * (δ⁻¹ * ρ ((t - r0) / δ)) :=
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
          hzero_out t fun hm => ht (lt_of_lt_of_le (by linarith) hm.1)
      rw [hioi]
      have hchg : ∫ s : ℝ, g (r0 + δ * s) * ρ s =
          ∫ t : ℝ, g t * (δ⁻¹ * ρ ((t - r0) / δ)) := by
        have h1 := Measure.integral_comp_mul_left (fun u => g (r0 + u) * ρ (u / δ)) δ
        have hsimp : (fun s : ℝ => g (r0 + δ * s) * ρ (δ * s / δ)) =
            fun s : ℝ => g (r0 + δ * s) * ρ s := by
          funext s; rw [mul_div_cancel_left₀ s hδ.ne']
        rw [hsimp, abs_of_pos (inv_pos.mpr hδ), smul_eq_mul] at h1
        rw [h1, ← MeasureTheory.integral_const_mul,
            ← MeasureTheory.integral_sub_right_eq_self
              (fun t => δ⁻¹ * (g (r0 + t) * ρ (t / δ))) r0]
        congr 1; funext t; ring
      exact hchg.symm
    obtain ⟨hint1, heq1⟩ := hg_term r₁ (by linarith) (by linarith)
    obtain ⟨hint2, heq2⟩ := hg_term r₂ (by linarith) (by linarith)
    have hsplit : ∫ r in Set.Ioi (0 : ℝ), g r * η r =
        (∫ r in Set.Ioi (0 : ℝ), g r * f1 r) - ∫ r in Set.Ioi (0 : ℝ), g r * f2 r := by
      simp_rw [η, mul_sub]
      exact MeasureTheory.integral_sub hint1.integrableOn hint2.integrableOn
    rw [hsplit, heq1, heq2] at h0
    linarith
  have htend : ∀ (r0 : ℝ), r0 ∈ Set.Ioo 0 R → δ₀ < r0 → r0 + δ₀ < R →
      Tendsto (fun k : ℕ => ∫ s : ℝ, g (r0 + (δ₀ / (k + 1 : ℝ)) * s) * ρ s)
        atTop (𝓝 (g r0)) := by
    intro r0 hr0 hlo hhi
    have hsub_ioo : Set.Icc (r0 - δ₀) (r0 + δ₀) ⊆ Set.Ioo 0 R :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.mono hsub_ioo)
    let bound : ℝ → ℝ := fun s => max M 0 * ρ s
    have hlim_eq : g r0 = ∫ s : ℝ, g r0 * ρ s := by
      rw [MeasureTheory.integral_const_mul, hρ_int, mul_one]
    rw [hlim_eq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_
      (hρ_intble.const_mul _) ?_ ?_
    · intro k
      have hδk_pos : 0 < δ₀ / (k + 1 : ℝ) := by positivity
      have hδk_le : δ₀ / (k + 1 : ℝ) ≤ δ₀ := div_le_self hδ₀.le (by linarith)
      have hcont_k : Continuous (fun s : ℝ => g (r0 + (δ₀ / (k + 1 : ℝ)) * s) * ρ s) := by
        rw [continuous_iff_continuousAt]
        intro s
        by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
        · have hmem : r0 + (δ₀ / (k + 1 : ℝ)) * s ∈ Set.Ioo 0 R := by
            have h1 : |δ₀ / (k + 1 : ℝ) * s| ≤ δ₀ := by
              rw [abs_mul, abs_of_pos hδk_pos]
              have habs : |s| ≤ 1 := abs_le.mpr hs
              nlinarith
            rw [abs_le] at h1
            exact ⟨by linarith, by linarith⟩
          have hlin : ContinuousAt (fun y : ℝ => r0 + (δ₀ / (k + 1 : ℝ)) * y) s := by fun_prop
          have hcomp_c : ContinuousAt (fun y : ℝ => g (r0 + (δ₀ / (k + 1 : ℝ)) * y)) s :=
            ContinuousAt.comp (hg.continuousAt (isOpen_Ioo.mem_nhds hmem)) hlin
          exact hcomp_c.mul hρ_cont.continuousAt
        · have hopen_c : IsOpen (Set.Icc (-1 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
          have hev : (fun y => g (r0 + (δ₀ / (k + 1 : ℝ)) * y) * ρ y) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_c.mem_nhds hs] with y hy
            simp [image_eq_zero_of_notMem_tsupport (fun hm => hy (hρ_supp hm))]
          exact continuousAt_const.congr hev.symm
      exact hcont_k.aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun s => ?_
      have hδk_pos : 0 < δ₀ / (k + 1 : ℝ) := by positivity
      have hδk_le : δ₀ / (k + 1 : ℝ) ≤ δ₀ := div_le_self hδ₀.le (by linarith)
      by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
      · have hmem : r0 + (δ₀ / (k + 1 : ℝ)) * s ∈ Set.Icc (r0 - δ₀) (r0 + δ₀) := by
          have habs : |s| ≤ 1 := abs_le.mpr hs
          have h1 : |(δ₀ / (k + 1 : ℝ)) * s| ≤ δ₀ := by
            rw [abs_mul, abs_of_pos hδk_pos]; nlinarith
          rw [abs_le] at h1
          exact ⟨by linarith, by linarith⟩
        have hgb : ‖g (r0 + (δ₀ / (k + 1 : ℝ)) * s)‖ ≤ max M 0 :=
          (hM _ hmem).trans (le_max_left M 0)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn s)]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hgb) (hρ_nn s)
      · have h0 : ρ s = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hs (hρ_supp hm))
        simp [bound, h0]
    · refine Filter.Eventually.of_forall fun s => ?_
      have harg : Tendsto (fun k : ℕ => r0 + (δ₀ / (k + 1 : ℝ)) * s) atTop (𝓝 r0) := by
        have h0 : Tendsto (fun k : ℕ => δ₀ / (k + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add (h0.mul_const s)
      exact ((hg.continuousAt (isOpen_Ioo.mem_nhds hr0)).tendsto.comp harg).mul_const (ρ s)
  have h1 := htend r₁ hr₁ hδ_le_r1 (by linarith)
  have h2 := htend r₂ hr₂ hδ_le_r2 (by linarith)
  have heq_seq : (fun k : ℕ => ∫ s : ℝ, g (r₁ + (δ₀ / (k + 1 : ℝ)) * s) * ρ s) =
      fun k : ℕ => ∫ s : ℝ, g (r₂ + (δ₀ / (k + 1 : ℝ)) * s) * ρ s :=
    funext fun k => hmol_eq (δ₀ / (k + 1 : ℝ)) (by positivity) (div_le_self hδ₀.le (by linarith))
  rw [heq_seq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Laplacian of a radial function `y ↦ ψ ‖y - c‖` at a point `x ≠ c`. -/
private lemma laplacian_comp_norm {N : ℕ} {ψ : ℝ → ℝ} {c x : E N} (hx : x ≠ c)
    (hψ : ContDiffAt ℝ 2 ψ ‖x - c‖) :
    ContDiffAt ℝ 2 (fun y => ψ ‖y - c‖) x ∧
    laplacian (fun y => ψ ‖y - c‖) x =
      deriv (deriv ψ) ‖x - c‖ + (((N : ℝ) - 1) / ‖x - c‖) * deriv ψ ‖x - c‖ := by
  have hr_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hs0_pos : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos hr_pos
  let φ : ℝ → ℝ := fun s => ψ (Real.sqrt s)
  have hsqrt_cd : ContDiffAt ℝ 2 Real.sqrt (‖x - c‖ ^ 2) :=
    (contDiffAt_id.sqrt hs0_pos.ne')
  have hφ_cd : ContDiffAt ℝ 2 φ (‖x - c‖ ^ 2) := by
    have h1 : ContDiffAt ℝ 2 ψ (Real.sqrt (‖x - c‖ ^ 2)) := by
      rwa [Real.sqrt_sq hr_pos.le]
    exact h1.comp (‖x - c‖ ^ 2) hsqrt_cd
  have hnorm_sq_cd : ContDiffAt ℝ 2 (fun y : E N => ‖y - c‖ ^ 2) x := by
    have hfun : (fun y : E N => ‖y - c‖ ^ 2) = fun y => ∑ j : Fin N, (y j - c j) ^ 2 :=
      funext fun y => norm_sub_sq_eq_sum y c
    rw [hfun]
    exact (ContDiff.sum fun j _ =>
      (((EuclideanSpace.proj j : E N →L[ℝ] ℝ).contDiff).sub contDiff_const).pow 2).contDiffAt
  have heq_fun : (fun y : E N => ψ ‖y - c‖) = φ ∘ (fun y : E N => ‖y - c‖ ^ 2) := by
    funext y
    simp [φ, Real.sqrt_sq (norm_nonneg (y - c))]
  refine ⟨by rw [heq_fun]; exact hφ_cd.comp x hnorm_sq_cd, ?_⟩
  rw [heq_fun]
  change laplacian (fun y => φ (‖y - c‖ ^ 2)) x = _
  rw [laplacian_comp_norm_sq hφ_cd]
  obtain ⟨U, hU_nhds, hU_cd⟩ := hψ.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hψV : ContDiffOn ℝ 2 ψ V := hU_cd.mono hVU
  have hψ1 : ContDiffOn ℝ 1 ψ V := hψV.of_le (by norm_num)
  have hψ' : ContDiffOn ℝ 1 (deriv ψ) V := by
    simpa using hψV.deriv_of_isOpen hVopen (m := 1) (by norm_num)
  have hsqrt_mem : Real.sqrt ⁻¹' V ∈ 𝓝 (‖x - c‖ ^ 2) := by
    refine Real.continuous_sqrt.continuousAt.preimage_mem_nhds ?_
    rw [Real.sqrt_sq hr_pos.le]
    exact hVopen.mem_nhds hxV
  have hpos_mem : Set.Ioi (0 : ℝ) ∈ 𝓝 (‖x - c‖ ^ 2) := isOpen_Ioi.mem_nhds hs0_pos
  have hdφ_ev : deriv φ =ᶠ[𝓝 (‖x - c‖ ^ 2)]
      fun s => deriv ψ (Real.sqrt s) * (2 * Real.sqrt s)⁻¹ := by
    filter_upwards [hsqrt_mem, hpos_mem] with s hsV hspos
    have h1 : HasDerivAt ψ (deriv ψ (Real.sqrt s)) (Real.sqrt s) :=
      ((hψ1.differentiableOn one_ne_zero).differentiableAt (hVopen.mem_nhds hsV)).hasDerivAt
    have h2 : HasDerivAt Real.sqrt (2 * Real.sqrt s)⁻¹ s := by
      simpa only [one_div] using Real.hasDerivAt_sqrt hspos.ne'
    have h3 : HasDerivAt φ (deriv ψ (Real.sqrt s) * (2 * Real.sqrt s)⁻¹) s := by
      exact HasDerivAt.comp s h1 h2
    exact h3.deriv
  have hdφ_at : deriv φ (‖x - c‖ ^ 2) = deriv ψ ‖x - c‖ * (2 * ‖x - c‖)⁻¹ := by
    have h := hdφ_ev.self_of_nhds
    dsimp only at h
    rwa [Real.sqrt_sq hr_pos.le] at h
  have hd2φ_at : deriv (deriv φ) (‖x - c‖ ^ 2) =
      deriv (deriv ψ) ‖x - c‖ * (2 * ‖x - c‖)⁻¹ * (2 * ‖x - c‖)⁻¹ +
        deriv ψ ‖x - c‖ * (-(2 * (2 * ‖x - c‖)⁻¹) / (2 * ‖x - c‖) ^ 2) := by
    rw [hdφ_ev.deriv_eq]
    have h1 : HasDerivAt (deriv ψ) (deriv (deriv ψ) (Real.sqrt (‖x - c‖ ^ 2)))
        (Real.sqrt (‖x - c‖ ^ 2)) := by
      rw [Real.sqrt_sq hr_pos.le]
      exact ((hψ'.differentiableOn one_ne_zero).differentiableAt (hVopen.mem_nhds hxV)).hasDerivAt
    have hsq : HasDerivAt Real.sqrt (2 * Real.sqrt (‖x - c‖ ^ 2))⁻¹ (‖x - c‖ ^ 2) := by
      simpa only [one_div] using Real.hasDerivAt_sqrt hs0_pos.ne'
    have hA : HasDerivAt (fun s => deriv ψ (Real.sqrt s))
        (deriv (deriv ψ) (Real.sqrt (‖x - c‖ ^ 2)) * (2 * Real.sqrt (‖x - c‖ ^ 2))⁻¹)
        (‖x - c‖ ^ 2) := by
      exact HasDerivAt.comp (‖x - c‖ ^ 2) h1 hsq
    have hB : HasDerivAt (fun s => (2 * Real.sqrt s)⁻¹)
        (-(2 * (2 * Real.sqrt (‖x - c‖ ^ 2))⁻¹) / (2 * Real.sqrt (‖x - c‖ ^ 2)) ^ 2)
        (‖x - c‖ ^ 2) := by
      have h2s : HasDerivAt (fun s => 2 * Real.sqrt s)
          (2 * (2 * Real.sqrt (‖x - c‖ ^ 2))⁻¹) (‖x - c‖ ^ 2) := hsq.const_mul 2
      have hne : 2 * Real.sqrt (‖x - c‖ ^ 2) ≠ 0 := by
        rw [Real.sqrt_sq hr_pos.le]; positivity
      exact h2s.inv hne
    have hmul : HasDerivAt (fun s => deriv ψ (Real.sqrt s) * (2 * Real.sqrt s)⁻¹)
        ((deriv (deriv ψ) (Real.sqrt (‖x - c‖ ^ 2)) * (2 * Real.sqrt (‖x - c‖ ^ 2))⁻¹) *
            (2 * Real.sqrt (‖x - c‖ ^ 2))⁻¹ +
          deriv ψ (Real.sqrt (‖x - c‖ ^ 2)) *
            (-(2 * (2 * Real.sqrt (‖x - c‖ ^ 2))⁻¹) / (2 * Real.sqrt (‖x - c‖ ^ 2)) ^ 2))
        (‖x - c‖ ^ 2) := hA.mul hB
    rw [hmul.deriv, Real.sqrt_sq hr_pos.le]
  rw [hdφ_at, hd2φ_at]
  have hr_ne : ‖x - c‖ ≠ 0 := hr_pos.ne'
  field_simp [hr_ne]
  ring

/-- Mean Value Theorem for `C^2` harmonic functions on open sets in `E N` (`N ≥ 2`). -/
private lemma mean_value_of_laplacian_eq_zero {N : ℕ} (hN : 2 ≤ N) {U : Set (E N)}
    (hU : IsOpen U) {u : E N → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hlap : ∀ x ∈ U, laplacian u x = 0) :
    HasMVPOn U u := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  refine ⟨hu.continuousOn, fun c hc R hR hcb => ?_⟩
  let M : ℝ → ℝ := fun r => ∫ w : sphere (0 : E N) 1, u (c + r • w.1) ∂(sphereProb N)
  let M' : ℝ → ℝ := fun r =>
    ∫ w : sphere (0 : E N) 1, fderiv ℝ u (c + r • w.1) w.1 ∂(sphereProb N)
  have hM0 : M 0 = u c := by
    simp [M]
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hdf_cont : ContinuousOn (fderiv ℝ u) U :=
    (hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn
  have hcb_comp : IsCompact (closedBall c R) := isCompact_closedBall c R
  obtain ⟨Bdf, hBdf⟩ := hcb_comp.exists_bound_of_continuousOn (hdf_cont.mono hcb)
  have hBdf_nn : 0 ≤ max Bdf 0 := le_max_right Bdf 0
  have hmem_cb : ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ w : sphere (0 : E N) 1,
      c + r • w.1 ∈ closedBall c R := by
    intro r hr w
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr.1, mem_sphere_zero_iff_norm.mp w.2, mul_one]
    exact hr.2
  have hM_cont : ContinuousOn M (Set.Icc 0 R) := by
    have huc := hcb_comp.uniformContinuousOn_of_continuous (hu.continuousOn.mono hcb)
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs hsr => ?_⟩
    have hint_s : Integrable (fun w : sphere (0 : E N) 1 => u (c + s • w.1)) (sphereProb N) := by
      have hc_s : Continuous (fun w : sphere (0 : E N) 1 => u (c + s • w.1)) :=
        (hu.continuousOn.mono hcb).comp_continuous
          (continuous_const.add (continuous_subtype_val.const_smul s)) (fun w => hmem_cb s hs w)
      exact hc_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_r : Integrable (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) (sphereProb N) := by
      have hc_r : Continuous (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) :=
        (hu.continuousOn.mono hcb).comp_continuous
          (continuous_const.add (continuous_subtype_val.const_smul r)) (fun w => hmem_cb r hr w)
      exact hc_r.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_eq]
    have hsub : M s - M r =
        ∫ w : sphere (0 : E N) 1, (u (c + s • w.1) - u (c + r • w.1)) ∂(sphereProb N) :=
      (MeasureTheory.integral_sub hint_s hint_r).symm
    rw [hsub]
    have hpt : ∀ w : sphere (0 : E N) 1, ‖u (c + s • w.1) - u (c + r • w.1)‖ ≤ ε / 2 := by
      intro w
      rw [← dist_eq_norm]
      exact (hδ_uc _ (hmem_cb s hs w) _ (hmem_cb r hr w) (by
        rw [dist_eq_norm]
        have hd : (c + s • w.1) - (c + r • w.1) = (s - r) • w.1 := by module
        rw [hd, norm_smul, mem_sphere_zero_iff_norm.mp w.2, mul_one, ← dist_eq_norm]
        exact hsr)).le
    have hle : ‖∫ w : sphere (0 : E N) 1, (u (c + s • w.1) - u (c + r • w.1)) ∂(sphereProb N)‖ ≤
        ∫ w : sphere (0 : E N) 1, ‖u (c + s • w.1) - u (c + r • w.1)‖ ∂(sphereProb N) :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hbound : (∫ w : sphere (0 : E N) 1, ‖u (c + s • w.1) - u (c + r • w.1)‖ ∂(sphereProb N)) ≤
        ε / 2 := by
      calc ∫ w : sphere (0 : E N) 1, ‖u (c + s • w.1) - u (c + r • w.1)‖ ∂(sphereProb N)
          ≤ ∫ _ : sphere (0 : E N) 1, (ε / 2) ∂(sphereProb N) :=
            MeasureTheory.integral_mono (hint_s.sub hint_r).norm (integrable_const _) hpt
        _ = ε / 2 := by simp
    have habs : |∫ w : sphere (0 : E N) 1, (u (c + s • w.1) - u (c + r • w.1)) ∂(sphereProb N)| ≤
        ε / 2 := by
      have h1 : |∫ w : sphere (0 : E N) 1, (u (c + s • w.1) - u (c + r • w.1)) ∂(sphereProb N)| ≤
          ∫ w : sphere (0 : E N) 1, ‖u (c + s • w.1) - u (c + r • w.1)‖ ∂(sphereProb N) := by
        simpa [Real.norm_eq_abs] using hle
      exact h1.trans hbound
    linarith
  have hM'_cont : ContinuousOn M' (Set.Ioo 0 R) := by
    have huc := hcb_comp.uniformContinuousOn_of_continuous (hdf_cont.mono hcb)
    rw [Metric.uniformContinuousOn_iff] at huc
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs hsr => ?_⟩
    have hcont_f : ∀ t ∈ Set.Ioo (0 : ℝ) R,
        Continuous (fun w : sphere (0 : E N) 1 => fderiv ℝ u (c + t • w.1) w.1) := by
      intro t ht
      have h1 : Continuous (fun w : sphere (0 : E N) 1 => fderiv ℝ u (c + t • w.1)) :=
        (hdf_cont.mono hcb).comp_continuous
          (continuous_const.add (continuous_subtype_val.const_smul t))
          (fun w => hmem_cb t ⟨ht.1.le, ht.2.le⟩ w)
      exact h1.clm_apply continuous_subtype_val
    have hint_s : Integrable (fun w : sphere (0 : E N) 1 => fderiv ℝ u (c + s • w.1) w.1) (sphereProb N) :=
      (hcont_f s hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_r : Integrable (fun w : sphere (0 : E N) 1 => fderiv ℝ u (c + r • w.1) w.1) (sphereProb N) :=
      (hcont_f r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_eq]
    have hsub : M' s - M' r =
        ∫ w : sphere (0 : E N) 1, (fderiv ℝ u (c + s • w.1) w.1 - fderiv ℝ u (c + r • w.1) w.1)
          ∂(sphereProb N) := (MeasureTheory.integral_sub hint_s hint_r).symm
    rw [hsub]
    have hpt : ∀ w : sphere (0 : E N) 1,
        ‖fderiv ℝ u (c + s • w.1) w.1 - fderiv ℝ u (c + r • w.1) w.1‖ ≤ ε / 2 := by
      intro w
      have hdiff : fderiv ℝ u (c + s • w.1) w.1 - fderiv ℝ u (c + r • w.1) w.1 =
          (fderiv ℝ u (c + s • w.1) - fderiv ℝ u (c + r • w.1)) w.1 := rfl
      rw [hdiff]
      calc ‖(fderiv ℝ u (c + s • w.1) - fderiv ℝ u (c + r • w.1)) w.1‖
          ≤ ‖fderiv ℝ u (c + s • w.1) - fderiv ℝ u (c + r • w.1)‖ * ‖w.1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = dist (fderiv ℝ u (c + s • w.1)) (fderiv ℝ u (c + r • w.1)) := by
            rw [mem_sphere_zero_iff_norm.mp w.2, mul_one, dist_eq_norm]
        _ ≤ ε / 2 := (hδ_uc _ (hmem_cb s ⟨hs.1.le, hs.2.le⟩ w) _ (hmem_cb r ⟨hr.1.le, hr.2.le⟩ w) (by
            rw [dist_eq_norm]
            have hd : (c + s • w.1) - (c + r • w.1) = (s - r) • w.1 := by module
            rw [hd, norm_smul, mem_sphere_zero_iff_norm.mp w.2, mul_one, ← dist_eq_norm]
            exact hsr)).le
    have hle : ‖∫ w : sphere (0 : E N) 1,
          (fderiv ℝ u (c + s • w.1) w.1 - fderiv ℝ u (c + r • w.1) w.1) ∂(sphereProb N)‖ ≤
        ε / 2 := by
      calc _ ≤ ∫ w : sphere (0 : E N) 1,
              ‖fderiv ℝ u (c + s • w.1) w.1 - fderiv ℝ u (c + r • w.1) w.1‖ ∂(sphereProb N) :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _ : sphere (0 : E N) 1, (ε / 2) ∂(sphereProb N) :=
            MeasureTheory.integral_mono (hint_s.sub hint_r).norm (integrable_const _) hpt
        _ = ε / 2 := by simp
    have : |∫ w : sphere (0 : E N) 1,
        (fderiv ℝ u (c + s • w.1) w.1 - fderiv ℝ u (c + r • w.1) w.1) ∂(sphereProb N)| ≤ ε / 2 := by
      simpa [Real.norm_eq_abs] using hle
    linarith
  have hM'_bdd : ∀ r ∈ Set.Ioo (0 : ℝ) R, |M' r| ≤ max Bdf 0 := by
    intro r hr
    have hcont_f : Continuous (fun w : sphere (0 : E N) 1 => fderiv ℝ u (c + r • w.1) w.1) :=
      ((hdf_cont.mono hcb).comp_continuous
        (continuous_const.add (continuous_subtype_val.const_smul r))
        (fun w => hmem_cb r ⟨hr.1.le, hr.2.le⟩ w)).clm_apply continuous_subtype_val
    have hint_f : Integrable (fun w : sphere (0 : E N) 1 => fderiv ℝ u (c + r • w.1) w.1) (sphereProb N) :=
      hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ w : sphere (0 : E N) 1, ‖fderiv ℝ u (c + r • w.1) w.1‖ ≤ max Bdf 0 := by
      intro w
      calc ‖fderiv ℝ u (c + r • w.1) w.1‖
          ≤ ‖fderiv ℝ u (c + r • w.1)‖ * ‖w.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ u (c + r • w.1)‖ := by rw [mem_sphere_zero_iff_norm.mp w.2, mul_one]
        _ ≤ max Bdf 0 := (hBdf _ (hmem_cb r ⟨hr.1.le, hr.2.le⟩ w)).trans (le_max_left _ _)
    calc |M' r| = ‖M' r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ w : sphere (0 : E N) 1, ‖fderiv ℝ u (c + r • w.1) w.1‖ ∂(sphereProb N) :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ : sphere (0 : E N) 1, max Bdf 0 ∂(sphereProb N) :=
          MeasureTheory.integral_mono hint_f.norm (integrable_const _) hpt
      _ = max Bdf 0 := by simp
  have hM_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) R, HasDerivAt M (M' r) r := by
    intro r hr
    have hs_nhds : Set.Ioo (0 : ℝ) R ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    have hmeas_F : ∀ᶠ t in 𝓝 r,
        AEStronglyMeasurable (fun w : sphere (0 : E N) 1 => u (c + t • w.1)) (sphereProb N) := by
      filter_upwards [hs_nhds] with t ht
      exact ((hu.continuousOn.mono hcb).comp_continuous
        (continuous_const.add (continuous_subtype_val.const_smul t))
        (fun w => hmem_cb t ⟨ht.1.le, ht.2.le⟩ w)).aestronglyMeasurable
    have hint_F : Integrable (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) (sphereProb N) :=
      ((hu.continuousOn.mono hcb).comp_continuous
        (continuous_const.add (continuous_subtype_val.const_smul r))
        (fun w => hmem_cb r ⟨hr.1.le, hr.2.le⟩ w)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmeas_F' : AEStronglyMeasurable
        (fun w : sphere (0 : E N) 1 => fderiv ℝ u (c + r • w.1) w.1) (sphereProb N) :=
      (((hdf_cont.mono hcb).comp_continuous
        (continuous_const.add (continuous_subtype_val.const_smul r))
        (fun w => hmem_cb r ⟨hr.1.le, hr.2.le⟩ w)).clm_apply
        continuous_subtype_val).aestronglyMeasurable
    have hdom : ∀ᵐ w ∂(sphereProb N), ∀ t ∈ Set.Ioo (0 : ℝ) R,
        ‖fderiv ℝ u (c + t • w.1) w.1‖ ≤ max Bdf 0 :=
      Filter.Eventually.of_forall fun w t ht => by
        calc ‖fderiv ℝ u (c + t • w.1) w.1‖
            ≤ ‖fderiv ℝ u (c + t • w.1)‖ * ‖w.1‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ u (c + t • w.1)‖ := by rw [mem_sphere_zero_iff_norm.mp w.2, mul_one]
          _ ≤ max Bdf 0 := (hBdf _ (hmem_cb t ⟨ht.1.le, ht.2.le⟩ w)).trans (le_max_left _ _)
    have hder : ∀ᵐ w ∂(sphereProb N), ∀ t ∈ Set.Ioo (0 : ℝ) R,
        HasDerivAt (fun s : ℝ => u (c + s • w.1)) (fderiv ℝ u (c + t • w.1) w.1) t :=
      Filter.Eventually.of_forall fun w t ht => by
        have hmemU : c + t • w.1 ∈ U := hcb (hmem_cb t ⟨ht.1.le, ht.2.le⟩ w)
        have hfu : HasFDerivAt u (fderiv ℝ u (c + t • w.1)) (c + t • w.1) :=
          ((hu1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hmemU)).hasFDerivAt
        have hline : HasDerivAt (fun s : ℝ => c + s • w.1) w.1 t := by
          have h1 : HasDerivAt (fun s : ℝ => c + s • w.1) (0 + (1 : ℝ) • w.1) t :=
            (hasDerivAt_const t c).add ((hasDerivAt_id t).smul_const w.1)
          convert h1 using 1
          simp
        exact hfu.comp_hasDerivAt t hline
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hmeas_F hint_F hmeas_F'
      hdom (integrable_const _) hder).2
  let g : ℝ → ℝ := fun r => r ^ (N - 1) * M' r
  have hg_cont : ContinuousOn g (Set.Ioo 0 R) :=
    (continuous_id.pow (N - 1)).continuousOn.mul hM'_cont
  have horth : ∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo 0 R →
      ∫ r in Set.Ioi (0 : ℝ), g r * deriv ψ r = 0 := by
    intro ψ hψ_cd hψ_comp hψ_supp
    have hts_sub : ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < R ∧ tsupport ψ ⊆ Set.Icc a b := by
      by_cases hne : (tsupport ψ).Nonempty
      · obtain ⟨a0, ha0_mem, ha0_min⟩ := hψ_comp.exists_isMinOn hne continuousOn_id
        obtain ⟨b0, hb0_mem, hb0_max⟩ := hψ_comp.exists_isMaxOn hne continuousOn_id
        have ha0_pos : 0 < a0 := (hψ_supp ha0_mem).1
        have hb0_lt : b0 < R := (hψ_supp hb0_mem).2
        have hab : a0 ≤ b0 := ha0_min hb0_mem
        refine ⟨a0 / 2, (b0 + R) / 2, half_pos ha0_pos, by linarith, by linarith, ?_⟩
        intro t ht
        have hlo : a0 ≤ t := ha0_min ht
        have hhi : t ≤ b0 := hb0_max ht
        exact ⟨by linarith, by linarith⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨R / 4, R / 2, by linarith, by linarith, by linarith, by rw [hne]; exact Set.empty_subset _⟩
    obtain ⟨a, b, ha_pos, hab, hb_lt, hts_Icc⟩ := hts_sub
    let v : E N → ℝ := fun y => ψ ‖y - c‖
    have hv_zero_near_c : ∀ y ∈ ball c a, v y = 0 := by
      intro y hy
      dsimp only [v]
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have h1 := (hts_Icc hm).1
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    have hv_cd : ContDiff ℝ 2 v := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y = c
      · rw [hy]
        have hev : v =ᶠ[𝓝 c] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self ha_pos)] with z hz
          exact hv_zero_near_c z hz
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact (laplacian_comp_norm hy hψ_cd.contDiffAt).1
    have hv_supp_cb : tsupport v ⊆ closedBall c b := by
      refine closure_minimal ?_ isClosed_closedBall
      intro y hy
      by_contra hnot
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      apply hy
      dsimp only [v]
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      linarith [(hts_Icc hm).2]
    have hv_comp : HasCompactSupport v :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c b)
        (subset_closure.trans hv_supp_cb)
    have hv_suppU : tsupport v ⊆ U :=
      hv_supp_cb.trans ((closedBall_subset_closedBall hb_lt.le).trans hcb)
    have hibp := box_ibp_laplacian hU hu hv_cd hv_comp hv_suppU
    have hL0 : ∫ y : E N, laplacian u y * v y = 0 := by
      refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ tsupport v
      · simp [hlap y (hv_suppU hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hR0 : ∫ y : E N, u y * laplacian v y = 0 := by linarith
    let Lψ : ℝ → ℝ := fun r => deriv (deriv ψ) r + (((N : ℝ) - 1) / r) * deriv ψ r
    have hlap_v_eq : ∀ x : E N, x ≠ 0 → laplacian v (c + x) = Lψ ‖x‖ := by
      intro x hx
      have hcx : c + x ≠ c := by simpa using hx
      have h1 := (laplacian_comp_norm (c := c) hcx hψ_cd.contDiffAt).2
      simpa [v, Lψ] using h1
    have hlap_v_zero_out : ∀ x : E N, ‖x‖ ∉ Set.Icc a b → laplacian v (c + x) = 0 := by
      intro x hx
      have hnot_ball : c + x ∉ closedBall c b ∨ c + x ∈ ball c a := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        rcases hx with hlt | hgt
        · right; rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hlt
        · left; rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, not_le]; exact hgt
      have hnhds0 : v =ᶠ[𝓝 (c + x)] fun _ => (0 : ℝ) := by
        rcases hnot_ball with hout | hin
        · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with z hz
          exact image_eq_zero_of_notMem_tsupport (fun hm => hz (hv_supp_cb hm))
        · filter_upwards [isOpen_ball.mem_nhds hin] with z hz
          exact hv_zero_near_c z hz
      have hzero_p : ∀ i : Fin N, pderiv i (pderiv i v) (c + x) = 0 := by
        intro i
        have hp1 : pderiv i v =ᶠ[𝓝 (c + x)] fun _ => (0 : ℝ) := by
          obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := _root_.mem_nhds_iff.mp hnhds0
          filter_upwards [hW_open.mem_nhds hW_mem] with z hz
          unfold pderiv
          have hline : Continuous (fun t : ℝ => z + t • stdBasis i) := by fun_prop
          have h0 : z + (0 : ℝ) • stdBasis i = z := by simp
          have hev : (fun t : ℝ => v (z + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
            filter_upwards [hline.continuousAt.eventually (h0.symm ▸ hW_open.mem_nhds hz)] with t ht
            exact hW_sub ht
          rw [hev.deriv_eq, deriv_const]
        change deriv (fun t : ℝ => pderiv i v ((c + x) + t • stdBasis i)) 0 = 0
        have hline : Continuous (fun t : ℝ => (c + x) + t • stdBasis i) := by fun_prop
        have h0 : (c + x) + (0 : ℝ) • stdBasis i = c + x := by simp
        have hev : (fun t : ℝ => pderiv i v ((c + x) + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)]
            fun _ => (0 : ℝ) := by
          filter_upwards [hline.continuousAt.eventually (h0.symm ▸ hp1)] with t ht
          exact ht
        rw [hev.deriv_eq, deriv_const]
      simp [laplacian, hzero_p]
    have hshift : ∫ x : E N, u (c + x) * laplacian v (c + x) = 0 := by
      rw [MeasureTheory.integral_add_left_eq_self (fun y => u y * laplacian v y) c]
      exact hR0
    have hint_shift : Integrable (fun x : E N => u (c + x) * laplacian v (c + x)) volume := by
      have hlap_cont : Continuous (laplacian v) := by
        refine continuous_finsetSum _ fun i _ => ?_
        exact continuousOn_univ.mp
          (contDiffOn_pderiv isOpen_univ (contDiffOn_pderiv isOpen_univ hv_cd.contDiffOn i) i).continuousOn
      have hcont_sh : Continuous (fun x : E N => u (c + x) * laplacian v (c + x)) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : ‖x‖ ≤ b
        · have hmemU : c + x ∈ U := hcb (by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith)
          have huc : ContinuousAt (fun z : E N => u (c + z)) x :=
            ContinuousAt.comp (hu.continuousOn.continuousAt (hU.mem_nhds hmemU)) (by fun_prop)
          exact huc.mul (hlap_cont.comp (continuous_const.add continuous_id)).continuousAt
        · have hopen_out : IsOpen {z : E N | b < ‖z‖} := isOpen_lt continuous_const continuous_norm
          have hev : (fun z : E N => u (c + z) * laplacian v (c + z)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_out.mem_nhds (not_le.mp hx)] with z hz
            simp [hlap_v_zero_out z (fun hm => not_le.mpr hz hm.2)]
          exact continuousAt_const.congr hev.symm
      have hcomp_sh : HasCompactSupport (fun x : E N => u (c + x) * laplacian v (c + x)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E N) b) fun x hx => by
          by_contra hnot
          rw [mem_closedBall_zero_iff, not_le] at hnot
          exact hx (by simp [hlap_v_zero_out x (fun hm => not_le.mpr hnot hm.2)])
      exact hcont_sh.integrable_of_hasCompactSupport hcomp_sh
    have hpol := integral_eq_polar hint_shift
    rw [hshift] at hpol
    have hC_pos : 0 < ((volume : Measure (E N)).toSphere Set.univ).toReal := by
      have hne0 : (volume : Measure (E N)).toSphere Set.univ ≠ 0 := by
        rw [Measure.toSphere_apply_univ]
        have hdim0 : Module.finrank ℝ (E N) ≠ 0 := by simp [NeZero.ne N]
        have hball : (volume : Measure (E N)) (ball 0 1) ≠ 0 :=
          (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)).ne'
        exact mul_ne_zero (by exact_mod_cast hdim0) hball
      exact ENNReal.toReal_pos hne0 (measure_ne_top _ _)
    have hrad0 : ∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) *
        (∫ w : sphere (0 : E N) 1, u (c + r • w.1) * laplacian v (c + r • w.1) ∂(sphereProb N)) = 0 := by
      rcases mul_eq_zero.mp hpol.symm with hC0 | hr0
      · linarith
      · exact hr0
    have hrad_simp : ∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) * (Lψ r * M r) = 0 := by
      conv_rhs => rw [← hrad0]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hinner_eq : (∫ w : sphere (0 : E N) 1,
          u (c + r • w.1) * laplacian v (c + r • w.1) ∂(sphereProb N)) = Lψ r * M r := by
        have hfn : (fun w : sphere (0 : E N) 1 => u (c + r • w.1) * laplacian v (c + r • w.1)) =
            fun w => Lψ r * u (c + r • w.1) := by
          funext w
          have hne : r • w.1 ≠ 0 := by
            intro h0
            have := congrArg norm h0
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2,
              mul_one, norm_zero] at this
            exact hr.ne' this
          rw [hlap_v_eq (r • w.1) hne, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
            mem_sphere_zero_iff_norm.mp w.2, mul_one, mul_comm]
        rw [hfn, MeasureTheory.integral_const_mul]
      exact congrArg (fun z => r ^ (N - 1) * z) hinner_eq.symm
    have hdψ_zero_out : ∀ r : ℝ, r ∉ Set.Icc a b → deriv ψ r = 0 := by
      intro r hr
      have hev : ψ =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with t ht
        exact image_eq_zero_of_notMem_tsupport (fun hm => ht (hts_Icc hm))
      rw [hev.deriv_eq, deriv_const]
    have hd2ψ_zero_out : ∀ r : ℝ, r ∉ Set.Icc a b → deriv (deriv ψ) r = 0 := by
      intro r hr
      have hev : deriv ψ =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with t ht
        exact hdψ_zero_out t ht
      rw [hev.deriv_eq, deriv_const]
    have hdψ_at_ab : deriv ψ a = 0 ∧ deriv ψ b = 0 := by
      have hdψ_cd1 : ContDiffOn ℝ 1 (deriv ψ) Set.univ := by
        simpa using hψ_cd.contDiffOn.deriv_of_isOpen isOpen_univ (m := 1) (by norm_num)
      have hcont_dψ : Continuous (deriv ψ) := continuousOn_univ.mp hdψ_cd1.continuousOn
      constructor
      · have hseq : Tendsto (fun k : ℕ => a - 1 / (k + 1 : ℝ)) atTop (𝓝 a) := by
          have h0 : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub h0
        have hval : (fun k : ℕ => deriv ψ (a - 1 / (k + 1 : ℝ))) = fun _ => (0 : ℝ) :=
          funext fun k => hdψ_zero_out _ (fun hm => by
            have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
            linarith [hm.1])
        have h1 := hcont_dψ.continuousAt.tendsto.comp hseq
        rw [show deriv ψ ∘ (fun k : ℕ => a - 1 / (k + 1 : ℝ)) = fun _ => (0 : ℝ) from hval] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      · have hseq : Tendsto (fun k : ℕ => b + 1 / (k + 1 : ℝ)) atTop (𝓝 b) := by
          have h0 : Tendsto (fun k : ℕ => 1 / (k + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        have hval : (fun k : ℕ => deriv ψ (b + 1 / (k + 1 : ℝ))) = fun _ => (0 : ℝ) :=
          funext fun k => hdψ_zero_out _ (fun hm => by
            have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
            linarith [hm.2])
        have h1 := hcont_dψ.continuousAt.tendsto.comp hseq
        rw [show deriv ψ ∘ (fun k : ℕ => b + 1 / (k + 1 : ℝ)) = fun _ => (0 : ℝ) from hval] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hLψ_out : ∀ r : ℝ, r ∉ Set.Icc a b → Lψ r = 0 := fun r hr => by
      simp [Lψ, hdψ_zero_out r hr, hd2ψ_zero_out r hr]
    have hIcc_sub_Ioi : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun r hr => lt_of_lt_of_le ha_pos hr.1
    have hIcc_sub_Ioo : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) R :=
      fun r hr => ⟨lt_of_lt_of_le ha_pos hr.1, lt_of_le_of_lt hr.2 hb_lt⟩
    have hrad_ab : ∫ r in a..b, r ^ (N - 1) * (Lψ r * M r) = 0 := by
      rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← hrad_simp, ← MeasureTheory.integral_indicator measurableSet_Icc,
          ← MeasureTheory.integral_indicator measurableSet_Ioi]
      congr 1; funext r
      by_cases hr : r ∈ Set.Icc a b
      · simp [Set.indicator_of_mem hr, Set.indicator_of_mem (hIcc_sub_Ioi hr)]
      · simp [Set.indicator_apply, hr, hLψ_out r hr]
    have hderiv_prod : ∀ r ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => t ^ (N - 1) * deriv ψ t * M t)
          (r ^ (N - 1) * (Lψ r * M r) + g r * deriv ψ r) r := by
      intro r hr
      rw [Set.uIcc_of_le hab.le] at hr
      have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr.1
      have hr_ioo : r ∈ Set.Ioo 0 R := hIcc_sub_Ioo hr
      have hpow : HasDerivAt (fun t : ℝ => t ^ (N - 1)) (((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) r :=
        hasDerivAt_pow (N - 1) r
      have hdψ1 : HasDerivAt (deriv ψ) (deriv (deriv ψ) r) r := by
        have hcd1 : ContDiff ℝ 1 (deriv ψ) :=
          contDiffOn_univ.mp (by simpa using hψ_cd.contDiffOn.deriv_of_isOpen isOpen_univ (m := 1) (by norm_num))
        exact (hcd1.differentiable one_ne_zero r).hasDerivAt
      have hA : HasDerivAt (fun t : ℝ => t ^ (N - 1) * deriv ψ t)
          ((((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) * deriv ψ r + r ^ (N - 1) * deriv (deriv ψ) r) r :=
        hpow.mul hdψ1
      have hB : HasDerivAt (fun t : ℝ => t ^ (N - 1) * deriv ψ t * M t)
          (((((N - 1 : ℕ) : ℝ) * r ^ (N - 1 - 1)) * deriv ψ r +
              r ^ (N - 1) * deriv (deriv ψ) r) * M r +
            (r ^ (N - 1) * deriv ψ r) * M' r) r :=
        hA.mul (hM_deriv r hr_ioo)
      convert hB using 1
      have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hpow_eq : r ^ (N - 1 - 1) = r ^ (N - 1) / r := by
        have hk : N - 1 = (N - 1 - 1) + 1 := by omega
        conv_rhs => rw [hk, pow_succ, mul_div_cancel_right₀ _ hr_pos.ne']
      simp only [Lψ, g]
      rw [hNcast, hpow_eq]
      field_simp [hr_pos.ne']
      ring
    have hdψ_cd1 : ContDiffOn ℝ 1 (deriv ψ) Set.univ := by
      simpa using hψ_cd.contDiffOn.deriv_of_isOpen isOpen_univ (m := 1) (by norm_num)
    have hdψ_cont : Continuous (deriv ψ) := continuousOn_univ.mp hdψ_cd1.continuousOn
    have hd2ψ_cont : Continuous (deriv (deriv ψ)) :=
      continuousOn_univ.mp (hdψ_cd1.deriv_of_isOpen isOpen_univ (m := 0) (by norm_num)).continuousOn
    have hLψ_cont : ContinuousOn Lψ (Set.Icc a b) := by
      refine hd2ψ_cont.continuousOn.add ?_
      exact (continuousOn_const.div continuousOn_id (fun r hr => (lt_of_lt_of_le ha_pos hr.1).ne')).mul
        hdψ_cont.continuousOn
    have hint1_ab : IntervalIntegrable (fun r => r ^ (N - 1) * (Lψ r * M r)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact (continuous_id.pow (N - 1)).continuousOn.mul
        (hLψ_cont.mul (hM_cont.mono (fun r hr => ⟨(lt_of_lt_of_le ha_pos hr.1).le, (lt_of_le_of_lt hr.2 hb_lt).le⟩)))
    have hint2_ab : IntervalIntegrable (fun r => g r * deriv ψ r) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab.le]
      exact (hg_cont.mono hIcc_sub_Ioo).mul hdψ_cont.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod (hint1_ab.add hint2_ab)
    rw [hdψ_at_ab.1, hdψ_at_ab.2] at hftc
    simp only [mul_zero, zero_mul, sub_self] at hftc
    rw [intervalIntegral.integral_add hint1_ab hint2_ab, hrad_ab, zero_add] at hftc
    have hIoi_eq : ∫ r in Set.Ioi (0 : ℝ), g r * deriv ψ r = ∫ r in a..b, g r * deriv ψ r := by
      rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Icc,
          ← MeasureTheory.integral_indicator measurableSet_Ioi]
      congr 1; funext r
      by_cases hr : r ∈ Set.Icc a b
      · simp [Set.indicator_of_mem hr, Set.indicator_of_mem (hIcc_sub_Ioi hr)]
      · simp [Set.indicator_apply, hr, hdψ_zero_out r hr]
    rw [hIoi_eq, hftc]
  have hconst := eq_const_of_integral_mul_deriv_eq_zero hg_cont horth
  have hM'_zero : ∀ r ∈ Set.Ioo (0 : ℝ) R, M' r = 0 := by
    intro r hr
    have hgr0 : g r = 0 := by
      by_contra hne
      have hpos : 0 < |g r| := abs_pos.mpr hne
      let ε : ℝ := min (min (r / 2) 1) (|g r| / (2 * (max Bdf 0 + 1)))
      have hε_pos : 0 < ε := lt_min (lt_min (half_pos hr.1) one_pos) (div_pos hpos (by positivity))
      have hε_lt_r : ε < r :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr.1)
      have hε_le_1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have hε_le_q : ε ≤ |g r| / (2 * (max Bdf 0 + 1)) := min_le_right _ _
      have hε_ioo : ε ∈ Set.Ioo 0 R := ⟨hε_pos, lt_trans hε_lt_r hr.2⟩
      have heq := hconst r hr ε hε_ioo
      have hbound : |g ε| ≤ ε * max Bdf 0 := by
        simp only [g, abs_mul, abs_pow, abs_of_pos hε_pos]
        have hpow_le : ε ^ (N - 1) ≤ ε := by
          have hk : 1 ≤ N - 1 := by omega
          calc ε ^ (N - 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le hε_le_1 hk
            _ = ε := pow_one ε
        exact mul_le_mul hpow_le (hM'_bdd ε hε_ioo) (abs_nonneg _) hε_pos.le
      have hden : 0 < 2 * (max Bdf 0 + 1) := by positivity
      have hmul_le : ε * (2 * (max Bdf 0 + 1)) ≤ |g r| := (le_div_iff₀ hden).mp hε_le_q
      rw [← heq] at hbound
      nlinarith
    have hrpow : r ^ (N - 1) ≠ 0 := pow_ne_zero _ hr.1.ne'
    exact (mul_eq_zero.mp hgr0).resolve_left hrpow
  by_contra hneq
  have hslope := exists_hasDerivAt_eq_slope M (fun _ => 0) hR hM_cont
    (fun r hr => by simpa [hM'_zero r hr] using hM_deriv r hr)
  obtain ⟨r, _, hr_eq⟩ := hslope
  have hMR : M R = M 0 := by
    have : (M R - M 0) / (R - 0) = 0 := hr_eq.symm
    rw [sub_zero, div_eq_zero_iff] at this
    rcases this with h1 | h2
    · linarith
    · linarith
  exact hneq (hM0.symm.trans hMR.symm)


/-- Poisson kernel on the unit ball of `E N` (works uniformly for all `N ≥ 2`). -/
private noncomputable def poissonKernel (N : ℕ) (ξ : E N) (w : sphere (0 : E N) 1) : ℝ :=
  (1 - ‖ξ‖ ^ 2) * (‖ξ - w.1‖ ^ 2) ^ (-(N : ℝ) / 2)

private lemma poissonKernel_pos {N : ℕ} {ξ : E N} (hξ : ‖ξ‖ < 1) (w : sphere (0 : E N) 1) :
    0 < poissonKernel N ξ w := by
  have h1 : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hne : ξ - w.1 ≠ 0 := by
    intro h0
    have heq : ξ = w.1 := sub_eq_zero.mp h0
    rw [heq, mem_sphere_zero_iff_norm.mp w.2] at hξ
    linarith
  have hq : 0 < ‖ξ - w.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact mul_pos h1 (Real.rpow_pos_of_pos hq _)

private lemma poissonKernel_zero {N : ℕ} (w : sphere (0 : E N) 1) :
    poissonKernel N 0 w = 1 := by
  simp [poissonKernel, mem_sphere_zero_iff_norm.mp w.2]

private lemma norm_sub_ge_of_mem_sphere {N : ℕ} (ξ : E N) (w : sphere (0 : E N) 1) :
    1 - ‖ξ‖ ≤ ‖ξ - w.1‖ := by
  have h := norm_sub_norm_le w.1 ξ
  rw [mem_sphere_zero_iff_norm.mp w.2, norm_sub_rev] at h
  linarith

/-- Explicit first Fréchet derivative of `ξ ↦ ‖ξ - c‖^2`. -/
private lemma hasFDerivAt_norm_sub_sq {N : ℕ} (ξ c : E N) :
    HasFDerivAt (fun y : E N => ‖y - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (ξ - c)) ξ := by
  have h1 : HasFDerivAt (fun y : E N => y - c) (ContinuousLinearMap.id ℝ (E N)) ξ :=
    (hasFDerivAt_id ξ).sub_const c
  have h2 := h1.inner ℝ h1
  have heq : (fun y : E N => ‖y - c‖ ^ 2) = fun y => inner ℝ (y - c) (y - c) := by
    funext y; exact (real_inner_self_eq_norm_sq (y - c)).symm
  rw [heq]
  exact h2.congr_fderiv (by
    ext v
    simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v (ξ - c)]
    ring)

/-- Explicit first derivative of `ξ ↦ poissonKernel N ξ w` away from `w.1`. -/
private noncomputable def poissonKernelD1 (N : ℕ) (ξ : E N) (w : sphere (0 : E N) 1) :
    E N →L[ℝ] ℝ :=
  (-2 * (‖ξ - w.1‖ ^ 2) ^ (-(N : ℝ) / 2)) • innerSL ℝ ξ +
    (-(N : ℝ) * (1 - ‖ξ‖ ^ 2) * (‖ξ - w.1‖ ^ 2) ^ (-(N : ℝ) / 2 - 1)) • innerSL ℝ (ξ - w.1)

private lemma hasFDerivAt_poissonKernel {N : ℕ} {ξ : E N} {w : sphere (0 : E N) 1}
    (hne : ξ ≠ w.1) :
    HasFDerivAt (fun y : E N => poissonKernel N y w) (poissonKernelD1 N ξ w) ξ := by
  have hq_pos : 0 < ‖ξ - w.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have h0 : HasFDerivAt (fun y : E N => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ ξ) ξ := by
    have h := hasFDerivAt_norm_sub_sq ξ (0 : E N)
    have hfn : (fun y : E N => ‖y‖ ^ 2) = fun y => ‖y - (0 : E N)‖ ^ 2 := by funext y; simp
    rw [hfn]
    exact h.congr_fderiv (by simp)
  have ha : HasFDerivAt (fun y : E N => 1 - ‖y‖ ^ 2) (-((2 : ℝ) • innerSL ℝ ξ)) ξ :=
    ((hasFDerivAt_const (1 : ℝ) ξ).sub h0).congr_fderiv (by ext v; simp)
  have hq : HasFDerivAt (fun y : E N => ‖y - w.1‖ ^ 2) ((2 : ℝ) • innerSL ℝ (ξ - w.1)) ξ :=
    hasFDerivAt_norm_sub_sq ξ w.1
  have hrp : HasDerivAt (fun s : ℝ => s ^ (-(N : ℝ) / 2))
      ((-(N : ℝ) / 2) * (‖ξ - w.1‖ ^ 2) ^ (-(N : ℝ) / 2 - 1)) (‖ξ - w.1‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
  have hg : HasFDerivAt (fun y : E N => (‖y - w.1‖ ^ 2) ^ (-(N : ℝ) / 2))
      (((-(N : ℝ) / 2) * (‖ξ - w.1‖ ^ 2) ^ (-(N : ℝ) / 2 - 1)) •
        ((2 : ℝ) • innerSL ℝ (ξ - w.1))) ξ := by
    exact hrp.comp_hasFDerivAt ξ hq
  exact (ha.mul hg).congr_fderiv (by ext v; simp [poissonKernelD1]; ring)

private lemma poissonKernelD1_zero {N : ℕ} (w : sphere (0 : E N) 1) :
    poissonKernelD1 N 0 w = (N : ℝ) • innerSL ℝ w.1 := by
  ext v
  simp [poissonKernelD1, mem_sphere_zero_iff_norm.mp w.2]

/-- Explicit gradient of the `i`-th directional derivative `ξ ↦ poissonKernelD1 N ξ w (stdBasis i)`. -/
private noncomputable def poissonKernelD1CoordGrad (N : ℕ) (ξ : E N) (w : sphere (0 : E N) 1)
    (i : Fin N) : E N →L[ℝ] ℝ :=
  let α : ℝ := -(N : ℝ) / 2
  let q : ℝ := ‖ξ - w.1‖ ^ 2
  let pi : E N →L[ℝ] ℝ := EuclideanSpace.proj i
  ((-4 * α * q ^ (α - 1) * ξ i) • innerSL ℝ (ξ - w.1) + (-2 * q ^ α) • pi) +
    (((2 * (N : ℝ) * q ^ (α - 1) * (ξ i - w.1 i)) • innerSL ℝ ξ +
      (-(N : ℝ) * (1 - ‖ξ‖ ^ 2) * (2 * (α - 1) * q ^ (α - 2)) * (ξ i - w.1 i)) •
        innerSL ℝ (ξ - w.1)) +
      (-(N : ℝ) * (1 - ‖ξ‖ ^ 2) * q ^ (α - 1)) • pi)

private lemma hasFDerivAt_poissonKernelD1_coord {N : ℕ} {ξ : E N} {w : sphere (0 : E N) 1}
    (hne : ξ ≠ w.1) (i : Fin N) :
    HasFDerivAt (fun y : E N => poissonKernelD1 N y w (stdBasis i))
      (poissonKernelD1CoordGrad N ξ w i) ξ := by
  have hq_pos : 0 < ‖ξ - w.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hq : HasFDerivAt (fun y : E N => ‖y - w.1‖ ^ 2) ((2 : ℝ) • innerSL ℝ (ξ - w.1)) ξ :=
    hasFDerivAt_norm_sub_sq ξ w.1
  have h0 : HasFDerivAt (fun y : E N => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ ξ) ξ := by
    have h := hasFDerivAt_norm_sub_sq ξ (0 : E N)
    have hfn : (fun y : E N => ‖y‖ ^ 2) = fun y => ‖y - (0 : E N)‖ ^ 2 := by funext y; simp
    rw [hfn]
    exact h.congr_fderiv (by simp)
  have ha : HasFDerivAt (fun y : E N => 1 - ‖y‖ ^ 2) (-((2 : ℝ) • innerSL ℝ ξ)) ξ :=
    ((hasFDerivAt_const (1 : ℝ) ξ).sub h0).congr_fderiv (by ext v; simp)
  let α : ℝ := -(N : ℝ) / 2
  have hqa : HasFDerivAt (fun y : E N => (‖y - w.1‖ ^ 2) ^ α)
      ((α * (‖ξ - w.1‖ ^ 2) ^ (α - 1)) • ((2 : ℝ) • innerSL ℝ (ξ - w.1))) ξ := by
    exact (Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')).comp_hasFDerivAt ξ hq
  have hc1 : HasFDerivAt (fun y : E N => -2 * (‖y - w.1‖ ^ 2) ^ α)
      ((-4 * α * (‖ξ - w.1‖ ^ 2) ^ (α - 1)) • innerSL ℝ (ξ - w.1)) ξ :=
    (hqa.const_mul (-2 : ℝ)).congr_fderiv (by ext v; simp; ring)
  have hqa1 : HasFDerivAt (fun y : E N => (‖y - w.1‖ ^ 2) ^ (α - 1))
      (((α - 1) * (‖ξ - w.1‖ ^ 2) ^ (α - 2)) • ((2 : ℝ) • innerSL ℝ (ξ - w.1))) ξ := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ (α - 1))
        ((α - 1) * (‖ξ - w.1‖ ^ 2) ^ ((α - 1) - 1)) (‖ξ - w.1‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    have h2 : (α - 1) - 1 = α - 2 := by ring
    rw [h2] at h1
    exact h1.comp_hasFDerivAt ξ hq
  have hc2 : HasFDerivAt (fun y : E N => -(N : ℝ) * (1 - ‖y‖ ^ 2) * (‖y - w.1‖ ^ 2) ^ (α - 1))
      ((2 * (N : ℝ) * (‖ξ - w.1‖ ^ 2) ^ (α - 1)) • innerSL ℝ ξ +
        (-(N : ℝ) * (1 - ‖ξ‖ ^ 2) * (2 * (α - 1) * (‖ξ - w.1‖ ^ 2) ^ (α - 2))) •
          innerSL ℝ (ξ - w.1)) ξ :=
    ((ha.const_mul (-(N : ℝ))).mul hqa1).congr_fderiv (by ext v; simp; ring)
  have hpi : HasFDerivAt (fun y : E N => y i) (EuclideanSpace.proj i : E N →L[ℝ] ℝ) ξ :=
    (EuclideanSpace.proj i : E N →L[ℝ] ℝ).hasFDerivAt
  have hpi_sub : HasFDerivAt (fun y : E N => y i - w.1 i)
      (EuclideanSpace.proj i : E N →L[ℝ] ℝ) ξ := hpi.sub_const (w.1 i)
  have hfun : (fun y : E N => poissonKernelD1 N y w (stdBasis i)) =
      fun y => (-2 * (‖y - w.1‖ ^ 2) ^ α) * (y i) +
        (-(N : ℝ) * (1 - ‖y‖ ^ 2) * (‖y - w.1‖ ^ 2) ^ (α - 1)) * (y i - w.1 i) := by
    funext y
    have hinner_std : ∀ z : E N, inner ℝ z (stdBasis i) = z i := by
      intro z
      rw [PiLp.inner_apply]
      simp [stdBasis]
    simp only [poissonKernelD1, α, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      hinner_std]
    rfl
  rw [hfun]
  exact ((hc1.mul hpi).add (hc2.mul hpi_sub)).congr_fderiv (by
    ext v
    simp [poissonKernelD1CoordGrad]
    ring)

/-- `poissonKernel N · w` is harmonic away from `w.1`. -/
private lemma laplacian_poissonKernel {N : ℕ} {ξ : E N} {w : sphere (0 : E N) 1}
    (hne : ξ ≠ w.1) :
    laplacian (fun y => poissonKernel N y w) ξ = 0 := by
  have hq_pos : 0 < ‖ξ - w.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hopen : IsOpen ({w.1}ᶜ : Set (E N)) := isOpen_ne
  let α : ℝ := -(N : ℝ) / 2
  have ha_cd : ContDiffOn ℝ 2 (fun y : E N => 1 - ‖y‖ ^ 2) ({w.1}ᶜ : Set (E N)) := by
    have hfun : (fun y : E N => 1 - ‖y‖ ^ 2) = fun y => 1 - ∑ j : Fin N, (y j) ^ 2 := by
      funext y
      have h0 := norm_sub_sq_eq_sum y (0 : E N)
      simp at h0
      rw [h0]
    rw [hfun]
    exact (contDiff_const.sub (ContDiff.sum fun j _ =>
      ((EuclideanSpace.proj j : E N →L[ℝ] ℝ).contDiff).pow 2)).contDiffOn
  have hg_cd : ContDiffOn ℝ 2 (fun y : E N => (‖y - w.1‖ ^ 2) ^ α) ({w.1}ᶜ : Set (E N)) := by
    intro y hy
    have hqy : ‖y - w.1‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))).ne'
    have hsq : ContDiffAt ℝ 2 (fun z : E N => ‖z - w.1‖ ^ 2) y := by
      have hfun : (fun z : E N => ‖z - w.1‖ ^ 2) = fun z => ∑ j : Fin N, (z j - w.1 j) ^ 2 :=
        funext fun z => norm_sub_sq_eq_sum z w.1
      rw [hfun]
      exact (ContDiff.sum fun j _ =>
        (((EuclideanSpace.proj j : E N →L[ℝ] ℝ).contDiff).sub contDiff_const).pow 2).contDiffAt
    exact (hsq.rpow_const_of_ne hqy).contDiffWithinAt
  have hmul := laplacian_mul hopen ha_cd hg_cd hne
  change laplacian (fun y => (1 - ‖y‖ ^ 2) * (‖y - w.1‖ ^ 2) ^ α) ξ = 0
  rw [hmul]
  have hpa : ∀ i : Fin N, pderiv i (fun y : E N => 1 - ‖y‖ ^ 2) ξ = -2 * ξ i := by
    intro i
    have h0 : HasDerivAt (fun t : ℝ => 1 - ‖(ξ + t • stdBasis i) - (0 : E N)‖ ^ 2)
        (0 - 2 * (ξ i - (0 : E N) i)) 0 :=
      (hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_norm_sub_sq_coord ξ 0 i)
    have h1 : HasDerivAt (fun t : ℝ => 1 - ‖ξ + t • stdBasis i‖ ^ 2) (-2 * ξ i) 0 := by
      convert h0 using 1
      · funext t; simp
      · simp
    rw [pderiv, h1.deriv]
  have hlapa : laplacian (fun y : E N => 1 - ‖y‖ ^ 2) ξ = -2 * (N : ℝ) := by
    have h1 := laplacian_comp_norm_sq (φ := fun s => 1 - s) (c := (0 : E N)) (x := ξ)
      (contDiff_const.sub contDiff_id).contDiffAt
    have hd1 : deriv (fun s : ℝ => 1 - s) (‖ξ - 0‖ ^ 2) = -1 := by
      have h : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) (‖ξ - 0‖ ^ 2) :=
        (hasDerivAt_const (‖ξ - 0‖ ^ 2) (1 : ℝ)).sub (hasDerivAt_id (‖ξ - 0‖ ^ 2))
      rw [h.deriv]; ring
    have hd2 : deriv (deriv (fun s : ℝ => 1 - s)) (‖ξ - 0‖ ^ 2) = 0 := by
      have hfn : deriv (fun s : ℝ => 1 - s) = fun _ => (-1 : ℝ) := by
        funext s
        have h : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) s :=
          (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
        rw [h.deriv]; ring
      rw [hfn, deriv_const]
    have hfun : (fun y : E N => 1 - ‖y‖ ^ 2) = fun y => 1 - ‖y - (0 : E N)‖ ^ 2 := by
      funext y; simp
    rw [hfun, h1, hd1, hd2]
    ring
  have hpg : ∀ i : Fin N,
      pderiv i (fun y : E N => (‖y - w.1‖ ^ 2) ^ α) ξ =
        2 * α * (ξ i - w.1 i) * (‖ξ - w.1‖ ^ 2) ^ (α - 1) := by
    intro i
    have h0 : ‖(ξ + (0 : ℝ) • stdBasis i) - w.1‖ ^ 2 = ‖ξ - w.1‖ ^ 2 := by simp
    have hrp : HasDerivAt (fun s : ℝ => s ^ α) (α * (‖ξ - w.1‖ ^ 2) ^ (α - 1))
        (‖(ξ + (0 : ℝ) • stdBasis i) - w.1‖ ^ 2) := by
      rw [h0]; exact Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
    have hcomp : HasDerivAt (fun t : ℝ => (‖(ξ + t • stdBasis i) - w.1‖ ^ 2) ^ α)
        (α * (‖ξ - w.1‖ ^ 2) ^ (α - 1) * (2 * (ξ i - w.1 i))) 0 := by
      exact HasDerivAt.comp (0 : ℝ) hrp (hasDerivAt_norm_sub_sq_coord ξ w.1 i)
    rw [pderiv, hcomp.deriv]
    ring
  have hlapg : laplacian (fun y : E N => (‖y - w.1‖ ^ 2) ^ α) ξ =
      2 * (N : ℝ) * (‖ξ - w.1‖ ^ 2) ^ (α - 1) := by
    have hφ : ContDiffAt ℝ 2 (fun s : ℝ => s ^ α) (‖ξ - w.1‖ ^ 2) :=
      Real.contDiffAt_rpow_const (Or.inl hq_pos.ne')
    rw [laplacian_comp_norm_sq hφ]
    have hd1 : deriv (fun s : ℝ => s ^ α) (‖ξ - w.1‖ ^ 2) = α * (‖ξ - w.1‖ ^ 2) ^ (α - 1) :=
      (Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')).deriv
    have hd1_ev : deriv (fun s : ℝ => s ^ α) =ᶠ[𝓝 (‖ξ - w.1‖ ^ 2)]
        fun s => α * s ^ (α - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hq_pos] with s hs
      exact (Real.hasDerivAt_rpow_const (Or.inl hs.ne')).deriv
    have hd2 : deriv (deriv (fun s : ℝ => s ^ α)) (‖ξ - w.1‖ ^ 2) =
        α * (α - 1) * (‖ξ - w.1‖ ^ 2) ^ (α - 2) := by
      rw [hd1_ev.deriv_eq]
      have h1 : HasDerivAt (fun s : ℝ => s ^ (α - 1))
          ((α - 1) * (‖ξ - w.1‖ ^ 2) ^ ((α - 1) - 1)) (‖ξ - w.1‖ ^ 2) :=
        Real.hasDerivAt_rpow_const (Or.inl hq_pos.ne')
      have h2 := h1.const_mul α
      rw [h2.deriv]
      have hexp : (α - 1) - 1 = α - 2 := by ring
      rw [hexp]; ring
    rw [hd1, hd2]
    have hq_rpow : ‖ξ - w.1‖ ^ 2 * (‖ξ - w.1‖ ^ 2) ^ (α - 2) = (‖ξ - w.1‖ ^ 2) ^ (α - 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (‖ξ - w.1‖ ^ 2)]
      rw [← Real.rpow_add hq_pos]
      congr 1; ring
    calc 2 * (N : ℝ) * (α * (‖ξ - w.1‖ ^ 2) ^ (α - 1)) +
          4 * ‖ξ - w.1‖ ^ 2 * (α * (α - 1) * (‖ξ - w.1‖ ^ 2) ^ (α - 2))
        = (2 * (N : ℝ) * α) * (‖ξ - w.1‖ ^ 2) ^ (α - 1) +
            4 * α * (α - 1) * (‖ξ - w.1‖ ^ 2 * (‖ξ - w.1‖ ^ 2) ^ (α - 2)) := by ring
      _ = (2 * (N : ℝ) * α + 4 * α * (α - 1)) * (‖ξ - w.1‖ ^ 2) ^ (α - 1) := by
          rw [hq_rpow]; ring
      _ = 2 * (N : ℝ) * (‖ξ - w.1‖ ^ 2) ^ (α - 1) := by
          simp only [α]; ring
  rw [hlapa, hlapg]
  simp_rw [hpa, hpg]
  have hq_rpow1 : (‖ξ - w.1‖ ^ 2) ^ α = ‖ξ - w.1‖ ^ 2 * (‖ξ - w.1‖ ^ 2) ^ (α - 1) := by
    conv_rhs => arg 1; rw [← Real.rpow_one (‖ξ - w.1‖ ^ 2)]
    rw [← Real.rpow_add hq_pos]
    congr 1; ring
  have hsum_id : ∑ i : Fin N, (-2 * ξ i) * (2 * α * (ξ i - w.1 i) * (‖ξ - w.1‖ ^ 2) ^ (α - 1)) =
      (2 * (N : ℝ) * (∑ i : Fin N, ξ i * (ξ i - w.1 i))) * (‖ξ - w.1‖ ^ 2) ^ (α - 1) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [α]; ring
  rw [hsum_id, hq_rpow1]
  have hnorm_sum : -‖ξ - w.1‖ ^ 2 + 2 * (∑ i : Fin N, ξ i * (ξ i - w.1 i)) + (1 - ‖ξ‖ ^ 2) = 0 := by
    rw [norm_sub_sq_eq_sum]
    have hξ2 : ‖ξ‖ ^ 2 = ∑ i : Fin N, (ξ i) ^ 2 := by simpa using norm_sub_sq_eq_sum ξ 0
    have hw2 : (1 : ℝ) = ∑ i : Fin N, (w.1 i) ^ 2 := by
      have h1 := norm_sub_sq_eq_sum w.1 0
      rw [sub_zero, mem_sphere_zero_iff_norm.mp w.2, one_pow] at h1
      simpa using h1
    have hdiff1 : 1 - ‖ξ‖ ^ 2 = (∑ i : Fin N, (w.1 i) ^ 2) - ∑ i : Fin N, (ξ i) ^ 2 := by
      linarith
    rw [hdiff1]
    have hcomb : -(∑ i : Fin N, (ξ i - w.1 i) ^ 2) +
        2 * (∑ i : Fin N, ξ i * (ξ i - w.1 i)) +
        ((∑ i : Fin N, (w.1 i) ^ 2) - ∑ i : Fin N, (ξ i) ^ 2) =
        ∑ i : Fin N, (-(ξ i - w.1 i) ^ 2 + 2 * (ξ i * (ξ i - w.1 i)) + ((w.1 i) ^ 2 - (ξ i) ^ 2)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hcomb]
    refine Finset.sum_eq_zero fun i _ => by ring
  calc (-2 * (N : ℝ)) * (‖ξ - w.1‖ ^ 2 * (‖ξ - w.1‖ ^ 2) ^ (α - 1)) +
        2 * ((2 * (N : ℝ) * ∑ i : Fin N, ξ i * (ξ i - w.1 i)) * (‖ξ - w.1‖ ^ 2) ^ (α - 1)) +
        (1 - ‖ξ‖ ^ 2) * (2 * (N : ℝ) * (‖ξ - w.1‖ ^ 2) ^ (α - 1))
      = 2 * (N : ℝ) * (-‖ξ - w.1‖ ^ 2 + 2 * (∑ i : Fin N, ξ i * (ξ i - w.1 i)) + (1 - ‖ξ‖ ^ 2)) *
          (‖ξ - w.1‖ ^ 2) ^ (α - 1) := by ring
    _ = 0 := by rw [hnorm_sum]; ring

/-- Relation between second directional derivative and second Fréchet derivative. -/
private lemma pderiv_pderiv_eq_fderiv2 {N : ℕ} {U : Set (E N)} (hU : IsOpen U) {u : E N → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {x : E N} (hx : x ∈ U) (i : Fin N) :
    pderiv i (pderiv i u) x = fderiv ℝ (fderiv ℝ u) x (stdBasis i) (stdBasis i) := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hcongr : pderiv i u =ᶠ[𝓝 x] fun y => fderiv ℝ u y (stdBasis i) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact pderiv_eq_fderiv ((hu1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)) i
  have hfeq : pderiv i (pderiv i u) x = pderiv i (fun y => fderiv ℝ u y (stdBasis i)) x := by
    change deriv (fun t : ℝ => pderiv i u (x + t • stdBasis i)) 0 =
      deriv (fun t : ℝ => fderiv ℝ u (x + t • stdBasis i) (stdBasis i)) 0
    apply Filter.EventuallyEq.deriv_eq
    have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
    have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
    exact hline.continuousAt.eventually (h0.symm ▸ hcongr)
  rw [hfeq]
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (((hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hx))
  have happ : HasFDerivAt (fun y => fderiv ℝ u y (stdBasis i))
      ((ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).hasFDerivAt.comp x hdf.hasFDerivAt
  rw [pderiv_eq_fderiv happ.differentiableAt i, happ.fderiv]
  rfl

/-- Poisson integral on the unit ball of `E N` for a boundary function `f` on `sphere 0 1`. -/
private noncomputable def unitPoisson (N : ℕ) (f : sphere (0 : E N) 1 → ℝ) (ξ : E N) : ℝ :=
  ∫ w : sphere (0 : E N) 1, poissonKernel N ξ w * f w ∂(sphereProb N)

/-- Continuity of `poissonKernelD1` on `ball 0 1 × sphere 0 1`. -/
private lemma continuousOn_poissonKernelD1 (N : ℕ) :
    ContinuousOn (fun p : E N × sphere (0 : E N) 1 => poissonKernelD1 N p.1 p.2)
      (ball (0 : E N) 1 ×ˢ Set.univ) := by
  have hne : ∀ p ∈ ball (0 : E N) 1 ×ˢ (Set.univ : Set (sphere (0 : E N) 1)),
      ‖p.1 - p.2.1‖ ^ 2 ≠ 0 := by
    intro p hp
    have hlt : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp.1
    have hge := norm_sub_ge_of_mem_sphere p.1 p.2
    have hpos : 0 < ‖p.1 - p.2.1‖ := by linarith
    exact (sq_pos_of_pos hpos).ne'
  have hq_cont : Continuous (fun p : E N × sphere (0 : E N) 1 => ‖p.1 - p.2.1‖ ^ 2) := by
    have h1 : Continuous (fun p : E N × sphere (0 : E N) 1 => p.1 - p.2.1) :=
      continuous_fst.sub (continuous_subtype_val.comp continuous_snd)
    exact h1.norm.pow 2
  have hI : Continuous (fun x : E N => (innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ) x) :=
    (innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ).continuous
  have hc1 : ContinuousOn (fun p : E N × sphere (0 : E N) 1 =>
      -2 * (‖p.1 - p.2.1‖ ^ 2) ^ (-(N : ℝ) / 2)) (ball (0 : E N) 1 ×ˢ Set.univ) :=
    continuousOn_const.mul (hq_cont.continuousOn.rpow_const fun p hp => Or.inl (hne p hp))
  have hc2 : ContinuousOn (fun p : E N × sphere (0 : E N) 1 =>
      -(N : ℝ) * (1 - ‖p.1‖ ^ 2) * (‖p.1 - p.2.1‖ ^ 2) ^ (-(N : ℝ) / 2 - 1))
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuous_fst.norm.pow 2).continuousOn)).mul
      (hq_cont.continuousOn.rpow_const fun p hp => Or.inl (hne p hp))
  exact (hc1.smul (hI.comp continuous_fst).continuousOn).add
    (hc2.smul (hI.comp (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))).continuousOn)

/-- Continuity of `poissonKernelD1CoordGrad` on `ball 0 1 × sphere 0 1`. -/
private lemma continuousOn_poissonKernelD1CoordGrad (N : ℕ) (i : Fin N) :
    ContinuousOn (fun p : E N × sphere (0 : E N) 1 => poissonKernelD1CoordGrad N p.1 p.2 i)
      (ball (0 : E N) 1 ×ˢ Set.univ) := by
  have hne : ∀ p ∈ ball (0 : E N) 1 ×ˢ (Set.univ : Set (sphere (0 : E N) 1)),
      ‖p.1 - p.2.1‖ ^ 2 ≠ 0 := by
    intro p hp
    have hlt : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp.1
    have hge := norm_sub_ge_of_mem_sphere p.1 p.2
    have hpos : 0 < ‖p.1 - p.2.1‖ := by linarith
    exact (sq_pos_of_pos hpos).ne'
  have hq_cont : Continuous (fun p : E N × sphere (0 : E N) 1 => ‖p.1 - p.2.1‖ ^ 2) :=
    (continuous_fst.sub (continuous_subtype_val.comp continuous_snd)).norm.pow 2
  have hI : Continuous (fun x : E N => (innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ) x) :=
    (innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ).continuous
  let α : ℝ := -(N : ℝ) / 2
  have hrp0 : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => (‖p.1 - p.2.1‖ ^ 2) ^ α)
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    hq_cont.continuousOn.rpow_const fun p hp => Or.inl (hne p hp)
  have hrp1 : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => (‖p.1 - p.2.1‖ ^ 2) ^ (α - 1))
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    hq_cont.continuousOn.rpow_const fun p hp => Or.inl (hne p hp)
  have hrp2 : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => (‖p.1 - p.2.1‖ ^ 2) ^ (α - 2))
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    hq_cont.continuousOn.rpow_const fun p hp => Or.inl (hne p hp)
  have hLξ : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => innerSL ℝ p.1)
      (ball (0 : E N) 1 ×ˢ Set.univ) := (hI.comp continuous_fst).continuousOn
  have hLξw : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => innerSL ℝ (p.1 - p.2.1))
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    (hI.comp (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))).continuousOn
  have hpi_ξ : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => p.1 i)
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    ((EuclideanSpace.proj i : E N →L[ℝ] ℝ).continuous.comp continuous_fst).continuousOn
  have hpi_w : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => p.2.1 i)
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    ((EuclideanSpace.proj i : E N →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).continuousOn
  have h1m : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => 1 - ‖p.1‖ ^ 2)
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    continuousOn_const.sub (continuous_fst.norm.pow 2).continuousOn
  have ht1 : ContinuousOn (fun p : E N × sphere (0 : E N) 1 =>
      (-4 * α * (‖p.1 - p.2.1‖ ^ 2) ^ (α - 1) * p.1 i) • innerSL ℝ (p.1 - p.2.1) +
        (-2 * (‖p.1 - p.2.1‖ ^ 2) ^ α) • (EuclideanSpace.proj i : E N →L[ℝ] ℝ))
      (ball (0 : E N) 1 ×ˢ Set.univ) :=
    (((continuousOn_const.mul hrp1).mul hpi_ξ).smul hLξw).add
      ((continuousOn_const.mul hrp0).smul continuousOn_const)
  have ht2 : ContinuousOn (fun p : E N × sphere (0 : E N) 1 =>
      ((2 * (N : ℝ) * (‖p.1 - p.2.1‖ ^ 2) ^ (α - 1) * (p.1 i - p.2.1 i)) • innerSL ℝ p.1 +
        (-(N : ℝ) * (1 - ‖p.1‖ ^ 2) * (2 * (α - 1) * (‖p.1 - p.2.1‖ ^ 2) ^ (α - 2)) *
          (p.1 i - p.2.1 i)) • innerSL ℝ (p.1 - p.2.1)) +
        (-(N : ℝ) * (1 - ‖p.1‖ ^ 2) * (‖p.1 - p.2.1‖ ^ 2) ^ (α - 1)) •
          (EuclideanSpace.proj i : E N →L[ℝ] ℝ)) (ball (0 : E N) 1 ×ˢ Set.univ) :=
    ((((continuousOn_const.mul hrp1).mul (hpi_ξ.sub hpi_w)).smul hLξ).add
      ((((continuousOn_const.mul h1m).mul (continuousOn_const.mul hrp2)).mul
        (hpi_ξ.sub hpi_w)).smul hLξw)).add
      (((continuousOn_const.mul h1m).mul hrp1).smul continuousOn_const)
  exact ht1.add ht2

/-- Second directional derivative of `poissonKernel N · w` matches `poissonKernelD1CoordGrad`. -/
private lemma poissonKernel_pderiv2_eq_grad {N : ℕ} {ξ : E N} (hξ : ξ ∈ ball (0 : E N) 1)
    (w : sphere (0 : E N) 1) (i : Fin N) :
    pderiv i (pderiv i (fun y => poissonKernel N y w)) ξ =
      poissonKernelD1CoordGrad N ξ w i (stdBasis i) := by
  have hne : ∀ y ∈ ball (0 : E N) 1, y ≠ w.1 := by
    intro y hy heq
    rw [mem_ball_zero_iff, heq, mem_sphere_zero_iff_norm.mp w.2] at hy
    linarith
  have hcongr : pderiv i (fun y => poissonKernel N y w) =ᶠ[𝓝 ξ]
      fun y => poissonKernelD1 N y w (stdBasis i) := by
    filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    have hfd := hasFDerivAt_poissonKernel (hne y hy)
    rw [pderiv_eq_fderiv hfd.differentiableAt i, hfd.fderiv]
  have hfeq : pderiv i (pderiv i (fun y => poissonKernel N y w)) ξ =
      pderiv i (fun y => poissonKernelD1 N y w (stdBasis i)) ξ := by
    change deriv (fun t : ℝ => pderiv i (fun y => poissonKernel N y w) (ξ + t • stdBasis i)) 0 =
      deriv (fun t : ℝ => poissonKernelD1 N (ξ + t • stdBasis i) w (stdBasis i)) 0
    apply Filter.EventuallyEq.deriv_eq
    have hline : Continuous (fun t : ℝ => ξ + t • stdBasis i) := by fun_prop
    have h0 : ξ + (0 : ℝ) • stdBasis i = ξ := by simp
    exact hline.continuousAt.eventually (h0.symm ▸ hcongr)
  rw [hfeq]
  have hfd2 := hasFDerivAt_poissonKernelD1_coord (hne ξ hξ) i
  rw [pderiv_eq_fderiv hfd2.differentiableAt i, hfd2.fderiv]

/-- Any CLM `L : E N →L[ℝ] ℝ` decomposes in the standard basis. -/
private lemma clm_eq_sum_proj {N : ℕ} (L : E N →L[ℝ] ℝ) :
    L = ∑ i : Fin N, (L (stdBasis i)) • (EuclideanSpace.proj i : E N →L[ℝ] ℝ) := by
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hv : v = ∑ i : Fin N, (v i) • stdBasis i := by
    ext j
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      stdBasis]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Direct uniform-continuity proof of differentiation under the `sphereProb N` integral sign
for a scalar kernel `K : E N → sphere 0 1 → ℝ` with continuous Fréchet derivative `K'`. -/
private lemma hasFDerivAt_integral_sphereProb {N : ℕ} [NeZero N]
    {K : E N → sphere (0 : E N) 1 → ℝ} {K' : E N → sphere (0 : E N) 1 → E N →L[ℝ] ℝ}
    {f : sphere (0 : E N) 1 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable f (sphereProb N)) (hbdd : ∀ w, |f w| ≤ M)
    {ξ : E N} {ρ : ℝ} (hρ : 0 < ρ)
    (hK_cont : ∀ y ∈ closedBall ξ ρ, Continuous (fun w => K y w))
    (hK'_cont : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => K' p.1 p.2)
      (closedBall ξ ρ ×ˢ Set.univ))
    (hder : ∀ y ∈ closedBall ξ ρ, ∀ w : sphere (0 : E N) 1,
      HasFDerivAt (fun z => K z w) (K' y w) y) :
    HasFDerivAt (fun y => ∫ w : sphere (0 : E N) 1, f w * K y w ∂(sphereProb N))
      (∫ w : sphere (0 : E N) 1, f w • K' ξ w ∂(sphereProb N)) ξ ∧
    Integrable (fun w : sphere (0 : E N) 1 => f w • K' ξ w) (sphereProb N) := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  have hK_int : ∀ y ∈ closedBall ξ ρ,
      Integrable (fun w : sphere (0 : E N) 1 => f w * K y w) (sphereProb N) := by
    intro y hy
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hK_cont y hy).continuousOn
    refine Integrable.mono' (integrable_const (M * max B 0))
      (hmeas.mul (hK_cont y hy).aestronglyMeasurable) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbdd w)
      (by simpa [Real.norm_eq_abs] using (hB w (Set.mem_univ w)).trans (le_max_left B 0))
      (abs_nonneg _) hM
  have hK'_wcont : Continuous (fun w : sphere (0 : E N) 1 => K' ξ w) :=
    hK'_cont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun w => ⟨mem_closedBall_self hρ.le, Set.mem_univ w⟩)
  have hK'_int : Integrable (fun w : sphere (0 : E N) 1 => f w • K' ξ w) (sphereProb N) := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK'_wcont.continuousOn
    refine Integrable.mono' (integrable_const (M * max B 0))
      (hmeas.smul hK'_wcont.aestronglyMeasurable) (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hbdd w) ((hB w (Set.mem_univ w)).trans (le_max_left B 0))
      (norm_nonneg _) hM
  refine ⟨?_, hK'_int⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcomp_prod : IsCompact (closedBall ξ ρ ×ˢ (Set.univ : Set (sphere (0 : E N) 1))) :=
    (isCompact_closedBall ξ ρ).prod isCompact_univ
  have huc := hcomp_prod.uniformContinuousOn_of_continuous hK'_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := huc (ε / (M + 1)) (div_pos hε (by linarith))
  let δ : ℝ := min ρ δ0
  have hδ_pos : 0 < δ := lt_min hρ hδ0_pos
  filter_upwards [Metric.ball_mem_nhds (0 : E N) hδ_pos] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh_le_ρ : ‖h‖ ≤ ρ := (hh.le).trans (min_le_left ρ δ0)
  have hh_lt_δ0 : ‖h‖ < δ0 := lt_of_lt_of_le hh (min_le_right ρ δ0)
  have hξh_mem : ξ + h ∈ closedBall ξ ρ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh_le_ρ
  have hlin_int : Integrable (fun w : sphere (0 : E N) 1 => f w * K' ξ w h) (sphereProb N) := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ h).integrable_comp hK'_int
    exact h1.congr (Filter.Eventually.of_forall fun w => by simp [smul_eq_mul])
  have hdiff_eq : (∫ w : sphere (0 : E N) 1, f w * K (ξ + h) w ∂(sphereProb N)) -
      (∫ w : sphere (0 : E N) 1, f w * K ξ w ∂(sphereProb N)) -
      (∫ w : sphere (0 : E N) 1, f w • K' ξ w ∂(sphereProb N)) h =
      ∫ w : sphere (0 : E N) 1, f w * (K (ξ + h) w - K ξ w - K' ξ w h) ∂(sphereProb N) := by
    rw [ContinuousLinearMap.integral_apply hK'_int h]
    have hL : (∫ w : sphere (0 : E N) 1, (f w • K' ξ w) h ∂(sphereProb N)) =
        ∫ w : sphere (0 : E N) 1, f w * K' ξ w h ∂(sphereProb N) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp [smul_eq_mul]
    have hsub1 : Integrable (fun w : sphere (0 : E N) 1 => f w * K (ξ + h) w - f w * K ξ w)
        (sphereProb N) :=
      (hK_int (ξ + h) hξh_mem).sub (hK_int ξ (mem_closedBall_self hρ.le))
    rw [hL, ← MeasureTheory.integral_sub (hK_int (ξ + h) hξh_mem) (hK_int ξ (mem_closedBall_self hρ.le)),
        ← MeasureTheory.integral_sub hsub1 hlin_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
  rw [hdiff_eq]
  have hpt : ∀ w : sphere (0 : E N) 1,
      ‖f w * (K (ξ + h) w - K ξ w - K' ξ w h)‖ ≤ ε * ‖h‖ := by
    intro w
    let g : ℝ → ℝ := fun t => K (ξ + t • h) w - t * K' ξ w h
    have hg_der : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g ((K' (ξ + t • h) w - K' ξ w) h) t := by
      intro t ht
      have ht_mem : ξ + t • h ∈ closedBall ξ ρ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg h]
      have hline : HasDerivAt (fun s : ℝ => ξ + s • h) h t := by
        have h1 : HasDerivAt (fun s : ℝ => ξ + s • h) (0 + (1 : ℝ) • h) t :=
          (hasDerivAt_const t ξ).add ((hasDerivAt_id t).smul_const h)
        convert h1 using 1; simp
      have hK_t : HasDerivAt (fun s : ℝ => K (ξ + s • h) w) (K' (ξ + t • h) w h) t := by
        exact (hder (ξ + t • h) ht_mem w).comp_hasDerivAt t hline
      have hlin_t : HasDerivAt (fun s : ℝ => s * K' ξ w h) (1 * K' ξ w h) t :=
        (hasDerivAt_id t).mul_const (K' ξ w h)
      have hsub : HasDerivAt (fun s : ℝ => K (ξ + s • h) w - s * K' ξ w h)
          (K' (ξ + t • h) w h - 1 * K' ξ w h) t := hK_t.sub hlin_t
      convert hsub using 1
      simp
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      fun t ht => (hg_der t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun t => (K' (ξ + t • h) w - K' ξ w) h) zero_lt_one hg_cont
      (fun t ht => hg_der t ⟨ht.1.le, ht.2.le⟩)
    have hrem : K (ξ + h) w - K ξ w - K' ξ w h = (K' (ξ + c • h) w - K' ξ w) h := by
      have hg1 : g 1 = K (ξ + h) w - K' ξ w h := by simp [g]
      have hg0 : g 0 = K ξ w := by simp [g]
      have hslope : g 1 - g 0 = (K' (ξ + c • h) w - K' ξ w) h := by
        simpa [sub_zero, div_one] using hc_eq.symm
      linarith
    have hc_mem : ξ + c • h ∈ closedBall ξ ρ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc.1]
      nlinarith [hc.2, norm_nonneg h]
    have hdist_p : dist (ξ + c • h, w) (ξ, w) < δ0 := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
      nlinarith [hc.2, norm_nonneg h]
    have hK'_diff : ‖K' (ξ + c • h) w - K' ξ w‖ ≤ ε / (M + 1) := by
      rw [← dist_eq_norm]
      exact (hδ0 (ξ + c • h, w) ⟨hc_mem, Set.mem_univ w⟩ (ξ, w)
        ⟨mem_closedBall_self hρ.le, Set.mem_univ w⟩ hdist_p).le
    rw [hrem, Real.norm_eq_abs, abs_mul]
    have hnorm_rem : |(K' (ξ + c • h) w - K' ξ w) h| ≤ (ε / (M + 1)) * ‖h‖ := by
      calc |(K' (ξ + c • h) w - K' ξ w) h|
          = ‖(K' (ξ + c • h) w - K' ξ w) h‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖K' (ξ + c • h) w - K' ξ w‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε / (M + 1)) * ‖h‖ := mul_le_mul_of_nonneg_right hK'_diff (norm_nonneg h)
    have hM_div : M * (ε / (M + 1)) ≤ ε := by
      have hden : 0 < M + 1 := by linarith
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    calc |f w| * |(K' (ξ + c • h) w - K' ξ w) h|
        ≤ M * ((ε / (M + 1)) * ‖h‖) := mul_le_mul (hbdd w) hnorm_rem (abs_nonneg _) hM
      _ = (M * (ε / (M + 1))) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hM_div (norm_nonneg h)
  have hint_rem : Integrable (fun w : sphere (0 : E N) 1 => f w * (K (ξ + h) w - K ξ w - K' ξ w h))
      (sphereProb N) := by
    have h1 := ((hK_int (ξ + h) hξh_mem).sub (hK_int ξ (mem_closedBall_self hρ.le))).sub hlin_int
    exact h1.congr (Filter.Eventually.of_forall fun w => by simp only [Pi.sub_apply]; ring)
  calc ‖∫ w : sphere (0 : E N) 1, f w * (K (ξ + h) w - K ξ w - K' ξ w h) ∂(sphereProb N)‖
      ≤ ∫ w : sphere (0 : E N) 1, ‖f w * (K (ξ + h) w - K ξ w - K' ξ w h)‖ ∂(sphereProb N) :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _ : sphere (0 : E N) 1, (ε * ‖h‖) ∂(sphereProb N) :=
        MeasureTheory.integral_mono hint_rem.norm (integrable_const _) hpt
    _ = ε * ‖h‖ := by simp

private lemma unitPoisson_hasFDerivAt {N : ℕ} [NeZero N] {f : sphere (0 : E N) 1 → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hmeas : AEStronglyMeasurable f (sphereProb N)) (hbdd : ∀ w, |f w| ≤ M)
    {ξ : E N} (hξ : ξ ∈ ball (0 : E N) 1) :
    HasFDerivAt (unitPoisson N f)
      (∫ w : sphere (0 : E N) 1, f w • poissonKernelD1 N ξ w ∂(sphereProb N)) ξ ∧
    Integrable (fun w : sphere (0 : E N) 1 => f w • poissonKernelD1 N ξ w) (sphereProb N) := by
  have hξ_lt : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
  have hρ : 0 < (1 - ‖ξ‖) / 2 := half_pos (sub_pos.mpr hξ_lt)
  have hcb_sub : closedBall ξ ((1 - ‖ξ‖) / 2) ⊆ ball (0 : E N) 1 := by
    intro y hy
    rw [mem_ball_zero_iff]
    have h1 : ‖y - ξ‖ ≤ (1 - ‖ξ‖) / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
    have h2 := norm_sub_norm_le y ξ
    linarith
  have hne_ball : ∀ y ∈ ball (0 : E N) 1, ∀ w : sphere (0 : E N) 1, y ≠ w.1 := by
    intro y hy w heq
    rw [mem_ball_zero_iff, heq, mem_sphere_zero_iff_norm.mp w.2] at hy
    linarith
  have hfun : unitPoisson N f = fun y =>
      ∫ w : sphere (0 : E N) 1, f w * poissonKernel N y w ∂(sphereProb N) := by
    funext y; simp only [unitPoisson, mul_comm]
  rw [hfun]
  refine hasFDerivAt_integral_sphereProb hM hmeas hbdd hρ
    (fun y hy => ?_)
    ((continuousOn_poissonKernelD1 N).mono (Set.prod_mono hcb_sub Set.Subset.rfl))
    (fun y hy w => hasFDerivAt_poissonKernel (hne_ball y (hcb_sub hy) w))
  have hq_cont : Continuous (fun w : sphere (0 : E N) 1 => ‖y - w.1‖ ^ 2) :=
    (continuous_const.sub continuous_subtype_val).norm.pow 2
  refine continuous_const.mul (hq_cont.rpow_const fun w => Or.inl ?_)
  exact (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_ball y (hcb_sub hy) w)))).ne'

/-- Direct uniform-continuity proof of continuity of `ξ ↦ ∫ w, f w • K' ξ w ∂(sphereProb N)` on
an open set `U` when `K'` is jointly continuous on `U × sphere 0 1`. -/
private lemma continuousOn_integral_sphereProb_clm {N : ℕ} [NeZero N]
    {U : Set (E N)} (hU : IsOpen U)
    {K' : E N → sphere (0 : E N) 1 → E N →L[ℝ] ℝ}
    {f : sphere (0 : E N) 1 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable f (sphereProb N)) (hbdd : ∀ w, |f w| ≤ M)
    (hK'_cont : ContinuousOn (fun p : E N × sphere (0 : E N) 1 => K' p.1 p.2) (U ×ˢ Set.univ)) :
    ContinuousOn (fun ξ => ∫ w : sphere (0 : E N) 1, f w • K' ξ w ∂(sphereProb N)) U := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  have hK'_int : ∀ y ∈ U, Integrable (fun w : sphere (0 : E N) 1 => f w • K' y w) (sphereProb N) := by
    intro y hy
    have hwc : Continuous (fun w : sphere (0 : E N) 1 => K' y w) :=
      hK'_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun w => ⟨hy, Set.mem_univ w⟩)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
    refine Integrable.mono' (integrable_const (M * max B 0))
      (hmeas.smul hwc.aestronglyMeasurable) (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hbdd w) ((hB w (Set.mem_univ w)).trans (le_max_left B 0))
      (norm_nonneg _) hM
  rw [Metric.continuousOn_iff]
  intro ξ hξ ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU ξ hξ
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hcb_sub : closedBall ξ ρ ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcomp_prod := (isCompact_closedBall ξ ρ).prod
    (isCompact_univ : IsCompact (Set.univ : Set (sphere (0 : E N) 1)))
  have huc := hcomp_prod.uniformContinuousOn_of_continuous
    (hK'_cont.mono (Set.prod_mono hcb_sub Set.Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := huc (ε / (2 * (M + 1))) (div_pos hε (by linarith))
  refine ⟨min ρ δ0, lt_min hρ hδ0_pos, fun y hy hyd => ?_⟩
  have hy_cb : y ∈ closedBall ξ ρ := mem_closedBall.mpr ((hyd.le).trans (min_le_left _ _))
  have hy_δ0 : dist y ξ < δ0 := lt_of_lt_of_le hyd (min_le_right _ _)
  have hint_y := hK'_int y hy
  have hint_ξ := hK'_int ξ hξ
  rw [dist_eq_norm, ← MeasureTheory.integral_sub hint_y hint_ξ]
  have hpt : ∀ w : sphere (0 : E N) 1,
      ‖f w • K' y w - f w • K' ξ w‖ ≤ ε / 2 := by
    intro w
    have hsub : f w • K' y w - f w • K' ξ w = f w • (K' y w - K' ξ w) :=
      (smul_sub (f w) (K' y w) (K' ξ w)).symm
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have hdist_p : dist (y, w) (ξ, w) < δ0 := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hy_δ0
    have hdiff : ‖K' y w - K' ξ w‖ ≤ ε / (2 * (M + 1)) := by
      rw [← dist_eq_norm]
      exact (hδ0 (y, w) ⟨hy_cb, Set.mem_univ w⟩ (ξ, w)
        ⟨mem_closedBall_self hρ.le, Set.mem_univ w⟩ hdist_p).le
    have hM_div : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
      have hden : 0 < 2 * (M + 1) := by linarith
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    exact (mul_le_mul (hbdd w) hdiff (norm_nonneg _) hM).trans hM_div
  have hle : ‖∫ w : sphere (0 : E N) 1, (f w • K' y w - f w • K' ξ w) ∂(sphereProb N)‖ ≤ ε / 2 := by
    calc _ ≤ ∫ w : sphere (0 : E N) 1, ‖f w • K' y w - f w • K' ξ w‖ ∂(sphereProb N) :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ : sphere (0 : E N) 1, (ε / 2) ∂(sphereProb N) :=
          MeasureTheory.integral_mono (hint_y.sub hint_ξ).norm (integrable_const _) hpt
      _ = ε / 2 := by simp
  linarith

private lemma unitPoisson_coord_cd1 {N : ℕ} [NeZero N] {f : sphere (0 : E N) 1 → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hmeas : AEStronglyMeasurable f (sphereProb N)) (hbdd : ∀ w, |f w| ≤ M)
    (i : Fin N) :
    ContDiffOn ℝ 1
      (fun ξ => ∫ w : sphere (0 : E N) 1, f w * poissonKernelD1 N ξ w (stdBasis i) ∂(sphereProb N))
      (ball (0 : E N) 1) ∧
    ∀ ξ ∈ ball (0 : E N) 1,
      HasFDerivAt
        (fun y => ∫ w : sphere (0 : E N) 1, f w * poissonKernelD1 N y w (stdBasis i) ∂(sphereProb N))
        (∫ w : sphere (0 : E N) 1, f w • poissonKernelD1CoordGrad N ξ w i ∂(sphereProb N)) ξ ∧
      Integrable (fun w : sphere (0 : E N) 1 =>
        f w • poissonKernelD1CoordGrad N ξ w i) (sphereProb N) := by
  have hD1_cont := continuousOn_poissonKernelD1 N
  have hgrad_cont := continuousOn_poissonKernelD1CoordGrad N i
  have hne_ball : ∀ y ∈ ball (0 : E N) 1, ∀ w : sphere (0 : E N) 1, y ≠ w.1 := by
    intro y hy w heq
    rw [mem_ball_zero_iff, heq, mem_sphere_zero_iff_norm.mp w.2] at hy
    linarith
  have hcb_ball : ∀ ξ ∈ ball (0 : E N) 1,
      0 < (1 - ‖ξ‖) / 2 ∧ closedBall ξ ((1 - ‖ξ‖) / 2) ⊆ ball (0 : E N) 1 := by
    intro ξ hξ
    have hξ_lt : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ
    refine ⟨half_pos (sub_pos.mpr hξ_lt), fun y hy => ?_⟩
    rw [mem_ball_zero_iff]
    have h1 : ‖y - ξ‖ ≤ (1 - ‖ξ‖) / 2 := by simpa [mem_closedBall, dist_eq_norm] using hy
    have h2 := norm_sub_norm_le y ξ
    linarith
  have hD1_wcont : ∀ ξ ∈ ball (0 : E N) 1,
      Continuous (fun w : sphere (0 : E N) 1 => poissonKernelD1 N ξ w (stdBasis i)) := fun ξ hξ =>
    (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).continuous.comp
      (hD1_cont.comp_continuous (continuous_const.prodMk continuous_id) (fun w => ⟨hξ, Set.mem_univ w⟩))
  have hG1_all : ∀ ξ ∈ ball (0 : E N) 1,
      HasFDerivAt
        (fun y => ∫ w : sphere (0 : E N) 1, f w * poissonKernelD1 N y w (stdBasis i) ∂(sphereProb N))
        (∫ w : sphere (0 : E N) 1, f w • poissonKernelD1CoordGrad N ξ w i ∂(sphereProb N)) ξ ∧
      Integrable (fun w : sphere (0 : E N) 1 =>
        f w • poissonKernelD1CoordGrad N ξ w i) (sphereProb N) := by
    intro ξ hξ
    obtain ⟨hρ, hcb_sub⟩ := hcb_ball ξ hξ
    exact hasFDerivAt_integral_sphereProb hM hmeas hbdd hρ
      (fun y hy => hD1_wcont y (hcb_sub hy))
      (hgrad_cont.mono (Set.prod_mono hcb_sub Set.Subset.rfl))
      (fun y hy w => hasFDerivAt_poissonKernelD1_coord (hne_ball y (hcb_sub hy) w) i)
  have hG1_grad_cont : ContinuousOn
      (fun ξ => ∫ w : sphere (0 : E N) 1, f w • poissonKernelD1CoordGrad N ξ w i ∂(sphereProb N))
      (ball (0 : E N) 1) :=
    continuousOn_integral_sphereProb_clm isOpen_ball hM hmeas hbdd hgrad_cont
  have hcd1 : ContDiffOn ℝ 1
      (fun ξ => ∫ w : sphere (0 : E N) 1, f w * poissonKernelD1 N ξ w (stdBasis i) ∂(sphereProb N))
      (ball (0 : E N) 1) := by
    have h1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1)
        (fun ξ => ∫ w : sphere (0 : E N) 1, f w * poissonKernelD1 N ξ w (stdBasis i) ∂(sphereProb N))
        (ball (0 : E N) 1) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨fun ξ hξ => (hG1_all ξ hξ).1.differentiableAt.differentiableWithinAt,
        fun h => absurd h (by simp), ?_⟩
      rw [contDiffOn_zero]
      exact hG1_grad_cont.congr fun ξ hξ => (hG1_all ξ hξ).1.fderiv
    rwa [zero_add] at h1
  exact ⟨hcd1, hG1_all⟩

/-- For any bounded measurable `f` on `sphere 0 1`, `unitPoisson N f` is `C^2` and harmonic on
`ball 0 1`, with explicit gradient bound `‖fderiv ℝ (unitPoisson N f) 0‖ ≤ N * M`. -/
private lemma unitPoisson_regularity {N : ℕ} [NeZero N] {f : sphere (0 : E N) 1 → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hmeas : AEStronglyMeasurable f (sphereProb N)) (hbdd : ∀ w, |f w| ≤ M) :
    ContDiffOn ℝ 2 (unitPoisson N f) (ball (0 : E N) 1) ∧
    (∀ ξ ∈ ball (0 : E N) 1, laplacian (unitPoisson N f) ξ = 0) ∧
    ‖fderiv ℝ (unitPoisson N f) 0‖ ≤ (N : ℝ) * M := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  have hne_ball : ∀ ξ ∈ ball (0 : E N) 1, ∀ w : sphere (0 : E N) 1, ξ ≠ w.1 := by
    intro ξ hξ w heq
    rw [mem_ball_zero_iff, heq, mem_sphere_zero_iff_norm.mp w.2] at hξ
    linarith
  let L1 : E N → E N →L[ℝ] ℝ := fun ξ =>
    ∫ w : sphere (0 : E N) 1, f w • poissonKernelD1 N ξ w ∂(sphereProb N)
  let G1 : Fin N → E N → ℝ := fun i ξ =>
    ∫ w : sphere (0 : E N) 1, f w * poissonKernelD1 N ξ w (stdBasis i) ∂(sphereProb N)
  have hL1_deriv : ∀ ξ ∈ ball (0 : E N) 1, HasFDerivAt (unitPoisson N f) (L1 ξ) ξ :=
    fun ξ hξ => (unitPoisson_hasFDerivAt hM hmeas hbdd hξ).1
  have hD1_int : ∀ ξ ∈ ball (0 : E N) 1,
      Integrable (fun w : sphere (0 : E N) 1 => f w • poissonKernelD1 N ξ w) (sphereProb N) :=
    fun ξ hξ => (unitPoisson_hasFDerivAt hM hmeas hbdd hξ).2
  have hG1_eq : ∀ i : Fin N, ∀ ξ ∈ ball (0 : E N) 1, L1 ξ (stdBasis i) = G1 i ξ := by
    intro i ξ hξ
    dsimp only [L1, G1]
    rw [ContinuousLinearMap.integral_apply (hD1_int ξ hξ) (stdBasis i)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp [smul_eq_mul]
  have hG1_cd1 := fun i : Fin N => unitPoisson_coord_cd1 hM hmeas hbdd i
  have hL1_cd1 : ContDiffOn ℝ 1 L1 (ball (0 : E N) 1) := by
    have heq_sum : Set.EqOn L1
        (fun ξ => ∑ i : Fin N, G1 i ξ • (EuclideanSpace.proj i : E N →L[ℝ] ℝ))
        (ball (0 : E N) 1) := by
      intro ξ hξ
      rw [clm_eq_sum_proj (L1 ξ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hG1_eq i ξ hξ]
    have hsum_cd : ContDiffOn ℝ 1
        (fun ξ => ∑ i : Fin N, G1 i ξ • (EuclideanSpace.proj i : E N →L[ℝ] ℝ))
        (ball (0 : E N) 1) :=
      ContDiffOn.sum fun i _ => (hG1_cd1 i).1.smul contDiffOn_const
    exact hsum_cd.congr heq_sum
  have hfderiv_eq : Set.EqOn (fderiv ℝ (unitPoisson N f)) L1 (ball (0 : E N) 1) :=
    fun ξ hξ => (hL1_deriv ξ hξ).fderiv
  have hcd2 : ContDiffOn ℝ 2 (unitPoisson N f) (ball (0 : E N) 1) := by
    have h2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (unitPoisson N f) (ball (0 : E N) 1) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      exact ⟨fun ξ hξ => (hL1_deriv ξ hξ).differentiableAt.differentiableWithinAt,
        fun h => absurd h (by simp), hL1_cd1.congr hfderiv_eq⟩
    convert h2 using 1; norm_num
  refine ⟨hcd2, ?_, ?_⟩
  · intro ξ hξ
    have hterm : ∀ i : Fin N,
        pderiv i (pderiv i (unitPoisson N f)) ξ =
          ∫ w : sphere (0 : E N) 1,
            f w * pderiv i (pderiv i (fun y => poissonKernel N y w)) ξ ∂(sphereProb N) := by
      intro i
      have hcongr : pderiv i (unitPoisson N f) =ᶠ[𝓝 ξ] G1 i := by
        filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
        rw [pderiv_eq_fderiv (hL1_deriv y hy).differentiableAt i, (hL1_deriv y hy).fderiv,
            hG1_eq i y hy]
      have hfeq : pderiv i (pderiv i (unitPoisson N f)) ξ = pderiv i (G1 i) ξ := by
        change deriv (fun t : ℝ => pderiv i (unitPoisson N f) (ξ + t • stdBasis i)) 0 =
          deriv (fun t : ℝ => G1 i (ξ + t • stdBasis i)) 0
        apply Filter.EventuallyEq.deriv_eq
        have hline : Continuous (fun t : ℝ => ξ + t • stdBasis i) := by fun_prop
        have h0 : ξ + (0 : ℝ) • stdBasis i = ξ := by simp
        exact hline.continuousAt.eventually (h0.symm ▸ hcongr)
      rw [hfeq]
      obtain ⟨hGfd, hGint⟩ := (hG1_cd1 i).2 ξ hξ
      rw [pderiv_eq_fderiv hGfd.differentiableAt i, hGfd.fderiv,
          ContinuousLinearMap.integral_apply hGint (stdBasis i)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [poissonKernel_pderiv2_eq_grad hξ w i]
      simp [smul_eq_mul]
    have hint_i : ∀ i : Fin N, Integrable (fun w : sphere (0 : E N) 1 =>
        f w * pderiv i (pderiv i (fun y => poissonKernel N y w)) ξ) (sphereProb N) := by
      intro i
      have h1 := (ContinuousLinearMap.apply ℝ ℝ (stdBasis i)).integrable_comp
        ((hG1_cd1 i).2 ξ hξ).2
      refine h1.congr (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [poissonKernel_pderiv2_eq_grad hξ w i]
      simp [smul_eq_mul]
    simp only [laplacian, hterm]
    rw [← MeasureTheory.integral_finsetSum _ fun i _ => hint_i i]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [← Finset.mul_sum]
    change f w * laplacian (fun y => poissonKernel N y w) ξ = 0
    rw [laplacian_poissonKernel (hne_ball ξ hξ w), mul_zero]
  · have h0_mem : (0 : E N) ∈ ball (0 : E N) 1 := mem_ball_self one_pos
    rw [hfderiv_eq h0_mem]
    dsimp only [L1]
    have hpt : ∀ w : sphere (0 : E N) 1, ‖f w • poissonKernelD1 N 0 w‖ ≤ (N : ℝ) * M := by
      intro w
      rw [poissonKernelD1_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
      have hI_le : ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ) w.1‖ ≤ 1 := by
        rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
        intro v
        calc ‖inner ℝ w.1 v‖ ≤ ‖w.1‖ * ‖v‖ := norm_inner_le_norm w.1 v
          _ = 1 * ‖v‖ := by rw [mem_sphere_zero_iff_norm.mp w.2]
      calc |f w| * ((N : ℝ) * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ) w.1‖)
          ≤ M * ((N : ℝ) * 1) := by
            have h1 : (N : ℝ) * ‖(innerSL ℝ : E N →L[ℝ] E N →L[ℝ] ℝ) w.1‖ ≤ (N : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hI_le (Nat.cast_nonneg N)
            exact mul_le_mul (hbdd w) h1 (by positivity) hM
        _ = (N : ℝ) * M := by ring
    calc ‖∫ w : sphere (0 : E N) 1, f w • poissonKernelD1 N 0 w ∂(sphereProb N)‖
        ≤ ∫ w : sphere (0 : E N) 1, ‖f w • poissonKernelD1 N 0 w‖ ∂(sphereProb N) :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ : sphere (0 : E N) 1, ((N : ℝ) * M) ∂(sphereProb N) :=
          MeasureTheory.integral_mono (hD1_int 0 h0_mem).norm (integrable_const _) hpt
      _ = (N : ℝ) * M := by simp

/-- The unit-ball Poisson kernel integrates to `1` over `sphereProb N` for every `ξ ∈ ball 0 1`. -/
private lemma integral_sphereProb_poissonKernel {N : ℕ} (hN : 2 ≤ N) {ξ : E N}
    (hξ : ξ ∈ ball (0 : E N) 1) :
    ∫ w : sphere (0 : E N) 1, poissonKernel N ξ w ∂(sphereProb N) = 1 := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  let h : E N → ℝ := unitPoisson N (fun _ => 1)
  have hh_eq : ∀ y : E N, h y = ∫ w : sphere (0 : E N) 1, poissonKernel N y w ∂(sphereProb N) := by
    intro y; simp [h, unitPoisson]
  rw [← hh_eq ξ]
  have hreg := unitPoisson_regularity (N := N) (f := fun _ => 1) (M := 1) zero_le_one
    aestronglyMeasurable_const (fun _ => by simp)
  have hmvp : HasMVPOn (ball (0 : E N) 1) h :=
    mean_value_of_laplacian_eq_zero hN isOpen_ball hreg.1 hreg.2.1
  have h0 : h 0 = 1 := by
    rw [hh_eq 0]
    simp_rw [poissonKernel_zero]
    simp
  by_cases hξ0 : ξ = 0
  · rw [hξ0, h0]
  · let r : ℝ := ‖ξ‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hξ0
    have hr_lt1 : r < 1 := mem_ball_zero_iff.mp hξ
    have hcb : closedBall (0 : E N) r ⊆ ball (0 : E N) 1 := closedBall_subset_ball hr_lt1
    have hrot : ∀ O : E N ≃ₗᵢ[ℝ] E N, ∀ y : E N, h (O y) = h y := by
      intro O y
      rw [hh_eq (O y), hh_eq y]
      have h1 := integral_sphereProb_isometry O (fun w : sphere (0 : E N) 1 => poissonKernel N (O y) w)
      rw [← h1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      simp only [poissonKernel, LinearIsometryEquiv.norm_map]
      have hsub : O y - O w.1 = O (y - w.1) := (map_sub O y w.1).symm
      rw [hsub, LinearIsometryEquiv.norm_map]
    have hconst : ∀ w : sphere (0 : E N) 1, h (0 + r • w.1) = h ξ := by
      intro w
      have hnorm : ‖ξ‖ = ‖r • w.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp w.2,
          mul_one]
      let O := householderRefl ξ (r • w.1)
      have hOξ : O ξ = r • w.1 := householderRefl_apply ξ (r • w.1) hnorm
      rw [zero_add, ← hOξ, hrot O ξ]
    have havg := hmvp.2 0 (mem_ball_self one_pos) r hr_pos hcb
    simp_rw [hconst] at havg
    simp only [MeasureTheory.integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul] at havg
    linarith

/-- Poisson replacement of `g` inside `ball c R` (equals `g` outside `ball c R`). -/
private noncomputable def poissonIntegral (N : ℕ) (c : E N) (R : ℝ) (g : E N → ℝ) (x : E N) : ℝ :=
  if ‖x - c‖ < R then
    unitPoisson N (fun w => g (c + R • w.1)) (R⁻¹ • (x - c))
  else
    g x

private lemma poissonIntegral_eq_unitPoisson {N : ℕ} {c : E N} {R : ℝ} {g : E N → ℝ}
    {x : E N} (hx : x ∈ ball c R) :
    poissonIntegral N c R g x = unitPoisson N (fun w => g (c + R • w.1)) (R⁻¹ • (x - c)) := by
  have hlt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  simp [poissonIntegral, hlt]

private lemma poissonIntegral_of_notMem_ball {N : ℕ} {c : E N} {R : ℝ} {g : E N → ℝ}
    {x : E N} (hx : x ∉ ball c R) :
    poissonIntegral N c R g x = g x := by
  have hge : ¬ ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  simp [poissonIntegral, hge]

/-- Interior `C^2` regularity, harmonicity, MVP, and center gradient bound for `poissonIntegral`. -/
private lemma poissonIntegral_regularity {N : ℕ} (hN : 2 ≤ N) {c : E N} {R : ℝ} (hR : 0 < R)
    {g : E N → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable (fun w : sphere (0 : E N) 1 => g (c + R • w.1)) (sphereProb N))
    (hbdd : ∀ w : sphere (0 : E N) 1, |g (c + R • w.1)| ≤ M) :
    ContDiffOn ℝ 2 (poissonIntegral N c R g) (ball c R) ∧
    (∀ x ∈ ball c R, laplacian (poissonIntegral N c R g) x = 0) ∧
    HasMVPOn (ball c R) (poissonIntegral N c R g) ∧
    ‖fderiv ℝ (poissonIntegral N c R g) c‖ ≤ ((N : ℝ) / R) * M := by
  have _ : NeZero N := ⟨by omega⟩
  let f : sphere (0 : E N) 1 → ℝ := fun w => g (c + R • w.1)
  obtain ⟨hcd_u, hlap_u, hgrad_u⟩ := unitPoisson_regularity hM hmeas hbdd
  let A : E N → E N := fun x => R⁻¹ • (x - c)
  have hA_maps : Set.MapsTo A (ball c R) (ball (0 : E N) 1) := by
    intro x hx
    rw [mem_ball_zero_iff]
    have hlt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    simp only [A, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rwa [inv_mul_lt_iff₀ hR, mul_one]
  have hA_cd : ContDiff ℝ 2 A := (contDiff_id.sub contDiff_const).const_smul R⁻¹
  have hcomp_cd : ContDiffOn ℝ 2 (fun x => unitPoisson N f (A x)) (ball c R) :=
    hcd_u.comp hA_cd.contDiffOn hA_maps
  have heq_on : Set.EqOn (poissonIntegral N c R g) (fun x => unitPoisson N f (A x)) (ball c R) :=
    fun x hx => poissonIntegral_eq_unitPoisson hx
  have hcd_p : ContDiffOn ℝ 2 (poissonIntegral N c R g) (ball c R) :=
    hcomp_cd.congr heq_on
  have hlap_p : ∀ x ∈ ball c R, laplacian (poissonIntegral N c R g) x = 0 := by
    intro x hx
    have hcongr_ev : poissonIntegral N c R g =ᶠ[𝓝 x] fun y => unitPoisson N f (A y) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact heq_on hy
    have hterm : ∀ i : Fin N,
        pderiv i (pderiv i (poissonIntegral N c R g)) x =
          (R⁻¹) ^ 2 * pderiv i (pderiv i (unitPoisson N f)) (A x) := by
      intro i
      have hp1 : ∀ y ∈ ball c R,
          pderiv i (poissonIntegral N c R g) y = R⁻¹ * pderiv i (unitPoisson N f) (A y) := by
        intro y hy
        have hev_y : poissonIntegral N c R g =ᶠ[𝓝 y] fun z => unitPoisson N f (A z) := by
          filter_upwards [isOpen_ball.mem_nhds hy] with z hz; exact heq_on hz
        have hline : Continuous (fun t : ℝ => y + t • stdBasis i) := by fun_prop
        have h0 : y + (0 : ℝ) • stdBasis i = y := by simp
        have h1 : pderiv i (poissonIntegral N c R g) y =
            pderiv i (fun z => unitPoisson N f (A z)) y := by
          unfold pderiv
          apply Filter.EventuallyEq.deriv_eq
          exact hline.continuousAt.eventually (h0.symm ▸ hev_y)
        rw [h1]
        have hu_diff : DifferentiableAt ℝ (unitPoisson N f) (A y) :=
          ((hcd_u.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
            (isOpen_ball.mem_nhds (hA_maps hy))
        have hlineA : ∀ t : ℝ, A (y + t • stdBasis i) = A y + (R⁻¹ * t) • stdBasis i := by
          intro t
          simp only [A]
          rw [show y + t • stdBasis i - c = (y - c) + t • stdBasis i by abel, smul_add, smul_smul]
        change deriv (fun t : ℝ => unitPoisson N f (A (y + t • stdBasis i))) 0 =
          R⁻¹ * pderiv i (unitPoisson N f) (A y)
        simp_rw [hlineA]
        have hcomp_t : HasDerivAt (fun t : ℝ => unitPoisson N f (A y + (R⁻¹ * t) • stdBasis i))
            (pderiv i (unitPoisson N f) (A y) * R⁻¹) 0 := by
          have hd1 : HasDerivAt (fun s : ℝ => unitPoisson N f (A y + s • stdBasis i))
              (pderiv i (unitPoisson N f) (A y)) (R⁻¹ * (0 : ℝ)) := by
            rw [mul_zero, pderiv_eq_fderiv hu_diff i]
            exact hasDerivAt_coordLine hu_diff.hasFDerivAt i
          have hd2 : HasDerivAt (fun t : ℝ => R⁻¹ * t) R⁻¹ 0 := by
            have h : HasDerivAt (fun t : ℝ => R⁻¹ * t) (R⁻¹ * 1) 0 :=
              (hasDerivAt_id (0 : ℝ)).const_mul R⁻¹
            rwa [mul_one] at h
          exact HasDerivAt.comp (0 : ℝ) hd1 hd2
        rw [hcomp_t.deriv]; ring
      have hev_p1 : pderiv i (poissonIntegral N c R g) =ᶠ[𝓝 x]
          fun y => R⁻¹ * pderiv i (unitPoisson N f) (A y) := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact hp1 y hy
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      have h2 : pderiv i (pderiv i (poissonIntegral N c R g)) x =
          pderiv i (fun y => R⁻¹ * pderiv i (unitPoisson N f) (A y)) x := by
        change deriv (fun t : ℝ => pderiv i (poissonIntegral N c R g) (x + t • stdBasis i)) 0 =
          deriv (fun t : ℝ => R⁻¹ * pderiv i (unitPoisson N f) (A (x + t • stdBasis i))) 0
        apply Filter.EventuallyEq.deriv_eq
        exact hline.continuousAt.eventually (h0.symm ▸ hev_p1)
      rw [h2]
      have hpu_diff : DifferentiableAt ℝ (pderiv i (unitPoisson N f)) (A x) :=
        ((contDiffOn_pderiv isOpen_ball hcd_u i).differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hA_maps hx))
      have hlineA : ∀ t : ℝ, A (x + t • stdBasis i) = A x + (R⁻¹ * t) • stdBasis i := by
        intro t
        simp only [A]
        rw [show x + t • stdBasis i - c = (x - c) + t • stdBasis i by abel, smul_add, smul_smul]
      change deriv (fun t : ℝ => R⁻¹ * pderiv i (unitPoisson N f) (A (x + t • stdBasis i))) 0 = _
      simp_rw [hlineA]
      have hcomp_t : HasDerivAt (fun t : ℝ => pderiv i (unitPoisson N f) (A x + (R⁻¹ * t) • stdBasis i))
          (pderiv i (pderiv i (unitPoisson N f)) (A x) * R⁻¹) 0 := by
        have hd1 : HasDerivAt (fun s : ℝ => pderiv i (unitPoisson N f) (A x + s • stdBasis i))
            (pderiv i (pderiv i (unitPoisson N f)) (A x)) (R⁻¹ * (0 : ℝ)) := by
          rw [mul_zero, pderiv_eq_fderiv hpu_diff i]
          exact hasDerivAt_coordLine hpu_diff.hasFDerivAt i
        have hd2 : HasDerivAt (fun t : ℝ => R⁻¹ * t) R⁻¹ 0 := by
          have h : HasDerivAt (fun t : ℝ => R⁻¹ * t) (R⁻¹ * 1) 0 :=
            (hasDerivAt_id (0 : ℝ)).const_mul R⁻¹
          rwa [mul_one] at h
        exact HasDerivAt.comp (0 : ℝ) hd1 hd2
      have hmul_t : HasDerivAt (fun t : ℝ => R⁻¹ * pderiv i (unitPoisson N f) (A x + (R⁻¹ * t) • stdBasis i))
          (R⁻¹ * (pderiv i (pderiv i (unitPoisson N f)) (A x) * R⁻¹)) 0 :=
        hcomp_t.const_mul R⁻¹
      rw [hmul_t.deriv]
      ring
    simp only [laplacian, hterm, ← Finset.mul_sum]
    change (R⁻¹) ^ 2 * laplacian (unitPoisson N f) (A x) = 0
    rw [hlap_u (A x) (hA_maps hx), mul_zero]
  have hmvp_p : HasMVPOn (ball c R) (poissonIntegral N c R g) :=
    mean_value_of_laplacian_eq_zero hN isOpen_ball hcd_p hlap_p
  refine ⟨hcd_p, hlap_p, hmvp_p, ?_⟩
  have hev_c : poissonIntegral N c R g =ᶠ[𝓝 c] fun y => unitPoisson N f (A y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with y hy; exact heq_on hy
  rw [hev_c.fderiv_eq]
  have hAc : A c = 0 := by simp [A]
  have hfd_A : HasFDerivAt A (R⁻¹ • ContinuousLinearMap.id ℝ (E N)) c :=
    ((hasFDerivAt_id c).sub_const c).const_smul R⁻¹
  have hfd_u : HasFDerivAt (unitPoisson N f) (fderiv ℝ (unitPoisson N f) (A c)) (A c) :=
    (((hcd_u.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (by rw [hAc]; exact mem_ball_self one_pos))).hasFDerivAt
  have hfd_comp : HasFDerivAt (fun y => unitPoisson N f (A y))
      ((fderiv ℝ (unitPoisson N f) (A c)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (E N))) c :=
    hfd_u.comp c hfd_A
  rw [hfd_comp.fderiv, hAc]
  have heq_clm : (fderiv ℝ (unitPoisson N f) 0).comp (R⁻¹ • ContinuousLinearMap.id ℝ (E N)) =
      R⁻¹ • fderiv ℝ (unitPoisson N f) 0 := by
    ext v; simp
  rw [heq_clm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc R⁻¹ * ‖fderiv ℝ (unitPoisson N f) 0‖
      ≤ R⁻¹ * ((N : ℝ) * M) := mul_le_mul_of_nonneg_left hgrad_u (inv_nonneg.mpr hR.le)
    _ = ((N : ℝ) / R) * M := by ring

/-- Boundary continuity of `poissonIntegral N c R g` on `closedBall c R` when `g` is continuous on
`sphere c R`. -/
private lemma poissonIntegral_continuousOn_closedBall {N : ℕ} (hN : 2 ≤ N) {c : E N} {R : ℝ}
    (hR : 0 < R) {g : E N → ℝ} (hg : ContinuousOn g (sphere c R)) :
    ContinuousOn (poissonIntegral N c R g) (closedBall c R) := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  have hf_cont : Continuous (fun w : sphere (0 : E N) 1 => g (c + R • w.1)) := by
    refine hg.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul R)) ?_
    intro w
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mem_sphere_zero_iff_norm.mp w.2, mul_one]
  obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right M0 0
  have hbdd : ∀ w : sphere (0 : E N) 1, |g (c + R • w.1)| ≤ M := fun w => by
    have h1 : |g (c + R • w.1)| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 w (Set.mem_univ w)
    exact h1.trans (le_max_left M0 0)
  have hreg := poissonIntegral_regularity hN hR hM hf_cont.aestronglyMeasurable hbdd
  intro p hp
  by_cases hp_in : p ∈ ball c R
  · exact (hreg.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hp_in)).continuousWithinAt
  · have hp_sph : p ∈ sphere c R := by
      rw [mem_sphere, mem_closedBall] at *
      rw [mem_ball, not_lt] at hp_in
      exact le_antisymm hp hp_in
    have hp_val : poissonIntegral N c R g p = g p := poissonIntegral_of_notMem_ball hp_in
    let w₀ : sphere (0 : E N) 1 :=
      ⟨R⁻¹ • (p - c), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
          ← dist_eq_norm, mem_sphere.mp hp_sph, inv_mul_cancel₀ hR.ne']⟩
    have hw₀_pt : c + R • w₀.1 = p := by
      simp [w₀, smul_smul, mul_inv_cancel₀ hR.ne']
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hg_at := Metric.continuousWithinAt_iff.mp (hg p hp_sph) (ε / 2) (half_pos hε)
    obtain ⟨δg, hδg_pos, hδg⟩ := hg_at
    let δ₁ : ℝ := min 1 (δg / R)
    have hδ₁_pos : 0 < δ₁ := lt_min one_pos (div_pos hδg_pos hR)
    have hnear_g : ∀ w : sphere (0 : E N) 1, ‖w.1 - w₀.1‖ < δ₁ → |g (c + R • w.1) - g p| ≤ ε / 2 := by
      intro w hw
      have hmem_s : c + R • w.1 ∈ sphere c R := by
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
      have hdist : dist (c + R • w.1) p < δg := by
        rw [← hw₀_pt, dist_eq_norm]
        have hsub : (c + R • w.1) - (c + R • w₀.1) = R • (w.1 - w₀.1) := by module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        have h1 : ‖w.1 - w₀.1‖ < δg / R := lt_of_lt_of_le hw (min_le_right _ _)
        rwa [lt_div_iff₀' hR] at h1
      simpa [Real.dist_eq] using (hδg hmem_s hdist).le
    let Ck : ℝ := ((δ₁ / 2) ^ 2) ^ (-(N : ℝ) / 2)
    have hCk_pos : 0 < Ck := Real.rpow_pos_of_pos (sq_pos_of_pos (half_pos hδ₁_pos)) _
    let η : ℝ := min (δ₁ / 2) (ε / (16 * (M + 1) * Ck))
    have hη_pos : 0 < η := lt_min (half_pos hδ₁_pos) (div_pos hε (by positivity))
    refine ⟨min δg (R * η), lt_min hδg_pos (mul_pos hR hη_pos), fun x hx hxd => ?_⟩
    rw [hp_val]
    by_cases hx_in : x ∈ ball c R
    · rw [poissonIntegral_eq_unitPoisson hx_in, Real.dist_eq]
      let ξ : E N := R⁻¹ • (x - c)
      have hξ_ball : ξ ∈ ball (0 : E N) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        have hlt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx_in
        rwa [inv_mul_lt_iff₀ hR, mul_one]
      have hξ_close : ‖ξ - w₀.1‖ < η := by
        have hsub : ξ - w₀.1 = R⁻¹ • (x - p) := by
          simp only [ξ, w₀]; rw [← smul_sub]; congr 1; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        have h1 : ‖x - p‖ < R * η := by
          rw [← dist_eq_norm]; exact lt_of_lt_of_le hxd (min_le_right _ _)
        rwa [inv_mul_lt_iff₀ hR]
      have h1_minus_ξ : 1 - ‖ξ‖ ^ 2 ≤ 2 * η := by
        have h1 : 1 - ‖ξ‖ ≤ ‖ξ - w₀.1‖ := norm_sub_ge_of_mem_sphere ξ w₀
        have h2 : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ_ball
        nlinarith [norm_nonneg ξ]
      have hK_cont : Continuous (fun w : sphere (0 : E N) 1 => poissonKernel N ξ w) := by
        have hq : Continuous (fun w : sphere (0 : E N) 1 => ‖ξ - w.1‖ ^ 2) :=
          (continuous_const.sub continuous_subtype_val).norm.pow 2
        refine continuous_const.mul (hq.rpow_const fun w => Or.inl ?_)
        have hge := norm_sub_ge_of_mem_sphere ξ w
        have hlt : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ_ball
        exact (sq_pos_of_pos (by linarith)).ne'
      have hint_K : Integrable (fun w : sphere (0 : E N) 1 => poissonKernel N ξ w) (sphereProb N) :=
        hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_Kf : Integrable (fun w : sphere (0 : E N) 1 => poissonKernel N ξ w * g (c + R • w.1))
          (sphereProb N) :=
        (hK_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_diff : Integrable
          (fun w : sphere (0 : E N) 1 => poissonKernel N ξ w * (g (c + R • w.1) - g p)) (sphereProb N) :=
        (hK_cont.mul (hf_cont.sub continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsum1 := integral_sphereProb_poissonKernel hN hξ_ball
      have hgp_eq : g p = ∫ w : sphere (0 : E N) 1, poissonKernel N ξ w * g p ∂(sphereProb N) := by
        rw [MeasureTheory.integral_mul_const, hsum1, one_mul]
      have hsub_int : unitPoisson N (fun w => g (c + R • w.1)) ξ - g p =
          ∫ w : sphere (0 : E N) 1, poissonKernel N ξ w * (g (c + R • w.1) - g p) ∂(sphereProb N) := by
        unfold unitPoisson
        conv_lhs => rw [hgp_eq]
        rw [← MeasureTheory.integral_sub hint_Kf (hint_K.mul_const (g p))]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
      rw [hsub_int]
      have hgp_bdd : |g p| ≤ M := by
        rw [← hw₀_pt]; exact hbdd w₀
      have hpt_bound : ∀ w : sphere (0 : E N) 1,
          ‖poissonKernel N ξ w * (g (c + R • w.1) - g p)‖ ≤
            (ε / 2) * poissonKernel N ξ w + ε / 4 := by
        intro w
        have hKpos : 0 < poissonKernel N ξ w := poissonKernel_pos (mem_ball_zero_iff.mp hξ_ball) w
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hKpos]
        by_cases hnear : ‖w.1 - w₀.1‖ < δ₁
        · have h1 := hnear_g w hnear
          nlinarith
        · push Not at hnear
          have hξw_ge : δ₁ / 2 ≤ ‖ξ - w.1‖ := by
            have htri := norm_add_le (w.1 - ξ) (ξ - w₀.1)
            have heq : (w.1 - ξ) + (ξ - w₀.1) = w.1 - w₀.1 := by abel
            rw [heq, norm_sub_rev w.1 ξ] at htri
            have hη_le : η ≤ δ₁ / 2 := min_le_left _ _
            linarith
          have hK_le : poissonKernel N ξ w ≤ (2 * η) * Ck := by
            simp only [poissonKernel, Ck]
            have hsq_le : (δ₁ / 2) ^ 2 ≤ ‖ξ - w.1‖ ^ 2 := by nlinarith [half_pos hδ₁_pos]
            have hexp_np : -(N : ℝ) / 2 ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg N)) (by norm_num)
            have hrpow_le : (‖ξ - w.1‖ ^ 2) ^ (-(N : ℝ) / 2) ≤ ((δ₁ / 2) ^ 2) ^ (-(N : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (half_pos hδ₁_pos)) hsq_le hexp_np
            have h1pos : 0 ≤ 1 - ‖ξ‖ ^ 2 := by
              have hlt : ‖ξ‖ < 1 := mem_ball_zero_iff.mp hξ_ball
              nlinarith [norm_nonneg ξ]
            exact mul_le_mul h1_minus_ξ hrpow_le (Real.rpow_nonneg (sq_nonneg _) _) (by linarith)
          have hg_diff : |g (c + R • w.1) - g p| ≤ 2 * M := by
            calc |g (c + R • w.1) - g p| ≤ |g (c + R • w.1)| + |g p| := abs_sub _ _
              _ ≤ M + M := add_le_add (hbdd w) hgp_bdd
              _ = 2 * M := by ring
          have hη_le2 : η ≤ ε / (16 * (M + 1) * Ck) := min_le_right _ _
          have hprod_le : (2 * η) * Ck * (2 * M) ≤ ε / 4 := by
            have hden : 0 < 16 * (M + 1) * Ck := by positivity
            have hmul : η * (16 * (M + 1) * Ck) ≤ ε := (le_div_iff₀ hden).mp hη_le2
            have h0 : 0 ≤ η * Ck := by positivity
            nlinarith
          have hstep : poissonKernel N ξ w * |g (c + R • w.1) - g p| ≤ (2 * η) * Ck * (2 * M) :=
            mul_le_mul hK_le hg_diff (abs_nonneg _) (by positivity)
          linarith [mul_pos (half_pos hε) hKpos]
      have hbound_int : |∫ w : sphere (0 : E N) 1,
          poissonKernel N ξ w * (g (c + R • w.1) - g p) ∂(sphereProb N)| ≤ ε / 2 + ε / 4 := by
        have h1 : |∫ w : sphere (0 : E N) 1,
            poissonKernel N ξ w * (g (c + R • w.1) - g p) ∂(sphereProb N)| ≤
            ∫ w : sphere (0 : E N) 1,
              ‖poissonKernel N ξ w * (g (c + R • w.1) - g p)‖ ∂(sphereProb N) := by
          simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun w : sphere (0 : E N) 1 => poissonKernel N ξ w * (g (c + R • w.1) - g p))
        have h2 : (∫ w : sphere (0 : E N) 1,
            ‖poissonKernel N ξ w * (g (c + R • w.1) - g p)‖ ∂(sphereProb N)) ≤
            ∫ w : sphere (0 : E N) 1, ((ε / 2) * poissonKernel N ξ w + ε / 4) ∂(sphereProb N) :=
          MeasureTheory.integral_mono hint_diff.norm ((hint_K.const_mul _).add (integrable_const _))
            hpt_bound
        have h3 : (∫ w : sphere (0 : E N) 1, ((ε / 2) * poissonKernel N ξ w + ε / 4) ∂(sphereProb N)) =
            ε / 2 + ε / 4 := by
          rw [MeasureTheory.integral_add (hint_K.const_mul _) (integrable_const _),
              MeasureTheory.integral_const_mul, hsum1, mul_one]
          simp
        linarith
      linarith
    · rw [poissonIntegral_of_notMem_ball hx_in]
      have hx_sph : x ∈ sphere c R := by
        rw [mem_sphere, mem_closedBall] at *
        rw [mem_ball, not_lt] at hx_in
        exact le_antisymm hx hx_in
      have h1 := hδg hx_sph (lt_of_lt_of_le hxd (min_le_left _ _))
      linarith

/-- Any function continuous on `closedBall c R` with the MVP on `ball c R` equals its Poisson
integral on `closedBall c R`. -/
private lemma eq_poissonIntegral_of_hasMVPOn {N : ℕ} (hN : 2 ≤ N) {c : E N} {R : ℝ} (hR : 0 < R)
    {u : E N → ℝ} (hcont : ContinuousOn u (closedBall c R)) (hmvp : HasMVPOn (ball c R) u) :
    ∀ x ∈ closedBall c R, u x = poissonIntegral N c R u x := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  let v : E N → ℝ := poissonIntegral N c R u
  have hv_cont : ContinuousOn v (closedBall c R) :=
    poissonIntegral_continuousOn_closedBall hN hR (hcont.mono sphere_subset_closedBall)
  have hf_cont : Continuous (fun w : sphere (0 : E N) 1 => u (c + R • w.1)) :=
    hcont.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul R)) fun w => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
  obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hv_mvp : HasMVPOn (ball c R) v :=
    (poissonIntegral_regularity hN hR (le_max_right M0 0) hf_cont.aestronglyMeasurable
      (fun w => by simpa [Real.norm_eq_abs] using (hM0 w (Set.mem_univ w)).trans (le_max_left M0 0))).2.2.1
  have hcl : closure (ball c R) = closedBall c R := closure_ball c hR.ne'
  have hfr : frontier (ball c R) = sphere c R := frontier_ball c hR.ne'
  have hsub_diff : ∀ {f1 f2 : E N → ℝ}, HasMVPOn (ball c R) f1 → HasMVPOn (ball c R) f2 →
      ContinuousOn f1 (closedBall c R) → ContinuousOn f2 (closedBall c R) →
      (∀ p ∈ sphere c R, f1 p = f2 p) → ∀ x ∈ closedBall c R, f1 x ≤ f2 x := by
    intro f1 f2 hf1 hf2 hc1 hc2 hbd x hx
    have hdiff_sub : IsSubharmonicOn (ball c R) (fun y => f1 y - f2 y) := by
      refine ⟨hf1.1.sub hf2.1, fun y hy => ⟨1, one_pos, fun r hr _ hcb => ?_⟩⟩
      have h1 := hf1.2 y hy r hr hcb
      have h2 := hf2.2 y hy r hr hcb
      have hc1_s : Continuous (fun w : sphere (0 : E N) 1 => f1 (y + r • w.1)) :=
        hf1.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun w =>
          hcb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2, mul_one])
      have hc2_s : Continuous (fun w : sphere (0 : E N) 1 => f2 (y + r • w.1)) :=
        hf2.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun w =>
          hcb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2, mul_one])
      have hi1 : Integrable (fun w : sphere (0 : E N) 1 => f1 (y + r • w.1)) (sphereProb N) :=
        hc1_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun w : sphere (0 : E N) 1 => f2 (y + r • w.1)) (sphereProb N) :=
        hc2_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_sub hi1 hi2, ← h1, ← h2]
    have hle := max_principle_bounded isOpen_ball isBounded_ball (by rw [hcl]; exact hc1.sub hc2)
      hdiff_sub (M := 0) (fun p hp => by rw [hfr] at hp; linarith [hbd p hp]) x (by rw [hcl]; exact hx)
    linarith
  have hbd_eq : ∀ p ∈ sphere c R, u p = v p := fun p hp => by
    have hnot : p ∉ ball c R := by rw [mem_ball, mem_sphere.mp hp]; exact lt_irrefl R
    exact (poissonIntegral_of_notMem_ball hnot).symm
  intro x hx
  exact le_antisymm (hsub_diff hmvp hv_mvp hcont hv_cont hbd_eq x hx)
    (hsub_diff hv_mvp hmvp hv_cont hcont (fun p hp => (hbd_eq p hp).symm) x hx)

/-- Every function with `HasMVPOn U u` on open `U` is `C^2` and harmonic (`laplacian u = 0`) on `U`. -/
private lemma hasMVPOn_contDiffOn_and_laplacian {N : ℕ} (hN : 2 ≤ N) {U : Set (E N)}
    (hU : IsOpen U) {u : E N → ℝ} (hmvp : HasMVPOn U u) :
    ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, laplacian u x = 0 := by
  have _ : NeZero N := ⟨by omega⟩
  have hloc : ∀ c ∈ U, ∃ R > 0, closedBall c R ⊆ U ∧
      ContDiffOn ℝ 2 u (ball c R) ∧ ∀ x ∈ ball c R, laplacian u x = 0 := by
    intro c hc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
    let R : ℝ := r / 2
    have hR : 0 < R := half_pos hr
    have hcb : closedBall c R ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
    have hmvp_b : HasMVPOn (ball c R) u :=
      ⟨hmvp.1.mono (ball_subset_closedBall.trans hcb),
        fun y hy ρ hρ hsub => hmvp.2 y (hcb (ball_subset_closedBall hy)) ρ hρ
          (hsub.trans (ball_subset_closedBall.trans hcb))⟩
    have heq := eq_poissonIntegral_of_hasMVPOn hN hR (hmvp.1.mono hcb) hmvp_b
    have hf_cont : Continuous (fun w : sphere (0 : E N) 1 => u (c + R • w.1)) :=
      (hmvp.1.mono hcb).comp_continuous (continuous_const.add (continuous_subtype_val.const_smul R))
        fun w => by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
    obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    have hreg := poissonIntegral_regularity hN hR (le_max_right M0 0) hf_cont.aestronglyMeasurable
      (fun w => by simpa [Real.norm_eq_abs] using (hM0 w (Set.mem_univ w)).trans (le_max_left M0 0))
    refine ⟨R, hR, hcb, hreg.1.congr (fun x hx => heq x (ball_subset_closedBall hx)), ?_⟩
    intro x hx
    have hev : u =ᶠ[𝓝 x] poissonIntegral N c R u := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact heq y (ball_subset_closedBall hy)
    have hp2 : ∀ i : Fin N, pderiv i (pderiv i u) x = pderiv i (pderiv i (poissonIntegral N c R u)) x := by
      intro i
      have hp1 : pderiv i u =ᶠ[𝓝 x] pderiv i (poissonIntegral N c R u) := by
        obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := _root_.mem_nhds_iff.mp hev
        filter_upwards [hW_open.mem_nhds hW_mem] with y hy
        unfold pderiv
        have hline : Continuous (fun t : ℝ => y + t • stdBasis i) := by fun_prop
        have h0 : y + (0 : ℝ) • stdBasis i = y := by simp
        apply Filter.EventuallyEq.deriv_eq
        exact hline.continuousAt.eventually (h0.symm ▸
          (Filter.eventually_of_mem (hW_open.mem_nhds hy) hW_sub))
      change deriv (fun t : ℝ => pderiv i u (x + t • stdBasis i)) 0 =
        deriv (fun t : ℝ => pderiv i (poissonIntegral N c R u) (x + t • stdBasis i)) 0
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      apply Filter.EventuallyEq.deriv_eq
      exact hline.continuousAt.eventually (h0.symm ▸ hp1)
    simp only [laplacian, hp2]
    exact hreg.2.1 x hx
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨R, hR, _, hcd, _⟩ := hloc x hx
    exact (hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).contDiffWithinAt
  · obtain ⟨R, hR, _, _, hlap⟩ := hloc x hx
    exact hlap x (mem_ball_self hR)

/-- Interior gradient estimate for harmonic functions: `‖fderiv ℝ u c‖ ≤ (N / R) * M`. -/
private lemma gradient_bound_of_hasMVPOn {N : ℕ} (hN : 2 ≤ N) {c : E N} {R : ℝ} (hR : 0 < R)
    {u : E N → ℝ} (hcont : ContinuousOn u (closedBall c R)) (hmvp : HasMVPOn (ball c R) u)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ x ∈ sphere c R, |u x| ≤ M) :
    ‖fderiv ℝ u c‖ ≤ ((N : ℝ) / R) * M := by
  have _ : NeZero N := ⟨by omega⟩
  have heq := eq_poissonIntegral_of_hasMVPOn hN hR hcont hmvp
  have hev : u =ᶠ[𝓝 c] poissonIntegral N c R u := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with y hy
    exact heq y (ball_subset_closedBall hy)
  rw [hev.fderiv_eq]
  have hf_cont : Continuous (fun w : sphere (0 : E N) 1 => u (c + R • w.1)) :=
    hcont.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul R)) fun w => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
  have hwbdd : ∀ w : sphere (0 : E N) 1, |u (c + R • w.1)| ≤ M := fun w =>
    hbdd _ (by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one])
  exact (poissonIntegral_regularity hN hR hM hf_cont.aestronglyMeasurable hwbdd).2.2.2


/-- Real smooth bounded domain in `E N` (isometric image of `OMA.S_mo_424812.smoothDomain`). -/
private def IsSmoothDomain {N : ℕ} (Ω : Set (E N)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ p ∈ frontier Ω, ∃ U : Set (E N), IsOpen U ∧ p ∈ U ∧
      ∃ ρ : E N → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ p = 0 ∧ fderiv ℝ ρ p ≠ 0 ∧
        ∀ x ∈ U, (x ∈ Ω ↔ ρ x < 0)

/-- Gradient vector in `E N` dual to a continuous linear functional `L : E N →L[ℝ] ℝ`. -/
private noncomputable def gradVec {N : ℕ} (L : E N →L[ℝ] ℝ) : E N :=
  (InnerProductSpace.toDual ℝ (E N)).symm L

private lemma inner_gradVec {N : ℕ} (L : E N →L[ℝ] ℝ) (v : E N) :
    inner ℝ (gradVec L) v = L v := by
  simp [gradVec]

private lemma norm_gradVec {N : ℕ} (L : E N →L[ℝ] ℝ) :
    ‖gradVec L‖ = ‖L‖ := by
  simp [gradVec]

/-- On any open set `U` where a continuous function `ρ` satisfies `x ∈ Ω ↔ ρ x < 0`, `ρ` vanishes
on `frontier Ω ∩ U`. -/
private lemma defining_eq_zero_on_frontier {N : ℕ} {Ω U : Set (E N)}
    (hΩ : IsOpen Ω) (hU : IsOpen U)
    {ρ : E N → ℝ} (hρ_cont : ContinuousOn ρ U) (hiff : ∀ x ∈ U, (x ∈ Ω ↔ ρ x < 0))
    {p : E N} (hp_fr : p ∈ frontier Ω) (hpU : p ∈ U) :
    ρ p = 0 := by
  rcases lt_trichotomy (ρ p) 0 with hlt | heq | hgt
  · have hpΩ : p ∈ Ω := (hiff p hpU).mpr hlt
    have hp_not : p ∉ Ω := by
      have h2 := hp_fr.2
      rwa [hΩ.interior_eq] at h2
    exact absurd hpΩ hp_not
  · exact heq
  · have hopen : IsOpen (U ∩ {x | 0 < ρ x}) :=
      hρ_cont.isOpen_inter_preimage hU isOpen_Ioi
    have hmem : p ∈ U ∩ {x | 0 < ρ x} := ⟨hpU, hgt⟩
    have hdisj : Disjoint (U ∩ {x | 0 < ρ x}) Ω := by
      rw [Set.disjoint_left]
      intro x hx hxΩ
      have hlt : ρ x < 0 := (hiff x hx.1).mp hxΩ
      have hpos : 0 < ρ x := hx.2
      linarith
    have hcl : p ∈ closure Ω := hp_fr.1
    rw [_root_.mem_closure_iff] at hcl
    obtain ⟨y, hy1, hy2⟩ := hcl _ hopen hmem
    exact False.elim (Set.disjoint_left.mp hdisj hy1 hy2)

/-- If `ρ₁, ρ₂` are local `C^1` defining functions for open `Ω` near `p ∈ frontier Ω`, then any
inward direction for `ρ₁` (`fderiv ρ₁ p v < 0`) is non-outward for `ρ₂` (`fderiv ρ₂ p v ≤ 0`). -/
private lemma fderiv_defining_nonpos_of_neg {N : ℕ} {Ω U₁ U₂ : Set (E N)}
    (hΩ : IsOpen Ω) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {ρ₁ ρ₂ : E N → ℝ} (hρ₁ : ContDiffOn ℝ 1 ρ₁ U₁) (hρ₂ : ContDiffOn ℝ 1 ρ₂ U₂)
    (hiff₁ : ∀ x ∈ U₁, (x ∈ Ω ↔ ρ₁ x < 0)) (hiff₂ : ∀ x ∈ U₂, (x ∈ Ω ↔ ρ₂ x < 0))
    {p : E N} (hp_fr : p ∈ frontier Ω) (hp₁ : p ∈ U₁) (hp₂ : p ∈ U₂)
    {v : E N} (hv : fderiv ℝ ρ₁ p v < 0) :
    fderiv ℝ ρ₂ p v ≤ 0 := by
  have hρ₁0 : ρ₁ p = 0 := defining_eq_zero_on_frontier hΩ hU₁ hρ₁.continuousOn hiff₁ hp_fr hp₁
  have hρ₂0 : ρ₂ p = 0 := defining_eq_zero_on_frontier hΩ hU₂ hρ₂.continuousOn hiff₂ hp_fr hp₂
  have hline_der : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) (0 + (1 : ℝ) • v) 0 :=
      (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    convert h1 using 1; simp
  have hd₁ : HasDerivAt (fun t : ℝ => ρ₁ (p + t • v)) (fderiv ℝ ρ₁ p v) 0 := by
    have hf := ((hρ₁.differentiableOn one_ne_zero).differentiableAt (hU₁.mem_nhds hp₁)).hasFDerivAt
    have h0 : p + (0 : ℝ) • v = p := by simp
    have hf0 : HasFDerivAt ρ₁ (fderiv ℝ ρ₁ p) (p + (0 : ℝ) • v) := by rwa [h0]
    exact hf0.comp_hasDerivAt (0 : ℝ) hline_der
  have hd₂ : HasDerivAt (fun t : ℝ => ρ₂ (p + t • v)) (fderiv ℝ ρ₂ p v) 0 := by
    have hf := ((hρ₂.differentiableOn one_ne_zero).differentiableAt (hU₂.mem_nhds hp₂)).hasFDerivAt
    have h0 : p + (0 : ℝ) • v = p := by simp
    have hf0 : HasFDerivAt ρ₂ (fderiv ℝ ρ₂ p) (p + (0 : ℝ) • v) := by rwa [h0]
    exact hf0.comp_hasDerivAt (0 : ℝ) hline_der
  have hslope₁ := hd₁.tendsto_slope_zero_right
  have hslope₂ := hd₂.tendsto_slope_zero_right
  have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (ρ₁ (p + (0 + t) • v) - ρ₁ (p + (0 : ℝ) • v)) < 0 :=
    hslope₁.eventually (isOpen_Iio.mem_nhds hv)
  have hline_cont : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  have hev_U₁ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • v ∈ U₁ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hline_cont.continuousAt.preimage_mem_nhds (by simpa using hU₁.mem_nhds hp₁))
  have hev_U₂ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p + t • v ∈ U₂ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hline_cont.continuousAt.preimage_mem_nhds (by simpa using hU₂.mem_nhds hp₂))
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
  have hev_slope₂ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (ρ₂ (p + (0 + t) • v) - ρ₂ (p + (0 : ℝ) • v)) ≤ 0 := by
    filter_upwards [hev_neg, hev_U₁, hev_U₂, hev_pos] with t ht_neg ht₁ ht₂ ht_pos
    simp only [zero_add, zero_smul, add_zero, hρ₁0, hρ₂0, sub_zero, smul_eq_mul] at ht_neg ⊢
    have hρ₁_neg : ρ₁ (p + t • v) < 0 := by
      have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
      nlinarith
    have htΩ : p + t • v ∈ Ω := (hiff₁ _ ht₁).mpr hρ₁_neg
    have hρ₂_neg : ρ₂ (p + t • v) < 0 := (hiff₂ _ ht₂).mp htΩ
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) hρ₂_neg.le
  exact le_of_tendsto hslope₂ hev_slope₂

/-- Existence of a global `C^∞` defining function `ρ` for any bounded smooth domain `Ω ⊆ E N`. -/
private lemma exists_global_defining {N : ℕ} {Ω : Set (E N)} (hΩ : IsSmoothDomain Ω) :
    ∃ (ρ : E N → ℝ) (W : Set (E N)),
      ContDiff ℝ ∞ ρ ∧ IsOpen W ∧ frontier Ω ⊆ W ∧
      (∀ x ∈ Ω, ρ x < 0) ∧
      (∀ p ∈ frontier Ω, ρ p = 0 ∧ fderiv ℝ ρ p ≠ 0) ∧
      (∀ x ∈ W, (x ∈ Ω ↔ ρ x < 0)) := by
  classical
  obtain ⟨hΩ_open, _, hΩ_bdd, hloc⟩ := hΩ
  have hcl_comp : IsCompact (closure Ω) :=
    hΩ_bdd.closure.isCompact_closure.of_isClosed_subset isClosed_closure subset_closure
  have hfr_comp : IsCompact (frontier Ω) :=
    hcl_comp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hchart : ∀ p ∈ frontier Ω, ∃ r > 0, ∃ U : Set (E N), IsOpen U ∧ closedBall p (2 * r) ⊆ U ∧
      ∃ ρp : E N → ℝ, ContDiffOn ℝ ∞ ρp U ∧ ρp p = 0 ∧
        (∀ y ∈ closedBall p (2 * r), fderiv ℝ ρp y ≠ 0) ∧
        ∀ x ∈ U, (x ∈ Ω ↔ ρp x < 0) := by
    intro p hp
    obtain ⟨U, hU_open, hpU, ρp, hρp_cd, hρp0, hρp_df, hρp_iff⟩ := hloc p hp
    have hdf_cont : ContinuousOn (fderiv ℝ ρp) U :=
      ((hρp_cd.of_le (m := 2) (by decide)).fderiv_of_isOpen hU_open (m := 1)
        (by norm_num)).continuousOn
    have hopen_ne : IsOpen (U ∩ {y | fderiv ℝ ρp y ≠ 0}) :=
      hdf_cont.isOpen_inter_preimage hU_open isOpen_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_ne p ⟨hpU, hρp_df⟩
    refine ⟨δ / 3, by linarith, U, hU_open,
      ((closedBall_subset_ball (by linarith)).trans hball).trans Set.inter_subset_left,
      ρp, hρp_cd, hρp0,
      fun y hy => (hball (closedBall_subset_ball (by linarith) hy)).2, hρp_iff⟩
  choose r_of hr_pos U_of hU_open hcb_sub ρ_of hρ_cd hρ_zero hρ_df hρ_iff using hchart
  have hcover : frontier Ω ⊆ ⋃ p : ↑(frontier Ω), ball p.1 (r_of p.1 p.2) := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr_pos p hp)⟩
  obtain ⟨s, hs_cov⟩ := hfr_comp.elim_finite_subcover
    (fun p : ↑(frontier Ω) => ball p.1 (r_of p.1 p.2))
    (fun _ => isOpen_ball) hcover
  let bump : ∀ p : ↑(frontier Ω), ContDiffBump p.1 := fun p =>
    ⟨r_of p.1 p.2, 2 * r_of p.1 p.2, hr_pos p.1 p.2, by linarith [hr_pos p.1 p.2]⟩
  let term : ↑(frontier Ω) → E N → ℝ := fun p x => (bump p x : ℝ) * ρ_of p.1 p.2 x
  have hterm_cd : ∀ p : ↑(frontier Ω), ContDiff ℝ ∞ (term p) := by
    intro p
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (bump p : E N → ℝ)
    · rw [(bump p).tsupport_eq] at hx
      have hxU : x ∈ U_of p.1 p.2 := hcb_sub p.1 p.2 hx
      exact (bump p).contDiff.contDiffAt.mul ((hρ_cd p.1 p.2).contDiffAt ((hU_open p.1 p.2).mem_nhds hxU))
    · have hmem : (tsupport (bump p : E N → ℝ))ᶜ ∈ 𝓝 x :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hx
      have hev : term p =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with y hy
        simp [term, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let ρ₁ : E N → ℝ := fun x => ∑ p ∈ s, term p x
  have hρ₁_cd : ContDiff ℝ ∞ ρ₁ := ContDiff.sum fun p _ => hterm_cd p
  let W₀ : Set (E N) := ⋃ p ∈ s, ball p.1 (r_of p.1 p.2)
  have hW₀_open : IsOpen W₀ := isOpen_biUnion fun _ _ => isOpen_ball
  have hterm_nonpos_on_Ω : ∀ p : ↑(frontier Ω), ∀ x ∈ Ω, term p x ≤ 0 := by
    intro p x hxΩ
    by_cases hx : x ∈ tsupport (bump p : E N → ℝ)
    · rw [(bump p).tsupport_eq] at hx
      have hxU : x ∈ U_of p.1 p.2 := hcb_sub p.1 p.2 hx
      have hneg : ρ_of p.1 p.2 x < 0 := (hρ_iff p.1 p.2 x hxU).mp hxΩ
      exact mul_nonpos_of_nonneg_of_nonpos (bump p).nonneg hneg.le
    · simp [term, image_eq_zero_of_notMem_tsupport hx]
  have hterm_nonneg_off_Ω : ∀ p : ↑(frontier Ω), ∀ x, x ∉ Ω → 0 ≤ term p x := by
    intro p x hxΩ
    by_cases hx : x ∈ tsupport (bump p : E N → ℝ)
    · rw [(bump p).tsupport_eq] at hx
      have hxU : x ∈ U_of p.1 p.2 := hcb_sub p.1 p.2 hx
      have hnn : 0 ≤ ρ_of p.1 p.2 x := not_lt.mp (fun hlt => hxΩ ((hρ_iff p.1 p.2 x hxU).mpr hlt))
      exact mul_nonneg (bump p).nonneg hnn
    · simp [term, image_eq_zero_of_notMem_tsupport hx]
  have hρ₁_neg_on_W₀_inter_Ω : ∀ x ∈ W₀, (x ∈ Ω ↔ ρ₁ x < 0) := by
    intro x hxW
    constructor
    · intro hxΩ
      obtain ⟨q, hqs, hxq⟩ := Set.mem_iUnion₂.mp hxW
      have hq_one : (bump q x : ℝ) = 1 :=
        (bump q).one_of_mem_closedBall (ball_subset_closedBall hxq)
      have hxU : x ∈ U_of q.1 q.2 :=
        hcb_sub q.1 q.2 (closedBall_subset_closedBall (by linarith [hr_pos q.1 q.2])
          (ball_subset_closedBall hxq))
      have hq_neg : term q x < 0 := by
        simp only [term, hq_one, one_mul]
        exact (hρ_iff q.1 q.2 x hxU).mp hxΩ
      have hsum_le : ρ₁ x ≤ term q x := by
        dsimp only [ρ₁]
        rw [← Finset.add_sum_erase s (fun p => term p x) hqs]
        have hrest : ∑ p ∈ s.erase q, term p x ≤ 0 :=
          Finset.sum_nonpos fun p _ => hterm_nonpos_on_Ω p x hxΩ
        linarith
      linarith
    · intro hlt
      by_contra hxΩ
      have hnn : 0 ≤ ρ₁ x := Finset.sum_nonneg fun p _ => hterm_nonneg_off_Ω p x hxΩ
      linarith
  have hρ₁_fr : ∀ x ∈ frontier Ω, ρ₁ x = 0 ∧ fderiv ℝ ρ₁ x ≠ 0 := by
    intro x hx_fr
    have hterm_zero : ∀ p ∈ s, term p x = 0 := by
      intro p _
      by_cases hx : x ∈ tsupport (bump p : E N → ℝ)
      · rw [(bump p).tsupport_eq] at hx
        have hxU : x ∈ U_of p.1 p.2 := hcb_sub p.1 p.2 hx
        have h0 := defining_eq_zero_on_frontier hΩ_open (hU_open p.1 p.2)
          (hρ_cd p.1 p.2).continuousOn (hρ_iff p.1 p.2) hx_fr hxU
        simp [term, h0]
      · simp [term, image_eq_zero_of_notMem_tsupport hx]
    refine ⟨Finset.sum_eq_zero hterm_zero, ?_⟩
    obtain ⟨q, hqs, hxq⟩ := Set.mem_iUnion₂.mp (hs_cov hx_fr)
    have hq_cb : x ∈ closedBall q.1 (2 * r_of q.1 q.2) :=
      closedBall_subset_closedBall (by linarith [hr_pos q.1 q.2]) (ball_subset_closedBall hxq)
    have hq_one : (bump q x : ℝ) = 1 :=
      (bump q).one_of_mem_closedBall (ball_subset_closedBall hxq)
    have hxUq : x ∈ U_of q.1 q.2 := hcb_sub q.1 q.2 hq_cb
    have hq_df_ne : fderiv ℝ (ρ_of q.1 q.2) x ≠ 0 := hρ_df q.1 q.2 x hq_cb
    let v : E N := -gradVec (fderiv ℝ (ρ_of q.1 q.2) x)
    have hv_neg : fderiv ℝ (ρ_of q.1 q.2) x v < 0 := by
      rw [← inner_gradVec, inner_neg_right, real_inner_self_eq_norm_sq, norm_gradVec]
      have hpos : 0 < ‖fderiv ℝ (ρ_of q.1 q.2) x‖ := norm_pos_iff.mpr hq_df_ne
      nlinarith
    have hfd_term : ∀ p : ↑(frontier Ω),
        fderiv ℝ (term p) x v ≤ if p = q then fderiv ℝ (ρ_of q.1 q.2) x v else 0 := by
      intro p
      by_cases hx : x ∈ tsupport (bump p : E N → ℝ)
      · rw [(bump p).tsupport_eq] at hx
        have hxUp : x ∈ U_of p.1 p.2 := hcb_sub p.1 p.2 hx
        have hρp0 : ρ_of p.1 p.2 x = 0 :=
          defining_eq_zero_on_frontier hΩ_open (hU_open p.1 p.2)
            (hρ_cd p.1 p.2).continuousOn (hρ_iff p.1 p.2) hx_fr hxUp
        have h1 : HasFDerivAt (fun y => (bump p y : ℝ)) (fderiv ℝ (fun y => (bump p y : ℝ)) x) x :=
          (((bump p).contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt
        have h2 : HasFDerivAt (ρ_of p.1 p.2) (fderiv ℝ (ρ_of p.1 p.2) x) x :=
          (((hρ_cd p.1 p.2).of_le (m := 1) (by decide)).differentiableOn
            one_ne_zero).differentiableAt ((hU_open p.1 p.2).mem_nhds hxUp) |>.hasFDerivAt
        have hmul : HasFDerivAt (fun y => (bump p y : ℝ) * ρ_of p.1 p.2 y)
            ((bump p x : ℝ) • fderiv ℝ (ρ_of p.1 p.2) x +
              (ρ_of p.1 p.2 x) • fderiv ℝ (fun y => (bump p y : ℝ)) x) x := h1.mul h2
        have hval : fderiv ℝ (term p) x v = (bump p x : ℝ) * fderiv ℝ (ρ_of p.1 p.2) x v := by
          change fderiv ℝ (fun y => (bump p y : ℝ) * ρ_of p.1 p.2 y) x v = _
          rw [hmul.fderiv]
          simp [hρp0]
        rw [hval]
        split_ifs with hpq
        · subst hpq
          rw [hq_one, one_mul]
        · have hle0 : fderiv ℝ (ρ_of p.1 p.2) x v ≤ 0 :=
            fderiv_defining_nonpos_of_neg hΩ_open (hU_open q.1 q.2) (hU_open p.1 p.2)
              ((hρ_cd q.1 q.2).of_le (m := 1) (by decide))
              ((hρ_cd p.1 p.2).of_le (m := 1) (by decide))
              (hρ_iff q.1 q.2) (hρ_iff p.1 p.2) hx_fr hxUq hxUp hv_neg
          exact mul_nonpos_of_nonneg_of_nonpos (bump p).nonneg hle0
      · have hev : term p =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
          simp [term, image_eq_zero_of_notMem_tsupport hy]
        have h0 : fderiv ℝ (term p) x = 0 := by simp [hev.fderiv_eq]
        have hne_q : p ≠ q := by
          intro heq
          rw [heq] at hx
          apply hx
          rw [(bump q).tsupport_eq]
          exact hq_cb
        simp [h0, hne_q]
    have hfd_sum : fderiv ℝ ρ₁ x = ∑ p ∈ s, fderiv ℝ (term p) x := by
      have h1 : HasFDerivAt ρ₁ (∑ p ∈ s, fderiv ℝ (term p) x) x :=
        HasFDerivAt.fun_sum fun p _ =>
          (((hterm_cd p).of_le (m := 1) (by decide)).differentiable one_ne_zero x).hasFDerivAt
      exact h1.fderiv
    have hfd_neg : fderiv ℝ ρ₁ x v < 0 := by
      rw [hfd_sum, sum_apply]
      calc ∑ p ∈ s, fderiv ℝ (term p) x v
          ≤ ∑ p ∈ s, (if p = q then fderiv ℝ (ρ_of q.1 q.2) x v else 0) :=
            Finset.sum_le_sum fun p _ => hfd_term p
        _ = fderiv ℝ (ρ_of q.1 q.2) x v := by simp [hqs]
        _ < 0 := hv_neg
    intro h0
    rw [h0] at hfd_neg
    simp at hfd_neg
  let K_in : Set (E N) := closure Ω \ W₀
  have hK_in_comp : IsCompact K_in := hcl_comp.diff hW₀_open
  have hK_in_sub : K_in ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    have hx_fr : x ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]
      exact ⟨hx.1, hxΩ⟩
    exact hx.2 (hs_cov hx_fr)
  have hin_ball : ∀ x ∈ K_in, ∃ r > 0, closedBall x (2 * r) ⊆ Ω := by
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ_open x (hK_in_sub hx)
    exact ⟨δ / 3, by linarith, (closedBall_subset_ball (by linarith)).trans hball⟩
  choose r_in hr_in_pos hcb_in using hin_ball
  obtain ⟨t, ht_cov⟩ := hK_in_comp.elim_finite_subcover
    (fun x : ↑K_in => ball x.1 (r_in x.1 x.2)) (fun _ => isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_in_pos x hx)⟩)
  let bump_in : ∀ x : ↑K_in, ContDiffBump x.1 := fun x =>
    ⟨r_in x.1 x.2, 2 * r_in x.1 x.2, hr_in_pos x.1 x.2, by linarith [hr_in_pos x.1 x.2]⟩
  let ψ_in : E N → ℝ := fun y => ∑ x ∈ t, (bump_in x y : ℝ)
  have hψ_cd : ContDiff ℝ ∞ ψ_in := ContDiff.sum fun x _ => (bump_in x).contDiff
  let C_in : Set (E N) := ⋃ x ∈ t, closedBall x.1 (2 * r_in x.1 x.2)
  have hC_in_closed : IsClosed C_in :=
    isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  have hC_in_sub : C_in ⊆ Ω := by
    intro y hy
    obtain ⟨x, _, hyx⟩ := Set.mem_iUnion₂.mp hy
    exact hcb_in x.1 x.2 hyx
  have hψ_zero_off : ∀ y, y ∉ C_in → ψ_in y = 0 := by
    intro y hy
    refine Finset.sum_eq_zero fun x hxt => ?_
    apply image_eq_zero_of_notMem_tsupport
    rw [(bump_in x).tsupport_eq]
    intro hm
    exact hy (Set.mem_iUnion₂.mpr ⟨x, hxt, hm⟩)
  let ρ : E N → ℝ := fun y => ρ₁ y - ψ_in y
  let W : Set (E N) := W₀ \ C_in
  refine ⟨ρ, W, hρ₁_cd.sub hψ_cd, hW₀_open.sdiff hC_in_closed, ?_, ?_, ?_, ?_⟩
  · -- `frontier Ω ⊆ W`
    intro p hp
    refine ⟨hs_cov hp, fun hm => ?_⟩
    have hpΩ : p ∈ Ω := hC_in_sub hm
    have hnot : p ∉ Ω := by
      have h2 := hp.2; rwa [hΩ_open.interior_eq] at h2
    exact hnot hpΩ
  · -- `∀ x ∈ Ω, ρ x < 0`
    intro x hxΩ
    have hρ₁_le : ρ₁ x ≤ 0 := Finset.sum_nonpos fun p _ => hterm_nonpos_on_Ω p x hxΩ
    have hψ_nn : 0 ≤ ψ_in x := Finset.sum_nonneg fun z _ => (bump_in z).nonneg
    by_cases hxW : x ∈ W₀
    · have hlt : ρ₁ x < 0 := (hρ₁_neg_on_W₀_inter_Ω x hxW).mp hxΩ
      dsimp only [ρ]; linarith
    · have hxK : x ∈ K_in := ⟨subset_closure hxΩ, hxW⟩
      obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht_cov hxK)
      have hz1 : (bump_in z x : ℝ) = 1 :=
        (bump_in z).one_of_mem_closedBall (ball_subset_closedBall hxz)
      have hψ_ge1 : 1 ≤ ψ_in x := by
        dsimp only [ψ_in]
        rw [← Finset.add_sum_erase t (fun u => (bump_in u x : ℝ)) hzt, hz1]
        have hrest : 0 ≤ ∑ u ∈ t.erase z, (bump_in u x : ℝ) :=
          Finset.sum_nonneg fun u _ => (bump_in u).nonneg
        linarith
      dsimp only [ρ]; linarith
  · -- `∀ p ∈ frontier Ω, ρ p = 0 ∧ fderiv ℝ ρ p ≠ 0`
    intro p hp
    have hpW : p ∈ W := by
      refine ⟨hs_cov hp, fun hm => ?_⟩
      have hpΩ : p ∈ Ω := hC_in_sub hm
      have hnot : p ∉ Ω := by
        have h2 := hp.2; rwa [hΩ_open.interior_eq] at h2
      exact hnot hpΩ
    have hev : ρ =ᶠ[𝓝 p] ρ₁ := by
      filter_upwards [(hW₀_open.sdiff hC_in_closed).mem_nhds hpW] with y hy
      simp [ρ, hψ_zero_off y hy.2]
    refine ⟨by simp [ρ, (hρ₁_fr p hp).1, hψ_zero_off p hpW.2], ?_⟩
    rw [hev.fderiv_eq]
    exact (hρ₁_fr p hp).2
  · -- `∀ x ∈ W, x ∈ Ω ↔ ρ x < 0`
    intro x hx
    simp only [ρ, hψ_zero_off x hx.2, sub_zero]
    exact hρ₁_neg_on_W₀_inter_Ω x hx.1

/-- Collar geometry of a bounded smooth domain given a global defining function `(ρ, W)`:
uniform exterior ball radius `R₀`, distance equivalence `-ρ(x) ≍ dist(x, frontier Ω)` on the
collar `{x ∈ Ω | -ρ x ≤ ε₀}`, interior ball inclusion, and `C^2` bounds on `closure Ω`. -/
private lemma smoothDomain_collar_geometry {N : ℕ} {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {ρ : E N → ℝ} {W : Set (E N)} (hρ_cd : ContDiff ℝ ∞ ρ) (hW_open : IsOpen W)
    (hfr_sub : frontier Ω ⊆ W) (hρ_neg : ∀ x ∈ Ω, ρ x < 0)
    (hρ_fr : ∀ p ∈ frontier Ω, ρ p = 0 ∧ fderiv ℝ ρ p ≠ 0)
    (hρ_iff : ∀ x ∈ W, (x ∈ Ω ↔ ρ x < 0)) :
    ∃ (R₀ ε₀ C_dist c_in M_ρ : ℝ),
      0 < R₀ ∧ 0 < ε₀ ∧ 0 < C_dist ∧ 0 < c_in ∧ 0 < M_ρ ∧
      (∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ) ∧
      (∀ x ∈ Ω, -ρ x ≤ ε₀ → x ∈ W) ∧
      (∀ x ∈ Ω, -ρ x ≤ ε₀ → ∃ p ∈ frontier Ω, dist x p ≤ C_dist * (-ρ x)) ∧
      (∀ x ∈ Ω, -ρ x ≤ ε₀ → closedBall x (c_in * (-ρ x)) ⊆ Ω) ∧
      (∀ x ∈ closure Ω, ‖fderiv ℝ ρ x‖ ≤ M_ρ ∧ |laplacian ρ x| ≤ M_ρ) := by
  have hcl_comp : IsCompact (closure Ω) :=
    hΩ_bdd.closure.isCompact_closure.of_isClosed_subset isClosed_closure subset_closure
  have hfr_comp : IsCompact (frontier Ω) :=
    hcl_comp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hdf_cont : Continuous (fderiv ℝ ρ) :=
    ((hρ_cd.of_le (m := 2) (by decide)).contDiffOn.fderiv_of_isOpen isOpen_univ (m := 1)
      (by norm_num)).continuousOn |> continuousOn_univ.mp
  have hlap_cont : Continuous (laplacian ρ) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuousOn_univ.mp
      (contDiffOn_pderiv isOpen_univ (contDiffOn_pderiv isOpen_univ
        (hρ_cd.of_le (m := 2) (by decide)).contDiffOn i) i).continuousOn
  by_cases hfr_empty : frontier Ω = ∅
  · obtain ⟨M1, hM1⟩ := hcl_comp.exists_bound_of_continuousOn hdf_cont.continuousOn
    obtain ⟨M2, hM2⟩ := hcl_comp.exists_bound_of_continuousOn hlap_cont.continuousOn
    have hΩ_eq_cl : Ω = closure Ω := by
      ext x; constructor
      · exact fun hx => subset_closure hx
      · intro hx; by_contra hxΩ
        have : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx, hxΩ⟩
        rw [hfr_empty] at this; exact this
    have hΩ_comp : IsCompact Ω := hΩ_eq_cl.symm ▸ hcl_comp
    by_cases hΩ_ne : Ω.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := hΩ_comp.exists_isMinOn hΩ_ne
        (hρ_cd.continuous.neg.continuousOn)
      have hpos : 0 < -ρ x0 := neg_pos.mpr (hρ_neg x0 hx0)
      refine ⟨1, (-ρ x0) / 2, 1, 1, max (max M1 M2) 0 + 1, one_pos, half_pos hpos, one_pos, one_pos,
        by positivity, fun p hp => by rw [hfr_empty] at hp; exact False.elim hp,
        fun x hx hle => by have h1 : -ρ x0 ≤ -ρ x := hmin hx; linarith,
        fun x hx hle => by have h1 : -ρ x0 ≤ -ρ x := hmin hx; linarith,
        fun x hx hle => by have h1 : -ρ x0 ≤ -ρ x := hmin hx; linarith, fun x hx => ?_⟩
      refine ⟨(hM1 x hx).trans (by linarith [le_max_left M1 M2, le_max_left (max M1 M2) 0]),
        (by simpa [Real.norm_eq_abs] using hM2 x hx : |laplacian ρ x| ≤ M2).trans
          (by linarith [le_max_right M1 M2, le_max_left (max M1 M2) 0])⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hΩ_ne
      refine ⟨1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos,
        fun p hp => by rw [hfr_empty] at hp; exact False.elim hp,
        fun x hx => by rw [hΩ_ne] at hx; exact False.elim hx,
        fun x hx => by rw [hΩ_ne] at hx; exact False.elim hx,
        fun x hx => by rw [hΩ_ne] at hx; exact False.elim hx,
        fun x hx => by rw [hΩ_ne, closure_empty] at hx; exact False.elim hx⟩
  have hfr_ne : (frontier Ω).Nonempty := Set.nonempty_iff_ne_empty.mpr hfr_empty
  obtain ⟨p_min, hp_min_mem, hp_min⟩ :=
    hfr_comp.exists_isMinOn hfr_ne (hdf_cont.norm.continuousOn)
  let m : ℝ := ‖fderiv ℝ ρ p_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hρ_fr p_min hp_min_mem).2
  have hm_le : ∀ p ∈ frontier Ω, m ≤ ‖fderiv ℝ ρ p‖ := fun p hp => hp_min hp
  have htube : ∃ δ₁ > 0, ∀ p ∈ frontier Ω, closedBall p δ₁ ⊆ W := by
    have hcov : ∀ p ∈ frontier Ω, ∃ r > 0, closedBall p (2 * r) ⊆ W := by
      intro p hp
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open p (hfr_sub hp)
      exact ⟨δ / 3, by linarith, (closedBall_subset_ball (by linarith)).trans hball⟩
    choose r_t hr_t hcb_t using hcov
    obtain ⟨sf, hsf⟩ := hfr_comp.elim_finite_subcover
      (fun p : ↑(frontier Ω) => ball p.1 (r_t p.1 p.2)) (fun _ => isOpen_ball)
      (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr_t p hp)⟩)
    have hsf_ne : sf.Nonempty := by
      obtain ⟨p0, hp0⟩ := hfr_ne
      obtain ⟨q, hq, _⟩ := Set.mem_iUnion₂.mp (hsf hp0)
      exact ⟨q, hq⟩
    let δ₁ : ℝ := sf.inf' hsf_ne (fun p => r_t p.1 p.2)
    have hδ₁_pos : 0 < δ₁ := (Finset.lt_inf'_iff hsf_ne).mpr fun p _ => hr_t p.1 p.2
    refine ⟨δ₁, hδ₁_pos, fun p hp x hx => ?_⟩
    obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hsf hp)
    have hδ_le : δ₁ ≤ r_t q.1 q.2 := Finset.inf'_le (fun p => r_t p.1 p.2) hqs
    apply hcb_t q.1 q.2
    rw [mem_closedBall] at hx ⊢
    rw [mem_ball] at hpq
    calc dist x q.1 ≤ dist x p + dist p q.1 := dist_triangle x p q.1
      _ ≤ δ₁ + r_t q.1 q.2 := add_le_add hx hpq.le
      _ ≤ 2 * r_t q.1 q.2 := by linarith
  obtain ⟨δ₁, hδ₁_pos, htube_W⟩ := htube
  obtain ⟨R_dom, hR_dom⟩ := hΩ_bdd.closure.subset_ball (0 : E N)
  let R_big : ℝ := max R_dom 0 + δ₁ + 1
  have hbig_sub : ∀ x ∈ closure Ω, closedBall x δ₁ ⊆ closedBall (0 : E N) R_big := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff]
    have hx_norm : ‖x‖ < R_dom := mem_ball_zero_iff.mp (hR_dom hx)
    have hyx : ‖y - x‖ ≤ δ₁ := by simpa [mem_closedBall, dist_eq_norm] using hy
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel] at htri
    linarith [le_max_left R_dom 0]
  obtain ⟨M1_0, hM1_0⟩ := (isCompact_closedBall (0 : E N) R_big).exists_bound_of_continuousOn
    hdf_cont.continuousOn
  obtain ⟨M2_0, hM2_0⟩ := (isCompact_closedBall (0 : E N) R_big).exists_bound_of_continuousOn
    hlap_cont.continuousOn
  have hp_lip : ∀ i : Fin N, ∃ L_i ≥ 0, ∀ x ∈ closedBall (0 : E N) R_big,
      ∀ y ∈ closedBall (0 : E N) R_big, |pderiv i ρ y - pderiv i ρ x| ≤ L_i * ‖y - x‖ := by
    intro i
    have hp_cd2 : ContDiffOn ℝ 2 (pderiv i ρ) Set.univ :=
      contDiffOn_pderiv isOpen_univ (hρ_cd.of_le (m := 3) (by decide)).contDiffOn i
    have hfd_p_cont : Continuous (fderiv ℝ (pderiv i ρ)) :=
      continuousOn_univ.mp (hp_cd2.fderiv_of_isOpen isOpen_univ (m := 1) (by norm_num)).continuousOn
    obtain ⟨B_i, hB_i⟩ := (isCompact_closedBall (0 : E N) R_big).exists_bound_of_continuousOn
      hfd_p_cont.continuousOn
    refine ⟨max B_i 0, le_max_right B_i 0, fun x hx y hy => ?_⟩
    have h1 := (convex_closedBall (0 : E N) R_big).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => ((hp_cd2.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
        Filter.univ_mem)
      (fun z hz => (hB_i z hz).trans (le_max_left B_i 0)) hx hy
    simpa [Real.norm_eq_abs] using h1
  choose L_coord hL_coord_nn hL_coord using hp_lip
  let M1 : ℝ := max M1_0 0 + 1
  let L : ℝ := (∑ i : Fin N, L_coord i) + 1
  let M_ρ : ℝ := max (max M1 (max M2_0 0 + 1)) 1
  have hM1_pos : 0 < M1 := by positivity
  have hL_pos : 0 < L := by
    have : 0 ≤ ∑ i : Fin N, L_coord i := Finset.sum_nonneg fun i _ => hL_coord_nn i
    dsimp only [L]; linarith
  have hM_ρ_pos : 0 < M_ρ := by positivity
  have hdf_bdd : ∀ y ∈ closedBall (0 : E N) R_big, ‖fderiv ℝ ρ y‖ ≤ M1 := fun y hy => by
    have := (hM1_0 y hy).trans (le_max_left M1_0 0); dsimp only [M1]; linarith
  have hρ_lip : ∀ x ∈ closedBall (0 : E N) R_big, ∀ y ∈ closedBall (0 : E N) R_big,
      |ρ y - ρ x| ≤ M1 * ‖y - x‖ := by
    intro x hx y hy
    have h1 := (convex_closedBall (0 : E N) R_big).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero z)
      hdf_bdd hx hy
    simpa [Real.norm_eq_abs] using h1
  have hdf_lip : ∀ x ∈ closedBall (0 : E N) R_big, ∀ y ∈ closedBall (0 : E N) R_big,
      ‖fderiv ℝ ρ y - fderiv ℝ ρ x‖ ≤ L * ‖y - x‖ := by
    intro x hx y hy
    rw [clm_eq_sum_proj (fderiv ℝ ρ y - fderiv ℝ ρ x)]
    have hproj_le : ∀ i : Fin N, ‖(EuclideanSpace.proj i : E N →L[ℝ] ℝ)‖ ≤ 1 := by
      intro i
      rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
      intro v
      rw [one_mul]
      exact PiLp.norm_apply_le v i
    calc ‖∑ i : Fin N, ((fderiv ℝ ρ y - fderiv ℝ ρ x) (stdBasis i)) •
            (EuclideanSpace.proj i : E N →L[ℝ] ℝ)‖
        ≤ ∑ i : Fin N, ‖((fderiv ℝ ρ y - fderiv ℝ ρ x) (stdBasis i)) •
            (EuclideanSpace.proj i : E N →L[ℝ] ℝ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, L_coord i * ‖y - x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hsub_p : (fderiv ℝ ρ y - fderiv ℝ ρ x) (stdBasis i) = pderiv i ρ y - pderiv i ρ x := by
            have hd1 := ((hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero y)
            have hd2 := ((hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero x)
            simp [pderiv_eq_fderiv hd1 i, pderiv_eq_fderiv hd2 i]
          rw [hsub_p]
          calc |pderiv i ρ y - pderiv i ρ x| * ‖(EuclideanSpace.proj i : E N →L[ℝ] ℝ)‖
              ≤ (L_coord i * ‖y - x‖) * 1 :=
                mul_le_mul (hL_coord i x hx y hy) (hproj_le i) (norm_nonneg _)
                  (mul_nonneg (hL_coord_nn i) (norm_nonneg _))
            _ = L_coord i * ‖y - x‖ := mul_one _
      _ = (∑ i : Fin N, L_coord i) * ‖y - x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ L * ‖y - x‖ := by
          have : ∑ i : Fin N, L_coord i ≤ L := by dsimp only [L]; linarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hρ_taylor : ∀ x ∈ closedBall (0 : E N) R_big, ∀ y ∈ closedBall (0 : E N) R_big,
      |ρ y - ρ x - fderiv ℝ ρ x (y - x)| ≤ L * ‖y - x‖ ^ 2 := by
    intro x hx y hy
    let h : E N := y - x
    let g : ℝ → ℝ := fun t => ρ (x + t • h) - t * fderiv ℝ ρ x h
    have hg_der : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g ((fderiv ℝ ρ (x + t • h) - fderiv ℝ ρ x) h) t := by
      intro t _
      have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
        have h1 : HasDerivAt (fun s : ℝ => x + s • h) (0 + (1 : ℝ) • h) t :=
          (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const h)
        convert h1 using 1; simp
      have h1 : HasDerivAt (fun s : ℝ => ρ (x + s • h)) (fderiv ℝ ρ (x + t • h) h) t :=
        (((hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt
          t hline
      have h2 : HasDerivAt (fun s : ℝ => s * fderiv ℝ ρ x h) (1 * fderiv ℝ ρ x h) t :=
        (hasDerivAt_id t).mul_const _
      have hsub : HasDerivAt (fun s : ℝ => ρ (x + s • h) - s * fderiv ℝ ρ x h)
          (fderiv ℝ ρ (x + t • h) h - 1 * fderiv ℝ ρ x h) t := h1.sub h2
      convert hsub using 1; simp
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun t => (fderiv ℝ ρ (x + t • h) - fderiv ℝ ρ x) h) zero_lt_one
      (fun t ht => (hg_der t ht).continuousAt.continuousWithinAt)
      (fun t ht => hg_der t ⟨ht.1.le, ht.2.le⟩)
    have hxc : x + c • h ∈ closedBall (0 : E N) R_big := by
      have heq : x + c • h = (1 - c) • x + c • y := by simp only [h]; module
      rw [heq]
      exact convex_closedBall (0 : E N) R_big hx hy (by linarith [hc.2]) hc.1.le (by ring)
    have hrem : ρ y - ρ x - fderiv ℝ ρ x h = (fderiv ℝ ρ (x + c • h) - fderiv ℝ ρ x) h := by
      have hg1 : g 1 = ρ y - fderiv ℝ ρ x h := by simp [g, h]
      have hg0 : g 0 = ρ x := by simp [g]
      have hslope : g 1 - g 0 = (fderiv ℝ ρ (x + c • h) - fderiv ℝ ρ x) h := by
        simpa [sub_zero, div_one] using hc_eq.symm
      linarith
    rw [hrem]
    calc |(fderiv ℝ ρ (x + c • h) - fderiv ℝ ρ x) h|
        = ‖(fderiv ℝ ρ (x + c • h) - fderiv ℝ ρ x) h‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ ρ (x + c • h) - fderiv ℝ ρ x‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖(x + c • h) - x‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (hdf_lip x hx (x + c • h) hxc) (norm_nonneg h)
      _ = L * (c * ‖h‖) * ‖h‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc.1]
      _ ≤ L * (1 * ‖h‖) * ‖h‖ := by
          have hc_le : c * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hc.2.le (norm_nonneg h)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hL_pos.le) (norm_nonneg h)
      _ = L * ‖y - x‖ ^ 2 := by ring
  let R₀ : ℝ := min (δ₁ / 3) (m / (4 * L))
  have hR₀_pos : 0 < R₀ := lt_min (by linarith) (div_pos hm_pos (by positivity))
  have hext_ball : ∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ := by
    intro p hp
    let g := gradVec (fderiv ℝ ρ p)
    have hg_norm : ‖g‖ = ‖fderiv ℝ ρ p‖ := norm_gradVec _
    have hg_ge : m ≤ ‖g‖ := by rw [hg_norm]; exact hm_le p hp
    have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le hm_pos hg_ge
    let ν : E N := ‖g‖⁻¹ • g
    have hν_norm : ‖ν‖ = 1 := by
      simp [ν, norm_smul, inv_mul_cancel₀ hg_pos.ne']
    let q : E N := p + R₀ • ν
    refine ⟨q, ?_, ?_⟩
    · rw [dist_eq_norm, show p - q = -(R₀ • ν) by simp [q], norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR₀_pos, hν_norm, mul_one]
    · intro x hx
      have hxq : ‖x - q‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hx
      have hxp : ‖x - p‖ ≤ δ₁ := by
        have htri := norm_add_le (x - q) (q - p)
        rw [sub_add_sub_cancel] at htri
        have hqp : ‖q - p‖ = R₀ := by
          simp [q, norm_smul, Real.norm_eq_abs, abs_of_pos hR₀_pos, hν_norm]
        have hR_le : R₀ ≤ δ₁ / 3 := min_le_left _ _
        linarith
      have hxW : x ∈ W := htube_W p hp (by simpa [mem_closedBall, dist_eq_norm] using hxp)
      have hp_big : p ∈ closedBall (0 : E N) R_big :=
        hbig_sub p (frontier_subset_closure hp) (mem_closedBall_self hδ₁_pos.le)
      have hx_big : x ∈ closedBall (0 : E N) R_big :=
        hbig_sub p (frontier_subset_closure hp) (by simpa [mem_closedBall, dist_eq_norm] using hxp)
      have htay := hρ_taylor p hp_big x hx_big
      rw [(hρ_fr p hp).1, sub_zero] at htay
      have hinner_ge : ‖x - p‖ ^ 2 < 2 * R₀ * inner ℝ ν (x - p) := by
        have hsq : ‖x - q‖ ^ 2 < R₀ ^ 2 := by nlinarith [norm_nonneg (x - q)]
        have hsub : x - q = (x - p) - R₀ • ν := by simp [q]; abel
        rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hR₀_pos, hν_norm,
          mul_one, inner_smul_right, real_inner_comm ν (x - p)] at hsq
        linarith
      have hfd_eq : fderiv ℝ ρ p (x - p) = ‖g‖ * inner ℝ ν (x - p) := by
        rw [← inner_gradVec]
        change inner ℝ g (x - p) = ‖g‖ * inner ℝ (‖g‖⁻¹ • g) (x - p)
        rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul]
      have hρx_nn : 0 ≤ ρ x := by
        have h1 : fderiv ℝ ρ p (x - p) - L * ‖x - p‖ ^ 2 ≤ ρ x := by
          linarith [(abs_le.mp htay).1]
        have hR_le2 : R₀ ≤ m / (4 * L) := min_le_right _ _
        have h4LR : 4 * L * R₀ ≤ m := by
          have hden : 0 < 4 * L := by positivity
          have := (le_div_iff₀ hden).mp hR_le2
          linarith
        have h2 : L * ‖x - p‖ ^ 2 ≤ ‖g‖ * inner ℝ ν (x - p) := by
          have hmul : ‖g‖ * ‖x - p‖ ^ 2 ≤ ‖g‖ * (2 * R₀ * inner ℝ ν (x - p)) :=
            mul_le_mul_of_nonneg_left hinner_ge.le hg_pos.le
          have h2L : 2 * R₀ * L * ‖x - p‖ ^ 2 ≤ ‖g‖ * ‖x - p‖ ^ 2 := by
            have hcoef : 2 * R₀ * L ≤ ‖g‖ := by nlinarith
            exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          have : 2 * R₀ * (L * ‖x - p‖ ^ 2) ≤ 2 * R₀ * (‖g‖ * inner ℝ ν (x - p)) := by linarith
          exact le_of_mul_le_mul_left this (by positivity)
        linarith
      intro hxΩ
      exact not_lt.mpr hρx_nn ((hρ_iff x hxW).mp hxΩ)
  let δ₂ : ℝ := min (δ₁ / 2) (m / (4 * L))
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hδ₁_pos) (div_pos hm_pos (by positivity))
  let U_tube : Set (E N) := ⋃ p ∈ frontier Ω, ball p δ₂
  have hU_tube_open : IsOpen U_tube := isOpen_biUnion fun _ _ => isOpen_ball
  let K_core : Set (E N) := closure Ω \ U_tube
  have hK_core_comp : IsCompact K_core := hcl_comp.diff hU_tube_open
  have hK_core_sub : K_core ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    have hx_fr : x ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]; exact ⟨hx.1, hxΩ⟩
    exact hx.2 (Set.mem_iUnion₂.mpr ⟨x, hx_fr, mem_ball_self hδ₂_pos⟩)
  have hε_core : ∃ ε_c > 0, ∀ x ∈ Ω, -ρ x ≤ ε_c → x ∈ U_tube := by
    by_cases hKc : K_core.Nonempty
    · obtain ⟨x0, hx0, hmin⟩ := hK_core_comp.exists_isMinOn hKc (hρ_cd.continuous.neg.continuousOn)
      have hpos : 0 < -ρ x0 := neg_pos.mpr (hρ_neg x0 (hK_core_sub hx0))
      refine ⟨(-ρ x0) / 2, half_pos hpos, fun x hxΩ hle => ?_⟩
      by_contra hxU
      have hxK : x ∈ K_core := ⟨subset_closure hxΩ, hxU⟩
      have h1 : -ρ x0 ≤ -ρ x := hmin hxK
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKc
      refine ⟨1, one_pos, fun x hxΩ _ => ?_⟩
      by_contra hxU
      have : x ∈ K_core := ⟨subset_closure hxΩ, hxU⟩
      rw [hKc] at this; exact this
  obtain ⟨ε_c, hε_c_pos, hcore_tube⟩ := hε_core
  let ε₀ : ℝ := min ε_c (min (m * δ₂ / 8) (M1 * δ₂ / 2))
  have hε₀_pos : 0 < ε₀ := lt_min hε_c_pos (lt_min (by positivity) (by positivity))
  have hcol_tube : ∀ x ∈ Ω, -ρ x ≤ ε₀ → ∃ p0 ∈ frontier Ω, dist x p0 < δ₂ := by
    intro x hxΩ hle
    have hxU : x ∈ U_tube := hcore_tube x hxΩ (hle.trans (min_le_left _ _))
    obtain ⟨p0, hp0, hxp0⟩ := Set.mem_iUnion₂.mp hxU
    exact ⟨p0, hp0, mem_ball.mp hxp0⟩
  have hcol_W : ∀ x ∈ Ω, -ρ x ≤ ε₀ → x ∈ W := by
    intro x hxΩ hle
    obtain ⟨p0, hp0, hxp0⟩ := hcol_tube x hxΩ hle
    have hle_δ₁ : dist x p0 ≤ δ₁ := hxp0.le.trans ((min_le_left _ _).trans (by linarith))
    exact htube_W p0 hp0 hle_δ₁
  have hcol_dist : ∀ x ∈ Ω, -ρ x ≤ ε₀ → ∃ p ∈ frontier Ω, dist x p ≤ (4 / m) * (-ρ x) := by
    intro x hxΩ hle
    obtain ⟨p0, hp0, hxp0⟩ := hcol_tube x hxΩ hle
    have hp0_big : p0 ∈ closedBall (0 : E N) R_big :=
      hbig_sub p0 (frontier_subset_closure hp0) (mem_closedBall_self hδ₁_pos.le)
    have hx_big : x ∈ closedBall (0 : E N) R_big :=
      hbig_sub x (subset_closure hxΩ) (mem_closedBall_self hδ₁_pos.le)
    have hgx_ge : m / 2 ≤ ‖fderiv ℝ ρ x‖ := by
      have hdiff := hdf_lip p0 hp0_big x hx_big
      have htri := norm_sub_norm_le (fderiv ℝ ρ p0) (fderiv ℝ ρ x)
      rw [norm_sub_rev] at htri
      have hδ2_le : δ₂ ≤ m / (4 * L) := min_le_right _ _
      have hLδ : L * ‖x - p0‖ ≤ m / 4 := by
        have hden : 0 < 4 * L := by positivity
        have h1 : δ₂ * (4 * L) ≤ m := (le_div_iff₀ hden).mp hδ2_le
        rw [dist_eq_norm] at hxp0
        nlinarith
      linarith [hm_le p0 hp0]
    let gx := gradVec (fderiv ℝ ρ x)
    have hgx_norm : ‖gx‖ = ‖fderiv ℝ ρ x‖ := norm_gradVec _
    have hgx_pos : 0 < ‖gx‖ := by linarith
    let νx : E N := ‖gx‖⁻¹ • gx
    have hνx_norm : ‖νx‖ = 1 := by
      simp [νx, norm_smul, inv_mul_cancel₀ hgx_pos.ne']
    let t₀ : ℝ := (4 / m) * (-ρ x)
    have ht₀_pos : 0 < t₀ := mul_pos (div_pos (by norm_num) hm_pos) (neg_pos.mpr (hρ_neg x hxΩ))
    have ht₀_le : t₀ ≤ δ₂ / 2 := by
      have hle2 : -ρ x ≤ m * δ₂ / 8 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
      dsimp only [t₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      linarith
    have hseg_W : ∀ t ∈ Set.Icc (0 : ℝ) t₀, x + t • νx ∈ W ∧ x + t • νx ∈ closedBall (0 : E N) R_big := by
      intro t ht
      have hdist_p0 : dist (x + t • νx) p0 ≤ δ₁ := by
        calc dist (x + t • νx) p0 ≤ dist (x + t • νx) x + dist x p0 := dist_triangle _ _ _
          _ = t + dist x p0 := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg ht.1, hνx_norm, mul_one]
          _ ≤ δ₂ / 2 + δ₂ := by linarith [ht.2, hxp0]
          _ ≤ δ₁ := by linarith [min_le_left (δ₁ / 2) (m / (4 * L))]
      exact ⟨htube_W p0 hp0 hdist_p0, hbig_sub p0 (frontier_subset_closure hp0) hdist_p0⟩
    have hρ_end_nn : 0 ≤ ρ (x + t₀ • νx) := by
      let f : ℝ → ℝ := fun t => ρ (x + t • νx)
      have hf_der : ∀ t ∈ Set.Icc (0 : ℝ) t₀, HasDerivAt f (fderiv ℝ ρ (x + t • νx) νx) t := by
        intro t _
        have hline : HasDerivAt (fun s : ℝ => x + s • νx) νx t := by
          have h1 : HasDerivAt (fun s : ℝ => x + s • νx) (0 + (1 : ℝ) • νx) t :=
            (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const νx)
          convert h1 using 1; simp
        exact (((hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt
          t hline
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f
        (fun t => fderiv ℝ ρ (x + t • νx) νx) ht₀_pos
        (fun t ht => (hf_der t ht).continuousAt.continuousWithinAt)
        (fun t ht => hf_der t ⟨ht.1.le, ht.2.le⟩)
      have hderiv_ge : m / 4 ≤ fderiv ℝ ρ (x + c • νx) νx := by
        have hxc_big := (hseg_W c ⟨hc.1.le, hc.2.le⟩).2
        have hlip := hdf_lip x hx_big (x + c • νx) hxc_big
        have hfx : fderiv ℝ ρ x νx = ‖gx‖ := by
          rw [← inner_gradVec]
          change inner ℝ gx (‖gx‖⁻¹ • gx) = ‖gx‖
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hgx_pos.ne']
        have hdiff_le : |(fderiv ℝ ρ (x + c • νx) - fderiv ℝ ρ x) νx| ≤ m / 4 := by
          calc |(fderiv ℝ ρ (x + c • νx) - fderiv ℝ ρ x) νx|
              = ‖(fderiv ℝ ρ (x + c • νx) - fderiv ℝ ρ x) νx‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ ρ (x + c • νx) - fderiv ℝ ρ x‖ * ‖νx‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ L * ‖(x + c • νx) - x‖ * 1 := by rw [hνx_norm]; exact mul_le_mul_of_nonneg_right hlip zero_le_one
            _ = L * c := by
                rw [mul_one, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc.1,
                  hνx_norm, mul_one]
            _ ≤ L * δ₂ := by nlinarith [hc.2]
            _ ≤ m / 4 := by
                have hden : 0 < 4 * L := by positivity
                have h1 : δ₂ * (4 * L) ≤ m := (le_div_iff₀ hden).mp (min_le_right _ _)
                linarith
        have hsub_eq : fderiv ℝ ρ (x + c • νx) νx - fderiv ℝ ρ x νx =
            (fderiv ℝ ρ (x + c • νx) - fderiv ℝ ρ x) νx := rfl
        linarith [(abs_le.mp hdiff_le).1]
      have hslope : f t₀ - f 0 = fderiv ℝ ρ (x + c • νx) νx * t₀ := by
        have h1 : (f t₀ - f 0) / t₀ = fderiv ℝ ρ (x + c • νx) νx := by
          simpa [sub_zero] using hc_eq.symm
        exact (div_eq_iff ht₀_pos.ne').mp h1
      have hf0 : f 0 = ρ x := by simp [f]
      have hmt : (m / 4) * t₀ = -ρ x := by dsimp only [t₀]; field_simp [hm_pos.ne']
      nlinarith
    let S0 : Set ℝ := {t ∈ Set.Icc (0 : ℝ) t₀ | 0 ≤ ρ (x + t • νx)}
    have hS0_closed : IsClosed S0 :=
      isClosed_Icc.inter (isClosed_Ici.preimage (hρ_cd.continuous.comp (by fun_prop)))
    have hS0_comp : IsCompact S0 := isCompact_Icc.of_isClosed_subset hS0_closed (fun _ h => h.1)
    have hS0_ne : S0.Nonempty := ⟨t₀, ⟨ht₀_pos.le, le_rfl⟩, hρ_end_nn⟩
    obtain ⟨ts, hts_mem, hts_min⟩ := hS0_comp.exists_isMinOn hS0_ne continuousOn_id
    have hts_pos : 0 < ts := by
      rcases eq_or_lt_of_le hts_mem.1.1 with h0 | hpos
      · exfalso
        have h0' := hts_mem.2
        rw [← h0, zero_smul, add_zero] at h0'
        linarith [hρ_neg x hxΩ]
      · exact hpos
    refine ⟨x + ts • νx, ?_, ?_⟩
    · rw [frontier, hΩ_open.interior_eq]
      refine ⟨?_, ?_⟩
      · -- `x + ts • νx ∈ closure Ω`: limit of `x + (ts - 1/(k+1)) • νx ∈ Ω`
        rw [Metric.mem_closure_iff]
        intro r hr
        let s' : ℝ := max 0 (ts - r / 2)
        have hs'_lt : s' < ts := max_lt hts_pos (by linarith)
        have hs'_mem : s' ∈ Set.Icc (0 : ℝ) t₀ := ⟨le_max_left _ _, hs'_lt.le.trans hts_mem.1.2⟩
        have hs'_neg : ρ (x + s' • νx) < 0 := by
          by_contra hge
          push Not at hge
          have : ts ≤ s' := hts_min ⟨hs'_mem, hge⟩
          linarith
        refine ⟨x + s' • νx, (hρ_iff _ (hseg_W s' hs'_mem).1).mpr hs'_neg, ?_⟩
        rw [dist_eq_norm, show (x + ts • νx) - (x + s' • νx) = (ts - s') • νx by module,
          norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs'_lt), hνx_norm, mul_one]
        linarith [le_max_right (0 : ℝ) (ts - r / 2)]
      · intro hmemΩ
        exact not_lt.mpr hts_mem.2 ((hρ_iff _ (hseg_W ts hts_mem.1).1).mp hmemΩ)
    · rw [dist_eq_norm, show x - (x + ts • νx) = -(ts • νx) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hts_pos, hνx_norm, mul_one]
      exact hts_mem.1.2
  have hcol_ball : ∀ x ∈ Ω, -ρ x ≤ ε₀ → closedBall x ((1 / (2 * M1)) * (-ρ x)) ⊆ Ω := by
    intro x hxΩ hle y hy
    obtain ⟨p0, hp0, hxp0⟩ := hcol_tube x hxΩ hle
    have hyx : ‖y - x‖ ≤ (1 / (2 * M1)) * (-ρ x) := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hrad_le : (1 / (2 * M1)) * (-ρ x) ≤ δ₂ / 4 := by
      have hle2 : -ρ x ≤ M1 * δ₂ / 2 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have hy_p0 : dist y p0 ≤ δ₁ := by
      calc dist y p0 ≤ dist y x + dist x p0 := dist_triangle y x p0
        _ ≤ δ₂ / 4 + δ₂ := by rw [dist_eq_norm]; linarith
        _ ≤ δ₁ := by linarith [min_le_left (δ₁ / 2) (m / (4 * L))]
    have hyW : y ∈ W := htube_W p0 hp0 hy_p0
    have hx_big := hbig_sub x (subset_closure hxΩ) (mem_closedBall_self hδ₁_pos.le)
    have hy_big := hbig_sub p0 (frontier_subset_closure hp0) hy_p0
    have hdiff := hρ_lip x hx_big y hy_big
    have hM1_hyx : M1 * ‖y - x‖ ≤ (-ρ x) / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hyx hM1_pos.le
      have h2 : M1 * ((1 / (2 * M1)) * (-ρ x)) = (-ρ x) / 2 := by field_simp [hM1_pos.ne']
      linarith
    have hρy_neg : ρ y < 0 := by
      have hpos : 0 < -ρ x := neg_pos.mpr (hρ_neg x hxΩ)
      linarith [(abs_le.mp hdiff).2]
    exact (hρ_iff y hyW).mpr hρy_neg
  refine ⟨R₀, ε₀, 4 / m, 1 / (2 * M1), M_ρ, hR₀_pos, hε₀_pos, div_pos (by norm_num) hm_pos,
    by positivity, hM_ρ_pos, hext_ball, hcol_W, hcol_dist, hcol_ball, ?_⟩
  intro x hx
  have hx_big := hbig_sub x hx (mem_closedBall_self hδ₁_pos.le)
  have h1 : ‖fderiv ℝ ρ x‖ ≤ M1 := hdf_bdd x hx_big
  have h2 : |laplacian ρ x| ≤ max M2_0 0 + 1 := by
    have := (hM2_0 x hx_big).trans (le_max_left M2_0 0)
    have habs : |laplacian ρ x| ≤ max M2_0 0 := by simpa [Real.norm_eq_abs] using this
    linarith
  refine ⟨h1.trans ((le_max_left M1 _).trans (le_max_left _ 1)),
    h2.trans ((le_max_right M1 _).trans (le_max_left _ 1))⟩


private def splitCoord {N : ℕ} (p : (Fin (N - 1) → ℝ) × ℝ) : E N :=
  WithLp.toLp 2 (fun j : Fin N => if h : j.1 < N - 1 then p.1 ⟨j.1, h⟩ else p.2)

private def projCoord {N : ℕ} (hN : 2 ≤ N) (x : E N) : Fin (N - 1) → ℝ :=
  fun j => x ⟨j.1, by omega⟩

private def lastCoord {N : ℕ} (hN : 2 ≤ N) (x : E N) : ℝ :=
  x ⟨N - 1, by omega⟩

private lemma splitCoord_proj_last {N : ℕ} (hN : 2 ≤ N) (x : E N) :
    splitCoord (projCoord hN x, lastCoord hN x) = x := by
  ext j
  simp only [splitCoord, projCoord, lastCoord]
  split_ifs with h
  · rfl
  · apply congrArg (fun k => x k)
    exact Fin.ext (by dsimp; have := j.2; omega)

private lemma projCoord_splitCoord {N : ℕ} (hN : 2 ≤ N) (y' : Fin (N - 1) → ℝ) (t : ℝ) :
    projCoord hN (splitCoord (y', t)) = y' := by
  funext j
  simp only [projCoord, splitCoord]
  have h : j.1 < N - 1 := j.2
  simp [h]

private lemma lastCoord_splitCoord {N : ℕ} (hN : 2 ≤ N) (y' : Fin (N - 1) → ℝ) (t : ℝ) :
    lastCoord hN (splitCoord (y', t)) = t := by
  simp only [lastCoord, splitCoord, lt_irrefl, ↓reduceDIte]

private lemma splitCoord_add_last {N : ℕ} (hN : 2 ≤ N) (y' : Fin (N - 1) → ℝ) (t s : ℝ) :
    splitCoord (y', t + s) = splitCoord (y', t) + s • stdBasis ⟨N - 1, by omega⟩ := by
  ext j
  simp only [splitCoord, stdBasis, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : j.1 < N - 1
  · have hne : j ≠ ⟨N - 1, by omega⟩ := fun heq => by rw [heq] at h; exact lt_irrefl _ h
    simp [h, hne]
  · have heq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
    rw [heq]
    simp

private lemma norm_splitCoord_le {N : ℕ} (y' : Fin (N - 1) → ℝ) (t : ℝ) :
    ‖splitCoord (y', t)‖ ≤ (N : ℝ) * max ‖y'‖ |t| := by
  set M := max ‖y'‖ |t|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg t) (le_max_right _ _)
  have hcoord : ∀ j : Fin N, |(splitCoord (y', t)) j| ≤ M := by
    intro j
    simp only [splitCoord]
    split_ifs with h
    · have h1 : |y' ⟨j.1, h⟩| ≤ ‖y'‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm y' ⟨j.1, h⟩
      exact h1.trans (le_max_left _ _)
    · exact le_max_right _ _
  have hsq : ‖splitCoord (y', t)‖ ^ 2 ≤ ((N : ℝ) * M) ^ 2 := by
    have h0 := norm_sub_sq_eq_sum (splitCoord (y', t)) (0 : E N)
    simp only [sub_zero, WithLp.ofLp_zero, Pi.zero_apply] at h0
    rw [h0]
    have hsum : ∑ j : Fin N, ((splitCoord (y', t)) j) ^ 2 ≤ ∑ _ : Fin N, M ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have := hcoord j
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hcard : ∑ _ : Fin N, M ^ 2 = (N : ℝ) * M ^ 2 := by simp
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      have hNle : (N : ℝ) * M ^ 2 ≤ ((N : ℝ) * M) ^ 2 := by
        have : ((N : ℝ) * M) ^ 2 = (N : ℝ) * ((N : ℝ) * M ^ 2) := by ring
        rw [this]
        nlinarith [sq_nonneg M]
      linarith
  nlinarith [norm_nonneg (splitCoord (y', t)), mul_nonneg (Nat.cast_nonneg N) hM_nn]

private lemma lipschitzWith_projCoord {N : ℕ} (hN : 2 ≤ N) :
    LipschitzWith 1 (projCoord hN) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))]
  intro j
  exact PiLp.norm_apply_le (x - y) ⟨j.1, by omega⟩

private lemma splitCoord_sub {N : ℕ} (p q : (Fin (N - 1) → ℝ) × ℝ) :
    splitCoord p - splitCoord q = splitCoord (p.1 - q.1, p.2 - q.2) := by
  ext j
  simp only [splitCoord, WithLp.ofLp_sub, Pi.sub_apply]
  split_ifs <;> rfl

/-- Measurable equivalence `(Fin (N - 1) → ℝ) × ℝ ≃ᵐ E N` preserving Lebesgue volume. -/
private noncomputable def splitCoordEquiv {N : ℕ} (hN : 2 ≤ N) :
    ((Fin (N - 1) → ℝ) × ℝ) ≃ᵐ E N :=
  let eLp : (Fin N → ℝ) ≃ᵐ E N := MeasurableEquiv.toLp 2 (Fin N → ℝ)
  let p : Fin N → Prop := fun j => j.1 < N - 1
  let eSplit : (Fin N → ℝ) ≃ᵐ (({j : Fin N // p j} → ℝ) × ({j : Fin N // ¬ p j} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p
  let eLeft : Fin (N - 1) ≃ {j : Fin N // p j} :=
    { toFun := fun k => ⟨⟨k.1, by omega⟩, k.2⟩
      invFun := fun j => ⟨j.1.1, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Unique {j : Fin N // ¬ p j} :=
    { default := ⟨⟨N - 1, by omega⟩, by simp [p]⟩
      uniq := fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by simp only [p] at hj; dsimp; have := j.2; omega)) }
  let eL : ({j : Fin N // p j} → ℝ) ≃ᵐ (Fin (N - 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eLeft.symm
  let eR : ({j : Fin N // ¬ p j} → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique _ ℝ
  (eSplit.trans (eL.prodCongr eR)).symm.trans eLp

private lemma splitCoordEquiv_apply {N : ℕ} (hN : 2 ≤ N) (q : (Fin (N - 1) → ℝ) × ℝ) :
    splitCoordEquiv hN q = splitCoord q := by
  have hinv : (splitCoordEquiv hN).symm (splitCoord q) = q := by
    apply Prod.ext
    · funext k
      change (if h : k.1 < N - 1 then q.1 ⟨k.1, h⟩ else q.2) = q.1 k
      simp [k.2]
    · change (if h : N - 1 < N - 1 then q.1 ⟨N - 1, h⟩ else q.2) = q.2
      simp
  simpa using (congrArg (splitCoordEquiv hN) hinv).symm

private lemma splitCoordEquiv_measurePreserving {N : ℕ} (hN : 2 ≤ N) :
    MeasurePreserving (splitCoordEquiv hN) (volume.prod volume) volume := by
  let eLp : (Fin N → ℝ) ≃ᵐ E N := MeasurableEquiv.toLp 2 (Fin N → ℝ)
  let p : Fin N → Prop := fun j => j.1 < N - 1
  let eSplit : (Fin N → ℝ) ≃ᵐ (({j : Fin N // p j} → ℝ) × ({j : Fin N // ¬ p j} → ℝ)) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p
  let eLeft : Fin (N - 1) ≃ {j : Fin N // p j} :=
    { toFun := fun k => ⟨⟨k.1, by omega⟩, k.2⟩
      invFun := fun j => ⟨j.1.1, j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Unique {j : Fin N // ¬ p j} :=
    { default := ⟨⟨N - 1, by omega⟩, by simp [p]⟩
      uniq := fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by simp only [p] at hj; dsimp; have := j.2; omega)) }
  let eL : ({j : Fin N // p j} → ℝ) ≃ᵐ (Fin (N - 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) eLeft.symm
  let eR : ({j : Fin N // ¬ p j} → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique _ ℝ
  have hmpLp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_toLp (Fin N)
  have hmpSplit : MeasurePreserving eSplit volume (volume.prod volume) := by
    have h := measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin N => ℝ)
      (fun _ : Fin N => (volume : Measure ℝ)) p
    rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi, MeasureTheory.volume_pi]
    convert h
  have hmpL : MeasurePreserving eL volume volume := by
    have h := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (N - 1) => (volume : Measure ℝ)) eLeft.symm
    rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi]
    convert h
  have hmpR : MeasurePreserving eR volume volume := by
    have h := volume_preserving_funUnique {j : Fin N // ¬ p j} ℝ
    convert h
  have hmpProd : MeasurePreserving (eSplit.trans (eL.prodCongr eR)) volume (volume.prod volume) :=
    (hmpL.prod hmpR).comp hmpSplit
  exact hmpLp.comp hmpProd.symm

/-- Indicator of a function continuous on a closed set is Borel measurable. -/
private lemma measurable_indicator_of_continuousOn {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {S : Set α} (hS : IsClosed S) {g : α → ℝ}
    (hg : ContinuousOn g S) : Measurable (S.indicator g) := by
  refine measurable_of_isOpen fun U hU => ?_
  have hpre : S.indicator g ⁻¹' U = (S ∩ g ⁻¹' U) ∪ (Sᶜ ∩ (fun _ : α => (0 : ℝ)) ⁻¹' U) := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hpre]
  have h1 : MeasurableSet (S ∩ g ⁻¹' U) := by
    have hopen_sub : IsOpen ((S.domRestrict g) ⁻¹' U) :=
      hU.preimage (continuousOn_iff_continuous_domRestrict.mp hg)
    rw [isOpen_induced_iff] at hopen_sub
    obtain ⟨V, hV, hVeq⟩ := hopen_sub
    have hEq : S ∩ g ⁻¹' U = S ∩ V := by
      ext x
      constructor
      · intro ⟨hxS, hgx⟩
        have hmem : (⟨x, hxS⟩ : S) ∈ (S.domRestrict g) ⁻¹' U := hgx
        rw [← hVeq] at hmem
        exact ⟨hxS, hmem⟩
      · intro ⟨hxS, hxV⟩
        have hmem : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' V := hxV
        rw [hVeq] at hmem
        exact ⟨hxS, hmem⟩
    rw [hEq]
    exact hS.measurableSet.inter hV.measurableSet
  have h2 : MeasurableSet (Sᶜ ∩ (fun _ : α => (0 : ℝ)) ⁻¹' U) :=
    hS.measurableSet.compl.inter (measurable_const hU.measurableSet)
  exact h1.union h2

/-- Geometric data of a local graph chart around a boundary point `p ∈ frontier Ω`. -/
private structure LocalGraphChart {N : ℕ} (hN : 2 ≤ N) (Ω : Set (E N)) (ρ : E N → ℝ)
    (W : Set (E N)) (p : E N) where
  O : E N ≃ₗᵢ[ℝ] E N
  a : ℝ
  b : ℝ
  c₀ : ℝ
  ψ : (Fin (N - 1) → ℝ) → ℝ
  Φ : (Fin (N - 1) → ℝ) → E N
  π : E N → (Fin (N - 1) → ℝ)
  V : Set (E N)
  K : Set (E N)
  K_lip : ℝ≥0
  ha_pos : 0 < a
  hb_pos : 0 < b
  hc₀_pos : 0 < c₀
  hV_open : IsOpen V
  hpV : p ∈ V
  hV_sub_K : V ⊆ K
  hK_closed : IsClosed K
  hK_comp : IsCompact K
  hK_sub_W : K ⊆ W
  hπ_def : ∀ x, π x = projCoord hN (O.symm (x - p))
  hπ_lip : LipschitzWith 1 π
  hΦ_lip : LipschitzWith K_lip Φ
  hK_iff : ∀ x, x ∈ K ↔
    (π x ∈ Set.univ.pi (fun _ => Set.Icc (-a) a) ∧ lastCoord hN (O.symm (x - p)) ∈ Set.Icc (-b) b)
  hΦ_mem : ∀ y', Φ y' ∈ frontier Ω ∩ K
  hΦ_img : Φ '' Set.univ.pi (fun _ => Set.Icc (-a) a) = frontier Ω ∩ K
  hπ_Φ : ∀ y' ∈ Set.univ.pi (fun _ => Set.Icc (-a) a), π (Φ y') = y'
  hψ_box : ∀ y' ∈ Set.univ.pi (fun _ => Set.Icc (-a) a),
    ψ y' ∈ Set.Ioo (-b) b ∧ ρ (p + O (splitCoord (y', ψ y'))) = 0
  hΦ_eq : ∀ y' ∈ Set.univ.pi (fun _ => Set.Icc (-a) a),
    Φ y' = p + O (splitCoord (y', ψ y'))
  hmono_t : ∀ y' ∈ Set.univ.pi (fun _ => Set.Icc (-a) a),
    ∀ t₁ ∈ Set.Icc (-b) b, ∀ t₂ ∈ Set.Icc (-b) b, t₁ ≤ t₂ →
    c₀ * (t₂ - t₁) ≤ ρ (p + O (splitCoord (y', t₂))) - ρ (p + O (splitCoord (y', t₁)))

/-- Existence of a local Lipschitz graph chart around any boundary point `p ∈ frontier Ω`. -/
private lemma exists_local_graph_chart_data {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) {ρ : E N → ℝ} {W : Set (E N)}
    (hρ_cd : ContDiff ℝ ∞ ρ) (hW_open : IsOpen W)
    (hρ_iff : ∀ x ∈ W, (x ∈ Ω ↔ ρ x < 0))
    {p : E N} (hpW : p ∈ W) (hp0 : ρ p = 0) (hp_df : fderiv ℝ ρ p ≠ 0) :
    Nonempty (LocalGraphChart hN Ω ρ W p) := by
  classical
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let eLast : E N := stdBasis lastIdx
  let g0 : E N := gradVec (fderiv ℝ ρ p)
  have hg0_pos : 0 < ‖g0‖ := by rw [norm_gradVec]; exact norm_pos_iff.mpr hp_df
  let ν : E N := ‖g0‖⁻¹ • g0
  have hν_norm : ‖ν‖ = 1 := by simp [ν, norm_smul, inv_mul_cancel₀ hg0_pos.ne']
  let O : E N ≃ₗᵢ[ℝ] E N := householderRefl eLast ν
  have hOe : O eLast = ν := householderRefl_apply eLast ν (by rw [norm_stdBasis, hν_norm])
  let ρt : E N → ℝ := fun y => ρ (p + O y)
  have hρt_cd : ContDiff ℝ 2 ρt :=
    (hρ_cd.of_le (m := 2) (by decide)).comp (contDiff_const.add O.toContinuousLinearEquiv.contDiff)
  have hρt0 : ρt 0 = 0 := by simp [ρt, hp0]
  have hpderiv_ρt0 : pderiv lastIdx ρt 0 = ‖g0‖ := by
    have hline : HasDerivAt (fun t : ℝ => p + O (0 + t • eLast)) ν 0 := by
      have hfun : (fun t : ℝ => p + O (0 + t • eLast)) = fun t => p + t • ν := by
        funext t; rw [zero_add, map_smul, hOe]
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => p + t • ν) (0 + (1 : ℝ) • ν) 0 :=
        (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const ν)
      convert h1 using 1; simp
    have hfd := ((hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero p).hasFDerivAt
    have h0 : p + O ((0 : E N) + (0 : ℝ) • eLast) = p := by simp
    have hfd0 : HasFDerivAt ρ (fderiv ℝ ρ p) (p + O ((0 : E N) + (0 : ℝ) • eLast)) := by rwa [h0]
    have hcomp : HasDerivAt (fun t : ℝ => ρt (0 + t • eLast)) (fderiv ℝ ρ p ν) 0 :=
      hfd0.comp_hasDerivAt (0 : ℝ) hline
    rw [pderiv, hcomp.deriv, ← inner_gradVec]
    change inner ℝ g0 (‖g0‖⁻¹ • g0) = ‖g0‖
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hg0_pos.ne']
  let c₀ : ℝ := ‖g0‖ / 2
  have hc₀_pos : 0 < c₀ := half_pos hg0_pos
  have hpderiv_cont : Continuous (pderiv lastIdx ρt) :=
    continuousOn_univ.mp (contDiffOn_pderiv isOpen_univ hρt_cd.contDiffOn lastIdx).continuousOn
  have hopen_good : IsOpen ({y : E N | p + O y ∈ W} ∩ {y : E N | c₀ < pderiv lastIdx ρt y}) :=
    (hW_open.preimage (continuous_const.add O.continuous)).inter
      (isOpen_lt continuous_const hpderiv_cont)
  have h0_good : (0 : E N) ∈ {y : E N | p + O y ∈ W} ∩ {y : E N | c₀ < pderiv lastIdx ρt y} := by
    refine ⟨by simpa using hpW, ?_⟩
    show c₀ < pderiv lastIdx ρt 0
    rw [hpderiv_ρt0]; dsimp only [c₀]; linarith
  obtain ⟨r, hr_pos, hball_good⟩ := Metric.isOpen_iff.mp hopen_good 0 h0_good
  have hfd_ρt_cont : Continuous (fderiv ℝ ρt) :=
    continuousOn_univ.mp (hρt_cd.contDiffOn.fderiv_of_isOpen isOpen_univ (m := 1) (by norm_num)).continuousOn
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : E N) (r / 2)).exists_bound_of_continuousOn
    hfd_ρt_cont.continuousOn
  let M_ch : ℝ := max M0 0 + 1
  have hM_ch_pos : 0 < M_ch := by positivity
  have hρt_lip : ∀ x ∈ closedBall (0 : E N) (r / 2), ∀ y ∈ closedBall (0 : E N) (r / 2),
      |ρt y - ρt x| ≤ M_ch * ‖y - x‖ := by
    intro x hx y hy
    have h1 := (convex_closedBall (0 : E N) (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hρt_cd.of_le (by norm_num)).differentiable one_ne_zero z)
      (fun z hz => by
        have hle : ‖fderiv ℝ ρt z‖ ≤ max M0 0 := (hM0 z hz).trans (le_max_left M0 0)
        show ‖fderiv ℝ ρt z‖ ≤ max M0 0 + 1
        linarith)
      hx hy
    simpa [Real.norm_eq_abs] using h1
  let b : ℝ := r / (4 * (N : ℝ))
  have hb_pos : 0 < b := div_pos hr_pos (by positivity)
  let a : ℝ := min b (c₀ * b / (4 * M_ch * (N : ℝ)))
  have ha_pos : 0 < a := lt_min hb_pos (div_pos (mul_pos hc₀_pos hb_pos) (by positivity))
  let box_a : Set (Fin (N - 1) → ℝ) := Set.univ.pi (fun _ => Set.Icc (-a) a)
  have hbox_sub : ∀ y' ∈ box_a, ∀ t ∈ Set.Icc (-b) b,
      splitCoord (y', t) ∈ closedBall (0 : E N) (r / 2) ∧
      splitCoord (y', t) ∈ ball (0 : E N) r := by
    intro y' hy' t ht
    have hy'_norm : ‖y'‖ ≤ a := by
      rw [pi_norm_le_iff_of_nonneg ha_pos.le]
      intro j
      rw [Real.norm_eq_abs, abs_le]
      exact hy' j (Set.mem_univ j)
    have ht_abs : |t| ≤ b := abs_le.mpr ht
    have hmax_le : max ‖y'‖ |t| ≤ b := max_le (hy'_norm.trans (min_le_left _ _)) ht_abs
    have hnorm := norm_splitCoord_le (N := N) y' t
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNb : (N : ℝ) * b = r / 4 := by dsimp only [b]; field_simp [hN_pos.ne']
    have hle_r4 : ‖splitCoord (N := N) (y', t)‖ ≤ r / 4 := by
      calc ‖splitCoord (N := N) (y', t)‖ ≤ (N : ℝ) * max ‖y'‖ |t| := hnorm
        _ ≤ (N : ℝ) * b := mul_le_mul_of_nonneg_left hmax_le hN_pos.le
        _ = r / 4 := hNb
    exact ⟨by rw [mem_closedBall_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
  have hmono_t : ∀ y' ∈ box_a, ∀ t₁ ∈ Set.Icc (-b) b, ∀ t₂ ∈ Set.Icc (-b) b, t₁ ≤ t₂ →
      c₀ * (t₂ - t₁) ≤ ρt (splitCoord (y', t₂)) - ρt (splitCoord (y', t₁)) := by
    intro y' hy' t₁ ht₁ t₂ ht₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · let f : ℝ → ℝ := fun t => ρt (splitCoord (y', t))
      have hf_der : ∀ t ∈ Set.Icc t₁ t₂, HasDerivAt f (pderiv lastIdx ρt (splitCoord (y', t))) t := by
        intro t _
        have hfn : (fun s : ℝ => ρt (splitCoord (y', s))) =
            fun s => ρt (splitCoord (y', 0) + s • eLast) := by
          funext s
          have h1 := splitCoord_add_last hN y' 0 s
          rw [zero_add] at h1
          rw [h1]
        have hdiff := (hρt_cd.of_le (by norm_num)).differentiable one_ne_zero
          (splitCoord (y', 0) + t • eLast)
        have h1 := hasDerivAt_along_coord (x := splitCoord (y', 0)) lastIdx t hdiff
        have heq_pt : splitCoord (y', 0) + t • eLast = splitCoord (y', t) := by
          have := splitCoord_add_last hN y' 0 t; rw [zero_add] at this; exact this.symm
        rw [heq_pt] at h1
        show HasDerivAt (fun s => ρt (splitCoord (y', s))) _ t
        rw [hfn]
        exact h1
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope f
        (fun t => pderiv lastIdx ρt (splitCoord (y', t))) hlt
        (fun t ht => (hf_der t ht).continuousAt.continuousWithinAt)
        (fun t ht => hf_der t ⟨ht.1.le, ht.2.le⟩)
      have hc_mem : c ∈ Set.Icc (-b) b := ⟨le_trans ht₁.1 hc.1.le, le_trans hc.2.le ht₂.2⟩
      have hpd_gt : c₀ < pderiv lastIdx ρt (splitCoord (y', c)) :=
        (hball_good (hbox_sub y' hy' c hc_mem).2).2
      have hslope : (f t₂ - f t₁) / (t₂ - t₁) = pderiv lastIdx ρt (splitCoord (y', c)) := hc_eq.symm
      have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
      have hdiff_eq : f t₂ - f t₁ = pderiv lastIdx ρt (splitCoord (y', c)) * (t₂ - t₁) :=
        (div_eq_iff hsub_pos.ne').mp hslope
      dsimp only [f] at hdiff_eq
      nlinarith
  have hsign_ends : ∀ y' ∈ box_a,
      ρt (splitCoord (y', -b)) < 0 ∧ 0 < ρt (splitCoord (y', b)) := by
    intro y' hy'
    have h0_in : (0 : Fin (N - 1) → ℝ) ∈ box_a := fun _ _ => by simp [ha_pos.le]
    have h0_neg : ρt (splitCoord (0, -b)) ≤ -(c₀ * b) := by
      have h1 := hmono_t 0 h0_in (-b) ⟨le_rfl, by linarith⟩ 0 ⟨by linarith, hb_pos.le⟩ (by linarith)
      have hsc0 : splitCoord (N := N) (0, 0) = 0 := by ext j; simp [splitCoord]
      rw [hsc0, hρt0] at h1
      linarith
    have h0_pos : c₀ * b ≤ ρt (splitCoord (0, b)) := by
      have h1 := hmono_t 0 h0_in 0 ⟨by linarith, hb_pos.le⟩ b ⟨by linarith, le_rfl⟩ hb_pos.le
      have hsc0 : splitCoord (N := N) (0, 0) = 0 := by ext j; simp [splitCoord]
      rw [hsc0, hρt0] at h1
      linarith
    have hy'_norm : ‖y'‖ ≤ a := by
      rw [pi_norm_le_iff_of_nonneg ha_pos.le]
      intro j; rw [Real.norm_eq_abs, abs_le]; exact hy' j (Set.mem_univ j)
    have hdiff_bound : ∀ t ∈ Set.Icc (-b) b,
        |ρt (splitCoord (y', t)) - ρt (splitCoord (0, t))| ≤ c₀ * b / 4 := by
      intro t ht
      have h1 := hρt_lip _ (hbox_sub 0 h0_in t ht).1 _ (hbox_sub y' hy' t ht).1
      rw [splitCoord_sub, sub_zero, sub_self] at h1
      have hn := norm_splitCoord_le (N := N) y' 0
      rw [abs_zero, max_eq_left (norm_nonneg y')] at hn
      have ha_le : a ≤ c₀ * b / (4 * M_ch * (N : ℝ)) := min_le_right _ _
      have hden : 0 < 4 * M_ch * (N : ℝ) := by positivity
      have hmul : a * (4 * M_ch * (N : ℝ)) ≤ c₀ * b := (le_div_iff₀ hden).mp ha_le
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hstep : M_ch * ‖splitCoord (N := N) (y', 0)‖ ≤ M_ch * ((N : ℝ) * a) := by
        calc M_ch * ‖splitCoord (N := N) (y', 0)‖ ≤ M_ch * ((N : ℝ) * ‖y'‖) :=
              mul_le_mul_of_nonneg_left hn hM_ch_pos.le
          _ ≤ M_ch * ((N : ℝ) * a) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy'_norm hN_nn) hM_ch_pos.le
      linarith
    have hm1 := hdiff_bound (-b) ⟨le_rfl, by linarith⟩
    have hp1 := hdiff_bound b ⟨by linarith, le_rfl⟩
    exact ⟨by linarith [(abs_le.mp hm1).2, mul_pos hc₀_pos hb_pos],
      by linarith [(abs_le.mp hp1).1, mul_pos hc₀_pos hb_pos]⟩
  have hex_root : ∀ y' ∈ box_a, ∃ t ∈ Set.Ioo (-b) b, ρt (splitCoord (y', t)) = 0 := by
    intro y' hy'
    obtain ⟨hneg, hpos⟩ := hsign_ends y' hy'
    have hcont_t : ContinuousOn (fun t : ℝ => ρt (splitCoord (y', t))) (Set.Icc (-b) b) := by
      have hfn : (fun t : ℝ => ρt (splitCoord (y', t))) =
          fun t => ρt (splitCoord (y', 0) + t • eLast) := by
        funext t; have := splitCoord_add_last hN y' 0 t; rw [zero_add] at this; rw [this]
      rw [hfn]
      exact (hρt_cd.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have h0_mem : (0 : ℝ) ∈ Set.Icc (ρt (splitCoord (y', -b))) (ρt (splitCoord (y', b))) :=
      ⟨hneg.le, hpos.le⟩
    obtain ⟨t, ht_icc, ht_zero⟩ := intermediate_value_Icc (by linarith : -b ≤ b) hcont_t h0_mem
    refine ⟨t, ⟨?_, ?_⟩, ht_zero⟩
    · rcases eq_or_lt_of_le ht_icc.1 with hEq | hLt
      · rw [← hEq] at ht_zero; linarith
      · exact hLt
    · rcases eq_or_lt_of_le ht_icc.2 with hEq | hLt
      · rw [hEq] at ht_zero; linarith
      · exact hLt
  let clamp : (Fin (N - 1) → ℝ) → (Fin (N - 1) → ℝ) := fun y' j => max (-a) (min a (y' j))
  have hclamp_mem : ∀ y', clamp y' ∈ box_a := fun y' j _ =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ y' ∈ box_a, clamp y' = y' := by
    intro y' hy'
    funext j
    have hj := hy' j (Set.mem_univ j)
    simp [clamp, min_eq_right hj.2, max_eq_right hj.1]
  have hclamp_lip : LipschitzWith 1 clamp := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))]
    intro j
    have h1 : |u j - v j| ≤ ‖u - v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) j
    have hmin_le : ∀ c x y : ℝ, |min c x - min c y| ≤ |x - y| := fun c x y => by
      rw [abs_le]
      rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
      · rw [min_eq_left hx, min_eq_left hy, sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      · rw [min_eq_left hx, min_eq_right hy]
        exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
      · rw [min_eq_right hx, min_eq_left hy]
        exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
      · rw [min_eq_right hx, min_eq_right hy]
        exact ⟨neg_abs_le _, le_abs_self _⟩
    have hmax_le : ∀ c x y : ℝ, |max c x - max c y| ≤ |x - y| := fun c x y => by
      rw [abs_le]
      rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
      · rw [max_eq_right hx, max_eq_right hy]
        exact ⟨neg_abs_le _, le_abs_self _⟩
      · rw [max_eq_right hx, max_eq_left hy]
        exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
      · rw [max_eq_left hx, max_eq_right hy]
        exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
      · rw [max_eq_left hx, max_eq_left hy, sub_self]
        exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
    have h2 : |max (-a) (min a (u j)) - max (-a) (min a (v j))| ≤ |u j - v j| :=
      (hmax_le (-a) _ _).trans (hmin_le a _ _)
    simpa [clamp, Real.norm_eq_abs] using h2.trans h1
  let ψ : (Fin (N - 1) → ℝ) → ℝ := fun y' =>
    Classical.choose (hex_root (clamp y') (hclamp_mem y'))
  have hψ_spec : ∀ y', ψ y' ∈ Set.Ioo (-b) b ∧ ρt (splitCoord (clamp y', ψ y')) = 0 :=
    fun y' => Classical.choose_spec (hex_root (clamp y') (hclamp_mem y'))
  have hψ_box : ∀ y' ∈ box_a, ψ y' ∈ Set.Ioo (-b) b ∧ ρt (splitCoord (y', ψ y')) = 0 := by
    intro y' hy'
    have h := hψ_spec y'
    rwa [hclamp_eq y' hy'] at h
  have hψ_lip : ∃ Lψ : ℝ≥0, LipschitzWith Lψ ψ := by
    let Lr : ℝ := M_ch * (N : ℝ) / c₀
    have hLr_nn : 0 ≤ Lr := by positivity
    refine ⟨⟨Lr, hLr_nn⟩, lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_⟩
    let cu := clamp u
    let cv := clamp v
    have hcu : cu ∈ box_a := hclamp_mem u
    have hcv : cv ∈ box_a := hclamp_mem v
    have hψu := hψ_spec u
    have hψv := hψ_spec v
    have hc0_diff : c₀ * |ψ u - ψ v| ≤ |ρt (splitCoord (cu, ψ u)) - ρt (splitCoord (cu, ψ v))| := by
      rcases le_total (ψ v) (ψ u) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have h1 := hmono_t cu hcu (ψ v) ⟨hψv.1.1.le, hψv.1.2.le⟩ (ψ u) ⟨hψu.1.1.le, hψu.1.2.le⟩ hle
        exact h1.trans (le_abs_self _)
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        have h1 := hmono_t cu hcu (ψ u) ⟨hψu.1.1.le, hψu.1.2.le⟩ (ψ v) ⟨hψv.1.1.le, hψv.1.2.le⟩ hle
        rw [abs_sub_comm]
        exact h1.trans (le_abs_self _)
    have hswap : |ρt (splitCoord (cu, ψ u)) - ρt (splitCoord (cu, ψ v))| =
        |ρt (splitCoord (cv, ψ v)) - ρt (splitCoord (cu, ψ v))| := by
      rw [hψu.2, hψv.2]
    have hlip_uv : |ρt (splitCoord (cv, ψ v)) - ρt (splitCoord (cu, ψ v))| ≤
        M_ch * (N : ℝ) * dist u v := by
      have h1 := hρt_lip _ (hbox_sub cu hcu (ψ v) ⟨hψv.1.1.le, hψv.1.2.le⟩).1
        _ (hbox_sub cv hcv (ψ v) ⟨hψv.1.1.le, hψv.1.2.le⟩).1
      rw [splitCoord_sub, sub_self] at h1
      have h2 := norm_splitCoord_le (N := N) (cv - cu) 0
      rw [abs_zero, max_eq_left (norm_nonneg _)] at h2
      have h3 : ‖cv - cu‖ ≤ dist u v := by
        rw [← dist_eq_norm, dist_comm]
        simpa using hclamp_lip.dist_le_mul u v
      calc |ρt (splitCoord (cv, ψ v)) - ρt (splitCoord (cu, ψ v))|
          ≤ M_ch * ‖splitCoord (N := N) (cv - cu, 0)‖ := h1
        _ ≤ M_ch * ((N : ℝ) * ‖cv - cu‖) := mul_le_mul_of_nonneg_left h2 hM_ch_pos.le
        _ ≤ M_ch * ((N : ℝ) * dist u v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)) hM_ch_pos.le
        _ = M_ch * (N : ℝ) * dist u v := by ring
    rw [Real.dist_eq]
    have hfinal : c₀ * |ψ u - ψ v| ≤ M_ch * (N : ℝ) * dist u v := by linarith
    show |ψ u - ψ v| ≤ Lr * dist u v
    dsimp only [Lr]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
    linarith
  obtain ⟨Lψ, hLψ⟩ := hψ_lip
  let Φ : (Fin (N - 1) → ℝ) → E N := fun y' => p + O (splitCoord (clamp y', ψ y'))
  let π : E N → (Fin (N - 1) → ℝ) := fun x => projCoord hN (O.symm (x - p))
  let V : Set (E N) := {x | (∀ j, |π x j| < a) ∧ |lastCoord hN (O.symm (x - p))| < b}
  let K : Set (E N) := {x | (∀ j, |π x j| ≤ a) ∧ |lastCoord hN (O.symm (x - p))| ≤ b}
  have hπ_lip : LipschitzWith 1 π := by
    have hsub_lip : LipschitzWith 1 (fun x : E N => O.symm (x - p)) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      rw [← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]
    have hcomp : LipschitzWith (1 * 1) π := (lipschitzWith_projCoord hN).comp hsub_lip
    simpa only [mul_one] using hcomp
  have hΦ_lip : ∃ K_lip : ℝ≥0, LipschitzWith K_lip Φ := by
    let Kr : ℝ := (N : ℝ) * max 1 (Lψ : ℝ)
    refine ⟨⟨Kr, by positivity⟩, lipschitzWith_iff_dist_le_mul.mpr fun u v => ?_⟩
    rw [dist_eq_norm]
    have hsub : Φ u - Φ v = O (splitCoord (clamp u - clamp v, ψ u - ψ v)) := by
      simp only [Φ]
      rw [add_sub_add_left_eq_sub, ← map_sub, splitCoord_sub]
    rw [hsub, LinearIsometryEquiv.norm_map]
    have h1 := norm_splitCoord_le (N := N) (clamp u - clamp v) (ψ u - ψ v)
    have h2 : ‖clamp u - clamp v‖ ≤ dist u v := by
      rw [← dist_eq_norm]; simpa using hclamp_lip.dist_le_mul u v
    have h3 : |ψ u - ψ v| ≤ (Lψ : ℝ) * dist u v := by
      rw [← Real.dist_eq]; exact hLψ.dist_le_mul u v
    have h4 : max ‖clamp u - clamp v‖ |ψ u - ψ v| ≤ max 1 (Lψ : ℝ) * dist u v :=
      max_le (by calc ‖clamp u - clamp v‖ ≤ 1 * dist u v := by simpa using h2
                _ ≤ max 1 (Lψ : ℝ) * dist u v := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
        (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    calc ‖splitCoord (N := N) (clamp u - clamp v, ψ u - ψ v)‖
        ≤ (N : ℝ) * max ‖clamp u - clamp v‖ |ψ u - ψ v| := h1
      _ ≤ (N : ℝ) * (max 1 (Lψ : ℝ) * dist u v) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg N)
      _ = Kr * dist u v := by dsimp only [Kr]; ring
  obtain ⟨K_lip, hK_lip⟩ := hΦ_lip
  have hΦ_mem : ∀ y', Φ y' ∈ frontier Ω ∩ K := by
    intro y'
    let cy := clamp y'
    have hcy : cy ∈ box_a := hclamp_mem y'
    have hψy := hψ_spec y'
    have hpt_W : p + O (splitCoord (cy, ψ y')) ∈ W :=
      (hball_good (hbox_sub cy hcy (ψ y') ⟨hψy.1.1.le, hψy.1.2.le⟩).2).1
    have hρ_val : ρ (Φ y') = 0 := hψy.2
    refine ⟨?_, ?_⟩
    · rw [frontier, hΩ_open.interior_eq]
      refine ⟨?_, fun hmem => by linarith [(hρ_iff _ hpt_W).mp hmem]⟩
      rw [Metric.mem_closure_iff]
      intro δ hδ
      let δ' : ℝ := min (δ / 2) ((ψ y' - (-b)) / 2)
      have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hψy.1.1))
      have ht_in : ψ y' - δ' ∈ Set.Icc (-b) b := by
        have h1 : δ' ≤ (ψ y' - (-b)) / 2 := min_le_right _ _
        exact ⟨by linarith, by linarith [hψy.1.2]⟩
      have hneg_t : ρt (splitCoord (cy, ψ y' - δ')) < 0 := by
        have hm := hmono_t cy hcy (ψ y' - δ') ht_in (ψ y') ⟨hψy.1.1.le, hψy.1.2.le⟩ (by linarith)
        rw [hψy.2] at hm
        nlinarith [mul_pos hc₀_pos hδ'_pos]
      have hW_t : p + O (splitCoord (cy, ψ y' - δ')) ∈ W :=
        (hball_good (hbox_sub cy hcy (ψ y' - δ') ht_in).2).1
      refine ⟨p + O (splitCoord (cy, ψ y' - δ')), (hρ_iff _ hW_t).mpr hneg_t, ?_⟩
      rw [dist_eq_norm]
      have hsub : Φ y' - (p + O (splitCoord (cy, ψ y' - δ'))) = O (δ' • eLast) := by
        simp only [Φ, cy]
        rw [add_sub_add_left_eq_sub, ← map_sub]
        congr 1
        have h1 := splitCoord_add_last hN (clamp y') (ψ y' - δ') δ'
        rw [sub_add_cancel] at h1
        rw [h1, add_sub_cancel_left]
      rw [hsub, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hδ'_pos,
        norm_stdBasis, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    · refine ⟨fun j => ?_, ?_⟩
      · simp only [π, Φ, add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply,
          projCoord_splitCoord]
        exact abs_le.mpr (hcy j (Set.mem_univ j))
      · simp only [Φ, add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply,
          lastCoord_splitCoord]
        exact abs_le.mpr ⟨hψy.1.1.le, hψy.1.2.le⟩
  have hΦ_img : Φ '' box_a = frontier Ω ∩ K := by
    ext x
    constructor
    · rintro ⟨y', _, rfl⟩
      exact hΦ_mem y'
    · rintro ⟨hx_fr, hxK⟩
      let y' : Fin (N - 1) → ℝ := π x
      let t : ℝ := lastCoord hN (O.symm (x - p))
      have hy'_box : y' ∈ box_a := fun j _ => abs_le.mp (hxK.1 j)
      have ht_icc : t ∈ Set.Icc (-b) b := abs_le.mp hxK.2
      have hx_eq : x = p + O (splitCoord (y', t)) := by
        have h1 : splitCoord (y', t) = O.symm (x - p) := splitCoord_proj_last hN _
        rw [h1, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
      have hxW : x ∈ W := by
        rw [hx_eq]; exact (hball_good (hbox_sub y' hy'_box t ht_icc).2).1
      have hρx0 : ρ x = 0 := defining_eq_zero_on_frontier hΩ_open hW_open
        hρ_cd.continuous.continuousOn hρ_iff hx_fr hxW
      have hρt_xt0 : ρt (splitCoord (y', t)) = 0 := by
        dsimp only [ρt]; rwa [← hx_eq]
      have ht_eq_ψ : t = ψ y' := by
        have hψy := hψ_box y' hy'_box
        rcases lt_trichotomy t (ψ y') with hlt | heq | hgt
        · have hm := hmono_t y' hy'_box t ht_icc (ψ y') ⟨hψy.1.1.le, hψy.1.2.le⟩ hlt.le
          rw [hρt_xt0, hψy.2] at hm
          nlinarith [mul_pos hc₀_pos (sub_pos.mpr hlt)]
        · exact heq
        · have hm := hmono_t y' hy'_box (ψ y') ⟨hψy.1.1.le, hψy.1.2.le⟩ t ht_icc hgt.le
          rw [hρt_xt0, hψy.2] at hm
          nlinarith [mul_pos hc₀_pos (sub_pos.mpr hgt)]
      refine ⟨y', hy'_box, ?_⟩
      simp only [Φ, hclamp_eq y' hy'_box, ← ht_eq_ψ, ← hx_eq]
  have hV_open : IsOpen V := by
    have h1 : IsOpen {x : E N | ∀ j : Fin (N - 1), |π x j| < a} := by
      have heq : {x : E N | ∀ j : Fin (N - 1), |π x j| < a} =
          ⋂ j : Fin (N - 1), {x : E N | |π x j| < a} := by ext x; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const
      exact ((continuous_apply j).comp hπ_lip.continuous).abs
    have h2 : IsOpen {x : E N | |lastCoord hN (O.symm (x - p))| < b} := by
      refine isOpen_lt ?_ continuous_const
      exact (((EuclideanSpace.proj lastIdx : E N →L[ℝ] ℝ).continuous.comp
        (O.symm.continuous.comp (continuous_id.sub continuous_const)))).abs
    exact h1.inter h2
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {x : E N | ∀ j : Fin (N - 1), |π x j| ≤ a} := by
      have heq : {x : E N | ∀ j : Fin (N - 1), |π x j| ≤ a} =
          ⋂ j : Fin (N - 1), {x : E N | |π x j| ≤ a} := by ext x; simp
      rw [heq]
      refine isClosed_iInter fun j => isClosed_le ?_ continuous_const
      exact ((continuous_apply j).comp hπ_lip.continuous).abs
    have h2 : IsClosed {x : E N | |lastCoord hN (O.symm (x - p))| ≤ b} := by
      refine isClosed_le ?_ continuous_const
      exact (((EuclideanSpace.proj lastIdx : E N →L[ℝ] ℝ).continuous.comp
        (O.symm.continuous.comp (continuous_id.sub continuous_const)))).abs
    exact h1.inter h2
  have hK_comp : IsCompact K := by
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall p]
      refine ⟨r, fun x hx => ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      have h1 : x - p = O (splitCoord (π x, lastCoord hN (O.symm (x - p)))) := by
        rw [splitCoord_proj_last, LinearIsometryEquiv.apply_symm_apply]
      rw [h1, LinearIsometryEquiv.norm_map]
      have hy' : π x ∈ box_a := fun j _ => abs_le.mp (hx.1 j)
      have ht : lastCoord hN (O.symm (x - p)) ∈ Set.Icc (-b) b := abs_le.mp hx.2
      exact (mem_ball_zero_iff.mp (hbox_sub _ hy' _ ht).2).le
    exact hK_bdd.isCompact_closure.of_isClosed_subset hK_closed subset_closure
  have hK_sub_W : K ⊆ W := by
    intro x hx
    have h1 : x = p + O (splitCoord (π x, lastCoord hN (O.symm (x - p)))) := by
      rw [splitCoord_proj_last, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]
    rw [h1]
    exact (hball_good (hbox_sub _ (fun j _ => abs_le.mp (hx.1 j)) _ (abs_le.mp hx.2)).2).1
  refine ⟨{
    O := O, a := a, b := b, c₀ := c₀, ψ := ψ, Φ := Φ, π := π, V := V, K := K, K_lip := K_lip,
    ha_pos := ha_pos, hb_pos := hb_pos, hc₀_pos := hc₀_pos,
    hV_open := hV_open,
    hpV := ⟨fun j => by simp [π, projCoord, ha_pos], by simp [lastCoord, hb_pos]⟩,
    hV_sub_K := fun x hx => ⟨fun j => (hx.1 j).le, hx.2.le⟩,
    hK_closed := hK_closed,
    hK_comp := hK_comp,
    hK_sub_W := hK_sub_W,
    hπ_def := fun _ => rfl,
    hπ_lip := hπ_lip,
    hΦ_lip := hK_lip,
    hK_iff := fun x => ⟨fun hx => ⟨fun j _ => abs_le.mp (hx.1 j), abs_le.mp hx.2⟩,
      fun hx => ⟨fun j => abs_le.mpr (hx.1 j (Set.mem_univ j)), abs_le.mpr hx.2⟩⟩,
    hΦ_mem := hΦ_mem,
    hΦ_img := hΦ_img,
    hπ_Φ := fun y' hy' => by
      simp [π, Φ, hclamp_eq y' hy', projCoord_splitCoord],
    hψ_box := hψ_box,
    hΦ_eq := fun y' hy' => by simp [Φ, hclamp_eq y' hy'],
    hmono_t := hmono_t }⟩

/-- Local graph chart around any boundary point `p ∈ frontier Ω`: finite `(N-1)`-Hausdorff measure
and exact collar integral upper bound inside the chart box `K` for functions continuous on `closure Ω`. -/
private lemma exists_local_graph_chart {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) {ρ : E N → ℝ} {W : Set (E N)}
    (hρ_cd : ContDiff ℝ ∞ ρ) (hW_open : IsOpen W)
    (hρ_iff : ∀ x ∈ W, (x ∈ Ω ↔ ρ x < 0))
    {p : E N} (hpW : p ∈ W) (hp0 : ρ p = 0) (hp_df : fderiv ℝ ρ p ≠ 0) :
    ∃ (V K : Set (E N)) (c₀ : ℝ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ K ∧ IsClosed K ∧ K ⊆ W ∧ 0 < c₀ ∧
      μH[((N - 1 : ℕ) : ℝ)] (frontier Ω ∩ K) < ⊤ ∧
      ∀ g : E N → ℝ, ContinuousOn g (closure Ω) → (∀ x ∈ closure Ω, 0 ≤ g x) →
        ∀ η > 0, ∃ ε_p > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε_p,
          (∫ x in {x ∈ K | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}, g x) ≤
            (2 * ε / c₀) * (∫ x in frontier Ω ∩ K, g x ∂μH[((N - 1 : ℕ) : ℝ)]) + ε * η := by
  classical
  obtain ⟨ch⟩ := exists_local_graph_chart_data hN hΩ_open hρ_cd hW_open hρ_iff hpW hp0 hp_df
  let lastIdx : Fin N := ⟨N - 1, by omega⟩
  let eLast : E N := stdBasis lastIdx
  let box_a : Set (Fin (N - 1) → ℝ) := Set.univ.pi (fun _ => Set.Icc (-ch.a) ch.a)
  have hbox_meas : MeasurableSet box_a := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbox_comp : IsCompact box_a := isCompact_univ_pi fun _ => isCompact_Icc
  have hbox_vol_lt : (volume : Measure (Fin (N - 1) → ℝ)) box_a < ⊤ := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    refine ENNReal.prod_lt_top fun _ _ => ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hμH_box : μH[((N - 1 : ℕ) : ℝ)] box_a = volume box_a := by
    have h := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin (N - 1))
    rw [Fintype.card_fin] at h
    exact congrArg (fun μ => μ box_a) h
  have hμH_lt : μH[((N - 1 : ℕ) : ℝ)] (frontier Ω ∩ ch.K) < ⊤ := by
    rw [← ch.hΦ_img]
    calc μH[((N - 1 : ℕ) : ℝ)] (ch.Φ '' box_a)
        ≤ (ch.K_lip : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) * μH[((N - 1 : ℕ) : ℝ)] box_a :=
          ch.hΦ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg _) box_a
      _ < ⊤ := by
          rw [hμH_box]
          exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)
            hbox_vol_lt
  refine ⟨ch.V, ch.K, ch.c₀, ch.hV_open, ch.hpV, ch.hV_sub_K, ch.hK_closed, ch.hK_sub_W,
    ch.hc₀_pos, hμH_lt, ?_⟩
  intro g hg_cont hg_nn η hη
  let νK : Measure (E N) := (μH[((N - 1 : ℕ) : ℝ)]).restrict (frontier Ω ∩ ch.K)
  have _ : IsFiniteMeasure νK := ⟨by simp [νK, hμH_lt]⟩
  have hfrK_closed : IsClosed (frontier Ω ∩ ch.K) := isClosed_frontier.inter ch.hK_closed
  have hfrK_sub_cl : frontier Ω ∩ ch.K ⊆ closure Ω :=
    Set.inter_subset_left.trans frontier_subset_closure
  have hmeas_le : (volume : Measure (Fin (N - 1) → ℝ)).restrict box_a ≤ νK.map ch.π := by
    refine Measure.le_iff.mpr fun S hS => ?_
    rw [Measure.restrict_apply hS, Measure.map_apply ch.hπ_lip.continuous.measurable hS]
    let S' : Set (Fin (N - 1) → ℝ) := S ∩ box_a
    have hπ_img : ch.π '' (ch.Φ '' S') = S' := by
      ext y'
      constructor
      · rintro ⟨_, ⟨z', hz', rfl⟩, rfl⟩
        simpa [ch.hπ_Φ z' hz'.2] using hz'
      · intro hy'
        exact ⟨ch.Φ y', ⟨y', hy', rfl⟩, ch.hπ_Φ y' hy'.2⟩
    have hΦ_sub_fr : ch.Φ '' S' ⊆ frontier Ω ∩ ch.K := by
      rw [← ch.hΦ_img]; exact Set.image_mono Set.inter_subset_right
    have hΦ_sub_pre : ch.Φ '' S' ⊆ ch.π ⁻¹' S := by
      rintro _ ⟨z', hz', rfl⟩
      simpa [ch.hπ_Φ z' hz'.2] using hz'.1
    have hμH_eq : (volume : Measure (Fin (N - 1) → ℝ)) S' = μH[((N - 1 : ℕ) : ℝ)] S' := by
      have h := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin (N - 1))
      rw [Fintype.card_fin] at h
      exact (congrArg (fun μ => μ S') h).symm
    calc volume S' = μH[((N - 1 : ℕ) : ℝ)] (ch.π '' (ch.Φ '' S')) := by rw [hμH_eq, hπ_img]
      _ ≤ (1 : ℝ≥0∞) ^ ((N - 1 : ℕ) : ℝ) * μH[((N - 1 : ℕ) : ℝ)] (ch.Φ '' S') := by
          simpa using ch.hπ_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (N - 1)) (ch.Φ '' S')
      _ = μH[((N - 1 : ℕ) : ℝ)] (ch.Φ '' S') := by simp
      _ = νK (ch.Φ '' S') := by
          rw [Measure.restrict_apply' hfrK_closed.measurableSet, Set.inter_eq_left.mpr hΦ_sub_fr]
      _ ≤ νK (ch.π ⁻¹' S) := measure_mono hΦ_sub_pre
  have hcont_gΦ : Continuous (fun y' => g (ch.Φ y')) :=
    hg_cont.comp_continuous ch.hΦ_lip.continuous fun y' => frontier_subset_closure (ch.hΦ_mem y').1
  have hgraph_int_le : (∫ y' in box_a, g (ch.Φ y')) ≤
      ∫ x in frontier Ω ∩ ch.K, g x ∂μH[((N - 1 : ℕ) : ℝ)] := by
    have hfrK_comp : IsCompact (frontier Ω ∩ ch.K) :=
      ch.hK_comp.of_isClosed_subset hfrK_closed Set.inter_subset_right
    have hg_aesm_νK : AEStronglyMeasurable g νK :=
      (hg_cont.mono hfrK_sub_cl).aestronglyMeasurable hfrK_closed.measurableSet
    have hg_nn_νK : 0 ≤ᵐ[νK] g :=
      ae_restrict_of_forall_mem hfrK_closed.measurableSet fun x hx => hg_nn x (hfrK_sub_cl hx)
    have hint_R : Integrable g νK := by
      obtain ⟨Mg, hMg⟩ := hfrK_comp.exists_bound_of_continuousOn (hg_cont.mono hfrK_sub_cl)
      refine Integrable.mono' (integrable_const (max Mg 0)) hg_aesm_νK ?_
      exact ae_restrict_of_forall_mem hfrK_closed.measurableSet fun x hx =>
        (hMg x hx).trans (le_max_left Mg 0)
    have hL_eq : ∫ y' in box_a, g (ch.Φ y') =
        (∫⁻ y' in box_a, ENNReal.ofReal (g (ch.Φ y'))).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun y' => hg_nn _ (frontier_subset_closure (ch.hΦ_mem y').1))
        hcont_gΦ.aestronglyMeasurable
    have hR_eq : ∫ x in frontier Ω ∩ ch.K, g x ∂μH[((N - 1 : ℕ) : ℝ)] =
        (∫⁻ x, ENNReal.ofReal (g x) ∂νK).toReal :=
      MeasureTheory.integral_eq_lintegral_of_nonneg_ae hg_nn_νK hg_aesm_νK
    have hlint_le : ∫⁻ y' in box_a, ENNReal.ofReal (g (ch.Φ y')) ≤
        ∫⁻ x, ENNReal.ofReal (g x) ∂νK := by
      calc ∫⁻ y' in box_a, ENNReal.ofReal (g (ch.Φ y'))
          ≤ ∫⁻ y', ENNReal.ofReal (g (ch.Φ y')) ∂(νK.map ch.π) :=
            MeasureTheory.lintegral_mono' hmeas_le le_rfl
        _ = ∫⁻ x, ENNReal.ofReal (g (ch.Φ (ch.π x))) ∂νK :=
            MeasureTheory.lintegral_map (ENNReal.continuous_ofReal.comp hcont_gΦ).measurable
              ch.hπ_lip.continuous.measurable
        _ = ∫⁻ x, ENNReal.ofReal (g x) ∂νK := by
            refine MeasureTheory.lintegral_congr_ae ?_
            refine ae_restrict_of_forall_mem hfrK_closed.measurableSet fun x hx => ?_
            have hx_img : x ∈ ch.Φ '' box_a := ch.hΦ_img.symm ▸ hx
            obtain ⟨y', hy', rfl⟩ := hx_img
            dsimp only
            rw [ch.hπ_Φ y' hy']
    have hR_ne_top : ∫⁻ x, ENNReal.ofReal (g x) ∂νK ≠ ⊤ := by
      have := hint_R.2
      rw [hasFiniteIntegral_iff_ofReal hg_nn_νK] at this
      exact this.ne
    rw [hL_eq, hR_eq]
    exact ENNReal.toReal_mono hR_ne_top hlint_le
  have hvol_box_nn : 0 ≤ ((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal := ENNReal.toReal_nonneg
  let η' : ℝ := η * ch.c₀ / (2 * (((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal + 1))
  have hη'_pos : 0 < η' := div_pos (mul_pos hη ch.hc₀_pos) (by linarith)
  have hKcl_comp : IsCompact (ch.K ∩ closure Ω) :=
    ch.hK_comp.of_isClosed_subset (ch.hK_closed.inter isClosed_closure) Set.inter_subset_left
  have huc := hKcl_comp.uniformContinuousOn_of_continuous (hg_cont.mono Set.inter_subset_right)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δg, hδg_pos, hδg⟩ := huc η' hη'_pos
  refine ⟨ch.c₀ * δg / 4, div_pos (mul_pos ch.hc₀_pos hδg_pos) (by norm_num), fun ε hε => ?_⟩
  let S_col : Set (E N) := {x ∈ ch.K | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}
  have hS_closed : IsClosed S_col :=
    ch.hK_closed.inter
      ((isClosed_le continuous_const hρ_cd.continuous.neg).inter
        (isClosed_le hρ_cd.continuous.neg continuous_const))
  have hS_sub_cl : S_col ⊆ closure Ω := fun x hx => by
    have hneg : ρ x < 0 := by linarith [hx.2.1, hε.1]
    exact subset_closure ((hρ_iff x (ch.hK_sub_W hx.1)).mpr hneg)
  have hS_comp : IsCompact S_col :=
    ch.hK_comp.of_isClosed_subset hS_closed (fun _ h => h.1)
  let F : E N → ℝ := S_col.indicator g
  have hF_meas : Measurable F := measurable_indicator_of_continuousOn hS_closed (hg_cont.mono hS_sub_cl)
  have hmpO : MeasurePreserving ch.O.toHomeomorph.toMeasurableEquiv volume volume :=
    ch.O.measurePreserving
  have hF_shift : ∫ x in S_col, g x =
      ∫ q : (Fin (N - 1) → ℝ) × ℝ, F (p + ch.O (splitCoord q)) ∂(volume.prod volume) := by
    rw [← MeasureTheory.integral_indicator hS_closed.measurableSet]
    have h1 : ∫ x : E N, F x = ∫ y : E N, F (p + y) :=
      (MeasureTheory.integral_add_left_eq_self F p).symm
    have h2 : ∫ y : E N, F (p + y) = ∫ y : E N, F (p + ch.O y) :=
      (hmpO.integral_comp' (g := fun y => F (p + y))).symm
    have h3 : ∫ y : E N, F (p + ch.O y) =
        ∫ q : (Fin (N - 1) → ℝ) × ℝ, F (p + ch.O (splitCoordEquiv hN q)) ∂(volume.prod volume) :=
      ((splitCoordEquiv_measurePreserving hN).integral_comp' (g := fun y => F (p + ch.O y))).symm
    rw [h1, h2, h3]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [splitCoordEquiv_apply]
  have hF_int : Integrable (fun q : (Fin (N - 1) → ℝ) × ℝ => F (p + ch.O (splitCoord q)))
      (volume.prod volume) := by
    have hF_int_EN : Integrable F volume :=
      ((hg_cont.mono hS_sub_cl).integrableOn_compact hS_comp).integrable_indicator
        hS_closed.measurableSet
    have h1 : Integrable (fun y : E N => F (p + y)) volume := hF_int_EN.comp_add_left p
    have h2 : Integrable (fun y : E N => F (p + ch.O y)) volume :=
      (ch.O.measurePreserving.integrable_comp_emb ch.O.toHomeomorph.measurableEmbedding).mpr h1
    have h3 := ((splitCoordEquiv_measurePreserving hN).integrable_comp_emb
      (splitCoordEquiv hN).measurableEmbedding).mpr h2
    exact h3.congr (Filter.Eventually.of_forall fun q => by simp only [Function.comp_apply, splitCoordEquiv_apply])
  rw [hF_shift, MeasureTheory.integral_prod _ hF_int]
  have hslice_le : ∀ y' : Fin (N - 1) → ℝ,
      (∫ t : ℝ, F (p + ch.O (splitCoord (y', t)))) ≤
        box_a.indicator (fun z' => (2 * ε / ch.c₀) * (g (ch.Φ z') + η')) y' := by
    intro y'
    by_cases hy' : y' ∈ box_a
    · rw [Set.indicator_of_mem hy']
      let I_slice : Set ℝ := Set.Icc (ch.ψ y' - 2 * ε / ch.c₀) (ch.ψ y')
      have hdom_t : ∀ t : ℝ, F (p + ch.O (splitCoord (y', t))) ≤
          I_slice.indicator (fun _ => g (ch.Φ y') + η') t := by
        intro t
        by_cases hmem : p + ch.O (splitCoord (y', t)) ∈ S_col
        · have ht_icc : t ∈ Set.Icc (-ch.b) ch.b := by
            have h2 := (ch.hK_iff _).mp hmem.1 |>.2
            simpa [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply,
              lastCoord_splitCoord] using h2
          have hρ_lo : ε ≤ -ρ (p + ch.O (splitCoord (y', t))) := hmem.2.1
          have hρ_hi : -ρ (p + ch.O (splitCoord (y', t))) ≤ 2 * ε := hmem.2.2
          have hψy := ch.hψ_box y' hy'
          have ht_le_ψ : t ≤ ch.ψ y' := by
            by_contra hgt
            push Not at hgt
            have hm := ch.hmono_t y' hy' (ch.ψ y') ⟨hψy.1.1.le, hψy.1.2.le⟩ t ht_icc hgt.le
            rw [hψy.2] at hm
            linarith [mul_pos ch.hc₀_pos (sub_pos.mpr hgt), hε.1]
          have hψ_sub_t : ch.ψ y' - t ≤ 2 * ε / ch.c₀ := by
            have hm := ch.hmono_t y' hy' t ht_icc (ch.ψ y') ⟨hψy.1.1.le, hψy.1.2.le⟩ ht_le_ψ
            rw [hψy.2] at hm
            rw [le_div_iff₀ ch.hc₀_pos]
            linarith
          have ht_in_I : t ∈ I_slice := ⟨by linarith, ht_le_ψ⟩
          dsimp only [F]
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ht_in_I]
          have hdist_lt : dist (p + ch.O (splitCoord (y', t))) (ch.Φ y') < δg := by
            rw [dist_eq_norm]
            have hsub : (p + ch.O (splitCoord (y', t))) - ch.Φ y' = ch.O ((t - ch.ψ y') • eLast) := by
              rw [ch.hΦ_eq y' hy', add_sub_add_left_eq_sub, ← map_sub]
              congr 1
              have h1 := splitCoord_add_last hN y' (ch.ψ y') (t - ch.ψ y')
              rw [add_sub_cancel] at h1
              rw [h1, add_sub_cancel_left]
            rw [hsub, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, norm_stdBasis,
              mul_one, abs_of_nonpos (sub_nonpos.mpr ht_le_ψ), neg_sub]
            have hε_lt : ε < ch.c₀ * δg / 4 := hε.2
            have h2ε : 2 * ε / ch.c₀ < δg := by rw [div_lt_iff₀ ch.hc₀_pos]; linarith
            linarith
          have hΦ_Kcl : ch.Φ y' ∈ ch.K ∩ closure Ω :=
            ⟨(ch.hΦ_mem y').2, frontier_subset_closure (ch.hΦ_mem y').1⟩
          have hg_close := hδg _ ⟨hmem.1, hS_sub_cl hmem⟩ _ hΦ_Kcl hdist_lt
          rw [Real.dist_eq] at hg_close
          linarith [(abs_lt.mp hg_close).2]
        · dsimp only [F]
          rw [Set.indicator_of_notMem hmem]
          exact Set.indicator_nonneg (fun _ _ =>
            by linarith [hg_nn (ch.Φ y') (frontier_subset_closure (ch.hΦ_mem y').1)]) t
      have hint_R_t : Integrable (I_slice.indicator (fun _ : ℝ => g (ch.Φ y') + η')) volume :=
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Icc
      have hint_L_t : Integrable (fun t : ℝ => F (p + ch.O (splitCoord (y', t)))) volume := by
        have hmeas_t : Measurable (fun t : ℝ => F (p + ch.O (splitCoord (y', t)))) := by
          have hfn : (fun t : ℝ => p + ch.O (splitCoord (y', t))) =
              fun t => p + ch.O (splitCoord (y', 0) + t • eLast) := by
            funext t; have := splitCoord_add_last hN y' 0 t; rw [zero_add] at this; rw [this]
          refine hF_meas.comp ?_
          rw [hfn]
          exact (continuous_const.add (ch.O.continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))).measurable
        refine Integrable.mono' hint_R_t hmeas_t.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => ?_)
        have hnn : 0 ≤ F (p + ch.O (splitCoord (y', t))) :=
          Set.indicator_nonneg (fun x hx => hg_nn x (hS_sub_cl hx)) _
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hdom_t t
      calc ∫ t : ℝ, F (p + ch.O (splitCoord (y', t)))
          ≤ ∫ t : ℝ, I_slice.indicator (fun _ => g (ch.Φ y') + η') t :=
            MeasureTheory.integral_mono hint_L_t hint_R_t hdom_t
        _ = (volume I_slice).toReal * (g (ch.Φ y') + η') := by
            rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
                Measure.real, smul_eq_mul]
        _ = (2 * ε / ch.c₀) * (g (ch.Φ y') + η') := by
            rw [Real.volume_Icc, show ch.ψ y' - (ch.ψ y' - 2 * ε / ch.c₀) = 2 * ε / ch.c₀ by ring,
                ENNReal.toReal_ofReal (div_nonneg (by linarith [hε.1]) ch.hc₀_pos.le)]
    · rw [Set.indicator_of_notMem hy']
      have hzero_t : ∀ t : ℝ, F (p + ch.O (splitCoord (y', t))) = 0 := by
        intro t
        apply Set.indicator_of_notMem
        intro hmem
        apply hy'
        have h1 := ((ch.hK_iff _).mp hmem.1).1
        dsimp only [box_a]
        simpa [ch.hπ_def, add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply,
          projCoord_splitCoord] using h1
      simp [hzero_t]
  have hint_outer_L : Integrable (fun y' : Fin (N - 1) → ℝ =>
      ∫ t : ℝ, F (p + ch.O (splitCoord (y', t)))) volume := hF_int.integral_prod_left
  have hint_outer_R : Integrable (box_a.indicator (fun z' => (2 * ε / ch.c₀) * (g (ch.Φ z') + η'))) volume := by
    have hcont_R : Continuous (fun z' => (2 * ε / ch.c₀) * (g (ch.Φ z') + η')) :=
      continuous_const.mul (hcont_gΦ.add continuous_const)
    exact (hcont_R.continuousOn.integrableOn_compact hbox_comp).integrable_indicator hbox_meas
  have hstep_int := MeasureTheory.integral_mono hint_outer_L hint_outer_R hslice_le
  rw [MeasureTheory.integral_indicator hbox_meas, MeasureTheory.integral_const_mul] at hstep_int
  have hint_gΦ : IntegrableOn (fun z' => g (ch.Φ z')) box_a volume :=
    hcont_gΦ.continuousOn.integrableOn_compact hbox_comp
  have hint_η' : IntegrableOn (fun _ : Fin (N - 1) → ℝ => η') box_a volume :=
    integrableOn_const hbox_vol_lt.ne
  rw [MeasureTheory.integral_add hint_gΦ hint_η', MeasureTheory.setIntegral_const, Measure.real,
      smul_eq_mul, mul_add] at hstep_int
  have hη_bound : (2 * ε / ch.c₀) * (((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal * η') ≤
      ε * η := by
    have hden : 0 < 2 * (((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal + 1) := by linarith
    have h1 : (2 * ε / ch.c₀) * (((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal * η') =
        ε * η * (((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal /
          (((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal + 1)) := by
      dsimp only [η']; field_simp [ch.hc₀_pos.ne', hden.ne']
    rw [h1]
    have hfrac_le : ((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal /
        (((volume : Measure (Fin (N - 1) → ℝ)) box_a).toReal + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hεη_nn : 0 ≤ ε * η := mul_nonneg hε.1.le hη.le
    nlinarith
  have hfirst_le : (2 * ε / ch.c₀) * (∫ y' in box_a, g (ch.Φ y')) ≤
      (2 * ε / ch.c₀) * (∫ x in frontier Ω ∩ ch.K, g x ∂μH[((N - 1 : ℕ) : ℝ)]) :=
    mul_le_mul_of_nonneg_left hgraph_int_le (div_nonneg (by linarith [hε.1]) ch.hc₀_pos.le)
  linarith

/-- Global finite `(N - 1)`-Hausdorff surface measure and global collar integral bound on a
smooth bounded domain `Ω`, for any function nonnegative and continuous on `closure Ω`. -/
private lemma smoothDomain_hausdorff_and_collar {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ : IsSmoothDomain Ω) {ρ : E N → ℝ} {W : Set (E N)}
    (hρ_cd : ContDiff ℝ ∞ ρ) (hW_open : IsOpen W)
    (hfr_sub_W : frontier Ω ⊆ W)
    (hρ_neg : ∀ x ∈ Ω, ρ x < 0)
    (hρ_fr : ∀ p ∈ frontier Ω, ρ p = 0 ∧ fderiv ℝ ρ p ≠ 0)
    (hρ_iff : ∀ x ∈ W, (x ∈ Ω ↔ ρ x < 0)) :
    μH[((N - 1 : ℕ) : ℝ)] (frontier Ω) < ⊤ ∧
    ∃ C_col > 0, ∀ g : E N → ℝ, ContinuousOn g (closure Ω) → (∀ x ∈ closure Ω, 0 ≤ g x) →
      ∀ η > 0, ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₁,
        (∫ x in {x ∈ Ω | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}, g x) ≤
          ε * C_col * (∫ x in frontier Ω, g x ∂μH[((N - 1 : ℕ) : ℝ)]) + ε * η := by
  classical
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hchart : ∀ p : frontier Ω, ∃ (V K : Set (E N)) (c₀ : ℝ),
      IsOpen V ∧ p.1 ∈ V ∧ V ⊆ K ∧ IsClosed K ∧ K ⊆ W ∧ 0 < c₀ ∧
      μH[((N - 1 : ℕ) : ℝ)] (frontier Ω ∩ K) < ⊤ ∧
      ∀ g : E N → ℝ, ContinuousOn g (closure Ω) → (∀ x ∈ closure Ω, 0 ≤ g x) →
        ∀ η > 0, ∃ ε_p > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε_p,
          (∫ x in {x ∈ K | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}, g x) ≤
            (2 * ε / c₀) * (∫ x in frontier Ω ∩ K, g x ∂μH[((N - 1 : ℕ) : ℝ)]) + ε * η :=
    fun p => exists_local_graph_chart hN hΩ.1 hρ_cd hW_open hρ_iff
      (hfr_sub_W p.2) (hρ_fr p.1 p.2).1 (hρ_fr p.1 p.2).2
  choose V K c hspec using hchart
  obtain ⟨s, hs⟩ := hfr_comp.elim_finite_subcover V (fun p => (hspec p).1)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hspec ⟨x, hx⟩).2.1⟩)
  have hμH_fr : μH[((N - 1 : ℕ) : ℝ)] (frontier Ω) < ⊤ := by
    have hsub : frontier Ω ⊆ ⋃ p ∈ s, (frontier Ω ∩ K p) := fun x hx => by
      obtain ⟨p, hp_s, hxV⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion₂.mpr ⟨p, hp_s, hx, (hspec p).2.2.1 hxV⟩
    calc μH[((N - 1 : ℕ) : ℝ)] (frontier Ω)
        ≤ μH[((N - 1 : ℕ) : ℝ)] (⋃ p ∈ s, (frontier Ω ∩ K p)) := measure_mono hsub
      _ ≤ ∑ p ∈ s, μH[((N - 1 : ℕ) : ℝ)] (frontier Ω ∩ K p) := measure_biUnion_finset_le _ _
      _ < ⊤ := ENNReal.sum_lt_top.mpr fun p _ => (hspec p).2.2.2.2.2.2.1
  let U : Set (E N) := ⋃ p ∈ s, V p
  have hU_open : IsOpen U := isOpen_biUnion fun p _ => (hspec p).1
  have hcl_diff_comp : IsCompact (closure Ω \ U) :=
    hΩ.2.2.1.isCompact_closure.diff hU_open
  have hcl_diff_sub_Ω : closure Ω \ U ⊆ Ω := fun x hx => by
    by_contra hnotΩ
    have hx_fr : x ∈ frontier Ω := by
      rw [frontier, hΩ.1.interior_eq]
      exact ⟨hx.1, hnotΩ⟩
    exact hx.2 (hs hx_fr)
  have hδU : ∃ δ_U > 0, ∀ x ∈ closure Ω \ U, 2 * δ_U < -ρ x := by
    by_cases hne : (closure Ω \ U).Nonempty
    · obtain ⟨x0, hx0_mem, hx0_min⟩ := hcl_diff_comp.exists_isMinOn hne
        hρ_cd.continuous.neg.continuousOn
      have hpos : 0 < -ρ x0 := neg_pos.mpr (hρ_neg x0 (hcl_diff_sub_Ω hx0_mem))
      refine ⟨(-ρ x0) / 4, by linarith, fun x hx => ?_⟩
      have hle : -ρ x0 ≤ -ρ x := hx0_min hx
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx => by rw [hne] at hx; exact hx.elim⟩
  obtain ⟨δ_U, hδU_pos, hδU_bound⟩ := hδU
  let C_col : ℝ := (∑ p ∈ s, (2 / c p)) + 1
  have hC_col_pos : 0 < C_col := by
    have hsum_nn : 0 ≤ ∑ p ∈ s, (2 / c p) :=
      Finset.sum_nonneg fun p _ => div_nonneg (by norm_num) (hspec p).2.2.2.2.2.1.le
    linarith
  refine ⟨hμH_fr, C_col, hC_col_pos, fun g hg_cont hg_nn η hη => ?_⟩
  let η_each : ℝ := η / ((s.card : ℝ) + 1)
  have hη_each_pos : 0 < η_each := div_pos hη (by positivity)
  have hεp : ∀ p : frontier Ω, ∃ ε_p > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε_p,
      (∫ x in {x ∈ K p | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}, g x) ≤
        (2 * ε / c p) * (∫ x in frontier Ω ∩ K p, g x ∂μH[((N - 1 : ℕ) : ℝ)]) + ε * η_each :=
    fun p => (hspec p).2.2.2.2.2.2.2 g hg_cont hg_nn η_each hη_each_pos
  choose εp hεp_spec using hεp
  let ε₁ : ℝ := if hs_ne : s.Nonempty then min δ_U (s.inf' hs_ne εp) else δ_U
  have hε₁_pos : 0 < ε₁ := by
    dsimp only [ε₁]
    split_ifs with hs_ne
    · refine lt_min hδU_pos ?_
      rw [Finset.lt_inf'_iff]
      exact fun p _ => (hεp_spec p).1
    · exact hδU_pos
  have hε₁_le_δU : ε₁ ≤ δ_U := by
    dsimp only [ε₁]
    split_ifs with hs_ne
    · exact min_le_left _ _
    · exact le_rfl
  have hε₁_le_εp : ∀ p ∈ s, ε₁ ≤ εp p := by
    intro p hp_s
    have hs_ne : s.Nonempty := ⟨p, hp_s⟩
    dsimp only [ε₁]
    rw [dif_pos hs_ne]
    exact (min_le_right _ _).trans (Finset.inf'_le εp hp_s)
  refine ⟨ε₁, hε₁_pos, fun ε hε => ?_⟩
  let S_glob : Set (E N) := {x ∈ Ω | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}
  let S_loc : frontier Ω → Set (E N) := fun p => {x ∈ K p | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}
  have hS_loc_closed : ∀ p, IsClosed (S_loc p) := fun p =>
    (hspec p).2.2.2.1.inter
      ((isClosed_le continuous_const hρ_cd.continuous.neg).inter
        (isClosed_le hρ_cd.continuous.neg continuous_const))
  have hS_loc_sub_cl : ∀ p, S_loc p ⊆ closure Ω := fun p x hx => by
    have hneg : ρ x < 0 := by linarith [hx.2.1, hε.1]
    exact subset_closure ((hρ_iff x ((hspec p).2.2.2.2.1 hx.1)).mpr hneg)
  have hS_glob_sub : S_glob ⊆ ⋃ p ∈ s, S_loc p := by
    intro x hx
    have hxU : x ∈ U := by
      by_contra hnotU
      have hgt := hδU_bound x ⟨subset_closure hx.1, hnotU⟩
      have hε_lt : ε < δ_U := lt_of_lt_of_le hε.2 hε₁_le_δU
      linarith [hx.2.2]
    obtain ⟨p, hp_s, hxV⟩ := Set.mem_iUnion₂.mp hxU
    exact Set.mem_iUnion₂.mpr ⟨p, hp_s, (hspec p).2.2.1 hxV, hx.2⟩
  have hS_loc_int : ∀ p, IntegrableOn g (S_loc p) volume := fun p => by
    have hcomp : IsCompact (S_loc p) :=
      hΩ.2.2.1.isCompact_closure.of_isClosed_subset (hS_loc_closed p) (hS_loc_sub_cl p)
    exact (hg_cont.mono (hS_loc_sub_cl p)).integrableOn_compact hcomp
  have hunion_le : ∀ t : Finset (frontier Ω),
      (∫ x in ⋃ p ∈ t, S_loc p, g x) ≤ ∑ p ∈ t, ∫ x in S_loc p, g x := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      have hbi : (⋃ p ∈ Finset.cons a t ha, S_loc p) = S_loc a ∪ ⋃ p ∈ t, S_loc p := by
        ext x; simp
      rw [hbi, Finset.sum_cons]
      have hU_int : IntegrableOn g (⋃ p ∈ t, S_loc p) volume :=
        MeasureTheory.integrableOn_finset_iUnion.mpr fun p _ => hS_loc_int p
      have h1 : (∫ x in S_loc a ∪ ⋃ p ∈ t, S_loc p, g x) ≤
          (∫ x in S_loc a, g x) + ∫ x in ⋃ p ∈ t, S_loc p, g x := by
        have hnn_S : ∀ x ∈ S_loc a ∪ ⋃ p ∈ t, S_loc p, 0 ≤ g x := fun x hx => by
          rcases hx with hx | hx
          · exact hg_nn x (hS_loc_sub_cl a hx)
          · obtain ⟨p, _, hxp⟩ := Set.mem_iUnion₂.mp hx
            exact hg_nn x (hS_loc_sub_cl p hxp)
        have hdiff_sub : (⋃ p ∈ t, S_loc p) \ S_loc a ⊆ ⋃ p ∈ t, S_loc p := Set.sdiff_subset
        have hdisj : Disjoint (S_loc a) ((⋃ p ∈ t, S_loc p) \ S_loc a) := disjoint_sdiff_self_right
        have hmeas_diff : MeasurableSet ((⋃ p ∈ t, S_loc p) \ S_loc a) :=
          (Finset.measurableSet_biUnion t fun p _ => (hS_loc_closed p).measurableSet).diff
            (hS_loc_closed a).measurableSet
        rw [← Set.union_sdiff_self,
          MeasureTheory.setIntegral_union hdisj hmeas_diff (hS_loc_int a) (hU_int.mono_set hdiff_sub)]
        have hmono_diff : (∫ x in (⋃ p ∈ t, S_loc p) \ S_loc a, g x) ≤
            ∫ x in ⋃ p ∈ t, S_loc p, g x :=
          MeasureTheory.setIntegral_mono_set hU_int
            (ae_restrict_of_forall_mem
              (Finset.measurableSet_biUnion t fun p _ => (hS_loc_closed p).measurableSet)
              fun x hx => hnn_S x (Or.inr hx))
            (Filter.Eventually.of_forall hdiff_sub)
        linarith
      linarith
  have hS_glob_le : (∫ x in S_glob, g x) ≤ ∫ x in ⋃ p ∈ s, S_loc p, g x := by
    have hU_int : IntegrableOn g (⋃ p ∈ s, S_loc p) volume :=
      MeasureTheory.integrableOn_finset_iUnion.mpr fun p _ => hS_loc_int p
    refine MeasureTheory.setIntegral_mono_set hU_int
      (ae_restrict_of_forall_mem
        (Finset.measurableSet_biUnion s fun p _ => (hS_loc_closed p).measurableSet)
        fun x hx => by
          obtain ⟨p, _, hxp⟩ := Set.mem_iUnion₂.mp hx
          exact hg_nn x (hS_loc_sub_cl p hxp))
      (Filter.Eventually.of_forall hS_glob_sub)
  have _ : IsFiniteMeasure ((μH[((N - 1 : ℕ) : ℝ)]).restrict (frontier Ω)) :=
    ⟨by simpa using hμH_fr⟩
  have hg_int_fr : IntegrableOn g (frontier Ω) μH[((N - 1 : ℕ) : ℝ)] := by
    obtain ⟨Mg, hMg⟩ := hfr_comp.exists_bound_of_continuousOn (hg_cont.mono frontier_subset_closure)
    refine Integrable.mono' (integrable_const (max Mg 0))
      ((hg_cont.mono frontier_subset_closure).aestronglyMeasurable isClosed_frontier.measurableSet) ?_
    exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx =>
      (hMg x hx).trans (le_max_left Mg 0)
  have hfr_mono : ∀ p : frontier Ω,
      (∫ x in frontier Ω ∩ K p, g x ∂μH[((N - 1 : ℕ) : ℝ)]) ≤
        ∫ x in frontier Ω, g x ∂μH[((N - 1 : ℕ) : ℝ)] := fun p =>
    MeasureTheory.setIntegral_mono_set hg_int_fr
      (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx =>
        hg_nn x (frontier_subset_closure hx))
      (Filter.Eventually.of_forall Set.inter_subset_left)
  have hfr_int_nn : 0 ≤ ∫ x in frontier Ω, g x ∂μH[((N - 1 : ℕ) : ℝ)] := by
    refine MeasureTheory.setIntegral_nonneg isClosed_frontier.measurableSet fun x hx => ?_
    exact hg_nn x (frontier_subset_closure hx)
  have hsum_bound : (∑ p ∈ s, ∫ x in S_loc p, g x) ≤
      ε * C_col * (∫ x in frontier Ω, g x ∂μH[((N - 1 : ℕ) : ℝ)]) + ε * η := by
    have hterm : ∀ p ∈ s, (∫ x in S_loc p, g x) ≤
        (2 * ε / c p) * (∫ x in frontier Ω, g x ∂μH[((N - 1 : ℕ) : ℝ)]) + ε * η_each := by
      intro p hp_s
      have hε_p : ε ∈ Set.Ioo (0 : ℝ) (εp p) := ⟨hε.1, lt_of_lt_of_le hε.2 (hε₁_le_εp p hp_s)⟩
      have hloc := (hεp_spec p).2 ε hε_p
      have h2ε_nn : 0 ≤ 2 * ε / c p := div_nonneg (by linarith [hε.1]) (hspec p).2.2.2.2.2.1.le
      have hmul := mul_le_mul_of_nonneg_left (hfr_mono p) h2ε_nn
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcoeff_eq : (∑ p ∈ s, 2 * ε / c p) = ε * (∑ p ∈ s, 2 / c p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hcoeff_eq] at hsum1
    have hfirst_le : ε * (∑ p ∈ s, 2 / c p) * (∫ x in frontier Ω, g x ∂μH[((N - 1 : ℕ) : ℝ)]) ≤
        ε * C_col * (∫ x in frontier Ω, g x ∂μH[((N - 1 : ℕ) : ℝ)]) := by
      have h1 : ε * (∑ p ∈ s, 2 / c p) ≤ ε * C_col := by
        dsimp only [C_col]; nlinarith [hε.1]
      exact mul_le_mul_of_nonneg_right h1 hfr_int_nn
    have hsecond_le : (s.card : ℝ) * (ε * η_each) ≤ ε * η := by
      have hcard_nn : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg s.card
      have hden : 0 < (s.card : ℝ) + 1 := by linarith
      have heq : (s.card : ℝ) * (ε * η_each) = ε * η * ((s.card : ℝ) / ((s.card : ℝ) + 1)) := by
        dsimp only [η_each]
        rw [mul_div_assoc', mul_div_assoc', mul_left_comm (s.card : ℝ) ε η]
        ring
      rw [heq]
      have hfrac : (s.card : ℝ) / ((s.card : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]; linarith
      nlinarith [mul_pos hε.1 hη]
    linarith
  exact (hS_glob_le.trans (hunion_le s)).trans hsum_bound


private lemma HasMVPOn.const {N : ℕ} [NeZero N] (U : Set (E N)) (a : ℝ) :
    HasMVPOn U (fun _ => a) := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  refine ⟨continuousOn_const, fun c _ r _ _ => ?_⟩
  simp

private lemma HasMVPOn.add {N : ℕ} [NeZero N] {U : Set (E N)} {u v : E N → ℝ}
    (hu : HasMVPOn U u) (hv : HasMVPOn U v) : HasMVPOn U (fun x => u x + v x) := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  refine ⟨hu.1.add hv.1, fun c hc r hr hcb => ?_⟩
  have hcu : Continuous (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) :=
    hu.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun w =>
      hcb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2, mul_one])
  have hcv : Continuous (fun w : sphere (0 : E N) 1 => v (c + r • w.1)) :=
    hv.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun w =>
      hcb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2, mul_one])
  have hiu : Integrable (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) (sphereProb N) :=
    hcu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiv : Integrable (fun w : sphere (0 : E N) 1 => v (c + r • w.1)) (sphereProb N) :=
    hcv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only
  rw [MeasureTheory.integral_add hiu hiv, ← hu.2 c hc r hr hcb, ← hv.2 c hc r hr hcb]

private lemma HasMVPOn.sub {N : ℕ} [NeZero N] {U : Set (E N)} {u v : E N → ℝ}
    (hu : HasMVPOn U u) (hv : HasMVPOn U v) : HasMVPOn U (fun x => u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

private lemma HasMVPOn.const_mul {N : ℕ} [NeZero N] {U : Set (E N)} {u : E N → ℝ}
    (a : ℝ) (hu : HasMVPOn U u) : HasMVPOn U (fun x => a * u x) := by
  refine ⟨continuousOn_const.mul hu.1, fun c hc r hr hcb => ?_⟩
  dsimp only
  rw [MeasureTheory.integral_const_mul, ← hu.2 c hc r hr hcb]

private lemma IsSubharmonicOn.sub_hasMVPOn {N : ℕ} [NeZero N] {U : Set (E N)} {u h : E N → ℝ}
    (hu : IsSubharmonicOn U u) (hh : HasMVPOn U h) : IsSubharmonicOn U (fun x => u x - h x) := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  refine ⟨hu.1.sub hh.1, fun c hc => ?_⟩
  obtain ⟨r₀, hr₀, havg⟩ := hu.2 c hc
  refine ⟨r₀, hr₀, fun r hr hlt hcb => ?_⟩
  have hcu : Continuous (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) :=
    hu.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun w =>
      hcb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2, mul_one])
  have hch : Continuous (fun w : sphere (0 : E N) 1 => h (c + r • w.1)) :=
    hh.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun w =>
      hcb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2, mul_one])
  have hiu : Integrable (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) (sphereProb N) :=
    hcu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hih : Integrable (fun w : sphere (0 : E N) 1 => h (c + r • w.1)) (sphereProb N) :=
    hch.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  dsimp only
  rw [MeasureTheory.integral_sub hiu hih, ← hh.2 c hc r hr hcb]
  linarith [havg r hr hlt hcb]

private lemma le_of_hasMVPOn_le_frontier {N : ℕ} [NeZero N] {U : Set (E N)}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) {u v : E N → ℝ}
    (hu_cont : ContinuousOn u (closure U)) (hv_cont : ContinuousOn v (closure U))
    (hu_sub : IsSubharmonicOn U u) (hv_mvp : HasMVPOn U v)
    (hfr : ∀ p ∈ frontier U, u p ≤ v p) : ∀ x ∈ closure U, u x ≤ v x := by
  intro x hx
  have hcont_sub : ContinuousOn (fun y => u y - v y) (closure U) := hu_cont.sub hv_cont
  have h := max_principle_bounded hU_open hU_bdd hcont_sub
    (hu_sub.sub_hasMVPOn hv_mvp) (M := 0) (fun p hp => by linarith [hfr p hp]) x hx
  linarith

private lemma continuousOn_union_of_isClosed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s t : Set α} (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) : ContinuousOn f (s ∪ t) := by
  intro x hx
  by_cases hxs : x ∈ s
  · by_cases hxt : x ∈ t
    · exact (hfs x hxs).union (hft x hxt)
    · have hnhds : tᶜ ∈ 𝓝 x := ht.isOpen_compl.mem_nhds hxt
      have hle : 𝓝[s ∪ t] x ≤ 𝓝[s] x :=
        le_inf inf_le_left (Filter.le_principal_iff.mpr (by
          filter_upwards [Filter.mem_inf_of_left hnhds,
            Filter.mem_inf_of_right (Filter.mem_principal_self (s ∪ t))] with y hyt hst
          exact Or.resolve_right hst hyt))
      exact (hfs x hxs).mono_left hle
  · have hxt : x ∈ t := hx.resolve_left hxs
    have hnhds : sᶜ ∈ 𝓝 x := hs.isOpen_compl.mem_nhds hxs
    have hle : 𝓝[s ∪ t] x ≤ 𝓝[t] x :=
      le_inf inf_le_left (Filter.le_principal_iff.mpr (by
        filter_upwards [Filter.mem_inf_of_left hnhds,
          Filter.mem_inf_of_right (Filter.mem_principal_self (s ∪ t))] with y hys hst
        exact Or.resolve_left hst hys))
    exact (hft x hxt).mono_left hle

/-- Explicit harmonic exterior-ball barrier centered at `q` with radius `R₀`. -/
private noncomputable def extBarrier (N : ℕ) (q : E N) (R₀ : ℝ) (x : E N) : ℝ :=
  if N = 2 then
    Real.log (‖x - q‖ ^ 2 / R₀ ^ 2)
  else
    (R₀ ^ 2) ^ ((2 - (N : ℝ)) / 2) - (‖x - q‖ ^ 2) ^ ((2 - (N : ℝ)) / 2)

private lemma extBarrier_contDiffOn_and_laplacian {N : ℕ} (_hN : 2 ≤ N) (q : E N) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ContDiffOn ℝ 2 (extBarrier N q R₀) {x : E N | x ≠ q} ∧
    ∀ x : E N, x ≠ q → laplacian (extBarrier N q R₀) x = 0 := by
  have hsq_pos : ∀ x : E N, x ≠ q → 0 < ‖x - q‖ ^ 2 := fun x hx =>
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hsq_cd : ContDiff ℝ 2 (fun x : E N => ‖x - q‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  by_cases hN2 : N = 2
  · have hfun : extBarrier N q R₀ = fun x => Real.log (‖x - q‖ ^ 2 / R₀ ^ 2) := by
      funext x; simp [extBarrier, hN2]
    rw [hfun]
    let φ : ℝ → ℝ := fun s => Real.log (s / R₀ ^ 2)
    have hφ_cd : ∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 φ s := fun s hs => by
      have hdiv : ContDiffAt ℝ 2 (fun t : ℝ => t / R₀ ^ 2) s :=
        contDiffAt_id.div_const (R₀ ^ 2)
      exact (Real.contDiffAt_log.mpr (div_pos hs (sq_pos_of_pos hR₀)).ne').comp s hdiv
    have hφ_d1 : ∀ s : ℝ, 0 < s → deriv φ s = s⁻¹ := fun s hs => by
      have h1 : HasDerivAt (fun t : ℝ => t / R₀ ^ 2) (1 / R₀ ^ 2) s :=
        (hasDerivAt_id s).div_const (R₀ ^ 2)
      have h2 : HasDerivAt φ ((1 / R₀ ^ 2) / (s / R₀ ^ 2)) s :=
        h1.log (div_pos hs (sq_pos_of_pos hR₀)).ne'
      rw [h2.deriv]
      field_simp [hs.ne', hR₀.ne']
    have hφ_d2 : ∀ s : ℝ, 0 < s → deriv (deriv φ) s = -(s ^ 2)⁻¹ := fun s hs => by
      have hev : deriv φ =ᶠ[𝓝 s] fun t => t⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
        exact hφ_d1 t ht
      rw [hev.deriv_eq]
      exact (hasDerivAt_inv hs.ne').deriv
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · change ContDiffWithinAt ℝ 2 (fun y => φ (‖y - q‖ ^ 2)) {x | x ≠ q} x
      exact ((hφ_cd _ (hsq_pos x hx)).comp x hsq_cd.contDiffAt).contDiffWithinAt
    · have hs := hsq_pos x hx
      have hlap := laplacian_comp_norm_sq (φ := φ) (c := q) (x := x) (hφ_cd _ hs)
      have hN2' : (N : ℝ) = 2 := by exact_mod_cast hN2
      rw [hφ_d1 _ hs, hφ_d2 _ hs, hN2'] at hlap
      have hne : ‖x - q‖ ^ 2 ≠ 0 := hs.ne'
      change laplacian (fun y => φ (‖y - q‖ ^ 2)) x = 0
      rw [hlap]
      norm_num
      field_simp [hne]
      ring
  · have hfun : extBarrier N q R₀ =
        fun x => (R₀ ^ 2) ^ ((2 - (N : ℝ)) / 2) - (‖x - q‖ ^ 2) ^ ((2 - (N : ℝ)) / 2) := by
      funext x; simp [extBarrier, hN2]
    rw [hfun]
    let α : ℝ := (2 - (N : ℝ)) / 2
    let φ : ℝ → ℝ := fun s => (R₀ ^ 2) ^ α - s ^ α
    have hφ_cd : ∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 φ s := fun s hs =>
      contDiffAt_const.sub (Real.contDiffAt_rpow_const (p := α) (Or.inl hs.ne'))
    have hφ_d1 : ∀ s : ℝ, 0 < s → deriv φ s = -α * s ^ (α - 1) := fun s hs => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ α) (α * s ^ (α - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs.ne')
      have h2 : HasDerivAt φ (0 - α * s ^ (α - 1)) s := (hasDerivAt_const s _).sub h1
      rw [h2.deriv]; ring
    have hφ_d2 : ∀ s : ℝ, 0 < s → deriv (deriv φ) s = -α * (α - 1) * s ^ (α - 2) := fun s hs => by
      have hev : deriv φ =ᶠ[𝓝 s] fun t => -α * t ^ (α - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
        exact hφ_d1 t ht
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => -α * t ^ (α - 1)) (-α * ((α - 1) * s ^ ((α - 1) - 1))) s :=
        (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hs.ne')).const_mul (-α)
      rw [h1.deriv]
      have hexp : (α - 1) - 1 = α - 2 := by ring
      rw [hexp]; ring
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · change ContDiffWithinAt ℝ 2 (fun y => φ (‖y - q‖ ^ 2)) {x | x ≠ q} x
      exact ((hφ_cd _ (hsq_pos x hx)).comp x hsq_cd.contDiffAt).contDiffWithinAt
    · have hs := hsq_pos x hx
      have hlap := laplacian_comp_norm_sq (φ := φ) (c := q) (x := x) (hφ_cd _ hs)
      rw [hφ_d1 _ hs, hφ_d2 _ hs] at hlap
      change laplacian (fun y => φ (‖y - q‖ ^ 2)) x = 0
      rw [hlap]
      have hpow : (‖x - q‖ ^ 2) * (‖x - q‖ ^ 2) ^ (α - 2) = (‖x - q‖ ^ 2) ^ (α - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (‖x - q‖ ^ 2)]
        rw [← Real.rpow_add hs]
        congr 1; ring
      have hrew : 4 * ‖x - q‖ ^ 2 * (-α * (α - 1) * (‖x - q‖ ^ 2) ^ (α - 2)) =
          4 * (-α * (α - 1)) * (‖x - q‖ ^ 2 * (‖x - q‖ ^ 2) ^ (α - 2)) := by ring
      rw [hrew, hpow]
      dsimp only [α]
      ring

private lemma extBarrier_hasMVPOn {N : ℕ} (hN : 2 ≤ N) (q : E N) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    HasMVPOn {x : E N | x ≠ q} (extBarrier N q R₀) :=
  let h := extBarrier_contDiffOn_and_laplacian hN q hR₀
  mean_value_of_laplacian_eq_zero hN isOpen_ne h.1 h.2

private lemma extBarrier_eq_zero {N : ℕ} (q : E N) {R₀ : ℝ} (hR₀ : 0 < R₀) {p : E N}
    (hp : dist p q = R₀) : extBarrier N q R₀ p = 0 := by
  have hnorm : ‖p - q‖ = R₀ := by simpa [dist_eq_norm] using hp
  unfold extBarrier
  split_ifs
  · rw [hnorm, div_self (sq_pos_of_pos hR₀).ne', Real.log_one]
  · rw [hnorm, sub_self]

private lemma extBarrier_nonneg {N : ℕ} (hN : 2 ≤ N) (q : E N) {R₀ : ℝ} (hR₀ : 0 < R₀) {x : E N}
    (hx : R₀ ≤ dist x q) : 0 ≤ extBarrier N q R₀ x := by
  have hnorm : R₀ ≤ ‖x - q‖ := by simpa [dist_eq_norm] using hx
  have hsq : R₀ ^ 2 ≤ ‖x - q‖ ^ 2 := pow_le_pow_left₀ hR₀.le hnorm 2
  unfold extBarrier
  split_ifs with hN2
  · exact Real.log_nonneg ((one_le_div (sq_pos_of_pos hR₀)).mpr hsq)
  · have hα_neg : (2 - (N : ℝ)) / 2 < 0 := by
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      linarith
    have hle : (‖x - q‖ ^ 2) ^ ((2 - (N : ℝ)) / 2) ≤ (R₀ ^ 2) ^ ((2 - (N : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hR₀) hsq hα_neg.le
    linarith

private lemma extBarrier_pos {N : ℕ} (hN : 2 ≤ N) (q : E N) {R₀ : ℝ} (hR₀ : 0 < R₀) {x : E N}
    (hx : R₀ < dist x q) : 0 < extBarrier N q R₀ x := by
  have hnorm : R₀ < ‖x - q‖ := by simpa [dist_eq_norm] using hx
  have hsq : R₀ ^ 2 < ‖x - q‖ ^ 2 := by nlinarith
  unfold extBarrier
  split_ifs with hN2
  · exact Real.log_pos ((one_lt_div (sq_pos_of_pos hR₀)).mpr hsq)
  · have hα_neg : (2 - (N : ℝ)) / 2 < 0 := by
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      linarith
    have hlt : (‖x - q‖ ^ 2) ^ ((2 - (N : ℝ)) / 2) < (R₀ ^ 2) ^ ((2 - (N : ℝ)) / 2) :=
      Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hR₀) hsq hα_neg
    linarith

/-- Uniform linear upper bound for `extBarrier N q R₀ x` in terms of `dist x p` (when `dist p q = R₀`
and `R₀ ≤ dist x q`). Constant depends only on `N` and `R₀`! -/
private lemma extBarrier_le_linear {N : ℕ} (hN : 2 ≤ N) (q : E N) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {p x : E N} (hp : dist p q = R₀) (hx : R₀ ≤ dist x q) :
    extBarrier N q R₀ x ≤
      (if N = 2 then 2 / R₀ else ((N : ℝ) - 2) * R₀ ^ (1 - (N : ℝ))) * dist x p := by
  have hnp : ‖p - q‖ = R₀ := by simpa [dist_eq_norm] using hp
  have hnx : R₀ ≤ ‖x - q‖ := by simpa [dist_eq_norm] using hx
  have hdiff : ‖x - q‖ - R₀ ≤ dist x p := by
    rw [← hnp, dist_eq_norm]
    have h1 := norm_add_le (x - p) (p - q)
    rw [sub_add_sub_cancel] at h1
    linarith
  have hnx_pos : 0 < ‖x - q‖ := lt_of_lt_of_le hR₀ hnx
  unfold extBarrier
  split_ifs with hN2
  · have hlog_eq : Real.log (‖x - q‖ ^ 2 / R₀ ^ 2) = 2 * Real.log (‖x - q‖ / R₀) := by
      rw [← div_pow, Real.log_pow]; ring
    rw [hlog_eq]
    have hlog_le : Real.log (‖x - q‖ / R₀) ≤ ‖x - q‖ / R₀ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnx_pos hR₀)
    have hsub : ‖x - q‖ / R₀ - 1 = (‖x - q‖ - R₀) / R₀ := by field_simp [hR₀.ne']
    rw [hsub] at hlog_le
    have h2 : 2 * ((‖x - q‖ - R₀) / R₀) ≤ (2 / R₀) * dist x p := by
      rw [show 2 * ((‖x - q‖ - R₀) / R₀) = (2 / R₀) * (‖x - q‖ - R₀) by ring]
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    linarith
  · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hpow_eq : ∀ r : ℝ, 0 < r → (r ^ 2) ^ ((2 - (N : ℝ)) / 2) = r ^ (2 - (N : ℝ)) := fun r hr => by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 1; ring
    rw [hpow_eq R₀ hR₀, hpow_eq ‖x - q‖ hnx_pos]
    rcases eq_or_lt_of_le hnx with hEq | hLt
    · rw [← hEq, sub_self]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hR₀.le _)) dist_nonneg
    · let g : ℝ → ℝ := fun r => r ^ (2 - (N : ℝ))
      have hg_der : ∀ r ∈ Set.Icc R₀ ‖x - q‖,
          HasDerivAt g ((2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) r := fun r hr => by
        have hr_pos : 0 < r := lt_of_lt_of_le hR₀ hr.1
        have h1 := Real.hasDerivAt_rpow_const (p := 2 - (N : ℝ)) (Or.inl hr_pos.ne')
        have hexp : (2 - (N : ℝ)) - 1 = 1 - (N : ℝ) := by ring
        rwa [hexp] at h1
      obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun r => (2 - (N : ℝ)) * r ^ (1 - (N : ℝ))) hLt
        (fun r hr => (hg_der r hr).continuousAt.continuousWithinAt)
        (fun r hr => hg_der r ⟨hr.1.le, hr.2.le⟩)
      have hsub_pos : 0 < ‖x - q‖ - R₀ := sub_pos.mpr hLt
      have hval : g ‖x - q‖ - g R₀ = (2 - (N : ℝ)) * c ^ (1 - (N : ℝ)) * (‖x - q‖ - R₀) :=
        (div_eq_iff hsub_pos.ne').mp hc_eq.symm
      have hc_pow_le : c ^ (1 - (N : ℝ)) ≤ R₀ ^ (1 - (N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hR₀ hc.1.le (by linarith)
      dsimp only [g] at hval
      have h1 : R₀ ^ (2 - (N : ℝ)) - ‖x - q‖ ^ (2 - (N : ℝ)) =
          ((N : ℝ) - 2) * c ^ (1 - (N : ℝ)) * (‖x - q‖ - R₀) := by linarith
      rw [h1]
      calc ((N : ℝ) - 2) * c ^ (1 - (N : ℝ)) * (‖x - q‖ - R₀)
          ≤ ((N : ℝ) - 2) * R₀ ^ (1 - (N : ℝ)) * (‖x - q‖ - R₀) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hc_pow_le (by linarith)) hsub_pos.le
        _ ≤ ((N : ℝ) - 2) * R₀ ^ (1 - (N : ℝ)) * dist x p :=
            mul_le_mul_of_nonneg_left hdiff
              (mul_nonneg (by linarith) (Real.rpow_nonneg hR₀.le _))

/-- Shrinking an exterior ball `ball q R₀ ⊆ Ωᶜ` tangent at `p` to half radius `R₀ / 2` yields an
exterior ball tangent to `closure Ω` at `p` and ONLY at `p` (via the parallelogram law). -/
private lemma half_exterior_ball_strict {N : ℕ} {Ω : Set (E N)} {p q : E N} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hpq : dist p q = R₀) (hball : ball q R₀ ⊆ Ωᶜ) :
    let q' : E N := (2 : ℝ)⁻¹ • (p + q)
    dist p q' = R₀ / 2 ∧
    (∀ x ∈ closure Ω, R₀ / 2 ≤ dist x q') ∧
    (∀ x ∈ closure Ω, x ≠ p → R₀ / 2 < dist x q') := by
  intro q'
  have hpq_norm : ‖p - q‖ = R₀ := by simpa [dist_eq_norm] using hpq
  have hpq' : p - q' = (2 : ℝ)⁻¹ • (p - q) := by
    dsimp only [q']; module
  have hq'q : q' - q = (2 : ℝ)⁻¹ • (p - q) := by
    dsimp only [q']; module
  have hdpq' : dist p q' = R₀ / 2 := by
    rw [dist_eq_norm, hpq', norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      hpq_norm]
    ring
  have hdisj_cl : ∀ x ∈ closure Ω, R₀ ≤ ‖x - q‖ := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hxball : x ∈ ball q R₀ := by simpa [mem_ball, dist_eq_norm] using hlt
    have hdisj : Disjoint Ω (ball q R₀) := Set.disjoint_left.mpr fun y hy hby => hball hby hy
    have : x ∉ closure Ω := by
      rw [mem_closure_iff_nhds]
      push Not
      exact ⟨ball q R₀, isOpen_ball.mem_nhds hxball, by
        rw [Set.inter_comm]
        exact hdisj.inter_eq⟩
    exact this hx
  have hstrict : ∀ x ∈ closure Ω, x ≠ p → R₀ / 2 < dist x q' := by
    intro x hx hne
    rw [dist_eq_norm]
    by_contra hle
    push Not at hle
    let u : E N := x - q'
    let v : E N := p - q'
    have huv_add : u + v = x - q := by
      dsimp only [u, v]
      rw [hpq', ← hq'q]
      abel
    have huv_sub : u - v = x - p := by dsimp only [u, v]; abel
    have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real u v, norm_sub_sq_real u v]; ring
    have hv_norm : ‖v‖ = R₀ / 2 := by simpa [v, dist_eq_norm] using hdpq'
    have hu_sq : ‖u‖ ^ 2 ≤ (R₀ / 2) ^ 2 := by nlinarith [norm_nonneg u]
    have hsub_pos : 0 < ‖u - v‖ ^ 2 := by
      rw [huv_sub]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hxq_ge : R₀ ^ 2 ≤ ‖x - q‖ ^ 2 := by nlinarith [hdisj_cl x hx]
    rw [huv_add, hv_norm] at hpara
    nlinarith
  refine ⟨hdpq', fun x hx => ?_, hstrict⟩
  by_cases hxp : x = p
  · rw [hxp, hdpq']
  · exact (hstrict x hx hxp).le

/-- Perron family of continuous subharmonic minorants of `φ` on `closure Ω`. -/
private def PerronFamily {N : ℕ} (Ω : Set (E N)) (φ : E N → ℝ) : Set (E N → ℝ) :=
  {v : E N → ℝ | ContinuousOn v (closure Ω) ∧ IsSubharmonicOn Ω v ∧ ∀ p ∈ frontier Ω, v p ≤ φ p}

/-- Perron solution `u_φ(x) = sup {v(x) | v ∈ PerronFamily Ω φ}`. -/
private noncomputable def perronSol {N : ℕ} (Ω : Set (E N)) (φ : E N → ℝ) (x : E N) : ℝ :=
  sSup {y : ℝ | ∃ v ∈ PerronFamily Ω φ, v x = y}

private lemma perronFamily_bounds {N : ℕ} [NeZero N] {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {φ : E N → ℝ}
    {M : ℝ} (hφ_bdd : ∀ p ∈ frontier Ω, |φ p| ≤ M) :
    (fun _ : E N => -M) ∈ PerronFamily Ω φ ∧
    (∀ v ∈ PerronFamily Ω φ, ∀ x ∈ closure Ω, v x ≤ M) ∧
    (∀ x ∈ closure Ω, -M ≤ perronSol Ω φ x ∧ perronSol Ω φ x ≤ M) ∧
    (∀ v ∈ PerronFamily Ω φ, ∀ x ∈ closure Ω, v x ≤ perronSol Ω φ x) := by
  have hconst : (fun _ : E N => -M) ∈ PerronFamily Ω φ :=
    ⟨continuousOn_const, (HasMVPOn.const Ω (-M)).isSubharmonicOn,
      fun p hp => by linarith [(abs_le.mp (hφ_bdd p hp)).1]⟩
  have hupper : ∀ v ∈ PerronFamily Ω φ, ∀ x ∈ closure Ω, v x ≤ M := fun v hv x hx =>
    max_principle_bounded hΩ_open hΩ_bdd hv.1 hv.2.1
      (fun p hp => (hv.2.2 p hp).trans (abs_le.mp (hφ_bdd p hp)).2) x hx
  have hle_perron : ∀ v ∈ PerronFamily Ω φ, ∀ x ∈ closure Ω, v x ≤ perronSol Ω φ x := by
    intro v hv x hx
    exact le_csSup ⟨M, fun y ⟨w, hw, hwy⟩ => hwy ▸ hupper w hw x hx⟩ ⟨v, hv, rfl⟩
  refine ⟨hconst, hupper, fun x hx => ⟨hle_perron _ hconst x hx, ?_⟩, hle_perron⟩
  exact csSup_le ⟨-M, _, hconst, rfl⟩ fun y ⟨w, hw, hwy⟩ => hwy ▸ hupper w hw x hx

private lemma perronFamily_max {N : ℕ} [NeZero N] {Ω : Set (E N)} {φ : E N → ℝ}
    {u v : E N → ℝ} (hu : u ∈ PerronFamily Ω φ) (hv : v ∈ PerronFamily Ω φ) :
    (fun x => max (u x) (v x)) ∈ PerronFamily Ω φ := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  refine ⟨ContinuousOn.sup hu.1 hv.1, ⟨ContinuousOn.sup hu.2.1.1 hv.2.1.1, fun c hc => ?_⟩,
    fun p hp => max_le (hu.2.2 p hp) (hv.2.2 p hp)⟩
  obtain ⟨r₁, hr₁, havg₁⟩ := hu.2.1.2 c hc
  obtain ⟨r₂, hr₂, havg₂⟩ := hv.2.1.2 c hc
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr hlt hcb => ?_⟩
  have hcu : Continuous (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) :=
    hu.2.1.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun w =>
      hcb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2, mul_one])
  have hcv : Continuous (fun w : sphere (0 : E N) 1 => v (c + r • w.1)) :=
    hv.2.1.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun w =>
      hcb (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mem_sphere_zero_iff_norm.mp w.2, mul_one])
  have hiu : Integrable (fun w : sphere (0 : E N) 1 => u (c + r • w.1)) (sphereProb N) :=
    hcu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiv : Integrable (fun w : sphere (0 : E N) 1 => v (c + r • w.1)) (sphereProb N) :=
    hcv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have himax : Integrable (fun w : sphere (0 : E N) 1 => max (u (c + r • w.1)) (v (c + r • w.1))) (sphereProb N) :=
    (hcu.max hcv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine max_le ?_ ?_
  · exact (havg₁ r hr (lt_of_lt_of_le hlt (min_le_left _ _)) hcb).trans
      (MeasureTheory.integral_mono hiu himax fun w => le_max_left _ _)
  · exact (havg₂ r hr (lt_of_lt_of_le hlt (min_le_right _ _)) hcb).trans
      (MeasureTheory.integral_mono hiv himax fun w => le_max_right _ _)

/-- Poisson replacement inside `ball c R` (`closedBall c R ⊆ Ω`) preserves `PerronFamily Ω φ`
and dominates the input function everywhere. -/
private lemma perronFamily_poissonReplace {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) {φ : E N → ℝ} {c : E N} {R : ℝ} (hR : 0 < R)
    (hcb : closedBall c R ⊆ Ω) {v : E N → ℝ} (hv : v ∈ PerronFamily Ω φ) :
    poissonIntegral N c R v ∈ PerronFamily Ω φ ∧
    (∀ x, v x ≤ poissonIntegral N c R v x) := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  let w : E N → ℝ := poissonIntegral N c R v
  have hv_cb : ContinuousOn v (closedBall c R) := hv.1.mono (hcb.trans subset_closure)
  have hw_cb : ContinuousOn w (closedBall c R) :=
    poissonIntegral_continuousOn_closedBall hN hR (hv_cb.mono sphere_subset_closedBall)
  have hf_cont : Continuous (fun s : sphere (0 : E N) 1 => v (c + R • s.1)) :=
    hv_cb.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul R)) fun s => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, mem_sphere_zero_iff_norm.mp s.2, mul_one]
  obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
  have hw_reg := poissonIntegral_regularity hN hR (le_max_right M0 0) hf_cont.aestronglyMeasurable
    (fun s => by simpa [Real.norm_eq_abs] using (hM0 s (Set.mem_univ s)).trans (le_max_left M0 0))
  have hw_mvp : HasMVPOn (ball c R) w := hw_reg.2.2.1
  have hv_le_w : ∀ x, v x ≤ w x := by
    intro x
    by_cases hx : x ∈ ball c R
    · have hsub_b : IsSubharmonicOn (ball c R) v :=
        ⟨hv.2.1.1.mono (ball_subset_closedBall.trans hcb), fun y hy => by
          obtain ⟨r₀, hr₀, havg⟩ := hv.2.1.2 y (hcb (ball_subset_closedBall hy))
          exact ⟨r₀, hr₀, fun r hr hlt hsub => havg r hr hlt (hsub.trans (ball_subset_closedBall.trans hcb))⟩⟩
      have hcl_b : closure (ball c R) = closedBall c R := closure_ball c hR.ne'
      have hfr_b : frontier (ball c R) = sphere c R := frontier_ball c hR.ne'
      exact le_of_hasMVPOn_le_frontier isOpen_ball isBounded_ball
        (by rw [hcl_b]; exact hv_cb) (by rw [hcl_b]; exact hw_cb) hsub_b hw_mvp
        (fun p hp => by
          rw [hfr_b] at hp
          have hnot : p ∉ ball c R := by rw [mem_ball, mem_sphere.mp hp]; exact lt_irrefl R
          rw [show w p = v p from poissonIntegral_of_notMem_ball hnot])
        x (by rw [hcl_b]; exact ball_subset_closedBall hx)
    · rw [show w x = v x from poissonIntegral_of_notMem_ball hx]
  have hw_cont : ContinuousOn w (closure Ω) := by
    have hunion : closure Ω = closedBall c R ∪ (closure Ω \ ball c R) := by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ closedBall c R
        · exact Or.inl h
        · exact Or.inr ⟨hx, fun hb => h (ball_subset_closedBall hb)⟩
      · rintro (h | h)
        · exact subset_closure (hcb h)
        · exact h.1
    rw [hunion]
    have hw_out : ContinuousOn w (closure Ω \ ball c R) :=
      (hv.1.mono Set.sdiff_subset).congr fun x hx => poissonIntegral_of_notMem_ball hx.2
    exact continuousOn_union_of_isClosed isClosed_closedBall
      (isClosed_closure.sdiff isOpen_ball) hw_cb hw_out
  have hw_sub : IsSubharmonicOn Ω w := by
    refine ⟨hw_cont.mono subset_closure, fun x hx => ?_⟩
    by_cases hxb : x ∈ ball c R
    · refine ⟨R - dist x c, sub_pos.mpr (mem_ball.mp hxb), fun r hr hlt _ => ?_⟩
      have hsub_b : closedBall x r ⊆ ball c R := fun y hy => by
        rw [mem_ball]; rw [mem_closedBall] at hy
        linarith [dist_triangle y x c]
      exact (hw_mvp.2 x hxb r hr hsub_b).le
    · obtain ⟨r₀, hr₀, havg⟩ := hv.2.1.2 x hx
      refine ⟨r₀, hr₀, fun r hr hlt hsub => ?_⟩
      rw [show w x = v x from poissonIntegral_of_notMem_ball hxb]
      have hcv : Continuous (fun s : sphere (0 : E N) 1 => v (x + r • s.1)) :=
        hv.2.1.1.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r)) fun s =>
          hsub (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hr, mem_sphere_zero_iff_norm.mp s.2, mul_one])
      have hcw : Continuous (fun s : sphere (0 : E N) 1 => w (x + r • s.1)) :=
        (hw_cont.mono subset_closure).comp_continuous
          (continuous_const.add (continuous_subtype_val.const_smul r)) fun s =>
          hsub (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hr, mem_sphere_zero_iff_norm.mp s.2, mul_one])
      exact (havg r hr hlt hsub).trans
        (MeasureTheory.integral_mono
          (hcv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hcw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun s => hv_le_w _)
  have hw_fr : ∀ p ∈ frontier Ω, w p ≤ φ p := by
    intro p hp
    have hnot : p ∉ ball c R := fun hb => by
      have hpΩ : p ∈ Ω := hcb (ball_subset_closedBall hb)
      rw [frontier, hΩ_open.interior_eq] at hp
      exact hp.2 hpΩ
    rw [show w p = v p from poissonIntegral_of_notMem_ball hnot]
    exact hv.2.2 p hp
  exact ⟨⟨hw_cont, hw_sub, hw_fr⟩, hv_le_w⟩

/-- Monotone bounded sequence of Poisson-replaced functions converges on `ball c R` to a `C^2`
harmonic function given by `unitPoisson` of its boundary limit. -/
private lemma monotone_poisson_limit_regularity {N : ℕ} (hN : 2 ≤ N) {c : E N} {R : ℝ}
    (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) {V : ℕ → E N → ℝ}
    (hV_cont : ∀ n, ContinuousOn (V n) (closedBall c R))
    (hV_mono : ∀ n x, V n x ≤ V (n + 1) x)
    (hV_bdd : ∀ n, ∀ x ∈ closedBall c R, |V n x| ≤ M)
    (hV_pois : ∀ n, ∀ x ∈ ball c R,
      V n x = unitPoisson N (fun w => V n (c + R • w.1)) (R⁻¹ • (x - c))) :
    let Vlim : E N → ℝ := fun x => ⨆ n, V n x
    (∀ x ∈ closedBall c R, Filter.Tendsto (fun n => V n x) Filter.atTop (𝓝 (Vlim x))) ∧
    ContDiffOn ℝ 2 Vlim (ball c R) ∧
    (∀ x ∈ ball c R, laplacian Vlim x = 0) := by
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  intro Vlim
  have hmono_x : ∀ x, Monotone (fun n => V n x) := fun x => monotone_nat_of_le_succ (fun n => hV_mono n x)
  have hbdd_x : ∀ x ∈ closedBall c R, BddAbove (Set.range (fun n => V n x)) := fun x hx =>
    ⟨M, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hV_bdd n x hx)).2⟩
  have htend : ∀ x ∈ closedBall c R, Filter.Tendsto (fun n => V n x) Filter.atTop (𝓝 (Vlim x)) :=
    fun x hx => tendsto_atTop_ciSup (hmono_x x) (hbdd_x x hx)
  have hmem_cb : ∀ w : sphere (0 : E N) 1, c + R • w.1 ∈ closedBall c R := fun w => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
  have hf_meas : AEStronglyMeasurable (fun w : sphere (0 : E N) 1 => Vlim (c + R • w.1)) (sphereProb N) := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun n => ?_)
      (Filter.Eventually.of_forall fun w => htend _ (hmem_cb w))
    exact ((hV_cont n).comp_continuous (continuous_const.add (continuous_subtype_val.const_smul R))
      hmem_cb).aestronglyMeasurable
  have hf_bdd : ∀ w : sphere (0 : E N) 1, |Vlim (c + R • w.1)| ≤ M := fun w => by
    have h1 := htend (c + R • w.1) (hmem_cb w)
    have hlo : -M ≤ Vlim (c + R • w.1) :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds h1 fun n => (abs_le.mp (hV_bdd n _ (hmem_cb w))).1
    have hhi : Vlim (c + R • w.1) ≤ M :=
      le_of_tendsto_of_tendsto' h1 tendsto_const_nhds fun n => (abs_le.mp (hV_bdd n _ (hmem_cb w))).2
    exact abs_le.mpr ⟨hlo, hhi⟩
  have heq_ball : ∀ x ∈ ball c R, Vlim x = poissonIntegral N c R Vlim x := by
    intro x hx
    rw [poissonIntegral_eq_unitPoisson hx]
    let ξ : E N := R⁻¹ • (x - c)
    have hξ : ‖ξ‖ < 1 := by
      have hlt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
      simp only [ξ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      rwa [inv_mul_lt_iff₀ hR, mul_one]
    have hK_cont : Continuous (fun w : sphere (0 : E N) 1 => poissonKernel N ξ w) := by
      have hne : ∀ w : sphere (0 : E N) 1, ‖ξ - w.1‖ ^ 2 ≠ 0 := fun w => by
        refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq => ?_))
        have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
        rw [← heq] at h1; linarith
      unfold poissonKernel
      refine continuous_const.mul ?_
      refine Continuous.rpow_const ?_ (fun w => Or.inl (hne w))
      exact (continuous_const.sub continuous_subtype_val).norm.pow 2
    have hK_bound_int : Integrable (fun w : sphere (0 : E N) 1 => ‖poissonKernel N ξ w‖ * M) (sphereProb N) :=
      (hK_cont.norm.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlim_int : Filter.Tendsto (fun n => unitPoisson N (fun w => V n (c + R • w.1)) ξ)
        Filter.atTop (𝓝 (unitPoisson N (fun w => Vlim (c + R • w.1)) ξ)) := by
      unfold unitPoisson
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun w => ‖poissonKernel N ξ w‖ * M)
        (fun n => (hK_cont.mul ((hV_cont n).comp_continuous
          (continuous_const.add (continuous_subtype_val.const_smul R)) hmem_cb)).aestronglyMeasurable)
        hK_bound_int
        (fun n => Filter.Eventually.of_forall fun w => by
          rw [norm_mul, Real.norm_eq_abs (V n _)]
          exact mul_le_mul_of_nonneg_left (hV_bdd n _ (hmem_cb w)) (norm_nonneg _))
        (Filter.Eventually.of_forall fun w =>
          tendsto_const_nhds.mul (htend _ (hmem_cb w)))
    have hlim_V : Filter.Tendsto (fun n => unitPoisson N (fun w => V n (c + R • w.1)) ξ)
        Filter.atTop (𝓝 (Vlim x)) := by
      have hfn : (fun n => unitPoisson N (fun w => V n (c + R • w.1)) ξ) = fun n => V n x := by
        funext n; exact (hV_pois n x hx).symm
      rw [hfn]
      exact htend x (ball_subset_closedBall hx)
    exact tendsto_nhds_unique hlim_V hlim_int
  have hreg := poissonIntegral_regularity hN hR hM hf_meas hf_bdd
  refine ⟨htend, hreg.1.congr heq_ball, fun x hx => ?_⟩
  have hev : Vlim =ᶠ[𝓝 x] poissonIntegral N c R Vlim := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact heq_ball y hy
  have hp2 : ∀ i : Fin N, pderiv i (pderiv i Vlim) x =
      pderiv i (pderiv i (poissonIntegral N c R Vlim)) x := fun i => by
    have hp1 : pderiv i Vlim =ᶠ[𝓝 x] pderiv i (poissonIntegral N c R Vlim) := by
      obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := _root_.mem_nhds_iff.mp hev
      filter_upwards [hU_open.mem_nhds hU_mem] with y hy
      unfold pderiv
      have hline : Continuous (fun t : ℝ => y + t • stdBasis i) := by fun_prop
      have h0 : y + (0 : ℝ) • stdBasis i = y := by simp
      apply Filter.EventuallyEq.deriv_eq
      exact hline.continuousAt.eventually (h0.symm ▸ Filter.eventually_of_mem (hU_open.mem_nhds hy) hU_sub)
    change deriv (fun t : ℝ => pderiv i Vlim (x + t • stdBasis i)) 0 =
      deriv (fun t : ℝ => pderiv i (poissonIntegral N c R Vlim) (x + t • stdBasis i)) 0
    have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
    have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
    apply Filter.EventuallyEq.deriv_eq
    exact hline.continuousAt.eventually (h0.symm ▸ hp1)
  simp only [laplacian, hp2]
  exact hreg.2.1 x hx

/-- Monotone Poisson-replaced sequence for the Perron harmonicity argument. -/
private noncomputable def perronIter {N : ℕ} (c : E N) (R M : ℝ)
    (v_seq : ℕ × ℕ → E N → ℝ) : ℕ → E N → ℝ
  | 0 => fun _ => -M
  | n + 1 => poissonIntegral N c R (fun x => max (perronIter c R M v_seq n x) (v_seq (Nat.unpair n) x))

/-- On every ball `closedBall c R ⊆ Ω`, the Perron solution `perronSol Ω φ` is `C^2` and harmonic
(proved via dense enumeration + monotone Poisson-replaced sequence + DCT, without Harnack). -/
private lemma perronSol_contDiffOn_and_laplacian_on_ball {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {φ : E N → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ p ∈ frontier Ω, |φ p| ≤ M)
    {c : E N} {R : ℝ} (hR : 0 < R) (hcb : closedBall c R ⊆ Ω) :
    ContDiffOn ℝ 2 (perronSol Ω φ) (ball c R) ∧
    ∀ x ∈ ball c R, laplacian (perronSol Ω φ) x = 0 := by
  classical
  have _ : NeZero N := ⟨by omega⟩
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  obtain ⟨hconst_mem, hupper, hperron_bdd, hle_perron⟩ :=
    perronFamily_bounds hΩ_open hΩ_bdd hφ_bdd
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (ball c R)
  have hD_ne : D.Nonempty := hD_dense.nonempty_iff.mpr ⟨⟨c, mem_ball_self hR⟩⟩
  obtain ⟨q_sub, hq_surj⟩ := hD_count.exists_eq_range hD_ne
  let q : ℕ → E N := fun k => (q_sub k).1
  have hq_mem : ∀ k, q k ∈ ball c R := fun k => (q_sub k).2
  have hq_dense : ∀ x ∈ ball c R, ∀ δ > 0, ∃ k, dist (q k) x < δ := by
    intro x hx δ hδ
    have hx_cl : (⟨x, hx⟩ : ball c R) ∈ closure D := by rw [hD_dense.closure_eq]; trivial
    rw [Metric.mem_closure_iff] at hx_cl
    obtain ⟨y, hyD, hyd⟩ := hx_cl δ hδ
    rw [hq_surj] at hyD
    obtain ⟨k, rfl⟩ := hyD
    exact ⟨k, by simpa [Subtype.dist_eq, dist_comm, q] using hyd⟩
  have hex_v : ∀ p : ℕ × ℕ, ∃ v ∈ PerronFamily Ω φ,
      perronSol Ω φ (q p.1) - 1 / ((p.2 : ℝ) + 1) < v (q p.1) := by
    intro ⟨k, m⟩
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hne : {y : ℝ | ∃ v ∈ PerronFamily Ω φ, v (q k) = y}.Nonempty :=
      ⟨-M, _, hconst_mem, rfl⟩
    obtain ⟨y, ⟨v, hv, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne
      (by linarith : perronSol Ω φ (q k) - 1 / ((m : ℝ) + 1) < perronSol Ω φ (q k))
    exact ⟨v, hv, hgt⟩
  choose v_seq hv_mem hv_gt using hex_v
  let V : ℕ → E N → ℝ := perronIter c R M v_seq
  have hV_mem : ∀ n, V n ∈ PerronFamily Ω φ := by
    intro n
    induction n with
    | zero => exact hconst_mem
    | succ n ih =>
      exact (perronFamily_poissonReplace hN hΩ_open hR hcb
        (perronFamily_max ih (hv_mem (Nat.unpair n)))).1
  have hV_mono : ∀ n x, V n x ≤ V (n + 1) x := by
    intro n x
    have h1 := (perronFamily_poissonReplace hN hΩ_open hR hcb
      (perronFamily_max (hV_mem n) (hv_mem (Nat.unpair n)))).2 x
    exact (le_max_left (V n x) _).trans h1
  have hV_ge_v : ∀ n x, v_seq (Nat.unpair n) x ≤ V (n + 1) x := by
    intro n x
    have h1 := (perronFamily_poissonReplace hN hΩ_open hR hcb
      (perronFamily_max (hV_mem n) (hv_mem (Nat.unpair n)))).2 x
    exact (le_max_right (V n x) _).trans h1
  have hV_bdd : ∀ n, ∀ x ∈ closedBall c R, |V n x| ≤ M := fun n x hx => by
    have hlo : -M ≤ V n x := by
      have h0 : V 0 x = -M := rfl
      rw [← h0]
      exact monotone_nat_of_le_succ (fun k => hV_mono k x) (Nat.zero_le n)
    have hhi : V n x ≤ M := hupper (V n) (hV_mem n) x (subset_closure (hcb hx))
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hV_pois : ∀ n, ∀ x ∈ ball c R,
      V n x = unitPoisson N (fun w => V n (c + R • w.1)) (R⁻¹ • (x - c)) := by
    intro n x hx
    cases n with
    | zero =>
      have hξ : R⁻¹ • (x - c) ∈ ball (0 : E N) 1 := by
        rw [mem_ball_zero_iff]
        have hlt : ‖x - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        rwa [inv_mul_lt_iff₀ hR, mul_one]
      have h1 : unitPoisson N (fun _ => (-M : ℝ)) (R⁻¹ • (x - c)) = -M := by
        unfold unitPoisson
        simp_rw [mul_comm (poissonKernel N _ _) (-M)]
        rw [MeasureTheory.integral_const_mul, integral_sphereProb_poissonKernel hN hξ, mul_one]
      exact h1.symm
    | succ n =>
      let g := fun y => max (V n y) (v_seq (Nat.unpair n) y)
      change poissonIntegral N c R g x =
        unitPoisson N (fun w => poissonIntegral N c R g (c + R • w.1)) (R⁻¹ • (x - c))
      rw [poissonIntegral_eq_unitPoisson hx]
      congr 1
      funext w
      have hnot : c + R • w.1 ∉ ball c R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
        exact lt_irrefl R
      exact (poissonIntegral_of_notMem_ball (g := g) hnot).symm
  let Vlim : E N → ℝ := fun x => ⨆ n, V n x
  obtain ⟨hV_tend, hVlim_cd, hVlim_lap⟩ :=
    monotone_poisson_limit_regularity hN hR hM
      (fun n => (hV_mem n).1.mono (hcb.trans subset_closure)) hV_mono hV_bdd hV_pois
  have hVlim_le : ∀ x ∈ closedBall c R, Vlim x ≤ perronSol Ω φ x := fun x hx =>
    le_of_tendsto_of_tendsto' (hV_tend x hx) tendsto_const_nhds
      (fun n => hle_perron (V n) (hV_mem n) x (subset_closure (hcb hx)))
  have hVlim_eq_q : ∀ k, Vlim (q k) = perronSol Ω φ (q k) := fun k => by
    refine le_antisymm (hVlim_le (q k) (ball_subset_closedBall (hq_mem k))) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    let idx := Nat.pair k m
    have hunp : Nat.unpair idx = (k, m) := Nat.unpair_pair k m
    have h1 : perronSol Ω φ (q k) - 1 / ((m : ℝ) + 1) < v_seq (Nat.unpair idx) (q k) := by
      rw [hunp]; exact hv_gt (k, m)
    have h2 : v_seq (Nat.unpair idx) (q k) ≤ V (idx + 1) (q k) := hV_ge_v idx (q k)
    have h3 : V (idx + 1) (q k) ≤ Vlim (q k) :=
      le_ciSup ⟨M, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hV_bdd n _ (ball_subset_closedBall (hq_mem k)))).2⟩
        (idx + 1)
    linarith
  have hVlim_eq_all : ∀ x ∈ ball c R, perronSol Ω φ x = Vlim x := by
    intro x hx
    refine le_antisymm ?_ (hVlim_le x (ball_subset_closedBall hx))
    refine csSup_le ⟨-M, _, hconst_mem, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    let W : ℕ → E N → ℝ := fun n => poissonIntegral N c R (fun y => max (V n y) (u y))
    have hW_mem : ∀ n, W n ∈ PerronFamily Ω φ := fun n =>
      (perronFamily_poissonReplace hN hΩ_open hR hcb (perronFamily_max (hV_mem n) hu)).1
    have hW_mono : ∀ n y, W n y ≤ W (n + 1) y := fun n y => by
      by_cases hy : y ∈ ball c R
      · dsimp only [W]
        rw [poissonIntegral_eq_unitPoisson hy, poissonIntegral_eq_unitPoisson hy]
        unfold unitPoisson
        let ξ := R⁻¹ • (y - c)
        have hξ : ‖ξ‖ < 1 := by
          have hlt : ‖y - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
          simp only [ξ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
          rwa [inv_mul_lt_iff₀ hR, mul_one]
        have hK_nn : ∀ w : sphere (0 : E N) 1, 0 ≤ poissonKernel N ξ w := fun w => by
          unfold poissonKernel
          refine mul_nonneg (by nlinarith [norm_nonneg ξ]) (Real.rpow_nonneg (sq_nonneg _) _)
        have hK_cont : Continuous (fun w : sphere (0 : E N) 1 => poissonKernel N ξ w) := by
          have hne : ∀ w : sphere (0 : E N) 1, ‖ξ - w.1‖ ^ 2 ≠ 0 := fun w => by
            refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq => ?_))
            have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
            rw [← heq] at h1; linarith
          unfold poissonKernel
          exact continuous_const.mul
            (((continuous_const.sub continuous_subtype_val).norm.pow 2).rpow_const fun w =>
              Or.inl (hne w))
        have hmem_cb : ∀ w : sphere (0 : E N) 1, c + R • w.1 ∈ closedBall c R := fun w => by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
        have hc1 : Continuous (fun w : sphere (0 : E N) 1 =>
            poissonKernel N ξ w * max (V n (c + R • w.1)) (u (c + R • w.1))) :=
          hK_cont.mul (((ContinuousOn.sup (hV_mem n).1 hu.1).mono (hcb.trans subset_closure)).comp_continuous
            (continuous_const.add (continuous_subtype_val.const_smul R)) hmem_cb)
        have hc2 : Continuous (fun w : sphere (0 : E N) 1 =>
            poissonKernel N ξ w * max (V (n + 1) (c + R • w.1)) (u (c + R • w.1))) :=
          hK_cont.mul (((ContinuousOn.sup (hV_mem (n + 1)).1 hu.1).mono (hcb.trans subset_closure)).comp_continuous
            (continuous_const.add (continuous_subtype_val.const_smul R)) hmem_cb)
        exact MeasureTheory.integral_mono
          (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun w => mul_le_mul_of_nonneg_left (max_le_max_right _ (hV_mono n _)) (hK_nn w)
      · dsimp only [W]
        rw [poissonIntegral_of_notMem_ball hy, poissonIntegral_of_notMem_ball hy]
        exact max_le_max_right _ (hV_mono n y)
    have hV_le_W : ∀ n y, V n y ≤ W n y := fun n y =>
      (le_max_left (V n y) (u y)).trans
        ((perronFamily_poissonReplace hN hΩ_open hR hcb (perronFamily_max (hV_mem n) hu)).2 y)
    have hu_le_W : ∀ n y, u y ≤ W n y := fun n y =>
      (le_max_right (V n y) (u y)).trans
        ((perronFamily_poissonReplace hN hΩ_open hR hcb (perronFamily_max (hV_mem n) hu)).2 y)
    have hW_bdd : ∀ n, ∀ y ∈ closedBall c R, |W n y| ≤ M := fun n y hy => by
      have hlo : -M ≤ W n y := ((abs_le.mp (hV_bdd n y hy)).1).trans (hV_le_W n y)
      have hhi : W n y ≤ M := hupper (W n) (hW_mem n) y (subset_closure (hcb hy))
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hW_pois : ∀ n, ∀ y ∈ ball c R,
        W n y = unitPoisson N (fun w => W n (c + R • w.1)) (R⁻¹ • (y - c)) := fun n y hy => by
      dsimp only [W]
      rw [poissonIntegral_eq_unitPoisson hy]
      congr 1; funext w
      have hnot : c + R • w.1 ∉ ball c R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hR, mem_sphere_zero_iff_norm.mp w.2, mul_one]
        exact lt_irrefl R
      exact (poissonIntegral_of_notMem_ball (g := fun y => max (V n y) (u y)) hnot).symm
    let Wlim : E N → ℝ := fun y => ⨆ n, W n y
    obtain ⟨hW_tend, hWlim_cd, _⟩ :=
      monotone_poisson_limit_regularity hN hR hM
        (fun n => (hW_mem n).1.mono (hcb.trans subset_closure)) hW_mono hW_bdd hW_pois
    have hWlim_eq_q : ∀ k, Wlim (q k) = Vlim (q k) := fun k => by
      have hle1 : Vlim (q k) ≤ Wlim (q k) :=
        le_of_tendsto_of_tendsto' (hV_tend _ (ball_subset_closedBall (hq_mem k)))
          (hW_tend _ (ball_subset_closedBall (hq_mem k))) (fun n => hV_le_W n (q k))
      have hle2 : Wlim (q k) ≤ perronSol Ω φ (q k) :=
        le_of_tendsto_of_tendsto' (hW_tend _ (ball_subset_closedBall (hq_mem k))) tendsto_const_nhds
          (fun n => hle_perron (W n) (hW_mem n) (q k) (subset_closure (hcb (ball_subset_closedBall (hq_mem k)))))
      rw [hVlim_eq_q k]
      exact le_antisymm hle2 (by rw [← hVlim_eq_q k]; exact hle1)
    have hWlim_eq_x : Wlim x = Vlim x := by
      by_contra hne
      have hpos : 0 < |Wlim x - Vlim x| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hcW : ContinuousAt Wlim x := hWlim_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
      have hcV : ContinuousAt Vlim x := hVlim_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
      have hdiff_c : ContinuousAt (fun y => Wlim y - Vlim y) x := hcW.sub hcV
      rw [Metric.continuousAt_iff] at hdiff_c
      obtain ⟨δ, hδ, hδ_lt⟩ := hdiff_c (|Wlim x - Vlim x| / 2) (half_pos hpos)
      obtain ⟨k, hk⟩ := hq_dense x hx δ hδ
      have h1 := hδ_lt hk
      rw [hWlim_eq_q k, sub_self, Real.dist_eq, zero_sub, abs_neg] at h1
      linarith
    have hu_le_Wlim : u x ≤ Wlim x :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (hW_tend x (ball_subset_closedBall hx))
        (fun n => hu_le_W n x)
    linarith
  refine ⟨hVlim_cd.congr hVlim_eq_all, fun x hx => ?_⟩
  have hev : perronSol Ω φ =ᶠ[𝓝 x] Vlim := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy; exact hVlim_eq_all y hy
  have hp2 : ∀ i : Fin N, pderiv i (pderiv i (perronSol Ω φ)) x = pderiv i (pderiv i Vlim) x := fun i => by
    have hp1 : pderiv i (perronSol Ω φ) =ᶠ[𝓝 x] pderiv i Vlim := by
      obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := _root_.mem_nhds_iff.mp hev
      filter_upwards [hU_open.mem_nhds hU_mem] with y hy
      unfold pderiv
      have hline : Continuous (fun t : ℝ => y + t • stdBasis i) := by fun_prop
      have h0 : y + (0 : ℝ) • stdBasis i = y := by simp
      apply Filter.EventuallyEq.deriv_eq
      exact hline.continuousAt.eventually (h0.symm ▸ Filter.eventually_of_mem (hU_open.mem_nhds hy) hU_sub)
    change deriv (fun t : ℝ => pderiv i (perronSol Ω φ) (x + t • stdBasis i)) 0 =
      deriv (fun t : ℝ => pderiv i Vlim (x + t • stdBasis i)) 0
    have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
    have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
    apply Filter.EventuallyEq.deriv_eq
    exact hline.continuousAt.eventually (h0.symm ▸ hp1)
  simp only [laplacian, hp2]
  exact hVlim_lap x hx

/-- The Perron solution is `C^2`, harmonic, and satisfies the global MVP on `Ω`. -/
private lemma perronSol_hasMVPOn {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {φ : E N → ℝ}
    (hφ_cont : ContinuousOn φ (frontier Ω)) :
    ContDiffOn ℝ 2 (perronSol Ω φ) Ω ∧
    (∀ x ∈ Ω, laplacian (perronSol Ω φ) x = 0) ∧
    HasMVPOn Ω (perronSol Ω φ) := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M0, hM0⟩ := hfr_comp.exists_bound_of_continuousOn hφ_cont
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right M0 0
  have hφ_bdd : ∀ p ∈ frontier Ω, |φ p| ≤ M := fun p hp =>
    (by simpa [Real.norm_eq_abs] using hM0 p hp : |φ p| ≤ M0).trans (le_max_left M0 0)
  have hloc : ∀ c ∈ Ω, ∃ R > 0, closedBall c R ⊆ Ω ∧
      ContDiffOn ℝ 2 (perronSol Ω φ) (ball c R) ∧ ∀ x ∈ ball c R, laplacian (perronSol Ω φ) x = 0 := by
    intro c hc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open c hc
    have hcb : closedBall c (r / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hball
    obtain ⟨hcd, hlap⟩ := perronSol_contDiffOn_and_laplacian_on_ball hN hΩ_open hΩ_bdd hM hφ_bdd
      (half_pos hr) hcb
    exact ⟨r / 2, half_pos hr, hcb, hcd, hlap⟩
  have hcd : ContDiffOn ℝ 2 (perronSol Ω φ) Ω := fun x hx => by
    obtain ⟨R, hR, _, hcd_b, _⟩ := hloc x hx
    exact (hcd_b.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))).contDiffWithinAt
  have hlap : ∀ x ∈ Ω, laplacian (perronSol Ω φ) x = 0 := fun x hx => by
    obtain ⟨R, hR, _, _, hlap_b⟩ := hloc x hx
    exact hlap_b x (mem_ball_self hR)
  exact ⟨hcd, hlap, mean_value_of_laplacian_eq_zero hN hΩ_open hcd hlap⟩

/-- Under a uniform exterior ball condition, `perronSol Ω φ` extends continuously to `closure Ω`
and equals `φ` on `frontier Ω`. -/
private lemma perronSol_continuousOn_closure_and_eq_frontier {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hext : ∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ)
    {φ : E N → ℝ} (hφ_cont : ContinuousOn φ (frontier Ω)) :
    ContinuousOn (perronSol Ω φ) (closure Ω) ∧
    (∀ p ∈ frontier Ω, perronSol Ω φ p = φ p) := by
  have _ : NeZero N := ⟨by omega⟩
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M0, hM0⟩ := hfr_comp.exists_bound_of_continuousOn hφ_cont
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right M0 0
  have hφ_bdd : ∀ p ∈ frontier Ω, |φ p| ≤ M := fun p hp =>
    (by simpa [Real.norm_eq_abs] using hM0 p hp : |φ p| ≤ M0).trans (le_max_left M0 0)
  obtain ⟨hconst_mem, _, _, hle_perron⟩ := perronFamily_bounds hΩ_open hΩ_bdd hφ_bdd
  have hbd_lim : ∀ p ∈ frontier Ω,
      perronSol Ω φ p = φ p ∧ ContinuousWithinAt (perronSol Ω φ) (closure Ω) p := by
    intro p hp
    obtain ⟨q, hpq, hball⟩ := hext p hp
    let q' : E N := (2 : ℝ)⁻¹ • (p + q)
    let R' : ℝ := R₀ / 2
    have hR' : 0 < R' := half_pos hR₀
    obtain ⟨hdpq', hdist_ge, hdist_gt⟩ := half_exterior_ball_strict hR₀ hpq hball
    let B : E N → ℝ := extBarrier N q' R'
    have hcl_sub_ne : closure Ω ⊆ {x : E N | x ≠ q'} := fun x hx heq => by
      have h1 := hdist_ge x hx
      rw [heq, dist_self] at h1
      linarith
    have hB_mvp : HasMVPOn {x : E N | x ≠ q'} B := extBarrier_hasMVPOn hN q' hR'
    have hB_cont_cl : ContinuousOn B (closure Ω) := hB_mvp.1.mono hcl_sub_ne
    have hB_mvp_Ω : HasMVPOn Ω B :=
      ⟨hB_mvp.1.mono (subset_closure.trans hcl_sub_ne),
        fun c hc r hr hcb => hB_mvp.2 c (hcl_sub_ne (subset_closure hc)) r hr
          (hcb.trans (subset_closure.trans hcl_sub_ne))⟩
    have hBp0 : B p = 0 := extBarrier_eq_zero q' hR' hdpq'
    have hB_nn : ∀ x ∈ closure Ω, 0 ≤ B x := fun x hx => extBarrier_nonneg hN q' hR' (hdist_ge x hx)
    have hB_pos : ∀ x ∈ closure Ω, x ≠ p → 0 < B x := fun x hx hne =>
      extBarrier_pos hN q' hR' (hdist_gt x hx hne)
    have hpinch : ∀ ε > 0, ∃ δ' > 0, ∀ x ∈ closure Ω, dist x p < δ' →
        |perronSol Ω φ x - φ p| < ε := by
      intro ε hε
      have hφ_c := Metric.continuousWithinAt_iff.mp (hφ_cont p hp) (ε / 2) (half_pos hε)
      obtain ⟨δ, hδ_pos, hδ_φ⟩ := hφ_c
      let K_far : Set (E N) := frontier Ω \ ball p δ
      have hK_comp : IsCompact K_far := hfr_comp.diff isOpen_ball
      have hm_B : ∃ mB > 0, ∀ y ∈ K_far, mB ≤ B y := by
        by_cases hne : K_far.Nonempty
        · obtain ⟨y0, hy0, hmin⟩ := hK_comp.exists_isMinOn hne
            (hB_cont_cl.mono (Set.sdiff_subset.trans frontier_subset_closure))
          have hy0_ne : y0 ≠ p := fun heq => hy0.2 (by rw [heq]; exact mem_ball_self hδ_pos)
          exact ⟨B y0, hB_pos y0 (frontier_subset_closure hy0.1) hy0_ne, fun y hy => hmin hy⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨1, one_pos, fun y hy => by rw [hne] at hy; exact hy.elim⟩
      obtain ⟨mB, hmB_pos, hmB_le⟩ := hm_B
      let A : ℝ := (2 * M + 1) / mB
      have hA_pos : 0 < A := div_pos (by linarith) hmB_pos
      let w_lo : E N → ℝ := fun x => φ p - ε / 2 - A * B x
      let w_hi : E N → ℝ := fun x => φ p + ε / 2 + A * B x
      have hw_lo_mvp : HasMVPOn Ω w_lo :=
        (HasMVPOn.const Ω (φ p - ε / 2)).sub (hB_mvp_Ω.const_mul A)
      have hw_hi_mvp : HasMVPOn Ω w_hi :=
        (HasMVPOn.const Ω (φ p + ε / 2)).add (hB_mvp_Ω.const_mul A)
      have hw_lo_cont : ContinuousOn w_lo (closure Ω) :=
        continuousOn_const.sub (continuousOn_const.mul hB_cont_cl)
      have hw_hi_cont : ContinuousOn w_hi (closure Ω) :=
        continuousOn_const.add (continuousOn_const.mul hB_cont_cl)
      have hw_lo_fr : ∀ y ∈ frontier Ω, w_lo y ≤ φ y := fun y hy => by
        by_cases hdy : dist y p < δ
        · have h1 : |φ y - φ p| < ε / 2 := by simpa [Real.dist_eq] using hδ_φ hy hdy
          have h2 : 0 ≤ A * B y := mul_nonneg hA_pos.le (hB_nn y (frontier_subset_closure hy))
          dsimp only [w_lo]
          linarith [(abs_lt.mp h1).1]
        · have hyK : y ∈ K_far := ⟨hy, by simpa [mem_ball] using hdy⟩
          have hAB : 2 * M + 1 ≤ A * B y := by
            have h1 := mul_le_mul_of_nonneg_left (hmB_le y hyK) hA_pos.le
            have h2 : A * mB = 2 * M + 1 := div_mul_cancel₀ _ hmB_pos.ne'
            linarith
          have hp_bdd := abs_le.mp (hφ_bdd p hp)
          have hy_bdd := abs_le.mp (hφ_bdd y hy)
          dsimp only [w_lo]; linarith
      have hw_hi_fr : ∀ y ∈ frontier Ω, φ y ≤ w_hi y := fun y hy => by
        by_cases hdy : dist y p < δ
        · have h1 : |φ y - φ p| < ε / 2 := by simpa [Real.dist_eq] using hδ_φ hy hdy
          have h2 : 0 ≤ A * B y := mul_nonneg hA_pos.le (hB_nn y (frontier_subset_closure hy))
          dsimp only [w_hi]
          linarith [(abs_lt.mp h1).2]
        · have hyK : y ∈ K_far := ⟨hy, by simpa [mem_ball] using hdy⟩
          have hAB : 2 * M + 1 ≤ A * B y := by
            have h1 := mul_le_mul_of_nonneg_left (hmB_le y hyK) hA_pos.le
            have h2 : A * mB = 2 * M + 1 := div_mul_cancel₀ _ hmB_pos.ne'
            linarith
          have hp_bdd := abs_le.mp (hφ_bdd p hp)
          have hy_bdd := abs_le.mp (hφ_bdd y hy)
          dsimp only [w_hi]; linarith
      have hlo_le : ∀ x ∈ closure Ω, w_lo x ≤ perronSol Ω φ x :=
        hle_perron w_lo ⟨hw_lo_cont, hw_lo_mvp.isSubharmonicOn, hw_lo_fr⟩
      have hhi_ge : ∀ x ∈ closure Ω, perronSol Ω φ x ≤ w_hi x := fun x hx =>
        csSup_le ⟨-M, _, hconst_mem, rfl⟩ fun y ⟨v, hv, hvy⟩ => hvy ▸
          le_of_hasMVPOn_le_frontier hΩ_open hΩ_bdd hv.1 hw_hi_cont hv.2.1 hw_hi_mvp
            (fun z hz => (hv.2.2 z hz).trans (hw_hi_fr z hz)) x hx
      have hB_c := Metric.continuousWithinAt_iff.mp (hB_cont_cl p (frontier_subset_closure hp))
        (ε / (2 * A)) (div_pos hε (by positivity))
      obtain ⟨δ', hδ'_pos, hδ'_B⟩ := hB_c
      refine ⟨δ', hδ'_pos, fun x hx hdx => ?_⟩
      have hBx_lt : A * B x < ε / 2 := by
        have h1 : |B x| < ε / (2 * A) := by simpa [Real.dist_eq, hBp0] using hδ'_B hx hdx
        have h2 : B x < ε / (2 * A) := (abs_lt.mp h1).2
        have h3 := mul_lt_mul_of_pos_left h2 hA_pos
        have h4 : A * (ε / (2 * A)) = ε / 2 := by field_simp [hA_pos.ne']
        linarith
      have h1 := hlo_le x hx
      have h2 := hhi_ge x hx
      dsimp only [w_lo, w_hi] at h1 h2
      rw [abs_lt]
      exact ⟨by linarith, by linarith⟩
    have heq_p : perronSol Ω φ p = φ p := by
      by_contra hne
      have hpos : 0 < |perronSol Ω φ p - φ p| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨δ', hδ', hlt⟩ := hpinch (|perronSol Ω φ p - φ p|) hpos
      have h1 := hlt p (frontier_subset_closure hp) (by simpa using hδ')
      linarith
    refine ⟨heq_p, Metric.continuousWithinAt_iff.mpr fun ε hε => ?_⟩
    obtain ⟨δ', hδ', hlt⟩ := hpinch ε hε
    exact ⟨δ', hδ', fun x hx hdx => by rw [Real.dist_eq, heq_p]; exact hlt x hx hdx⟩
  have hmvp := (perronSol_hasMVPOn hN hΩ_open hΩ_bdd hφ_cont).2.2
  refine ⟨fun x hx => ?_, fun p hp => (hbd_lim p hp).1⟩
  by_cases hxΩ : x ∈ Ω
  · exact (hmvp.1.continuousAt (hΩ_open.mem_nhds hxΩ)).continuousWithinAt
  · have hxfr : x ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]; exact ⟨hx, hxΩ⟩
    exact (hbd_lim x hxfr).2

/-- Uniqueness of the Dirichlet solution: any `u` continuous on `closure Ω` with `HasMVPOn Ω u`
and `u = φ` on `frontier Ω` equals `perronSol Ω φ` on `closure Ω`. -/
private lemma perronSol_unique {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hext : ∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ)
    {φ u : E N → ℝ} (hφ_cont : ContinuousOn φ (frontier Ω))
    (hu_cont : ContinuousOn u (closure Ω)) (hu_mvp : HasMVPOn Ω u)
    (hu_fr : ∀ p ∈ frontier Ω, u p = φ p) :
    ∀ x ∈ closure Ω, perronSol Ω φ x = u x := by
  have _ : NeZero N := ⟨by omega⟩
  have hmvp := (perronSol_hasMVPOn hN hΩ_open hΩ_bdd hφ_cont).2.2
  obtain ⟨hcont, hfr⟩ :=
    perronSol_continuousOn_closure_and_eq_frontier hN hΩ_open hΩ_bdd hR₀ hext hφ_cont
  intro x hx
  exact le_antisymm
    (le_of_hasMVPOn_le_frontier hΩ_open hΩ_bdd hcont hu_cont hmvp.isSubharmonicOn hu_mvp
      (fun p hp => by rw [hfr p hp, hu_fr p hp]) x hx)
    (le_of_hasMVPOn_le_frontier hΩ_open hΩ_bdd hu_cont hcont hu_mvp.isSubharmonicOn hmvp
      (fun p hp => by rw [hfr p hp, hu_fr p hp]) x hx)

private lemma perronSol_mono {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hext : ∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ)
    {φ ψ : E N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) (hψ : ContinuousOn ψ (frontier Ω))
    (hle : ∀ p ∈ frontier Ω, φ p ≤ ψ p) :
    ∀ x ∈ closure Ω, perronSol Ω φ x ≤ perronSol Ω ψ x := by
  have _ : NeZero N := ⟨by omega⟩
  have h1 := perronSol_hasMVPOn hN hΩ_open hΩ_bdd hφ
  have h2 := perronSol_hasMVPOn hN hΩ_open hΩ_bdd hψ
  obtain ⟨hc1, hf1⟩ := perronSol_continuousOn_closure_and_eq_frontier hN hΩ_open hΩ_bdd hR₀ hext hφ
  obtain ⟨hc2, hf2⟩ := perronSol_continuousOn_closure_and_eq_frontier hN hΩ_open hΩ_bdd hR₀ hext hψ
  exact le_of_hasMVPOn_le_frontier hΩ_open hΩ_bdd hc1 hc2 h1.2.2.isSubharmonicOn h2.2.2
    fun p hp => by rw [hf1 p hp, hf2 p hp]; exact hle p hp

private lemma perronSol_const {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hext : ∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ) (a : ℝ) :
    ∀ x ∈ closure Ω, perronSol Ω (fun _ => a) x = a := by
  have _ : NeZero N := ⟨by omega⟩
  exact perronSol_unique hN hΩ_open hΩ_bdd hR₀ hext continuousOn_const continuousOn_const
    (HasMVPOn.const Ω a) (fun _ _ => rfl)

private lemma perronSol_add {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hext : ∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ)
    {φ ψ : E N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) (hψ : ContinuousOn ψ (frontier Ω)) :
    ∀ x ∈ closure Ω, perronSol Ω (fun y => φ y + ψ y) x = perronSol Ω φ x + perronSol Ω ψ x := by
  have _ : NeZero N := ⟨by omega⟩
  have h1 := perronSol_hasMVPOn hN hΩ_open hΩ_bdd hφ
  have h2 := perronSol_hasMVPOn hN hΩ_open hΩ_bdd hψ
  obtain ⟨hc1, hf1⟩ := perronSol_continuousOn_closure_and_eq_frontier hN hΩ_open hΩ_bdd hR₀ hext hφ
  obtain ⟨hc2, hf2⟩ := perronSol_continuousOn_closure_and_eq_frontier hN hΩ_open hΩ_bdd hR₀ hext hψ
  exact perronSol_unique hN hΩ_open hΩ_bdd hR₀ hext (hφ.add hψ) (hc1.add hc2)
    (h1.2.2.add h2.2.2) (fun p hp => by rw [hf1 p hp, hf2 p hp])

private lemma perronSol_smul {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hext : ∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ)
    (a : ℝ) {φ : E N → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ∀ x ∈ closure Ω, perronSol Ω (fun y => a * φ y) x = a * perronSol Ω φ x := by
  have _ : NeZero N := ⟨by omega⟩
  have h1 := perronSol_hasMVPOn hN hΩ_open hΩ_bdd hφ
  obtain ⟨hc1, hf1⟩ := perronSol_continuousOn_closure_and_eq_frontier hN hΩ_open hΩ_bdd hR₀ hext hφ
  exact perronSol_unique hN hΩ_open hΩ_bdd hR₀ hext (continuousOn_const.mul hφ)
    (continuousOn_const.mul hc1) (h1.2.2.const_mul a)
    (fun p hp => by rw [hf1 p hp])


/-- Unnormalized fundamental solution of `-Δ` on `E N` (`N ≥ 2`). -/
private noncomputable def fundSol (N : ℕ) (y : E N) : ℝ :=
  if N = 2 then -(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2)
  else (‖y‖ ^ 2) ^ ((2 - (N : ℝ)) / 2)

/-- Regularized fundamental solution of `-Δ` with parameter `r > 0`. -/
private noncomputable def fundSolReg (N : ℕ) (r : ℝ) (y : E N) : ℝ :=
  if N = 2 then -(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + r ^ 2)
  else (‖y‖ ^ 2 + r ^ 2) ^ ((2 - (N : ℝ)) / 2)

/-- Positive constant `c_N` in `-Δ(fundSolReg N r)(y) = c_N * r^2 * (‖y‖^2 + r^2)^(-(N+2)/2)`. -/
private noncomputable def fundSolConst (N : ℕ) : ℝ :=
  if N = 2 then 2 else (N : ℝ) * ((N : ℝ) - 2)

private lemma fundSolConst_pos {N : ℕ} (hN : 2 ≤ N) : 0 < fundSolConst N := by
  unfold fundSolConst
  split_ifs with hN2
  · norm_num
  · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    nlinarith

/-- Positive constant `d_N` in `∂_i(fundSolReg N r)(y) = -d_N * y_i * (‖y‖^2 + r^2)^(-N/2)`. -/
private noncomputable def fundSolGradConst (N : ℕ) : ℝ :=
  if N = 2 then 1 else (N : ℝ) - 2

private lemma fundSol_properties {N : ℕ} (hN : 2 ≤ N) :
    ContDiffOn ℝ 2 (fundSol N) {y : E N | y ≠ 0} ∧
    (∀ y : E N, y ≠ 0 → laplacian (fundSol N) y = 0) ∧
    HasMVPOn {y : E N | y ≠ 0} (fundSol N) ∧
    (∀ (i : Fin N) (y : E N), y ≠ 0 →
      pderiv i (fundSol N) y = -(fundSolGradConst N) * y i * (‖y‖ ^ 2) ^ (-((N : ℝ)) / 2)) := by
  have hsq_pos : ∀ y : E N, y ≠ 0 → 0 < ‖y‖ ^ 2 := fun y hy =>
    sq_pos_of_pos (norm_pos_iff.mpr hy)
  have hsq_cd : ContDiff ℝ 2 (fun y : E N => ‖y‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hp1_radial : ∀ (φ : ℝ → ℝ) (y : E N) (i : Fin N), DifferentiableAt ℝ φ (‖y‖ ^ 2) →
      pderiv i (fun z => φ (‖z‖ ^ 2)) y = 2 * y i * deriv φ (‖y‖ ^ 2) := by
    intro φ y i hdiff
    have hd_sq : HasDerivAt (fun t : ℝ => ‖y + t • stdBasis i‖ ^ 2) (2 * y i) 0 := by
      have h1 := hasDerivAt_norm_sub_sq_coord y (0 : E N) i
      simpa only [sub_zero, WithLp.ofLp_zero, Pi.zero_apply] using h1
    have h0 : ‖y + (0 : ℝ) • stdBasis i‖ ^ 2 = ‖y‖ ^ 2 := by simp
    have hcomp : HasDerivAt (fun t : ℝ => φ (‖y + t • stdBasis i‖ ^ 2))
        (deriv φ (‖y‖ ^ 2) * (2 * y i)) 0 :=
      HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hdiff.hasDerivAt) hd_sq
    rw [pderiv, hcomp.deriv]; ring
  by_cases hN2 : N = 2
  · have hfun : fundSol N = fun y => -(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2) := by
      funext y; simp [fundSol, hN2]
    rw [hfun]
    let φ : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * Real.log s
    have hφ_cd : ∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 φ s := fun s hs =>
      contDiffAt_const.mul (Real.contDiffAt_log.mpr hs.ne')
    have hφ_d1 : ∀ s : ℝ, 0 < s → deriv φ s = -(1 / 2 : ℝ) * s⁻¹ := fun s hs => by
      have h1 : HasDerivAt φ (-(1 / 2 : ℝ) * s⁻¹) s := (Real.hasDerivAt_log hs.ne').const_mul _
      exact h1.deriv
    have hφ_d2 : ∀ s : ℝ, 0 < s → deriv (deriv φ) s = (1 / 2 : ℝ) * (s ^ 2)⁻¹ := fun s hs => by
      have hev : deriv φ =ᶠ[𝓝 s] fun t => -(1 / 2 : ℝ) * t⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht; exact hφ_d1 t ht
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * t⁻¹) (-(1 / 2 : ℝ) * -(s ^ 2)⁻¹) s :=
        (hasDerivAt_inv hs.ne').const_mul _
      rw [h1.deriv]; ring
    have hcd : ContDiffOn ℝ 2 (fun y : E N => -(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2)) {y | y ≠ 0} :=
      fun y hy => by
        change ContDiffWithinAt ℝ 2 (fun z => φ (‖z‖ ^ 2)) {y | y ≠ 0} y
        exact ((hφ_cd _ (hsq_pos y hy)).comp y hsq_cd.contDiffAt).contDiffWithinAt
    have hlap : ∀ y : E N, y ≠ 0 → laplacian (fun z => -(1 / 2 : ℝ) * Real.log (‖z‖ ^ 2)) y = 0 := by
      intro y hy
      have hs := hsq_pos y hy
      have h1 := laplacian_comp_norm_sq (φ := φ) (c := (0 : E N)) (x := y)
        (by simpa only [sub_zero] using hφ_cd _ hs)
      simp only [sub_zero] at h1
      have hN2' : (N : ℝ) = 2 := by exact_mod_cast hN2
      rw [hφ_d1 _ hs, hφ_d2 _ hs, hN2'] at h1
      change laplacian (fun z => φ (‖z‖ ^ 2)) y = 0
      rw [h1]
      have hne : ‖y‖ ^ 2 ≠ 0 := hs.ne'
      field_simp [hne]; ring
    refine ⟨hcd, hlap, mean_value_of_laplacian_eq_zero hN isOpen_ne hcd hlap, fun i y hy => ?_⟩
    have hs := hsq_pos y hy
    change pderiv i (fun z => φ (‖z‖ ^ 2)) y = _
    rw [hp1_radial φ y i ((hφ_cd _ hs).differentiableAt (by norm_num)), hφ_d1 _ hs]
    simp only [fundSolGradConst, hN2, ↓reduceIte]
    rw [show -(((2 : ℕ) : ℝ)) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    ring
  · have hfun : fundSol N = fun y => (‖y‖ ^ 2) ^ ((2 - (N : ℝ)) / 2) := by
      funext y; simp [fundSol, hN2]
    rw [hfun]
    let α : ℝ := (2 - (N : ℝ)) / 2
    let φ : ℝ → ℝ := fun s => s ^ α
    have hφ_cd : ∀ s : ℝ, 0 < s → ContDiffAt ℝ 2 φ s := fun s hs =>
      Real.contDiffAt_rpow_const (p := α) (Or.inl hs.ne')
    have hφ_d1 : ∀ s : ℝ, 0 < s → deriv φ s = α * s ^ (α - 1) := fun s hs =>
      (Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).deriv
    have hφ_d2 : ∀ s : ℝ, 0 < s → deriv (deriv φ) s = α * (α - 1) * s ^ (α - 2) := fun s hs => by
      have hev : deriv φ =ᶠ[𝓝 s] fun t => α * t ^ (α - 1) := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht; exact hφ_d1 t ht
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => α * t ^ (α - 1)) (α * ((α - 1) * s ^ ((α - 1) - 1))) s :=
        (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hs.ne')).const_mul α
      rw [h1.deriv, show (α - 1) - 1 = α - 2 by ring]; ring
    have hcd : ContDiffOn ℝ 2 (fun y : E N => (‖y‖ ^ 2) ^ ((2 - (N : ℝ)) / 2)) {y | y ≠ 0} :=
      fun y hy => by
        change ContDiffWithinAt ℝ 2 (fun z => φ (‖z‖ ^ 2)) {y | y ≠ 0} y
        exact ((hφ_cd _ (hsq_pos y hy)).comp y hsq_cd.contDiffAt).contDiffWithinAt
    have hlap : ∀ y : E N, y ≠ 0 → laplacian (fun z => (‖z‖ ^ 2) ^ ((2 - (N : ℝ)) / 2)) y = 0 := by
      intro y hy
      have hs := hsq_pos y hy
      have h1 := laplacian_comp_norm_sq (φ := φ) (c := (0 : E N)) (x := y)
        (by simpa only [sub_zero] using hφ_cd _ hs)
      simp only [sub_zero] at h1
      rw [hφ_d1 _ hs, hφ_d2 _ hs] at h1
      change laplacian (fun z => φ (‖z‖ ^ 2)) y = 0
      rw [h1]
      have hpow : (‖y‖ ^ 2) * (‖y‖ ^ 2) ^ (α - 2) = (‖y‖ ^ 2) ^ (α - 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (‖y‖ ^ 2)]
        rw [← Real.rpow_add hs]
        congr 1; ring
      have hrew : 4 * ‖y‖ ^ 2 * (α * (α - 1) * (‖y‖ ^ 2) ^ (α - 2)) =
          4 * (α * (α - 1)) * (‖y‖ ^ 2 * (‖y‖ ^ 2) ^ (α - 2)) := by ring
      rw [hrew, hpow]
      dsimp only [α]; ring
    refine ⟨hcd, hlap, mean_value_of_laplacian_eq_zero hN isOpen_ne hcd hlap, fun i y hy => ?_⟩
    have hs := hsq_pos y hy
    change pderiv i (fun z => φ (‖z‖ ^ 2)) y = _
    rw [hp1_radial φ y i ((hφ_cd _ hs).differentiableAt (by norm_num)), hφ_d1 _ hs]
    simp only [fundSolGradConst, hN2, ↓reduceIte]
    have hexp : α - 1 = -((N : ℝ)) / 2 := by dsimp only [α]; ring
    rw [hexp]; dsimp only [α]; ring

private lemma fundSolReg_properties {N : ℕ} (_hN : 2 ≤ N) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (fundSolReg N r) ∧
    (∀ y : E N, laplacian (fundSolReg N r) y =
      -(fundSolConst N) * r ^ 2 * (‖y‖ ^ 2 + r ^ 2) ^ (-((N : ℝ) + 2) / 2)) ∧
    (∀ (i : Fin N) (y : E N),
      pderiv i (fundSolReg N r) y =
        -(fundSolGradConst N) * y i * (‖y‖ ^ 2 + r ^ 2) ^ (-((N : ℝ)) / 2)) := by
  have hpos : ∀ s : ℝ, 0 ≤ s → 0 < s + r ^ 2 := fun s hs => by positivity
  have hsq_cd : ContDiff ℝ 2 (fun y : E N => ‖y‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hp1_radial : ∀ (φ : ℝ → ℝ) (y : E N) (i : Fin N), DifferentiableAt ℝ φ (‖y‖ ^ 2) →
      pderiv i (fun z => φ (‖z‖ ^ 2)) y = 2 * y i * deriv φ (‖y‖ ^ 2) := by
    intro φ y i hdiff
    have hd_sq : HasDerivAt (fun t : ℝ => ‖y + t • stdBasis i‖ ^ 2) (2 * y i) 0 := by
      have h1 := hasDerivAt_norm_sub_sq_coord y (0 : E N) i
      simpa only [sub_zero, WithLp.ofLp_zero, Pi.zero_apply] using h1
    have h0 : ‖y + (0 : ℝ) • stdBasis i‖ ^ 2 = ‖y‖ ^ 2 := by simp
    have hcomp : HasDerivAt (fun t : ℝ => φ (‖y + t • stdBasis i‖ ^ 2))
        (deriv φ (‖y‖ ^ 2) * (2 * y i)) 0 :=
      HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hdiff.hasDerivAt) hd_sq
    rw [pderiv, hcomp.deriv]; ring
  by_cases hN2 : N = 2
  · have hfun : fundSolReg N r = fun y => -(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + r ^ 2) := by
      funext y; simp [fundSolReg, hN2]
    rw [hfun]
    let φ : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * Real.log (s + r ^ 2)
    have hφ_cd : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ 2 φ s := fun s hs =>
      contDiffAt_const.mul ((Real.contDiffAt_log.mpr (hpos s hs).ne').comp s
        (contDiffAt_id.add contDiffAt_const))
    have hφ_d1 : ∀ s : ℝ, 0 ≤ s → deriv φ s = -(1 / 2 : ℝ) * (s + r ^ 2)⁻¹ := fun s hs => by
      have h1 : HasDerivAt (fun t : ℝ => t + r ^ 2) 1 s := by
        simpa using (hasDerivAt_id s).add_const (r ^ 2)
      have h2 : HasDerivAt φ (-(1 / 2 : ℝ) * (1 / (s + r ^ 2))) s :=
        (h1.log (hpos s hs).ne').const_mul _
      rw [h2.deriv, one_div (s + r ^ 2)]
    have hφ_d2 : ∀ s : ℝ, 0 ≤ s → deriv (deriv φ) s = (1 / 2 : ℝ) * ((s + r ^ 2) ^ 2)⁻¹ := fun s hs => by
      have hopen : IsOpen {t : ℝ | -r ^ 2 / 2 < t} := isOpen_lt continuous_const continuous_id
      have hmem : s ∈ {t : ℝ | -r ^ 2 / 2 < t} := by dsimp; nlinarith [sq_pos_of_pos hr]
      have hev : deriv φ =ᶠ[𝓝 s] fun t => -(1 / 2 : ℝ) * (t + r ^ 2)⁻¹ := by
        filter_upwards [hopen.mem_nhds hmem] with t ht
        have htpos : 0 < t + r ^ 2 := by linarith [sq_pos_of_pos hr, show -r ^ 2 / 2 < t from ht]
        have h1 : HasDerivAt (fun u : ℝ => u + r ^ 2) 1 t := by
          simpa using (hasDerivAt_id t).add_const (r ^ 2)
        have h2 : HasDerivAt φ (-(1 / 2 : ℝ) * (1 / (t + r ^ 2))) t :=
          (h1.log htpos.ne').const_mul _
        rw [h2.deriv, one_div (t + r ^ 2)]
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (fun t : ℝ => t + r ^ 2) 1 s := by
        simpa using (hasDerivAt_id s).add_const (r ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => (t + r ^ 2)⁻¹) (-((s + r ^ 2) ^ 2)⁻¹ * 1) s :=
        (hasDerivAt_inv (hpos s hs).ne').comp s h1
      have h3 := h2.const_mul (-(1 / 2 : ℝ))
      rw [h3.deriv]; ring
    refine ⟨contDiff_iff_contDiffAt.mpr fun y => by
        show ContDiffAt ℝ 2 (φ ∘ fun z : E N => ‖z‖ ^ 2) y
        exact (hφ_cd _ (sq_nonneg _)).comp y hsq_cd.contDiffAt, fun y => ?_, fun i y => ?_⟩
    · have hs := hpos (‖y‖ ^ 2) (sq_nonneg _)
      have h1 := laplacian_comp_norm_sq (φ := φ) (c := (0 : E N)) (x := y)
        (by simpa only [sub_zero] using hφ_cd _ (sq_nonneg _))
      simp only [sub_zero] at h1
      have hN2' : (N : ℝ) = 2 := by exact_mod_cast hN2
      rw [hφ_d1 _ (sq_nonneg _), hφ_d2 _ (sq_nonneg _), hN2'] at h1
      change laplacian (fun z => φ (‖z‖ ^ 2)) y = _
      rw [h1]
      simp only [fundSolConst, hN2, ↓reduceIte]
      have hexp : -((((2 : ℕ) : ℝ) + 2)) / 2 = (-2 : ℝ) := by norm_num
      rw [hexp, show ((-2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
        show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
      field_simp [hs.ne']; ring
    · change pderiv i (fun z => φ (‖z‖ ^ 2)) y = _
      rw [hp1_radial φ y i ((hφ_cd _ (sq_nonneg _)).differentiableAt (by norm_num)),
        hφ_d1 _ (sq_nonneg _)]
      simp only [fundSolGradConst, hN2, ↓reduceIte]
      rw [show -(((2 : ℕ) : ℝ)) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      ring
  · have hfun : fundSolReg N r = fun y => (‖y‖ ^ 2 + r ^ 2) ^ ((2 - (N : ℝ)) / 2) := by
      funext y; simp [fundSolReg, hN2]
    rw [hfun]
    let α : ℝ := (2 - (N : ℝ)) / 2
    let φ : ℝ → ℝ := fun s => (s + r ^ 2) ^ α
    have hφ_cd : ∀ s : ℝ, 0 ≤ s → ContDiffAt ℝ 2 φ s := fun s hs =>
      (Real.contDiffAt_rpow_const (p := α) (Or.inl (hpos s hs).ne')).comp s
        (contDiffAt_id.add contDiffAt_const)
    have hφ_d1 : ∀ s : ℝ, 0 ≤ s → deriv φ s = α * (s + r ^ 2) ^ (α - 1) := fun s hs => by
      have h1 : HasDerivAt (fun t : ℝ => t + r ^ 2) 1 s := by
        simpa using (hasDerivAt_id s).add_const (r ^ 2)
      have h2 : HasDerivAt φ (1 * α * (s + r ^ 2) ^ (α - 1)) s :=
        h1.rpow_const (Or.inl (hpos s hs).ne')
      rw [h2.deriv, one_mul]
    have hφ_d2 : ∀ s : ℝ, 0 ≤ s → deriv (deriv φ) s = α * (α - 1) * (s + r ^ 2) ^ (α - 2) :=
      fun s hs => by
        have hopen : IsOpen {t : ℝ | -r ^ 2 / 2 < t} := isOpen_lt continuous_const continuous_id
        have hmem : s ∈ {t : ℝ | -r ^ 2 / 2 < t} := by dsimp; nlinarith [sq_pos_of_pos hr]
        have hev : deriv φ =ᶠ[𝓝 s] fun t => α * (t + r ^ 2) ^ (α - 1) := by
          filter_upwards [hopen.mem_nhds hmem] with t ht
          have htpos : 0 < t + r ^ 2 := by linarith [sq_pos_of_pos hr, show -r ^ 2 / 2 < t from ht]
          have h1 : HasDerivAt (fun u : ℝ => u + r ^ 2) 1 t := by
            simpa using (hasDerivAt_id t).add_const (r ^ 2)
          have h2 : HasDerivAt φ (1 * α * (t + r ^ 2) ^ (α - 1)) t :=
            h1.rpow_const (Or.inl htpos.ne')
          rw [h2.deriv, one_mul]
        rw [hev.deriv_eq]
        have h1 : HasDerivAt (fun t : ℝ => t + r ^ 2) 1 s := by
          simpa using (hasDerivAt_id s).add_const (r ^ 2)
        have h2 : HasDerivAt (fun t : ℝ => α * (t + r ^ 2) ^ (α - 1))
            (α * (1 * (α - 1) * (s + r ^ 2) ^ ((α - 1) - 1))) s :=
          (h1.rpow_const (p := α - 1) (Or.inl (hpos s hs).ne')).const_mul α
        rw [h2.deriv, one_mul, show (α - 1) - 1 = α - 2 by ring]; ring
    refine ⟨contDiff_iff_contDiffAt.mpr fun y => by
        show ContDiffAt ℝ 2 (φ ∘ fun z : E N => ‖z‖ ^ 2) y
        exact (hφ_cd _ (sq_nonneg _)).comp y hsq_cd.contDiffAt, fun y => ?_, fun i y => ?_⟩
    · have hs := hpos (‖y‖ ^ 2) (sq_nonneg _)
      have h1 := laplacian_comp_norm_sq (φ := φ) (c := (0 : E N)) (x := y)
        (by simpa only [sub_zero] using hφ_cd _ (sq_nonneg _))
      simp only [sub_zero] at h1
      rw [hφ_d1 _ (sq_nonneg _), hφ_d2 _ (sq_nonneg _)] at h1
      change laplacian (fun z => φ (‖z‖ ^ 2)) y = _
      rw [h1]
      have hpow : (‖y‖ ^ 2 + r ^ 2) ^ (α - 1) =
          (‖y‖ ^ 2 + r ^ 2) * (‖y‖ ^ 2 + r ^ 2) ^ (α - 2) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (‖y‖ ^ 2 + r ^ 2)]
        rw [← Real.rpow_add hs]
        congr 1; ring
      rw [hpow]
      simp only [fundSolConst, hN2, ↓reduceIte]
      have hexp : α - 2 = -((N : ℝ) + 2) / 2 := by dsimp only [α]; ring
      rw [hexp]
      dsimp only [α]; ring
    · change pderiv i (fun z => φ (‖z‖ ^ 2)) y = _
      rw [hp1_radial φ y i ((hφ_cd _ (sq_nonneg _)).differentiableAt (by norm_num)),
        hφ_d1 _ (sq_nonneg _)]
      simp only [fundSolGradConst, hN2, ↓reduceIte]
      have hexp : α - 1 = -((N : ℝ)) / 2 := by dsimp only [α]; ring
      rw [hexp]; dsimp only [α]; ring

/-- Approximate identity kernel `K₁(y) = (‖y‖^2 + 1)^(-(N+2)/2)` is integrable on `E N` with
strictly positive integral, and `-Δ(fundSolReg N r)(· - z)` converges to `c_N * I_N * δ_z`. -/
private lemma approxIdentity_fundSolReg {N : ℕ} (hN : 2 ≤ N) :
    let K₁ : E N → ℝ := fun y => (‖y‖ ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2)
    Integrable K₁ volume ∧ 0 < ∫ y : E N, K₁ y ∧
    ∀ (z : E N) (w : E N → ℝ), Continuous w → HasCompactSupport w →
      Filter.Tendsto
        (fun r : ℝ => ∫ x : E N, (-laplacian (fundSolReg N r) (x - z)) * w x)
        (𝓝[>] (0 : ℝ))
        (𝓝 (fundSolConst N * (∫ y : E N, K₁ y) * w z)) := by
  have _ : NeZero N := ⟨by omega⟩
  intro K₁
  have hK₁_cont : Continuous K₁ := by
    refine Continuous.rpow_const (continuous_norm.pow 2 |>.add continuous_const) fun y => Or.inl ?_
    positivity
  have hK₁_pos : ∀ y : E N, 0 < K₁ y := fun y => Real.rpow_pos_of_pos (by positivity) _
  have hK₁_int : Integrable K₁ volume := by
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E N))
    have hdim : Module.finrank ℝ (E N) = N := by simp
    rw [hdim] at hmp
    let e := (homeomorphUnitSphereProd (E N)).toMeasurableEquiv
    have hmp' : MeasurePreserving e (Measure.comap Subtype.val (volume : Measure (E N)))
        ((volume : Measure (E N)).toSphere.prod (Measure.volumeIoiPow (N - 1))) := hmp
    have hrad_int_Ioi : IntegrableOn (fun t : ℝ => t ^ (N - 1) * (t ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2))
        (Set.Ioi (0 : ℝ)) volume := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hunion]
      refine IntegrableOn.union ?_ ?_
      · have hcont_t : Continuous (fun t : ℝ => t ^ (N - 1) * (t ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2)) :=
          (continuous_pow (N - 1)).mul
            (((continuous_pow 2).add continuous_const).rpow_const fun t =>
              Or.inl (by positivity : (0 : ℝ) < t ^ 2 + 1).ne')
        exact (hcont_t.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      · have hint_pow : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
        have hcont_t : Continuous (fun t : ℝ => t ^ (N - 1) * (t ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2)) :=
          (continuous_pow (N - 1)).mul
            (((continuous_pow 2).add continuous_const).rpow_const fun t =>
              Or.inl (by positivity : (0 : ℝ) < t ^ 2 + 1).ne')
        refine Integrable.mono' hint_pow hcont_t.aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have hnn : 0 ≤ t ^ (N - 1) * (t ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2) :=
          mul_nonneg (pow_nonneg ht_pos.le _) (Real.rpow_nonneg (by positivity) _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hle1 : (t ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2) ≤ (t ^ 2) ^ (-((N : ℝ) + 2) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht_pos) (by linarith) (by
            have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith)
        have hsq_eq : (t ^ 2) ^ (-((N : ℝ) + 2) / 2) = t ^ (-((N : ℝ) + 2)) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
          congr 1; ring
        have hpow_nat : t ^ (N - 1) = t ^ ((N : ℝ) - 1) := by
          rw [← Real.rpow_natCast t (N - 1)]
          congr 1; simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
        calc t ^ (N - 1) * (t ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2)
            ≤ t ^ (N - 1) * (t ^ 2) ^ (-((N : ℝ) + 2) / 2) :=
              mul_le_mul_of_nonneg_left hle1 (pow_nonneg ht_pos.le _)
          _ = t ^ ((N : ℝ) - 1) * t ^ (-((N : ℝ) + 2)) := by rw [hsq_eq, hpow_nat]
          _ = t ^ (-3 : ℝ) := by rw [← Real.rpow_add ht_pos]; congr 1; ring
    have hrad_sub : Integrable (fun r : ↑(Set.Ioi (0 : ℝ)) => (r.1 ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2))
        (Measure.volumeIoiPow (N - 1)) := by
      have hdens_meas : Measurable (fun r : ↑(Set.Ioi (0 : ℝ)) => ENNReal.ofReal (r.1 ^ (N - 1))) :=
        ENNReal.continuous_ofReal.measurable.comp (continuous_subtype_val.pow (N - 1)).measurable
      rw [Measure.volumeIoiPow, MeasureTheory.integrable_withDensity_iff hdens_meas
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcomp_int : Integrable (fun r : ↑(Set.Ioi (0 : ℝ)) =>
          r.1 ^ (N - 1) * (r.1 ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2))
          (Measure.comap Subtype.val volume) := by
        have hmp_sub : MeasurePreserving (Subtype.val : ↑(Set.Ioi (0 : ℝ)) → ℝ)
            (Measure.comap Subtype.val volume) (volume.restrict (Set.Ioi (0 : ℝ))) := by
          refine ⟨measurable_subtype_coe, ?_⟩
          ext t ht
          rw [Measure.map_apply measurable_subtype_coe ht,
              Measure.comap_apply Subtype.val Subtype.val_injective
                (fun u hu => (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr hu)
                _ (measurable_subtype_coe ht),
              Measure.restrict_apply ht, Subtype.image_preimage_coe, Set.inter_comm]
        exact (hmp_sub.integrable_comp_emb (MeasurableEmbedding.subtype_coe measurableSet_Ioi)).mpr
          hrad_int_Ioi
      refine hcomp_int.congr (Filter.Eventually.of_forall fun r => ?_)
      simp [ENNReal.toReal_ofReal (pow_nonneg r.2.le _), mul_comm]
    have hprod_int : Integrable
        (fun p : ↑(sphere (0 : E N) 1) × ↑(Set.Ioi (0 : ℝ)) =>
          (1 : ℝ) * (p.2.1 ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2))
        ((volume : Measure (E N)).toSphere.prod (Measure.volumeIoiPow (N - 1))) :=
      (integrable_const (1 : ℝ)).mul_prod hrad_sub
    have hcomap_int : Integrable (fun x : ↑({0} : Set (E N))ᶜ => K₁ x.1)
        (Measure.comap Subtype.val (volume : Measure (E N))) := by
      refine (hmp'.symm.integrable_comp_emb e.symm.measurableEmbedding).mp ?_
      refine hprod_int.congr (Filter.Eventually.of_forall fun p => ?_)
      change (1 : ℝ) * (p.2.1 ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2) = K₁ (e.symm p).1
      rw [one_mul]
      have hsymm : (e.symm p).1 = p.2.1 • p.1.1 := by
        simp [e, homeomorphUnitSphereProd_symm_apply_coe]
      dsimp only [K₁]
      rw [hsymm, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2,
        mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
    have hs : MeasurableSet ({0} : Set (E N))ᶜ := (measurableSet_singleton (0 : E N)).compl
    have hmp_sub : MeasurePreserving (Subtype.val : ↑({0} : Set (E N))ᶜ → E N)
        (Measure.comap Subtype.val (volume : Measure (E N)))
        ((volume : Measure (E N)).restrict ({0} : Set (E N))ᶜ) := by
      refine ⟨measurable_subtype_coe, ?_⟩
      ext t ht
      rw [Measure.map_apply measurable_subtype_coe ht,
          Measure.comap_apply Subtype.val Subtype.val_injective
            (fun u hu => (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr hu)
            _ (measurable_subtype_coe ht),
          Measure.restrict_apply ht, Subtype.image_preimage_coe, Set.inter_comm]
    have hrest_int : IntegrableOn K₁ ({0} : Set (E N))ᶜ volume :=
      (hmp_sub.integrable_comp_emb (MeasurableEmbedding.subtype_coe hs)).mp hcomap_int
    have hae : (volume : Measure (E N)).restrict ({0} : Set (E N))ᶜ = volume :=
      Measure.restrict_eq_self_of_ae_mem (by
        rw [MeasureTheory.ae_iff]
        change (volume : Measure (E N)) {x | ¬ x ∈ ({0} : Set (E N))ᶜ} = 0
        simp [measure_singleton])
    rwa [IntegrableOn, hae] at hrest_int
  have hK₁_int_pos : 0 < ∫ y : E N, K₁ y := by
    have hball_pos : 0 < (volume (ball (0 : E N) 1)).toReal :=
      ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)).ne'
        (measure_ball_lt_top.ne)
    have hlow : ∀ y : E N, (ball (0 : E N) 1).indicator
        (fun _ => (2 : ℝ) ^ (-((N : ℝ) + 2) / 2)) y ≤ K₁ y := fun y => by
      by_cases hy : y ∈ ball (0 : E N) 1
      · rw [Set.indicator_of_mem hy]
        have hyn : ‖y‖ < 1 := by simpa [mem_ball_zero_iff] using hy
        have hsq : ‖y‖ ^ 2 + 1 ≤ 2 := by nlinarith [norm_nonneg y]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by
          have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith)
      · rw [Set.indicator_of_notMem hy]
        exact (hK₁_pos y).le
    have hint_ind : Integrable ((ball (0 : E N) 1).indicator
        (fun _ => (2 : ℝ) ^ (-((N : ℝ) + 2) / 2))) volume :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    have hle := MeasureTheory.integral_mono hint_ind hK₁_int hlow
    rw [MeasureTheory.integral_indicator measurableSet_ball, MeasureTheory.setIntegral_const,
      Measure.real, smul_eq_mul] at hle
    have hc_pos : 0 < (2 : ℝ) ^ (-((N : ℝ) + 2) / 2) := Real.rpow_pos_of_pos two_pos _
    linarith [mul_pos hball_pos hc_pos]
  refine ⟨hK₁_int, hK₁_int_pos, fun z w hw_cont hw_comp => ?_⟩
  obtain ⟨Mw, hMw⟩ := hw_comp.exists_bound_of_continuous hw_cont
  have hMw_nn : 0 ≤ max Mw 0 := le_max_right Mw 0
  have hrew : ∀ r : ℝ, 0 < r →
      (∫ x : E N, (-laplacian (fundSolReg N r) (x - z)) * w x) =
        fundSolConst N * ∫ y : E N, K₁ y * w (z + r • y) := by
    intro r hr
    have hlap_r := (fundSolReg_properties hN hr).2.1
    have hstep1 : (∫ x : E N, (-laplacian (fundSolReg N r) (x - z)) * w x) =
        ∫ u : E N, (fundSolConst N * r ^ 2 * (‖u‖ ^ 2 + r ^ 2) ^ (-((N : ℝ) + 2) / 2)) *
          w (z + u) := by
      have hshift := (MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun x => (-laplacian (fundSolReg N r) (x - z)) * w x) z).symm
      rw [hshift]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [add_sub_cancel_left, hlap_r u]
      ring
    rw [hstep1]
    have hinv : (∫ u : E N, (fundSolConst N * r ^ 2 * (‖u‖ ^ 2 + r ^ 2) ^ (-((N : ℝ) + 2) / 2)) *
        w (z + u)) = r ^ N * ∫ y : E N,
          (fundSolConst N * r ^ 2 * (‖r • y‖ ^ 2 + r ^ 2) ^ (-((N : ℝ) + 2) / 2)) *
            w (z + r • y) := by
      let eSmul : E N ≃ᵐ E N := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
      have hmpSmul : MeasurePreserving eSmul (ENNReal.ofReal (r ^ N) • (volume : Measure (E N))) volume := by
        refine ⟨eSmul.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply eSmul.measurable hs, Measure.smul_apply, smul_eq_mul]
        have hpre : eSmul ⁻¹' s = r⁻¹ • s := by
          ext y
          rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv]
          rfl
        rw [hpre, Measure.addHaar_smul]
        have hdim : Module.finrank ℝ (E N) = N := by simp
        rw [hdim, abs_of_pos (pow_pos (inv_pos.mpr hr) N), inv_pow, ← mul_assoc,
          ← ENNReal.ofReal_mul (pow_nonneg hr.le N),
          mul_inv_cancel₀ (pow_ne_zero N hr.ne'), ENNReal.ofReal_one, one_mul]
      have hcomp := hmpSmul.integral_comp'
        (g := fun u : E N => (fundSolConst N * r ^ 2 * (‖u‖ ^ 2 + r ^ 2) ^ (-((N : ℝ) + 2) / 2)) * w (z + u))
      rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le N), smul_eq_mul] at hcomp
      simpa [eSmul] using hcomp.symm
    rw [hinv, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hnorm_smul : ‖r • y‖ ^ 2 + r ^ 2 = r ^ 2 * (‖y‖ ^ 2 + 1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]; ring
    rw [hnorm_smul, Real.mul_rpow (sq_nonneg r) (by positivity)]
    have hrpow_r : (r ^ 2) ^ (-((N : ℝ) + 2) / 2) = r ^ (-((N : ℝ) + 2)) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 1; ring
    have hr_cancel : r ^ N * (r ^ 2 * (r ^ 2) ^ (-((N : ℝ) + 2) / 2)) = 1 := by
      rw [hrpow_r, ← Real.rpow_natCast r N, ← Real.rpow_natCast r 2, ← Real.rpow_add hr,
        ← Real.rpow_add hr]
      have hexp : (N : ℝ) + (((2 : ℕ) : ℝ) + -((N : ℝ) + 2)) = 0 := by norm_num
      rw [hexp, Real.rpow_zero]
    dsimp only [K₁]
    calc r ^ N * (fundSolConst N * r ^ 2 * ((r ^ 2) ^ (-((N : ℝ) + 2) / 2) *
          (‖y‖ ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2)) * w (z + r • y))
        = fundSolConst N * (r ^ N * (r ^ 2 * (r ^ 2) ^ (-((N : ℝ) + 2) / 2))) *
          ((‖y‖ ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2) * w (z + r • y)) := by ring
      _ = fundSolConst N * ((‖y‖ ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2) * w (z + r • y)) := by
          rw [hr_cancel, mul_one]
  have htend_rhs : Filter.Tendsto (fun r : ℝ => ∫ y : E N, K₁ y * w (z + r • y))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y : E N, K₁ y * w z)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y => K₁ y * max Mw 0)
      (Filter.Eventually.of_forall fun r =>
        (hK₁_cont.mul (hw_cont.comp (continuous_const.add (continuous_id.const_smul r)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun r => Filter.Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hK₁_pos y)]
        exact mul_le_mul_of_nonneg_left ((hMw _).trans (le_max_left Mw 0)) (hK₁_pos y).le)
      (hK₁_int.mul_const (max Mw 0))
      (Filter.Eventually.of_forall fun y => ?_)
    have hline : Filter.Tendsto (fun r : ℝ => z + r • y) (𝓝[>] (0 : ℝ)) (𝓝 (z + (0 : ℝ) • y)) :=
      (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.smul_const y))
    rw [zero_smul, add_zero] at hline
    exact tendsto_const_nhds.mul (hw_cont.continuousAt.tendsto.comp hline)
  have htend_mul : Filter.Tendsto (fun r : ℝ => fundSolConst N * ∫ y : E N, K₁ y * w (z + r • y))
      (𝓝[>] (0 : ℝ)) (𝓝 (fundSolConst N * (∫ y : E N, K₁ y) * w z)) := by
    have h1 := tendsto_const_nhds (x := fundSolConst N) |>.mul htend_rhs
    rw [MeasureTheory.integral_mul_const, ← mul_assoc] at h1
    exact h1
  refine htend_mul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hrew r hr).symm

/-- Smooth 1D ramp function `ramp : ℝ → ℝ` equal to `0` on `(-∞, 1]`, `1` on `[2, ∞)`, with
bounded first and second derivatives supported in `[5/4, 7/4] ⊆ (1, 2)`. -/
private lemma exists_smooth_ramp :
    ∃ (ramp : ℝ → ℝ) (M_r : ℝ), 0 < M_r ∧ ContDiff ℝ 2 ramp ∧
      (∀ t ≤ 1, ramp t = 0) ∧ (∀ t ≥ 2, ramp t = 1) ∧
      (∀ t, 0 ≤ ramp t ∧ ramp t ≤ 1) ∧
      (∀ t, |deriv ramp t| ≤ M_r ∧ |deriv (deriv ramp) t| ≤ M_r) ∧
      (∀ t, t ∉ Set.Icc (1 : ℝ) 2 → deriv ramp t = 0 ∧ deriv (deriv ramp) t = 0) := by
  obtain ⟨b, hb_cd, hb_supp, hb_nn, hb_int⟩ := exists_bump_integral_one
  let g : ℝ → ℝ := fun s => 4 * b (4 * s - 6)
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_const.mul (hb_cd.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hg_zero : ∀ s : ℝ, s ∉ Set.Icc (5 / 4 : ℝ) (7 / 4) → g s = 0 := fun s hs => by
    have hnot : 4 * s - 6 ∉ tsupport b := fun hm => by
      have h1 := hb_supp hm
      exact hs ⟨by linarith [h1.1], by linarith [h1.2]⟩
    simp [g, image_eq_zero_of_notMem_tsupport hnot]
  have hg_nn : ∀ s, 0 ≤ g s := fun s => mul_nonneg (by norm_num) (hb_nn _)
  have hg_comp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun s hs => by
      by_contra hnot; exact hs (hg_zero s hnot)
  have hg_intble : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport hg_comp
  have hg_int1 : ∫ s : ℝ, g s = 1 := by
    have h1 := Measure.integral_comp_mul_left (fun u : ℝ => b (u - 6)) (4 : ℝ)
    rw [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 4), smul_eq_mul,
      MeasureTheory.integral_sub_right_eq_self b 6, hb_int] at h1
    have h2 : (∫ s : ℝ, 4 * b (4 * s - 6)) = 4 * ∫ s : ℝ, b (4 * s - 6) :=
      MeasureTheory.integral_const_mul 4 _
    rw [h2, h1]; ring
  let ramp : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hramp_der : ∀ t : ℝ, HasDerivAt ramp (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable 0 t)
      (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
  have hderiv_eq : deriv ramp = g := funext fun t => (hramp_der t).deriv
  have hramp_cd : ContDiff ℝ 2 ramp := by
    show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ramp
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t => (hramp_der t).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [hderiv_eq]
    exact hg_cd.of_le (m := 1) (by decide)
  have hramp_le1 : ∀ t ≤ 1, ramp t = 0 := fun t ht => by
    dsimp only [ramp]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs =>
      hg_zero s fun hmem => by
        rcases Set.mem_uIcc.mp hs with ⟨_, hle⟩ | ⟨_, hle⟩ <;> linarith [hmem.1],
      intervalIntegral.integral_zero]
  have hramp_ge2 : ∀ t ≥ 2, ramp t = 1 := fun t ht => by
    have h0le : (0 : ℝ) ≤ t := by linarith
    calc ramp t = ∫ s in Set.Ioc (0 : ℝ) t, g s := intervalIntegral.integral_of_le h0le
      _ = ∫ s in Set.Icc (0 : ℝ) t, g s := MeasureTheory.integral_Icc_eq_integral_Ioc.symm
      _ = ∫ s : ℝ, g s := MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
            hg_zero s fun hmem => hs ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      _ = 1 := hg_int1
  have hramp_bounds : ∀ t : ℝ, 0 ≤ ramp t ∧ ramp t ≤ 1 := fun t => by
    by_cases ht1 : t ≤ 1
    · rw [hramp_le1 t ht1]; norm_num
    · push Not at ht1
      have h0le : (0 : ℝ) ≤ t := by linarith
      have hrew : ramp t = ∫ s in Set.Ioc (0 : ℝ) t, g s := intervalIntegral.integral_of_le h0le
      rw [hrew]
      refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun s _ => hg_nn s, ?_⟩
      calc ∫ s in Set.Ioc (0 : ℝ) t, g s
          ≤ ∫ s : ℝ, g s :=
            MeasureTheory.setIntegral_le_integral hg_intble (Filter.Eventually.of_forall hg_nn)
        _ = 1 := hg_int1
  have hg_cd1 : ContDiff ℝ 1 g := hg_cd.of_le (m := 1) (by decide)
  have hg_d1_cont : Continuous (deriv g) := hg_cd1.continuous_deriv le_rfl
  have hg_d1_zero : ∀ t : ℝ, t ∉ Set.Icc (1 : ℝ) 2 → g t = 0 ∧ deriv g t = 0 := fun t ht => by
    have hopen : IsOpen (Set.Icc (5 / 4 : ℝ) (7 / 4))ᶜ := isClosed_Icc.isOpen_compl
    have ht_in : t ∈ (Set.Icc (5 / 4 : ℝ) (7 / 4))ᶜ := fun hm =>
      ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hev : g =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds ht_in] with s hs; exact hg_zero s hs
    exact ⟨hg_zero t ht_in, by rw [hev.deriv_eq, deriv_const]⟩
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg_cd.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hg_d1_cont.continuousOn
  let M_r : ℝ := max (max M1 M2) 0 + 1
  have hM_r_pos : 0 < M_r := by positivity
  refine ⟨ramp, M_r, hM_r_pos, hramp_cd, hramp_le1, hramp_ge2, hramp_bounds, fun t => ?_, fun t ht => ?_⟩
  · rw [hderiv_eq]
    by_cases ht : t ∈ Set.Icc (1 : ℝ) 2
    · have h1 : |g t| ≤ M1 := by simpa [Real.norm_eq_abs] using hM1 t ht
      have h2 : |deriv g t| ≤ M2 := by simpa [Real.norm_eq_abs] using hM2 t ht
      exact ⟨by linarith [le_max_left M1 M2, le_max_left (max M1 M2) 0],
        by linarith [le_max_right M1 M2, le_max_left (max M1 M2) 0]⟩
    · obtain ⟨h1, h2⟩ := hg_d1_zero t ht
      rw [h1, h2, abs_zero]
      exact ⟨hM_r_pos.le, hM_r_pos.le⟩
  · rw [hderiv_eq]
    exact hg_d1_zero t ht

/-- Green's function collar estimates: for `z ∈ Ω`, `G_z(x) = fundSol N (x - z) - h_z(x)` satisfies
`0 ≤ G_z(x) ≤ C₁ * (-ρ x)` and `‖fderiv ℝ G_z x‖ ≤ C₂` on a collar `{x ∈ Ω | -ρ x ≤ ε₃}`. -/
private lemma greenFn_collar_estimates {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ : IsSmoothDomain Ω) {ρ : E N → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_neg : ∀ x ∈ Ω, ρ x < 0)
    {R₀ ε₀ C_dist c_in M_ρ : ℝ}
    (hR₀ : 0 < R₀) (hε₀ : 0 < ε₀) (hC_dist : 0 < C_dist) (hc_in : 0 < c_in) (hM_ρ : 0 < M_ρ)
    (hext : ∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ)
    (hcollar_dist : ∀ x ∈ Ω, -ρ x ≤ ε₀ → ∃ p ∈ frontier Ω, dist x p ≤ C_dist * (-ρ x))
    (hcollar_in : ∀ x ∈ Ω, -ρ x ≤ ε₀ → closedBall x (c_in * (-ρ x)) ⊆ Ω)
    (hρ_bounds : ∀ x ∈ closure Ω, ‖fderiv ℝ ρ x‖ ≤ M_ρ ∧ |laplacian ρ x| ≤ M_ρ)
    {z : E N} (hz : z ∈ Ω) :
    let φ_z : E N → ℝ := fun x => fundSol N (x - z)
    let h_z : E N → ℝ := perronSol Ω φ_z
    let G_z : E N → ℝ := fun x => φ_z x - h_z x
    ContinuousOn φ_z (frontier Ω) ∧
    ∃ (δ₁ ε₃ C₁ C₂ : ℝ), 0 < δ₁ ∧ 0 < ε₃ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      closedBall z δ₁ ⊆ Ω ∧
      (∀ x ∈ Ω, -ρ x ≤ 2 * ε₃ → x ∉ closedBall z δ₁) ∧
      (∀ x ∈ Ω, -ρ x ≤ 2 * ε₃ → 0 ≤ G_z x ∧ G_z x ≤ C₁ * (-ρ x)) ∧
      (∀ x ∈ Ω, -ρ x ≤ ε₃ → ∀ i : Fin N, |pderiv i G_z x| ≤ C₂) := by
  have _ : NeZero N := ⟨by omega⟩
  intro φ_z h_z G_z
  obtain ⟨hfs_cd, hfs_lap, hfs_mvp, _⟩ := fundSol_properties hN
  obtain ⟨r_z, hr_z, hball_z⟩ := Metric.isOpen_iff.mp hΩ.1 z hz
  let δ_z : ℝ := r_z / 4
  have hδ_z_pos : 0 < δ_z := by positivity
  have hcb_2δz : closedBall z (2 * δ_z) ⊆ Ω :=
    (closedBall_subset_ball (by dsimp only [δ_z]; linarith)).trans hball_z
  have hfr_ne_z : ∀ p ∈ frontier Ω, 2 * δ_z < dist p z := fun p hp => by
    by_contra hle; push Not at hle
    have hpΩ : p ∈ Ω := hcb_2δz (mem_closedBall.mpr hle)
    have hnot : p ∉ Ω := by have := hp.2; rwa [hΩ.1.interior_eq] at this
    exact hnot hpΩ
  have hφ_cd : ContDiffOn ℝ 2 φ_z {x : E N | x ≠ z} :=
    hfs_cd.comp (contDiff_id.sub contDiff_const).contDiffOn fun x hx => sub_ne_zero.mpr hx
  have hφ_lap : ∀ x : E N, x ≠ z → laplacian φ_z x = 0 := by
    intro x hx
    have hp2 : ∀ i : Fin N, pderiv i (pderiv i φ_z) x = pderiv i (pderiv i (fundSol N)) (x - z) := by
      intro i
      have hp1 : ∀ y : E N, pderiv i φ_z y = pderiv i (fundSol N) (y - z) := fun y => by
        unfold pderiv
        have hfn : (fun t : ℝ => φ_z (y + t • stdBasis i)) =
            fun t => fundSol N ((y - z) + t • stdBasis i) := by
          funext t; dsimp only [φ_z]; congr 1; abel
        rw [hfn]
      change deriv (fun t : ℝ => pderiv i φ_z (x + t • stdBasis i)) 0 =
        deriv (fun t : ℝ => pderiv i (fundSol N) ((x - z) + t • stdBasis i)) 0
      simp_rw [hp1]
      have hfn : ∀ t : ℝ, x + t • stdBasis i - z = (x - z) + t • stdBasis i := fun t => by abel
      simp_rw [hfn]
    simp only [laplacian, hp2]
    exact hfs_lap (x - z) (sub_ne_zero.mpr hx)
  have hφ_mvp : HasMVPOn {x : E N | x ≠ z} φ_z :=
    mean_value_of_laplacian_eq_zero hN isOpen_ne hφ_cd hφ_lap
  have hφ_cont_fr : ContinuousOn φ_z (frontier Ω) :=
    hφ_mvp.1.mono fun p hp => by
      have := hfr_ne_z p hp; intro heq; rw [heq, dist_self] at this; linarith
  have hh_mvp : HasMVPOn Ω h_z := (perronSol_hasMVPOn hN hΩ.1 hΩ.2.2.1 hφ_cont_fr).2.2
  obtain ⟨hh_cont_cl, hh_fr⟩ :=
    perronSol_continuousOn_closure_and_eq_frontier hN hΩ.1 hΩ.2.2.1 hR₀ hext hφ_cont_fr
  have hcl_comp : IsCompact (closure Ω) :=
    hΩ.2.2.1.closure.isCompact_closure.of_isClosed_subset isClosed_closure subset_closure
  obtain ⟨Mh0, hMh0⟩ := hcl_comp.exists_bound_of_continuousOn hh_cont_cl
  let M_h : ℝ := max Mh0 0 + 1
  have hM_h_pos : 0 < M_h := by positivity
  have hh_le_Mh : ∀ x ∈ closure Ω, h_z x ≤ M_h := fun x hx => by
    have h1 : |h_z x| ≤ Mh0 := by simpa [Real.norm_eq_abs] using hMh0 x hx
    linarith [(abs_le.mp h1).2, le_max_left Mh0 0]
  let δ₁ : ℝ := min (δ_z / 2) (min (Real.exp (-M_h)) (min (1 / 2) (M_h⁻¹)))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (half_pos hδ_z_pos) (lt_min (Real.exp_pos _) (lt_min (by norm_num) (inv_pos.mpr hM_h_pos)))
  have hδ₁_le_δz : δ₁ ≤ δ_z := (min_le_left _ _).trans (by linarith)
  have hcb_δ₁ : closedBall z δ₁ ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith : δ₁ ≤ 2 * δ_z)).trans hcb_2δz
  have hφ_ge_Mh_on_sph : ∀ x ∈ sphere z δ₁, M_h ≤ φ_z x := by
    intro x hx
    have hnorm : ‖x - z‖ = δ₁ := by simpa [mem_sphere, dist_eq_norm] using hx
    dsimp only [φ_z, fundSol]
    rw [hnorm]
    split_ifs with hN2
    · have hlog_eq : -(1 / 2 : ℝ) * Real.log (δ₁ ^ 2) = -Real.log δ₁ := by
        rw [Real.log_pow]; ring
      rw [hlog_eq]
      have hle_exp : δ₁ ≤ Real.exp (-M_h) := (min_le_right _ _).trans (min_le_left _ _)
      have hlog_le : Real.log δ₁ ≤ -M_h := by
        calc Real.log δ₁ ≤ Real.log (Real.exp (-M_h)) := Real.log_le_log hδ₁_pos hle_exp
          _ = -M_h := Real.log_exp _
      linarith
    · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      have hpow_eq : (δ₁ ^ 2) ^ ((2 - (N : ℝ)) / 2) = δ₁ ^ (2 - (N : ℝ)) := by
        rw [← Real.rpow_natCast δ₁ 2, ← Real.rpow_mul hδ₁_pos.le]; congr 1; ring
      rw [hpow_eq]
      have hδ₁_le1 : δ₁ ≤ 1 := ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
        (by norm_num)
      have hδ₁_le_inv : δ₁ ≤ M_h⁻¹ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hpow_ge : δ₁ ^ (-1 : ℝ) ≤ δ₁ ^ (2 - (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ₁_pos hδ₁_le1 (by linarith)
      rw [Real.rpow_neg_one] at hpow_ge
      have hinv_ge : M_h ≤ δ₁⁻¹ := (le_inv_comm₀ hδ₁_pos hM_h_pos).mp hδ₁_le_inv
      linarith
  let U_δ : Set (E N) := Ω \ closedBall z δ₁
  have hUδ_open : IsOpen U_δ := hΩ.1.sdiff isClosed_closedBall
  have hUδ_bdd : Bornology.IsBounded U_δ := hΩ.2.2.1.subset Set.sdiff_subset
  have hcl_Uδ_sub_clΩ : closure U_δ ⊆ closure Ω := closure_mono Set.sdiff_subset
  have hcl_Uδ_disj : ∀ x ∈ closure U_δ, x ∉ ball z δ₁ := fun x hx hxb => by
    have hsub : U_δ ⊆ (ball z δ₁)ᶜ := fun y hy hyb => hy.2 (ball_subset_closedBall hyb)
    have hcl_sub : closure U_δ ⊆ (ball z δ₁)ᶜ := closure_minimal hsub isOpen_ball.isClosed_compl
    exact hcl_sub hx hxb
  have hcl_Uδ_ne_z : closure U_δ ⊆ {x : E N | x ≠ z} := fun x hx heq =>
    hcl_Uδ_disj x hx (by rw [heq]; exact mem_ball_self hδ₁_pos)
  have hfr_Uδ_sub : frontier U_δ ⊆ frontier Ω ∪ sphere z δ₁ := by
    intro p hp
    have hp_cl : p ∈ closure Ω := hcl_Uδ_sub_clΩ hp.1
    have hp_not_b : p ∉ ball z δ₁ := hcl_Uδ_disj p hp.1
    have hp_not_U : p ∉ U_δ := by have := hp.2; rwa [hUδ_open.interior_eq] at this
    by_cases hpΩ : p ∈ Ω
    · right
      have hp_cb : p ∈ closedBall z δ₁ := by
        by_contra hnot; exact hp_not_U ⟨hpΩ, hnot⟩
      rw [mem_sphere, le_antisymm (mem_closedBall.mp hp_cb) (not_lt.mp (by simpa [mem_ball] using hp_not_b))]
    · left
      rw [frontier, hΩ.1.interior_eq]; exact ⟨hp_cl, hpΩ⟩
  have hG_cont : ContinuousOn G_z (closure U_δ) :=
    (hφ_mvp.1.mono hcl_Uδ_ne_z).sub (hh_cont_cl.mono hcl_Uδ_sub_clΩ)
  have hG_mvp : HasMVPOn U_δ G_z :=
    ⟨hG_cont.mono subset_closure, fun c hc r hr hcb => by
      have h1 : HasMVPOn U_δ φ_z :=
        ⟨hφ_mvp.1.mono (subset_closure.trans hcl_Uδ_ne_z),
          fun y hy ρ hρ hsub => hφ_mvp.2 y (hcl_Uδ_ne_z (subset_closure hy)) ρ hρ
            (hsub.trans (subset_closure.trans hcl_Uδ_ne_z))⟩
      have h2 : HasMVPOn U_δ h_z :=
        ⟨hh_mvp.1.mono Set.sdiff_subset,
          fun y hy ρ hρ hsub => hh_mvp.2 y hy.1 ρ hρ (hsub.trans Set.sdiff_subset)⟩
      exact (h1.sub h2).2 c hc r hr hcb⟩
  have hG_nn : ∀ x ∈ closure U_δ, 0 ≤ G_z x := by
    intro x hx
    have hcont_neg : ContinuousOn (fun y => -G_z y) (closure U_δ) := hG_cont.neg
    have hle := max_principle_bounded hUδ_open hUδ_bdd hcont_neg hG_mvp.neg.isSubharmonicOn (M := 0)
      (fun p hp => by
        rcases hfr_Uδ_sub hp with hpfr | hpsph
        · dsimp only [G_z, h_z]; rw [hh_fr p hpfr]; linarith
        · dsimp only [G_z]; linarith [hφ_ge_Mh_on_sph p hpsph, hh_le_Mh p (subset_closure (hcb_δ₁ (sphere_subset_closedBall hpsph)))])
      x hx
    linarith
  have hsph_comp : IsCompact (sphere z δ₁) := isCompact_sphere z δ₁
  have hsph_sub_clU : sphere z δ₁ ⊆ closure U_δ := fun x hx => by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx_norm : ‖x - z‖ = δ₁ := by simpa [mem_sphere, dist_eq_norm] using hx
    let t : ℝ := min (ε / 2) (δ_z / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hδ_z_pos)
    let y : E N := z + ((δ₁ + t) / δ₁) • (x - z)
    have hy_norm : ‖y - z‖ = δ₁ + t := by
      have hpos_num : 0 < δ₁ + t := by linarith
      simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hx_norm]
      rw [abs_of_pos (div_pos hpos_num hδ₁_pos), div_mul_cancel₀ _ hδ₁_pos.ne']
    have hy_in_U : y ∈ U_δ := by
      refine ⟨hcb_2δz (by rw [mem_closedBall, dist_eq_norm, hy_norm]; linarith [min_le_right (ε / 2) (δ_z / 2)]),
        fun hcb => by rw [mem_closedBall, dist_eq_norm, hy_norm] at hcb; linarith⟩
    refine ⟨y, hy_in_U, ?_⟩
    rw [dist_eq_norm]
    have hsub : x - y = (-(t / δ₁)) • (x - z) := by
      simp only [y]
      have h1 : (1 : ℝ) - (δ₁ + t) / δ₁ = -(t / δ₁) := by field_simp [hδ₁_pos.ne']; ring
      calc x - (z + ((δ₁ + t) / δ₁) • (x - z))
          = (1 : ℝ) • (x - z) - ((δ₁ + t) / δ₁) • (x - z) := by rw [one_smul]; abel
        _ = ((1 : ℝ) - (δ₁ + t) / δ₁) • (x - z) := (sub_smul _ _ _).symm
        _ = (-(t / δ₁)) • (x - z) := by rw [h1]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos ht_pos hδ₁_pos), hx_norm,
      div_mul_cancel₀ _ hδ₁_pos.ne']
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  obtain ⟨MG0, hMG0⟩ := hsph_comp.exists_bound_of_continuousOn (hG_cont.mono hsph_sub_clU)
  let M_G : ℝ := max MG0 0 + 1
  have hM_G_pos : 0 < M_G := by positivity
  have hG_le_MG : ∀ x ∈ sphere z δ₁, G_z x ≤ M_G := fun x hx => by
    have h1 : |G_z x| ≤ MG0 := by simpa [Real.norm_eq_abs] using hMG0 x hx
    linarith [(abs_le.mp h1).2, le_max_left MG0 0]
  let R' : ℝ := R₀ / 2
  have hR' : 0 < R' := half_pos hR₀
  let s_min : ℝ := R' ^ 2 + δ₁ ^ 2 / 2
  have hs_min_gt : R' ^ 2 < s_min := by dsimp only [s_min]; linarith [sq_pos_of_pos hδ₁_pos]
  let c_bar : ℝ := if N = 2 then Real.log (s_min / R' ^ 2)
    else (R' ^ 2) ^ ((2 - (N : ℝ)) / 2) - s_min ^ ((2 - (N : ℝ)) / 2)
  have hc_bar_pos : 0 < c_bar := by
    dsimp only [c_bar]
    split_ifs with hN2
    · exact Real.log_pos ((one_lt_div (sq_pos_of_pos hR')).mpr hs_min_gt)
    · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      have hlt := Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hR') hs_min_gt (by linarith : (2 - (N : ℝ)) / 2 < 0)
      linarith
  let A₀ : ℝ := M_G / c_bar
  have hA₀_pos : 0 < A₀ := div_pos hM_G_pos hc_bar_pos
  let L_bar : ℝ := if N = 2 then 2 / R' else ((N : ℝ) - 2) * R' ^ (1 - (N : ℝ))
  have hL_bar_pos : 0 < L_bar := by
    dsimp only [L_bar]
    split_ifs with hN2
    · positivity
    · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      exact mul_pos (by linarith) (Real.rpow_pos_of_pos hR' _)
  have hG_le_dist : ∀ p ∈ frontier Ω, ∀ x ∈ closure U_δ, G_z x ≤ A₀ * L_bar * dist x p := by
    intro p hp x hx
    obtain ⟨q, hpq, hball⟩ := hext p hp
    let q' : E N := (2 : ℝ)⁻¹ • (p + q)
    obtain ⟨hdpq', hdist_ge, _⟩ := half_exterior_ball_strict hR₀ hpq hball
    let B : E N → ℝ := extBarrier N q' R'
    have hcl_sub_ne : closure Ω ⊆ {y : E N | y ≠ q'} := fun y hy heq => by
      have h1 := hdist_ge y hy; rw [heq, dist_self] at h1; linarith
    have hB_mvp : HasMVPOn {y : E N | y ≠ q'} B := extBarrier_hasMVPOn hN q' hR'
    have hB_cont_U : ContinuousOn (fun y => A₀ * B y) (closure U_δ) :=
      continuousOn_const.mul (hB_mvp.1.mono (hcl_Uδ_sub_clΩ.trans hcl_sub_ne))
    have hB_mvp_U : HasMVPOn U_δ (fun y => A₀ * B y) :=
      (HasMVPOn.const_mul A₀ ⟨hB_mvp.1.mono ((subset_closure.trans hcl_Uδ_sub_clΩ).trans hcl_sub_ne),
        fun c hc r hr hcb => hB_mvp.2 c (hcl_sub_ne (subset_closure hc.1)) r hr
          (hcb.trans ((subset_closure.trans hcl_Uδ_sub_clΩ).trans hcl_sub_ne))⟩)
    have hB_sph : ∀ y ∈ sphere z δ₁, c_bar ≤ B y := by
      intro y hy
      have hy_cl : y ∈ closure Ω := subset_closure (hcb_δ₁ (sphere_subset_closedBall hy))
      have hydist_p : δ₁ ≤ ‖y - p‖ := by
        have hpz : 2 * δ_z < dist p z := hfr_ne_z p hp
        have hyz : dist y z = δ₁ := mem_sphere.mp hy
        have htri : dist p z ≤ dist y p + dist y z := by
          rw [dist_comm y p]; exact dist_triangle p y z
        rw [dist_eq_norm y p] at htri
        linarith
      have hyq_ge : R₀ ≤ ‖y - q‖ := by
        by_contra hlt; push Not at hlt
        exact hball (by simpa [mem_ball, dist_eq_norm] using hlt) (hcb_δ₁ (sphere_subset_closedBall hy))
      have hsq_ge : s_min ≤ ‖y - q'‖ ^ 2 := by
        let u : E N := y - q'
        let v : E N := p - q'
        have hpq' : p - q' = (2 : ℝ)⁻¹ • (p - q) := by dsimp only [q']; module
        have hq'q : q' - q = (2 : ℝ)⁻¹ • (p - q) := by dsimp only [q']; module
        have huv_add : u + v = y - q := by dsimp only [u, v]; rw [hpq', ← hq'q]; abel
        have huv_sub : u - v = y - p := by dsimp only [u, v]; abel
        have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
          rw [norm_add_sq_real u v, norm_sub_sq_real u v]; ring
        have hv_norm : ‖v‖ = R' := by simpa [v, R', q', dist_eq_norm] using hdpq'
        rw [huv_add, huv_sub, hv_norm] at hpara
        have h1 : R₀ ^ 2 ≤ ‖y - q‖ ^ 2 := pow_le_pow_left₀ hR₀.le hyq_ge 2
        have h2 : δ₁ ^ 2 ≤ ‖y - p‖ ^ 2 := pow_le_pow_left₀ hδ₁_pos.le hydist_p 2
        have hR0_eq : R₀ = 2 * R' := by dsimp only [R']; ring
        dsimp only [s_min, u] at hpara ⊢
        nlinarith
      dsimp only [B, extBarrier, c_bar]
      split_ifs with hN2
      · exact Real.log_le_log (div_pos (lt_trans (sq_pos_of_pos hR') hs_min_gt) (sq_pos_of_pos hR'))
          (div_le_div_of_nonneg_right hsq_ge (sq_nonneg R'))
      · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
        have hle := Real.rpow_le_rpow_of_nonpos (lt_trans (sq_pos_of_pos hR') hs_min_gt) hsq_ge
          (by linarith : (2 - (N : ℝ)) / 2 ≤ 0)
        linarith
    have hle_B : G_z x ≤ A₀ * B x :=
      le_of_hasMVPOn_le_frontier hUδ_open hUδ_bdd hG_cont hB_cont_U hG_mvp.isSubharmonicOn hB_mvp_U
        (fun y hy => by
          rcases hfr_Uδ_sub hy with hyfr | hysph
          · dsimp only [G_z, h_z]; rw [hh_fr y hyfr, sub_self]
            exact mul_nonneg hA₀_pos.le
              (extBarrier_nonneg hN q' hR' (hdist_ge y (frontier_subset_closure hyfr)))
          · have h1 := hG_le_MG y hysph
            have h2 := mul_le_mul_of_nonneg_left (hB_sph y hysph) hA₀_pos.le
            have h3 : A₀ * c_bar = M_G := div_mul_cancel₀ M_G hc_bar_pos.ne'
            linarith)
        x hx
    have hB_lin := extBarrier_le_linear hN q' hR' hdpq' (hdist_ge x (hcl_Uδ_sub_clΩ hx))
    have hmul := mul_le_mul_of_nonneg_left hB_lin hA₀_pos.le
    calc G_z x ≤ A₀ * B x := hle_B
      _ ≤ A₀ * (L_bar * dist x p) := hmul
      _ = A₀ * L_bar * dist x p := by ring
  obtain ⟨x_m, hx_m_mem, hx_m_min⟩ := (isCompact_closedBall z δ₁).exists_isMinOn
    ⟨z, mem_closedBall_self hδ₁_pos.le⟩ hρ_cd.continuous.neg.continuousOn
  have hρ_cb_pos : 0 < -ρ x_m := neg_pos.mpr (hρ_neg x_m (hcb_δ₁ hx_m_mem))
  let ε₂ : ℝ := min ε₀ ((-ρ x_m) / 4)
  have hε₂_pos : 0 < ε₂ := lt_min hε₀ (by positivity)
  let ε₃ : ℝ := ε₂ / 2
  have hε₃_pos : 0 < ε₃ := half_pos hε₂_pos
  have hdisj_cb : ∀ x ∈ Ω, -ρ x ≤ 2 * ε₃ → x ∉ closedBall z δ₁ := fun x _ hle hmem => by
    have h1 : -ρ x_m ≤ -ρ x := hx_m_min hmem
    have h2 : ε₂ ≤ (-ρ x_m) / 4 := min_le_right _ _
    dsimp only [ε₃] at hle; linarith
  let C₁ : ℝ := A₀ * L_bar * C_dist
  have hC₁_pos : 0 < C₁ := by positivity
  have hG_collar : ∀ x ∈ Ω, -ρ x ≤ 2 * ε₃ → 0 ≤ G_z x ∧ G_z x ≤ C₁ * (-ρ x) := fun x hx hle => by
    have hxU : x ∈ U_δ := ⟨hx, hdisj_cb x hx hle⟩
    have hle_ε₀ : -ρ x ≤ ε₀ := by
      have h1 : ε₂ ≤ ε₀ := min_le_left _ _
      dsimp only [ε₃] at hle; linarith
    obtain ⟨p, hpfr, hdist⟩ := hcollar_dist x hx hle_ε₀
    refine ⟨hG_nn x (subset_closure hxU), ?_⟩
    calc G_z x ≤ A₀ * L_bar * dist x p := hG_le_dist p hpfr x (subset_closure hxU)
      _ ≤ A₀ * L_bar * (C_dist * (-ρ x)) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = C₁ * (-ρ x) := by dsimp only [C₁]; ring
  let c_rad : ℝ := min (c_in / 2) (1 / (2 * M_ρ))
  have hc_rad_pos : 0 < c_rad := lt_min (half_pos hc_in) (div_pos one_pos (by positivity))
  let C₂ : ℝ := (3 * (N : ℝ) * C₁) / (2 * c_rad)
  have hC₂_pos : 0 < C₂ := div_pos (by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity) (by positivity)
  refine ⟨hφ_cont_fr, δ₁, ε₃, C₁, C₂, hδ₁_pos, hε₃_pos, hC₁_pos, hC₂_pos, hcb_δ₁,
    hdisj_cb, hG_collar, fun x hx hle i => ?_⟩
  have hpos_ρ : 0 < -ρ x := neg_pos.mpr (hρ_neg x hx)
  let r_x : ℝ := c_rad * (-ρ x)
  have hr_x_pos : 0 < r_x := mul_pos hc_rad_pos hpos_ρ
  have hle_ε₀ : -ρ x ≤ ε₀ := by
    have h1 : ε₂ ≤ ε₀ := min_le_left _ _
    dsimp only [ε₃] at hle; linarith
  have hcb_x_Ω : closedBall x r_x ⊆ Ω :=
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (by linarith)) hpos_ρ.le)).trans (hcollar_in x hx hle_ε₀)
  have hcb_x_ρ : ∀ y ∈ closedBall x r_x, -ρ y ≤ (3 / 2 : ℝ) * (-ρ x) := fun y hy => by
    have hlip := (convex_closedBall x r_x).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero u)
      (fun u hu => (hρ_bounds u (subset_closure (hcb_x_Ω hu))).1)
      (mem_closedBall_self hr_x_pos.le) hy
    rw [Real.norm_eq_abs] at hlip
    have hyx : ‖y - x‖ ≤ r_x := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hMr : M_ρ * r_x ≤ (1 / 2 : ℝ) * (-ρ x) := by
      have h1 : c_rad ≤ 1 / (2 * M_ρ) := min_le_right _ _
      have h2 : M_ρ * c_rad ≤ 1 / 2 := by
        have h3 := mul_le_mul_of_nonneg_left h1 hM_ρ.le
        have h4 : M_ρ * (1 / (2 * M_ρ)) = 1 / 2 := by field_simp [hM_ρ.ne']
        linarith
      calc M_ρ * r_x = (M_ρ * c_rad) * (-ρ x) := by dsimp only [r_x]; ring
        _ ≤ (1 / 2 : ℝ) * (-ρ x) := mul_le_mul_of_nonneg_right h2 hpos_ρ.le
    have hdiff : |ρ y - ρ x| ≤ (1 / 2 : ℝ) * (-ρ x) := by
      calc |ρ y - ρ x| ≤ M_ρ * ‖y - x‖ := hlip
        _ ≤ M_ρ * r_x := mul_le_mul_of_nonneg_left hyx hM_ρ.le
        _ ≤ (1 / 2 : ℝ) * (-ρ x) := hMr
    linarith [(abs_le.mp hdiff).1]
  have hcb_x_U : closedBall x r_x ⊆ U_δ := fun y hy =>
    ⟨hcb_x_Ω hy, hdisj_cb y (hcb_x_Ω hy) (by linarith [hcb_x_ρ y hy])⟩
  have hG_mvp_b : HasMVPOn (ball x r_x) G_z :=
    ⟨hG_mvp.1.mono (ball_subset_closedBall.trans hcb_x_U),
      fun c hc r hr hsub => hG_mvp.2 c (hcb_x_U (ball_subset_closedBall hc)) r hr
        (hsub.trans (ball_subset_closedBall.trans hcb_x_U))⟩
  have hG_bdd_sph : ∀ y ∈ sphere x r_x, |G_z y| ≤ (3 / 2 : ℝ) * C₁ * (-ρ x) := fun y hy => by
    have hycb := sphere_subset_closedBall hy
    have hρy := hcb_x_ρ y hycb
    have hGy := hG_collar y (hcb_x_Ω hycb) (by linarith)
    rw [abs_of_nonneg hGy.1]
    calc G_z y ≤ C₁ * (-ρ y) := hGy.2
      _ ≤ C₁ * ((3 / 2 : ℝ) * (-ρ x)) := mul_le_mul_of_nonneg_left hρy hC₁_pos.le
      _ = (3 / 2 : ℝ) * C₁ * (-ρ x) := by ring
  have hgrad := gradient_bound_of_hasMVPOn hN hr_x_pos (hG_cont.mono (hcb_x_U.trans subset_closure))
    hG_mvp_b (by positivity) hG_bdd_sph
  have hG_diff_x : DifferentiableAt ℝ G_z x := by
    have hcd_U := (hasMVPOn_contDiffOn_and_laplacian hN hUδ_open hG_mvp).1
    exact ((hcd_U.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (hUδ_open.mem_nhds (hcb_x_U (mem_closedBall_self hr_x_pos.le)))
  have hp_le : |pderiv i G_z x| ≤ ‖fderiv ℝ G_z x‖ := by
    rw [pderiv_eq_fderiv hG_diff_x i, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ G_z x (stdBasis i)‖ ≤ ‖fderiv ℝ G_z x‖ * ‖stdBasis i‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ G_z x‖ := by rw [norm_stdBasis, mul_one]
  have hval : ((N : ℝ) / r_x) * ((3 / 2 : ℝ) * C₁ * (-ρ x)) = C₂ := by
    dsimp only [r_x, C₂]
    calc ((N : ℝ) / (c_rad * (-ρ x))) * ((3 / 2 : ℝ) * C₁ * (-ρ x))
        = ((3 * (N : ℝ) * C₁) / (2 * c_rad)) * ((-ρ x) / (-ρ x)) := by ring
      _ = (3 * (N : ℝ) * C₁) / (2 * c_rad) := by rw [div_self hpos_ρ.ne', mul_one]
  linarith

/-- Main harmonic-measure density estimate: for every smooth bounded domain `Ω` and `z ∈ Ω`,
there is a constant `C_bound > 0` such that `perronSol Ω φ z ≤ C_bound * ∫_{∂Ω} φ dH^{N-1}`
for every nonnegative continuous boundary function `φ`. -/
private lemma perronSol_le_surface_integral {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ : IsSmoothDomain Ω) {z : E N} (hz : z ∈ Ω) :
    μH[((N - 1 : ℕ) : ℝ)] (frontier Ω) < ⊤ ∧
    ∃ (R₀ C_bound : ℝ), 0 < R₀ ∧ 0 < C_bound ∧
      (∀ p ∈ frontier Ω, ∃ q : E N, dist p q = R₀ ∧ ball q R₀ ⊆ Ωᶜ) ∧
      ∀ φ : E N → ℝ, ContinuousOn φ (frontier Ω) → (∀ p ∈ frontier Ω, 0 ≤ φ p) →
        perronSol Ω φ z ≤ C_bound * ∫ x in frontier Ω, φ x ∂μH[((N - 1 : ℕ) : ℝ)] := by
  classical
  have _ : NeZero N := ⟨by omega⟩
  obtain ⟨ρ, W, hρ_cd, hW_open, hfr_sub_W, hρ_neg, hρ_fr, hρ_iff⟩ := exists_global_defining hΩ
  obtain ⟨R₀, ε₀, C_dist, c_in, M_ρ, hR₀, hε₀, hC_dist, hc_in, hM_ρ, hext, _, hcollar_dist,
    hcollar_in, hρ_bounds⟩ :=
    smoothDomain_collar_geometry hΩ.1 hΩ.2.2.1 hρ_cd hW_open hfr_sub_W hρ_neg hρ_fr hρ_iff
  obtain ⟨hμH_fr, C_col, hC_col_pos, hcollar_int⟩ :=
    smoothDomain_hausdorff_and_collar hN hΩ hρ_cd hW_open hfr_sub_W hρ_neg hρ_fr hρ_iff
  obtain ⟨hφz_cont_fr, δ₁, ε₃, C₁, C₂, hδ₁_pos, hε₃_pos, hC₁_pos, hC₂_pos, hcb_δ₁,
    hdisj_cb, hG_collar, hG_grad⟩ :=
    greenFn_collar_estimates hN hΩ hρ_cd hρ_neg hR₀ hε₀ hC_dist hc_in hM_ρ hext
      hcollar_dist hcollar_in hρ_bounds hz
  obtain ⟨ramp, M_r, hM_r_pos, hramp_cd, hramp_le1, hramp_ge2, hramp_bounds, hramp_der_bdd,
    hramp_der_zero⟩ := exists_smooth_ramp
  obtain ⟨hK₁_int, hI_N_pos, happrox⟩ := approxIdentity_fundSolReg hN
  let I_N : ℝ := ∫ y : E N, (‖y‖ ^ 2 + 1) ^ (-((N : ℝ) + 2) / 2)
  let c_N : ℝ := fundSolConst N
  have hc_N_pos : 0 < c_N := fundSolConst_pos hN
  let C_η1 : ℝ := M_r * M_ρ
  let C_η2 : ℝ := M_r * ((N : ℝ) * M_ρ ^ 2 + M_ρ * ε₃)
  let C₃ : ℝ := 2 * C_η2 * C₁ + 2 * (N : ℝ) * C_η1 * C₂
  have hC₃_pos : 0 < C₃ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : 0 < C_η1 := mul_pos hM_r_pos hM_ρ
    have h2 : 0 < C_η2 := mul_pos hM_r_pos (by positivity)
    dsimp only [C₃]; positivity
  let C_bound : ℝ := C₃ * C_col / (c_N * I_N)
  have hC_bound_pos : 0 < C_bound := div_pos (mul_pos hC₃_pos hC_col_pos) (mul_pos hc_N_pos hI_N_pos)
  refine ⟨hμH_fr, R₀, C_bound, hR₀, hC_bound_pos, hext, fun φ hφ_cont hφ_nn => ?_⟩
  let u : E N → ℝ := perronSol Ω φ
  obtain ⟨hu_cd, hu_lap, _⟩ := perronSol_hasMVPOn hN hΩ.1 hΩ.2.2.1 hφ_cont
  obtain ⟨hu_cont_cl, hu_fr⟩ :=
    perronSol_continuousOn_closure_and_eq_frontier hN hΩ.1 hΩ.2.2.1 hR₀ hext hφ_cont
  have hu_nn : ∀ x ∈ closure Ω, 0 ≤ u x := fun x hx => by
    have h1 := perronSol_mono hN hΩ.1 hΩ.2.2.1 hR₀ hext continuousOn_const hφ_cont hφ_nn x hx
    rwa [perronSol_const hN hΩ.1 hΩ.2.2.1 hR₀ hext 0 x hx] at h1
  let φ_z : E N → ℝ := fun x => fundSol N (x - z)
  let h_z : E N → ℝ := perronSol Ω φ_z
  let G_z : E N → ℝ := fun x => φ_z x - h_z x
  obtain ⟨hhz_cd, hhz_lap, _⟩ := perronSol_hasMVPOn hN hΩ.1 hΩ.2.2.1 hφz_cont_fr
  obtain ⟨hfs_cd, _, _, hfs_pderiv⟩ := fundSol_properties hN
  have hkey_ε : ∀ ε : ℝ, 0 < ε → 2 * ε ≤ ε₃ →
      c_N * I_N * u z ≤ (C₃ / ε) * ∫ x in {x ∈ Ω | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}, u x := by
    intro ε hε h2ε
    let η_ε : E N → ℝ := fun x => if x ∈ Ω then ramp (-ρ x / ε) else 0
    have hη_eq_Ω : ∀ x ∈ Ω, η_ε x = ramp (-ρ x / ε) := fun x hx => if_pos hx
    have hη_zero_small : ∀ x : E N, x ∈ Ω → -ρ x < ε → η_ε x = 0 := fun x hx hlt => by
      rw [hη_eq_Ω x hx]; exact hramp_le1 _ ((div_le_one hε).mpr hlt.le)
    have hη_cd : ContDiff ℝ 2 η_ε := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxΩ : x ∈ Ω
      · have hev : η_ε =ᶠ[𝓝 x] fun y => ramp (-ρ y / ε) := by
          filter_upwards [hΩ.1.mem_nhds hxΩ] with y hy; exact hη_eq_Ω y hy
        exact ((hramp_cd.comp (((hρ_cd.of_le (m := 2) (by decide)).neg).div_const ε)).contDiffAt).congr_of_eventuallyEq hev
      · by_cases hxcl : x ∈ closure Ω
        · have hxfr : x ∈ frontier Ω := by rw [frontier, hΩ.1.interior_eq]; exact ⟨hxcl, hxΩ⟩
          have hρx0 : ρ x = 0 := (hρ_fr x hxfr).1
          have hopen_sm : IsOpen {y : E N | -ρ y < ε} := isOpen_lt hρ_cd.continuous.neg continuous_const
          have hx_sm : x ∈ {y : E N | -ρ y < ε} := by dsimp; rw [hρx0, neg_zero]; exact hε
          have hev : η_ε =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [hopen_sm.mem_nhds hx_sm] with y hy
            by_cases hyΩ : y ∈ Ω
            · exact hη_zero_small y hyΩ hy
            · simp [η_ε, hyΩ]
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hev : η_ε =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
            have hyΩ : y ∉ Ω := fun h => hy (subset_closure h)
            simp [η_ε, hyΩ]
          exact contDiffAt_const.congr_of_eventuallyEq hev
    have hK_η_closed : IsClosed {x ∈ closure Ω | ε ≤ -ρ x} :=
      isClosed_closure.inter (isClosed_le continuous_const hρ_cd.continuous.neg)
    have hK_η_sub_Ω : {x ∈ closure Ω | ε ≤ -ρ x} ⊆ Ω := fun x hx => by
      by_contra hnot
      have hxfr : x ∈ frontier Ω := by rw [frontier, hΩ.1.interior_eq]; exact ⟨hx.1, hnot⟩
      have := (hρ_fr x hxfr).1
      linarith [hx.2]
    have hη_supp_sub : tsupport η_ε ⊆ {x ∈ closure Ω | ε ≤ -ρ x} := by
      refine closure_minimal (fun x hx => ?_) hK_η_closed
      by_contra hnot
      apply hx
      by_cases hxΩ : x ∈ Ω
      · have hlt : -ρ x < ε := by
          by_contra hge; push Not at hge; exact hnot ⟨subset_closure hxΩ, hge⟩
        exact hη_zero_small x hxΩ hlt
      · simp [η_ε, hxΩ]
    have hη_tsupp_Ω : tsupport η_ε ⊆ Ω := hη_supp_sub.trans hK_η_sub_Ω
    have hη_comp : HasCompactSupport η_ε :=
      HasCompactSupport.of_support_subset_isCompact
        (hΩ.2.2.1.isCompact_closure.of_isClosed_subset hK_η_closed fun _ h => h.1)
        (subset_closure.trans hη_supp_sub)
    have hη_z : η_ε z = 1 := by
      rw [hη_eq_Ω z hz]
      have hgt : 2 * ε₃ < -ρ z := by
        by_contra hle; push Not at hle
        exact hdisj_cb z hz hle (mem_closedBall_self hδ₁_pos.le)
      exact hramp_ge2 _ ((le_div_iff₀ hε).mpr (by linarith))
    let S_ε : Set (E N) := {x ∈ Ω | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε}
    have hS_ε_closed : IsClosed S_ε := by
      have hEq : S_ε = {x ∈ closure Ω | ε ≤ -ρ x ∧ -ρ x ≤ 2 * ε} := by
        ext x; constructor
        · exact fun h => ⟨subset_closure h.1, h.2⟩
        · exact fun h => ⟨hK_η_sub_Ω ⟨h.1, h.2.1⟩, h.2⟩
      rw [hEq]
      exact isClosed_closure.inter
        ((isClosed_le continuous_const hρ_cd.continuous.neg).inter
          (isClosed_le hρ_cd.continuous.neg continuous_const))
    have hS_ε_comp : IsCompact S_ε :=
      hΩ.2.2.1.isCompact_closure.of_isClosed_subset hS_ε_closed fun _ h => subset_closure h.1
    have hη_pderiv : ∀ (i : Fin N), ∀ x ∈ Ω,
        pderiv i η_ε x = -(1 / ε) * deriv ramp (-ρ x / ε) * pderiv i ρ x := by
      intro i x hx
      have hev : η_ε =ᶠ[𝓝 x] fun y => ramp (-ρ y / ε) := by
        filter_upwards [hΩ.1.mem_nhds hx] with y hy; exact hη_eq_Ω y hy
      have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
      have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
      have hpeq : pderiv i η_ε x = pderiv i (fun y => ramp (-ρ y / ε)) x := by
        unfold pderiv; apply Filter.EventuallyEq.deriv_eq
        exact hline.continuousAt.eventually (h0.symm ▸ hev)
      rw [hpeq]
      have hρ_diff : DifferentiableAt ℝ ρ x :=
        (hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero x
      have hd1 : HasDerivAt (fun t : ℝ => ρ (x + t • stdBasis i)) (pderiv i ρ x) 0 := by
        rw [pderiv_eq_fderiv hρ_diff i]; exact hasDerivAt_coordLine hρ_diff.hasFDerivAt i
      have hd2 : HasDerivAt (fun t : ℝ => -ρ (x + t • stdBasis i) / ε) (-pderiv i ρ x / ε) 0 :=
        hd1.neg.div_const ε
      have h0val : -ρ (x + (0 : ℝ) • stdBasis i) / ε = -ρ x / ε := by simp
      have hdr : HasDerivAt ramp (deriv ramp (-ρ x / ε)) (-ρ (x + (0 : ℝ) • stdBasis i) / ε) := by
        rw [h0val]; exact ((hramp_cd.of_le (by norm_num)).differentiable one_ne_zero _).hasDerivAt
      have hcomp := HasDerivAt.comp (0 : ℝ) hdr hd2
      change deriv (ramp ∘ fun t : ℝ => -ρ (x + t • stdBasis i) / ε) 0 = _
      rw [hcomp.deriv]; ring
    have hη_lap : ∀ x ∈ Ω,
        laplacian η_ε x =
          (1 / ε ^ 2) * deriv (deriv ramp) (-ρ x / ε) * (∑ i : Fin N, (pderiv i ρ x) ^ 2) -
            (1 / ε) * deriv ramp (-ρ x / ε) * laplacian ρ x := by
      intro x hx
      have hp2 : ∀ i : Fin N,
          pderiv i (pderiv i η_ε) x =
            (1 / ε ^ 2) * deriv (deriv ramp) (-ρ x / ε) * (pderiv i ρ x) ^ 2 -
              (1 / ε) * deriv ramp (-ρ x / ε) * pderiv i (pderiv i ρ) x := by
        intro i
        have hev : pderiv i η_ε =ᶠ[𝓝 x] fun y => -(1 / ε) * deriv ramp (-ρ y / ε) * pderiv i ρ y := by
          filter_upwards [hΩ.1.mem_nhds hx] with y hy; exact hη_pderiv i y hy
        have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
        have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
        have hpeq : pderiv i (pderiv i η_ε) x =
            pderiv i (fun y => -(1 / ε) * deriv ramp (-ρ y / ε) * pderiv i ρ y) x := by
          unfold pderiv; apply Filter.EventuallyEq.deriv_eq
          exact hline.continuousAt.eventually (h0.symm ▸ hev)
        rw [hpeq]
        have hρ_diff : DifferentiableAt ℝ ρ x :=
          (hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero x
        have hd_ρ : HasDerivAt (fun t : ℝ => -ρ (x + t • stdBasis i) / ε) (-pderiv i ρ x / ε) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => ρ (x + t • stdBasis i)) (pderiv i ρ x) 0 := by
            rw [pderiv_eq_fderiv hρ_diff i]; exact hasDerivAt_coordLine hρ_diff.hasFDerivAt i
          exact h1.neg.div_const ε
        have hramp_cd' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ramp := hramp_cd
        have hdr_cd1 : ContDiff ℝ 1 (deriv ramp) :=
          (contDiff_succ_iff_deriv.mp hramp_cd').2.2
        have h0val : -ρ (x + (0 : ℝ) • stdBasis i) / ε = -ρ x / ε := by simp
        have hdd : HasDerivAt (deriv ramp) (deriv (deriv ramp) (-ρ x / ε))
            (-ρ (x + (0 : ℝ) • stdBasis i) / ε) := by
          rw [h0val]; exact (hdr_cd1.differentiable one_ne_zero _).hasDerivAt
        have hd_A : HasDerivAt (fun t : ℝ => -(1 / ε) * deriv ramp (-ρ (x + t • stdBasis i) / ε))
            (-(1 / ε) * (deriv (deriv ramp) (-ρ x / ε) * (-pderiv i ρ x / ε))) 0 :=
          (HasDerivAt.comp (0 : ℝ) hdd hd_ρ).const_mul _
        have hp_cd1 : ContDiff ℝ 1 (pderiv i ρ) :=
          contDiffOn_univ.mp (contDiffOn_pderiv isOpen_univ (hρ_cd.of_le (m := 2) (by decide)).contDiffOn i)
        have hd_B : HasDerivAt (fun t : ℝ => pderiv i ρ (x + t • stdBasis i))
            (pderiv i (pderiv i ρ) x) 0 := by
          have hdiff := hp_cd1.differentiable one_ne_zero x
          rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
        have hmul : HasDerivAt
            (fun t : ℝ => -(1 / ε) * deriv ramp (-ρ (x + t • stdBasis i) / ε) * pderiv i ρ (x + t • stdBasis i))
            ((-(1 / ε) * (deriv (deriv ramp) (-ρ x / ε) * (-pderiv i ρ x / ε))) *
              pderiv i ρ (x + (0 : ℝ) • stdBasis i) +
              (-(1 / ε) * deriv ramp (-ρ (x + (0 : ℝ) • stdBasis i) / ε)) *
                pderiv i (pderiv i ρ) x) 0 := hd_A.mul hd_B
        change deriv (fun t : ℝ => -(1 / ε) * deriv ramp (-ρ (x + t • stdBasis i) / ε) *
          pderiv i ρ (x + t • stdBasis i)) 0 = _
        rw [hmul.deriv]
        simp only [zero_smul, add_zero]
        ring
      simp only [laplacian, hp2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hη_der_zero_off : ∀ x ∈ Ω, x ∉ S_ε →
        (∀ i : Fin N, pderiv i η_ε x = 0) ∧ laplacian η_ε x = 0 := fun x hx hnot => by
      have hnot_Icc : -ρ x / ε ∉ Set.Icc (1 : ℝ) 2 := fun hm =>
        hnot ⟨hx, by linarith [(le_div_iff₀ hε).mp hm.1], (div_le_iff₀ hε).mp hm.2⟩
      obtain ⟨hd1, hd2⟩ := hramp_der_zero (-ρ x / ε) hnot_Icc
      refine ⟨fun i => by rw [hη_pderiv i x hx, hd1]; ring,
        by rw [hη_lap x hx, hd1, hd2]; ring⟩
    have hη_der_bdd : ∀ x ∈ S_ε,
        (∀ i : Fin N, |pderiv i η_ε x| ≤ C_η1 / ε) ∧ |laplacian η_ε x| ≤ C_η2 / ε ^ 2 := by
      intro x hx
      have hρb := hρ_bounds x (subset_closure hx.1)
      have hpρ_le : ∀ i : Fin N, |pderiv i ρ x| ≤ M_ρ := fun i => by
        have hdiff := (hρ_cd.of_le (m := 1) (by decide)).differentiable one_ne_zero x
        rw [pderiv_eq_fderiv hdiff i, ← Real.norm_eq_abs]
        calc ‖fderiv ℝ ρ x (stdBasis i)‖ ≤ ‖fderiv ℝ ρ x‖ * ‖stdBasis i‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ ρ x‖ := by rw [norm_stdBasis, mul_one]
          _ ≤ M_ρ := hρb.1
      have hrdb := hramp_der_bdd (-ρ x / ε)
      refine ⟨fun i => ?_, ?_⟩
      · rw [hη_pderiv i x hx.1, abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hε)]
        calc (1 / ε) * |deriv ramp (-ρ x / ε)| * |pderiv i ρ x|
            ≤ (1 / ε) * M_r * M_ρ := by
              have h1 := mul_le_mul hrdb.1 (hpρ_le i) (abs_nonneg _) hM_r_pos.le
              have h2 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hε).le
              linarith
          _ = C_η1 / ε := by dsimp only [C_η1]; ring
      · rw [hη_lap x hx.1]
        have hsum_sq : |∑ i : Fin N, (pderiv i ρ x) ^ 2| ≤ (N : ℝ) * M_ρ ^ 2 := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          calc ∑ i : Fin N, (pderiv i ρ x) ^ 2
              ≤ ∑ _ : Fin N, M_ρ ^ 2 := Finset.sum_le_sum fun i _ => by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpρ_le i) 2
            _ = (N : ℝ) * M_ρ ^ 2 := by simp
        have h1 : |(1 / ε ^ 2) * deriv (deriv ramp) (-ρ x / ε) * (∑ i : Fin N, (pderiv i ρ x) ^ 2)| ≤
            (M_r * ((N : ℝ) * M_ρ ^ 2)) / ε ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε))]
          have hm := mul_le_mul hrdb.2 hsum_sq (abs_nonneg _) hM_r_pos.le
          have hm2 := mul_le_mul_of_nonneg_left hm (one_div_pos.mpr (sq_pos_of_pos hε)).le
          have heq1 : (1 / ε ^ 2) * (M_r * ((N : ℝ) * M_ρ ^ 2)) = (M_r * ((N : ℝ) * M_ρ ^ 2)) / ε ^ 2 := by ring
          rw [mul_assoc]; linarith
        have h2 : |(1 / ε) * deriv ramp (-ρ x / ε) * laplacian ρ x| ≤ (M_r * M_ρ * ε₃) / ε ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
          have hm := mul_le_mul hrdb.1 hρb.2 (abs_nonneg _) hM_r_pos.le
          have hm2 := mul_le_mul_of_nonneg_left hm (one_div_pos.mpr hε).le
          have hε_le : ε ≤ ε₃ := by linarith
          have hstep : (1 / ε) * (M_r * M_ρ) = (M_r * M_ρ * ε) / ε ^ 2 := by
            field_simp [hε.ne']
          have hstep2 : (M_r * M_ρ * ε) / ε ^ 2 ≤ (M_r * M_ρ * ε₃) / ε ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε_le (by positivity)) (sq_nonneg ε)
          linarith
        have htri := abs_sub ((1 / ε ^ 2) * deriv (deriv ramp) (-ρ x / ε) *
          (∑ i : Fin N, (pderiv i ρ x) ^ 2)) ((1 / ε) * deriv ramp (-ρ x / ε) * laplacian ρ x)
        calc |(1 / ε ^ 2) * deriv (deriv ramp) (-ρ x / ε) * (∑ i : Fin N, (pderiv i ρ x) ^ 2) -
              (1 / ε) * deriv ramp (-ρ x / ε) * laplacian ρ x|
            ≤ (M_r * ((N : ℝ) * M_ρ ^ 2)) / ε ^ 2 + (M_r * M_ρ * ε₃) / ε ^ 2 := by linarith
          _ = C_η2 / ε ^ 2 := by dsimp only [C_η2]; ring
    have hibp_r : ∀ r : ℝ, 0 < r →
        (∫ x : E N, (-laplacian (fundSolReg N r) (x - z)) * (η_ε x * u x)) =
          ∫ x in S_ε, u x * (laplacian η_ε x * (fundSolReg N r (x - z) - h_z x) +
            2 * ∑ i : Fin N, pderiv i η_ε x * (pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x)) := by
      intro r hr
      obtain ⟨hfr_cd, _, _⟩ := fundSolReg_properties hN hr
      let g_r : E N → ℝ := fun x => fundSolReg N r (x - z) - h_z x
      let v_r : E N → ℝ := fun x => if x ∈ Ω then η_ε x * g_r x else 0
      have hv_eq_Ω : ∀ x ∈ Ω, v_r x = η_ε x * g_r x := fun x hx => if_pos hx
      have hv_cd : ContDiff ℝ 2 v_r := by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hxΩ : x ∈ Ω
        · have hev : v_r =ᶠ[𝓝 x] fun y => η_ε y * g_r y := by
            filter_upwards [hΩ.1.mem_nhds hxΩ] with y hy; exact hv_eq_Ω y hy
          have hgr_at : ContDiffAt ℝ 2 g_r x :=
            ((hfr_cd.comp (contDiff_id.sub contDiff_const)).contDiffAt).sub
              (hhz_cd.contDiffAt (hΩ.1.mem_nhds hxΩ))
          exact (hη_cd.contDiffAt.mul hgr_at).congr_of_eventuallyEq hev
        · have hnot : x ∉ tsupport η_ε := fun hm => hxΩ (hη_tsupp_Ω hm)
          have hev : v_r =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport η_ε).isOpen_compl.mem_nhds hnot] with y hy
            have h0 : η_ε y = 0 := image_eq_zero_of_notMem_tsupport hy
            simp [v_r, h0]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hv_supp_sub : tsupport v_r ⊆ tsupport η_ε := by
        refine closure_minimal (fun x hx => ?_) (isClosed_tsupport η_ε)
        by_contra hnot
        exact hx (by simp [v_r, image_eq_zero_of_notMem_tsupport hnot])
      have hv_comp : HasCompactSupport v_r :=
        HasCompactSupport.of_support_subset_isCompact hη_comp (subset_closure.trans hv_supp_sub)
      have hv_supp_Ω : tsupport v_r ⊆ Ω := hv_supp_sub.trans hη_tsupp_Ω
      have h0_ibp : ∫ x : E N, u x * laplacian v_r x = 0 := by
        rw [← box_ibp_laplacian hΩ.1 hu_cd hv_cd hv_comp hv_supp_Ω]
        refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Pi.zero_apply]
        by_cases hxΩ : x ∈ Ω
        · rw [hu_lap x hxΩ, zero_mul]
        · have hnot : x ∉ tsupport v_r := fun hm => hxΩ (hv_supp_Ω hm)
          have hv0 : v_r x = 0 := image_eq_zero_of_notMem_tsupport hnot
          rw [hv0, mul_zero]
      have hlap_vr : ∀ x : E N, u x * laplacian v_r x =
          S_ε.indicator (fun y => u y * (laplacian η_ε y * (fundSolReg N r (y - z) - h_z y) +
            2 * ∑ i : Fin N, pderiv i η_ε y * (pderiv i (fundSolReg N r) (y - z) - pderiv i h_z y))) x -
          (-laplacian (fundSolReg N r) (x - z)) * (η_ε x * u x) := by
        intro x
        by_cases hxΩ : x ∈ Ω
        · have hev_v : v_r =ᶠ[𝓝 x] fun y => η_ε y * g_r y := by
            filter_upwards [hΩ.1.mem_nhds hxΩ] with y hy; exact hv_eq_Ω y hy
          have hlap_eq : laplacian v_r x = laplacian (fun y => η_ε y * g_r y) x := by
            have hp2 : ∀ i : Fin N, pderiv i (pderiv i v_r) x =
                pderiv i (pderiv i (fun y => η_ε y * g_r y)) x := fun i => by
              have hp1 : pderiv i v_r =ᶠ[𝓝 x] pderiv i (fun y => η_ε y * g_r y) := by
                filter_upwards [hΩ.1.mem_nhds hxΩ] with y hy
                unfold pderiv; apply Filter.EventuallyEq.deriv_eq
                have hline : Continuous (fun t : ℝ => y + t • stdBasis i) := by fun_prop
                have h0 : y + (0 : ℝ) • stdBasis i = y := by simp
                have hev_y : v_r =ᶠ[𝓝 y] fun w => η_ε w * g_r w := by
                  filter_upwards [hΩ.1.mem_nhds hy] with w hw; exact hv_eq_Ω w hw
                exact hline.continuousAt.eventually (h0.symm ▸ hev_y)
              change deriv (fun t : ℝ => pderiv i v_r (x + t • stdBasis i)) 0 =
                deriv (fun t : ℝ => pderiv i (fun y => η_ε y * g_r y) (x + t • stdBasis i)) 0
              have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
              have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
              apply Filter.EventuallyEq.deriv_eq
              exact hline.continuousAt.eventually (h0.symm ▸ hp1)
            simp only [laplacian, hp2]
          have hgr_cd : ContDiffOn ℝ 2 g_r Ω :=
            (hfr_cd.comp (contDiff_id.sub contDiff_const)).contDiffOn.sub hhz_cd
          rw [hlap_eq, laplacian_mul hΩ.1 hη_cd.contDiffOn hgr_cd hxΩ]
          have hp_gr : ∀ i : Fin N, pderiv i g_r x =
              pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x := fun i => by
            have hd1 : HasDerivAt (fun t : ℝ => fundSolReg N r ((x + t • stdBasis i) - z))
                (pderiv i (fundSolReg N r) (x - z)) 0 := by
              have hfn : (fun t : ℝ => fundSolReg N r ((x + t • stdBasis i) - z)) =
                  fun t => fundSolReg N r ((x - z) + t • stdBasis i) := by
                funext t; congr 1; abel
              rw [hfn]
              have hdiff := (hfr_cd.of_le (by norm_num)).differentiable one_ne_zero (x - z)
              rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
            have hd2 : HasDerivAt (fun t : ℝ => h_z (x + t • stdBasis i)) (pderiv i h_z x) 0 := by
              have hdiff := ((hhz_cd.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
                (hΩ.1.mem_nhds hxΩ)
              rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
            exact (hd1.sub hd2).deriv
          have hlap_gr : laplacian g_r x = laplacian (fundSolReg N r) (x - z) := by
            have hp2_gr : ∀ i : Fin N, pderiv i (pderiv i g_r) x =
                pderiv i (pderiv i (fundSolReg N r)) (x - z) - pderiv i (pderiv i h_z) x := fun i => by
              have hp1_ev : pderiv i g_r =ᶠ[𝓝 x]
                  fun y => pderiv i (fundSolReg N r) (y - z) - pderiv i h_z y := by
                filter_upwards [hΩ.1.mem_nhds hxΩ] with y hy
                have hd1 : HasDerivAt (fun t : ℝ => fundSolReg N r ((y + t • stdBasis i) - z))
                    (pderiv i (fundSolReg N r) (y - z)) 0 := by
                  have hfn : (fun t : ℝ => fundSolReg N r ((y + t • stdBasis i) - z)) =
                      fun t => fundSolReg N r ((y - z) + t • stdBasis i) := by
                    funext t; congr 1; abel
                  rw [hfn]
                  have hdiff := (hfr_cd.of_le (by norm_num)).differentiable one_ne_zero (y - z)
                  rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
                have hd2 : HasDerivAt (fun t : ℝ => h_z (y + t • stdBasis i)) (pderiv i h_z y) 0 := by
                  have hdiff := ((hhz_cd.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
                    (hΩ.1.mem_nhds hy)
                  rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
                exact (hd1.sub hd2).deriv
              have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
              have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
              have hpeq : pderiv i (pderiv i g_r) x =
                  pderiv i (fun y => pderiv i (fundSolReg N r) (y - z) - pderiv i h_z y) x := by
                unfold pderiv; apply Filter.EventuallyEq.deriv_eq
                exact hline.continuousAt.eventually (h0.symm ▸ hp1_ev)
              rw [hpeq]
              have hp_fr_cd : ContDiff ℝ 1 (pderiv i (fundSolReg N r)) :=
                contDiffOn_univ.mp (contDiffOn_pderiv isOpen_univ hfr_cd.contDiffOn i)
              have hd1 : HasDerivAt (fun t : ℝ => pderiv i (fundSolReg N r) ((x + t • stdBasis i) - z))
                  (pderiv i (pderiv i (fundSolReg N r)) (x - z)) 0 := by
                have hfn : (fun t : ℝ => pderiv i (fundSolReg N r) ((x + t • stdBasis i) - z)) =
                    fun t => pderiv i (fundSolReg N r) ((x - z) + t • stdBasis i) := by
                  funext t; congr 1; abel
                rw [hfn]
                have hdiff := hp_fr_cd.differentiable one_ne_zero (x - z)
                rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
              have hd2 : HasDerivAt (fun t : ℝ => pderiv i h_z (x + t • stdBasis i))
                  (pderiv i (pderiv i h_z) x) 0 := by
                have hp_hz_cd := contDiffOn_pderiv hΩ.1 hhz_cd i
                have hdiff := (hp_hz_cd.differentiableOn one_ne_zero).differentiableAt (hΩ.1.mem_nhds hxΩ)
                rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
              exact (hd1.sub hd2).deriv
            simp only [laplacian, hp2_gr, Finset.sum_sub_distrib]
            have := hhz_lap x hxΩ
            dsimp only [laplacian] at this
            linarith
          simp_rw [hp_gr]
          rw [hlap_gr]
          by_cases hxS : x ∈ S_ε
          · rw [Set.indicator_of_mem hxS]; dsimp only [g_r]; ring
          · rw [Set.indicator_of_notMem hxS]
            obtain ⟨hpd0, hlap0⟩ := hη_der_zero_off x hxΩ hxS
            simp_rw [hpd0, zero_mul, Finset.sum_const_zero]
            rw [hlap0]; ring
        · have hx_notS : x ∉ S_ε := fun hm => hxΩ hm.1
          have hnot_v : x ∉ tsupport v_r := fun hm => hxΩ (hv_supp_Ω hm)
          have hnot_η : x ∉ tsupport η_ε := fun hm => hxΩ (hη_tsupp_Ω hm)
          have hlap_vr0 : laplacian v_r x = 0 := by
            have hp2 : ∀ i : Fin N, pderiv i (pderiv i v_r) x = 0 := fun i => by
              have hopen_c := (isClosed_tsupport v_r).isOpen_compl
              have hp1 : pderiv i v_r =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
                filter_upwards [hopen_c.mem_nhds hnot_v] with y hy
                unfold pderiv
                have hline : Continuous (fun t : ℝ => y + t • stdBasis i) := by fun_prop
                have h0 : y + (0 : ℝ) • stdBasis i = y := by simp
                have hev' : (fun t : ℝ => v_r (y + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
                  filter_upwards [hline.continuousAt.eventually (h0.symm ▸ hopen_c.mem_nhds hy)] with t ht
                  exact image_eq_zero_of_notMem_tsupport ht
                rw [hev'.deriv_eq, deriv_const]
              change deriv (fun t : ℝ => pderiv i v_r (x + t • stdBasis i)) 0 = 0
              have hline : Continuous (fun t : ℝ => x + t • stdBasis i) := by fun_prop
              have h0 : x + (0 : ℝ) • stdBasis i = x := by simp
              have hev2 : (fun t : ℝ => pderiv i v_r (x + t • stdBasis i)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
                filter_upwards [hline.continuousAt.eventually (h0.symm ▸ hp1)] with t ht
                exact ht
              rw [hev2.deriv_eq, deriv_const]
            simp [laplacian, hp2]
          rw [hlap_vr0, Set.indicator_of_notMem hx_notS, image_eq_zero_of_notMem_tsupport hnot_η]
          ring
      have hterm1_int : Integrable (S_ε.indicator (fun y => u y * (laplacian η_ε y *
          (fundSolReg N r (y - z) - h_z y) +
          2 * ∑ i : Fin N, pderiv i η_ε y * (pderiv i (fundSolReg N r) (y - z) - pderiv i h_z y))))
          volume := by
        have hS_sub_Ω : S_ε ⊆ Ω := fun _ h => h.1
        have hcont_S : ContinuousOn (fun y => u y * (laplacian η_ε y *
            (fundSolReg N r (y - z) - h_z y) +
            2 * ∑ i : Fin N, pderiv i η_ε y * (pderiv i (fundSolReg N r) (y - z) - pderiv i h_z y)))
            S_ε := by
          have h1 : ContinuousOn (laplacian η_ε) S_ε := by
            refine continuousOn_finsetSum _ fun i _ => ?_
            exact (contDiffOn_pderiv isOpen_univ (contDiffOn_pderiv isOpen_univ hη_cd.contDiffOn i) i).continuousOn.mono
              (Set.subset_univ _)
          have h2 : ContinuousOn (fun y => fundSolReg N r (y - z) - h_z y) S_ε :=
            (hfr_cd.continuous.comp (continuous_id.sub continuous_const)).continuousOn.sub
              (hhz_cd.continuousOn.mono hS_sub_Ω)
          have h3 : ContinuousOn (fun y => ∑ i : Fin N, pderiv i η_ε y *
              (pderiv i (fundSolReg N r) (y - z) - pderiv i h_z y)) S_ε := by
            refine continuousOn_finsetSum _ fun i _ => ?_
            refine ((contDiffOn_pderiv isOpen_univ hη_cd.contDiffOn i).continuousOn.mono (Set.subset_univ _)).mul ?_
            have hp_fr_c : Continuous (pderiv i (fundSolReg N r)) :=
              continuousOn_univ.mp (contDiffOn_pderiv isOpen_univ hfr_cd.contDiffOn i).continuousOn
            exact (hp_fr_c.comp (continuous_id.sub continuous_const)).continuousOn.sub
              ((contDiffOn_pderiv hΩ.1 hhz_cd i).continuousOn.mono hS_sub_Ω)
          exact (hu_cd.continuousOn.mono hS_sub_Ω).mul ((h1.mul h2).add (continuousOn_const.mul h3))
        exact (hcont_S.integrableOn_compact hS_ε_comp).integrable_indicator hS_ε_closed.measurableSet
      have hterm2_int : Integrable (fun x : E N =>
          (-laplacian (fundSolReg N r) (x - z)) * (η_ε x * u x)) volume := by
        have hlap_fr_c : Continuous (fun x : E N => -laplacian (fundSolReg N r) (x - z)) := by
          have h1 : Continuous (laplacian (fundSolReg N r)) := by
            refine continuous_finsetSum _ fun i _ => ?_
            exact continuousOn_univ.mp
              (contDiffOn_pderiv isOpen_univ (contDiffOn_pderiv isOpen_univ hfr_cd.contDiffOn i) i).continuousOn
          exact (h1.comp (continuous_id.sub continuous_const)).neg
        have hηu_c : Continuous (fun x : E N => η_ε x * u x) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hxΩ : x ∈ Ω
          · exact hη_cd.continuous.continuousAt.mul (hu_cd.continuousOn.continuousAt (hΩ.1.mem_nhds hxΩ))
          · have hnot : x ∉ tsupport η_ε := fun hm => hxΩ (hη_tsupp_Ω hm)
            have hev : (fun y => η_ε y * u y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              filter_upwards [(isClosed_tsupport η_ε).isOpen_compl.mem_nhds hnot] with y hy
              simp [image_eq_zero_of_notMem_tsupport hy]
            exact continuousAt_const.congr hev.symm
        have hηu_comp : HasCompactSupport (fun x : E N =>
            (-laplacian (fundSolReg N r) (x - z)) * (η_ε x * u x)) :=
          HasCompactSupport.of_support_subset_isCompact hη_comp fun x hx => by
            by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
        exact (hlap_fr_c.mul hηu_c).integrable_of_hasCompactSupport hηu_comp
      have hint_eq := MeasureTheory.integral_congr_ae (μ := volume) (Filter.Eventually.of_forall hlap_vr)
      rw [h0_ibp, MeasureTheory.integral_sub hterm1_int hterm2_int,
        MeasureTheory.integral_indicator hS_ε_closed.measurableSet] at hint_eq
      linarith
    have hηu_cont : Continuous (fun x : E N => η_ε x * u x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxΩ : x ∈ Ω
      · exact hη_cd.continuous.continuousAt.mul (hu_cd.continuousOn.continuousAt (hΩ.1.mem_nhds hxΩ))
      · have hnot : x ∉ tsupport η_ε := fun hm => hxΩ (hη_tsupp_Ω hm)
        have hev : (fun y => η_ε y * u y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport η_ε).isOpen_compl.mem_nhds hnot] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact continuousAt_const.congr hev.symm
    have hηu_comp : HasCompactSupport (fun x : E N => η_ε x * u x) :=
      HasCompactSupport.of_support_subset_isCompact hη_comp fun x hx => by
        by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])
    have hlhs_tend : Filter.Tendsto
        (fun r : ℝ => ∫ x : E N, (-laplacian (fundSolReg N r) (x - z)) * (η_ε x * u x))
        (𝓝[>] (0 : ℝ)) (𝓝 (c_N * I_N * u z)) := by
      have h1 := happrox z (fun x => η_ε x * u x) hηu_cont hηu_comp
      rwa [hη_z, one_mul] at h1
    have hS_dist_z : ∀ x ∈ S_ε, δ₁ < ‖x - z‖ := fun x hx => by
      have hnot := hdisj_cb x hx.1 (by linarith [hx.2.2])
      simpa [mem_closedBall, dist_eq_norm, not_le] using hnot
    have hrhs_tend : Filter.Tendsto
        (fun r : ℝ => ∫ x in S_ε, u x * (laplacian η_ε x * (fundSolReg N r (x - z) - h_z x) +
          2 * ∑ i : Fin N, pderiv i η_ε x * (pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ x in S_ε, u x * (laplacian η_ε x * G_z x +
          2 * ∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x))) := by
      obtain ⟨Mu, hMu⟩ := hS_ε_comp.exists_bound_of_continuousOn (hu_cont_cl.mono fun _ h => subset_closure h.1)
      obtain ⟨Mhz, hMhz⟩ := hS_ε_comp.exists_bound_of_continuousOn (hhz_cd.continuousOn.mono fun _ h => h.1)
      obtain ⟨Mx, hMx⟩ := hS_ε_comp.exists_bound_of_continuousOn
        (continuous_id.sub continuous_const).norm.continuousOn
      have hphz_bdd : ∃ Mph : ℝ, ∀ i : Fin N, ∀ x ∈ S_ε, |pderiv i h_z x| ≤ Mph := by
        have hi_bdd : ∀ i : Fin N, ∃ B : ℝ, ∀ x ∈ S_ε, |pderiv i h_z x| ≤ B := fun i => by
          obtain ⟨B, hB⟩ := hS_ε_comp.exists_bound_of_continuousOn
            ((contDiffOn_pderiv hΩ.1 hhz_cd i).continuousOn.mono fun _ h => h.1)
          exact ⟨B, fun x hx => by simpa [Real.norm_eq_abs] using hB x hx⟩
        choose B hB using hi_bdd
        exact ⟨∑ i : Fin N, max (B i) 0, fun i x hx =>
          (hB i x hx).trans ((le_max_left (B i) 0).trans
            (Finset.single_le_sum (fun j _ => le_max_right (B j) 0) (Finset.mem_univ i)))⟩
      obtain ⟨Mph, hMph⟩ := hphz_bdd
      let B_fr : ℝ := max (|-(1 / 2 : ℝ) * Real.log (δ₁ ^ 2)| + |-(1 / 2 : ℝ) * Real.log ((max Mx 0) ^ 2 + 1)|)
        ((δ₁ ^ 2) ^ ((2 - (N : ℝ)) / 2))
      let B_dfr : ℝ := |fundSolGradConst N| * max Mx 0 * (δ₁ ^ 2) ^ (-((N : ℝ)) / 2)
      let B_dom : ℝ := max Mu 0 * ((C_η2 / ε ^ 2) * (max B_fr 0 + max Mhz 0) +
        2 * (N : ℝ) * (C_η1 / ε) * (max B_dfr 0 + max Mph 0))
      have hvol_S_lt : (volume : Measure (E N)) S_ε < ⊤ := hS_ε_comp.measure_lt_top
      have _ : IsFiniteMeasure ((volume : Measure (E N)).restrict S_ε) := ⟨by simpa using hvol_S_lt⟩
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B_dom) ?_ ?_
        (integrable_const B_dom) ?_
      · filter_upwards [self_mem_nhdsWithin] with r hr
        obtain ⟨hfr_cd, _, _⟩ := fundSolReg_properties hN hr
        have hS_sub_Ω : S_ε ⊆ Ω := fun _ h => h.1
        have hcont_S : ContinuousOn (fun y => u y * (laplacian η_ε y *
            (fundSolReg N r (y - z) - h_z y) +
            2 * ∑ i : Fin N, pderiv i η_ε y * (pderiv i (fundSolReg N r) (y - z) - pderiv i h_z y)))
            S_ε := by
          have h1 : ContinuousOn (laplacian η_ε) S_ε :=
            continuousOn_finsetSum _ fun i _ =>
              (contDiffOn_pderiv isOpen_univ (contDiffOn_pderiv isOpen_univ hη_cd.contDiffOn i) i).continuousOn.mono
                (Set.subset_univ _)
          have h2 : ContinuousOn (fun y => fundSolReg N r (y - z) - h_z y) S_ε :=
            (hfr_cd.continuous.comp (continuous_id.sub continuous_const)).continuousOn.sub
              (hhz_cd.continuousOn.mono hS_sub_Ω)
          have h3 : ContinuousOn (fun y => ∑ i : Fin N, pderiv i η_ε y *
              (pderiv i (fundSolReg N r) (y - z) - pderiv i h_z y)) S_ε :=
            continuousOn_finsetSum _ fun i _ =>
              ((contDiffOn_pderiv isOpen_univ hη_cd.contDiffOn i).continuousOn.mono (Set.subset_univ _)).mul
                (((continuousOn_univ.mp (contDiffOn_pderiv isOpen_univ hfr_cd.contDiffOn i).continuousOn).comp
                  (continuous_id.sub continuous_const)).continuousOn.sub
                  ((contDiffOn_pderiv hΩ.1 hhz_cd i).continuousOn.mono hS_sub_Ω))
          exact (hu_cd.continuousOn.mono hS_sub_Ω).mul ((h1.mul h2).add (continuousOn_const.mul h3))
        exact hcont_S.aestronglyMeasurable hS_ε_closed.measurableSet
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
        obtain ⟨_, _, hfr_pd⟩ := fundSolReg_properties hN hr.1
        refine ae_restrict_of_forall_mem hS_ε_closed.measurableSet fun x hx => ?_
        have hx_δ : δ₁ < ‖x - z‖ := hS_dist_z x hx
        have hxn_le : ‖x - z‖ ≤ max Mx 0 :=
          (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hMx x hx : ‖x - z‖ ≤ Mx).trans
            (le_max_left Mx 0)
        have hsq_lo : δ₁ ^ 2 ≤ ‖x - z‖ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg r]
        have hsq_hi : ‖x - z‖ ^ 2 + r ^ 2 ≤ (max Mx 0) ^ 2 + 1 := by
          have h1 : ‖x - z‖ ^ 2 ≤ (max Mx 0) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn_le 2
          have h2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
          linarith
        have hfr_le : |fundSolReg N r (x - z)| ≤ max B_fr 0 := by
          have h1 : |fundSolReg N r (x - z)| ≤ B_fr := by
            unfold fundSolReg
            split_ifs with hN2
            · have hlo := Real.log_le_log (sq_pos_of_pos hδ₁_pos) hsq_lo
              have hhi := Real.log_le_log (by nlinarith [sq_pos_of_pos hr.1, sq_nonneg ‖x - z‖]) hsq_hi
              have habs : |-(1 / 2 : ℝ) * Real.log (‖x - z‖ ^ 2 + r ^ 2)| ≤
                  |-(1 / 2 : ℝ) * Real.log (δ₁ ^ 2)| +
                    |-(1 / 2 : ℝ) * Real.log ((max Mx 0) ^ 2 + 1)| := by
                rw [abs_le]
                exact ⟨by linarith [neg_abs_le (-(1 / 2 : ℝ) * Real.log ((max Mx 0) ^ 2 + 1)),
                  abs_nonneg (-(1 / 2 : ℝ) * Real.log (δ₁ ^ 2))],
                  by linarith [le_abs_self (-(1 / 2 : ℝ) * Real.log (δ₁ ^ 2)),
                    abs_nonneg (-(1 / 2 : ℝ) * Real.log ((max Mx 0) ^ 2 + 1))]⟩
              exact habs.trans (le_max_left _ _)
            · have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
              rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
              exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ₁_pos) hsq_lo (by linarith)).trans
                (le_max_right _ _)
          exact h1.trans (le_max_left B_fr 0)
        have hdfr_le : ∀ i : Fin N, |pderiv i (fundSolReg N r) (x - z)| ≤ max B_dfr 0 := fun i => by
          rw [hfr_pd i (x - z), abs_mul, abs_mul, abs_neg,
            abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          have hxi : |(x - z) i| ≤ max Mx 0 :=
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) i : |(x - z) i| ≤ ‖x - z‖).trans hxn_le
          have hpow : (‖x - z‖ ^ 2 + r ^ 2) ^ (-((N : ℝ)) / 2) ≤ (δ₁ ^ 2) ^ (-((N : ℝ)) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ₁_pos) hsq_lo (by
              have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith)
          have h1 : |fundSolGradConst N| * |(x - z) i| * (‖x - z‖ ^ 2 + r ^ 2) ^ (-((N : ℝ)) / 2) ≤ B_dfr := by
            dsimp only [B_dfr]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hxi (abs_nonneg _)) hpow
              (Real.rpow_nonneg (by positivity) _) (mul_nonneg (abs_nonneg _) (le_max_right Mx 0))
          exact h1.trans (le_max_left B_dfr 0)
        have hηb := hη_der_bdd x hx
        have hu_le : |u x| ≤ max Mu 0 :=
          (by simpa [Real.norm_eq_abs] using hMu x hx : |u x| ≤ Mu).trans (le_max_left Mu 0)
        have hhz_le : |h_z x| ≤ max Mhz 0 :=
          (by simpa [Real.norm_eq_abs] using hMhz x hx : |h_z x| ≤ Mhz).trans (le_max_left Mhz 0)
        have hsum_le : |∑ i : Fin N, pderiv i η_ε x * (pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x)| ≤
            (N : ℝ) * ((C_η1 / ε) * (max B_dfr 0 + max Mph 0)) := by
          calc |∑ i : Fin N, pderiv i η_ε x * (pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x)|
              ≤ ∑ i : Fin N, |pderiv i η_ε x * (pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin N, (C_η1 / ε) * (max B_dfr 0 + max Mph 0) := Finset.sum_le_sum fun i _ => by
                rw [abs_mul]
                have hdiff : |pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x| ≤
                    max B_dfr 0 + max Mph 0 :=
                  (abs_sub _ _).trans (add_le_add (hdfr_le i) ((hMph i x hx).trans (le_max_left Mph 0)))
                exact mul_le_mul (hηb.1 i) hdiff (abs_nonneg _) (by positivity)
            _ = (N : ℝ) * ((C_η1 / ε) * (max B_dfr 0 + max Mph 0)) := by simp
        rw [Real.norm_eq_abs, abs_mul]
        have hinner : |laplacian η_ε x * (fundSolReg N r (x - z) - h_z x) +
            2 * ∑ i : Fin N, pderiv i η_ε x * (pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x)| ≤
            (C_η2 / ε ^ 2) * (max B_fr 0 + max Mhz 0) +
              2 * (N : ℝ) * (C_η1 / ε) * (max B_dfr 0 + max Mph 0) := by
          have ht1 : |laplacian η_ε x * (fundSolReg N r (x - z) - h_z x)| ≤
              (C_η2 / ε ^ 2) * (max B_fr 0 + max Mhz 0) := by
            rw [abs_mul]
            exact mul_le_mul hηb.2 ((abs_sub _ _).trans (add_le_add hfr_le hhz_le))
              (abs_nonneg _) (by positivity)
          have ht2 : |2 * ∑ i : Fin N, pderiv i η_ε x *
              (pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x)| ≤
              2 * (N : ℝ) * (C_η1 / ε) * (max B_dfr 0 + max Mph 0) := by
            rw [abs_mul, abs_of_pos two_pos]; linarith
          exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
        exact mul_le_mul hu_le hinner (abs_nonneg _) (le_max_right Mu 0)
      · refine ae_restrict_of_forall_mem hS_ε_closed.measurableSet fun x hx => ?_
        have hxz_ne : x - z ≠ 0 := sub_ne_zero.mpr (fun heq => by
          have := hS_dist_z x hx; rw [heq, sub_self, norm_zero] at this; linarith)
        have hsq_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxz_ne)
        have htend_sq : Filter.Tendsto (fun r : ℝ => ‖x - z‖ ^ 2 + r ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 (‖x - z‖ ^ 2)) := by
          have h1 : Filter.Tendsto (fun r : ℝ => ‖x - z‖ ^ 2 + r ^ 2)
              (𝓝[>] (0 : ℝ)) (𝓝 (‖x - z‖ ^ 2 + (0 : ℝ) ^ 2)) :=
            tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2)
          simpa using h1
        have htend_fr : Filter.Tendsto (fun r : ℝ => fundSolReg N r (x - z))
            (𝓝[>] (0 : ℝ)) (𝓝 (fundSol N (x - z))) := by
          unfold fundSolReg fundSol
          split_ifs with hN2
          · exact tendsto_const_nhds.mul ((Real.continuousAt_log hsq_pos.ne').tendsto.comp htend_sq)
          · exact (Real.continuousAt_rpow_const _ _ (Or.inl hsq_pos.ne')).tendsto.comp htend_sq
        have htend_pd : ∀ i : Fin N, Filter.Tendsto (fun r : ℝ => pderiv i (fundSolReg N r) (x - z))
            (𝓝[>] (0 : ℝ)) (𝓝 (pderiv i (fundSol N) (x - z))) := fun i => by
          rw [hfs_pderiv i (x - z) hxz_ne]
          have h1 : Filter.Tendsto (fun r : ℝ => -(fundSolGradConst N) * (x - z) i *
              (‖x - z‖ ^ 2 + r ^ 2) ^ (-((N : ℝ)) / 2))
              (𝓝[>] (0 : ℝ)) (𝓝 (-(fundSolGradConst N) * (x - z) i *
                (‖x - z‖ ^ 2) ^ (-((N : ℝ)) / 2))) :=
            tendsto_const_nhds.mul
              ((Real.continuousAt_rpow_const _ _ (Or.inl hsq_pos.ne')).tendsto.comp htend_sq)
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact ((fundSolReg_properties hN hr).2.2 i (x - z)).symm
        have hp_G : ∀ i : Fin N, pderiv i (fundSol N) (x - z) - pderiv i h_z x = pderiv i G_z x := fun i => by
          have hd1 : HasDerivAt (fun t : ℝ => φ_z (x + t • stdBasis i))
              (pderiv i (fundSol N) (x - z)) 0 := by
            have hfn : (fun t : ℝ => φ_z (x + t • stdBasis i)) =
                fun t => fundSol N ((x - z) + t • stdBasis i) := by
              funext t; dsimp only [φ_z]; congr 1; abel
            rw [hfn]
            have hdiff := ((hfs_cd.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
              (isOpen_ne.mem_nhds hxz_ne)
            rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
          have hd2 : HasDerivAt (fun t : ℝ => h_z (x + t • stdBasis i)) (pderiv i h_z x) 0 := by
            have hdiff := ((hhz_cd.of_le (by norm_num)).differentiableOn one_ne_zero).differentiableAt
              (hΩ.1.mem_nhds hx.1)
            rw [pderiv_eq_fderiv hdiff i]; exact hasDerivAt_coordLine hdiff.hasFDerivAt i
          exact (hd1.sub hd2).deriv.symm
        have htend_sum : Filter.Tendsto (fun r : ℝ => ∑ i : Fin N, pderiv i η_ε x *
            (pderiv i (fundSolReg N r) (x - z) - pderiv i h_z x))
            (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x)) :=
          tendsto_finsetSum _ fun i _ => by
            rw [← hp_G i]
            exact tendsto_const_nhds.mul ((htend_pd i).sub tendsto_const_nhds)
        exact tendsto_const_nhds.mul
          ((tendsto_const_nhds.mul (htend_fr.sub tendsto_const_nhds)).add
            (tendsto_const_nhds.mul htend_sum))
    have heq_lim : c_N * I_N * u z = ∫ x in S_ε, u x * (laplacian η_ε x * G_z x +
        2 * ∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x) :=
      tendsto_nhds_unique hlhs_tend (hrhs_tend.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr; exact (hibp_r r hr).symm))
    rw [heq_lim, ← MeasureTheory.integral_const_mul]
    have hpt_bound : ∀ x ∈ S_ε,
        u x * (laplacian η_ε x * G_z x + 2 * ∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x) ≤
          (C₃ / ε) * u x := by
      intro x hx
      have hG_b := hG_collar x hx.1 (by linarith [hx.2.2])
      have hG_g := hG_grad x hx.1 (by linarith [hx.2.2])
      have hη_b := hη_der_bdd x hx
      have h1 : laplacian η_ε x * G_z x ≤ (2 * C_η2 * C₁) / ε := by
        have habs : |laplacian η_ε x * G_z x| ≤ (C_η2 / ε ^ 2) * (C₁ * (2 * ε)) := by
          rw [abs_mul, abs_of_nonneg hG_b.1]
          exact mul_le_mul hη_b.2 (hG_b.2.trans (mul_le_mul_of_nonneg_left hx.2.2 hC₁_pos.le))
            hG_b.1 (by positivity)
        have hrew : (C_η2 / ε ^ 2) * (C₁ * (2 * ε)) = (2 * C_η2 * C₁) / ε := by
          field_simp [hε.ne']
        linarith [le_abs_self (laplacian η_ε x * G_z x)]
      have h2 : 2 * ∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x ≤ (2 * (N : ℝ) * C_η1 * C₂) / ε := by
        have hsum : ∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x ≤ (N : ℝ) * ((C_η1 / ε) * C₂) := by
          calc ∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x
              ≤ ∑ i : Fin N, |pderiv i η_ε x * pderiv i G_z x| :=
                Finset.sum_le_sum fun i _ => le_abs_self _
            _ ≤ ∑ _ : Fin N, (C_η1 / ε) * C₂ := Finset.sum_le_sum fun i _ => by
                rw [abs_mul]; exact mul_le_mul (hη_b.1 i) (hG_g i) (abs_nonneg _) (by positivity)
            _ = (N : ℝ) * ((C_η1 / ε) * C₂) := by simp
        have hrew : 2 * ((N : ℝ) * ((C_η1 / ε) * C₂)) = (2 * (N : ℝ) * C_η1 * C₂) / ε := by ring
        linarith
      have hsum_le : laplacian η_ε x * G_z x + 2 * ∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x ≤
          C₃ / ε := by
        have hrew : (2 * C_η2 * C₁) / ε + (2 * (N : ℝ) * C_η1 * C₂) / ε = C₃ / ε := by
          dsimp only [C₃]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_le (hu_nn x (subset_closure hx.1))
      linarith
    have hint_L : IntegrableOn (fun x => u x * (laplacian η_ε x * G_z x +
        2 * ∑ i : Fin N, pderiv i η_ε x * pderiv i G_z x)) S_ε volume := by
      have hS_sub_Ω : S_ε ⊆ Ω := fun _ h => h.1
      have hS_ne_z : S_ε ⊆ {x : E N | x ≠ z} := fun x hx heq => by
        have := hS_dist_z x hx; rw [heq, sub_self, norm_zero] at this; linarith
      have hG_cd_S : ContDiffOn ℝ 2 G_z {x ∈ Ω | x ≠ z} :=
        (hfs_cd.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ h => sub_ne_zero.mpr h.2).sub
          (hhz_cd.mono fun _ h => h.1)
      have hG_open : IsOpen {x ∈ Ω | x ≠ z} := hΩ.1.inter isOpen_ne
      have hS_sub_G : S_ε ⊆ {x ∈ Ω | x ≠ z} := fun x hx => ⟨hx.1, hS_ne_z hx⟩
      have h1 : ContinuousOn (laplacian η_ε) S_ε :=
        continuousOn_finsetSum _ fun i _ =>
          (contDiffOn_pderiv isOpen_univ (contDiffOn_pderiv isOpen_univ hη_cd.contDiffOn i) i).continuousOn.mono
            (Set.subset_univ _)
      have h2 : ContinuousOn G_z S_ε := hG_cd_S.continuousOn.mono hS_sub_G
      have h3 : ContinuousOn (fun y => ∑ i : Fin N, pderiv i η_ε y * pderiv i G_z y) S_ε :=
        continuousOn_finsetSum _ fun i _ =>
          ((contDiffOn_pderiv isOpen_univ hη_cd.contDiffOn i).continuousOn.mono (Set.subset_univ _)).mul
            ((contDiffOn_pderiv hG_open hG_cd_S i).continuousOn.mono hS_sub_G)
      exact ((hu_cd.continuousOn.mono hS_sub_Ω).mul ((h1.mul h2).add (continuousOn_const.mul h3))).integrableOn_compact
        hS_ε_comp
    have hint_R : IntegrableOn (fun x => (C₃ / ε) * u x) S_ε volume :=
      ((hu_cont_cl.mono fun _ h => subset_closure h.1).integrableOn_compact hS_ε_comp).const_mul _
    exact MeasureTheory.integral_mono_ae hint_L hint_R
      (ae_restrict_of_forall_mem hS_ε_closed.measurableSet hpt_bound)
  have hfr_eq : ∫ x in frontier Ω, u x ∂μH[((N - 1 : ℕ) : ℝ)] =
      ∫ x in frontier Ω, φ x ∂μH[((N - 1 : ℕ) : ℝ)] :=
    MeasureTheory.setIntegral_congr_fun isClosed_frontier.measurableSet hu_fr
  have hmain : c_N * I_N * u z ≤ C₃ * C_col * ∫ x in frontier Ω, φ x ∂μH[((N - 1 : ℕ) : ℝ)] := by
    by_contra hgt
    push Not at hgt
    let η : ℝ := (c_N * I_N * u z - C₃ * C_col * ∫ x in frontier Ω, φ x ∂μH[((N - 1 : ℕ) : ℝ)]) / (2 * C₃)
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hgt) (by positivity)
    obtain ⟨ε₁, hε₁_pos, hcol⟩ := hcollar_int u hu_cont_cl hu_nn η hη_pos
    let ε : ℝ := min (ε₁ / 2) (ε₃ / 4)
    have hε_pos : 0 < ε := lt_min (half_pos hε₁_pos) (by positivity)
    have hε_in : ε ∈ Set.Ioo (0 : ℝ) ε₁ := ⟨hε_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁_pos)⟩
    have h2ε : 2 * ε ≤ ε₃ := by have := min_le_right (ε₁ / 2) (ε₃ / 4); linarith
    have hstep1 := hkey_ε ε hε_pos h2ε
    have hstep2 := hcol ε hε_in
    rw [hfr_eq] at hstep2
    have hmul := mul_le_mul_of_nonneg_left hstep2 (div_nonneg hC₃_pos.le hε_pos.le)
    have hsimp : (C₃ / ε) * (ε * C_col * (∫ x in frontier Ω, φ x ∂μH[((N - 1 : ℕ) : ℝ)]) + ε * η) =
        C₃ * C_col * (∫ x in frontier Ω, φ x ∂μH[((N - 1 : ℕ) : ℝ)]) + C₃ * η := by
      field_simp [hε_pos.ne']
    have hC3η : C₃ * η =
        (c_N * I_N * u z - C₃ * C_col * ∫ x in frontier Ω, φ x ∂μH[((N - 1 : ℕ) : ℝ)]) / 2 := by
      dsimp only [η]; field_simp [hC₃_pos.ne']
    linarith
  dsimp only [C_bound, u] at hmain ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hc_N_pos hI_N_pos)]
  linarith


/-- Smooth Urysohn bump on `E N`: for compact `K ⊆ U` open, returns a compactly supported
continuous function `0 ≤ f ≤ 1` equal to `1` on `K` and vanishing outside `U`. -/
private lemma exists_cc_bump_between {N : ℕ} {K U : Set (E N)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : CompactlySupportedContinuousMap (E N) ℝ,
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ K, f x = 1) ∧ (∀ x ∉ U, f x = 0) := by
  classical
  have hrad : ∀ x : K, ∃ r > 0, closedBall x.1 r ⊆ U := fun x => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x.1 (hKU x.2)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hb⟩
  choose r hr_pos hr_sub using hrad
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball x.1 (r x / 2))
    (fun _ => isOpen_ball) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩)
  let bump : K → ContDiffBump (0 : E N) := fun x =>
    ⟨r x / 2, r x, half_pos (hr_pos x), half_lt_self (hr_pos x)⟩
  let g : E N → ℝ := fun y => min 1 (∑ x ∈ s, (bump x (y - x.1) : ℝ))
  have hg_cont : Continuous g :=
    continuous_const.min (continuous_finsetSum s fun x _ =>
      (bump x).continuous.comp (continuous_id.sub continuous_const))
  have hg_zero : ∀ y ∉ U, g y = 0 := fun y hy => by
    have hsum0 : ∑ x ∈ s, (bump x (y - x.1) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      apply (bump x).zero_of_le_dist
      rw [dist_zero_right]
      by_contra hlt; push Not at hlt
      exact hy (hr_sub x (by simpa [mem_closedBall, dist_eq_norm] using hlt.le))
    simp [g, hsum0]
  have hg_comp : HasCompactSupport g := by
    have hK_big : IsCompact (⋃ x ∈ s, closedBall x.1 (r x)) :=
      s.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (r x)
    refine HasCompactSupport.of_support_subset_isCompact hK_big fun y hy => ?_
    by_contra hnot
    apply hy
    have hsum0 : ∑ x ∈ s, (bump x (y - x.1) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x hxs => ?_
      apply (bump x).zero_of_le_dist
      rw [dist_zero_right]
      by_contra hlt; push Not at hlt
      exact hnot (Set.mem_iUnion₂.mpr ⟨x, hxs, by simpa [mem_closedBall, dist_eq_norm] using hlt.le⟩)
    simp [g, hsum0]
  refine ⟨⟨⟨g, hg_cont⟩, hg_comp⟩, fun y => ?_, fun y hy => ?_, fun y hy => hg_zero y hy⟩
  · have hsum_nn : 0 ≤ ∑ x ∈ s, (bump x (y - x.1) : ℝ) :=
      Finset.sum_nonneg fun x _ => (bump x).nonneg
    exact ⟨le_min zero_le_one hsum_nn, min_le_left _ _⟩
  · obtain ⟨x0, hx0_s, hy_ball⟩ := Set.mem_iUnion₂.mp (hs hy)
    have h1 : (bump x0 (y - x0.1) : ℝ) = 1 := by
      apply (bump x0).one_of_mem_closedBall
      rw [mem_closedBall_zero_iff]
      exact (by simpa [mem_ball, dist_eq_norm] using hy_ball : ‖y - x0.1‖ < r x0 / 2).le
    have hsum_ge1 : 1 ≤ ∑ x ∈ s, (bump x (y - x.1) : ℝ) := by
      rw [← Finset.add_sum_erase s (fun x => (bump x (y - x.1) : ℝ)) hx0_s, h1]
      have hrest : 0 ≤ ∑ x ∈ s.erase x0, (bump x (y - x.1) : ℝ) :=
        Finset.sum_nonneg fun x _ => (bump x).nonneg
      linarith
    exact min_eq_left hsum_ge1

/-- Existence of a bounded nonnegative surface density `d_real` w.r.t. `(N-1)`-Hausdorff measure on
`frontier Ω` reproducing every continuous-to-boundary harmonic function at `z ∈ Ω`. -/
private lemma exists_harmonic_measure_density {N : ℕ} (hN : 2 ≤ N) {Ω : Set (E N)}
    (hΩ : IsSmoothDomain Ω) {z : E N} (hz : z ∈ Ω) :
    let ν : Measure (E N) := (μH[((N - 1 : ℕ) : ℝ)]).restrict (frontier Ω)
    IsFiniteMeasure ν ∧
    ∃ (d_real : E N → ℝ) (C : ℝ), 0 < C ∧ Measurable d_real ∧
      (∀ x, 0 ≤ d_real x) ∧ (∀ᵐ x ∂ν, d_real x ≤ C) ∧
      (∫ x, d_real x ∂ν = 1) ∧
      ∀ u : E N → ℝ, ContinuousOn u (closure Ω) → HasMVPOn Ω u →
        ∫ x, u x * d_real x ∂ν = u z := by
  classical
  have _ : NeZero N := ⟨by omega⟩
  intro ν
  obtain ⟨hμH_fr, R₀, C_bound, hR₀, hC_bound, hext, hperron_bound⟩ :=
    perronSol_le_surface_integral hN hΩ hz
  have hν_fin : IsFiniteMeasure ν := ⟨by simpa [ν] using hμH_fr⟩
  let Λ : CompactlySupportedContinuousMap (E N) ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => perronSol Ω f z
      map_add' := fun f g =>
        perronSol_add hN hΩ.1 hΩ.2.2.1 hR₀ hext f.continuous.continuousOn g.continuous.continuousOn
          z (subset_closure hz)
      map_smul' := fun a f =>
        perronSol_smul hN hΩ.1 hΩ.2.2.1 hR₀ hext a f.continuous.continuousOn
          z (subset_closure hz)
      monotone' := fun f g hle =>
        perronSol_mono hN hΩ.1 hΩ.2.2.1 hR₀ hext f.continuous.continuousOn g.continuous.continuousOn
          (fun p _ => hle p) z (subset_closure hz) }
  let μω : Measure (E N) := RealRMK.rieszMeasure Λ
  have hω_int : ∀ f : CompactlySupportedContinuousMap (E N) ℝ, ∫ x, f x ∂μω = perronSol Ω f z :=
    fun f => RealRMK.integral_rieszMeasure Λ f
  have hω_comp_le : ∀ {K U : Set (E N)}, IsCompact K → IsOpen U → K ⊆ U →
      μω K ≤ ENNReal.ofReal C_bound * ν U := by
    intro K U hK hU hKU
    obtain ⟨f, hf_bdd, hf_K, hf_U⟩ := exists_cc_bump_between hK hU hKU
    have hf_int_ω : Integrable f μω :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hf_nn : ∀ x, 0 ≤ f x := fun x => (hf_bdd x).1
    have hK_le : μω K ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μω := by
      calc μω K = ∫⁻ _ in K, (1 : ℝ≥0∞) ∂μω := by rw [MeasureTheory.setLIntegral_one]
        _ ≤ ∫⁻ x in K, ENNReal.ofReal (f x) ∂μω :=
            MeasureTheory.setLIntegral_mono' hK.measurableSet fun x hx => by
              rw [hf_K x hx, ENNReal.ofReal_one]
        _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μω := MeasureTheory.setLIntegral_le_lintegral K _
    have hlint_eq : ∫⁻ x, ENNReal.ofReal (f x) ∂μω = ENNReal.ofReal (∫ x, f x ∂μω) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int_ω
        (Filter.Eventually.of_forall hf_nn)).symm
    have hf_int_ν : Integrable f ν := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) f.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_bdd x).1]; exact (hf_bdd x).2
    have hν_ind_int : Integrable (U.indicator (fun _ : E N => (1 : ℝ))) ν :=
      (integrableOn_const (measure_ne_top ν U)).integrable_indicator hU.measurableSet
    have hint_f_ν : ∫ x, f x ∂ν ≤ (ν U).toReal := by
      calc ∫ x, f x ∂ν ≤ ∫ x, U.indicator (fun _ => (1 : ℝ)) x ∂ν :=
            MeasureTheory.integral_mono hf_int_ν hν_ind_int fun x => by
              by_cases hx : x ∈ U
              · rw [Set.indicator_of_mem hx]; exact (hf_bdd x).2
              · rw [Set.indicator_of_notMem hx, hf_U x hx]
        _ = (ν U).toReal := by
            rw [MeasureTheory.integral_indicator hU.measurableSet, MeasureTheory.setIntegral_const,
              Measure.real, smul_eq_mul, mul_one]
    have hbound : ∫ x, f x ∂μω ≤ C_bound * (ν U).toReal := by
      rw [hω_int f]
      have h1 := hperron_bound f f.continuous.continuousOn (fun p _ => hf_nn p)
      exact h1.trans (mul_le_mul_of_nonneg_left hint_f_ν hC_bound.le)
    calc μω K ≤ ENNReal.ofReal (∫ x, f x ∂μω) := hlint_eq ▸ hK_le
      _ ≤ ENNReal.ofReal (C_bound * (ν U).toReal) := ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal C_bound * ENNReal.ofReal (ν U).toReal := ENNReal.ofReal_mul hC_bound.le
      _ = ENNReal.ofReal C_bound * ν U := by rw [ENNReal.ofReal_toReal (measure_ne_top ν U)]
  have hω_open_le : ∀ {U : Set (E N)}, IsOpen U → μω U ≤ ENNReal.ofReal C_bound * ν U := by
    intro U hU
    by_cases hUc : Uᶜ.Nonempty
    · let K : ℕ → Set (E N) := fun n =>
        closedBall (0 : E N) (n : ℝ) ∩ {x : E N | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x Uᶜ}
      have hK_comp : ∀ n, IsCompact (K n) := fun n =>
        (isCompact_closedBall (0 : E N) (n : ℝ)).of_isClosed_subset
          (isClosed_closedBall.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)))
          Set.inter_subset_left
      have hK_sub : ∀ n, K n ⊆ U := fun n x hx => by
        by_contra hnot
        have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hnot
        have h1 : 1 / ((n : ℝ) + 1) ≤ 0 := h0 ▸ hx.2
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hK_mono : Monotone K := fun m n hmn x hx => by
        refine ⟨(closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) hx.1, ?_⟩
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
        exact h1.trans hx.2
      have hU_eq : U = ⋃ n : ℕ, K n := by
        ext x; constructor
        · intro hx
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
          have hinf : δ ≤ Metric.infDist x Uᶜ := by
            rw [Metric.le_infDist hUc]
            intro y hy
            by_contra hlt; push Not at hlt
            exact hy (hball (by simpa [mem_ball, dist_comm] using hlt))
          obtain ⟨n, hn⟩ := exists_nat_gt (max ‖x‖ (1 / δ))
          refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
          · rw [mem_closedBall_zero_iff]; linarith [le_max_left ‖x‖ (1 / δ)]
          · have h1 : 1 / δ < (n : ℝ) + 1 := by linarith [le_max_right ‖x‖ (1 / δ)]
            have h2 : 1 / ((n : ℝ) + 1) ≤ δ := by
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              have h3 := (div_lt_iff₀ hδ).mp h1
              linarith
            exact h2.trans hinf
        · intro hx
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
          exact hK_sub n hxn
      conv_lhs => rw [hU_eq]
      rw [hK_mono.measure_iUnion]
      exact iSup_le fun n => hω_comp_le (hK_comp n) hU (hK_sub n)
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
      rw [hUc]
      let K : ℕ → Set (E N) := fun n => closedBall (0 : E N) (n : ℝ)
      have hK_mono : Monotone K := fun m n hmn => closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
      have huniv : (Set.univ : Set (E N)) = ⋃ n : ℕ, K n := by
        ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff, K, mem_closedBall_zero_iff]
        obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
        exact ⟨n, hn⟩
      conv_lhs => rw [huniv]
      rw [hK_mono.measure_iUnion]
      exact iSup_le fun n => hω_comp_le (isCompact_closedBall (0 : E N) (n : ℝ)) isOpen_univ (Set.subset_univ _)
  have hω_le : μω ≤ ENNReal.ofReal C_bound • ν := by
    refine Measure.le_iff.mpr fun S hS => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    let δ : ℝ≥0∞ := (ε : ℝ≥0∞) / ENNReal.ofReal C_bound
    have hδ_pos : 0 < δ := ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hε.ne') ENNReal.ofReal_ne_top
    have hlt : ν S < ν S + δ := ENNReal.lt_add_right (measure_ne_top ν S) hδ_pos.ne'
    obtain ⟨U, hSU, hU_open, hνU_lt⟩ := Measure.OuterRegular.outerRegular hS (ν S + δ) hlt
    calc μω S ≤ μω U := measure_mono hSU
      _ ≤ ENNReal.ofReal C_bound * ν U := hω_open_le hU_open
      _ ≤ ENNReal.ofReal C_bound * (ν S + δ) := by gcongr
      _ = ENNReal.ofReal C_bound * ν S + ENNReal.ofReal C_bound * δ := mul_add _ _ _
      _ = ENNReal.ofReal C_bound * ν S + (ε : ℝ≥0∞) := by
          congr 1
          dsimp only [δ]
          exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hC_bound).ne' ENNReal.ofReal_ne_top
  have hω_fin : IsFiniteMeasure μω :=
    ⟨lt_of_le_of_lt (hω_le Set.univ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ))⟩
  have hω_ac : μω ≪ ν := Measure.AbsolutelyContinuous.mk fun S _ h0 =>
    le_antisymm ((hω_le S).trans (by simp [h0])) zero_le
  have hwithD : ν.withDensity (μω.rnDeriv ν) = μω := Measure.withDensity_rnDeriv_eq μω ν hω_ac
  have hrn_meas : Measurable (μω.rnDeriv ν) := Measure.measurable_rnDeriv μω ν
  have hrn_le_ae : ∀ᵐ x ∂ν, μω.rnDeriv ν x ≤ ENNReal.ofReal C_bound := by
    rw [MeasureTheory.ae_iff]
    let A : Set (E N) := {x | ¬ μω.rnDeriv ν x ≤ ENNReal.ofReal C_bound}
    change ν A = 0
    by_contra hne
    have hA_eq : A = ⋃ k : ℕ, {x | ENNReal.ofReal C_bound + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ μω.rnDeriv ν x} := by
      ext x; simp only [A, Set.mem_ofPred_eq, not_le, Set.mem_iUnion]
      constructor
      · intro hlt
        by_cases htop : μω.rnDeriv ν x = ⊤
        · exact ⟨0, by rw [htop]; exact le_top⟩
        · have hlt_r : C_bound < (μω.rnDeriv ν x).toReal := by
            have := ENNReal.toReal_strict_mono htop hlt
            rwa [ENNReal.toReal_ofReal hC_bound.le] at this
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt_r)
          refine ⟨k, ?_⟩
          rw [← ENNReal.ofReal_add hC_bound.le (by positivity), ← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        exact lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos.ne') hk
    have hex_k : ∃ k : ℕ, 0 < ν {x | ENNReal.ofReal C_bound + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ μω.rnDeriv ν x} := by
      by_contra hall; push Not at hall
      have h0 : ν A = 0 := by
        rw [hA_eq]
        exact measure_iUnion_null fun k => le_antisymm (hall k) zero_le
      exact hne h0
    obtain ⟨k, hk_pos⟩ := hex_k
    let Ak := {x | ENNReal.ofReal C_bound + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ μω.rnDeriv ν x}
    have hAk_meas : MeasurableSet Ak := measurableSet_le measurable_const hrn_meas
    have hlo : (ENNReal.ofReal C_bound + ENNReal.ofReal (1 / ((k : ℝ) + 1))) * ν Ak ≤ μω Ak := by
      rw [← hwithD, MeasureTheory.withDensity_apply _ hAk_meas]
      calc (ENNReal.ofReal C_bound + ENNReal.ofReal (1 / ((k : ℝ) + 1))) * ν Ak
          = ∫⁻ _ in Ak, (ENNReal.ofReal C_bound + ENNReal.ofReal (1 / ((k : ℝ) + 1))) ∂ν := by
            rw [MeasureTheory.setLIntegral_const]
        _ ≤ ∫⁻ x in Ak, μω.rnDeriv ν x ∂ν :=
            MeasureTheory.setLIntegral_mono' hAk_meas fun x hx => hx
    have hhi : μω Ak ≤ ENNReal.ofReal C_bound * ν Ak := by
      simpa [Measure.smul_apply, smul_eq_mul] using hω_le Ak
    have hstrict : ENNReal.ofReal C_bound * ν Ak <
        (ENNReal.ofReal C_bound + ENNReal.ofReal (1 / ((k : ℝ) + 1))) * ν Ak := by
      have hlt1 : ENNReal.ofReal C_bound < ENNReal.ofReal C_bound + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [mul_comm _ (ν Ak), mul_comm _ (ν Ak)]
      exact ENNReal.mul_lt_mul_right hk_pos.ne' (measure_ne_top ν Ak) hlt1
    exact not_lt_of_ge (hlo.trans hhi) hstrict
  let d_real : E N → ℝ := fun x => (μω.rnDeriv ν x).toReal
  have hd_meas : Measurable d_real := hrn_meas.ennreal_toReal
  have hd_nn : ∀ x, 0 ≤ d_real x := fun _ => ENNReal.toReal_nonneg
  have hd_le_ae : ∀ᵐ x ∂ν, d_real x ≤ C_bound := by
    filter_upwards [hrn_le_ae] with x hx
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hC_bound.le)
  have hint_d_eq : ∀ f : E N → ℝ, ∫ x, f x * d_real x ∂ν = ∫ x, f x ∂μω := fun f => by
    let d_nn : E N → ℝ≥0 := fun x => ⟨d_real x, hd_nn x⟩
    have hd_nn_meas : Measurable d_nn := hd_meas.subtype_mk
    have hae_eq : μω.rnDeriv ν =ᵐ[ν] fun x => (d_nn x : ℝ≥0∞) := by
      filter_upwards [hrn_le_ae] with x hx
      have hnt : μω.rnDeriv ν x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
      have h1 : (d_nn x : ℝ≥0∞) = ENNReal.ofReal (d_real x) :=
        (ENNReal.ofReal_eq_coe_nnreal (hd_nn x)).symm
      rw [h1]
      exact (ENNReal.ofReal_toReal hnt).symm
    have hω_eq : μω = ν.withDensity (fun x => (d_nn x : ℝ≥0∞)) := by
      rw [← hwithD]; exact MeasureTheory.withDensity_congr_ae hae_eq
    rw [hω_eq, integral_withDensity_eq_integral_smul hd_nn_meas]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change f x * d_real x = d_real x * f x
    ring
  have hcl_comp : IsCompact (closure Ω) := hΩ.2.2.1.isCompact_closure
  obtain ⟨φ₁, _, hφ₁_cl, _⟩ := exists_cc_bump_between hcl_comp isOpen_univ (Set.subset_univ _)
  have hmass1 : ∫ x, d_real x ∂ν = 1 := by
    have h1 : ∫ x, d_real x ∂ν = ∫ x, φ₁ x * d_real x ∂ν := by
      refine MeasureTheory.integral_congr_ae ?_
      refine ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx => ?_
      dsimp only
      rw [hφ₁_cl x (frontier_subset_closure hx), one_mul]
    rw [h1, hint_d_eq φ₁, hω_int φ₁]
    have heq_one : perronSol Ω φ₁ z = perronSol Ω (fun _ => (1 : ℝ)) z :=
      perronSol_unique hN hΩ.1 hΩ.2.2.1 hR₀ hext φ₁.continuous.continuousOn
        (perronSol_continuousOn_closure_and_eq_frontier hN hΩ.1 hΩ.2.2.1 hR₀ hext continuousOn_const).1
        (perronSol_hasMVPOn hN hΩ.1 hΩ.2.2.1 continuousOn_const).2.2
        (fun p hp => by
          rw [perronSol_const hN hΩ.1 hΩ.2.2.1 hR₀ hext 1 p (frontier_subset_closure hp)]
          change 1 = φ₁ p
          exact (hφ₁_cl p (frontier_subset_closure hp)).symm)
        z (subset_closure hz)
    rw [heq_one, perronSol_const hN hΩ.1 hΩ.2.2.1 hR₀ hext 1 z (subset_closure hz)]
  refine ⟨hν_fin, d_real, C_bound, hC_bound, hd_meas, hd_nn, hd_le_ae, hmass1, ?_⟩
  intro u hu_cont hu_mvp
  let u_sub : C(closure Ω, ℝ) := ⟨(closure Ω).domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu_cont⟩
  obtain ⟨u_ext, hu_ext⟩ := u_sub.exists_restrict_eq isClosed_closure
  let f_u : CompactlySupportedContinuousMap (E N) ℝ :=
    ⟨⟨fun x => φ₁ x * u_ext x, φ₁.continuous.mul u_ext.continuous⟩,
      φ₁.hasCompactSupport.mul_right⟩
  have hf_u_eq : ∀ x ∈ closure Ω, f_u x = u x := fun x hx => by
    change φ₁ x * u_ext x = u x
    rw [hφ₁_cl x hx, one_mul]
    have hval := congrArg (fun g : C(closure Ω, ℝ) => g ⟨x, hx⟩) hu_ext
    simpa [u_sub] using hval
  have hint_eq : ∫ x, u x * d_real x ∂ν = ∫ x, f_u x * d_real x ∂ν := by
    refine MeasureTheory.integral_congr_ae ?_
    refine ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx => ?_
    dsimp only
    rw [hf_u_eq x (frontier_subset_closure hx)]
  rw [hint_eq, hint_d_eq f_u, hω_int f_u]
  exact perronSol_unique hN hΩ.1 hΩ.2.2.1 hR₀ hext f_u.continuous.continuousOn hu_cont hu_mvp
    (fun p hp => (hf_u_eq p (frontier_subset_closure hp)).symm) z (subset_closure hz)


/-- Complex unitary rotation `z ↦ e^{iθ} • z` on `Space n` as a real linear isometry equivalence. -/
private noncomputable def complexPhaseEquiv (n : ℕ) (θ : ℝ) :
    OMA.S_mo_424812.Space n ≃ₗᵢ[ℝ] OMA.S_mo_424812.Space n :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun z => Complex.exp ((θ : ℂ) * Complex.I) • z
      invFun := fun z => Complex.exp ((-(θ : ℂ)) * Complex.I) • z
      map_add' := fun z w => smul_add _ z w
      map_smul' := fun r z => by
        simp only [RingHom.id_apply]
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]
      left_inv := fun z => by
        dsimp only
        rw [smul_smul, ← Complex.exp_add]
        have : (-(θ : ℂ)) * Complex.I + (θ : ℂ) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_smul]
      right_inv := fun z => by
        dsimp only
        rw [smul_smul, ← Complex.exp_add]
        have : (θ : ℂ) * Complex.I + (-(θ : ℂ)) * Complex.I = 0 := by ring
        rw [this, Complex.exp_zero, one_smul] }
    (fun z => by
      change ‖Complex.exp ((θ : ℂ) * Complex.I) • z‖ ≤ ‖z‖
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    (fun z => by
      change ‖Complex.exp ((-(θ : ℂ)) * Complex.I) • z‖ ≤ ‖z‖
      rw [norm_smul, show (-(θ : ℂ)) * Complex.I = (((-θ : ℝ) : ℂ) * Complex.I) by simp,
        Complex.norm_exp_ofReal_mul_I, one_mul])

private lemma complexPhaseEquiv_apply (n : ℕ) (θ : ℝ) (z : OMA.S_mo_424812.Space n) :
    complexPhaseEquiv n θ z = Complex.exp ((θ : ℂ) * Complex.I) • z := rfl

/-- 1D complex circle mean value property along a real-isometry slice `ζ ↦ e⁻¹ c + ζ • e⁻¹ (r • w)`. -/
private lemma holomorphic_circle_slice_re {n : ℕ}
    (e : OMA.S_mo_424812.Space n ≃ₗᵢ[ℝ] E (2 * n))
    {Ω : Set (OMA.S_mo_424812.Space n)}
    (hΩ_open : IsOpen Ω) {f : OMA.S_mo_424812.Space n → ℂ} (hf_diff : DifferentiableOn ℂ f Ω)
    {c : E (2 * n)} {r : ℝ} (hr : 0 < r) (hcb : closedBall c r ⊆ e '' Ω)
    (w : sphere (0 : E (2 * n)) 1) :
    (f (e.symm c)).re = (2 * Real.pi)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (f (e.symm c + Complex.exp ((θ : ℂ) * Complex.I) • e.symm (r • w.1))).re := by
  let g : ℂ → ℂ := fun ζ => f (e.symm c + ζ • e.symm (r • w.1))
  have hmap_cb : ∀ ζ ∈ closedBall (0 : ℂ) 1, e.symm c + ζ • e.symm (r • w.1) ∈ Ω := fun ζ hζ => by
    have hζ_le : ‖ζ‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hζ
    have hmem' : e (e.symm c + ζ • e.symm (r • w.1)) ∈ closedBall c r := by
      rw [mem_closedBall, dist_eq_norm, map_add, LinearIsometryEquiv.apply_symm_apply,
        add_sub_cancel_left, LinearIsometryEquiv.norm_map, norm_smul,
        LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp w.2, mul_one]
      nlinarith
    obtain ⟨y, hy, hy_eq⟩ := hcb hmem'
    have : e.symm c + ζ • e.symm (r • w.1) = y := e.injective hy_eq.symm
    rwa [this]
  have hline_diff : Differentiable ℂ (fun ζ : ℂ => e.symm c + ζ • e.symm (r • w.1)) :=
    (differentiable_const _).add (differentiable_id.smul_const _)
  have hg_diff_cb : ∀ ζ ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ g ζ := fun ζ hζ =>
    (hf_diff.differentiableAt (hΩ_open.mem_nhds (hmap_cb ζ hζ))).comp ζ (hline_diff ζ)
  have hg_cont_cb : ContinuousOn g (closedBall (0 : ℂ) 1) :=
    fun ζ hζ => (hg_diff_cb ζ hζ).continuousAt.continuousWithinAt
  have hca : Real.circleAverage g 0 1 = g 0 :=
    circleAverage_of_differentiable_on_off_countable (c := (0 : ℂ)) (R := (1 : ℝ))
      (s := (∅ : Set ℂ)) Set.countable_empty
      (by rwa [abs_one])
      (fun ζ hζ => hg_diff_cb ζ (ball_subset_closedBall (by rw [abs_one] at hζ; exact hζ.1)))
  have hg0 : g 0 = f (e.symm c) := by dsimp only [g]; rw [zero_smul, add_zero]
  rw [hg0] at hca
  have hca_def : Real.circleAverage g 0 1 =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 1 θ) := rfl
  rw [hca_def] at hca
  have hcont_θ : Continuous (fun θ : ℝ => g (circleMap 0 1 θ)) := by
    refine hg_cont_cb.comp_continuous (continuous_circleMap 0 1) fun θ => ?_
    rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_one]
  have hre := congrArg Complex.re hca.symm
  rw [Complex.real_smul, Complex.re_ofReal_mul] at hre
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    (hcont_θ.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  change (f (e.symm c)).re = (2 * Real.pi)⁻¹ *
    Complex.reCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 1 θ)) at hre
  rw [← hcomm, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hre
  rw [hre]
  congr 1
  change (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (g (circleMap 0 1 θ)).re) =
    ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      (f (e.symm c + Complex.exp ((θ : ℂ) * Complex.I) • e.symm (r • w.1))).re
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  dsimp only [g, circleMap]
  rw [zero_add, Complex.ofReal_one, one_mul]

/-- Abstract Fubini + rotational-invariance averaging lemma on `sphere 0 1` in `E N`. -/
private lemma sphereProb_fubini_avg {N : ℕ} [NeZero N]
    (g : E N → ℝ) (c : E N) (r : ℝ)
    (R : ℝ → E N ≃ₗᵢ[ℝ] E N)
    (hcont : Continuous (fun p : sphere (0 : E N) 1 × ℝ => g (c + r • R p.2 p.1.1)))
    (hslice : ∀ w : sphere (0 : E N) 1,
      g c = (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g (c + r • R θ w.1)) :
    g c = ∫ w : sphere (0 : E N) 1, g (c + r • w.1) ∂(sphereProb N) := by
  have _ : IsProbabilityMeasure (sphereProb N) := sphereProb_isProbabilityMeasure
  have hμθ_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hint_prod : Integrable
      (Function.uncurry fun (w : sphere (0 : E N) 1) (θ : ℝ) => g (c + r • R θ w.1))
      ((sphereProb N).prod (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    have hcomp : IsCompact ((Set.univ : Set (sphere (0 : E N) 1)) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_univ.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.mono' (integrable_const (max M 0)) hcont.aestronglyMeasurable ?_
    have hmem_ae : ∀ᵐ p ∂((sphereProb N).prod (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))),
        p.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)]
      refine Filter.Eventually.of_forall fun _ => ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ⟨hθ.1.le, hθ.2⟩
    filter_upwards [hmem_ae] with p hp
    exact (hM p ⟨Set.mem_univ _, hp⟩).trans (le_max_left M 0)
  have havg_eq : g c = (2 * Real.pi)⁻¹ *
      ∫ w : sphere (0 : E N) 1,
        (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g (c + r • R θ w.1)) ∂(sphereProb N) := by
    have hconst : g c = ∫ _ : sphere (0 : E N) 1, g c ∂(sphereProb N) := by
      rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    conv_lhs => rw [hconst]
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hslice)
  rw [havg_eq, MeasureTheory.integral_integral_swap hint_prod]
  have hinner_eq : ∀ θ : ℝ,
      (∫ w : sphere (0 : E N) 1, g (c + r • R θ w.1) ∂(sphereProb N)) =
        ∫ w : sphere (0 : E N) 1, g (c + r • w.1) ∂(sphereProb N) := fun θ =>
    integral_sphereProb_isometry (R θ) (fun w : sphere (0 : E N) 1 => g (c + r • w.1))
  simp_rw [hinner_eq]
  rw [MeasureTheory.integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi), smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]

/-- Real part of a holomorphic function pushed forward via any real linear isometry `e` satisfies `HasMVPOn`. -/
private lemma holomorphic_re_hasMVPOn {n : ℕ} (hn : 0 < n)
    (e : OMA.S_mo_424812.Space n ≃ₗᵢ[ℝ] E (2 * n))
    {Ω : Set (OMA.S_mo_424812.Space n)}
    (hΩ_open : IsOpen Ω) {f : OMA.S_mo_424812.Space n → ℂ} (hf_diff : DifferentiableOn ℂ f Ω) :
    HasMVPOn (e '' Ω) (fun x => (f (e.symm x)).re) := by
  have _ : NeZero (2 * n) := ⟨by omega⟩
  have hF_cont : ContinuousOn (fun x => f (e.symm x)) (e '' Ω) :=
    hf_diff.continuousOn.comp e.symm.continuous.continuousOn fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx; simpa using hy
  refine ⟨Complex.continuous_re.comp_continuousOn hF_cont, fun c hc r hr hcb => ?_⟩
  let R : ℝ → E (2 * n) ≃ₗᵢ[ℝ] E (2 * n) := fun θ => e.symm.trans ((complexPhaseEquiv n θ).trans e)
  have hR : ∀ θ x, R θ x = e (Complex.exp ((θ : ℂ) * Complex.I) • e.symm x) := fun θ x => by
    dsimp only [R]
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, complexPhaseEquiv_apply]
  have hpt_eq : ∀ (θ : ℝ) (w : sphere (0 : E (2 * n)) 1),
      e.symm c + Complex.exp ((θ : ℂ) * Complex.I) • e.symm (r • w.1) =
        e.symm (c + r • (R θ w.1)) := fun θ w => by
    apply e.injective
    rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    congr 1
    have h1 : e.symm (r • w.1) = r • e.symm w.1 := map_smul e.symm r w.1
    rw [h1, ← Complex.coe_smul, smul_comm, Complex.coe_smul, map_smul, hR θ w.1]
  have hcont_prod : Continuous (fun p : sphere (0 : E (2 * n)) 1 × ℝ =>
      (f (e.symm (c + r • (R p.2 p.1.1)))).re) := by
    have hmap : Continuous (fun p : sphere (0 : E (2 * n)) 1 × ℝ => c + r • (R p.2 p.1.1)) := by
      have h1 : Continuous (fun p : sphere (0 : E (2 * n)) 1 × ℝ =>
          e.symm c + Complex.exp ((p.2 : ℂ) * Complex.I) • e.symm (r • p.1.1)) :=
        continuous_const.add
          ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).smul
            (e.symm.continuous.comp ((continuous_subtype_val.comp continuous_fst).const_smul r)))
      have h2 := e.continuous.comp h1
      refine h2.congr fun p => ?_
      dsimp only [Function.comp_apply]
      rw [hpt_eq p.2 p.1, LinearIsometryEquiv.apply_symm_apply]
    refine Complex.continuous_re.comp (hF_cont.comp_continuous hmap fun p => ?_)
    refine hcb ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
  have hslice : ∀ w : sphere (0 : E (2 * n)) 1,
      (f (e.symm c)).re = (2 * Real.pi)⁻¹ *
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (f (e.symm (c + r • R θ w.1))).re := fun w => by
    rw [holomorphic_circle_slice_re e hΩ_open hf_diff hr hcb w]
    exact congrArg ((2 * Real.pi)⁻¹ * ·)
      (MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ => by rw [hpt_eq θ w])
  exact sphereProb_fubini_avg (fun x => (f (e.symm x)).re) c r R hcont_prod hslice

/-- Transfer of `OMA.S_mo_424812.smoothDomain` to `IsSmoothDomain` via `toRealEquiv n`. -/
private lemma smoothDomain_toReal {n : ℕ} {Ω : Set (OMA.S_mo_424812.Space n)}
    (hΩ : OMA.S_mo_424812.smoothDomain Ω) :
    IsSmoothDomain ((toRealEquiv n) '' Ω) := by
  let e := toRealEquiv n
  have hfr_eq : frontier (e '' Ω) = e '' frontier Ω := by
    simpa [Homeomorph.image_frontier] using (e.toHomeomorph.image_frontier Ω).symm
  refine ⟨e.toHomeomorph.isOpenMap Ω hΩ.1, hΩ.2.1.image e e.continuous.continuousOn,
    e.lipschitz.isBounded_image hΩ.2.2.1, fun p' hp' => ?_⟩
  rw [hfr_eq] at hp'
  obtain ⟨p, hp, rfl⟩ := hp'
  obtain ⟨U, hU_open, hpU, ρ, hρ_cd, hρp0, hρp_df, hρ_iff⟩ := hΩ.2.2.2 p hp
  refine ⟨e '' U, e.toHomeomorph.isOpenMap U hU_open, Set.mem_image_of_mem e hpU,
    fun x => ρ (e.symm x), ?_, by simpa using hρp0, ?_, ?_⟩
  · exact hρ_cd.comp e.symm.toContinuousLinearEquiv.contDiff.contDiffOn fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx; simpa using hy
  · have hρ_diff : DifferentiableAt ℝ ρ p :=
      ((hρ_cd.of_le (m := 1) (by decide)).differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds hpU)
    have hcomp_fderiv : HasFDerivAt (fun x => ρ (e.symm x))
        ((fderiv ℝ ρ p).comp e.symm.toContinuousLinearMap) (e p) := by
      have h1 : HasFDerivAt ρ (fderiv ℝ ρ p) (e.symm (e p)) := by
        simpa using hρ_diff.hasFDerivAt
      exact h1.comp (e p) e.symm.toContinuousLinearMap.hasFDerivAt
    rw [hcomp_fderiv.fderiv]
    intro hzero
    apply hρp_df
    ext v
    have h1 := congrArg (fun L : E (2 * n) →L[ℝ] ℝ => L (e v)) hzero
    simpa using h1
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [LinearIsometryEquiv.symm_apply_apply]
    constructor
    · rintro ⟨w, hw, hweq⟩
      exact (hρ_iff y hy).mp (e.injective hweq ▸ hw)
    · intro hneg
      exact Set.mem_image_of_mem e ((hρ_iff y hy).mpr hneg)

/-- `toRealEquiv n` is measure-preserving from `OMA.S_mo_424812.surface Ω` to `(2n - 1)`-Hausdorff
measure restricted to `frontier ((toRealEquiv n) '' Ω)`. -/
private lemma surface_measurePreserving {n : ℕ} (Ω : Set (OMA.S_mo_424812.Space n)) :
    MeasurePreserving (toRealEquiv n).toHomeomorph.toMeasurableEquiv
      (OMA.S_mo_424812.surface Ω)
      ((μH[((2 * n - 1 : ℕ) : ℝ)]).restrict (frontier ((toRealEquiv n) '' Ω))) := by
  let e := toRealEquiv n
  have hfr_eq : frontier (e '' Ω) = e '' frontier Ω :=
    (e.toHomeomorph.image_frontier Ω).symm
  refine ⟨e.toHomeomorph.toMeasurableEquiv.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply e.toHomeomorph.toMeasurableEquiv.measurable hS,
    OMA.S_mo_424812.surface, Measure.restrict_apply (e.toHomeomorph.toMeasurableEquiv.measurable hS),
    Measure.restrict_apply hS, hfr_eq]
  have himg : e '' (e ⁻¹' S ∩ frontier Ω) = S ∩ e '' frontier Ω := by
    ext y; constructor
    · rintro ⟨x, ⟨hxS, hxfr⟩, rfl⟩; exact ⟨hxS, x, hxfr, rfl⟩
    · rintro ⟨hyS, x, hxfr, rfl⟩; exact ⟨x, ⟨hyS, hxfr⟩, rfl⟩
  rw [← himg]
  exact (e.isometry.hausdorffMeasure_image (d := ((2 * n - 1 : ℕ) : ℝ)) (Or.inr e.surjective) _).symm

end OMA.MO424812H2

/-- Final solution to `OMA.R_mo_424812_R1.H2`: bounded nonnegative `L²` Poisson density of mass `≤ 1`
on `surface Ω` reproducing every holomorphic test function at an interior point `z ∈ Ω`. -/
theorem OMA.solution : OMA.R_mo_424812_R1.H2 := by
  intro n hn Ω hΩ z hz
  open MeasureTheory OMA.MO424812H2 in
  have hN : 2 ≤ 2 * n := by omega
  let e := toRealEquiv n
  let Ω' : Set (E (2 * n)) := e '' Ω
  let ν' : Measure (E (2 * n)) := (μH[((2 * n - 1 : ℕ) : ℝ)]).restrict (frontier Ω')
  have hΩ' : IsSmoothDomain Ω' := smoothDomain_toReal hΩ
  have hz' : e z ∈ Ω' := Set.mem_image_of_mem e hz
  obtain ⟨hν'_fin, d_real, C, hC_pos, hd_meas, hd_nn, hd_le_ae, hmass1, hrepro⟩ :=
    exists_harmonic_measure_density hN hΩ' hz'
  have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv (OMA.S_mo_424812.surface Ω) ν' :=
    surface_measurePreserving Ω
  have hsurf_fin : IsFiniteMeasure (OMA.S_mo_424812.surface Ω) :=
    ⟨by
      rw [← Set.preimage_univ (f := e.toHomeomorph.toMeasurableEquiv),
        ← Measure.map_apply hmp.measurable MeasurableSet.univ, hmp.map_eq]
      exact measure_lt_top ν' Set.univ⟩
  let d_fun : OMA.S_mo_424812.Space n → ℂ := fun x => ((d_real (e x) : ℝ) : ℂ)
  have hd_fun_meas : Measurable d_fun :=
    Complex.continuous_ofReal.measurable.comp (hd_meas.comp e.continuous.measurable)
  have hd_fun_bdd : ∀ᵐ x ∂(OMA.S_mo_424812.surface Ω), ‖d_fun x‖ ≤ C := by
    have h1 := hmp.quasiMeasurePreserving.ae hd_le_ae
    filter_upwards [h1] with x hx
    simpa [d_fun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd_nn (e x))] using hx
  have hd_memLp : MemLp d_fun 2 (OMA.S_mo_424812.surface Ω) :=
    MemLp.of_bound hd_fun_meas.aestronglyMeasurable C hd_fun_bdd
  let d : Lp ℂ 2 (OMA.S_mo_424812.surface Ω) := hd_memLp.toLp d_fun
  have hd_ae : ∀ᵐ x ∂(OMA.S_mo_424812.surface Ω), d x = d_fun x := hd_memLp.coeFn_toLp
  refine ⟨d, ?_, ?_, ?_⟩
  · exact (hd_memLp.integrable one_le_two).norm.congr
      (by filter_upwards [hd_ae] with x hx; rw [hx])
  · have heq_norm : (∫ x, ‖d x‖ ∂(OMA.S_mo_424812.surface Ω)) = ∫ y, d_real y ∂ν' := by
      have h1 : (∫ x, ‖d x‖ ∂(OMA.S_mo_424812.surface Ω)) =
          ∫ x, d_real (e x) ∂(OMA.S_mo_424812.surface Ω) := by
        refine integral_congr_ae ?_
        filter_upwards [hd_ae] with x hx
        rw [hx]
        simp [d_fun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd_nn (e x))]
      rw [h1]
      exact hmp.integral_comp' d_real
    rw [heq_norm, hmass1]
  · intro f htest
    let F : E (2 * n) → ℂ := fun y => f (e.symm y)
    have hcl_eq : closure Ω' = e '' closure Ω := (e.toHomeomorph.image_closure Ω).symm
    have hF_cont_cl : ContinuousOn F (closure Ω') :=
      htest.2.comp e.symm.continuous.continuousOn fun y hy => by
        rw [hcl_eq] at hy; obtain ⟨x, hx, rfl⟩ := hy; simpa using hx
    have hre_mvp : HasMVPOn Ω' (fun y => (F y).re) :=
      holomorphic_re_hasMVPOn hn e hΩ.1 htest.1
    have him_mvp : HasMVPOn Ω' (fun y => (F y).im) := by
      have hdiff_negI : DifferentiableOn ℂ (fun x => (-Complex.I) * f x) Ω :=
        (differentiableOn_const (-Complex.I)).mul htest.1
      have h1 : HasMVPOn Ω' (fun y => ((-Complex.I) * f (e.symm y)).re) :=
        holomorphic_re_hasMVPOn hn e hΩ.1 hdiff_negI
      have hfun : (fun y => ((-Complex.I) * f (e.symm y)).re) = fun y => (F y).im := by
        funext y; simp [F]
      rwa [hfun] at h1
    have hre_int : ∫ y, (F y).re * d_real y ∂ν' = (f z).re := by
      have h1 := hrepro (fun y => (F y).re) (Complex.continuous_re.comp_continuousOn hF_cont_cl) hre_mvp
      simpa [F] using h1
    have him_int : ∫ y, (F y).im * d_real y ∂ν' = (f z).im := by
      have h1 := hrepro (fun y => (F y).im) (Complex.continuous_im.comp_continuousOn hF_cont_cl) him_mvp
      simpa [F] using h1
    have hpush : (∫ x, f x * starRingEnd ℂ (d x) ∂(OMA.S_mo_424812.surface Ω)) =
        ∫ y, F y * ((d_real y : ℝ) : ℂ) ∂ν' := by
      have h1 : (∫ x, f x * starRingEnd ℂ (d x) ∂(OMA.S_mo_424812.surface Ω)) =
          ∫ x, F (e x) * ((d_real (e x) : ℝ) : ℂ) ∂(OMA.S_mo_424812.surface Ω) := by
        refine integral_congr_ae ?_
        filter_upwards [hd_ae] with x hx
        rw [hx]
        simp [F, d_fun]
      rw [h1]
      exact hmp.integral_comp' (fun y => F y * ((d_real y : ℝ) : ℂ))
    rw [hpush]
    have hprod_int : Integrable (fun y => F y * ((d_real y : ℝ) : ℂ)) ν' := by
      have hfr_comp : IsCompact (frontier Ω') :=
        hΩ'.2.2.1.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
      obtain ⟨Mf, hMf⟩ := hfr_comp.exists_bound_of_continuousOn (hF_cont_cl.mono frontier_subset_closure)
      have hF_aesm : AEStronglyMeasurable F ν' :=
        (hF_cont_cl.mono frontier_subset_closure).aestronglyMeasurable isClosed_frontier.measurableSet
      have hd_aesm : AEStronglyMeasurable (fun y => ((d_real y : ℝ) : ℂ)) ν' :=
        (Complex.continuous_ofReal.measurable.comp hd_meas).aestronglyMeasurable
      refine Integrable.mono' (integrable_const (max Mf 0 * C)) (hF_aesm.mul hd_aesm) ?_
      have hF_le : ∀ᵐ y ∂ν', ‖F y‖ ≤ max Mf 0 :=
        ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun y hy =>
          (hMf y hy).trans (le_max_left Mf 0)
      filter_upwards [hF_le, hd_le_ae] with y hFy hdy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd_nn y)]
      exact mul_le_mul hFy hdy (hd_nn y) (le_max_right Mf 0)
    apply Complex.ext
    · have h1 := Complex.reCLM.integral_comp_comm hprod_int
      change Complex.reCLM (∫ y, F y * ((d_real y : ℝ) : ℂ) ∂ν') = (f z).re
      rw [← h1]
      have hfn : (fun y => Complex.reCLM (F y * ((d_real y : ℝ) : ℂ))) =
          fun y => (F y).re * d_real y := by funext y; simp
      rw [hfn, hre_int]
    · have h1 := Complex.imCLM.integral_comp_comm hprod_int
      change Complex.imCLM (∫ y, F y * ((d_real y : ℝ) : ℂ) ∂ν') = (f z).im
      rw [← h1]
      have hfn : (fun y => Complex.imCLM (F y * ((d_real y : ℝ) : ℂ))) =
          fun y => (F y).im * d_real y := by funext y; simp
      rw [hfn, him_int]
