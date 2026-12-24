import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @longvvy
/-!
# Vertical vorticity for periodic flows invariant under vertical translation

Take the horizontal curl of the equation. The quadratic remainder is the
horizontal divergence times the vorticity, so it vanishes. We commute the
mixed derivatives on the slab itself to include the right derivative at zero.

The spatial calculus lemmas adapt the periodic enstrophy proof by @longvvy
for NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.
-/

namespace PeriodicVorticity

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry Filter
open scoped Laplacian Topology BigOperators RealInnerProductSpace
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1

private noncomputable def basisVec (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

private lemma basisFun_apply_eq (i : Fin 3) :
    (EuclideanSpace.basisFun (Fin 3) ℝ) i = basisVec i := by
  ext j
  simp [EuclideanSpace.basisFun_apply, basisVec, EuclideanSpace.single, PiLp.single_apply]

private lemma inner_basisVec (u : ℝ³) (i : Fin 3) : ⟪basisVec i, u⟫_ℝ = u i := by
  rw [← basisFun_apply_eq, EuclideanSpace.basisFun_inner]

private lemma eq_sum_smul_basisVec (u : ℝ³) : u = ∑ i : Fin 3, u i • basisVec i := by
  have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' u).symm
  convert h using 2 with i
  rw [basisFun_apply_eq, inner_basisVec]

private lemma divergence_eq_sum_fderiv (w : ℝ³ → ℝ³) (x : ℝ³) :
    ∇⬝ w x = ∑ i : Fin 3, (fderiv ℝ w x (basisVec i)) i := by
  unfold divergence
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [basisFun_apply_eq]
  exact inner_basisVec (fderiv ℝ w x (basisVec i)) i

private noncomputable def coordCLM (i : Fin 3) : ℝ³ →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ ℝ³ (basisVec i)

private lemma coordCLM_apply (i : Fin 3) (u : ℝ³) : coordCLM i u = u i := by
  dsimp only [coordCLM]
  rw [InnerProductSpace.toDual_apply_apply]
  exact inner_basisVec u i

private lemma isOnePeriodic_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℝ³ → F} (hper : IsOnePeriodic w) (u : ℝ³) :
    IsOnePeriodic (fun x => fderiv ℝ w x u) := by
  intro x j
  have heq : (fun y => w (y + EuclideanSpace.single j 1)) = w := funext fun y => hper y j
  have hcomp : fderiv ℝ (fun y => w (y + EuclideanSpace.single j 1)) x =
      fderiv ℝ w (x + EuclideanSpace.single j 1) :=
    fderiv_comp_add_right (EuclideanSpace.single j 1)
  rw [heq] at hcomp
  exact congrArg (fun L => L u) hcomp.symm

private lemma iteratedFDeriv_two_eq_fderiv_partial {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (x u : ℝ³) :
    iteratedFDeriv ℝ 2 w x ![u, u] = fderiv ℝ (fun z => fderiv ℝ w z u) x u := by
  rw [iteratedFDeriv_two_apply]
  have hdf : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x
  have heval : HasFDerivAt (fun z => fderiv ℝ w z u)
      ((ContinuousLinearMap.apply ℝ ℝ³ u).comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ³ u).hasFDerivAt.comp x hdf.hasFDerivAt
  rw [heval.fderiv]
  simp

private lemma laplacian_eq_sum_fderiv_partial {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (x : ℝ³) :
    Δ w x = ∑ i : Fin 3, fderiv ℝ (fun z => fderiv ℝ w z (basisVec i)) x (basisVec i) := by
  have h := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [basisFun_apply_eq, iteratedFDeriv_two_eq_fderiv_partial hw x (basisVec i)]

/- Spatial differentiation of the equation -/

private noncomputable def D {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x a

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

private lemma smooth_D (hf : ContDiff ℝ ∞ f) (a : E) : ContDiff ℝ ∞ (D a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma D_two {x : E} (hf : ContDiffAt ℝ ∞ f x) (a b : E) :
    D a (D b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh := (ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp x hd.hasFDerivAt
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ F b) ∘ fderiv ℝ f) x a = _
  rw [hh.fderiv]
  rfl

private lemma D_swap (hf : ContDiff ℝ ∞ f) (a b : E) :
    D a (D b f) = D b (D a f) := by
  funext x
  rw [D_two hf.contDiffAt, D_two hf.contDiffAt]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; decide) a b

private lemma D_sum (g : Fin 3 → E → F) (hg : ∀ i, ContDiff ℝ ∞ (g i)) (a x : E) :
    D a (fun y => ∑ i, g i y) x = ∑ i, D a (g i) x := by
  unfold D
  rw [fderiv_fun_sum (fun i _ => (hg i).differentiable (by simp) x)]
  simp

end

private lemma lap_form {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) :
    Δ v = fun x => ∑ i, D (basisVec i) (D (basisVec i) v) x :=
  funext (laplacian_eq_sum_fderiv_partial hv)

private lemma lap_diff {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) :
    Differentiable ℝ (Δ v) := by
  rw [lap_form hv]
  exact Differentiable.fun_sum fun i _ =>
    (smooth_D (smooth_D hv (basisVec i)) (basisVec i)).differentiable (by simp)

private lemma D_lap {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) (a x : ℝ³) :
    D a (Δ v) x = Δ (D a v) x := by
  rw [lap_form hv, lap_form (smooth_D hv a),
    D_sum (fun i => D (basisVec i) (D (basisVec i) v))
      (fun i => smooth_D (smooth_D hv _) _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_swap (smooth_D hv (basisVec i)) a, D_swap hv a]

private lemma grad_smooth {q : ℝ³ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (gradient q) :=
  (toDual ℝ ℝ³).symm.toContinuousLinearEquiv.contDiff.comp
    (hq.fderiv_right (m := ∞) (by simp))

private lemma D_grad {q : ℝ³ → ℝ} (hq : ContDiff ℝ ∞ q) (a x : ℝ³) :
    D a (gradient q) x = gradient (D a q) x := by
  let L := (toDual ℝ ℝ³).symm.toContinuousLinearEquiv
  have h := L.hasFDerivAt.comp x
    ((hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (L ∘ fderiv ℝ q) x a = L (fderiv ℝ (D a q) x)
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  apply congrArg L
  ext b
  change _ = D b (D a q) x
  rw [D_swap hq b a, D_two hq.contDiffAt]

private lemma D_transport {v : ℝ³ → ℝ³} (hv : ContDiff ℝ ∞ v) (a x : ℝ³) :
    D a (fun y => fderiv ℝ v y (v y)) x =
      fderiv ℝ v x (D a v x) + fderiv ℝ (D a v) x (v x) := by
  change fderiv ℝ (fun y => fderiv ℝ v y (v y)) x a =
    fderiv ℝ v x (D a v x) + D (v x) (D a v) x
  rw [fderiv_clm_apply ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (hv.differentiable (by simp) x), D_swap hv (v x), D_two hv.contDiffAt]
  rfl

/-- Applying one spatial derivative to the PDE produces two convection terms. -/
private lemma differentiated_eq {v : ℝ³ → ℝ³} {p : ℝ³ → ℝ} {u : ℝ³ → ℝ³}
    (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p)
    (he : ∀ x, u x + fderiv ℝ v x (v x) = Δ v x - gradient p x)
    (a x : ℝ³) :
    D a u x = Δ (D a v) x - gradient (D a p) x -
      (fderiv ℝ v x (D a v x) + fderiv ℝ (D a v) x (v x)) := by
  have hu : u = fun y => Δ v y - gradient p y - fderiv ℝ v y (v y) :=
    funext fun y => eq_sub_of_add_eq (he y)
  have hd := lap_diff hv x
  have hg := (grad_smooth hp).differentiable (by simp) x
  have hc := ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).clm_apply
    (hv.differentiable (by simp) x)
  rw [hu, ← D_lap hv, ← D_grad hp, ← D_transport hv]
  unfold D
  rw [fderiv_fun_sub (f := fun y => Δ v y - gradient p y) (hd.sub hg) hc,
    fderiv_fun_sub hd hg]
  rfl

/- Mixed derivatives on the half-closed slab. -/

private abbrev slab (T : ℝ) : Set (ℝ³ × ℝ) := univ ×ˢ Ico 0 T

private lemma slab_unique (T : ℝ) : UniqueDiffOn ℝ (slab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ico 0 T)

section
variable {T t : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ³ × ℝ → F}

private lemma space_slice (hf : ContDiffOn ℝ ∞ f (slab T)) (ht : t ∈ Ico 0 T)
    (a x : ℝ³) :
    D a (fun y => f (y,t)) x = fderivWithin ℝ f (slab T) (x,t) (a,0) := by
  have hd := hf.differentiableOn (by simp) (x,t) ⟨mem_univ _, ht⟩
  have h := hd.hasFDerivWithinAt.comp_hasFDerivAt (f := fun y => (y,t)) x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t) (Eventually.of_forall fun _ => ⟨mem_univ _, ht⟩)
  change fderiv ℝ (f ∘ fun y => (y,t)) x a = _
  rw [h.fderiv]
  rfl

private lemma time_slice (hf : ContDiffOn ℝ ∞ f (slab T)) (ht : t ∈ Ico 0 T)
    (x : ℝ³) :
    HasDerivWithinAt (fun s => f (x,s)) (fderivWithin ℝ f (slab T) (x,t) (0,1))
      (Ico 0 T) t := by
  have hd := hf.differentiableOn (by simp) (x,t) ⟨mem_univ _, ht⟩
  have hline : HasDerivAt (fun s : ℝ => (x,s)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hd.hasFDerivWithinAt.comp_hasDerivWithinAt t hline.hasDerivWithinAt
    (fun _ hs => ⟨mem_univ _, hs⟩)

private lemma local_time (ht : t ∈ Ico 0 T) : Ico 0 T ∈ 𝓝[Ici 0] t := by
  rw [← Ici_inter_Iio]
  exact inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)

end

private lemma mixed {T t : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (slab T)) (ht : t ∈ Ico 0 T) (a x : ℝ³) :
    HasDerivWithinAt (fun s => D a (v · s) x)
      (D a (fun y => derivWithin (v y ·) (Ici 0) t) x) (Ici 0) t := by
  let A := fderivWithin ℝ (↿v) (slab T)
  have hA : ContDiffOn ℝ ∞ A (slab T) :=
    hv.fderivWithin (slab_unique T) (by simp)
  have hdt : (fun y => derivWithin (v y ·) (Ici 0) t) =
      (fun y => A (y,t) (0,1)) := by
    funext y
    exact ((time_slice hv ht y).mono_of_mem_nhdsWithin (local_time ht)).derivWithin
      (uniqueDiffOn_Ici 0 t ht.1)
  have hx : (x,t) ∈ slab T := ⟨mem_univ _, ht⟩
  have hc : (x,t) ∈ closure (interior (slab T)) := by
    rw [slab, interior_prod_eq, interior_univ, interior_Ico, closure_prod_eq,
      closure_univ, closure_Ioo (ht.1.trans_lt ht.2).ne]
    exact ⟨mem_univ _, ht.1, ht.2.le⟩
  have hs := (hv _ hx).isSymmSndFDerivWithinAt (by simp; decide) (slab_unique T) hc hx
  let L := ContinuousLinearMap.apply ℝ ℝ³ ((0,1) : ℝ³ × ℝ)
  have hAx : DifferentiableAt ℝ (fun y => A (y,t)) x :=
    (slice_x (w := fun y s => A (y,s)) hA ht).differentiable (by simp) x
  have hax : D a (fun y => A (y,t) (0,1)) x =
      fderivWithin ℝ A (slab T) (x,t) (a,0) (0,1) := by
    change fderiv ℝ (L ∘ fun y => A (y,t)) x a = _
    rw [(L.hasFDerivAt.comp x hAx.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      ← space_slice hA ht]
    rfl
  rw [hdt, hax, show fderivWithin ℝ A (slab T) (x,t) (a,0) (0,1) =
    fderivWithin ℝ A (slab T) (x,t) (0,1) (a,0) from hs.eq _ _]
  have h := (ContinuousLinearMap.apply ℝ ℝ³ ((a,0) : ℝ³ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt
    t (time_slice hA ht x)
  apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (local_time ht)
  exact h.congr (fun s hs' => space_slice hv hs' a x) (space_slice hv ht a x)

/-- A vertical line in the domain has constant image. -/
private lemma vertical_zero {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (hz : ∀ y : ℝ³, ∀ s : ℝ, w (y + s • basisVec 2) = w y) (x : ℝ³) :
    fderiv ℝ w x (basisVec 2) = 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • basisVec 2) (basisVec 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec 2)).const_add x
  have hd : HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • basisVec 2) := by
    rw [zero_smul, add_zero]
    exact (hw.differentiable (by simp) x).hasFDerivAt
  have he : (w ∘ fun s : ℝ => x + s • basisVec 2) = fun _ => w x := funext (hz x)
  have h := hd.comp_hasDerivAt (0 : ℝ) hl
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

/-- The extra terms from differentiating the drift have zero horizontal curl contribution. -/
private lemma no_stretch {w : ℝ³ → ℝ³} {x : ℝ³}
    (hz : fderiv ℝ w x (basisVec 2) = 0) (hd : ∇⬝ w x = 0) :
    coordCLM 1 (fderiv ℝ w x (D (basisVec 0) w x)) =
    coordCLM 0 (fderiv ℝ w x (D (basisVec 1) w x)) := by
  rw [divergence_eq_sum_fderiv, Fin.sum_univ_three, hz] at hd
  simp only [PiLp.zero_apply, add_zero] at hd
  have hor (z : ℝ³) (i : Fin 3) : (fderiv ℝ w x z) i =
      z 0 * (fderiv ℝ w x (basisVec 0)) i + z 1 * (fderiv ℝ w x (basisVec 1)) i := by
    conv_lhs => rw [eq_sum_smul_basisVec z]
    simp [Fin.sum_univ_three, hz]
  rw [coordCLM_apply, coordCLM_apply, hor, hor (D (basisVec 1) w x)]
  unfold D
  rw [eq_neg_of_add_eq_zero_left hd]
  ring

private noncomputable def component (v : ℝ³ → ℝ → ℝ³) (i j : Fin 3) (x : ℝ³) (t : ℝ) :=
  coordCLM j (D (basisVec i) (v · t) x)

private lemma component_smooth {T : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (slab T)) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (↿(component v i j)) (slab T) := by
  have h := (hv.fderivWithin (m := ∞) (slab_unique T) (by simp)).clm_apply
    (contDiffOn_const (c := ((basisVec i,0) : ℝ³ × ℝ)))
  refine ((coordCLM j).contDiff.comp_contDiffOn h).congr ?_
  intro z hz
  exact congrArg (coordCLM j) (space_slice hv hz.2 (basisVec i) z.1)

private lemma component_periodic {v : ℝ³ → ℝ → ℝ³} {t : ℝ}
    (hp : IsOnePeriodic (v · t)) (i j : Fin 3) :
    IsOnePeriodic (component v i j · t) :=
  fun x k => congrArg (coordCLM j) (isOnePeriodic_fderiv hp (basisVec i) x k)

private lemma component_eq {T t : ℝ} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (slab T)) (ht : t ∈ Ico 0 T) (hp : ContDiff ℝ ∞ p)
    (he : ∀ x, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient p x) (i j : Fin 3) (x : ℝ³) :
    derivWithin (component v i j x) (Ici 0) t +
      fderiv ℝ (component v i j · t) x (v x t) =
      Δ (component v i j · t) x - D (basisVec j) (D (basisVec i) p) x -
        coordCLM j (fderiv ℝ (v · t) x (D (basisVec i) (v · t) x)) := by
  have hw := slice_x hv ht
  have hd := smooth_D hw (basisVec i)
  have htime := ((coordCLM j).hasFDerivAt.comp_hasDerivWithinAt t
    (mixed hv ht (basisVec i) x)).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  have hspace := ((coordCLM j).hasFDerivAt.comp x
    (hd.differentiable (by simp) x).hasFDerivAt).fderiv
  have hlap := (contDiff_infty.1 hd 2).contDiffAt.laplacian_CLM_comp_left
    (l := coordCLM j) (x := x)
  have hgrad : coordCLM j (gradient (D (basisVec i) p) x) =
      D (basisVec j) (D (basisVec i) p) x := by
    rw [coordCLM_apply, ← inner_basisVec, grad_inner]
    rfl
  change derivWithin (coordCLM j ∘ fun s => D (basisVec i) (v · s) x) (Ici 0) t +
    fderiv ℝ (coordCLM j ∘ D (basisVec i) (v · t)) x (v x t) =
    Δ (coordCLM j ∘ D (basisVec i) (v · t)) x - _ - _
  rw [htime, hspace, hlap, ContinuousLinearMap.comp_apply,
    differentiated_eq hw hp (u := fun y => derivWithin (v y ·) (Ici 0) t) he,
    map_sub, map_sub, map_add, hgrad, Function.comp_apply]
  ring

/-- Apply the scalar maximum principle to both signs. -/
private lemma bound {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hf : ContDiffOn ℝ ∞ (↿f) (slab T))
    (hp : ∀ t ∈ Ico 0 T, IsOnePeriodic (f · t))
    (he : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (f x) (Ici 0) t +
        fderiv ℝ (f · t) x (v x t) = Δ (f · t) x) :
    ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, |f x t| ≤ M := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  obtain ⟨M, hM⟩ := per_bdd (F := fun x => |f x 0|)
    (slice_x hf h0).continuous.abs (fun x k => congrArg _root_.abs (hp 0 h0 x k))
  have hx (t : ℝ) (ht : t ∈ Ico 0 T) : ContDiff ℝ 2 (f · t) :=
    contDiff_infty.1 (slice_x hf ht) 2
  have hd (x : ℝ³) (t : ℝ) (ht : t ∈ Ico 0 T) := slice_t hf x ht
  have hu := max_principle (f := f) (b := v) hf.continuousOn hx hd hp he
    (fun x => (le_abs_self _).trans (hM x))
  have hn : ∀ x, ∀ t ∈ Ico 0 T, -f x t ≤ M := by
    refine max_principle (f := fun x t => -f x t) (b := v) hf.continuousOn.neg
      (fun t ht => (hx t ht).neg) (fun x t ht => (hd x t ht).neg)
      (fun t ht x k => congrArg Neg.neg (hp t ht x k)) ?_
      (fun x => (neg_le_abs _).trans (hM x))
    intro x t ht
    have hneg := (hd x t ht).hasDerivWithinAt.neg.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    change derivWithin (-(f x)) (Ici 0) t + fderiv ℝ (-(f · t)) x (v x t) = Δ (-(f · t)) x
    rw [hneg, fderiv_neg, laplacian_neg, neg_apply, Pi.neg_apply,
      ← neg_add, he x t ht]
  exact ⟨M, fun x t ht => abs_le.mpr ⟨neg_le.mp (hn x t ht), hu x t ht⟩⟩

private theorem vorticity : H1 := by
  rintro u₀ _ T hT v p ⟨he, hd, _, hv, hp, hper, _⟩ hz
  let f := component v 0 1
  let g := component v 1 0
  have hf : ContDiffOn ℝ ∞ (↿f) (slab T) := component_smooth hv 0 1
  have hg : ContDiffOn ℝ ∞ (↿g) (slab T) := component_smooth hv 1 0
  have hper' (t : ℝ) (ht : t ∈ Ico 0 T) : IsOnePeriodic (fun x => f x t - g x t) :=
    fun x k => congrArg₂ (· - ·) (component_periodic (hper t ht) 0 1 x k)
      (component_periodic (hper t ht) 1 0 x k)
  have heq (x : ℝ³) (t : ℝ) (ht : t ∈ Ico 0 T) :
      derivWithin (f x - g x) (Ici 0) t +
        fderiv ℝ ((f · t) - (g · t)) x (v x t) = Δ ((f · t) - (g · t)) x := by
    have hft := slice_t hf x ht
    have hgt := slice_t hg x ht
    have hfx := slice_x hf ht
    have hgx := slice_x hg ht
    have htime := (hft.hasDerivWithinAt.sub hgt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 t ht.1)
    have hspace := ((hfx.differentiable (by simp) x).hasFDerivAt.sub
      (hgx.differentiable (by simp) x).hasFDerivAt).fderiv
    have hlap := (contDiff_infty.1 hfx 2).contDiffAt.laplacian_sub
      (x := x) (contDiff_infty.1 hgx 2).contDiffAt
    rw [htime, hspace, sub_apply, hlap, sub_add_sub_comm]
    have h := component_eq hv ht (slice_x hp ht) (fun y => he y t ht)
    have hcancel := no_stretch (vertical_zero (slice_x hv ht) (hz t ht) x) (hd x t ht)
    unfold f g
    rw [h 0 1 x, h 1 0 x, D_swap (slice_x hp ht) (basisVec 1) (basisVec 0), hcancel]
    ring
  obtain ⟨M, hM⟩ := bound hT (f := fun x t => f x t - g x t) (v := v)
    (hf.sub hg) hper' heq
  refine ⟨M, fun x t ht => ?_⟩
  have h := hM x t ht
  simp only [f, g, component, coordCLM_apply] at h
  exact h

end PeriodicVorticity

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1.H1 :=
  PeriodicVorticity.vorticity
