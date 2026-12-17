import OMAStatements.S_mo_339483

open OMA.S_mo_339483
open Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_339483.main := by
  intro m n G φ x A ΓM ΓN hG hφ hzero hA
  have dg := hG.differentiable (by decide)
  have dp := hφ.differentiable (by decide)
  have ddg : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) (by decide)).differentiable_one
  have ddp : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by decide)).differentiable_one
  let B := fun y : Model m => (ContinuousLinearMap.id ℝ (Model m)).prod (fderiv ℝ φ y)
  have hg (y : Model m) : HasFDerivAt (graphMap φ) (B y) y :=
    (hasFDerivAt_id y).prodMk (dp y).hasFDerivAt
  have hz : (fun y => G (graphMap φ y)) =ᶠ[𝓝 x] (fun _ => (0 : Model n)) := hzero
  have hdz := hz.fderiv (𝕜 := ℝ)
  have hfirst (v : Model m) :
      (fun y => fderiv ℝ G (graphMap φ y) (v, fderiv ℝ φ y v)) =ᶠ[𝓝 x]
        (fun _ => (0 : Model n)) := by
    filter_upwards [hdz] with y hy
    have hc : fderiv ℝ (fun t => G (graphMap φ t)) y =
        (fderiv ℝ G (graphMap φ y)).comp (B y) :=
      ((dg (graphMap φ y)).hasFDerivAt.comp y (hg y)).fderiv
    rw [hc, fderiv_const_apply] at hy
    have hv := DFunLike.congr_fun hy v
    simpa [B] using hv
  have hsecond (v : Model m) :
      fderiv ℝ G (graphMap φ x) (0, fderiv ℝ (fderiv ℝ φ) x v v) +
        fderiv ℝ (fderiv ℝ G) (graphMap φ x)
          (v, fderiv ℝ φ x v) (v, fderiv ℝ φ x v) = 0 := by
    have h1 := (ddg (graphMap φ x)).hasFDerivAt.comp x (hg x)
    have h2 := (ddp x).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)
    have h3 := (hasFDerivAt_const v x).prodMk h2
    have h4 := h1.clm_apply h3
    have he := (hfirst v).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_apply] at he
    have hf := h4.fderiv
    change fderiv ℝ (fun y => fderiv ℝ G (graphMap φ y) (v, fderiv ℝ φ y v)) x = _ at hf
    rw [hf] at he
    have hv := DFunLike.congr_fun he v
    simpa [B] using hv
  let D := fderiv ℝ G (graphMap φ x)
  let P := fderiv ℝ φ x
  have hp (v : Model m) : D (v, P v) = 0 := (hfirst v).eq_of_nhds
  have hsplit (v : Model m) (w : Model n) : D (v, w) = D (v, 0) + A w := by
    have he : (v, w) = (v, (0 : Model n)) + ((0 : Model m), w) := by simp
    rw [he, map_add]
    exact congrArg (D (v, 0) + ·) (hA w)
  have hvel (v : Model m) : velocity D A v = P v := by
    have he := hp v
    rw [hsplit] at he
    apply A.injective
    simp [velocity]
    exact (eq_neg_of_add_eq_zero_right he).symm
  have hsplit' (v : Model m) (w : Model n) : D (v, w) = A (w - P v) := by
    rw [hsplit, map_sub]
    have he := hp v
    rw [hsplit] at he
    rw [eq_neg_of_add_eq_zero_right he]
    abel
  have hterm (v : Model m) :
      fderiv ℝ (fderiv ℝ G) (graphMap φ x) (v, P v) (v, P v) -
        D (ΓM v v, ΓN (P v) (P v)) =
      -A (fderiv ℝ (fderiv ℝ φ) x v v + ΓN (P v) (P v) - P (ΓM v v)) := by
    have he := hsecond v
    change D (0, _) + _ = 0 at he
    rw [hA] at he
    rw [eq_neg_of_add_eq_zero_right he, hsplit']
    simp only [map_sub, map_add]
    abel
  have htotal : criterion G (graphMap φ x) A ΓM ΓN = -A (tension φ ΓM ΓN x) := by
    unfold criterion tension
    change (∑ i : Fin m, _) = -A (∑ i : Fin m, _)
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    change _ - D _ = _
    rw [hvel]
    exact hterm (axis i)
  rw [htotal, neg_eq_zero]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply A.injective
    simpa using h
