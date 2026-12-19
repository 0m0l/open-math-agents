import OMAStatements.S_mo_298375

/-!
# Disproof of MathOverflow 298375

The answer to the question is no, already for `d = 2`. Let `u` be a standard Gaussian vector in the
plane, let `J (x, y) = (-y, x)` be the rotation by a right angle, and put
`X(t) = u + t J u` and `Y(t) = u - t J u` for `t ∈ [0,1]`.

* For each fixed `l ∈ ℝ²`, let `R` be the reflection of the plane in the line through `l` (in the
  zero subspace when `l = 0`). Then `R` fixes `l` and negates `l^⊥`, which contains the vector
  `(l 1, -l 0)`. Hence `l' X(R u) = l' Y(u)` as paths, and `R u` is again standard Gaussian
  (`stdGaussian_map`). So `l' X` and `l' Y` have the same law on `C([0,1], ℝ)`.
* The continuous statistic `w ↦ w(1)₁ - w(0)₁ - w(0)₀` vanishes identically on `X`, but equals
  `-2 u₀` on `Y`, which has variance `4` (`variance_dual_stdGaussian`). So `X` and `Y` do not have
  the same law on `C([0,1], ℝ²)`.

The rotation idea is from Nate Eldredge's comment on the question, which gives a counterexample
for the two-point time set `{0, 1}`; the paths here are continuous on all of `[0,1]`.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.D_mo_298375

open OMA.S_mo_298375

/-- The statement's σ-algebra on a path space is its Borel σ-algebra. -/
instance pathBorelSpace (E : Type) [TopologicalSpace E] :
    BorelSpace C(Set.Icc (0 : ℝ) 1, E) :=
  ⟨rfl⟩

/-- The Euclidean plane, the sample space of the counterexample. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The random path `t ↦ u + s t J u`, where `J (x, y) = (-y, x)`, as a continuous map from the
sample `u` to the path space. `X` is `pathMap 1` and `Y` is `pathMap (-1)`. -/
noncomputable def pathMap (s : ℝ) : C(E2, C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) :=
  ContinuousMap.curry
    ⟨fun p : E2 × Set.Icc (0 : ℝ) 1 =>
      ![p.1 0 - s * (p.2 : ℝ) * p.1 1, p.1 1 + s * (p.2 : ℝ) * p.1 0], by fun_prop⟩

lemma pathMap_apply (s : ℝ) (u : E2) (t : Set.Icc (0 : ℝ) 1) :
    pathMap s u t = ![u 0 - s * (t : ℝ) * u 1, u 1 + s * (t : ℝ) * u 0] :=
  rfl

/-- `proj l` is postcomposition with a continuous linear form, hence continuous. -/
lemma continuous_proj {d : ℕ} (l : Fin d → ℝ) : Continuous (proj l) := by
  have h : proj l = ContinuousMap.comp
      (⟨fun v : Fin d → ℝ => ∑ i, l i * v i, by fun_prop⟩ : C(Fin d → ℝ, ℝ)) := by
    funext x
    ext t
    rfl
  rw [h]
  exact ContinuousMap.continuous_postcomp _

/-- The reflection of the plane in the line through `l` (in `{0}` when `l = 0`). -/
noncomputable def refl (l : Fin 2 → ℝ) : E2 ≃ₗᵢ[ℝ] E2 :=
  (ℝ ∙ (WithLp.toLp 2 l : E2)).reflection

lemma refl_fix (l : Fin 2 → ℝ) (u : E2) :
    l 0 * refl l u 0 + l 1 * refl l u 1 = l 0 * u 0 + l 1 * u 1 := by
  have hl : refl l (WithLp.toLp 2 l) = WithLp.toLp 2 l :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have h := (refl l).inner_map_map (WithLp.toLp 2 l) u
  rw [hl] at h
  simp [PiLp.inner_apply, Fin.sum_univ_two] at h
  linarith

lemma refl_flip (l : Fin 2 → ℝ) (u : E2) :
    l 1 * refl l u 0 - l 0 * refl l u 1 = -(l 1 * u 0 - l 0 * u 1) := by
  set m : E2 := WithLp.toLp 2 ![l 1, -l 0] with hm_def
  have hm : m ∈ (ℝ ∙ (WithLp.toLp 2 l : E2))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [m, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hRm : refl l m = -m := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hm
  have h := (refl l).inner_map_map m u
  rw [hRm, inner_neg_left] at h
  simp [m, PiLp.inner_apply, Fin.sum_univ_two] at h
  linarith

/-- The reflection exchanges the two projected paths. -/
lemma proj_refl (l : Fin 2 → ℝ) (u : E2) :
    proj l (pathMap 1 (refl l u)) = proj l (pathMap (-1) u) := by
  ext t
  have h1 := refl_fix l u
  have h2 := refl_flip l u
  simp only [proj, pathMap_apply, ContinuousMap.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination h1 + (t : ℝ) * h2

/-- For every `l`, the projected processes `l' X` and `l' Y` are equal in law. -/
lemma projected_laws (l : Fin 2 → ℝ) :
    IdentDistrib (fun u => proj l (pathMap 1 u)) (fun u => proj l (pathMap (-1) u))
      (stdGaussian E2) (stdGaussian E2) where
  aemeasurable_fst := ((continuous_proj l).comp (pathMap 1).continuous).measurable.aemeasurable
  aemeasurable_snd := ((continuous_proj l).comp (pathMap (-1)).continuous).measurable.aemeasurable
  map_eq := by
    have hf : Measurable (fun u => proj l (pathMap 1 u)) :=
      ((continuous_proj l).comp (pathMap 1).continuous).measurable
    have hc : (fun u => proj l (pathMap (-1) u)) = (fun u => proj l (pathMap 1 u)) ∘ refl l := by
      funext u
      exact (proj_refl l u).symm
    rw [hc, ← Measure.map_map hf (refl l).continuous.measurable, stdGaussian_map]

/-- The endpoint statistic separating the two laws. -/
def stat (w : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ)) : ℝ := w 1 1 - w 0 1 - w 0 0

lemma continuous_stat : Continuous stat := by
  unfold stat
  fun_prop

lemma stat_one (u : E2) : stat (pathMap 1 u) = 0 := by
  simp [stat, pathMap_apply]

lemma stat_neg_one (u : E2) : stat (pathMap (-1) u) = -2 * u 0 := by
  simp [stat, pathMap_apply]
  ring

/-- The whole-path laws of `X` and `Y` differ. -/
lemma laws_ne : ¬ IdentDistrib (pathMap 1) (pathMap (-1)) (stdGaussian E2) (stdGaussian E2) := by
  intro h
  have hv := (h.comp continuous_stat.measurable).variance_eq
  have h0 : stat ∘ pathMap 1 = 0 := funext stat_one
  set L : StrongDual ℝ E2 := (-2 : ℝ) • EuclideanSpace.proj (0 : Fin 2) with hL_def
  have hL : stat ∘ pathMap (-1) = ⇑L := by
    funext u
    simp [L, stat_neg_one]
  rw [h0, hL, variance_zero, variance_dual_stdGaussian] at hv
  have hL0 : L ≠ 0 := by
    intro hL0
    have h1 := congrArg (fun f : StrongDual ℝ E2 => f (EuclideanSpace.single 0 1)) hL0
    simp [L] at h1
  exact (norm_ne_zero_iff.mpr hL0) ((pow_eq_zero_iff two_ne_zero).mp hv.symm)

end OMA.D_mo_298375

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298375.main) := by
  intro h
  exact D_mo_298375.laws_ne (h 2 le_rfl D_mo_298375.E2 D_mo_298375.E2
    (stdGaussian D_mo_298375.E2) (stdGaussian D_mo_298375.E2) inferInstance inferInstance
    (D_mo_298375.pathMap 1) (D_mo_298375.pathMap (-1))
    (D_mo_298375.pathMap 1).continuous.measurable (D_mo_298375.pathMap (-1)).continuous.measurable
    D_mo_298375.projected_laws)
