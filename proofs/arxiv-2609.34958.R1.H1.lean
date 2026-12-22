import OMAReductions.R_arxiv_2609_34958_R1

-- Step H1 of reduction arxiv-2609.34958.R1 (reductions/arxiv-2609.34958.R1.lean)
-- Credit: @dynamicwebpaige
--
-- We prove `OMA.R_arxiv_2609_34958_R1.H1`, i.e., `(quotients n).Nonempty` for all `n ≥ 5`
-- (in fact for all `n ≥ 3`), using the first spherical harmonic `u(x) = x_0` on `S^n`.
--   * `f(y) = y_0` is smooth on `ℝ^{n+1}` with gradient `e_0` and tangential gradient
--     `g(x) = e_0 - x_0 x`, giving `SobolevGraph u g` and `MemLp u (2^*)`;
--   * `(|u(x)|^{2^*}) • x` is antipodally odd, so its barycenter integral vanishes;
--   * `|u|` takes value `1` at `e_0` and `0` at `e_1`, so strict Jensen gives `0 < defect u`;
--   * we also record the exact Dirichlet energy `∫ ‖g‖^2 = (n / (n + 1)) * |S^n|`.

open MeasureTheory
open scoped ContDiff ENNReal

namespace OMA.Aux_arxiv_2609_34958_R1_H1

open OMA.S_arxiv_2609_34958
open OMA.R_arxiv_2609_34958_R1

noncomputable def e0 (n : ℕ) : Space n :=
  EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)

noncomputable def coord0 (n : ℕ) : Space n → ℝ :=
  fun y => y 0

lemma coord0_eq_inner (n : ℕ) (y : Space n) :
    coord0 n y = inner ℝ (e0 n) y := by
  simp [coord0, e0, EuclideanSpace.inner_single_left]

lemma contDiff_coord0 (n : ℕ) : ContDiff ℝ ∞ (coord0 n) := by
  have hfun : coord0 n = ⇑(InnerProductSpace.toDual ℝ (Space n) (e0 n)) := by
    ext y
    exact coord0_eq_inner n y
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (Space n) (e0 n)).contDiff

lemma gradient_coord0 (n : ℕ) (y : Space n) :
    gradient (coord0 n) y = e0 n := by
  have hfun : coord0 n = ⇑(InnerProductSpace.toDual ℝ (Space n) (e0 n)) := by
    ext z
    exact coord0_eq_inner n z
  rw [hfun]
  have hfd : HasFDerivAt (⇑(InnerProductSpace.toDual ℝ (Space n) (e0 n)))
      (InnerProductSpace.toDual ℝ (Space n) (e0 n)) y :=
    (InnerProductSpace.toDual ℝ (Space n) (e0 n)).hasFDerivAt
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

lemma tangentialGradient_coord0 (n : ℕ) (x : Sphere n) :
    tangentialGradient (coord0 n) x = e0 n - (x.val 0) • x.val := by
  unfold tangentialGradient
  dsimp only
  rw [gradient_coord0, ← coord0_eq_inner]
  rfl

lemma norm_sq_tangentialGradient_coord0 (n : ℕ) (x : Sphere n) :
    ‖tangentialGradient (coord0 n) x‖ ^ 2 = 1 - (x.val 0) ^ 2 := by
  rw [tangentialGradient_coord0]
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.prop
  have he0 : ‖e0 n‖ = 1 := by
    simp [e0]
  have hinner : inner ℝ (e0 n) x.val = x.val 0 := (coord0_eq_inner n x.val).symm
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hinner, he0, hx]
  have habs : |x.val 0| ^ 2 = (x.val 0) ^ 2 := sq_abs (x.val 0)
  nlinarith [habs]

lemma integral_norm_sq_tangentialGradient_coord0 (n : ℕ) :
    ∫ x : Sphere n, ‖tangentialGradient (coord0 n) x‖ ^ 2 ∂(surface n) =
      ((n : ℝ) / ((n : ℝ) + 1)) * ((surface n) Set.univ).toReal := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  simp_rw [norm_sq_tangentialGradient_coord0]
  have h1 : Integrable (fun _ : Sphere n => (1 : ℝ)) (surface n) := integrable_const 1
  have h2 : Integrable (fun x : Sphere n => (x.val 0) ^ 2) (surface n) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) 0).comp
      continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub h1 h2, integral_const, smul_eq_mul, mul_one, Measure.real_def,
    integral_coord_sq n 0]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hn1.ne']
  ring

lemma sobolevGraph_coord0 (n : ℕ) :
    SobolevGraph (fun x : Sphere n => coord0 n x.val) (tangentialGradient (coord0 n)) := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  have hu_cont : Continuous (fun x : Sphere n => coord0 n x.val) :=
    (contDiff_coord0 n).continuous.comp continuous_subtype_val
  have hg_cont : Continuous (tangentialGradient (coord0 n)) := by
    have hfun : tangentialGradient (coord0 n) = fun x : Sphere n => e0 n - (x.val 0) • x.val :=
      funext (tangentialGradient_coord0 n)
    rw [hfun]
    exact continuous_const.sub (hu_cont.smul continuous_subtype_val)
  refine ⟨hu_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hg_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  intro ε hε
  refine ⟨coord0 n, contDiff_coord0 n, ?_⟩
  simp [hε]

lemma barycenter_coord0 (n : ℕ) :
    (∫ x : Sphere n, (|coord0 n x.val| ^ exponent n) • x.val ∂(surface n)) = 0 := by
  refine integral_odd_eq_zero fun x => ?_
  have hneg : coord0 n (-x.val) = -coord0 n x.val := by
    simp [coord0]
  rw [hneg, abs_neg, smul_neg]

lemma defect_coord0_pos (n : ℕ) (hn : 3 ≤ n) :
    0 < defect (fun x : Sphere n => coord0 n x.val) := by
  have hu_cont : Continuous (fun x : Sphere n => coord0 n x.val) :=
    (contDiff_coord0 n).continuous.comp continuous_subtype_val
  refine defect_pos_of_continuous_nonconst_abs hn hu_cont ?_
  let p0 : Sphere n :=
    ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]
      simp⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let p1 : Sphere n :=
    ⟨EuclideanSpace.single i1 (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]
      simp⟩
  refine ⟨p0, p1, ?_⟩
  have hp0 : coord0 n p0.val = 1 := by
    simp [coord0, p0]
  have hp1 : coord0 n p1.val = 0 := by
    have hne : (0 : Fin (n + 1)) ≠ i1 := by
      intro h
      have := congr_arg Fin.val h
      simp [i1] at this
    simp [coord0, p1, hne]
  rw [hp0, hp1]
  norm_num

lemma quotients_nonempty_of_three_le (n : ℕ) (hn : 3 ≤ n) :
    (quotients n).Nonempty := by
  have : IsFiniteMeasure (surface n) := surface_isFiniteMeasure n
  let u : Sphere n → ℝ := fun x => coord0 n x.val
  let g : Sphere n → Space n := tangentialGradient (coord0 n)
  have hu_cont : Continuous u :=
    (contDiff_coord0 n).continuous.comp continuous_subtype_val
  have hsob : SobolevGraph u g := sobolevGraph_coord0 n
  have hmem : MemLp u (ENNReal.ofReal (exponent n)) (surface n) :=
    hu_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hbar : (∫ x : Sphere n, (|u x| ^ exponent n) • x.val ∂(surface n)) = 0 :=
    barycenter_coord0 n
  have hdef : 0 < defect u := defect_coord0_pos n hn
  exact ⟨((∫ x : Sphere n, ‖g x‖ ^ 2 ∂(surface n)) -
    ((n : ℝ) * ((n : ℝ) - 2) / 4) * defect u) / defect u,
    u, g, hsob, hmem, hbar, hdef, rfl⟩

end OMA.Aux_arxiv_2609_34958_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_34958_R1.H1 :=
  fun n hn => OMA.Aux_arxiv_2609_34958_R1_H1.quotients_nonempty_of_three_le n (by omega)
