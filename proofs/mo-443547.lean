import OMAStatements.S_mo_443547

/-!
Disproof. The statement allows any Lie group structure on Euclidean space in any global chart.
We use a ten dimensional group with four generating fields of step four, and a domain bounded below
by a continuous graph over the first coordinate hyperplane. The limit function u vanishes outside
the domain, but trace type functionals separate it from all test functions of the domain.
-/

section PartA

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open OMA.S_mo_443547

namespace CE

abbrev P := E 10

/-- basis vector -/
noncomputable def e (i : Fin 10) : P := EuclideanSpace.single i 1

variable (A B : ℝ → ℝ)

noncomputable def gmul (a b : P) : P := !₂[
  a 0 + b 0, a 1 + b 1, a 2 + b 2, a 3 + b 3,
  a 4 + b 4 + a 1 * b 3,
  a 5 + b 5 + a 1 * b 4 + a 1 ^ 2 / 2 * b 3,
  a 6 - A (a 0) * a 3 + (b 6 - A (b 0) * b 3) + a 1 * b 5 + a 1 ^ 2 / 2 * b 4 + a 1 ^ 3 / 6 * b 3
    + A (a 0 + b 0) * (a 3 + b 3),
  a 7 + b 7 + a 2 * b 3,
  a 8 + b 8 + a 2 * b 7 + a 2 ^ 2 / 2 * b 3,
  a 9 - B (a 0) * a 3 + (b 9 - B (b 0) * b 3) + a 2 * b 8 + a 2 ^ 2 / 2 * b 7 + a 2 ^ 3 / 6 * b 3
    + B (a 0 + b 0) * (a 3 + b 3)]

noncomputable def ginv (a : P) : P := !₂[
  - a 0, - a 1, - a 2, - a 3,
  - a 4 + a 1 * a 3,
  - a 5 + a 1 * a 4 - a 1 ^ 2 / 2 * a 3,
  - (a 6 - A (a 0) * a 3) + a 1 * a 5 - a 1 ^ 2 / 2 * a 4 + a 1 ^ 3 / 6 * a 3 + A (- a 0) * (- a 3),
  - a 7 + a 2 * a 3,
  - a 8 + a 2 * a 7 - a 2 ^ 2 / 2 * a 3,
  - (a 9 - B (a 0) * a 3) + a 2 * a 8 - a 2 ^ 2 / 2 * a 7 + a 2 ^ 3 / 6 * a 3 + B (- a 0) * (- a 3)]

lemma cd_coord (i : Fin 10) : ContDiff ℝ ∞ (fun p : P => p i) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma coordinates (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    Coordinates (gmul A B) (ginv A B) := by
  refine ⟨?_, ?_, ?_, 0, ?_⟩
  · rw [contDiff_euclidean]
    have h1 : ∀ i : Fin 10, ContDiff ℝ ∞ (fun p : P × P => p.1 i) := fun i =>
      (cd_coord i).comp contDiff_fst
    have h2 : ∀ i : Fin 10, ContDiff ℝ ∞ (fun p : P × P => p.2 i) := fun i =>
      (cd_coord i).comp contDiff_snd
    have hA1 := hA.comp (h1 0)
    have hA2 := hA.comp (h2 0)
    have hA3 := hA.comp ((h1 0).add (h2 0))
    have hB1 := hB.comp (h1 0)
    have hB2 := hB.comp (h2 0)
    have hB3 := hB.comp ((h1 0).add (h2 0))
    simp only [Function.comp_def] at hA1 hA2 hA3 hB1 hB2 hB3
    intro i
    fin_cases i <;> simp [Function.uncurry, gmul] <;> fun_prop
  · rw [contDiff_euclidean]
    have h1 := cd_coord
    have hA1 := hA.comp (h1 0)
    have hA2 := hA.comp (h1 0).neg
    have hB1 := hB.comp (h1 0)
    have hB2 := hB.comp (h1 0).neg
    simp only [Function.comp_def] at hA1 hA2 hB1 hB2
    intro i
    fin_cases i <;> simp [ginv] <;> fun_prop
  · intro x y z
    ext i
    fin_cases i <;> simp [gmul] <;> ring_nf
  · intro x
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [gmul, ginv] <;> ring_nf

end CE

end PartA

section PartB

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open OMA.S_mo_443547

namespace CE

variable (A B : ℝ → ℝ)

/-- the horizontal fields -/
noncomputable def X (j : Fin 4) (p : P) : P :=
  match j with
  | 0 => !₂[1, 0, 0, 0, 0, 0, p 3 * deriv A (p 0), 0, 0, p 3 * deriv B (p 0)]
  | 1 => !₂[0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => !₂[0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 3 => !₂[0, 0, 0, 1, p 1, p 1 ^ 2 / 2, p 1 ^ 3 / 6 + A (p 0), p 2, p 2 ^ 2 / 2,
      p 2 ^ 3 / 6 + B (p 0)]

lemma fderiv_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → F} {x v : P} {d : F}
    (hf : DifferentiableAt ℝ f x) (h : HasDerivAt (fun s : ℝ => f (x + s • v)) d 0) :
    fderiv ℝ f x v = d := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0:ℝ) h1).unique h

lemma fderiv_comp_apply {f : P → P} {x v : P} (hf : DifferentiableAt ℝ f x) (i : Fin 10) :
    (fderiv ℝ f x v) i = fderiv ℝ (fun y => f y i) x v := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
  have h2 := h.fderiv
  have h3 : fderiv ℝ (fun y => f y i) x = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ f x) := h2
  rw [h3]; rfl

lemma cd_deriv {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (deriv A) :=
  (contDiff_infty_iff_deriv.1 hA).2

lemma X_contDiff (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (j : Fin 4) :
    ContDiff ℝ ∞ (X A B j) := by
  have h1 := cd_coord
  have hA1 := hA.comp (h1 0)
  have hA2 := (cd_deriv hA).comp (h1 0)
  have hB1 := hB.comp (h1 0)
  have hB2 := (cd_deriv hB).comp (h1 0)
  simp only [Function.comp_def] at hA1 hA2 hB1 hB2
  rw [contDiff_euclidean]
  intro i
  fin_cases j <;> fin_cases i <;> simp [X] <;> fun_prop

lemma gmul_diff (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (a : P) :
    Differentiable ℝ (gmul A B a) := by
  have h := (coordinates A B hA hB).1
  have h2 : ContDiff ℝ ∞ (fun b : P => Function.uncurry (gmul A B) (a, b)) :=
    h.comp (contDiff_const.prodMk contDiff_id)
  exact h2.differentiable (by simp)

lemma line_comp {A : ℝ → ℝ} (hA : Differentiable ℝ A) {g : ℝ → ℝ} {m : ℝ}
    (hg : HasDerivAt g m 0) : HasDerivAt (fun s => A (g s)) (deriv A (g 0) * m) 0 :=
  (hA (g 0)).hasDerivAt.comp (0:ℝ) hg

lemma X_inv (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (j : Fin 4) (a x : P) :
    fderiv ℝ (gmul A B a) x (X A B j x) = X A B j (gmul A B a x) := by
  have hd := gmul_diff A B hA hB a
  have hAd := hA.differentiable (by simp)
  have hBd := hB.differentiable (by simp)
  ext i
  rw [fderiv_comp_apply (hd x)]
  set v := X A B j x with hv
  have H : ∀ i, HasDerivAt (fun s : ℝ => x i + s * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)
  have HA : HasDerivAt (fun s : ℝ => A (x 0 + s * v 0)) (deriv A (x 0) * v 0) 0 :=
    (line_comp hAd (H 0)).congr_deriv (by simp)
  have HB : HasDerivAt (fun s : ℝ => B (x 0 + s * v 0)) (deriv B (x 0) * v 0) 0 :=
    (line_comp hBd (H 0)).congr_deriv (by simp)
  have HA' : HasDerivAt (fun s : ℝ => A (a 0 + (x 0 + s * v 0))) (deriv A (a 0 + x 0) * v 0) 0 :=
    (line_comp hAd ((H 0).const_add (a 0))).congr_deriv (by simp)
  have HB' : HasDerivAt (fun s : ℝ => B (a 0 + (x 0 + s * v 0))) (deriv B (a 0 + x 0) * v 0) 0 :=
    (line_comp hBd ((H 0).const_add (a 0))).congr_deriv (by simp)
  have hdi : DifferentiableAt ℝ (fun y => gmul A B a y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).comp x (hd x)
  refine fderiv_line hdi ?_
  have K0 := (H 0).const_add (a 0)
  have K1 := (H 1).const_add (a 1)
  have K2 := (H 2).const_add (a 2)
  have K3 := (H 3).const_add (a 3)
  have K4 := ((H 4).const_add (a 4)).add ((H 3).const_mul (a 1))
  have K5 := (((H 5).const_add (a 5)).add ((H 4).const_mul (a 1))).add ((H 3).const_mul (a 1 ^ 2 / 2))
  have K7 := ((H 7).const_add (a 7)).add ((H 3).const_mul (a 2))
  have K8 := (((H 8).const_add (a 8)).add ((H 7).const_mul (a 2))).add ((H 3).const_mul (a 2 ^ 2 / 2))
  have K6 := (((((((H 6).sub (HA.mul (H 3))).const_add (a 6 - A (a 0) * a 3)).add
    ((H 5).const_mul (a 1))).add ((H 4).const_mul (a 1 ^ 2 / 2))).add
    ((H 3).const_mul (a 1 ^ 3 / 6)))).add (HA'.mul ((H 3).const_add (a 3)))
  have K9 := (((((((H 9).sub (HB.mul (H 3))).const_add (a 9 - B (a 0) * a 3)).add
    ((H 8).const_mul (a 2))).add ((H 7).const_mul (a 2 ^ 2 / 2))).add
    ((H 3).const_mul (a 2 ^ 3 / 6)))).add (HB'.mul ((H 3).const_add (a 3)))
  fin_cases i
  · refine K0.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul]
  · refine K1.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul]
  · refine K2.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul]
  · refine K3.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul]
  · refine K4.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul]; ring
  · refine K5.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul]; ring
  · refine K6.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul] <;> ring
  · refine K7.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul]; ring
  · refine K8.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul]; ring
  · refine K9.congr_deriv ?_
    rw [hv]; fin_cases j <;> simp [X, gmul] <;> ring

end CE

end PartB

section PartC

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open OMA.S_mo_443547

namespace CE

variable (A B : ℝ → ℝ)

noncomputable def S1 (p : P) : P := !₂[0, 0, 0, 0, 1, p 1, p 1 ^ 2 / 2, 0, 0, 0]
noncomputable def S2 (p : P) : P := !₂[0, 0, 0, 0, 0, 1, p 1, 0, 0, 0]
noncomputable def S3 (_ : P) : P := !₂[0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
noncomputable def R1 (p : P) : P := !₂[0, 0, 0, 0, 0, 0, 0, 1, p 2, p 2 ^ 2 / 2]
noncomputable def R2 (p : P) : P := !₂[0, 0, 0, 0, 0, 0, 0, 0, 1, p 2]
noncomputable def R3 (_ : P) : P := !₂[0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- derivative of a field along a constant field, through components -/
lemma fderiv_eq_of_comp {f : P → P} {x v d : P} (hf : DifferentiableAt ℝ f x)
    (h : ∀ i, HasDerivAt (fun s : ℝ => f (x + s • v) i) (d i) 0) : fderiv ℝ f x v = d := by
  ext i
  rw [fderiv_comp_apply hf]
  exact fderiv_line (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt).comp x hf) (h i)

lemma smooth_S : ContDiff ℝ ∞ S1 ∧ ContDiff ℝ ∞ S2 ∧ ContDiff ℝ ∞ R1 ∧ ContDiff ℝ ∞ R2 := by
  have h1 := cd_coord
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [contDiff_euclidean] <;> intro i <;> fin_cases i <;>
    simp [S1, S2, R1, R2] <;> fun_prop

lemma d_aff (a v : ℝ) : HasDerivAt (fun s : ℝ => a + s * v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const v).const_add a

lemma d_sq (a : ℝ) : HasDerivAt (fun s : ℝ => (a + s) ^ 2 / 2) a 0 := by
  have := (((hasDerivAt_id (0:ℝ)).const_add a).pow 2).div_const 2
  refine this.congr_deriv ?_
  simp

lemma d_cu (a c : ℝ) : HasDerivAt (fun s : ℝ => (a + s) ^ 3 / 6 + c) (a ^ 2 / 2) 0 := by
  have := ((((hasDerivAt_id (0:ℝ)).const_add a).pow 3).div_const 6).add_const c
  refine this.congr_deriv ?_
  simp; ring

lemma d_cu0 (a : ℝ) : HasDerivAt (fun s : ℝ => (a + s) ^ 3 / 6) (a ^ 2 / 2) 0 := by
  simpa using d_cu a 0

lemma d_id (a : ℝ) : HasDerivAt (fun s : ℝ => a + s) 1 0 := by
  simpa using (hasDerivAt_id (0:ℝ)).const_add a

lemma br1 (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    VectorField.lieBracket ℝ (X A B 1) (X A B 3) = S1 := by
  funext x
  have hc : fderiv ℝ (X A B 1) x = 0 := by
    have : X A B 1 = fun _ => X A B 1 0 := by funext p; simp [X]
    rw [this]; simp
  rw [VectorField.lieBracket, hc]
  simp only [ContinuousLinearMap.zero_apply, sub_zero]
  refine fderiv_eq_of_comp ((X_contDiff A B hA hB 3).differentiable (by simp) x) ?_
  intro i
  fin_cases i <;> simp [X, S1, hasDerivAt_const, d_id, d_sq, d_cu0]

lemma br2 : VectorField.lieBracket ℝ (X A B 1) S1 = S2 := by
  funext x
  have hc : fderiv ℝ (X A B 1) x = 0 := by
    have : X A B 1 = fun _ => X A B 1 0 := by funext p; simp [X]
    rw [this]; simp
  rw [VectorField.lieBracket, hc]
  simp only [ContinuousLinearMap.zero_apply, sub_zero]
  refine fderiv_eq_of_comp (smooth_S.1.differentiable (by simp) x) ?_
  intro i
  fin_cases i <;> simp [X, S1, S2, hasDerivAt_const, d_id, d_sq, d_cu0]

lemma br3 : VectorField.lieBracket ℝ (X A B 1) S2 = S3 := by
  funext x
  have hc : fderiv ℝ (X A B 1) x = 0 := by
    have : X A B 1 = fun _ => X A B 1 0 := by funext p; simp [X]
    rw [this]; simp
  rw [VectorField.lieBracket, hc]
  simp only [ContinuousLinearMap.zero_apply, sub_zero]
  refine fderiv_eq_of_comp (smooth_S.2.1.differentiable (by simp) x) ?_
  intro i
  fin_cases i <;> simp [X, S2, S3, hasDerivAt_const, d_id, d_sq, d_cu0]

lemma br1' (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    VectorField.lieBracket ℝ (X A B 2) (X A B 3) = R1 := by
  funext x
  have hc : fderiv ℝ (X A B 2) x = 0 := by
    have : X A B 2 = fun _ => X A B 2 0 := by funext p; simp [X]
    rw [this]; simp
  rw [VectorField.lieBracket, hc]
  simp only [ContinuousLinearMap.zero_apply, sub_zero]
  refine fderiv_eq_of_comp ((X_contDiff A B hA hB 3).differentiable (by simp) x) ?_
  intro i
  fin_cases i <;> simp [X, R1, hasDerivAt_const, d_id, d_sq, d_cu0]

lemma br2' : VectorField.lieBracket ℝ (X A B 2) R1 = R2 := by
  funext x
  have hc : fderiv ℝ (X A B 2) x = 0 := by
    have : X A B 2 = fun _ => X A B 2 0 := by funext p; simp [X]
    rw [this]; simp
  rw [VectorField.lieBracket, hc]
  simp only [ContinuousLinearMap.zero_apply, sub_zero]
  refine fderiv_eq_of_comp (smooth_S.2.2.1.differentiable (by simp) x) ?_
  intro i
  fin_cases i <;> simp [X, R1, R2, hasDerivAt_const, d_id, d_sq, d_cu0]

lemma br3' : VectorField.lieBracket ℝ (X A B 2) R2 = R3 := by
  funext x
  have hc : fderiv ℝ (X A B 2) x = 0 := by
    have : X A B 2 = fun _ => X A B 2 0 := by funext p; simp [X]
    rw [this]; simp
  rw [VectorField.lieBracket, hc]
  simp only [ContinuousLinearMap.zero_apply, sub_zero]
  refine fderiv_eq_of_comp (smooth_S.2.2.2.differentiable (by simp) x) ?_
  intro i
  fin_cases i <;> simp [X, R2, R3, hasDerivAt_const, d_id, d_sq, d_cu0]

lemma generates (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hA0 : A 0 = 0) (hB0 : B 0 = 0) :
    Generates (gmul A B) (by norm_num : 4 ≤ 10) (X A B) := by
  refine ⟨fun j => ⟨X_contDiff A B hA hB j, ?_, X_inv A B hA hB j⟩, ?_⟩
  · ext i
    fin_cases j <;> fin_cases i <;> simp [X, hA0, hB0, Fin.castLE]
  · intro V hX hbr v
    have h1 := hbr _ (hX 1) _ (hX 3)
    rw [br1 A B hA hB] at h1
    have h2 := hbr _ (hX 1) _ h1
    rw [br2 A B] at h2
    have h3 := hbr _ (hX 1) _ h2
    rw [br3 A B] at h3
    have k1 := hbr _ (hX 2) _ (hX 3)
    rw [br1' A B hA hB] at k1
    have k2 := hbr _ (hX 2) _ k1
    rw [br2' A B] at k2
    have k3 := hbr _ (hX 2) _ k2
    rw [br3' A B] at k3
    refine ⟨v 0 • X A B 0 + v 1 • X A B 1 + v 2 • X A B 2 + v 3 • X A B 3 + v 4 • S1 + v 5 • S2
      + v 6 • S3 + v 7 • R1 + v 8 • R2 + v 9 • R3, ?_, ?_⟩
    · repeat' apply V.add_mem
      all_goals apply V.smul_mem
      all_goals first | exact hX _ | assumption
    · ext i
      fin_cases i <;> simp [X, S1, S2, S3, R1, R2, R3, hA0, hB0]

/-! divergence -/

lemma X_sum (j : Fin 4) (p : P) : X A B j p = ∑ i, (X A B j p) i • e i := by
  ext k
  simp [e, Finset.sum_apply, Pi.single_apply]

/-- each component does not depend on its own coordinate -/
lemma X_free (j : Fin 4) (i : Fin 10) (p : P) (s : ℝ) :
    (X A B j (p + s • e i)) i = (X A B j p) i := by
  fin_cases j <;> fin_cases i <;> simp [X, e]

lemma X_comp_cd (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (j : Fin 4) (i : Fin 10) :
    ContDiff ℝ ∞ (fun p => (X A B j p) i) := (cd_coord i).comp (X_contDiff A B hA hB j)

lemma X_free' (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (j : Fin 4) (i : Fin 10) (p : P) :
    fderiv ℝ (fun p => (X A B j p) i) p (e i) = 0 := by
  refine fderiv_line ((X_comp_cd A B hA hB j i).differentiable (by simp) p) ?_
  simp only [X_free]
  exact hasDerivAt_const _ _

lemma fderiv_X_apply (φ : P → ℝ) (j : Fin 4) (p : P) :
    fderiv ℝ φ p (X A B j p) = ∑ i, (X A B j p) i * fderiv ℝ φ p (e i) := by
  conv_lhs => rw [X_sum A B j p]
  simp

lemma cont_dir {φ : P → ℝ} (hφ : ContDiff ℝ 1 φ) (v : P) :
    Continuous (fun p => fderiv ℝ φ p v) := by
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma cs_dir {φ : P → ℝ} (hc : HasCompactSupport φ) (v : P) :
    HasCompactSupport (fun p => fderiv ℝ φ p v) := by
  exact hc.fderiv_apply (𝕜 := ℝ) v

lemma div0 (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (j : Fin 4) {φ : P → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ p, fderiv ℝ φ p (X A B j p) = 0 := by
  have hcomp := fun i => (X_comp_cd A B hA hB j i)
  have hint : ∀ i, Integrable (fun p => (X A B j p) i * fderiv ℝ φ p (e i)) := fun i =>
    ((hcomp i).continuous.mul (cont_dir hφ _)).integrable_of_hasCompactSupport
      ((cs_dir hc _).mul_left)
  simp only [fderiv_X_apply]
  rw [integral_finset_sum _ (fun i _ => hint i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure P))
    (f := fun p => (X A B j p) i) (g := φ) (v := e i)
    (by simp only [X_free' A B hA hB j i, zero_mul]; exact integrable_zero _ _ _)
    (hint i)
    (((hcomp i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun p _ => (hcomp i).differentiable (by simp) p) (fun p _ => hφ.differentiable (by simp) p)
  rw [h]
  simp only [X_free' A B hA hB j i, zero_mul]
  simp

lemma trace_eq (L : P →L[ℝ] P) : LinearMap.trace ℝ P L.toLinearMap = ∑ i, (L (e i)) i := by
  rw [LinearMap.trace_eq_sum_inner L.toLinearMap (EuclideanSpace.basisFun (Fin 10) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [e, EuclideanSpace.inner_single_left]

lemma trace_X (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (j : Fin 4) {φ : P → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (p : P) :
    LinearMap.trace ℝ P (fderiv ℝ (fun y => φ y • X A B j y) p).toLinearMap
      = fderiv ℝ φ p (X A B j p) := by
  rw [trace_eq, fderiv_X_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd1 := hφ.differentiable (by simp) p
  have hd2 := (X_contDiff A B hA hB j).differentiable (by simp) p
  have hd3 := (X_comp_cd A B hA hB j i).differentiable (by simp) p
  have hd4 : DifferentiableAt ℝ (fun y => φ y • X A B j y) p := hd1.smul hd2
  rw [fderiv_comp_apply hd4]
  have : (fun y => (φ y • X A B j y) i) = fun y => φ y * (X A B j y) i := by
    funext y; simp
  rw [this, fderiv_fun_mul hd1 hd3]
  simp [X_free' A B hA hB j i]

end CE

end PartC

section PartD

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CE

noncomputable abbrev s : ℝ → ℝ := Real.smoothTransition

lemma s_cd : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
lemma s_diff : Differentiable ℝ s := s_cd.differentiable (by simp)
lemma s_zero {x : ℝ} (h : x ≤ 0) : s x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma s_one {x : ℝ} (h : 1 ≤ x) : s x = 1 := Real.smoothTransition.one_of_one_le h
lemma s_nn (x : ℝ) : 0 ≤ s x := Real.smoothTransition.nonneg x
lemma s_le (x : ℝ) : s x ≤ 1 := Real.smoothTransition.le_one x
lemma s_mono : Monotone s := Real.smoothTransition.monotone

lemma ds_zero {x : ℝ} (h : x ≤ 0 ∨ 1 ≤ x) : deriv s x = 0 := by
  rcases h with h | h
  · apply IsLocalMin.deriv_eq_zero
    exact Filter.Eventually.of_forall fun y => by rw [s_zero h]; exact s_nn y
  · apply IsLocalMax.deriv_eq_zero
    exact Filter.Eventually.of_forall fun y => by rw [s_one h]; exact s_le y

lemma ds_nn (x : ℝ) : 0 ≤ deriv s x := s_mono.deriv_nonneg

lemma ds_bound : ∃ L : ℝ, 1 ≤ L ∧ ∀ x, |deriv s x| ≤ L := by
  have hc : Continuous (deriv s) := (cd_deriv s_cd).continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · have : x ≤ 0 ∨ 1 ≤ x := by
      by_contra h
      push Not at h
      exact hx ⟨h.1.le, h.2.le⟩
    rw [ds_zero this]; simp

lemma s_lip {L : ℝ} (hL : ∀ x, |deriv s x| ≤ L) (x y : ℝ) : |s x - s y| ≤ L * |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := s) (C := L) (s := univ) (x := y) (y := x)
    (fun z _ => s_diff z) (fun z _ => hL z) convex_univ (mem_univ _) (mem_univ _)
  simpa using this

/-! partition of unity -/

noncomputable def th (z : ℝ) : ℝ := s (z + 1) - s z
noncomputable def tt (z : ℝ) : ℝ := s (z + 2) - s (z - 1)

lemma th_nn (z : ℝ) : 0 ≤ th z := sub_nonneg.2 (s_mono (by linarith))
lemma tt_nn (z : ℝ) : 0 ≤ tt z := sub_nonneg.2 (s_mono (by linarith))
lemma th_le (z : ℝ) : th z ≤ 1 := by
  have := s_nn z; have := s_le (z + 1); unfold th; linarith
lemma tt_le (z : ℝ) : tt z ≤ 1 := by
  have := s_nn (z - 1); have := s_le (z + 2); unfold tt; linarith
lemma th_supp {z : ℝ} (h : th z ≠ 0) : |z| < 1 := by
  by_contra hc
  push Not at hc
  apply h
  unfold th
  rcases le_abs.1 hc with h1 | h1
  · rw [s_one h1, s_one (by linarith)]; simp
  · rw [s_zero (by linarith : z ≤ 0), s_zero (by linarith)]; simp
lemma tt_supp {z : ℝ} (h : tt z ≠ 0) : |z| < 2 := by
  by_contra hc
  push Not at hc
  apply h
  unfold tt
  rcases le_abs.1 hc with h1 | h1
  · rw [s_one (by linarith : 1 ≤ z - 1), s_one (by linarith)]; simp
  · rw [s_zero (by linarith : z - 1 ≤ 0), s_zero (by linarith)]; simp
lemma tt_one {z : ℝ} (h : th z ≠ 0) : tt z = 1 := by
  have := abs_lt.1 (th_supp h)
  unfold tt
  rw [s_one (by linarith), s_zero (by linarith)]; simp
lemma th_cd : ContDiff ℝ ∞ th :=
  (s_cd.comp (contDiff_id.add contDiff_const)).sub s_cd
lemma tt_cd : ContDiff ℝ ∞ tt :=
  (s_cd.comp (contDiff_id.add contDiff_const)).sub (s_cd.comp (contDiff_id.sub contDiff_const))
lemma dtt (z : ℝ) : deriv tt z = deriv s (z + 2) - deriv s (z - 1) := by
  have h1 : HasDerivAt (fun z => s (z + 2)) (deriv s (z + 2)) z := by
    simpa using (s_diff (z + 2)).hasDerivAt.comp_add_const z 2
  have h2 : HasDerivAt (fun z => s (z - 1)) (deriv s (z - 1)) z := by
    simpa using (s_diff (z - 1)).hasDerivAt.comp_sub_const z 1
  exact (h1.sub h2).deriv
lemma dtt_supp {z : ℝ} (h : deriv tt z ≠ 0) : |z| < 3 := by
  by_contra hc
  push Not at hc
  apply h
  rw [dtt]
  rcases le_abs.1 hc with h1 | h1
  · rw [ds_zero (Or.inr (by linarith)), ds_zero (Or.inr (by linarith))]; simp
  · rw [ds_zero (Or.inl (by linarith)), ds_zero (Or.inl (by linarith))]; simp
lemma dtt_bound {L : ℝ} (hL : ∀ x, |deriv s x| ≤ L) (z : ℝ) : |deriv tt z| ≤ L := by
  have h1 := abs_le.1 (hL (z + 2))
  have h2 := abs_le.1 (hL (z - 1))
  have h3 := ds_nn (z + 2)
  have h4 := ds_nn (z - 1)
  rw [dtt, abs_le]; constructor <;> linarith

lemma cell_sum (N : ℕ) (z : ℝ) :
    ∑ c ∈ Finset.Icc (-(N:ℤ)) N, th (z - c) = s (z + N + 1) - s (z - N) := by
  induction N with
  | zero => simp [th]
  | succ n ih =>
    have h1 : Finset.Icc (-((n + 1 : ℕ):ℤ)) ((n + 1 : ℕ):ℤ)
        = insert (-((n + 1 : ℕ):ℤ)) (insert ((n + 1 : ℕ):ℤ) (Finset.Icc (-(n:ℤ)) n)) := by
      ext c; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [h1, Finset.sum_insert, Finset.sum_insert, ih]
    · simp only [th]
      push_cast
      have e1 : z - (-1 + -(n:ℝ)) + 1 = z + (n + 1) + 1 := by ring
      have e2 : z - (-1 + -(n:ℝ)) = z + n + 1 := by ring
      have e3 : z - (-((n:ℝ) + 1)) + 1 = z + (n + 1) + 1 := by ring
      have e4 : z - (-((n:ℝ) + 1)) = z + n + 1 := by ring
      have e5 : z - ((n:ℝ) + 1) + 1 = z - n := by ring
      simp only [e3, e4, e5]
      ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

lemma cell_one {N : ℕ} {z : ℝ} (h : |z| ≤ N) :
    ∑ c ∈ Finset.Icc (-(N:ℤ)) N, th (z - c) = 1 := by
  have := abs_le.1 h
  rw [cell_sum, s_one (by linarith), s_zero (by linarith)]; simp

lemma cell_le (N : ℕ) (z : ℝ) :
    ∑ c ∈ Finset.Icc (-(N:ℤ)) N, th (z - c) ≤ 1 := by
  rw [cell_sum]
  have := s_nn (z - N); have := s_le (z + N + 1); linarith

/-- locally finite sums -/
lemma cell_fin (S : Finset ℤ) (z : ℝ) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, f x ≤ C)
    (hs : ∀ x, 3 ≤ |x| → f x = 0) : ∑ c ∈ S, f (z - c) ≤ 7 * C := by
  classical
  have h1 : ∑ c ∈ S, f (z - c) = ∑ c ∈ S.filter (fun c : ℤ => |z - c| < 3), f (z - c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h2
    · rfl
    · exact hs _ (not_lt.1 h2)
  have h2 : S.filter (fun c : ℤ => |z - c| < 3) ⊆ Finset.Icc (⌊z⌋ - 3) (⌊z⌋ + 3) := by
    intro c hc
    have hc := abs_lt.1 (Finset.mem_filter.1 hc).2
    have f1 := Int.floor_le z
    have f2 := Int.lt_floor_add_one z
    rw [Finset.mem_Icc]
    constructor
    · have : ((⌊z⌋ - 3 : ℤ) : ℝ) < (c + 1 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this; omega
    · have : (c : ℝ) < ((⌊z⌋ + 4 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 this; omega
  rw [h1]
  refine (Finset.sum_le_card_nsmul _ _ C fun c _ => h _).trans ?_
  have h3 := Finset.card_le_card h2
  have h4 : (Finset.Icc (⌊z⌋ - 3) (⌊z⌋ + 3)).card = 7 := by simp; omega
  rw [h4] at h3
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hC

/-! staircase -/

noncomputable def b0 (z : ℝ) : ℝ := s (z - 2)
lemma b0_cd : ContDiff ℝ ∞ b0 := s_cd.comp (contDiff_id.sub contDiff_const)

lemma b0_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv k b0 x| ≤ C := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun x => ?_⟩
    simp only [iteratedDeriv_zero]
    rw [abs_of_nonneg (show 0 ≤ b0 x from s_nn _)]; exact s_le _
  | succ n =>
    have hcd : ContDiff ℝ ∞ (deriv b0) := cd_deriv b0_cd
    have hcs : HasCompactSupport (deriv b0) := by
      apply HasCompactSupport.intro (isCompact_Icc (a := (2:ℝ)) (b := 3))
      intro x hx
      have h1 : deriv b0 x = deriv s (x - 2) := by
        have : HasDerivAt b0 (deriv s (x - 2)) x := by
          exact (s_diff (x - 2)).hasDerivAt.comp_sub_const x 2
        exact this.deriv
      rw [h1]
      apply ds_zero
      by_contra hc
      push Not at hc
      exact hx ⟨by linarith, by linarith⟩
    have hc : Continuous (iteratedDeriv n (deriv b0)) := hcd.continuous_iteratedDeriv n (by exact_mod_cast le_top)
    have hcs2 : HasCompactSupport (iteratedDeriv n (deriv b0)) := by
      rw [iteratedDeriv_eq_iterate]
      clear hc
      induction n with
      | zero => simpa using hcs
      | succ m ih => rw [Function.iterate_succ_apply']; exact ih.deriv
    obtain ⟨C, hC⟩ := hcs2.exists_bound_of_continuous hc
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun x => ?_⟩
    rw [iteratedDeriv_succ']
    exact hC x

noncomputable def ci (i : ℕ) : ℝ := -(4 ^ i * (10 / 3))
noncomputable def tA (i : ℕ) (w : ℝ) : ℝ := (1 / 2) ^ (i * i) * b0 (ci i * w)
noncomputable def stair (w : ℝ) : ℝ := - ∑' i, tA i w

lemma tA_cd (i : ℕ) : ContDiff ℝ ∞ (tA i) :=
  contDiff_const.mul (b0_cd.comp (contDiff_const.mul contDiff_id))

lemma pow_aux (k i : ℕ) : (1 / 2 : ℝ) ^ (i * i) * (4 ^ i) ^ k ≤ 2 ^ ((2 * k + 1) ^ 2) * (1 / 2) ^ i := by
  rw [one_div, inv_pow, inv_pow]
  have h : (2:ℝ) ^ (i * (2 * k + 1)) ≤ 2 ^ ((2 * k + 1) ^ 2 + i * i) := by
    apply pow_le_pow_right₀ (by norm_num)
    rcases le_total i (2 * k + 1) with h | h <;> nlinarith
  have h4 : ((4:ℝ) ^ i) ^ k * 2 ^ i = 2 ^ (i * (2 * k + 1)) := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  rw [pow_add] at h
  have p1 : (0:ℝ) < 2 ^ (i * i) := by positivity
  have p2 : (0:ℝ) < 2 ^ i := by positivity
  rw [inv_mul_eq_div, ← div_eq_mul_inv, div_le_div_iff₀ p1 p2, h4]
  exact h

lemma tA_iter (k i : ℕ) (w : ℝ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |iteratedDeriv k b0 x| ≤ C) :
    ‖iteratedFDeriv ℝ k (tA i) w‖ ≤ (10 / 3) ^ k * C * 2 ^ ((2 * k + 1) ^ 2) * (1 / 2) ^ i := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h1 : iteratedDeriv k (tA i) w = (1 / 2) ^ (i * i) * (ci i ^ k * iteratedDeriv k b0 (ci i * w)) := by
    have h2 := iteratedDeriv_comp_const_mul (n := k) (b0_cd.of_le (by exact_mod_cast le_top)) (ci i)
    have h3 : tA i = fun w => (1 / 2 : ℝ) ^ (i * i) • (fun x => b0 (ci i * x)) w := by
      funext w; simp [tA]
    rw [h3]
    have h5 := iteratedDeriv_const_smul_field (x := w) (n := k) ((1 / 2 : ℝ) ^ (i * i)) (fun x => b0 (ci i * x))
    simp only [Pi.smul_def] at h5
    rw [h5, h2]
    simp
  rw [h1, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow (ci i)]
  have h6 : |ci i| = 4 ^ i * (10 / 3) := by
    rw [ci, abs_neg, abs_of_pos (by positivity)]
  rw [h6, abs_of_pos (by positivity : (0:ℝ) < (1 / 2) ^ (i * i)), mul_pow]
  calc (1 / 2 : ℝ) ^ (i * i) * ((4 ^ i) ^ k * (10 / 3) ^ k * |iteratedDeriv k b0 (ci i * w)|)
      ≤ (1 / 2 : ℝ) ^ (i * i) * ((4 ^ i) ^ k * (10 / 3) ^ k * C) := by
        gcongr; exact hC _
    _ = ((1 / 2 : ℝ) ^ (i * i) * (4 ^ i) ^ k) * ((10 / 3) ^ k * C) := by ring
    _ ≤ (2 ^ ((2 * k + 1) ^ 2) * (1 / 2) ^ i) * ((10 / 3) ^ k * C) := by
        exact mul_le_mul_of_nonneg_right (pow_aux k i) (by positivity)
    _ = _ := by ring

lemma stair_cd : ContDiff ℝ ∞ stair := by
  choose C hC0 hC using b0_bound
  refine ContDiff.neg ?_
  refine contDiff_tsum (N := ⊤)
    (v := fun k i => (10 / 3) ^ k * C k * 2 ^ ((2 * k + 1) ^ 2) * (1 / 2) ^ i) tA_cd ?_ ?_
  · intro k _
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · intro k i w _
    exact tA_iter k i w (hC0 k) (hC k)

lemma tA_nn (i : ℕ) (w : ℝ) : 0 ≤ tA i w := mul_nonneg (by positivity) (s_nn _)

lemma tA_sum (w : ℝ) : Summable (fun i => tA i w) := by
  refine Summable.of_nonneg_of_le (fun i => tA_nn i w) (fun i => ?_)
    ((summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left 2)
  have := pow_aux 0 i
  simp only [pow_zero, mul_one, mul_zero, zero_add, one_pow, pow_one] at this
  refine le_trans ?_ this
  unfold tA
  exact mul_le_of_le_one_right (by positivity) (s_le _)

lemma stair_zero {w : ℝ} (hw : 0 ≤ w) : stair w = 0 := by
  have : ∀ i, tA i w = 0 := fun i => by
    unfold tA b0 ci
    rw [s_zero, mul_zero]
    have : 0 ≤ 4 ^ i * (10 / 3) * w := by positivity
    linarith
  simp [stair, this]

noncomputable def ai (i : ℕ) : ℝ := - stair (-1 / 4 ^ i)

lemma tA_const (i n : ℕ) {w : ℝ} (h1 : -(12 / 5) / 4 ^ i < w) (h2 : w < -(9 / 10) / 4 ^ i) :
    tA n w = if n < i then 0 else (1 / 2) ^ (n * n) := by
  have p : (0:ℝ) < 4 ^ i := by positivity
  have q : (0:ℝ) < 4 ^ n := by positivity
  rw [div_lt_iff₀ p] at h1
  rw [lt_div_iff₀ p] at h2
  unfold tA b0 ci
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [s_zero, mul_zero]
    have h3 : (1:ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have h4 : (4:ℝ) ^ (n + k + 1) = 4 ^ n * 4 ^ k * 4 := by ring
    rw [h4] at h1 h2
    have h5 : w < 0 := by
      by_contra hc
      push Not at hc
      have : 0 ≤ w * (4 ^ n * 4 ^ k * 4) := by positivity
      linarith
    have h6 : w * (4 ^ n * 4 ^ k * 4) ≤ w * (4 ^ n * 1 * 4) := by
      apply mul_le_mul_of_nonpos_left _ h5.le
      gcongr
    nlinarith
  · push Not at h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [s_one, mul_one]
    have h3 : (1:ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    have h4 : (4:ℝ) ^ (i + k) = 4 ^ i * 4 ^ k := by ring
    rw [h4]
    have h5 : (9 / 10 : ℝ) * 4 ^ k ≤ -(w * 4 ^ i) * 4 ^ k := by gcongr; linarith
    nlinarith

lemma stair_const (i : ℕ) {w : ℝ} (h1 : -(12 / 5) / 4 ^ i < w) (h2 : w < -(9 / 10) / 4 ^ i) :
    stair w = - ai i := by
  have p : (0:ℝ) < 4 ^ i := by positivity
  unfold ai
  rw [neg_neg]
  unfold stair
  congr 1
  refine tsum_congr fun n => ?_
  rw [tA_const i n h1 h2, tA_const i n]
  · exact div_lt_div_of_pos_right (by norm_num) p
  · exact div_lt_div_of_pos_right (by norm_num) p

lemma ai_pos (i : ℕ) : 0 < ai i := by
  have p : (0:ℝ) < 4 ^ i := by positivity
  unfold ai stair
  rw [neg_neg]
  refine lt_of_lt_of_le ?_ ((tA_sum _).le_tsum i (fun j _ => tA_nn j _))
  rw [tA_const i i (div_lt_div_of_pos_right (by norm_num) p) (div_lt_div_of_pos_right (by norm_num) p)]
  simp

end CE

end PartD

section PartE

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

namespace CE

/-- integral over a period of a function concentrated near the integers -/
lemma per_int {f : ℝ → ℝ} (hc : Continuous f) (hp : Function.Periodic f 1) {ε M : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 4) (hM : ∀ v, |f v| ≤ M) (h0 : ∀ v, ε ≤ |v| → |v| ≤ 1 / 2 → f v = 0) :
    ∫ v in (0:ℝ)..1, f v = ∫ v in (-ε)..ε, f v ∧ ∫ v in (0:ℝ)..1, f v ≤ 2 * ε * M := by
  have h1 : ∫ v in (0:ℝ)..1, f v = ∫ v in (-(1/2):ℝ)..(1/2), f v := by
    have := hp.intervalIntegral_add_eq 0 (-(1/2))
    norm_num at this
    rw [this]
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hc.intervalIntegrable a b
  have h2 : ∫ v in (-(1/2):ℝ)..(1/2), f v = (∫ v in (-(1/2):ℝ)..(-ε), f v) + (∫ v in (-ε)..ε, f v)
      + ∫ v in ε..(1/2), f v := by
    rw [integral_add_adjacent_intervals (hi _ _) (hi _ _),
      integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have h3 : ∫ v in (-(1/2):ℝ)..(-ε), f v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro v hv
    rw [uIcc_of_le (by linarith)] at hv
    have : |v| = -v := abs_of_nonpos (by linarith [hv.2])
    exact h0 v (by rw [this]; linarith [hv.2]) (by rw [this]; linarith [hv.1])
  have h4 : ∫ v in ε..(1/2), f v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro v hv
    rw [uIcc_of_le (by linarith)] at hv
    have : |v| = v := abs_of_nonneg (by linarith [hv.1])
    exact h0 v (by rw [this]; linarith [hv.1]) (by rw [this]; linarith [hv.2])
  have h5 : ∫ v in (0:ℝ)..1, f v = ∫ v in (-ε)..ε, f v := by rw [h1, h2, h3, h4]; ring
  refine ⟨h5, ?_⟩
  rw [h5]
  have := norm_integral_le_of_norm_le_const (a := -ε) (b := ε) (f := f) (C := M)
    (fun x _ => hM x)
  rw [Real.norm_eq_abs] at this
  have h6 : |ε - -ε| = 2 * ε := by rw [abs_of_pos (by linarith)]; ring
  rw [h6] at this
  linarith [le_abs_self (∫ v in (-ε)..ε, f v)]

lemma sin_low {v : ℝ} (h : |v| ≤ 1 / 2) : 4 * v ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
  have hpi := Real.pi_pos
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 2 * u ≤ Real.sin (Real.pi * u) := by
    intro u h0 h1
    have := Real.mul_le_sin (x := Real.pi * u) (by positivity) (by nlinarith)
    have h2 : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp
    linarith
  have h1 : Real.sin (Real.pi * v) ^ 2 = Real.sin (Real.pi * |v|) ^ 2 := by
    rcases abs_choice v with h | h <;> rw [h]
    rw [mul_neg, Real.sin_neg]; ring
  have h2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
  rw [h1, h2]
  have := key |v| (abs_nonneg _) h
  have h3 := abs_nonneg v
  nlinarith

lemma sin_up (v : ℝ) : Real.sin (Real.pi * v) ^ 2 ≤ Real.pi ^ 2 * v ^ 2 := by
  have := Real.abs_sin_le_abs (x := Real.pi * v)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [sq_abs, sq_abs] at h2
  linarith [mul_pow Real.pi v 2]

noncomputable def wq (ε c : ℝ) (v : ℝ) : ℝ := s (c - (Real.sin (Real.pi * v) / ε) ^ 2)

lemma wq_per (ε c : ℝ) : Function.Periodic (wq ε c) 1 := by
  intro v
  unfold wq
  rw [mul_add, mul_one, Real.sin_add_pi]; congr 2; ring

lemma wq_cd (ε c : ℝ) : ContDiff ℝ ∞ (wq ε c) := by
  apply s_cd.comp
  exact contDiff_const.sub (((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _).pow 2)

lemma wq_deriv (ε c v : ℝ) : HasDerivAt (wq ε c)
    (deriv s (c - (Real.sin (Real.pi * v) / ε) ^ 2) *
      -(2 * (Real.sin (Real.pi * v) / ε) * (Real.cos (Real.pi * v) * Real.pi / ε))) v := by
  have h1 : HasDerivAt (fun v => Real.sin (Real.pi * v)) (Real.cos (Real.pi * v) * Real.pi) v := by
    have := (Real.hasDerivAt_sin (Real.pi * v)).comp v ((hasDerivAt_id v).const_mul Real.pi)
    rw [mul_one] at this
    exact this
  have h2 := ((h1.div_const ε).pow 2).const_sub c
  have h3 := (s_diff (c - (Real.sin (Real.pi * v) / ε) ^ 2)).hasDerivAt.comp v h2
  refine h3.congr_deriv ?_
  simp

/-- the periodic profiles -/
lemma profiles : ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∃ Pf Qf Rf : ℝ → ℝ,
    ContDiff ℝ ∞ Pf ∧ ContDiff ℝ ∞ Qf ∧ ContDiff ℝ ∞ Rf ∧ (∀ v, deriv Rf v = Pf v - 1) ∧
    Function.Periodic Pf 1 ∧ Function.Periodic Qf 1 ∧
    (∀ v, 0 ≤ Pf v) ∧ (∀ v, 0 ≤ Qf v) ∧ (∀ v, Qf v ≤ 1) ∧ (∀ v, Pf v ≠ 0 → Qf v = 1) ∧
    (∀ v, |Rf v| ≤ 1) ∧ (∫ v in (0:ℝ)..1, Pf v ^ 2) ≤ K / ε ∧ (∫ v in (0:ℝ)..1, Qf v ^ 2) ≤ K * ε ∧
    (∫ v in (0:ℝ)..1, (deriv Qf v) ^ 2) ≤ K / ε := by
  obtain ⟨L, hL1, hL⟩ := ds_bound
  set κ : ℝ := s (3 / 4) with hκ
  have hκ0 : 0 < κ := Real.smoothTransition.pos_of_pos (by norm_num)
  refine ⟨max (max 2 (100 / κ ^ 2)) (200 * L ^ 2), by positivity, ?_⟩
  set K := max (max 2 (100 / κ ^ 2)) (200 * L ^ 2) with hK
  have hK1 : 2 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : 100 / κ ^ 2 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hK3 : 200 * L ^ 2 ≤ K := le_max_right _ _
  intro ε hε hε2
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d2
  -- vanishing away from integers
  have hvan : ∀ v, ε ≤ |v| → |v| ≤ 1 / 2 → 4 ≤ (Real.sin (Real.pi * v) / ε) ^ 2 := by
    intro v h1 h2
    rw [div_pow, le_div_iff₀ (by positivity)]
    have := sin_low h2
    have h3 : ε ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ hε.le h1 2
    linarith
  set P0 := wq ε 1 with hP0
  set Qf := wq ε 2 with hQf
  set m : ℝ := ∫ v in (0:ℝ)..1, P0 v with hm
  have hP0c : Continuous P0 := (wq_cd ε 1).continuous
  have hP0nn : ∀ v, 0 ≤ P0 v := fun v => s_nn _
  have hP0le : ∀ v, P0 v ≤ 1 := fun v => s_le _
  have hP0v : ∀ v, ε ≤ |v| → |v| ≤ 1 / 2 → P0 v = 0 := by
    intro v h1 h2
    exact s_zero (by linarith [hvan v h1 h2])
  have hmlow : ε / 4 * κ ≤ m := by
    have h1 := (per_int hP0c (wq_per ε 1) (M := 1) hε hε2
      (fun v => by rw [abs_of_nonneg (hP0nn v)]; exact hP0le v) hP0v).1
    rw [hm, h1]
    have h2 : ∫ v in (-(ε / 8))..(ε / 8), P0 v ≤ ∫ v in (-ε)..ε, P0 v := by
      apply integral_mono_interval (by linarith) (by linarith) (by linarith)
      · exact Filter.Eventually.of_forall fun v => hP0nn v
      · exact hP0c.intervalIntegrable _ _
    refine le_trans ?_ h2
    have h3 : ∫ v in (-(ε / 8))..(ε / 8), κ ≤ ∫ v in (-(ε / 8))..(ε / 8), P0 v := by
      apply integral_mono_on (by linarith) (by simp) (hP0c.intervalIntegrable _ _)
      intro v hv
      apply s_mono
      have h4 := sin_up v
      have h5 : v ^ 2 ≤ (ε / 8) ^ 2 := by
        apply sq_le_sq'; linarith [hv.1]; exact hv.2
      have h6 : (Real.sin (Real.pi * v) / ε) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have h7 : Real.pi ^ 2 ≤ 10 := by nlinarith
        have h8 : Real.pi ^ 2 * v ^ 2 ≤ 10 * (ε / 8) ^ 2 := by gcongr
        nlinarith
      linarith
    refine le_trans (le_of_eq ?_) h3
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hmlow
  set Pf : ℝ → ℝ := fun v => P0 v / m with hPf
  have hPfcd : ContDiff ℝ ∞ Pf := (wq_cd ε 1).div_const _
  have hPfper : Function.Periodic Pf 1 := fun v => by
    have := wq_per ε 1 v
    simp only [hPf, hP0, this]
  have hPfnn : ∀ v, 0 ≤ Pf v := fun v => div_nonneg (hP0nn v) hm0.le
  have hPint : ∫ v in (0:ℝ)..1, Pf v = 1 := by
    simp only [hPf]
    rw [intervalIntegral.integral_div, ← hm, div_self hm0.ne']
  set g : ℝ → ℝ := fun v => Pf v - 1 with hg
  have hgcd : ContDiff ℝ ∞ g := hPfcd.sub contDiff_const
  have hgc := hgcd.continuous
  set Rf : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..v, g u with hRf
  have hRd : ∀ v, HasDerivAt Rf (g v) v := fun v =>
    integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hRd' : deriv Rf = g := funext fun v => (hRd v).deriv
  have hRcd : ContDiff ℝ ∞ Rf :=
    contDiff_infty_iff_deriv.2 ⟨fun v => (hRd v).differentiableAt, by rw [hRd']; exact hgcd⟩
  have hgper : Function.Periodic g 1 := fun v => by simp only [hg]; rw [hPfper v]
  have hgint : ∫ v in (0:ℝ)..1, g v = 0 := by
    simp only [hg]
    rw [integral_sub (hPfcd.continuous.intervalIntegrable _ _) (by simp), hPint]; simp
  have hRper : Function.Periodic Rf 1 := by
    intro v
    have h1 : Rf (v + 1) = Rf v + ∫ u in v..(v + 1), g u :=
      (integral_add_adjacent_intervals (hgc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)).symm
    rw [h1, hgper.intervalIntegral_add_eq v 0]
    simp [hgint]
  have hRb : ∀ v, |Rf v| ≤ 1 := by
    intro v
    have h1 : Rf v = Rf (Int.fract v) := by
      have := hRper.sub_int_mul_eq (x := v) ⌊v⌋
      rw [mul_one] at this
      exact this.symm
    rw [h1]
    set f := Int.fract v
    have f0 : 0 ≤ f := Int.fract_nonneg v
    have f1 : f < 1 := Int.fract_lt_one v
    have h2 : Rf f = (∫ u in (0:ℝ)..f, Pf u) - f := by
      simp only [hRf, hg]
      rw [integral_sub (hPfcd.continuous.intervalIntegrable _ _) (by simp)]; simp
    have h3 : 0 ≤ ∫ u in (0:ℝ)..f, Pf u := integral_nonneg f0 fun u _ => hPfnn u
    have h4 : ∫ u in (0:ℝ)..f, Pf u ≤ ∫ u in (0:ℝ)..1, Pf u := by
      apply integral_mono_interval le_rfl f0 f1.le
      · exact Filter.Eventually.of_forall fun v => hPfnn v
      · exact hPfcd.continuous.intervalIntegrable _ _
    rw [hPint] at h4
    rw [h2, abs_le]; constructor <;> linarith
  refine ⟨Pf, Qf, Rf, hPfcd, wq_cd ε 2, hRcd, fun v => (hRd v).deriv, hPfper, wq_per ε 2, hPfnn,
    fun v => s_nn _, fun v => s_le _, ?_, hRb, ?_, ?_, ?_⟩
  · intro v hv
    have h1 : P0 v ≠ 0 := fun h => hv (by simp [hPf, h])
    have h2 : (Real.sin (Real.pi * v) / ε) ^ 2 < 1 := by
      by_contra hc
      push Not at hc
      exact h1 (s_zero (by linarith))
    exact s_one (by linarith)
  · have h1 := (per_int (f := fun v => Pf v ^ 2) (M := (1 / m) ^ 2) (hPfcd.continuous.pow 2)
      (fun v => by simp only; rw [hPfper v]) hε hε2 (fun v => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (hPfnn v) (div_le_div_of_nonneg_right (hP0le v) hm0.le) 2)
      (fun v h1 h2 => by simp [hPf, hP0v v h1 h2])).2
    refine h1.trans ?_
    have h2 : 1 / m ≤ 4 / (ε * κ) := by
      rw [div_le_div_iff₀ hm0 (by positivity)]; linarith
    calc 2 * ε * (1 / m) ^ 2 ≤ 2 * ε * (4 / (ε * κ)) ^ 2 := by gcongr
      _ = (32 / κ ^ 2) / ε := by field_simp; ring
      _ ≤ K / ε := by
        gcongr
        refine le_trans ?_ hK2
        gcongr; norm_num
  · have h1 := (per_int (f := fun v => Qf v ^ 2) (M := 1) ((wq_cd ε 2).continuous.pow 2)
      (fun v => by simp only [hQf]; rw [wq_per ε 2 v]) hε hε2 (fun v => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (s_nn _) (s_le _))
      (fun v h1 h2 => by
        have : Qf v = 0 := s_zero (by linarith [hvan v h1 h2])
        simp [this])).2
    refine h1.trans ?_
    nlinarith
  · have hdc : Continuous (deriv Qf) := (cd_deriv (wq_cd ε 2)).continuous
    have hdper : Function.Periodic (deriv Qf) 1 := by
      intro v
      have h1 : (fun x => Qf (x + 1)) = Qf := funext fun x => wq_per ε 2 x
      have h2 := deriv_comp_add_const (f := Qf) (a := 1)
      have h3 := congrFun (congrArg deriv h1) v
      rw [← h3]
      simp [deriv_comp_add_const]
    have h1 := (per_int (f := fun v => deriv Qf v ^ 2) (M := (10 * L / ε) ^ 2) (hdc.pow 2)
      (fun v => by simp only; rw [hdper v]) hε hε2 (fun v => by
        rw [abs_of_nonneg (by positivity), ← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [(wq_deriv ε 2 v).deriv]
        by_cases hz : 2 ≤ (Real.sin (Real.pi * v) / ε) ^ 2
        · rw [ds_zero (Or.inl (by linarith))]; simp; positivity
        · push Not at hz
          have h3 : |Real.sin (Real.pi * v) / ε| ≤ 3 / 2 := by
            rw [← sq_abs] at hz
            nlinarith [abs_nonneg (Real.sin (Real.pi * v) / ε)]
          have h4 := Real.abs_cos_le_one (Real.pi * v)
          rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_div (Real.cos _ * _), abs_mul (Real.cos _),
            abs_of_pos hε, abs_of_pos hpi, abs_two]
          calc |deriv s (2 - (Real.sin (Real.pi * v) / ε) ^ 2)| *
                (2 * |Real.sin (Real.pi * v) / ε| * (|Real.cos (Real.pi * v)| * Real.pi / ε))
              ≤ L * (2 * (3 / 2) * (1 * Real.pi / ε)) := by
                gcongr
                exact hL _
            _ = (3 * Real.pi) * L / ε := by ring
            _ ≤ 10 * L / ε := by gcongr; linarith)
      (fun v h1 h2 => by
        have : deriv Qf v = 0 := by
          rw [(wq_deriv ε 2 v).deriv, ds_zero (Or.inl (by linarith [hvan v h1 h2]))]; simp
        simp [this])).2
    refine h1.trans ?_
    calc 2 * ε * (10 * L / ε) ^ 2 = (200 * L ^ 2) / ε := by field_simp; ring
      _ ≤ K / ε := by gcongr

end CE

end PartE

section PartF

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace CE

abbrev Bl (R : ℝ) : Set P := Metric.closedBall 0 R

lemma norm_e (i : Fin 10) : ‖e i‖ = 1 := by simp [e]

lemma avg (i : Fin 10) (R : ℝ) {f : P → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in Bl R, f p ≤ ∫⁻ p in Bl (R + 1), ∫⁻ τ in Icc (0:ℝ) 1, f (p - τ • e i) := by
  have hm : Measurable (fun z : P × ℝ => f (z.1 - z.2 • e i)) := hf.comp (by fun_prop)
  rw [lintegral_lintegral_swap (hm.aemeasurable)]
  have h1 : ∫⁻ p in Bl R, f p = ∫⁻ _ in Icc (0:ℝ) 1, (∫⁻ p in Bl R, f p) := by
    rw [lintegral_const]; simp
  rw [h1]
  refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ => ?_)
  calc ∫⁻ p in Bl R, f p = ∫⁻ p, (Bl R).indicator f p :=
        (lintegral_indicator Metric.isClosed_closedBall.measurableSet _).symm
    _ = ∫⁻ p, (Bl R).indicator f (p - τ • e i) := (lintegral_sub_right_eq_self _ _).symm
    _ ≤ ∫⁻ p, (Bl (R + 1)).indicator (fun p => f (p - τ • e i)) p := by
        refine lintegral_mono fun p => ?_
        by_cases h : p - τ • e i ∈ Bl R
        · have h2 : p ∈ Bl (R + 1) := by
            rw [mem_closedBall_zero_iff] at h ⊢
            have h3 : ‖p‖ ≤ ‖p - τ • e i‖ + ‖τ • e i‖ := by
              simpa using norm_add_le (p - τ • e i) (τ • e i)
            rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_of_nonneg hτ.1] at h3
            linarith [hτ.2]
          simp only [indicator_of_mem h, indicator_of_mem h2, le_refl]
        · simp only [indicator_of_notMem h, zero_le]
    _ = _ := lintegral_indicator Metric.isClosed_closedBall.measurableSet _

lemma per_le {f : ℝ → ℝ} (hc : Continuous f) (h0 : ∀ v, 0 ≤ f v) (hp : Function.Periodic f 1)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (c : ℝ) :
    ∫ τ in (0:ℝ)..1, f (c / l - τ / l) ≤ 2 * ∫ v in (0:ℝ)..1, f v := by
  rw [intervalIntegral.integral_comp_sub_div _ hl.ne']
  set I := ∫ v in (0:ℝ)..1, f v with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun v _ => h0 v
  have hc1 : 1 / l ≤ (⌈1 / l⌉₊ : ℝ) := Nat.le_ceil _
  have hl2 : 0 < 1 / l := by positivity
  have h1 : ∫ x in (c / l - 1 / l)..(c / l - 0 / l), f x
      ≤ ∫ x in (c / l - 1 / l)..(c / l - 1 / l + ⌈1 / l⌉₊), f x := by
    apply intervalIntegral.integral_mono_interval le_rfl
    · rw [zero_div]; linarith
    · rw [zero_div]; linarith
    · exact Filter.Eventually.of_forall fun v => h0 v
    · exact hc.intervalIntegrable _ _
  have h2 : ∫ x in (c / l - 1 / l)..(c / l - 1 / l + ⌈1 / l⌉₊), f x = ⌈1 / l⌉₊ * I := by
    have := hp.intervalIntegral_add_zsmul_eq (⌈1 / l⌉₊ : ℤ) (c / l - 1 / l)
      (fun a b => hc.intervalIntegrable a b)
    have h9 := hp.intervalIntegral_add_eq (c / l - 1 / l) 0
    rw [zero_add] at h9
    rw [h9] at this
    simpa using this
  have h3 : (⌈1 / l⌉₊ : ℝ) ≤ 1 / l + 1 := (Nat.ceil_lt_add_one hl2.le).le
  rw [h2] at h1
  rw [smul_eq_mul]
  calc l * ∫ x in (c / l - 1 / l)..(c / l - 0 / l), f x ≤ l * ((1 / l + 1) * I) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hl.le
        exact mul_le_mul_of_nonneg_right h3 hI0
    _ = (1 + l) * I := by field_simp
    _ ≤ 2 * I := by nlinarith

lemma ofReal_set {S : Set P} (hS : IsCompact S) {g : P → ℝ} (hg : Continuous g)
    (h0 : ∀ p, 0 ≤ g p) :
    ENNReal.ofReal (∫ p in S, g p) = ∫⁻ p in S, ENNReal.ofReal (g p) :=
  ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_compact hS)
    (Eventually.of_forall h0)

lemma Bl_c (R : ℝ) : IsCompact (Bl R) := isCompact_closedBall _ _

lemma slabW {f : ℝ → ℝ} (hc : Continuous f) (h0 : ∀ v, 0 ≤ f v) (hp : Function.Periodic f 1)
    {W : P → ℝ} (hW : Continuous W) (hW0 : ∀ p, 0 ≤ W p) (L : P →L[ℝ] ℝ) (i : Fin 10)
    (hL : L (e i) = 1) (hWi : ∀ p (τ : ℝ), W (p - τ • e i) = W p)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (R : ℝ) :
    ∫ p in Bl R, W p * f (L p / l) ≤ 2 * (∫ v in (0:ℝ)..1, f v) * ∫ p in Bl (R + 1), W p := by
  have hI0 : 0 ≤ ∫ v in (0:ℝ)..1, f v :=
    intervalIntegral.integral_nonneg zero_le_one fun v _ => h0 v
  have hgc : Continuous (fun p => W p * f (L p / l)) :=
    hW.mul (hc.comp (L.continuous.div_const _))
  have hg0 : ∀ p, 0 ≤ W p * f (L p / l) := fun p => mul_nonneg (hW0 p) (h0 _)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg hW0)),
    ofReal_set (Bl_c R) hgc hg0, ← integral_const_mul, ofReal_set (Bl_c (R + 1))
      (g := fun p => (2 * ∫ v in (0:ℝ)..1, f v) * W p) (continuous_const.mul hW) (fun p => mul_nonneg (by positivity) (hW0 p))]
  refine (avg i R (hgc.measurable.ennreal_ofReal)).trans (lintegral_mono fun p => ?_)
  have h1 : ∀ τ : ℝ, W (p - τ • e i) * f (L (p - τ • e i) / l) = W p * f (L p / l - τ / l) := by
    intro τ
    rw [hWi, map_sub, map_smul, hL, smul_eq_mul, mul_one, sub_div]
  simp only [h1]
  have hc2 : Continuous (fun τ : ℝ => W p * f (L p / l - τ / l)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc2.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall fun τ => mul_nonneg (hW0 p) (h0 _))]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  have := mul_le_mul_of_nonneg_left (per_le hc h0 hp hl hl1 (L p)) (hW0 p)
  linarith

/-- thin slab in the first coordinate -/
abbrev Sl (R lam : ℝ) : Set P := Bl R ∩ {p | p 0 ∈ Icc (0:ℝ) lam}

lemma co_cont (i : Fin 10) : Continuous (fun p : P => p i) := (cd_coord i).continuous

lemma Sl_c (R lam : ℝ) : IsCompact (Sl R lam) :=
  (Bl_c R).inter_right (isClosed_Icc.preimage (co_cont 0))

lemma wslab {H : P → ℝ} (hH : Continuous H) (h0 : ∀ p, 0 ≤ H p)
    (hi : ∀ p (τ : ℝ), H (p - τ • e 0) = H p) {lam : ℝ} (hl : 0 ≤ lam) (R : ℝ) :
    ∫ p in Sl R lam, H p ≤ lam * ∫ p in Bl (R + 1), H p := by
  have hms : MeasurableSet {p : P | p 0 ∈ Icc (0:ℝ) lam} :=
    (isClosed_Icc.preimage (co_cont 0)).measurableSet
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hl (integral_nonneg h0)),
    ofReal_set (Sl_c R lam) hH h0, ← integral_const_mul, ofReal_set (Bl_c (R + 1))
      (g := fun p => lam * H p) (continuous_const.mul hH) (fun p => mul_nonneg hl (h0 p))]
  have h1 : ∫⁻ p in Sl R lam, ENNReal.ofReal (H p) = ∫⁻ p in Bl R,
      ({p : P | p 0 ∈ Icc (0:ℝ) lam}).indicator (fun p => ENNReal.ofReal (H p)) p := by
    rw [lintegral_indicator hms, Measure.restrict_restrict hms, inter_comm]
  rw [h1]
  refine (avg 0 R (hH.measurable.ennreal_ofReal.indicator hms)).trans (lintegral_mono fun p => ?_)
  have h2 : ∀ τ : ℝ, ({p : P | p 0 ∈ Icc (0:ℝ) lam}).indicator (fun p => ENNReal.ofReal (H p))
      (p - τ • e 0) = (Icc (p 0 - lam) (p 0)).indicator (fun _ => ENNReal.ofReal (H p)) τ := by
    intro τ
    have h3 : (p - τ • e 0) 0 = p 0 - τ := by simp [e]
    by_cases h : τ ∈ Icc (p 0 - lam) (p 0)
    · have h4 : (p - τ • e 0) ∈ {p : P | p 0 ∈ Icc (0:ℝ) lam} := by
        change (p - τ • e 0) 0 ∈ Icc (0:ℝ) lam
        rw [h3]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_mem h, indicator_of_mem h4, hi]
    · have h4 : (p - τ • e 0) ∉ {p : P | p 0 ∈ Icc (0:ℝ) lam} := by
        intro hc
        have hc : (p - τ • e 0) 0 ∈ Icc (0:ℝ) lam := hc
        rw [h3] at hc
        exact h ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rw [indicator_of_notMem h, indicator_of_notMem h4]
  simp only [h2]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ENNReal.ofReal_mul hl, mul_comm]
  simp

/-- Cauchy inequality on a compact set -/
lemma csS {S : Set P} (hS : IsCompact S) {f g : P → ℝ} (hf : Continuous f) (hg : Continuous g) :
    |∫ p in S, f p * g p| ≤ √(∫ p in S, f p ^ 2) * √(∫ p in S, g p ^ 2) := by
  have hm : ∀ {f : P → ℝ}, Continuous f → MemLp f (ENNReal.ofReal 2) (volume.restrict S) := by
    intro f hf
    have : Integrable (fun p => f p ^ 2) (volume.restrict S) :=
      (hf.pow 2).continuousOn.integrableOn_compact hS
    have h2 := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 this
    simpa using h2
  have h := integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.two_two) (hm hf) (hm hg)
  have h1 : |∫ p in S, f p * g p| ≤ ∫ p in S, ‖f p‖ * ‖g p‖ := by
    have h2 := norm_integral_le_integral_norm (μ := volume.restrict S) (fun p => f p * g p)
    simpa only [Real.norm_eq_abs, abs_mul] using h2
  refine h1.trans (h.trans (le_of_eq ?_))
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simp

noncomputable def Vv (R : ℝ) : ℝ := (volume (Bl R)).toReal

lemma Vv_nn (R : ℝ) : 0 ≤ Vv R := ENNReal.toReal_nonneg

lemma int_const (R c : ℝ) : ∫ _ in Bl R, c = Vv R * c := by
  rw [setIntegral_const, smul_eq_mul]; rfl

/-- energy of an oscillating sum over cells -/
lemma wsum {f1 g : ℝ → ℝ} (hf : Continuous f1) (hf0 : ∀ z, 0 ≤ f1 z) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ z, f1 z ≤ C) (hfs : ∀ z, 3 ≤ |z| → f1 z = 0)
    (hg : Continuous g) (hp : Function.Periodic g 1) (S : Finset ℤ) (ξ : P →L[ℝ] ℝ)
    (L : ℤ → P →L[ℝ] ℝ) (i : Fin 10) (hξ : ξ (e i) = 0) (hL : ∀ c, L c (e i) = 1)
    {l : ℝ} (r : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) (R : ℝ) :
    ∫ p in Bl R, (∑ c ∈ S, f1 (ξ p / r - c) * |g (L c p / l)|) ^ 2
      ≤ 98 * C ^ 2 * Vv (R + 1) * ∫ v in (0:ℝ)..1, g v ^ 2 := by
  have hI0 : 0 ≤ ∫ v in (0:ℝ)..1, g v ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun v _ => sq_nonneg _
  have hWc : ∀ c : ℤ, Continuous (fun p => f1 (ξ p / r - c)) := fun c => by fun_prop
  have hgc : ∀ c : ℤ, Continuous (fun p => g (L c p / l)) := fun c => by fun_prop
  have hsum : ∀ p, ∑ c ∈ S, f1 (ξ p / r - c) ≤ 7 * C := fun p => cell_fin S _ hC hfC hfs
  have hpt : ∀ p, (∑ c ∈ S, f1 (ξ p / r - c) * |g (L c p / l)|) ^ 2
      ≤ 7 * C * ∑ c ∈ S, f1 (ξ p / r - c) * g (L c p / l) ^ 2 := by
    intro p
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S
      (r := fun c : ℤ => f1 (ξ p / r - c) * |g (L c p / l)|)
      (f := fun c : ℤ => f1 (ξ p / r - c)) (g := fun c : ℤ => f1 (ξ p / r - c) * g (L c p / l) ^ 2)
      (fun c _ => hf0 _) (fun c _ => mul_nonneg (hf0 _) (sq_nonneg _))
      (fun c _ => by rw [mul_pow, sq_abs]; ring)
    refine h1.trans (mul_le_mul_of_nonneg_right (hsum p) ?_)
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hf0 _) (sq_nonneg _)
  have hterm : ∀ c ∈ S, ∫ p in Bl R, f1 (ξ p / r - c) * g (L c p / l) ^ 2
      ≤ 2 * (∫ v in (0:ℝ)..1, g v ^ 2) * ∫ p in Bl (R + 1), f1 (ξ p / r - c) := by
    intro c _
    refine slabW (f := fun v => g v ^ 2) (hg.pow 2) (fun v => sq_nonneg _)
      (fun v => by simp only; rw [hp v]) (hWc c) (fun p => hf0 _) (L c) i (hL c) ?_ hl hl1 R
    intro p τ
    simp [hξ]
  have hint : ∀ c ∈ S, IntegrableOn (fun p => f1 (ξ p / r - c) * g (L c p / l) ^ 2) (Bl R) :=
    fun c _ => ((hWc c).mul ((hgc c).pow 2)).continuousOn.integrableOn_compact (Bl_c R)
  calc ∫ p in Bl R, (∑ c ∈ S, f1 (ξ p / r - c) * |g (L c p / l)|) ^ 2
      ≤ ∫ p in Bl R, 7 * C * ∑ c ∈ S, f1 (ξ p / r - c) * g (L c p / l) ^ 2 := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _)
        · exact (integrable_finset_sum _ hint).const_mul _
        · exact Eventually.of_forall hpt
    _ = 7 * C * ∑ c ∈ S, ∫ p in Bl R, f1 (ξ p / r - c) * g (L c p / l) ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ hint]
    _ ≤ 7 * C * ∑ c ∈ S, 2 * (∫ v in (0:ℝ)..1, g v ^ 2) * ∫ p in Bl (R + 1), f1 (ξ p / r - c) := by
        gcongr with c hc
        exact hterm c hc
    _ = 7 * C * (2 * (∫ v in (0:ℝ)..1, g v ^ 2) * ∫ p in Bl (R + 1), ∑ c ∈ S, f1 (ξ p / r - c)) := by
        rw [← Finset.mul_sum, integral_finsetSum]
        exact fun c _ => (hWc c).continuousOn.integrableOn_compact (Bl_c _)
    _ ≤ 7 * C * (2 * (∫ v in (0:ℝ)..1, g v ^ 2) * ∫ _ in Bl (R + 1), 7 * C) := by
        have h5 : ∫ p in Bl (R + 1), ∑ c ∈ S, f1 (ξ p / r - c) ≤ ∫ _ in Bl (R + 1), 7 * C := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun p => Finset.sum_nonneg fun c _ => hf0 _)
          · exact continuous_const.continuousOn.integrableOn_compact (Bl_c _)
          · exact Eventually.of_forall hsum
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (by positivity)) (by positivity)
    _ = _ := by rw [int_const]; ring

end CE

end PartF

section PartG

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CE

noncomputable def Bs : ℝ → ℝ := fun w => stair (2 * w)

lemma Bs_cd : ContDiff ℝ ∞ Bs := stair_cd.comp (contDiff_const.mul contDiff_id)

noncomputable abbrev Z (j : Fin 4) (p : P) : P := X stair Bs j p

lemma Z_cont (j : Fin 4) : Continuous (Z j) := (X_contDiff _ _ stair_cd Bs_cd j).continuous

/-- derivative along a field -/
noncomputable def D (j : Fin 4) (f : P → ℝ) (p : P) : ℝ := fderiv ℝ f p (Z j p)

lemma D_mul (j : Fin 4) {f g : P → ℝ} {p : P} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    D j (fun p => f p * g p) p = D j f p * g p + f p * D j g p := by
  unfold D
  rw [fderiv_fun_mul hf hg]
  simp; ring

lemma D_comp (j : Fin 4) {f : P → ℝ} {h : ℝ → ℝ} {p : P} (hh : DifferentiableAt ℝ h (f p))
    (hf : DifferentiableAt ℝ f p) :
    D j (fun p => h (f p)) p = deriv h (f p) * D j f p := by
  unfold D
  have := (hh.hasDerivAt.comp_hasFDerivAt p hf.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun p => h (f p)) p = deriv h (f p) • fderiv ℝ f p := this
  rw [h2]; simp

lemma D_sub (j : Fin 4) {f g : P → ℝ} {p : P} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    D j (fun p => f p - g p) p = D j f p - D j g p := by
  unfold D
  rw [fderiv_fun_sub hf hg]; simp

lemma D_sum (j : Fin 4) (S : Finset ℤ) {f : ℤ → P → ℝ} {p : P}
    (hf : ∀ c ∈ S, DifferentiableAt ℝ (f c) p) :
    D j (fun p => ∑ c ∈ S, f c p) p = ∑ c ∈ S, D j (f c) p := by
  unfold D
  rw [fderiv_fun_sum hf]; simp

lemma D_const_mul (j : Fin 4) (k : ℝ) {f : P → ℝ} {p : P} (hf : DifferentiableAt ℝ f p) :
    D j (fun p => k * f p) p = k * D j f p := by
  unfold D
  rw [fderiv_const_mul hf]; simp

lemma D_lin (j : Fin 4) (L : P →L[ℝ] ℝ) (p : P) : D j (fun p => L p) p = L (Z j p) := by
  unfold D
  rw [show (fun p => L p) = ⇑L from rfl, L.fderiv]

lemma D_w (j : Fin 4) (p : P) : D j (fun p => p 0) p = if j = 0 then 1 else 0 := by
  have := D_lin j (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 10)) p
  have h2 : D j (fun p : P => p 0) p = (Z j p) 0 := this
  rw [h2]
  fin_cases j <;> simp [X]

lemma D_cont (j : Fin 4) {f : P → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (D j f) :=
  (hf.continuous_fderiv (by simp)).clm_apply (Z_cont j)

lemma D_supp (j : Fin 4) {f : P → ℝ} {p : P} (hp : p ∉ tsupport f) : D j f p = 0 := by
  unfold D
  rw [fderiv_of_notMem_tsupport ℝ hp]; simp

lemma D_w0 {f : P → ℝ} {p : P} (hd : DifferentiableAt ℝ f p) (h : ∀ p (τ : ℝ), f (p - τ • e 0) = f p)
    (hp : 0 < p 0) : D 0 f p = 0 := by
  have hz : Z 0 p = e 0 := by
    have h1 : deriv stair (p 0) = 0 := by
      have : stair =ᶠ[𝓝 (p 0)] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hp] with w hw using stair_zero hw.le
      rw [this.deriv_eq]; simp
    have h2 : deriv Bs (p 0) = 0 := by
      have : Bs =ᶠ[𝓝 (p 0)] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hp] with w hw
        exact stair_zero (by linarith)
      rw [this.deriv_eq]; simp
    ext i
    fin_cases i <;> simp [X, e, h1, h2]
  unfold D
  rw [hz]
  refine fderiv_line hd ?_
  have : (fun s : ℝ => f (p + s • e 0)) = fun _ => f p := by
    funext s
    have := h p (-s)
    simpa using this
  rw [this]
  exact hasDerivAt_const _ _

lemma D_cell (j : Fin 4) {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (ξ M : P →L[ℝ] ℝ) (l : ℝ) (p : P) :
    D j (fun p => f (ξ p) * g (M p / l)) p
      = deriv f (ξ p) * ξ (Z j p) * g (M p / l) + f (ξ p) * (deriv g (M p / l) * (M (Z j p) / l)) := by
  have h1 : DifferentiableAt ℝ (fun p => f (ξ p)) p := (hf _).comp p ξ.differentiableAt
  have h3 : DifferentiableAt ℝ (fun p => M p / l) p := by fun_prop
  have h2 : DifferentiableAt ℝ (fun p => g (M p / l)) p :=
    DifferentiableAt.comp (g := g) p (hg _) h3
  rw [D_mul j h1 h2, D_comp j (hf _) ξ.differentiableAt, D_comp j (hg _) h3, D_lin]
  have h4 : D j (fun p => M p / l) p = M (Z j p) / l := by
    have h5 : (fun p => M p / l) = fun p => l⁻¹ * M p := by funext p; ring
    rw [h5, D_const_mul j l⁻¹ M.differentiableAt, D_lin]; ring
  rw [h4]

/-- one of the two symmetric sides of the group -/
structure Fr (ξ : P →L[ℝ] ℝ) (L : ℝ → P →L[ℝ] ℝ) (i : Fin 10) (H : ℝ → ℝ) (a : ℝ) : Prop where
  xi : ξ (e i) = 0
  li : ∀ x, L x (e i) = 1
  x0 : ξ (e 0) = 0
  l0 : ∀ x, L x (e 0) = 0
  xn : ∀ p, |ξ p| ≤ ‖p‖
  zx0 : ∀ p, ξ (Z 0 p) = 0
  zx3 : ∀ p, ξ (Z 3 p) = 0
  zx : ∀ j p, |ξ (Z j p)| ≤ 1
  zl0 : ∀ x p, L x (Z 0 p) = p 3 * deriv H (p 0)
  zl1 : ∀ x p, L x (Z 1 p) = 0
  zl2 : ∀ x p, L x (Z 2 p) = 0
  zl3 : ∀ x p, L x (Z 3 p) = (ξ p - x) ^ 3 / 6 + (H (p 0) + a)

noncomputable abbrev pr (i : Fin 10) : P →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i

lemma pr_le (i : Fin 10) (p : P) : |pr i p| ≤ ‖p‖ := by
  have := PiLp.norm_apply_le p i
  simpa using this

lemma fr0 (a : ℝ) : Fr (pr 1) (fun x => pr 6 - x • pr 5 + (x ^ 2 / 2) • pr 4 - (x ^ 3 / 6 - a) • pr 3)
    6 stair a := by
  constructor
  · simp [e]
  · intro x; simp [e]
  · simp [e]
  · intro x; simp [e]
  · exact pr_le 1
  · intro p; simp [X]
  · intro p; simp [X]
  · intro j p; fin_cases j <;> simp [X]
  · intro x p; simp [X]
  · intro x p; simp [X]
  · intro x p; simp [X]
  · intro x p; simp [X]; ring

lemma fr1 (a : ℝ) : Fr (pr 2) (fun x => pr 9 - x • pr 8 + (x ^ 2 / 2) • pr 7 - (x ^ 3 / 6 - a) • pr 3)
    9 Bs a := by
  constructor
  · simp [e]
  · intro x; simp [e]
  · simp [e]
  · intro x; simp [e]
  · exact pr_le 2
  · intro p; simp [X]
  · intro p; simp [X]
  · intro j p; fin_cases j <;> simp [X]
  · intro x p; simp [X]
  · intro x p; simp [X]
  · intro x p; simp [X]
  · intro x p; simp [X]; ring

/-- energy -/
noncomputable def N2 (f : P → ℝ) : ℝ := (∫ p, f p ^ 2) + ∑ j, ∫ p, D j f p ^ 2

lemma N2_nn (f : P → ℝ) : 0 ≤ N2 f :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

lemma set_le_N2 (S : Set P) (f : P → ℝ) (hf : Integrable (fun p => f p ^ 2)) :
    √(∫ p in S, f p ^ 2) ≤ √(N2 f) := by
  apply Real.sqrt_le_sqrt
  refine (setIntegral_le_integral hf (Eventually.of_forall fun p => sq_nonneg _)).trans ?_
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

lemma setD_le_N2 (S : Set P) (f : P → ℝ) (j : Fin 4) (hf : Integrable (fun p => D j f p ^ 2)) :
    √(∫ p in S, D j f p ^ 2) ≤ √(N2 f) := by
  apply Real.sqrt_le_sqrt
  refine (setIntegral_le_integral hf (Eventually.of_forall fun p => sq_nonneg _)).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
  exact Finset.single_le_sum (f := fun j => ∫ p, D j f p ^ 2)
    (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)

end CE

end PartG

section PartH

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CE

/-- oscillating sum over cells -/
noncomputable def Sf (ξ : P →L[ℝ] ℝ) (L : ℝ → P →L[ℝ] ℝ) (f g : ℝ → ℝ) (r l : ℝ) (N : ℕ) (p : P) : ℝ :=
  ∑ c ∈ Finset.Icc (-(N:ℤ)) N, f (ξ p / r - c) * g (L (r * c) p / l)

variable {ξ : P →L[ℝ] ℝ} {L : ℝ → P →L[ℝ] ℝ} {i : Fin 10} {H : ℝ → ℝ} {a : ℝ}

lemma Sf_cd {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (r l : ℝ) (N : ℕ) :
    ContDiff ℝ ∞ (Sf ξ L f g r l N) := by
  unfold Sf
  refine ContDiff.sum fun c _ => ?_
  exact (hf.comp ((ξ.contDiff.div_const r).sub contDiff_const)).mul
    (hg.comp ((L _).contDiff.div_const l))

lemma Sf_inv (h : Fr ξ L i H a) (f g : ℝ → ℝ) (r l : ℝ) (N : ℕ) (p : P) (τ : ℝ) :
    Sf ξ L f g r l N (p - τ • e 0) = Sf ξ L f g r l N p := by
  unfold Sf
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [h.x0, h.l0]

lemma Sf_D (j : Fin 4) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (r l : ℝ) (N : ℕ)
    (p : P) : D j (Sf ξ L f g r l N) p = ∑ c ∈ Finset.Icc (-(N:ℤ)) N,
      (deriv f (ξ p / r - c) / r * ξ (Z j p) * g (L (r * c) p / l)
        + f (ξ p / r - c) * (deriv g (L (r * c) p / l) * (L (r * c) (Z j p) / l))) := by
  have hfd := hf.differentiable (by simp)
  have hgd := hg.differentiable (by simp)
  have h1 : ∀ c : ℤ, Differentiable ℝ (fun v => f (v / r - c)) := fun c => by fun_prop
  unfold Sf
  rw [D_sum]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [D_cell j (h1 c) hgd ξ (L (r * c)) l p]
    have h2 : deriv (fun v => f (v / r - c)) (ξ p) = deriv f (ξ p / r - c) / r := by
      have h3 : HasDerivAt (fun v : ℝ => v / r - c) (1 / r) (ξ p) :=
        ((hasDerivAt_id (ξ p)).div_const r).sub_const _
      have := ((hfd (ξ p / r - c)).hasDerivAt.comp (ξ p) h3).deriv
      rw [show (fun v => f (v / r - c)) = f ∘ (fun v : ℝ => v / r - c) from rfl, this]; ring
    rw [h2]
  · intro c _
    fun_prop

lemma Sf_abs (f g : ℝ → ℝ) (r l : ℝ) (N : ℕ) (p : P) :
    |Sf ξ L f g r l N p| ≤ ∑ c ∈ Finset.Icc (-(N:ℤ)) N, |f (ξ p / r - c)| * |g (L (r * c) p / l)| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_mul]

/-- pointwise derivative bound on a plateau -/
lemma T_der (h : Fr ξ L i H a) {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q) {r l : ℝ} (hr : 0 < r) (hl : 0 < l)
    (N : ℕ) {p : P} (h1 : H (p 0) = -a) (h2 : deriv H (p 0) = 0) (j : Fin 4) :
    |D j (Sf ξ L tt Q r l N) p| ≤
      1 / r * (∑ c ∈ Finset.Icc (-(N:ℤ)) N, |deriv tt (ξ p / r - c)| * |Q (L (r * c) p / l)|)
      + 4 * r ^ 3 / (3 * l) *
        (∑ c ∈ Finset.Icc (-(N:ℤ)) N, tt (ξ p / r - c) * |deriv Q (L (r * c) p / l)|) := by
  rw [Sf_D j tt_cd hQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_div, abs_of_pos hr]
    have := h.zx j p
    calc |deriv tt (ξ p / r - c)| / r * |ξ (Z j p)| * |Q (L (r * c) p / l)|
        ≤ |deriv tt (ξ p / r - c)| / r * 1 * |Q (L (r * c) p / l)| := by gcongr
      _ = _ := by ring
  · by_cases hz : tt (ξ p / r - c) = 0
    · rw [hz]; simp
    have h3 := tt_supp hz
    have h4 : |L (r * c) (Z j p)| ≤ 4 * r ^ 3 / 3 := by
      have h0 : (0:ℝ) ≤ 4 * r ^ 3 / 3 := by positivity
      have h5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
      rcases h5 with rfl | rfl | rfl | rfl
      · rw [h.zl0, h2]; simpa using h0
      · rw [h.zl1]; simpa using h0
      · rw [h.zl2]; simpa using h0
      · rw [h.zl3, h1]
        have h6 : ξ p - r * c = r * (ξ p / r - c) := by field_simp
        rw [h6, neg_add_cancel, add_zero, abs_div, abs_pow, abs_mul, abs_of_pos hr]
        have h7 : (r * |ξ p / r - c|) ^ 3 ≤ (r * 2) ^ 3 := by gcongr
        rw [abs_of_pos (by norm_num : (0:ℝ) < 6)]
        linarith [h7, (by ring : (r * 2) ^ 3 = 8 * r ^ 3)]
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (tt_nn _), abs_of_pos hl]
    calc tt (ξ p / r - c) * (|deriv Q (L (r * c) p / l)| * (|L (r * c) (Z j p)| / l))
        ≤ tt (ξ p / r - c) * (|deriv Q (L (r * c) p / l)| * (4 * r ^ 3 / 3 / l)) := by
          have := tt_nn (ξ p / r - c)
          gcongr
      _ = _ := by field_simp

/-- Gaussian style splitting -/
lemma sq3 (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

lemma N2_le {V : P → ℝ} {R : ℝ} {g : P → ℝ} (hs : tsupport V ⊆ Bl R)
    (hg : IntegrableOn g (Bl R)) (h0 : ∀ p, V p ^ 2 ≤ g p) (h1 : ∀ j p, D j V p ^ 2 ≤ g p) :
    N2 V ≤ 5 * ∫ p in Bl R, g p := by
  have key : ∀ f : P → ℝ, (∀ p, p ∉ tsupport V → f p = 0) → (∀ p, f p ^ 2 ≤ g p) →
      ∫ p, f p ^ 2 ≤ ∫ p in Bl R, g p := by
    intro f hf hfg
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Bl R)
      (fun p hp => by rw [hf p (fun h => hp (hs h))]; simp)]
    exact integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) hg
      (Eventually.of_forall hfg)
  have a0 := key V (fun p hp => image_eq_zero_of_notMem_tsupport hp) h0
  have a1 : ∑ j, ∫ p, D j V p ^ 2 ≤ ∑ _j : Fin 4, ∫ p in Bl R, g p :=
    Finset.sum_le_sum fun j _ => key _ (fun p hp => D_supp j hp) (h1 j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at a1
  unfold N2
  push_cast at a1
  linarith

lemma E1 (h : Fr ξ L i H a) {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQp : Function.Periodic Q 1)
    (hQ0 : ∀ v, 0 ≤ Q v) {r l : ℝ} (hr : 0 < r) (hl : 0 < l) (hl1 : l ≤ 1) (N : ℕ)
    {R M Λ Cχ q1 q2 : ℝ} {U : P → ℝ} (hU : ContDiff ℝ ∞ U) (hUs : tsupport U ⊆ Bl R)
    (hUM : ∀ p, |U p| ≤ M) (hUD : ∀ j p, |D j U p| ≤ M)
    (hΛ1 : 1 ≤ Λ) (hΛ : ∀ x, |deriv s x| ≤ Λ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ w, 0 ≤ χ w) (hχ1 : ∀ w, χ w ≤ 1) (hχd : ∀ w, |deriv χ w| ≤ Cχ)
    (hχH : ∀ w, χ w ≠ 0 → H =ᶠ[𝓝 w] fun _ => -a)
    (h1 : ∫ v in (0:ℝ)..1, Q v ^ 2 ≤ q1) (h2 : ∫ v in (0:ℝ)..1, deriv Q v ^ 2 ≤ q2) :
    N2 (fun p => U p * s (1 - χ (p 0) * (2 * Sf ξ L tt Q r l N p)) - U p) ≤
      5 * (3 * (M * Λ) ^ 2 * ((2 * (1 + Cχ)) ^ 2 * (98 * Vv (R + 1) * q1)
        + (2 / r) ^ 2 * (98 * Λ ^ 2 * Vv (R + 1) * q1)
        + (8 * r ^ 3 / (3 * l)) ^ 2 * (98 * Vv (R + 1) * q2))) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hUM 0)
  have hC : 0 ≤ Cχ := (abs_nonneg _).trans (hχd 0)
  have hΛ0 : 0 ≤ Λ := by linarith
  set T : P → ℝ := fun p => 2 * Sf ξ L tt Q r l N p with hT
  have hScd := Sf_cd (ξ := ξ) (L := L) tt_cd hQ r l N
  have hTcd : ContDiff ℝ ∞ T := contDiff_const.mul hScd
  have hS0 : ∀ p, 0 ≤ Sf ξ L tt Q r l N p := fun p =>
    Finset.sum_nonneg fun c _ => mul_nonneg (tt_nn _) (hQ0 _)
  have hT0 : ∀ p, 0 ≤ T p := fun p => mul_nonneg zero_le_two (hS0 p)
  have hχw : ContDiff ℝ ∞ (fun p : P => χ (p 0)) := hχ.comp (cd_coord 0)
  set A0 : P → ℝ := fun p => ∑ c ∈ Finset.Icc (-(N:ℤ)) N, tt (ξ p / r - c) * |Q (L (r * c) p / l)| with hA0
  set A1 : P → ℝ := fun p => ∑ c ∈ Finset.Icc (-(N:ℤ)) N, |deriv tt (ξ p / r - c)| * |Q (L (r * c) p / l)| with hA1
  set A2 : P → ℝ := fun p => ∑ c ∈ Finset.Icc (-(N:ℤ)) N, tt (ξ p / r - c) * |deriv Q (L (r * c) p / l)| with hA2
  have hdtt : Continuous (deriv tt) := (cd_deriv tt_cd).continuous
  have hdQ : Continuous (deriv Q) := (cd_deriv hQ).continuous
  have httc := tt_cd.continuous
  have hQc := hQ.continuous
  have cA0 : Continuous A0 := by rw [hA0]; fun_prop
  have cA1 : Continuous A1 := by rw [hA1]; fun_prop
  have cA2 : Continuous A2 := by rw [hA2]; fun_prop
  have pA0 : ∀ p, 0 ≤ A0 p := fun p => Finset.sum_nonneg fun c _ => mul_nonneg (tt_nn _) (abs_nonneg _)
  have pA1 : ∀ p, 0 ≤ A1 p := fun p => Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have pA2 : ∀ p, 0 ≤ A2 p := fun p => Finset.sum_nonneg fun c _ => mul_nonneg (tt_nn _) (abs_nonneg _)
  have hTA : ∀ p, T p = 2 * A0 p := fun p => by
    simp only [hT, hA0, Sf]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [abs_of_nonneg (hQ0 _)]
  -- the three energies
  have hdQp : Function.Periodic (deriv Q) 1 := by
    intro v
    have h1 : (fun x => Q (x + 1)) = Q := funext fun x => hQp x
    have h3 := congrFun (congrArg deriv h1) v
    rw [← h3]
    simp [deriv_comp_add_const]
  have tz : ∀ z, 3 ≤ |z| → tt z = 0 := fun z hz => by
    by_contra hc; linarith [tt_supp hc]
  have dz : ∀ z, 3 ≤ |z| → |deriv tt z| = 0 := fun z hz => by
    by_contra hc
    exact absurd (dtt_supp (fun h => hc (by rw [h]; simp))) (not_lt.2 hz)
  have hV := Vv_nn (R + 1)
  have I0 : ∫ p in Bl R, A0 p ^ 2 ≤ 98 * Vv (R + 1) * q1 := by
    refine (wsum httc tt_nn zero_le_one tt_le tz hQc hQp _ ξ (fun c => L (r * c)) i h.xi
      (fun c => h.li _) r hl hl1 R).trans ?_
    rw [one_pow, mul_one]; gcongr
  have I1 : ∫ p in Bl R, A1 p ^ 2 ≤ 98 * Λ ^ 2 * Vv (R + 1) * q1 := by
    refine (wsum hdtt.abs (fun _ => abs_nonneg _) hΛ0 (dtt_bound hΛ) dz hQc hQp _ ξ
      (fun c => L (r * c)) i h.xi (fun c => h.li _) r hl hl1 R).trans ?_
    gcongr
  have I2 : ∫ p in Bl R, A2 p ^ 2 ≤ 98 * Vv (R + 1) * q2 := by
    refine (wsum httc tt_nn zero_le_one tt_le tz hdQ hdQp _ ξ (fun c => L (r * c)) i h.xi
      (fun c => h.li _) r hl hl1 R).trans ?_
    rw [one_pow, mul_one]; gcongr
  -- pointwise
  set B : P → ℝ := fun p => M * Λ * (2 * (1 + Cχ) * A0 p + 2 / r * A1 p + 8 * r ^ 3 / (3 * l) * A2 p) with hB
  have hB0 : ∀ p, M * Λ * (2 * A0 p) ≤ B p := by
    intro p
    have e1 := pA0 p; have e2 := pA1 p; have e3 := pA2 p
    rw [hB]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ 2 * Cχ * A0 p + 2 / r * A1 p + 8 * r ^ 3 / (3 * l) * A2 p := by positivity
    nlinarith
  set F : P → ℝ := fun p => s (1 - χ (p 0) * T p) with hF
  have hAr : ContDiff ℝ ∞ (fun p => χ (p 0) * T p) := hχw.mul hTcd
  have hFcd : ContDiff ℝ ∞ F := s_cd.comp (contDiff_const.sub hAr)
  have hF1 : ∀ p, |F p - 1| ≤ Λ * (2 * A0 p) := by
    intro p
    have e1 := s_lip hΛ (1 - χ (p 0) * T p) 1
    rw [s_one le_rfl] at e1
    refine e1.trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
    rw [show 1 - χ (p 0) * T p - 1 = -(χ (p 0) * T p) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (hχ0 _) (hT0 p)), ← hTA]
    exact mul_le_of_le_one_left (hT0 p) (hχ1 _)
  have hFD : ∀ j p, |D j F p| ≤ Λ * (Cχ * (2 * A0 p) + (2 / r * A1 p + 8 * r ^ 3 / (3 * l) * A2 p)) := by
    intro j p
    have d1 : DifferentiableAt ℝ (fun p : P => χ (p 0)) p := hχw.differentiable (by simp) p
    have d2 : DifferentiableAt ℝ T p := hTcd.differentiable (by simp) p
    have dm : DifferentiableAt ℝ (fun p : P => χ (p 0) * T p) p := d1.mul d2
    have d3 : DifferentiableAt ℝ (fun p : P => 1 - χ (p 0) * T p) p :=
      (contDiff_const.sub hAr).differentiable (by simp) p
    have e1 : D j F p = deriv s (1 - χ (p 0) * T p) * D j (fun p => 1 - χ (p 0) * T p) p :=
      D_comp j (s_diff _) d3
    have e2 : D j (fun p => 1 - χ (p 0) * T p) p = - (deriv χ (p 0) * D j (fun p => p 0) p * T p
        + χ (p 0) * D j T p) := by
      rw [D_sub j (differentiableAt_const _) dm, D_mul j d1 d2,
        D_comp j (hχ.differentiable (by simp) _) ((cd_coord 0).differentiable (by simp) p)]
      unfold D; simp
    rw [e1, e2, abs_mul, abs_neg]
    refine mul_le_mul (hΛ _) ?_ (abs_nonneg _) hΛ0
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hT0 p), hTA]
      have := pA0 p
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [abs_mul, D_w]
      split_ifs
      · simpa using hχd _
      · simpa using hC
    · by_cases hz : χ (p 0) = 0
      · rw [hz, zero_mul, abs_zero]
        have := pA1 p; have := pA2 p
        positivity
      · have e3 := hχH _ hz
        have e4 := T_der h hQ hr hl N e3.eq_of_nhds (by rw [e3.deriv_eq]; simp) j
        have e5 : D j T p = 2 * D j (Sf ξ L tt Q r l N) p :=
          D_const_mul j 2 (hScd.differentiable (by simp) p)
        rw [e5, abs_mul, abs_mul, abs_two, abs_of_nonneg (hχ0 _)]
        calc χ (p 0) * (2 * |D j (Sf ξ L tt Q r l N) p|) ≤ 1 * (2 * |D j (Sf ξ L tt Q r l N) p|) := by
              gcongr; exact hχ1 _
          _ ≤ 1 * (2 * (1 / r * A1 p + 4 * r ^ 3 / (3 * l) * A2 p)) := by gcongr
          _ = _ := by ring
  set V : P → ℝ := fun p => U p * F p - U p with hVd
  have b0 : ∀ p, |V p| ≤ B p := by
    intro p
    refine le_trans ?_ (hB0 p)
    rw [show V p = U p * (F p - 1) by simp only [hVd]; ring, abs_mul, mul_assoc]
    exact mul_le_mul (hUM p) (hF1 p) (abs_nonneg _) hM
  have b1 : ∀ j p, |D j V p| ≤ B p := by
    intro j p
    have d1 := hU.differentiable (by simp) p
    have d2 := hFcd.differentiable (by simp) p
    have e1 : D j V p = D j U p * (F p - 1) + U p * D j F p := by
      have dm : DifferentiableAt ℝ (fun p : P => U p * F p) p := d1.mul d2
      simp only [hVd]
      rw [D_sub j dm d1, D_mul j d1 d2]; ring
    rw [e1]
    calc |D j U p * (F p - 1) + U p * D j F p|
        ≤ |D j U p| * |F p - 1| + |U p| * |D j F p| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
      _ ≤ M * (Λ * (2 * A0 p)) + M * (Λ * (Cχ * (2 * A0 p)
            + (2 / r * A1 p + 8 * r ^ 3 / (3 * l) * A2 p))) :=
          add_le_add (mul_le_mul (hUD j p) (hF1 p) (abs_nonneg _) hM)
            (mul_le_mul (hUM p) (hFD j p) (abs_nonneg _) hM)
      _ = B p := by simp only [hB]; ring
  have hVs : tsupport V ⊆ Bl R := by
    refine (closure_mono ?_).trans hUs
    intro p hp hc
    exact hp (by simp only [hVd]; rw [hc]; ring)
  set g : P → ℝ := fun p => 3 * (M * Λ) ^ 2 * ((2 * (1 + Cχ)) ^ 2 * A0 p ^ 2 + (2 / r) ^ 2 * A1 p ^ 2
    + (8 * r ^ 3 / (3 * l)) ^ 2 * A2 p ^ 2) with hg
  have hBg : ∀ p, B p ^ 2 ≤ g p := by
    intro p
    have := sq3 (2 * (1 + Cχ) * A0 p) (2 / r * A1 p) (8 * r ^ 3 / (3 * l) * A2 p)
    simp only [hB, hg]
    rw [mul_pow]
    calc _ ≤ (M * Λ) ^ 2 * (3 * ((2 * (1 + Cχ) * A0 p) ^ 2 + (2 / r * A1 p) ^ 2
          + (8 * r ^ 3 / (3 * l) * A2 p) ^ 2)) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = _ := by ring
  have hio : ∀ {f : P → ℝ}, Continuous f → IntegrableOn f (Bl R) := fun hf =>
    hf.continuousOn.integrableOn_compact (Bl_c R)
  refine (N2_le hVs (g := g) (hio (by fun_prop))
    (fun p => le_trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (b0 p) 2) (hBg p))
    (fun j p => le_trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (b1 j p) 2) (hBg p))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simp only [hg]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have j0 : IntegrableOn (fun p => (2 * (1 + Cχ)) ^ 2 * A0 p ^ 2) (Bl R) := hio (by fun_prop)
  have j1 : IntegrableOn (fun p => (2 / r) ^ 2 * A1 p ^ 2) (Bl R) := hio (by fun_prop)
  have j2 : IntegrableOn (fun p => (8 * r ^ 3 / (3 * l)) ^ 2 * A2 p ^ 2) (Bl R) := hio (by fun_prop)
  have j3 : IntegrableOn (fun p => (2 * (1 + Cχ)) ^ 2 * A0 p ^ 2 + (2 / r) ^ 2 * A1 p ^ 2) (Bl R) := j0.add j1
  rw [integral_add j3 j2, integral_add j0 j1, integral_const_mul, integral_const_mul,
    integral_const_mul]
  gcongr

end CE

end PartH

section PartI

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CE

noncomputable def kap (lam : ℝ) (p : P) : ℝ := deriv s (p 0 / lam) / lam
noncomputable def sig (lam : ℝ) (p : P) : ℝ := s (p 0 / lam)

lemma sig_cd (lam : ℝ) : ContDiff ℝ ∞ (sig lam) :=
  s_cd.comp ((cd_coord 0).div_const lam)
lemma kap_cd (lam : ℝ) : ContDiff ℝ ∞ (kap lam) :=
  ((cd_deriv s_cd).comp ((cd_coord 0).div_const lam)).div_const lam

lemma D_sig (j : Fin 4) (lam : ℝ) (p : P) : D j (sig lam) p = if j = 0 then kap lam p else 0 := by
  have h1 : ∀ w : ℝ, HasDerivAt (fun w => s (w / lam)) (deriv s (w / lam) / lam) w := fun w => by
    have h3 : HasDerivAt (fun v : ℝ => v / lam) (1 / lam) w := (hasDerivAt_id w).div_const lam
    have := (s_diff (w / lam)).hasDerivAt.comp w h3
    refine this.congr_deriv (by ring)
  have h2 := D_comp j (h1 (p 0)).differentiableAt ((cd_coord 0).differentiable (by simp) p)
  rw [(h1 (p 0)).deriv, D_w] at h2
  refine Eq.trans h2 ?_
  split_ifs <;> simp [kap]

lemma D_kap3 (lam : ℝ) (p : P) : D 3 (kap lam) p = 0 := by
  have h1 : Differentiable ℝ (fun w => deriv s (w / lam) / lam) := by
    have := (cd_deriv s_cd).differentiable (by simp)
    fun_prop
  have h2 := D_comp 3 (h1 (p 0)) ((cd_coord 0).differentiable (by simp) p)
  rw [D_w] at h2
  refine Eq.trans h2 ?_
  simp

lemma kap_ne {lam : ℝ} (hl : 0 < lam) {p : P} (h : kap lam p ≠ 0) : 0 < p 0 ∧ p 0 < lam := by
  by_contra hc
  apply h
  unfold kap
  rw [ds_zero, zero_div]
  by_contra h2
  push Not at h2
  exact hc ⟨by have := mul_pos h2.1 hl; rwa [div_mul_cancel₀ _ hl.ne'] at this,
    by have := h2.2; rwa [div_lt_one hl] at this⟩

lemma kap_nn {lam : ℝ} (hl : 0 < lam) (p : P) : 0 ≤ kap lam p := div_nonneg (ds_nn _) hl.le

lemma cs_of {ψ : P → ℝ} {R : ℝ} (hc : tsupport ψ ⊆ Bl R) : HasCompactSupport ψ :=
  (Bl_c R).of_isClosed_subset (isClosed_tsupport _) hc

lemma div0' (j : Fin 4) {φ : P → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ p, D j φ p = 0 := div0 stair Bs stair_cd Bs_cd j hφ hc

lemma D_cs (j : Fin 4) {ψ : P → ℝ} (hc : HasCompactSupport ψ) : HasCompactSupport (D j ψ) := by
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
  intro p hp
  by_contra h
  exact hp (D_supp j h)

lemma icc {f g : P → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hg : Continuous g) :
    Integrable (fun p => f p * g p) :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_right

lemma ibp0 {ψ G : P → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hG : ContDiff ℝ 1 G)
    (hGi : ∀ p (τ : ℝ), G (p - τ • e 0) = G p) {lam : ℝ} (_hl : 0 < lam) :
    ∫ p, ψ p * (kap lam p * G p) = -∫ p, D 0 ψ p * (sig lam p * G p) := by
  have hsc : ContDiff ℝ 1 (sig lam) := (sig_cd lam).of_le (by simp)
  have hkc := (kap_cd lam).continuous
  have hsG : ContDiff ℝ 1 (fun p => sig lam p * G p) := hsc.mul hG
  have hφ : ContDiff ℝ 1 (fun p => ψ p * (sig lam p * G p)) := hψ.mul hsG
  have h1 := div0' 0 hφ hc.mul_right
  have h2 : ∀ p, D 0 (fun p => ψ p * (sig lam p * G p)) p
      = D 0 ψ p * (sig lam p * G p) + ψ p * (kap lam p * G p) := by
    intro p
    have d1 := hψ.differentiable (by simp) p
    have d2 := hsc.differentiable (by simp) p
    have d3 := hG.differentiable (by simp) p
    rw [D_mul 0 d1 (hsG.differentiable (by simp) p), D_mul 0 d2 d3, D_sig]
    have h3 : sig lam p * D 0 G p = 0 := by
      by_cases hp : 0 < p 0
      · rw [D_w0 d3 hGi hp, mul_zero]
      · have : sig lam p = 0 := s_zero (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hp) _hl.le)
        rw [this, zero_mul]
    rw [h3]; simp
  simp only [h2] at h1
  have i1 : Integrable (fun p => D 0 ψ p * (sig lam p * G p)) := icc (D_cont 0 hψ) (D_cs 0 hc) hsG.continuous
  have i2 : Integrable (fun p => ψ p * (kap lam p * G p)) := icc hψ.continuous hc (hkc.mul hG.continuous)
  rw [integral_add i1 i2] at h1
  linarith

lemma ibp3 {ψ G h : P → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hG : ContDiff ℝ 1 G)
    (hh : ContDiff ℝ 1 h) (lam : ℝ) :
    ∫ p, ψ p * (kap lam p * G p * D 3 h p)
      = -((∫ p, D 3 ψ p * (kap lam p * G p * h p)) + ∫ p, ψ p * (kap lam p * D 3 G p * h p)) := by
  have hkc : ContDiff ℝ 1 (kap lam) := (kap_cd lam).of_le (by simp)
  have hkG : ContDiff ℝ 1 (fun p => kap lam p * G p) := hkc.mul hG
  have hkGh : ContDiff ℝ 1 (fun p => kap lam p * G p * h p) := hkG.mul hh
  have h1 := div0' 3 (φ := fun p => ψ p * (kap lam p * G p * h p)) (hψ.mul hkGh) hc.mul_right
  have h2 : ∀ p, D 3 (fun p => ψ p * (kap lam p * G p * h p)) p
      = D 3 ψ p * (kap lam p * G p * h p) + ψ p * (kap lam p * D 3 G p * h p)
        + ψ p * (kap lam p * G p * D 3 h p) := by
    intro p
    have d1 := hψ.differentiable (by simp) p
    have d2 := hkc.differentiable (by simp) p
    have d3 := hG.differentiable (by simp) p
    rw [D_mul 3 d1 (hkGh.differentiable (by simp) p),
      D_mul 3 (hkG.differentiable (by simp) p) (hh.differentiable (by simp) p), D_mul 3 d2 d3, D_kap3]
    ring
  simp only [h2] at h1
  have c1 := hψ.continuous
  have c2 := hkc.continuous
  have c3 := hG.continuous
  have c4 := hh.continuous
  have c5 := D_cont 3 hG
  have c6 := D_cont 3 hh
  have i1 : Integrable (fun p => D 3 ψ p * (kap lam p * G p * h p)) :=
    icc (D_cont 3 hψ) (D_cs 3 hc) hkGh.continuous
  have i2 : Integrable (fun p => ψ p * (kap lam p * D 3 G p * h p)) :=
    icc c1 hc ((c2.mul c5).mul c4)
  have i3 : Integrable (fun p => ψ p * (kap lam p * G p * D 3 h p)) :=
    icc c1 hc ((c2.mul c3).mul c6)
  have i4 : Integrable (fun p => D 3 ψ p * (kap lam p * G p * h p) + ψ p * (kap lam p * D 3 G p * h p)) :=
    i1.add i2
  rw [integral_add i4 i3, integral_add i1 i2] at h1
  linarith

lemma Sl_restrict {f : P → ℝ} (R lam : ℝ) (h : ∀ p : P, p 0 ∉ Icc (0:ℝ) lam → f p = 0) :
    ∫ p in Bl R, f p = ∫ p in Sl R lam, f p := by
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero (Bl_c R).measurableSet inter_subset_left ?_
  intro p hp
  exact h p fun hc => hp.2 ⟨hp.1, hc⟩

lemma kap_L2 {Λ : ℝ} (hΛ : ∀ x, |deriv s x| ≤ Λ) (R : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ p in Bl R, kap (μ ^ 2) p ^ 2 ≤ (Λ * √(Vv (R + 1)) / μ) ^ 2 := by
  have hl : 0 < μ ^ 2 := by positivity
  rw [Sl_restrict R (μ ^ 2)]
  · have h1 : ∫ p in Sl R (μ ^ 2), kap (μ ^ 2) p ^ 2 ≤ ∫ _p in Sl R (μ ^ 2), (Λ / μ ^ 2) ^ 2 := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _)
      · exact continuous_const.continuousOn.integrableOn_compact (Sl_c R _)
      · refine Eventually.of_forall fun p => ?_
        simp only
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        unfold kap
        rw [abs_div, abs_of_pos hl]
        exact div_le_div_of_nonneg_right (hΛ _) hl.le
    refine h1.trans ((wslab (H := fun _ => (Λ / μ ^ 2) ^ 2) continuous_const (fun _ => sq_nonneg _)
      (fun _ _ => rfl) hl.le R).trans ?_)
    rw [int_const]
    have h5 : (Λ * √(Vv (R + 1)) / μ) ^ 2 = Λ ^ 2 * Vv (R + 1) / μ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Vv_nn _)]
    rw [h5]
    apply le_of_eq
    field_simp
  · intro p hp
    by_contra hc
    have := kap_ne hl (fun h => hc (by rw [h]; ring))
    exact hp ⟨this.1.le, this.2.le⟩

/-- pairing with a function dominated by the kernel -/
lemma pair {Λ : ℝ} (hΛ : ∀ x, |deriv s x| ≤ Λ) {R : ℝ} {μ : ℝ} (hμ : 0 < μ) {f g : P → ℝ} {K E : ℝ}
    (hK : 0 ≤ K) (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ p, p ∉ Bl R → f p = 0)
    (hgK : ∀ p ∈ Bl R, |g p| ≤ K * |kap (μ ^ 2) p|) (hE : √(∫ p in Bl R, f p ^ 2) ≤ E) :
    |∫ p, f p * g p| ≤ E * (K * (Λ * √(Vv (R + 1)) / μ)) := by
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 0)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Bl R)
      (fun p hp => by rw [hf0 p hp, zero_mul])]
  refine (csS (Bl_c R) hf hg).trans ?_
  refine mul_le_mul hE ?_ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hE)
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have hk := (kap_cd (μ ^ 2)).continuous
  calc ∫ p in Bl R, g p ^ 2 ≤ ∫ p in Bl R, K ^ 2 * kap (μ ^ 2) p ^ 2 := by
        apply setIntegral_mono_on
        · exact (hg.pow 2).continuousOn.integrableOn_compact (Bl_c R)
        · exact (continuous_const.mul (hk.pow 2)).continuousOn.integrableOn_compact (Bl_c R)
        · exact (Bl_c R).measurableSet
        · intro p hp
          rw [← sq_abs (g p), ← sq_abs (kap _ p), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hgK p hp) 2
    _ ≤ K ^ 2 * (Λ * √(Vv (R + 1)) / μ) ^ 2 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (kap_L2 hΛ R hμ) (sq_nonneg _)
    _ = _ := by ring

/-- shrinking the layer -/
lemma stepA {ψ G : P → ℝ} {R : ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ Bl R)
    (hG : ContDiff ℝ 1 G) (hGi : ∀ p (τ : ℝ), G (p - τ • e 0) = G p) {lam lam' : ℝ}
    (hl' : 0 < lam') (hll : lam' ≤ lam) :
    |(∫ p, ψ p * (kap lam' p * G p)) - ∫ p, ψ p * (kap lam p * G p)|
      ≤ √(N2 ψ) * √(lam * ∫ p in Bl (R + 1), G p ^ 2) := by
  have hl : 0 < lam := hl'.trans_le hll
  have hc := cs_of hs
  have c1 := (sig_cd lam).continuous
  have c2 := (sig_cd lam').continuous
  have c3 := hG.continuous
  have c4 := D_cont 0 hψ
  rw [ibp0 hψ hc hG hGi hl', ibp0 hψ hc hG hGi hl]
  have h1 : (-∫ p, D 0 ψ p * (sig lam' p * G p)) - (-∫ p, D 0 ψ p * (sig lam p * G p))
      = ∫ p, D 0 ψ p * ((sig lam p - sig lam' p) * G p) := by
    have e1 : ∀ p, D 0 ψ p * ((sig lam p - sig lam' p) * G p)
        = D 0 ψ p * (sig lam p * G p) - D 0 ψ p * (sig lam' p * G p) := fun p => by ring
    simp only [e1]
    have i1 : Integrable (fun p => D 0 ψ p * (sig lam p * G p)) := icc c4 (D_cs 0 hc) (c1.mul c3)
    have i2 : Integrable (fun p => D 0 ψ p * (sig lam' p * G p)) := icc c4 (D_cs 0 hc) (c2.mul c3)
    rw [integral_sub i1 i2]
    ring
  rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Bl R)
      (fun p hp => by rw [D_supp 0 (fun h => hp (hs h)), zero_mul])]
  have c6 : Continuous (fun p => (sig lam p - sig lam' p) * G p) := (c1.sub c2).mul c3
  refine (csS (Bl_c R) c4 c6).trans ?_
  refine mul_le_mul (setD_le_N2 _ _ 0 ?_) ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have := icc c4 (D_cs 0 hc) c4
    simpa only [← sq] using this
  apply Real.sqrt_le_sqrt
  rw [Sl_restrict R lam]
  · refine le_trans ?_ (wslab (H := fun p => G p ^ 2) (c3.pow 2) (fun p => sq_nonneg _)
      (fun p τ => by rw [hGi]) hl.le R)
    apply setIntegral_mono_on
    · exact (c6.pow 2).continuousOn.integrableOn_compact (Sl_c R _)
    · exact (c3.pow 2).continuousOn.integrableOn_compact (Sl_c R _)
    · exact (Sl_c R lam).measurableSet
    · intro p _
      rw [mul_pow]
      apply mul_le_of_le_one_left (sq_nonneg _)
      have a1 := s_nn (p 0 / lam); have a2 := s_le (p 0 / lam)
      have a3 := s_nn (p 0 / lam'); have a4 := s_le (p 0 / lam')
      change (s (p 0 / lam) - s (p 0 / lam')) ^ 2 ≤ 1
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith
  · intro p hp
    have : sig lam p = sig lam' p := by
      unfold sig
      by_cases h0 : p 0 ≤ 0
      · rw [s_zero (div_nonpos_of_nonpos_of_nonneg h0 hl.le),
          s_zero (div_nonpos_of_nonpos_of_nonneg h0 hl'.le)]
      · push Not at h0
        have h2 : lam ≤ p 0 := by
          by_contra hc2
          exact hp ⟨h0.le, (not_le.1 hc2).le⟩
        rw [s_one ((one_le_div hl).2 h2), s_one ((one_le_div hl').2 (hll.trans h2))]
    rw [this]; ring

variable {ξ : P →L[ℝ] ℝ} {L : ℝ → P →L[ℝ] ℝ} {i : Fin 10} {H : ℝ → ℝ} {a : ℝ}

/-- profile of the corrector -/
noncomputable def hp (a r l : ℝ) (z : ℝ) : ℝ := l * th z / (a + tt z * (r * z) ^ 3 / 6)

lemma hp_den {r : ℝ} (hr : 0 < r) (hra : 8 * r ^ 3 ≤ 3 * a) (z : ℝ) :
    a / 2 ≤ a + tt z * (r * z) ^ 3 / 6 := by
  by_cases hz : tt z = 0
  · rw [hz]; have : 0 < r ^ 3 := by positivity
    linarith
  have h1 := tt_supp hz
  have h2 : |tt z * (r * z) ^ 3| ≤ 1 * (r * 2) ^ 3 := by
    rw [abs_mul, abs_pow, abs_mul, abs_of_pos hr, abs_of_nonneg (tt_nn _)]
    have := tt_nn z
    have := tt_le z
    gcongr
  have h3 := (abs_le.1 h2).1
  nlinarith

lemma hp_cd {r l : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : 8 * r ^ 3 ≤ 3 * a) : ContDiff ℝ ∞ (hp a r l) := by
  unfold hp
  refine ContDiff.div (contDiff_const.mul th_cd) ?_ ?_
  · exact contDiff_const.add ((tt_cd.mul ((contDiff_const.mul contDiff_id).pow 3)).div_const 6)
  · intro z
    have := hp_den hr hra z
    linarith

lemma hp_abs {r l : ℝ} (ha : 0 < a) (hr : 0 < r) (hl : 0 < l) (hra : 8 * r ^ 3 ≤ 3 * a) (z : ℝ) :
    |hp a r l z| ≤ 2 * l / a * th z := by
  have h1 := hp_den hr hra z
  have h2 := th_nn z
  unfold hp
  rw [abs_of_nonneg (div_nonneg (by positivity) (by linarith)), div_le_iff₀ (by linarith)]
  calc l * th z = 2 * l / a * th z * (a / 2) := by field_simp
    _ ≤ _ := by gcongr

lemma corr_abs {Rf : ℝ → ℝ} (hR : ∀ v, |Rf v| ≤ 1) {r l : ℝ} (ha : 0 < a) (hr : 0 < r) (hl : 0 < l)
    (hra : 8 * r ^ 3 ≤ 3 * a) (N : ℕ) (p : P) : |Sf ξ L (hp a r l) Rf r l N p| ≤ 2 * l / a := by
  refine (Sf_abs _ _ r l N p).trans ?_
  calc ∑ c ∈ Finset.Icc (-(N:ℤ)) N, |hp a r l (ξ p / r - c)| * |Rf (L (r * c) p / l)|
      ≤ ∑ c ∈ Finset.Icc (-(N:ℤ)) N, 2 * l / a * th (ξ p / r - c) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have h1 := hp_abs ha hr hl hra (ξ p / r - c)
        calc _ ≤ |hp a r l (ξ p / r - c)| * 1 := by gcongr; exact hR _
          _ ≤ _ := by rw [mul_one]; exact h1
    _ = 2 * l / a * ∑ c ∈ Finset.Icc (-(N:ℤ)) N, th (ξ p / r - c) := by rw [Finset.mul_sum]
    _ ≤ 2 * l / a * 1 := by gcongr; exact cell_le N _
    _ = _ := mul_one _

lemma corr_D (h : Fr ξ L i H a) {Pf Rf : ℝ → ℝ} (hRc : ContDiff ℝ ∞ Rf)
    (hRd : ∀ v, deriv Rf v = Pf v - 1) {r l : ℝ} (ha : 0 < a) (hr : 0 < r) (hl : 0 < l)
    (hra : 8 * r ^ 3 ≤ 3 * a) (N : ℕ) {p : P} (hH : H (p 0) = 0) (hN : |ξ p / r| ≤ N) :
    D 3 (Sf ξ L (hp a r l) Rf r l N) p = Sf ξ L th Pf r l N p - 1 := by
  rw [Sf_D 3 (hp_cd ha hr hra) hRc, ← cell_one hN]
  unfold Sf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h.zx3, h.zl3, hH, hRd]
  have h6 : ξ p - r * c = r * (ξ p / r - c) := by field_simp
  rw [h6]
  set z := ξ p / r - c
  have h7 : hp a r l z * (((r * z) ^ 3 / 6 + (0 + a)) / l) = th z := by
    unfold hp
    by_cases hz : th z = 0
    · rw [hz]; simp
    · have h8 := hp_den hr hra z
      rw [tt_one hz, one_mul] at h8 ⊢
      have h9 : a + (r * z) ^ 3 / 6 ≠ 0 := by linarith
      rw [zero_add, add_comm ((r * z) ^ 3 / 6) a]
      rw [show l * th z / (a + (r * z) ^ 3 / 6) * ((a + (r * z) ^ 3 / 6) / l)
        = th z * (l / l) * ((a + (r * z) ^ 3 / 6) / (a + (r * z) ^ 3 / 6)) by ring,
        div_self h9, div_self hl.ne']
      ring
  calc _ = hp a r l z * (((r * z) ^ 3 / 6 + (0 + a)) / l) * (Pf (L (r * c) p / l) - 1) := by ring
    _ = _ := by rw [h7]; ring

/-- inserting the density -/
lemma stepB (h : Fr ξ L i H a) {Pf Rf : ℝ → ℝ} (hPc : ContDiff ℝ ∞ Pf) (hRc : ContDiff ℝ ∞ Rf)
    (hRd : ∀ v, deriv Rf v = Pf v - 1) (hR1 : ∀ v, |Rf v| ≤ 1) {r l : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hl : 0 < l) (hra : 8 * r ^ 3 ≤ 3 * a) {N : ℕ} {R : ℝ} (hN : R / r ≤ N)
    (hH : ∀ w, 0 ≤ w → H w = 0) {Λ : ℝ} (hΛ : ∀ x, |deriv s x| ≤ Λ) {μ : ℝ} (hμ : 0 < μ)
    {G : P → ℝ} (hG : ContDiff ℝ 1 G) {M : ℝ} (hM : 0 ≤ M) (hG1 : ∀ p ∈ Bl R, |G p| ≤ M)
    (hG2 : ∀ p ∈ Bl R, |D 3 G p| ≤ M) {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ Bl R) :
    |(∫ p, ψ p * (kap (μ ^ 2) p * (G p * Sf ξ L th Pf r l N p)))
      - ∫ p, ψ p * (kap (μ ^ 2) p * G p)|
      ≤ √(N2 ψ) * (2 * (M * (2 * l / a) * (Λ * √(Vv (R + 1)) / μ))) := by
  have hc := cs_of hs
  have hl2 : 0 < μ ^ 2 := by positivity
  set hh := Sf ξ L (hp a r l) Rf r l N with hhd
  have hhc : ContDiff ℝ 1 hh := (Sf_cd (hp_cd ha hr hra) hRc r l N).of_le (by simp)
  have rc : Continuous (Sf ξ L th Pf r l N) := (Sf_cd th_cd hPc r l N).continuous
  have c1 := hψ.continuous
  have c2 := (kap_cd (μ ^ 2)).continuous
  have c3 := hG.continuous
  have c4 := hhc.continuous
  have c5 := D_cont 3 hG
  have e1 : (∫ p, ψ p * (kap (μ ^ 2) p * (G p * Sf ξ L th Pf r l N p)))
      - ∫ p, ψ p * (kap (μ ^ 2) p * G p) = ∫ p, ψ p * (kap (μ ^ 2) p * G p * D 3 hh p) := by
    have i1 : Integrable (fun p => ψ p * (kap (μ ^ 2) p * (G p * Sf ξ L th Pf r l N p))) :=
      icc c1 hc (c2.mul (c3.mul rc))
    have i2 : Integrable (fun p => ψ p * (kap (μ ^ 2) p * G p)) := icc c1 hc (c2.mul c3)
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    by_cases h1 : ψ p = 0
    · rw [h1]; ring
    by_cases h2 : kap (μ ^ 2) p = 0
    · rw [h2]; ring
    have h3 : p ∈ Bl R := hs (subset_tsupport _ h1)
    have h4 := kap_ne hl2 h2
    have h5 : |ξ p / r| ≤ N := by
      rw [abs_div, abs_of_pos hr]
      refine le_trans ?_ hN
      gcongr
      exact (h.xn p).trans (mem_closedBall_zero_iff.1 h3)
    rw [hhd, corr_D h hRc hRd ha hr hl hra N (hH _ h4.1.le) h5]
    ring
  rw [e1, ibp3 hψ hc hG hhc, abs_neg]
  have hK : 0 ≤ M * (2 * l / a) := by positivity
  have dom : ∀ g : P → ℝ, (∀ p ∈ Bl R, |g p| ≤ M) → ∀ p ∈ Bl R,
      |kap (μ ^ 2) p * g p * hh p| ≤ M * (2 * l / a) * |kap (μ ^ 2) p| := by
    intro g hg p hp
    rw [abs_mul, abs_mul]
    have h1 := hg p hp
    have h2 := corr_abs (ξ := ξ) (L := L) hR1 ha hr hl hra N p
    calc |kap (μ ^ 2) p| * |g p| * |hh p| ≤ |kap (μ ^ 2) p| * M * (2 * l / a) := by gcongr
      _ = _ := by ring
  have b1 := pair hΛ (R := R) hμ (f := D 3 ψ) (g := fun p => kap (μ ^ 2) p * G p * hh p) hK
    (D_cont 3 hψ) ((c2.mul c3).mul c4) (fun p hp => D_supp 3 (fun h => hp (hs h))) (dom G hG1)
    (setD_le_N2 _ _ 3 (by simpa only [← sq] using icc (D_cont 3 hψ) (D_cs 3 hc) (D_cont 3 hψ)))
  have b2 := pair hΛ (R := R) hμ (f := ψ) (g := fun p => kap (μ ^ 2) p * D 3 G p * hh p) hK
    c1 ((c2.mul c5).mul c4) (fun p hp => image_eq_zero_of_notMem_tsupport (fun h => hp (hs h)))
    (dom _ hG2) (set_le_N2 _ _ (by simpa only [← sq] using icc c1 hc c1))
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  ring

/-- energy of the density -/
lemma rho_L2 (h : Fr ξ L i H a) {Pf : ℝ → ℝ} (hPc : ContDiff ℝ ∞ Pf) (hPp : Function.Periodic Pf 1)
    (hP0 : ∀ v, 0 ≤ Pf v) {r l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (N : ℕ) {R M q : ℝ} {G : P → ℝ}
    (hG : Continuous G) (hG1 : ∀ p ∈ Bl R, |G p| ≤ M) (hq : ∫ v in (0:ℝ)..1, Pf v ^ 2 ≤ q) :
    ∫ p in Bl R, (G p * Sf ξ L th Pf r l N p) ^ 2 ≤ M ^ 2 * (98 * Vv (R + 1) * q) := by
  have tz : ∀ z, 3 ≤ |z| → th z = 0 := fun z hz => by
    by_contra hc; linarith [th_supp hc]
  have rc : Continuous (Sf ξ L th Pf r l N) := (Sf_cd th_cd hPc r l N).continuous
  have hV := Vv_nn (R + 1)
  have I0 : ∫ p in Bl R, Sf ξ L th Pf r l N p ^ 2 ≤ 98 * Vv (R + 1) * q := by
    have := wsum th_cd.continuous th_nn zero_le_one th_le tz hPc.continuous hPp
      (Finset.Icc (-(N:ℤ)) N) ξ (fun c => L (r * c)) i h.xi (fun c => h.li _) r hl hl1 R
    rw [one_pow, mul_one] at this
    refine le_trans (le_of_eq ?_) (this.trans (by gcongr))
    congr 1; funext p; congr 1
    unfold Sf
    exact Finset.sum_congr rfl fun c _ => by rw [abs_of_nonneg (hP0 _)]
  calc ∫ p in Bl R, (G p * Sf ξ L th Pf r l N p) ^ 2
      ≤ ∫ p in Bl R, M ^ 2 * Sf ξ L th Pf r l N p ^ 2 := by
        apply setIntegral_mono_on
        · exact ((hG.mul rc).pow 2).continuousOn.integrableOn_compact (Bl_c R)
        · exact (continuous_const.mul (rc.pow 2)).continuousOn.integrableOn_compact (Bl_c R)
        · exact (Bl_c R).measurableSet
        · intro p hp
          rw [mul_pow, ← sq_abs (G p)]
          have := hG1 p hp
          gcongr
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left I0 (sq_nonneg _)

end CE

end PartI

section PartJ

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CE

lemma small (C : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ z in 𝓝[>] (0:ℝ), C * z ≤ b := by
  have h : Tendsto (fun z : ℝ => C * z) (𝓝[>] 0) (𝓝 (C * 0)) :=
    ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hb)).mono fun z hz => hz.le

lemma stage {ξ : P →L[ℝ] ℝ} {L : ℝ → P →L[ℝ] ℝ} {i : Fin 10} {H : ℝ → ℝ} {a : ℝ}
    (h : Fr ξ L i H a) (ha : 0 < a) (hH : ∀ w, 0 ≤ w → H w = 0) {χ : ℝ → ℝ} {Cχ : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ w, 0 ≤ χ w) (hχ1 : ∀ w, χ w ≤ 1) (hχd : ∀ w, |deriv χ w| ≤ Cχ)
    (hχH : ∀ w, χ w ≠ 0 → H =ᶠ[𝓝 w] fun _ => -a)
    {U G : P → ℝ} (hU : ContDiff ℝ ∞ U) (hUs : tsupport U ⊆ Bl 2) (hG : ContDiff ℝ ∞ G)
    {lam0 δ : ℝ} (hlam0 : 0 < lam0) (hδ : 0 < δ) :
    ∃ T rho : P → ℝ, ∃ lam : ℝ, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ rho ∧ (∀ p, 0 ≤ T p) ∧
      (∀ p (τ : ℝ), T (p - τ • e 0) = T p) ∧ (∀ p (τ : ℝ), rho (p - τ • e 0) = rho p) ∧
      (∀ p, rho p ≠ 0 → 2 ≤ T p) ∧
      N2 (fun p => U p * s (1 - χ (p 0) * T p) - U p) ≤ δ ^ 2 ∧
      0 < lam ∧ lam ≤ lam0 ∧ lam ≤ δ ∧ lam * ∫ p in Bl 3, (G p * rho p) ^ 2 ≤ δ ^ 2 ∧
      ∀ ψ : P → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Bl 2 →
        |(∫ p, ψ p * (kap lam p * (G p * rho p))) - ∫ p, ψ p * (kap lam p * G p)| ≤ √(N2 ψ) * δ := by
  obtain ⟨K, hK, prof⟩ := profiles
  obtain ⟨Λ, hΛ1, hΛ⟩ := ds_bound
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by simp)
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  have hUc := cs_of hUs
  obtain ⟨m0, hm0⟩ := hUc.exists_bound_of_continuous hU.continuous
  choose md hmd using fun j => (D_cs j hUc).exists_bound_of_continuous (D_cont j hU1)
  obtain ⟨g0, hg0⟩ := (Bl_c 3).exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨g1, hg1⟩ := (Bl_c 3).exists_bound_of_continuousOn (D_cont 3 hG1).continuousOn
  set M : ℝ := |m0| + (∑ j, |md j|) + |g0| + |g1| with hMd
  have s0 : 0 ≤ ∑ j, |md j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ M := by positivity
  have bU : ∀ p, |U p| ≤ M := fun p => by
    have := hm0 p; rw [Real.norm_eq_abs] at this
    linarith [le_abs_self m0, abs_nonneg g0, abs_nonneg g1]
  have bUD : ∀ j p, |D j U p| ≤ M := fun j p => by
    have h1 := hmd j p; rw [Real.norm_eq_abs] at h1
    have h2 := Finset.single_le_sum (f := fun j => |md j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith [le_abs_self (md j), abs_nonneg g0, abs_nonneg g1, abs_nonneg m0]
  have bG : ∀ p ∈ Bl 3, |G p| ≤ M := fun p hp => by
    have := hg0 p hp; rw [Real.norm_eq_abs] at this
    linarith [le_abs_self g0, abs_nonneg m0, abs_nonneg g1]
  have bGD : ∀ p ∈ Bl 3, |D 3 G p| ≤ M := fun p hp => by
    have := hg1 p hp; rw [Real.norm_eq_abs] at this
    linarith [le_abs_self g1, abs_nonneg m0, abs_nonneg g0]
  have h23 : Bl 2 ⊆ Bl 3 := Metric.closedBall_subset_closedBall (by norm_num)
  have hC : 0 ≤ Cχ := (abs_nonneg _).trans (hχd 0)
  have hV3 := Vv_nn (2 + 1)
  have hV4 := Vv_nn (3 + 1)
  set C1 : ℝ := 5 * (3 * (M * Λ) ^ 2 * (98 * Vv (2 + 1) * K *
    ((2 * (1 + Cχ)) ^ 2 + 4 * Λ ^ 2 + 64 / 9))) with hC1
  set C2 : ℝ := 4 * M * Λ * √(Vv (2 + 1)) / a with hC2
  set C3 : ℝ := M ^ 2 * (98 * Vv (3 + 1) * K) with hC3
  have hC10 : 0 ≤ C1 := by positivity
  have hC30 : 0 ≤ C3 := by positivity
  have hδ2 : 0 < δ ^ 2 := by positivity
  have ev0 : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := eventually_mem_nhdsWithin
  have ev := ev0.and ((small 1 (b := 1 / 4) (by norm_num)).and
    ((small 1 hlam0).and ((small 1 hδ).and ((small 8 (b := 3 * a) (by positivity)).and
    ((small C1 hδ2).and ((small C2 hδ).and (small C3 hδ2)))))))
  obtain ⟨z, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩ := ev.exists
  rw [one_mul] at hz1 hz2 hz3
  have hzle : z ≤ 1 := by linarith
  have pz : ∀ n : ℕ, 1 ≤ n → z ^ n ≤ z := fun n hn => by
    calc z ^ n ≤ z ^ 1 := pow_le_pow_of_le_one hz0.le hzle hn
      _ = z := pow_one z
  have hr : 0 < z ^ 8 := by positivity
  have hl : 0 < z ^ 12 := by positivity
  have hε : 0 < z ^ 20 := by positivity
  have hμ : 0 < z ^ 11 := by positivity
  have hl1 : z ^ 12 ≤ 1 := (pz 12 (by norm_num)).trans hzle
  obtain ⟨Pf, Qf, Rf, hPc, hQc, hRc, hRd, hPp, hQp, hP0, hQ0, hQ1, hPQ, hR1, hP2, hQ2, hQ3⟩ :=
    prof (z ^ 20) hε ((pz 20 (by norm_num)).trans hz1)
  set N : ℕ := ⌈2 / z ^ 8⌉₊ with hN
  have hN2 : 2 / z ^ 8 ≤ (N : ℝ) := Nat.le_ceil _
  have hra : 8 * (z ^ 8) ^ 3 ≤ 3 * a := by
    rw [← pow_mul]
    have := pz (8 * 3) (by norm_num)
    linarith
  have hlam : (z ^ 11) ^ 2 ≤ z := by rw [← pow_mul]; exact pz _ (by norm_num)
  refine ⟨fun p => 2 * Sf ξ L tt Qf (z ^ 8) (z ^ 12) N p, Sf ξ L th Pf (z ^ 8) (z ^ 12) N, (z ^ 11) ^ 2,
    contDiff_const.mul (Sf_cd tt_cd hQc _ _ _), Sf_cd th_cd hPc _ _ _, ?_, ?_, ?_, ?_, ?_,
    by positivity, hlam.trans hz2, hlam.trans hz3, ?_, ?_⟩
  · intro p
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun c _ => mul_nonneg (tt_nn _) (hQ0 _))
  · intro p τ
    simp only [Sf_inv h]
  · intro p τ
    exact Sf_inv h _ _ _ _ _ _ _
  · intro p hp
    obtain ⟨c, hc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    have h3 : (1:ℝ) ≤ Sf ξ L tt Qf (z ^ 8) (z ^ 12) N p := by
      have := Finset.single_le_sum (f := fun c : ℤ => tt (ξ p / z ^ 8 - c) * Qf (L (z ^ 8 * c) p / z ^ 12))
        (fun c _ => mul_nonneg (tt_nn _) (hQ0 _)) hc
      simp only [tt_one h1, hPQ _ h2, mul_one] at this
      exact this
    simp only
    linarith
  · refine (E1 h hQc hQp hQ0 hr hl hl1 N hU hUs bU bUD hΛ1 hΛ hχ hχ0 hχ1 hχd hχH hQ2 hQ3).trans ?_
    have hz4' : z ^ 4 ≤ z := pz 4 (by norm_num)
    have h20 : z ^ 20 ≤ z ^ 4 := pow_le_pow_of_le_one hz0.le hzle (by norm_num)
    have t2 : (2 / z ^ 8) ^ 2 * (98 * Λ ^ 2 * Vv (2 + 1) * (K * z ^ 20))
        = 98 * Vv (2 + 1) * K * (4 * Λ ^ 2) * z ^ 4 := by
      field_simp; ring
    have t3 : (8 * (z ^ 8) ^ 3 / (3 * z ^ 12)) ^ 2 * (98 * Vv (2 + 1) * (K / z ^ 20))
        = 98 * Vv (2 + 1) * K * (64 / 9) * z ^ 4 := by
      field_simp; ring
    have t1 : (2 * (1 + Cχ)) ^ 2 * (98 * Vv (2 + 1) * (K * z ^ 20))
        ≤ 98 * Vv (2 + 1) * K * (2 * (1 + Cχ)) ^ 2 * z ^ 4 := by
      calc _ = 98 * Vv (2 + 1) * K * (2 * (1 + Cχ)) ^ 2 * z ^ 20 := by ring
        _ ≤ _ := by gcongr
    rw [t2, t3]
    refine le_trans ?_ hz5
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hz4' hC10)
    calc _ ≤ 5 * (3 * (M * Λ) ^ 2 * (98 * Vv (2 + 1) * K * (2 * (1 + Cχ)) ^ 2 * z ^ 4
          + 98 * Vv (2 + 1) * K * (4 * Λ ^ 2) * z ^ 4 + 98 * Vv (2 + 1) * K * (64 / 9) * z ^ 4)) := by
          gcongr
      _ = C1 * z ^ 4 := by rw [hC1]; ring
  · have h1 := rho_L2 h hPc hPp hP0 (r := z ^ 8) hl hl1 N (R := 3) hG.continuous bG hP2
    calc (z ^ 11) ^ 2 * ∫ p in Bl 3, (G p * Sf ξ L th Pf (z ^ 8) (z ^ 12) N p) ^ 2
        ≤ (z ^ 11) ^ 2 * (M ^ 2 * (98 * Vv (3 + 1) * (K / z ^ 20))) := by gcongr
      _ = C3 * z ^ 2 := by rw [hC3]; field_simp
      _ ≤ C3 * z := by gcongr; exact pz 2 (by norm_num)
      _ ≤ δ ^ 2 := hz7
  · intro ψ hψ hs
    refine (stepB h hPc hRc hRd hR1 ha hr hl hra hN2 hH hΛ hμ hG1 hM (fun p hp => bG p (h23 hp))
      (fun p hp => bGD p (h23 hp)) hψ hs).trans ?_
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hz6) (Real.sqrt_nonneg _)
    rw [hC2]; field_simp; ring

/-! plateaus -/

noncomputable def ch (j : ℕ) (w : ℝ) : ℝ := s (10 * (-w * 2 ^ j) - 9) * s (6 - 5 / 2 * (-w * 2 ^ j))

lemma ch_cd (j : ℕ) : ContDiff ℝ ∞ (ch j) := by
  unfold ch
  exact (s_cd.comp (by fun_prop)).mul (s_cd.comp (by fun_prop))

lemma ch_nn (j : ℕ) (w : ℝ) : 0 ≤ ch j w := mul_nonneg (s_nn _) (s_nn _)
lemma ch_le (j : ℕ) (w : ℝ) : ch j w ≤ 1 := mul_le_one₀ (s_le _) (s_nn _) (s_le _)

lemma ch_supp {j : ℕ} {w : ℝ} (h : ch j w ≠ 0) : 9 / 10 < -w * 2 ^ j ∧ -w * 2 ^ j < 12 / 5 := by
  constructor
  · by_contra hc
    exact h (by unfold ch; rw [s_zero (by linarith), zero_mul])
  · by_contra hc
    exact h (by unfold ch; rw [s_zero (by linarith : 6 - 5 / 2 * (-w * 2 ^ j) ≤ 0), mul_zero])

lemma ch_one {j : ℕ} {w : ℝ} (h1 : 1 ≤ -w * 2 ^ j) (h2 : -w * 2 ^ j ≤ 2) : ch j w = 1 := by
  unfold ch
  rw [s_one (by linarith), s_one (by linarith), mul_one]

lemma ch_zero {j : ℕ} {w : ℝ} (h : 0 ≤ w) : ch j w = 0 := by
  by_contra hc
  have h1 := (ch_supp hc).1
  have : 0 ≤ w * 2 ^ j := by positivity
  linarith

lemma ch_deriv (j : ℕ) : ∃ C, ∀ w, |deriv (ch j) w| ≤ C := by
  have hc : HasCompactSupport (ch j) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := -(12/5) / 2 ^ j) (b := 0))
    intro w hw
    by_contra hne
    have h1 := ch_supp hne
    have p : (0:ℝ) < 2 ^ j := by positivity
    apply hw
    constructor
    · rw [div_le_iff₀ p]; linarith
    · by_contra hh
      push Not at hh
      have : 0 < w * 2 ^ j := by positivity
      linarith
  exact hc.deriv.exists_bound_of_continuous (cd_deriv (ch_cd j)).continuous

lemma side (j : ℕ) : ∃ (ξ : P →L[ℝ] ℝ) (L : ℝ → P →L[ℝ] ℝ) (i : Fin 10) (H : ℝ → ℝ) (a : ℝ),
    Fr ξ L i H a ∧ 0 < a ∧ (∀ w, 0 ≤ w → H w = 0) ∧ ∀ w, ch j w ≠ 0 → H =ᶠ[𝓝 w] fun _ => -a := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · refine ⟨_, _, _, _, _, fr0 (ai i), ai_pos i, fun w hw => stair_zero hw, fun w hw => ?_⟩
    have p : (0:ℝ) < 4 ^ i := by positivity
    have h1 := ch_supp hw
    rw [pow_mul, show (2:ℝ) ^ 2 = 4 by norm_num] at h1
    have a1 : -(12 / 5) / 4 ^ i < w := by rw [div_lt_iff₀ p]; linarith
    have a2 : w < -(9 / 10) / 4 ^ i := by rw [lt_div_iff₀ p]; linarith
    filter_upwards [Ioo_mem_nhds a1 a2] with v hv using stair_const i hv.1 hv.2
  · refine ⟨_, _, _, _, _, fr1 (ai i), ai_pos i, fun w hw => stair_zero (by linarith), fun w hw => ?_⟩
    have p : (0:ℝ) < 4 ^ i := by positivity
    have h1 := ch_supp hw
    rw [pow_succ, pow_mul, show (2:ℝ) ^ 2 = 4 by norm_num] at h1
    have a1 : -(12 / 5) / 4 ^ i / 2 < w := by
      rw [div_div, div_lt_iff₀ (by positivity)]; linarith
    have a2 : w < -(9 / 10) / 4 ^ i / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]; linarith
    filter_upwards [Ioo_mem_nhds a1 a2] with v hv
    exact stair_const i (by linarith [hv.1]) (by linarith [hv.2])

/-- one stage for the plateau number j -/
lemma stage' (j : ℕ) (x : (P → ℝ) × (P → ℝ) × ℝ) (hx : ContDiff ℝ ∞ x.1 ∧ tsupport x.1 ⊆ Bl 2 ∧
      ContDiff ℝ ∞ x.2.1 ∧ 0 < x.2.2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T rho : P → ℝ, ∃ lam : ℝ, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ rho ∧ (∀ p, 0 ≤ T p) ∧
      (∀ p (τ : ℝ), T (p - τ • e 0) = T p) ∧ (∀ p (τ : ℝ), rho (p - τ • e 0) = rho p) ∧
      (∀ p, rho p ≠ 0 → 2 ≤ T p) ∧
      N2 (fun p => x.1 p * s (1 - ch j (p 0) * T p) - x.1 p) ≤ δ ^ 2 ∧
      0 < lam ∧ lam ≤ x.2.2 ∧ lam ≤ δ ∧ lam * ∫ p in Bl 3, (x.2.1 p * rho p) ^ 2 ≤ δ ^ 2 ∧
      ∀ ψ : P → ℝ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Bl 2 →
        |(∫ p, ψ p * (kap lam p * (x.2.1 p * rho p))) - ∫ p, ψ p * (kap lam p * x.2.1 p)|
          ≤ √(N2 ψ) * δ := by
  obtain ⟨ξ, L, i, H, a, h, ha, hH, hp⟩ := side j
  obtain ⟨C, hC⟩ := ch_deriv j
  exact stage h ha hH (ch_cd j) (ch_nn j) (ch_le j) hC hp hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hδ

end CE

end PartJ

section PartK

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace CE

noncomputable def pn (p : P) : ℝ := ‖p‖ ^ 2 - p 0 ^ 2
noncomputable def U0 (p : P) : ℝ := s (2 - ‖p‖ ^ 2)
noncomputable def G0 (p : P) : ℝ := s (2 - pn p)

lemma inner_e (p : P) (i : Fin 10) : ⟪p, e i⟫ = p i := by
  simp [e, EuclideanSpace.inner_single_right]

lemma nsq_sub (p : P) (τ : ℝ) : ‖p - τ • e 0‖ ^ 2 = ‖p‖ ^ 2 - 2 * τ * p 0 + τ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, inner_e, norm_smul, norm_e, Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma c0_sub (p : P) (τ : ℝ) : (p - τ • e 0) 0 = p 0 - τ := by simp [e]

lemma pn_inv (p : P) (τ : ℝ) : pn (p - τ • e 0) = pn p := by
  unfold pn; rw [nsq_sub, c0_sub]; ring

lemma pn_nn (p : P) : 0 ≤ pn p := by
  unfold pn
  have h := pr_le 0 p
  have h2 : p 0 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

lemma pn_cd : ContDiff ℝ ∞ pn := (contDiff_norm_sq ℝ).sub ((cd_coord 0).pow 2)
lemma U0_cd : ContDiff ℝ ∞ U0 := s_cd.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
lemma G0_cd : ContDiff ℝ ∞ G0 := s_cd.comp (contDiff_const.sub pn_cd)
lemma U0_nn (p : P) : 0 ≤ U0 p := s_nn _
lemma G0_nn (p : P) : 0 ≤ G0 p := s_nn _
lemma G0_inv (p : P) (τ : ℝ) : G0 (p - τ • e 0) = G0 p := by unfold G0; rw [pn_inv]

lemma U0_ne {p : P} (h : U0 p ≠ 0) : ‖p‖ ^ 2 < 2 := by
  by_contra hc
  exact h (s_zero (by linarith))

lemma U0_supp : tsupport U0 ⊆ Bl 2 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro p hp
  have := U0_ne hp
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg p]

lemma Z0_pos {p : P} (hp : 0 < p 0) : Z 0 p = e 0 := by
  have h1 : deriv stair (p 0) = 0 := by
    have : stair =ᶠ[𝓝 (p 0)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hp] with w hw using stair_zero hw.le
    rw [this.deriv_eq]; simp
  have h2 : deriv Bs (p 0) = 0 := by
    have : Bs =ᶠ[𝓝 (p 0)] fun _ => 0 := by
      filter_upwards [lt_mem_nhds hp] with w hw
      exact stair_zero (by linarith)
    rw [this.deriv_eq]; simp
  ext i
  fin_cases i <;> simp [X, e, h1, h2]

lemma D0U0 {p : P} (hp : 0 < p 0) : D 0 U0 p ≤ 0 := by
  have h1 : D 0 U0 p = deriv s (2 - ‖p‖ ^ 2) * (-(2 * p 0)) := by
    unfold D
    rw [Z0_pos hp]
    refine fderiv_line (U0_cd.differentiable (by simp) p) ?_
    have h2 : (fun s' : ℝ => U0 (p + s' • e 0)) = fun s' => s (2 - (‖p‖ ^ 2 + 2 * s' * p 0 + s' ^ 2)) := by
      funext s'
      unfold U0
      have := nsq_sub p (-s')
      rw [neg_smul, sub_neg_eq_add] at this
      rw [this]; congr 1; ring
    rw [h2]
    have h3 : HasDerivAt (fun s' : ℝ => 2 - (‖p‖ ^ 2 + 2 * s' * p 0 + s' ^ 2)) (-(2 * p 0)) 0 := by
      have a1 := ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (p 0)).const_add (‖p‖ ^ 2)).add
        ((hasDerivAt_id (0:ℝ)).pow 2)
      refine (a1.const_sub 2).congr_deriv ?_
      simp
    have h4 := (s_diff (2 - (‖p‖ ^ 2 + 2 * (0:ℝ) * p 0 + (0:ℝ) ^ 2))).hasDerivAt.comp (0:ℝ) h3
    refine h4.congr_deriv ?_
    simp
  rw [h1]
  have := ds_nn (2 - ‖p‖ ^ 2)
  nlinarith

/-- the trace functional -/
noncomputable def La (lam : ℝ) (G ψ : P → ℝ) : ℝ := ∫ p, ψ p * (kap lam p * G p)

lemma La_int {lam : ℝ} {G ψ : P → ℝ} (hG : ContDiff ℝ ∞ G) (hψ : Continuous ψ)
    (hs : tsupport ψ ⊆ Bl 2) : Integrable (fun p => ψ p * (kap lam p * G p)) :=
  icc hψ (cs_of hs) ((kap_cd lam).continuous.mul hG.continuous)

lemma La_mono {lam : ℝ} (hl : 0 < lam) (hl1 : lam ≤ 1) : La 1 G0 U0 ≤ La lam G0 U0 := by
  have hc := cs_of U0_supp
  have hU : ContDiff ℝ 1 U0 := U0_cd.of_le (by simp)
  have hG : ContDiff ℝ 1 G0 := G0_cd.of_le (by simp)
  unfold La
  rw [ibp0 hU hc hG G0_inv hl, ibp0 hU hc hG G0_inv one_pos]
  apply neg_le_neg
  have c := fun lam => icc (D_cont 0 hU) (D_cs 0 hc) ((sig_cd lam).continuous.mul G0_cd.continuous)
  refine integral_mono (c lam) (c 1) fun p => ?_
  simp only [Pi.mul_apply]
  by_cases hp : 0 < p 0
  · refine mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right ?_ (G0_nn p)) (D0U0 hp)
    apply s_mono
    rw [div_one, le_div_iff₀ hl]
    nlinarith
  · have : ∀ l : ℝ, 0 < l → sig l p = 0 := fun l hl =>
      s_zero (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hp) hl.le)
    rw [this _ hl, this _ one_pos]

lemma La_pos : 0 < La 1 G0 U0 := by
  obtain ⟨x, hx, hd⟩ : ∃ x ∈ Ioo (0:ℝ) 1, deriv s x = (s 1 - s 0) / (1 - 0) :=
    exists_deriv_eq_slope s one_pos s_diff.continuous.continuousOn s_diff.differentiableOn
  rw [s_one le_rfl, s_zero le_rfl] at hd
  norm_num at hd
  have hc : Continuous (fun p => U0 p * (kap 1 p * G0 p)) :=
    U0_cd.continuous.mul ((kap_cd 1).continuous.mul G0_cd.continuous)
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (cs_of U0_supp).mul_right
    (fun p => mul_nonneg (U0_nn _) (mul_nonneg (kap_nn one_pos _) (G0_nn _))) (x := x • e 0) ?_
  have n1 : ‖x • e 0‖ ^ 2 = x ^ 2 := by rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs, sq_abs]
  have n2 : (x • e 0 : P) 0 = x := by simp [e]
  have h1 : U0 (x • e 0) = 1 := by
    unfold U0; rw [n1]; exact s_one (by nlinarith [hx.1, hx.2])
  have h2 : G0 (x • e 0) = 1 := by
    unfold G0 pn; rw [n1, n2]; exact s_one (by linarith)
  have h3 : kap 1 (x • e 0) = 1 := by
    unfold kap; rw [n2, div_one, div_one, hd]
  rw [h1, h2, h3]; norm_num

lemma La_one {Λ : ℝ} (hΛ : ∀ x, |deriv s x| ≤ Λ) {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hs : tsupport ψ ⊆ Bl 2) : |La 1 G0 ψ| ≤ √(N2 ψ) * (Λ * √(Vv (2 + 1))) := by
  have hc := cs_of hs
  have := pair hΛ (R := 2) one_pos (f := ψ) (g := fun p => kap (1 ^ 2) p * G0 p) (K := 1) zero_le_one
    hψ.continuous ((kap_cd _).continuous.mul G0_cd.continuous)
    (fun p hp => image_eq_zero_of_notMem_tsupport (fun h => hp (hs h)))
    (fun p _ => by
      rw [abs_mul, one_mul, abs_of_nonneg (G0_nn p)]
      exact mul_le_of_le_one_right (abs_nonneg _) (s_le _))
    (set_le_N2 _ _ (by simpa only [← sq] using icc hψ.continuous hc hψ.continuous))
  rw [one_pow, one_mul, div_one] at this
  exact this

/-- the outcome of the iteration -/
structure Sq (η lam0 : ℝ) (U G T rho : ℕ → P → ℝ) (lam : ℕ → ℝ) : Prop where
  u0 : U 0 = U0
  g0 : G 0 = G0
  l0 : lam 0 = lam0
  ucd : ∀ j, ContDiff ℝ ∞ (U j)
  us : ∀ j, tsupport (U j) ⊆ Bl 2
  gcd : ∀ j, ContDiff ℝ ∞ (G j)
  lp : ∀ j, 0 < lam j
  un : ∀ j p, U (j + 1) p = U j p * s (1 - ch j (p 0) * T j p)
  gn : ∀ j p, G (j + 1) p = G j p * rho j p
  tcd : ∀ j, ContDiff ℝ ∞ (T j)
  tnn : ∀ j p, 0 ≤ T j p
  ti : ∀ j p (τ : ℝ), T j (p - τ • e 0) = T j p
  ri : ∀ j p (τ : ℝ), rho j (p - τ • e 0) = rho j p
  rt : ∀ j p, rho j p ≠ 0 → 2 ≤ T j p
  en : ∀ j, N2 (fun p => U (j + 1) p - U j p) ≤ (η * (1 / 2) ^ (j + 1)) ^ 2
  lm : ∀ j, lam (j + 1) ≤ lam j
  ls : ∀ j, lam (j + 1) ≤ η * (1 / 2) ^ (j + 1)
  lg : ∀ j, lam (j + 1) * ∫ p in Bl 3, G (j + 1) p ^ 2 ≤ (η * (1 / 2) ^ (j + 1)) ^ 2
  sb : ∀ j ψ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Bl 2 →
    |La (lam (j + 1)) (G (j + 1)) ψ - La (lam (j + 1)) (G j) ψ| ≤ √(N2 ψ) * (η * (1 / 2) ^ (j + 1))

abbrev St := {x : (P → ℝ) × (P → ℝ) × ℝ // ContDiff ℝ ∞ x.1 ∧ tsupport x.1 ⊆ Bl 2 ∧
      ContDiff ℝ ∞ x.2.1 ∧ 0 < x.2.2}

lemma exists_sq {η lam0 : ℝ} (hη : 0 < η) (hl : 0 < lam0) :
    ∃ U G T rho : ℕ → P → ℝ, ∃ lam : ℕ → ℝ, Sq η lam0 U G T rho lam := by
  have key : ∀ (j : ℕ) (x : St), _ := fun j x =>
    stage' j x.1 x.2 (δ := η * (1 / 2) ^ (j + 1)) (by positivity)
  choose T rho lam h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 using key
  have hsup : ∀ (j : ℕ) (x : St), tsupport (fun p => x.1.1 p * s (1 - ch j (p 0) * T j x p)) ⊆ Bl 2 := by
    intro j x
    refine (closure_mono ?_).trans x.2.2.1
    intro p hp hc
    exact hp (by simp only; rw [hc, zero_mul])
  let nx : ℕ → St → St := fun j x =>
    ⟨(fun p => x.1.1 p * s (1 - ch j (p 0) * T j x p), fun p => x.1.2.1 p * rho j x p, lam j x),
      x.2.1.mul (s_cd.comp (contDiff_const.sub (((ch_cd j).comp (cd_coord 0)).mul (h1 j x)))),
      hsup j x, x.2.2.2.1.mul (h2 j x), h8 j x⟩
  let q : ℕ → St := fun n => Nat.rec ⟨(U0, G0, lam0), U0_cd, U0_supp, G0_cd, hl⟩ nx n
  have hq : ∀ j, q (j + 1) = nx j (q j) := fun j => rfl
  refine ⟨fun j => (q j).1.1, fun j => (q j).1.2.1, fun j => T j (q j), fun j => rho j (q j),
    fun j => (q j).1.2.2, ?_⟩
  exact
  { u0 := rfl
    g0 := rfl
    l0 := rfl
    ucd := fun j => (q j).2.1
    us := fun j => (q j).2.2.1
    gcd := fun j => (q j).2.2.2.1
    lp := fun j => (q j).2.2.2.2
    un := fun j p => rfl
    gn := fun j p => rfl
    tcd := fun j => h1 j _
    tnn := fun j => h3 j _
    ti := fun j => h4 j _
    ri := fun j => h5 j _
    rt := fun j => h6 j _
    en := fun j => h7 j _
    lm := fun j => h9 j _
    ls := fun j => h10 j _
    lg := fun j => h11 j _
    sb := fun j => h12 j _ }

namespace Sq
variable {η lam0 : ℝ} {U G T rho : ℕ → P → ℝ} {lam : ℕ → ℝ}

lemma gi (h : Sq η lam0 U G T rho lam) (j : ℕ) (p : P) (τ : ℝ) : G j (p - τ • e 0) = G j p := by
  induction j with
  | zero => rw [h.g0, G0_inv]
  | succ n ih => rw [h.gn, h.gn, ih, h.ri]

lemma g_ne (h : Sq η lam0 U G T rho lam) (j : ℕ) (p : P) (hg : G j p ≠ 0) :
    pn p < 2 ∧ ∀ k < j, 2 ≤ T k p := by
  induction j with
  | zero =>
    rw [h.g0] at hg
    refine ⟨?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    by_contra hc
    exact hg (s_zero (by linarith))
  | succ n ih =>
    rw [h.gn] at hg
    have h1 := ih (left_ne_zero_of_mul hg)
    refine ⟨h1.1, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h2 | rfl
    · exact h1.2 k h2
    · exact h.rt _ p (right_ne_zero_of_mul hg)

lemma unn (h : Sq η lam0 U G T rho lam) (j : ℕ) (p : P) : 0 ≤ U j p := by
  induction j with
  | zero => rw [h.u0]; exact U0_nn p
  | succ n ih => rw [h.un]; exact mul_nonneg ih (s_nn _)

lemma upos (h : Sq η lam0 U G T rho lam) (j : ℕ) (p : P) (hp : 0 ≤ p 0) : U j p = U0 p := by
  induction j with
  | zero => rw [h.u0]
  | succ n ih => rw [h.un, ih, ch_zero hp, zero_mul, sub_zero, s_one le_rfl, mul_one]

lemma uz (h : Sq η lam0 U G T rho lam) (k : ℕ) (p : P) (hk : ch k (p 0) = 1) (hT : 1 ≤ T k p) (j : ℕ)
    (hj : k < j) : U j p = 0 := by
  induction j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    rw [h.un]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | rfl
    · rw [ih h2, zero_mul]
    · rw [hk, one_mul, s_zero (by linarith), mul_zero]

lemma uz0 (h : Sq η lam0 U G T rho lam) (p : P) (hp : U0 p = 0) (j : ℕ) : U j p = 0 := by
  induction j with
  | zero => rw [h.u0, hp]
  | succ n ih => rw [h.un, ih, zero_mul]

lemma laU (h : Sq η lam0 U G T rho lam) (i j : ℕ) : La (lam j) (G j) (U i) = La (lam j) (G j) U0 := by
  unfold La
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  by_cases hk : kap (lam j) p = 0
  · rw [hk]; ring
  · rw [h.upos i p (kap_ne (h.lp j) hk).1.le]

lemma lg' (h : Sq η lam0 U G T rho lam) (h0 : lam0 * ∫ p in Bl 3, G0 p ^ 2 ≤ η ^ 2) (j : ℕ) :
    lam j * ∫ p in Bl 3, G j p ^ 2 ≤ (η * (1 / 2) ^ j) ^ 2 := by
  cases j with
  | zero => rw [h.l0, h.g0]; simpa using h0
  | succ n => exact h.lg n

lemma la_step (h : Sq η lam0 U G T rho lam) (hη : 0 < η)
    (h0 : lam0 * ∫ p in Bl 3, G0 p ^ 2 ≤ η ^ 2) (j : ℕ) {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hs : tsupport ψ ⊆ Bl 2) :
    |La (lam (j + 1)) (G (j + 1)) ψ - La (lam j) (G j) ψ| ≤ √(N2 ψ) * (2 * η * (1 / 2) ^ j) := by
  have h1 := h.sb j ψ hψ hs
  have h2 := stepA hψ hs ((h.gcd j).of_le (by simp)) (h.gi j) (h.lp (j + 1)) (h.lm j)
  have h3 : √(lam j * ∫ p in Bl (2 + 1), G j p ^ 2) ≤ η * (1 / 2) ^ j := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have := h.lg' h0 j
    norm_num at this ⊢
    exact this
  have h4 : |La (lam (j + 1)) (G j) ψ - La (lam j) (G j) ψ| ≤ √(N2 ψ) * (η * (1 / 2) ^ j) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
  have h5 := abs_sub_le (La (lam (j + 1)) (G (j + 1)) ψ) (La (lam (j + 1)) (G j) ψ) (La (lam j) (G j) ψ)
  have h6 : (0:ℝ) ≤ √(N2 ψ) * (η * (1 / 2) ^ j) := by positivity
  rw [pow_succ] at h1
  linarith

lemma la_all (h : Sq η lam0 U G T rho lam) (hη : 0 < η)
    (h0 : lam0 * ∫ p in Bl 3, G0 p ^ 2 ≤ η ^ 2) (j : ℕ) {ψ : P → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hs : tsupport ψ ⊆ Bl 2) :
    |La (lam j) (G j) ψ - La lam0 G0 ψ| ≤ √(N2 ψ) * (4 * η * (1 - (1 / 2) ^ j)) := by
  induction j with
  | zero => rw [h.l0, h.g0]; simp
  | succ n ih =>
    have h1 := h.la_step hη h0 n hψ hs
    have h2 := abs_sub_le (La (lam (n + 1)) (G (n + 1)) ψ) (La (lam n) (G n) ψ) (La lam0 G0 ψ)
    rw [pow_succ]
    refine h2.trans ((add_le_add h1 ih).trans (le_of_eq ?_))
    ring

end Sq

/-- all constants fixed -/
lemma main_seq : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∃ lam0 : ℝ,
    ∃ U G T rho : ℕ → P → ℝ, ∃ lam : ℕ → ℝ, Sq η lam0 U G T rho lam ∧
      (∀ j ψ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Bl 2 → |La (lam j) (G j) ψ| ≤ C * √(N2 ψ)) ∧
      ∀ i j, c ≤ La (lam j) (G j) (U i) := by
  obtain ⟨Λ, hΛ1, hΛ⟩ := ds_bound
  set g : ℝ := ∫ p in Bl 3, G0 p ^ 2 with hg
  have hg0 : 0 ≤ g := integral_nonneg fun _ => sq_nonneg _
  have hc := La_pos
  set c := La 1 G0 U0 with hcd
  set n := √(N2 U0) with hn
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  set η : ℝ := c / (8 * (n + 1)) with hη
  have hη0 : 0 < η := by positivity
  set lam0 : ℝ := min 1 (η ^ 2 / (g + 1)) with hl
  have hl0 : 0 < lam0 := lt_min one_pos (by positivity)
  have hl1 : lam0 ≤ 1 := min_le_left _ _
  have hlg : lam0 * g ≤ η ^ 2 := by
    calc lam0 * g ≤ η ^ 2 / (g + 1) * (g + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = η ^ 2 := by field_simp
  obtain ⟨U, G, T, rho, lam, h⟩ := exists_sq hη0 hl0
  have hV := Vv_nn (2 + 1)
  refine ⟨Λ * √(Vv (2 + 1)) + √g + 4 * η, c / 2, by positivity, by positivity, η, hη0, lam0, U, G, T, rho,
    lam, h, ?_, ?_⟩
  · intro j ψ hψ hs
    have h1 := h.la_all hη0 hlg j hψ hs
    have h2 := La_one hΛ hψ hs
    have h3 := stepA hψ hs (G0_cd.of_le (by simp)) G0_inv hl0 hl1
    rw [one_mul, show (2:ℝ) + 1 = 3 by norm_num, ← hg] at h3
    have h3 : |La lam0 G0 ψ - La 1 G0 ψ| ≤ √(N2 ψ) * √g := h3
    have h4 := abs_sub_le (La (lam j) (G j) ψ) (La lam0 G0 ψ) 0
    have h5 := abs_sub_le (La lam0 G0 ψ) (La 1 G0 ψ) 0
    rw [sub_zero, sub_zero] at h4 h5
    have h6 : √(N2 ψ) * (4 * η * (1 - (1 / 2) ^ j)) ≤ √(N2 ψ) * (4 * η) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      have : (0:ℝ) ≤ (1 / 2) ^ j := by positivity
      nlinarith
    calc _ ≤ √(N2 ψ) * (4 * η) + (√(N2 ψ) * √g + √(N2 ψ) * (Λ * √(Vv (2 + 1)))) := by linarith
      _ = _ := by ring
  · intro i j
    rw [h.laU]
    have h1 := (abs_le.1 (h.la_all hη0 hlg j (U0_cd.of_le (by simp)) U0_supp)).1
    have h2 := La_mono hl0 hl1
    have h6 : n * (4 * η * (1 - (1 / 2) ^ j)) ≤ c / 2 := by
      have : (0:ℝ) ≤ (1 / 2) ^ j := by positivity
      calc n * (4 * η * (1 - (1 / 2) ^ j)) ≤ (n + 1) * (4 * η) := by
            apply mul_le_mul (by linarith) (by nlinarith) _ (by positivity)
            have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have : 0 ≤ 1 - (1 / 2 : ℝ) ^ j := by linarith
            positivity
        _ = c / 2 := by rw [hη]; field_simp; ring
    linarith

end CE

end PartK

section PartL

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace CE

lemma cs2 {f g : P → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    |∫ p, f p * g p| ≤ √(∫ p, f p ^ 2) * √(∫ p, g p ^ 2) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (Real.HolderConjugate.two_two)
    (by simpa using hf : MemLp f (ENNReal.ofReal 2)) (by simpa using hg : MemLp g (ENNReal.ofReal 2))
  have h1 : |∫ p, f p * g p| ≤ ∫ p, ‖f p‖ * ‖g p‖ := by
    have h2 := norm_integral_le_integral_norm (μ := (volume : Measure P)) (fun p => f p * g p)
    simpa only [Real.norm_eq_abs, abs_mul] using h2
  refine h1.trans (h.trans (le_of_eq ?_))
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simp

lemma toLp_sq {f : P → ℝ} (hf : MemLp f 2) : ‖hf.toLp f‖ ^ 2 = ∫ p, f p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with p hp
  rw [hp]
  simp [sq]

lemma l2lim {f : ℕ → P → ℝ} (hc : ∀ j, Continuous (f j)) (hs : ∀ j, HasCompactSupport (f j)) {η : ℝ}
    (hη : 0 < η) (hd : ∀ j, ∫ p, (f (j + 1) p - f j p) ^ 2 ≤ (η * (1 / 2) ^ (j + 1)) ^ 2) :
    ∃ g : P → ℝ, MemLp g 2 ∧ Tendsto (fun j => ∫ p, (g p - f j p) ^ 2) atTop (𝓝 0) ∧
      ∀ᵐ p, (∀ᶠ j in atTop, f j p = 0) → g p = 0 := by
  have hm : ∀ j, MemLp (f j) 2 := fun j => (hc j).memLp_of_hasCompactSupport (hs j)
  set F : ℕ → Lp ℝ 2 (volume : Measure P) := fun j => (hm j).toLp (f j) with hF
  have hdist : ∀ n, dist (F n) (F (n + 1)) ≤ (η / 2) * (1 / 2) ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    have h1 : F (n + 1) - F n = ((hm (n + 1)).sub (hm n)).toLp _ := (MemLp.toLp_sub _ _).symm
    rw [h1]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [toLp_sq]
    refine (hd n).trans (le_of_eq ?_)
    rw [pow_succ]; ring
  have hC : CauchySeq F := cauchySeq_of_le_geometric (1 / 2) (η / 2) (by norm_num) hdist
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨g, Lp.memLp g, ?_, ?_⟩
  · have h1 : ∀ j, ∫ p, (g p - f j p) ^ 2 = ‖g - F j‖ ^ 2 := by
      intro j
      have h2 : g - F j = ((Lp.memLp g).sub (hm j)).toLp _ := by
        rw [MemLp.toLp_sub (Lp.memLp g) (hm j), Lp.toLp_coeFn g (Lp.memLp g)]
      rw [h2, toLp_sq]
      rfl
    simp only [h1]
    have h3 : Tendsto (fun j => ‖g - F j‖) atTop (𝓝 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hg)
      simpa only [norm_sub_rev] using this
    simpa using h3.pow 2
  · obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
    have hall : ∀ᵐ p, ∀ j, F j p = f j p := ae_all_iff.2 fun j => (hm j).coeFn_toLp
    filter_upwards [hae, hall] with p h1 h2 h3
    refine tendsto_nhds_unique h1 ?_
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hns.tendsto_atTop.eventually h3] with n hn
    rw [h2, hn]

lemma weak {f : ℕ → P → ℝ} {g φ : P → ℝ} (hf : ∀ j, MemLp (f j) 2) (hg : MemLp g 2)
    (h : Tendsto (fun j => ∫ p, (g p - f j p) ^ 2) atTop (𝓝 0)) (hφ : MemLp φ 2) :
    Tendsto (fun j => ∫ p, f j p * φ p) atTop (𝓝 (∫ p, g p * φ p)) := by
  have hprod : ∀ {u : P → ℝ}, MemLp u 2 → Integrable (fun p => u p * φ p) := fun hu => hu.integrable_mul hφ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun j => √(∫ p, (g p - f j p) ^ 2) * √(∫ p, φ p ^ 2)) atTop (𝓝 0) := by
    have := (h.sqrt).mul_const (√(∫ p, φ p ^ 2))
    simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
  have h2 : (∫ p, f j p * φ p) - ∫ p, g p * φ p = -∫ p, (g p - f j p) * φ p := by
    simp only [sub_mul]
    rw [integral_sub (hprod hg) (hprod (hf j))]; ring
  rw [h2, norm_neg]
  exact cs2 (hg.sub (hf j)) hφ

lemma ibp (k : Fin 4) {f φ : P → ℝ} (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ p, D k f p * φ p = -∫ p, f p * D k φ p := by
  have h1 := div0' k (φ := fun p => f p * φ p) (hf.mul hφ) hc.mul_left
  have h2 : ∀ p, D k (fun p => f p * φ p) p = D k f p * φ p + f p * D k φ p := fun p =>
    D_mul k (hf.differentiable (by simp) p) (hφ.differentiable (by simp) p)
  simp only [h2] at h1
  have i1 : Integrable (fun p => D k f p * φ p) :=
    ((D_cont k hf).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have i2 : Integrable (fun p => f p * D k φ p) :=
    (hf.continuous.mul (D_cont k hφ)).integrable_of_hasCompactSupport (D_cs k hc).mul_left
  rw [integral_add i1 i2] at h1
  linarith

/-- the limit function -/
lemma limit {η lam0 : ℝ} {U G T rho : ℕ → P → ℝ} {lam : ℕ → ℝ} (hη : 0 < η)
    (h : Sq η lam0 U G T rho lam) : ∃ (u : P → ℝ) (Du : Fin 4 → P → ℝ),
      OMA.S_mo_443547.Sobolev (X stair Bs) u Du ∧
      Tendsto (fun j => (∫ p, (u p - U j p) ^ 2) + ∑ k, ∫ p, (Du k p - D k (U j) p) ^ 2) atTop (𝓝 0) ∧
      ∀ᵐ p, (∀ᶠ j in atTop, U j p = 0) → u p = 0 := by
  have hU1 : ∀ j, ContDiff ℝ 1 (U j) := fun j => (h.ucd j).of_le (by simp)
  have hcs : ∀ j, HasCompactSupport (U j) := fun j => cs_of (h.us j)
  have e0 : ∀ j, ∫ p, (U (j + 1) p - U j p) ^ 2 ≤ (η * (1 / 2) ^ (j + 1)) ^ 2 := fun j =>
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
      (h.en j)
  have e1 : ∀ k j, ∫ p, (D k (U (j + 1)) p - D k (U j) p) ^ 2 ≤ (η * (1 / 2) ^ (j + 1)) ^ 2 := by
    intro k j
    refine le_trans ?_ (h.en j)
    have h1 : ∀ p, D k (U (j + 1)) p - D k (U j) p = D k (fun p => U (j + 1) p - U j p) p := fun p =>
      (D_sub k ((hU1 _).differentiable (by simp) p) ((hU1 _).differentiable (by simp) p)).symm
    simp only [h1]
    refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
    exact Finset.single_le_sum (f := fun k => ∫ p, D k (fun p => U (j + 1) p - U j p) p ^ 2)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k)
  obtain ⟨u, hu, hu1, hu2⟩ := l2lim (fun j => (hU1 j).continuous) hcs hη e0
  choose Du hD hD1 _ using fun k =>
    l2lim (f := fun j => D k (U j)) (fun j => D_cont k (hU1 j)) (fun j => D_cs k (hcs j)) hη (e1 k)
  refine ⟨u, Du, ⟨hu, fun k => ⟨hD k, fun φ hφ hφc => ?_⟩⟩, ?_, hu2⟩
  · have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have ht : ∀ p, LinearMap.trace ℝ (OMA.S_mo_443547.E 10)
        (fderiv ℝ (fun y => φ y • X stair Bs k y) p).toLinearMap = D k φ p := fun p =>
      trace_X stair Bs stair_cd Bs_cd k hφ p
    simp only [ht]
    have m1 : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφc
    have m2 : MemLp (D k φ) 2 := (D_cont k hφ1).memLp_of_hasCompactSupport (D_cs k hφc)
    have l1 := weak (fun j => (D_cont k (hU1 j)).memLp_of_hasCompactSupport (D_cs k (hcs j)))
      (hD k) (hD1 k) m1
    have l2 := (weak (fun j => (hU1 j).continuous.memLp_of_hasCompactSupport (hcs j)) hu hu1 m2).neg
    refine tendsto_nhds_unique l1 (l2.congr fun j => ?_)
    exact (ibp k (hU1 j) hφ1 hφc).symm
  · have := hu1.add (tendsto_finsetSum Finset.univ fun k _ => hD1 k)
    simpa using this

/-- the limit is far from test functions on which the functionals vanish -/
lemma far {η lam0 : ℝ} {U G T rho : ℕ → P → ℝ} {lam : ℕ → ℝ} (h : Sq η lam0 U G T rho lam)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h1 : ∀ j ψ, ContDiff ℝ 1 ψ → tsupport ψ ⊆ Bl 2 → |La (lam j) (G j) ψ| ≤ C * √(N2 ψ))
    (h2 : ∀ i j, c ≤ La (lam j) (G j) (U i)) {u : P → ℝ} {Du : Fin 4 → P → ℝ} (hu : MemLp u 2)
    (hDu : ∀ k, MemLp (Du k) 2)
    (hlim : Tendsto (fun j => (∫ p, (u p - U j p) ^ 2) + ∑ k, ∫ p, (Du k p - D k (U j) p) ^ 2)
      atTop (𝓝 0)) {φ : P → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Bl 2)
    (hz : ∃ j, La (lam j) (G j) φ = 0) :
    c ^ 2 / (8 * C ^ 2) ≤ (∫ p, (u p - φ p) ^ 2) + ∑ k, ∫ p, (Du k p - D k φ p) ^ 2 := by
  by_contra hcon
  push Not at hcon
  set ε := c ^ 2 / (8 * C ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨i, hi⟩ := (hlim.eventually (gt_mem_nhds hε0)).exists
  obtain ⟨j, hj⟩ := hz
  have hU1 : ContDiff ℝ 1 (U i) := (h.ucd i).of_le (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hUc := cs_of (h.us i)
  have hφc := cs_of hs
  set ψ : P → ℝ := fun p => U i p - φ p with hψ
  have hψ1 : ContDiff ℝ 1 ψ := hU1.sub hφ1
  have hψs : tsupport ψ ⊆ Bl 2 := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro p hp
    by_contra hc
    apply hp
    simp only [hψ]
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hc (h.us i hh)),
      image_eq_zero_of_notMem_tsupport (fun hh => hc (hs hh)), sub_zero]
  have k1 : La (lam j) (G j) ψ = La (lam j) (G j) (U i) := by
    have e1 : La (lam j) (G j) ψ = La (lam j) (G j) (U i) - La (lam j) (G j) φ := by
      unfold La
      rw [← integral_sub (La_int (h.gcd j) hU1.continuous (h.us i)) (La_int (h.gcd j) hφ1.continuous hs)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [hψ]; ring
    rw [e1, hj, sub_zero]
  have k2 : c ≤ C * √(N2 ψ) := by
    refine (h2 i j).trans ?_
    rw [← k1]
    exact (le_abs_self _).trans (h1 j ψ hψ1 hψs)
  have tri : ∀ {a b w : P → ℝ}, MemLp a 2 → MemLp b 2 → MemLp w 2 →
      ∫ p, (a p - b p) ^ 2 ≤ 2 * (∫ p, (w p - a p) ^ 2) + 2 * ∫ p, (w p - b p) ^ 2 := by
    intro a b w ha hb hw
    have i1 : Integrable (fun p => 2 * (w p - a p) ^ 2) := (hw.sub ha).integrable_sq.const_mul 2
    have i2 : Integrable (fun p => 2 * (w p - b p) ^ 2) := (hw.sub hb).integrable_sq.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (ha.sub hb).integrable_sq (i1.add i2) fun p => ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    nlinarith [sq_nonneg ((w p - a p) + (w p - b p))]
  have mU := hU1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure P)) hUc
  have mφ := hφ1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure P)) hφc
  have k3 : N2 ψ ≤ 2 * ((∫ p, (u p - U i p) ^ 2) + ∑ k, ∫ p, (Du k p - D k (U i) p) ^ 2)
      + 2 * ((∫ p, (u p - φ p) ^ 2) + ∑ k, ∫ p, (Du k p - D k φ p) ^ 2) := by
    have a1 := tri mU mφ hu
    have a2 : ∀ k, ∫ p, D k ψ p ^ 2 ≤ 2 * (∫ p, (Du k p - D k (U i) p) ^ 2)
        + 2 * ∫ p, (Du k p - D k φ p) ^ 2 := by
      intro k
      have e2 : ∀ p, D k ψ p = D k (U i) p - D k φ p := fun p =>
        D_sub k (hU1.differentiable (by simp) p) (hφ1.differentiable (by simp) p)
      simp only [e2]
      exact tri ((D_cont k hU1).memLp_of_hasCompactSupport (D_cs k hUc))
        ((D_cont k hφ1).memLp_of_hasCompactSupport (D_cs k hφc)) (hDu k)
    have a3 := Finset.sum_le_sum (s := Finset.univ) fun k _ => a2 k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at a3
    unfold N2
    linarith
  have k4 : N2 ψ < 4 * ε := by linarith
  have k5 : c ^ 2 ≤ C ^ 2 * N2 ψ := by
    have := pow_le_pow_left₀ hc.le k2 2
    rwa [mul_pow, Real.sq_sqrt (N2_nn ψ)] at this
  have k6 : C ^ 2 * N2 ψ < C ^ 2 * (4 * ε) := by gcongr
  have k7 : C ^ 2 * (4 * ε) = c ^ 2 / 2 := by rw [hε]; field_simp; ring
  have : 0 < c ^ 2 := by positivity
  linarith

end CE

end PartL

section PartM

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace CE

noncomputable def be (T : P → ℝ) (p : P) : ℝ := max 0 (min 1 (2 - T p))

lemma be_nn (T : P → ℝ) (p : P) : 0 ≤ be T p := le_max_left _ _
lemma be_le (T : P → ℝ) (p : P) : be T p ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- depth of the bottom of the domain -/
noncomputable def gg (T : ℕ → P → ℝ) (p : P) : ℝ :=
  max 0 (pn p - 2) + ∑' k, 3 * (1 / 2) ^ k * be (T k) p

lemma sum3 : Summable (fun k : ℕ => (3:ℝ) * (1 / 2) ^ k) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3

lemma t_nn (T : ℕ → P → ℝ) (p : P) (k : ℕ) : 0 ≤ 3 * (1 / 2) ^ k * be (T k) p :=
  mul_nonneg (by positivity) (be_nn _ _)
lemma t_le (T : ℕ → P → ℝ) (p : P) (k : ℕ) : 3 * (1 / 2) ^ k * be (T k) p ≤ 3 * (1 / 2) ^ k :=
  mul_le_of_le_one_right (by positivity) (be_le _ _)

lemma t_sum (T : ℕ → P → ℝ) (p : P) : Summable (fun k => 3 * (1 / 2) ^ k * be (T k) p) :=
  Summable.of_nonneg_of_le (t_nn T p) (t_le T p) sum3

lemma gg_nn (T : ℕ → P → ℝ) (p : P) : 0 ≤ gg T p :=
  add_nonneg (le_max_left _ _) (tsum_nonneg (t_nn T p))

lemma gg_pos (T : ℕ → P → ℝ) (p : P) (hp : pn p = 4) : 0 < gg T p := by
  unfold gg
  rw [hp]
  exact add_pos_of_pos_of_nonneg (lt_max_of_lt_right (by norm_num)) (tsum_nonneg (t_nn T p))

lemma gg_cont {T : ℕ → P → ℝ} (hT : ∀ k, Continuous (T k)) : Continuous (gg T) := by
  unfold gg
  have h1 : Continuous pn := pn_cd.continuous
  refine (continuous_const.max (h1.sub continuous_const)).add ?_
  refine continuous_tsum (u := fun k => 3 * (1 / 2) ^ k) (fun k => ?_) sum3 (fun k p => ?_)
  · unfold be
    have := hT k
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (t_nn T p k)]
    exact t_le T p k

lemma gg_inv {T : ℕ → P → ℝ} (hT : ∀ k p (τ : ℝ), T k (p - τ • e 0) = T k p) (p : P) (τ : ℝ) :
    gg T (p - τ • e 0) = gg T p := by
  unfold gg be
  simp only [pn_inv, hT]

/-- the domain -/
def Om (g : P → ℝ) : Set P := {p | ‖p‖ < 2 ∧ -g p < p 0}

lemma Om_open {g : P → ℝ} (hg : Continuous g) : IsOpen (Om g) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hg.neg (co_cont 0))

lemma sph {p : P} (h : ‖p‖ = 2) : pn p = 4 - p 0 ^ 2 := by unfold pn; rw [h]; norm_num

lemma Om_cb {g : P → ℝ} (hg : Continuous g) (h0 : ∀ p, 0 ≤ g p)
    (hi : ∀ p (τ : ℝ), g (p - τ • e 0) = g p) (hp : ∀ p, pn p = 4 → 0 < g p) :
    OMA.S_mo_443547.ContinuousBoundary (Om g) := by
  intro a ha
  rw [(Om_open hg).frontier_eq] at ha
  obtain ⟨hcl, hn⟩ := ha
  have hcl2 : ‖a‖ ≤ 2 ∧ -g a ≤ a 0 := by
    have hC : IsClosed {p : P | ‖p‖ ≤ 2 ∧ -g p ≤ p 0} :=
      (isClosed_le continuous_norm continuous_const).inter (isClosed_le hg.neg (co_cont 0))
    have hS : Om g ⊆ {p : P | ‖p‖ ≤ 2 ∧ -g p ≤ p 0} := fun p hp => ⟨hp.1.le, hp.2.le⟩
    exact closure_minimal hS hC hcl
  have in0 : ∀ x : P, ⟪e 0, x⟫ = x 0 := fun x => by rw [real_inner_comm, inner_e]
  have ad0 : ∀ x : P, (a + x) 0 = a 0 + x 0 := fun x => by simp
  have co_le : ∀ x : P, |x 0| ≤ ‖x‖ := fun x => pr_le 0 x
  have shift : ∀ x : P, a + (x - x 0 • e 0) = (a + x) - x 0 • e 0 := fun x => by abel
  rcases lt_or_eq_of_le hcl2.1 with h1 | h1
  · -- inside the ball
    have h2 : a 0 = -g a := by
      by_contra hne
      exact hn ⟨h1, lt_of_le_of_ne hcl2.2 (Ne.symm hne)⟩
    refine ⟨e 0, fun y => -g (a + y) - a 0, 2 - ‖a‖, norm_e 0, by fun_prop, by simp [h2],
      by linarith, fun x hx => ?_⟩
    rw [mem_ball_zero_iff] at hx
    simp only [in0]
    rw [shift, hi]
    constructor
    · intro h3
      have := h3.2; rw [ad0] at this; linarith
    · intro h3
      refine ⟨(norm_add_le _ _).trans_lt (by linarith), ?_⟩
      rw [ad0]; linarith
  rcases le_or_gt 0 (a 0) with h2 | h2
  · -- on the sphere, upper part
    have h3 : -g a < a 0 := by
      rcases h2.lt_or_eq with h3 | h3
      · linarith [h0 a]
      · have := hp a (by rw [sph h1, ← h3]; norm_num)
        linarith
    have hO : IsOpen {p : P | -g p < p 0} := isOpen_lt hg.neg (co_cont 0)
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hO a h3
    refine ⟨-((1 / 2 : ℝ) • a), fun y => 2 - √(4 - ‖y‖ ^ 2), min δ 1, ?_, by fun_prop, ?_,
      lt_min hδ one_pos, fun x hx => ?_⟩
    · rw [norm_neg, norm_smul, h1]; norm_num
    · have : √4 = (2:ℝ) := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      simp [this]
    rw [mem_ball_zero_iff, lt_min_iff] at hx
    set v : P := -((1 / 2 : ℝ) • a) with hv
    have nv : ‖v‖ = 1 := by rw [hv, norm_neg, norm_smul, h1]; norm_num
    set σ : ℝ := ⟪v, x⟫ with hσ
    have hσa : ⟪a, x⟫ = -2 * σ := by
      rw [hσ, hv, inner_neg_left, real_inner_smul_left]; ring
    have hσ1 : |σ| ≤ ‖x‖ := by
      have := abs_real_inner_le_norm v x
      rwa [nv, one_mul] at this
    have hy : ‖x - σ • v‖ ^ 2 = ‖x‖ ^ 2 - σ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, ← hσ, norm_smul, nv, Real.norm_eq_abs,
        mul_one, sq_abs]; ring
    have hax : ‖a + x‖ ^ 2 = (2 - σ) ^ 2 + ‖x - σ • v‖ ^ 2 := by
      rw [hy, norm_add_sq_real, hσa, h1]; ring
    have hs2 : 0 ≤ 2 - σ := by linarith [(abs_le.1 hσ1).2]
    have hmem : a + x ∈ {p : P | -g p < p 0} := hb (by
      rw [Metric.mem_ball, dist_eq_norm]; simpa using hx.1)
    have key : ‖a + x‖ < 2 ↔ 2 - √(4 - ‖x - σ • v‖ ^ 2) < σ := by
      have e1 : ‖a + x‖ < 2 ↔ ‖a + x‖ ^ 2 < 4 := by
        constructor
        · intro h; nlinarith [norm_nonneg (a + x)]
        · intro h; nlinarith [norm_nonneg (a + x)]
      have e2 := Real.lt_sqrt (y := 4 - ‖x - σ • v‖ ^ 2) hs2
      rw [e1, hax]
      constructor
      · intro h; have := e2.2 (by linarith); linarith
      · intro h; have := e2.1 (by linarith); linarith
    rw [← key]
    exact ⟨fun h => h.1, fun h => ⟨h, hmem⟩⟩
  · -- on the sphere, lower part
    have hpnc : Continuous pn := pn_cd.continuous
    refine ⟨e 0, fun y => max (-g (a + y)) (-√(4 - pn (a + y))) - a 0, -a 0, norm_e 0, by fun_prop, ?_,
      by linarith, fun x hx => ?_⟩
    · have e1 : √(4 - pn a) = -a 0 := by
        rw [sph h1, show 4 - (4 - a 0 ^ 2) = (-a 0) ^ 2 by ring]
        exact Real.sqrt_sq (by linarith)
      simp only [add_zero, e1, neg_neg]
      rw [max_eq_right hcl2.2, sub_self]
    rw [mem_ball_zero_iff] at hx
    simp only [in0]
    rw [shift, hi, pn_inv]
    have hw : (a + x) 0 < 0 := by
      rw [ad0]; linarith [(abs_le.1 (co_le x)).2]
    have e2 := Real.lt_sqrt (x := -(a + x) 0) (y := 4 - pn (a + x)) (by linarith)
    have e3 : ‖a + x‖ < 2 ↔ (-(a + x) 0) ^ 2 < 4 - pn (a + x) := by
      unfold pn
      constructor
      · intro h; nlinarith [norm_nonneg (a + x)]
      · intro h; nlinarith [norm_nonneg (a + x)]
    have e4 : a + x ∈ Om g ↔ ‖a + x‖ < 2 ∧ -g (a + x) < (a + x) 0 := Iff.rfl
    rw [e4, e3, ← e2, sub_lt_iff_lt_add, max_lt_iff, add_comm (x 0) (a 0), ← ad0]
    constructor
    · intro h; exact ⟨h.2, by linarith [h.1]⟩
    · intro h; exact ⟨by linarith [h.2], h.1⟩

lemma plane_null : (volume : Measure P) {p | p 0 = 0} = 0 := by
  have h1 : {p : P | p 0 = 0} = ((LinearMap.ker (pr 0).toLinearMap : Submodule ℝ P) : Set P) := by
    ext p; simp
  rw [h1]
  apply Measure.addHaar_submodule
  intro h
  have : e 0 ∈ (LinearMap.ker (pr 0).toLinearMap : Submodule ℝ P) := by rw [h]; trivial
  simp [e] at this

/-- the limit vanishes outside the domain -/
lemma ev_zero {η lam0 : ℝ} {U G T rho : ℕ → P → ℝ} {lam : ℕ → ℝ} (h : Sq η lam0 U G T rho lam)
    {p : P} (hp : p ∉ Om (gg T)) (h0 : p 0 ≠ 0) : ∀ᶠ j in atTop, U j p = 0 := by
  by_cases hU : U0 p = 0
  · exact Eventually.of_forall fun j => h.uz0 p hU j
  have h1 := U0_ne hU
  have hn : ‖p‖ < 2 := by nlinarith [norm_nonneg p]
  have h2 : p 0 ≤ -gg T p := by
    by_contra hc
    exact hp ⟨hn, not_le.1 hc⟩
  have hg := gg_nn T p
  have hv : 0 < -p 0 := by
    have : p 0 ≤ 0 := by linarith
    have := lt_of_le_of_ne this h0
    linarith
  have hv2 : -p 0 < 2 := by linarith [(abs_le.1 (pr_le 0 p)).1, show pr 0 p = p 0 from rfl]
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := 2 / -p 0) (y := (2:ℝ))
    ((one_le_div hv).2 hv2.le) (by norm_num)
  rw [le_div_iff₀ hv] at hk1
  rw [div_lt_iff₀ hv, pow_succ] at hk2
  have c1 : ch k (p 0) = 1 := ch_one (by linarith) (by linarith)
  have c2 : 1 ≤ T k p := by
    by_contra hc
    push Not at hc
    have b1 : be (T k) p = 1 := by
      unfold be
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have b2 : 3 * (1 / 2) ^ k * be (T k) p ≤ gg T p := by
      refine le_trans ((t_sum T p).le_tsum k (fun j _ => t_nn T p j)) ?_
      exact le_add_of_nonneg_left (le_max_left _ _)
    rw [b1, mul_one] at b2
    have b3 : 3 * (1 / 2 : ℝ) ^ k ≤ -p 0 := by linarith
    have b4 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    have b5 : (0:ℝ) < 2 ^ k := by positivity
    nlinarith
  filter_upwards [eventually_gt_atTop k] with j hj using h.uz k p c1 c2 j hj

lemma tail3 {a : ℕ → ℝ} (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 3 * (1 / 2) ^ k) (n : ℕ)
    (hz : ∀ k < n, a k = 0) : ∑' k, a k ≤ 6 * (1 / 2) ^ n := by
  have hs : Summable a := Summable.of_nonneg_of_le h0 h1 sum3
  have e1 := hs.sum_add_tsum_nat_add n
  rw [Finset.sum_eq_zero (fun k hk => hz k (Finset.mem_range.1 hk)), zero_add] at e1
  rw [← e1]
  have g1 : Summable (fun i : ℕ => 3 * (1 / 2 : ℝ) ^ n * (1 / 2) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have g2 : Summable (fun i => a (i + n)) := (summable_nat_add_iff n).2 hs
  have g3 : ∀ i, a (i + n) ≤ 3 * (1 / 2 : ℝ) ^ n * (1 / 2) ^ i := fun i => by
    refine (h1 _).trans (le_of_eq ?_)
    rw [pow_add]; ring
  refine (g2.tsum_le_tsum g3 g1).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_geometric_two]; ring

/-- the functionals vanish on test functions of the domain -/
lemma la_zero {η lam0 : ℝ} (hη : 0 < η) {U G T rho : ℕ → P → ℝ} {lam : ℕ → ℝ}
    (h : Sq η lam0 U G T rho lam) {φ : P → ℝ} (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Om (gg T)) :
    ∃ j, La (lam j) (G j) φ = 0 := by
  have hgc : Continuous (gg T) := gg_cont fun k => (h.tcd k).continuous
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ p ∈ tsupport φ, m ≤ p 0 + gg T p := by
    rcases (tsupport φ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he] at hp; exact absurd hp (notMem_empty _)⟩
    · obtain ⟨q, hq, hq2⟩ := hc.isCompact.exists_isMinOn hne
        ((co_cont 0).add hgc).continuousOn
      refine ⟨q 0 + gg T q, by linarith [(hs hq).2], fun p hp => hq2 hp⟩
  have hlim : Tendsto (fun j : ℕ => (η + 6) * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (η + 6)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hm)).exists
  refine ⟨n + 1, ?_⟩
  unfold La
  refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
  simp only [Pi.zero_apply]
  by_contra hne
  have a1 := left_ne_zero_of_mul hne
  have a2 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
  have a3 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
  have b1 := hmin p (subset_tsupport _ a1)
  have b2 := (kap_ne (h.lp _) a2).2
  have b3 := h.ls n
  obtain ⟨b4, b5⟩ := h.g_ne _ p a3
  have b6 : gg T p ≤ 6 * (1 / 2) ^ (n + 1) := by
    unfold gg
    rw [max_eq_left (by linarith), zero_add]
    refine tail3 (t_nn T p) (t_le T p) (n + 1) fun k hk => ?_
    have := b5 k hk
    have hb : be (T k) p = 0 := by
      unfold be
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hb, mul_zero]
  have hpw : (0:ℝ) < (1 / 2) ^ n := by positivity
  rw [pow_succ] at b3 b6
  nlinarith

end CE

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443547.main) := by
  intro H
  obtain ⟨C, c, hC, hc, η, hη, lam0, U, G, T, rho, lam, h, h1, h2⟩ := CE.main_seq
  obtain ⟨u, Du, hS, hlim, hae⟩ := CE.limit hη h
  have hgc : Continuous (CE.gg T) := CE.gg_cont fun k => (h.tcd k).continuous
  have hsub : CE.Om (CE.gg T) ⊆ CE.Bl 2 := fun p hp => mem_closedBall_zero_iff.2 hp.1.le
  have hb : Bornology.IsBounded (CE.Om (CE.gg T)) := Metric.isBounded_closedBall.subset hsub
  have hcb := CE.Om_cb hgc (CE.gg_nn T) (CE.gg_inv h.ti) (CE.gg_pos T)
  have s0 : CE.stair 0 = 0 := CE.stair_zero le_rfl
  have s1 : CE.Bs 0 = 0 := CE.stair_zero (by norm_num)
  have main := (H 10 4 (CE.gmul CE.stair CE.Bs) (CE.ginv CE.stair CE.Bs)
    (CE.coordinates _ _ CE.stair_cd CE.Bs_cd) (by norm_num) (CE.X CE.stair CE.Bs)
    (CE.generates _ _ CE.stair_cd CE.Bs_cd s0 s1) (CE.Om (CE.gg T)) hb (CE.Om_open hgc) hcb u Du hS).1
  have hz : ∀ᵐ p ∂(volume : Measure CE.P), p ∉ CE.Om (CE.gg T) → u p = 0 := by
    have hpl : ∀ᵐ p ∂(volume : Measure CE.P), p 0 ≠ 0 := by
      rw [ae_iff]; simpa using CE.plane_null
    filter_upwards [hae, hpl] with p a1 a2 a3
    exact a1 (CE.ev_zero h a3 a2)
  obtain ⟨φ, f1, f2, f3, f4⟩ := main.2 hz (c ^ 2 / (8 * C ^ 2)) (by positivity)
  have := CE.far h hC hc h1 h2 hS.1 (fun k => (hS.2 k).1) hlim f1 (f3.trans hsub) (CE.la_zero hη h f2 f3)
  exact absurd f4 (not_lt.2 this)

end PartM
