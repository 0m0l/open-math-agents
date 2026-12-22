import OMAStatements.S_mo_326228

open OMA.S_mo_326228
open InnerProductSpace Finset
open scoped Matrix RealInnerProductSpace

namespace OMA.P_mo_326228

variable {n : ℕ}

lemma normalized_scale (f : Fin n → EuclideanSpace ℝ (Fin n)) (d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) :
    gramSchmidtNormed ℝ (fun j => d j • f j) = gramSchmidtNormed ℝ f := by
  have H (j : Fin n) : gramSchmidt ℝ (fun i => d i • f i) j =
      d j • gramSchmidt ℝ f j := by
    refine wellFounded_lt.induction (C := fun j : Fin n =>
      gramSchmidt ℝ (fun i => d i • f i) j = d j • gramSchmidt ℝ f j) j ?_
    intro j ih
    rw [gramSchmidt_def, gramSchmidt_def, smul_sub, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih i (Finset.mem_Iio.mp hi)]
    have e := Submodule.span_singleton_smul_eq (ne_of_gt (hd i)).isUnit (gramSchmidt ℝ f i)
    calc
      _ = (ℝ ∙ gramSchmidt ℝ f i).starProjection (d j • f j) :=
        congrArg (fun K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) => K.starProjection (d j • f j)) e
      _ = _ := map_smul _ _ _
  funext j
  rw [gramSchmidtNormed, H, norm_smul, Real.norm_eq_abs, abs_of_pos (hd j),
    gramSchmidtNormed, smul_smul]
  congr 1
  change (d j * ‖gramSchmidt ℝ f j‖)⁻¹ * d j = ‖gramSchmidt ℝ f j‖⁻¹
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (ne_of_gt (hd j)), mul_one]

def I : Fin n → Fin n → ℝ := (1 : Matrix (Fin n) (Fin n) ℝ)

lemma cols_one : cols (I (n := n)) =
    fun i => EuclideanSpace.single i (1 : ℝ) := by
  funext j
  ext i
  simp [cols, I, Matrix.one_apply, PiLp.single_apply]

lemma gs_one : gs (I (n := n)) =
    I := by
  have h := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)
  funext i j
  unfold gs
  rw [cols_one, gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ h.2]
  simp [PiLp.single_apply, I, Matrix.one_apply]

def d (b : Fin n) (t : ℝ) (i : Fin n) := if i = b then t else 1

def D (b : Fin n) (t : ℝ) : Fin n → Fin n → ℝ := Matrix.diagonal (d b t)

def X (a b : Fin n) (i j : Fin n) : ℝ := if i = b ∧ j = a then 1 else 0

lemma detD (b : Fin n) {t : ℝ} (ht : 0 < t) :
    (Matrix.of (D b t)).det ≠ 0 := by
  change (Matrix.of (D b t)).det ≠ 0
  change (Matrix.diagonal (d b t)).det ≠ 0
  rw [Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold d
  split <;> positivity

lemma metricX (a b : Fin n) {t : ℝ} (ht : 0 < t) (Y : Fin n → Fin n → ℝ) :
    gl (D b t) (X a b) Y = t⁻¹ * (t⁻¹ * Y b a) := by
  unfold gl
  change (∑ i, ∑ j, (((Matrix.of (D b t))⁻¹ * Matrix.of (X a b)) i j) *
    (((Matrix.of (D b t))⁻¹ * Matrix.of Y) i j)) = _
  change (∑ i, ∑ j, (((Matrix.diagonal (d b t))⁻¹ * Matrix.of (X a b)) i j) *
    (((Matrix.diagonal (d b t))⁻¹ * Matrix.of Y) i j)) = _
  have invD : (Matrix.diagonal (d b t))⁻¹ = Matrix.diagonal (fun i => (d b t i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hi : i = j
    · subst j
      have hd : d b t i ≠ 0 := by unfold d; split <;> positivity
      simp [Matrix.diagonal_apply, Matrix.one_apply, hd]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hi]
  simp only [invD, Matrix.diagonal_mul]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp [X, d, Ring.inverse_eq_inv']
    · intro j _ hj
      simp [X, hj]
    · simp
  · intro i _ hi
    simp [X, hi]
  · simp

lemma path_deriv (A Y : Fin n → Fin n → ℝ) (h : DifferentiableAt ℝ gs A) :
    HasDerivAt (fun x : ℝ => gs (A + x • Y)) (fderiv ℝ gs A Y) 0 := by
  have H : HasDerivAt (fun x : ℝ => A + x • Y) Y 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add A
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 H (by simp)

lemma first_deriv [NeZero n] (A Y : Fin n → Fin n → ℝ) (b : Fin n) (hb : b ≠ 0)
    (hA : cols A 0 = EuclideanSpace.single 0 1) (h : DifferentiableAt ℝ gs A) :
    fderiv ℝ gs A Y b 0 = Y b 0 := by
  have H := (hasDerivAt_pi.mp (hasDerivAt_pi.mp (path_deriv A Y h) b)) 0
  have hc : DifferentiableAt ℝ (fun x : ℝ => cols (A + x • Y) 0) 0 := by
    change DifferentiableAt ℝ (fun x : ℝ => (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin n => ℝ)).symm (fun i => A i 0 + x * Y i 0)) 0
    fun_prop
  have hn : DifferentiableAt ℝ (fun x : ℝ => ‖cols (A + x • Y) 0‖⁻¹) 0 := by
    apply DifferentiableAt.inv (hc.norm ℝ _)
    · simpa [hA]
    · simpa [hA]
  have ha : A b 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v b) hA
    simpa [cols, PiLp.single_apply, hb] using this
  have K := hn.hasDerivAt.mul (((hasDerivAt_id (0 : ℝ)).mul_const (Y b 0)).const_add (A b 0))
  have E : (fun x : ℝ => gs (A + x • Y) b 0) =
      (fun x => ‖cols (A + x • Y) 0‖⁻¹ * (A b 0 + x * Y b 0)) := by
    funext x
    unfold gs gramSchmidtNormed
    have g : gramSchmidt ℝ (cols (A + x • Y)) 0 = cols (A + x • Y) 0 := by
      rw [gramSchmidt_def]
      have e : Finset.Iio (0 : Fin n) = ∅ := by
        ext i
        simp
      rw [e, Finset.sum_empty, sub_zero]
    rw [g]
    rfl
  have K' : HasDerivAt (fun x : ℝ => gs (A + x • Y) b 0) (Y b 0) 0 := by
    rw [E]
    apply K.congr_deriv
    simp [ha, hA]
  exact H.unique K'

lemma scaled_path [NeZero n] {b : Fin n} (hb : b ≠ 0) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    gs (D b t + x • X 0 b) = gs (I + x • X 0 b) := by
  have H : cols (D b t + x • X 0 b) =
      fun j => d b t j • cols (I + x • X 0 b) j := by
    funext j
    ext i
    change D b t i j + x * X 0 b i j = d b t j * (I i j + x * X 0 b i j)
    by_cases hi : i = j <;> by_cases hj : j = b <;>
      simp [D, d, X, Matrix.diagonal_apply, I, Matrix.one_apply, hi, hj, hb] <;> grind
  unfold gs
  rw [H, normalized_scale]
  intro i
  unfold d
  split <;> positivity

lemma orthog_gs (A : Fin n → Fin n → ℝ) (ha : (Matrix.of A).det ≠ 0) :
    (Matrix.of (gs A)).transpose * Matrix.of (gs A) = 1 := by
  have hl : LinearIndependent ℝ (cols A) := by
    exact (Matrix.linearIndependent_cols_of_det_ne_zero ha).map' (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr (WithLp.linearEquiv 2 ℝ _).symm.injective)
  have h := orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal hl)
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, gs, PiLp.inner_apply, mul_comm] using h i j

lemma tangent (Y : Fin n → Fin n → ℝ) (h : DifferentiableAt ℝ gs (I (n := n))) :
    (Matrix.of (fderiv ℝ gs (I (n := n)) Y)).transpose +
    Matrix.of (fderiv ℝ gs (I (n := n)) Y) = 0 := by
  let A : ℝ → Fin n → Fin n → ℝ := fun x => I + x • Y
  let V := fderiv ℝ gs (I (n := n)) Y
  have H (i j : Fin n) := (hasDerivAt_pi.mp (hasDerivAt_pi.mp
    (path_deriv (I (n := n)) Y h) i)) j
  have he : ∀ᶠ x in nhds (0 : ℝ), (Matrix.of (A x)).det ≠ 0 := by
    apply ContinuousAt.eventually_ne
    · dsimp [A]; fun_prop
    · change (Matrix.of (A 0)).det ≠ 0
      have e : A 0 = I := by simp [A]
      rw [e]
      change (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0
      simp
  ext i j
  have K := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (H k i).mul (H k j))
  have L : HasDerivAt (fun x : ℝ => ∑ k, gs (A x) k i * gs (A x) k j) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (orthog_gs (A x) hx)
  have e := K.unique L
  simp only [zero_smul, add_zero, gs_one] at e
  simpa [A, V, I, Matrix.one_apply, Matrix.transpose_apply, Finset.sum_add_distrib,
    ite_mul, mul_ite, eq_comm] using e

lemma bad [NeZero n] (b : Fin n) (hb : b ≠ 0)
    (h : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ)
    (hp : ∀ V, (Matrix.of V).transpose + Matrix.of V = 0 → V ≠ 0 →
      0 < h I V V) : ¬ IsoOnHorizontal h := by
  intro iso
  have hI := (iso I (by change (1 : Matrix (Fin n) (Fin n) ℝ).det ≠ 0; simp)).1
  let V := fderiv ℝ gs (I (n := n)) (X 0 b)
  have hc : cols (I (n := n)) 0 = EuclideanSpace.single 0 1 := by rw [cols_one]
  have hv : V b 0 = 1 := by simpa [V, X] using first_deriv _ (X 0 b) b hb hc hI
  have hvn : V ≠ 0 := by intro e; simp [e] at hv
  have pos := hp V (tangent _ hI) hvn
  let t := 1 + (h I V V)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hd, hi⟩ := iso (D b t) (detD b ht)
  have H := path_deriv (D b t) (X 0 b) hd
  have H' := path_deriv (I (n := n)) (X 0 b) hI
  have eqV : fderiv ℝ gs (D b t) (X 0 b) = V :=
    H.unique (H'.congr_of_eventuallyEq (Filter.Eventually.of_forall (scaled_path hb ht)))
  have eqQ : gs (D b t) = I := by
    have e := scaled_path hb ht 0
    rw [zero_smul, add_zero, add_zero, gs_one] at e
    exact e
  have hcol : cols (D b t) 0 = EuclideanSpace.single 0 1 := by
    ext i
    by_cases hi : i = 0 <;> simp [cols, D, Matrix.diagonal_apply, PiLp.single_apply, d, hi, Ne.symm hb]
  have result := hi (X 0 b) (fun Y hy => by
    have e := first_deriv (D b t) Y b hb hcol hd
    rw [hy] at e
    rw [metricX 0 b ht, ← e]
    simp)
  rw [eqV, eqQ, metricX 0 b ht] at result
  simp only [X, and_self, ite_true, mul_one] at result
  have h1 : 0 < t⁻¹ := inv_pos.mpr ht
  have h2 : t⁻¹ < 1 := (inv_lt_one₀ ht).mpr (by dsimp [t]; linarith [inv_pos.mpr pos])
  have h3 : t⁻¹ < h I V V := by
    rw [← one_div]
    apply (div_lt_iff₀ ht).mpr
    dsimp [t]
    rw [mul_add, mul_inv_cancel₀ (ne_of_gt pos)]
    linarith
  nlinarith

end OMA.P_mo_326228

open OMA.P_mo_326228

theorem OMA.solution : type_of% @OMA.S_mo_326228.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hb : b ≠ 0 := by intro e; have := congrArg Fin.val e; simp [b] at this
  constructor
  · apply bad b hb
    intro V _ hv
    obtain ⟨i, j, hij⟩ : ∃ i j, V i j ≠ 0 := by
      by_contra! H
      exact hv (funext fun i => funext (H i))
    unfold gl
    change 0 < ∑ i, ∑ j, (((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * Matrix.of V) i j) *
      (((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ * Matrix.of V) i j)
    simp only [inv_one, one_mul, Matrix.of_apply]
    exact Finset.sum_pos' (fun k _ => Finset.sum_nonneg (fun l _ => mul_self_nonneg _))
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun l _ => mul_self_nonneg _) ⟨j, Finset.mem_univ _, mul_self_pos.mpr hij⟩⟩
  · intro h hh
    apply bad b hb h
    intro V ht hv
    apply hh I V _ _ hv
    · change (1 : Matrix (Fin n) (Fin n) ℝ).transpose * 1 = 1
      simp
    · change (1 : Matrix (Fin n) (Fin n) ℝ).transpose * Matrix.of V + (Matrix.of V).transpose * 1 = 0
      simpa [add_comm] using ht
