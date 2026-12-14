import OMAStatements.S_mo_60373

open OMA.S_mo_60373
open MvPolynomial MeasureTheory Set Filter Topology
open scoped BigOperators

namespace OMA.P_mo_60373

noncomputable def row {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ j, eval x (pderiv j p) • ContinuousLinearMap.proj j

lemma row_apply {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x v : Fin n → ℂ) :
    row p x v = ∑ j, eval x (pderiv j p) * v j := by
  simp [row, ContinuousLinearMap.sum_apply, smul_eq_mul]

lemma eval_deriv {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    HasFDerivAt (fun v => eval v p) (row p x) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfun : (fun v : Fin n → ℂ => eval v (C a)) = fun _ => a := by
      funext v; simp
    have hrow : row (C a) x = 0 := by
      ext v; simp [row_apply, pderiv_C]
    rw [hfun, hrow]
    exact hasFDerivAt_const (x := x) a
  | add p q hp hq =>
    have hfun : (fun v : Fin n → ℂ => eval v (p + q)) =
        (fun v => eval v p) + (fun v => eval v q) := by
      funext v; simp
    have hrow : row (p + q) x = row p x + row q x := by
      ext v
      simp [row_apply, add_mul, Finset.sum_add_distrib]
    rw [hfun, hrow]
    exact hp.add hq
  | mul_X p k hp =>
    have hfun : (fun v : Fin n → ℂ => eval v (p * X k)) =
        (fun v => eval v p) * (fun v => v k) := by
      funext v; simp
    have hrow : row (p * X k) x =
        eval x p • ContinuousLinearMap.proj k + x k • row p x := by
      ext v
      simp only [row_apply, pderiv_mul, map_add, map_mul, eval_X,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      simp [pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib,
        mul_assoc, mul_left_comm, mul_comm]
      simp_rw [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
      simp [mul_left_comm, add_comm]
    rw [hfun, hrow]
    exact hp.mul (hasFDerivAt_apply k x)

noncomputable def deriv {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (ContinuousLinearMap.pi fun i => row (f i) x).restrictScalars ℝ

lemma deriv_apply {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x v : Fin n → ℂ) (i : Fin n) :
    deriv f x v i = ∑ j, eval x (pderiv j (f i)) * v j := by
  simp [deriv, row_apply]

lemma family_deriv {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    HasFDerivAt (fun v i => eval v (f i)) (deriv f x) x :=
  (hasFDerivAt_pi.mpr fun i => eval_deriv (f i) x).restrictScalars ℝ

lemma regular {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) :
    ∃ c : Fin n → ℂ, ∀ x : Fin n → ℂ, (fun i => eval x (f i)) = c →
      (deriv f x).det ≠ 0 := by
  let E := Fin n → ℂ
  let F : E → E := fun x i => eval x (f i)
  let s : Set E := {x | (deriv f x).det = 0}
  let μ : Measure E := (Module.finBasis ℝ E).addHaar
  have hμ : μ (F '' s) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x _ => (family_deriv f x).hasFDerivWithinAt) (fun x hx => hx)
  have hne : F '' s ≠ univ := by
    intro h
    rw [h] at hμ
    exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) hμ
  obtain ⟨c, hc⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  exact ⟨c, fun x hx hd => hc ⟨x, hd, hx⟩⟩

lemma outside {σ τ : Type*} (g : σ → τ) (k : τ) (p : MvPolynomial σ ℂ)
    (h : ∀ j, g j ≠ k) : pderiv k (rename g p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro hk
  obtain ⟨j, _, hj⟩ := mem_vars_rename g p hk
  exact h j hj

noncomputable def lin {n : ℕ} (c : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ j, C (-c j) * X j

lemma lin_deriv {n : ℕ} (c : Fin n → ℂ) (i : Fin n) :
    pderiv i (lin c) = C (-c i) := by
  classical
  simp [lin, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply]

lemma crit_y {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ)
    (z : Fin n ⊕ Fin n → ℂ) (hz : z ∈ critSet f (lin c)) :
    (fun i => eval (z ∘ Sum.inl) (f i)) = c := by
  classical
  funext i
  have h := hz (Sum.inr i)
  simp [ftilde, map_sum, pderiv_mul, outside Sum.inl (Sum.inr i) _ (fun _ => by simp),
    pderiv_rename Sum.inr_injective, lin_deriv, pderiv_X, Pi.single_apply, eval_rename] at h
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)

lemma crit_x {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ)
    (z : Fin n ⊕ Fin n → ℂ) (hz : z ∈ critSet f (lin c)) (j : Fin n) :
    ∑ i, eval (z ∘ Sum.inl) (pderiv j (f i)) * z (Sum.inr i) = 0 := by
  classical
  have h := hz (Sum.inl j)
  simpa [ftilde, map_sum, pderiv_mul, outside Sum.inr (Sum.inl j) _ (fun _ => by simp),
    pderiv_rename Sum.inl_injective, eval_rename, mul_comm] using h

lemma crit_zero {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (c : Fin n → ℂ)
    (z : Fin n ⊕ Fin n → ℂ) (hz : z ∈ critSet f (lin c))
    (hd : (deriv f (z ∘ Sum.inl)).det ≠ 0) (i : Fin n) : z (Sum.inr i) = 0 := by
  classical
  let e := (deriv f (z ∘ Sum.inl)).toContinuousLinearEquivOfDetNeZero hd
  obtain ⟨v, hv⟩ := e.surjective (Pi.single i (1 : ℂ))
  have hv' : deriv f (z ∘ Sum.inl) v = Pi.single i (1 : ℂ) := hv
  calc
    z (Sum.inr i) = ∑ k, (Pi.single i (1 : ℂ) : Fin n → ℂ) k * z (Sum.inr k) := by simp [Pi.single_apply]
    _ = ∑ k, (∑ j, eval (z ∘ Sum.inl) (pderiv j (f k)) * v j) * z (Sum.inr k) := by
      rw [← hv']; simp [deriv_apply]
    _ = ∑ j, (∑ k, eval (z ∘ Sum.inl) (pderiv j (f k)) * z (Sum.inr k)) * v j := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      ext j
      congr 1
      ext k
      ring
    _ = 0 := by simp [crit_x f c z hz]

end OMA.P_mo_60373

open OMA.P_mo_60373

theorem OMA.solution : type_of% @OMA.S_mo_60373.main := by
  classical
  intro n f _ _
  obtain ⟨c, hc⟩ := regular f
  refine ⟨lin c, by simp [lin], ?_⟩
  intro z hz
  have hd := hc (z ∘ Sum.inl) (crit_y f c z hz)
  have hi : ∃ K, AntilipschitzWith K (deriv f (z ∘ Sum.inl)) :=
    ⟨_, ((deriv f (z ∘ Sum.inl)).toContinuousLinearEquivOfDetNeZero hd).antilipschitz⟩
  have he := (family_deriv f (z ∘ Sum.inl)).eventually_ne (c := c) hi
  have he' := eventually_nhdsWithin_iff.mp he
  have hcont : Continuous (fun w : Fin n ⊕ Fin n → ℂ => w ∘ Sum.inl) :=
    continuous_pi fun i => continuous_apply (Sum.inl i)
  refine ⟨{w | w ∘ Sum.inl ≠ z ∘ Sum.inl → (fun i => eval (w ∘ Sum.inl) (f i)) ≠ c}, ?_, ?_⟩
  · have hV : {x : Fin n → ℂ | x ≠ z ∘ Sum.inl → (fun i => eval x (f i)) ≠ c} ∈ 𝓝 (z ∘ Sum.inl) :=
      he'.mono fun x hx h => hx (by simpa using h)
    exact hcont.continuousAt.preimage_mem_nhds hV
  · intro w hw hwc
    have hx : w ∘ Sum.inl = z ∘ Sum.inl := by
      by_contra h
      exact hw h (crit_y f c w hwc)
    funext k
    cases k with
    | inl i => exact congrFun hx i
    | inr i =>
      rw [crit_zero f c w hwc (hc _ (crit_y f c w hwc)), crit_zero f c z hz hd]
