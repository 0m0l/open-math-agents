import OMAStatements.S_mo_424795

/-!
Proof for Guido Li's question. Diagonalize the deterministic shift and
spread out its eigenvalues in their existing order. A whole operator-norm
ball around this correction works by a nearbyEigenvalue estimate and finite
counting. The GUE density on that ball has a uniform positive lower bound.
-/

-- Credit: @fallen-blossom

open MeasureTheory Metric InnerProductSpace OMA.S_mo_424795
open scoped ENNReal

variable {n : ℕ}

private theorem symmOp (T : Herm n) : T.val.toLinearMap.IsSymmetric :=
  IsSelfAdjoint.isSymmetric (show IsSelfAdjoint T.val from T.property)

private noncomputable def basisOf (T : Herm n) : OrthonormalBasis (Fin n) ℂ (Vec n) :=
  (symmOp T).eigenvectorBasis finrank_euclideanSpace_fin

private theorem eig_apply (T : Herm n) (i : Fin n) :
    T.val (basisOf T i) = (eig T i : ℂ) • basisOf T i :=
  (symmOp T).apply_eigenvectorBasis finrank_euclideanSpace_fin i

private theorem coordinates (T : Herm n) (v : Vec n) (i : Fin n) :
    (basisOf T).repr (T.val v) i = (eig T i : ℂ) * (basisOf T).repr v i :=
  (symmOp T).eigenvectorBasis_apply_self_apply finrank_euclideanSpace_fin v i

private theorem parseval (T : Herm n) (v : Vec n) :
    (∑ i, ‖(basisOf T).repr v i‖ ^ 2) = ‖v‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]

private theorem nearbyEigenvalue (T : Herm n) (v : Vec n) (t r : ℝ)
    (hv : ‖v‖ = 1) (hr : 0 < r) (h : ‖T.val v - (t : ℂ) • v‖ < r) :
    ∃ i, |eig T i - t| < r := by
  by_contra! far
  have hlarge : r ^ 2 * ‖v‖ ^ 2 ≤ ‖T.val v - (t : ℂ) • v‖ ^ 2 := by
    rw [← parseval T v, ← parseval T (T.val v - (t : ℂ) • v), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have heq : (basisOf T).repr (T.val v - (t : ℂ) • v) i =
        ((eig T i : ℂ) - (t : ℂ)) * (basisOf T).repr v i := by
      rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, coordinates, smul_eq_mul,
        sub_mul]
    rw [heq, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (far i) _) (sq_nonneg _)
  rw [hv, one_pow, mul_one] at hlarge
  exact (not_lt_of_ge hlarge) (pow_lt_pow_left₀ h (norm_nonneg _) (by decide))

private theorem packing (T : Herm n) (s r : ℝ) (hs : 0 < s) (hr : 0 < r)
    (t : Fin n → ℝ) (hsep : ∀ i j, i ≠ j → s + 2*r ≤ |t i - t j|)
    (u : Fin n → Vec n) (hu : ∀ i, ‖u i‖ = 1)
    (h : ∀ i, ‖T.val (u i) - (t i : ℂ) • u i‖ < r) :
    ENNReal.ofReal s ≤ gap T := by
  choose f hf using fun i => nearbyEigenvalue T (u i) (t i) r (hu i) hr (h i)
  have sep (i j : Fin n) (hij : i ≠ j) : s ≤ |eig T (f i) - eig T (f j)| := by
    have hi := hf i
    rw [abs_sub_comm] at hi
    linarith [hsep i j hij, hf j, abs_sub_le (t i) (eig T (f i)) (t j),
      abs_sub_le (eig T (f i)) (eig T (f j)) (t j)]
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hz := sep i j hn
    rw [he, sub_self, abs_zero] at hz
    exact hs.not_ge hz
  have hsur := Finite.surjective_of_injective hinj
  refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_
  obtain ⟨k, rfl⟩ := hsur i
  obtain ⟨l, rfl⟩ := hsur j
  exact ENNReal.ofReal_le_ofReal (sep k l (fun e => hij (congrArg f e)))

private theorem protectedGap (U V : Herm n) (s r : ℝ) (hs : 0 < s) (hr : 0 < r)
    (t : Fin n → ℝ) (hsep : ∀ i j, i ≠ j → s + 2*r ≤ |t i - t j|)
    (u : Fin n → Vec n) (hu : ∀ i, ‖u i‖ = 1)
    (heig : ∀ i, U.val (u i) = (t i : ℂ) • u i)
    (hd : dist V U < r) : ENNReal.ofReal s ≤ gap V := by
  apply packing V s r hs hr t hsep u hu
  intro i
  rw [← heig i]
  change ‖(V.val - U.val) (u i)‖ < r
  refine lt_of_le_of_lt ((V.val - U.val).le_opNorm _) ?_
  rw [hu, mul_one]
  rw [dist_eq_norm] at hd
  exact hd

private theorem gap_lsc : LowerSemicontinuous (gap (n := n)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  apply Metric.isOpen_iff.mpr
  intro T hT
  change a < gap T at hT
  obtain ⟨b, hab, hb⟩ := exists_between hT
  have ha' : a ≠ ∞ := (lt_of_lt_of_le hab le_top).ne
  have hb' : b ≠ ∞ := (lt_of_lt_of_le hb le_top).ne
  have hlt := (ENNReal.toReal_lt_toReal ha' hb').mpr hab
  let s := (a.toReal + b.toReal) / 2
  let r := (b.toReal - a.toReal) / 4
  have hr : 0 < r := by unfold r; linarith
  have hs : a.toReal < s := by unfold s; linarith
  have hs' := lt_of_le_of_lt ENNReal.toReal_nonneg hs
  have sep : ∀ i j, i ≠ j → s + 2*r ≤ |eig T i - eig T j| := by
    intro i j hij
    have hh : b ≤ ENNReal.ofReal |eig T i - eig T j| :=
      hb.le.trans (iInf_le_of_le i (iInf_le_of_le j (iInf_le_of_le hij le_rfl)))
    rw [← ENNReal.ofReal_toReal hb', ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at hh
    unfold s r
    linarith
  refine ⟨r, hr, ?_⟩
  intro V hV
  exact ((ENNReal.lt_ofReal_iff_toReal_lt ha').mpr hs).trans_le
    (protectedGap T V s r hs' hr _ sep (basisOf T) (basisOf T).norm_eq_one
      (eig_apply T) hV)

private theorem diagBound (T : Herm n) (u : OrthonormalBasis (Fin n) ℂ (Vec n))
    (w : Fin n → ℝ) (hw : ∀ i, T.val (u i) = w i • u i)
    (R : ℝ) (hR : 0 ≤ R) (h : ∀ i, |w i| ≤ R) : ‖T‖ ≤ R := by
  change ‖T.val‖ ≤ R
  apply T.val.opNorm_le_bound hR
  intro v
  apply le_of_sq_le_sq _ (mul_nonneg hR (norm_nonneg _))
  rw [mul_pow, ← u.sum_sq_norm_inner_right (T.val v),
    ← u.sum_sq_norm_inner_right v, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have sym : inner ℂ (u i) (T.val v) = inner ℂ (T.val (u i)) v :=
    (symmOp T (u i) v).symm
  rw [sym, hw i, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) _) (sq_nonneg _)

private theorem goodBall (A : Herm n) (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    ∃ Q : Herm n, ‖Q‖ ≤ ((n : ℝ) / 2) * (s + 2*r) ∧
      ∀ B ∈ ball Q r, ENNReal.ofReal s ≤ gap (A + B) := by
  let d := s + 2*r
  have hd : 0 < d := by unfold d; linarith
  let w (i : Fin n) := ((n : ℝ)/2 - i.val) * d
  let u := basisOf A
  let M (i : Fin n) : Vec n →L[ℂ] Vec n := w i • rankOne ℂ (u i) (u i)
  have self : IsSelfAdjoint (∑ i, M i) := by
    change ContinuousLinearMap.adjoint (∑ i, M i) = ∑ i, M i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold M
    rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, adjoint_rankOne]
  let Q : Herm n := ⟨∑ i, M i, self⟩
  have hQ (i) : Q.val (u i) = w i • u i := by
    change (∑ j, M j) (u i) = _
    rw [sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [M, rankOne_apply]
    · intro j _ hji
      simp [M, rankOne_apply, u.inner_eq_zero hji]
  refine ⟨Q, ?_, ?_⟩
  · apply diagBound Q u w hQ _ (by positivity)
    intro i
    have hi : (i.val : ℝ) ≤ n := Nat.cast_le.mpr i.isLt.le
    unfold w
    rw [abs_mul, abs_of_pos hd]
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) i.val]⟩
  · let t (i : Fin n) := eig A i + w i
    have sorted : Antitone (eig A) :=
      (symmOp A).eigenvalues_antitone finrank_euclideanSpace_fin
    have step (i j : Fin n) (h : i < j) : d ≤ t i - t j := by
      have hnat : i.val + 1 ≤ j.val := h
      have hreal : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hnat
      unfold t w
      linarith [sorted h.le, mul_le_mul_of_nonneg_right hreal hd.le]
    have sep : ∀ i j, i ≠ j → d ≤ |t i - t j| := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact (step i j h).trans (le_abs_self _)
      · rw [abs_sub_comm]
        exact (step j i h).trans (le_abs_self _)
    have heig (i) : (A + Q).val (u i) = (t i : ℂ) • u i := by
      change A.val (u i) + Q.val (u i) = _
      rw [hQ, show A.val (u i) = (eig A i : ℂ) • u i from eig_apply A i]
      simp only [t, Complex.ofReal_add, add_smul, Complex.coe_smul]
    intro B hB
    apply protectedGap (A + Q) (A + B) s r hs hr t sep u u.norm_eq_one heig
    rw [dist_add_left]
    exact hB

private theorem localMass [MeasurableSpace (Herm n)] [BorelSpace (Herm n)]
    (m : Measure (Herm n)) [m.IsAddHaarMeasure] (β c s r : ℝ) (hβ : 0 < β)
    (hc : 0 < c)
    (Q : Herm n) (hQ : ‖Q‖ ≤ ((n : ℝ) / 2) * (s + 2*r)) :
    bound m β c s r ≤ gue m β c (ball Q r) := by
  let R : ℝ := ((n : ℝ) / 2) * (s + 2*r) + r
  have eBound (B : Herm n) (hB : B ∈ ball Q r) : energy B ≤ (n : ℝ) * R^2 := by
    have hdist : ‖Q - B‖ < r := by
      have hdist : dist Q B < r := by rw [dist_comm]; exact hB
      rw [dist_eq_norm] at hdist
      exact hdist
    have hn : ‖B‖ ≤ R := (norm_le_norm_add_norm_sub Q B).trans (add_le_add hQ hdist.le)
    unfold energy
    calc
      _ ≤ ∑ _i : Fin n, R^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        refine (B.val.le_opNorm _).trans ?_
        simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
        exact hn
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold bound gue
  rw [← m.addHaar_ball_center Q r, ← setLIntegral_const,
    withDensity_apply _ measurableSet_ball]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := m) (measurableSet_ball (x := Q) (ε := r))] with B hB
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (eBound B hB) (neg_nonpos.mpr hβ.le)

theorem OMA.solution : type_of% @OMA.S_mo_424795.main := by
  intro n _ _ _ m _ β c s r hβ hc hs hr
  constructor
  · exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos hc (Real.exp_pos _))).ne'
      (Metric.measure_ball_pos m 0 hr).ne'
  intro A
  have hmeas : Measurable (fun B => gap (A + B)) :=
    gap_lsc.measurable.comp (continuous_const.add continuous_id).measurable
  obtain ⟨Q, hQ, hall⟩ := goodBall A s r hs hr
  let E := {B | ENNReal.ofReal s ≤ gap (A + B)}
  have hprob : bound m β c s r ≤ gue m β c E :=
    (localMass m β c s r hβ hc Q hQ).trans (measure_mono fun B hB => hall B hB)
  refine ⟨hmeas, hprob, ?_⟩
  calc
    _ ≤ ENNReal.ofReal s * gue m β c E := mul_le_mul_right hprob _
    _ = ∫⁻ _B in E, ENNReal.ofReal s ∂gue m β c := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ B in E, gap (A + B) ∂gue m β c := setLIntegral_mono hmeas fun _ h => h
    _ ≤ _ := setLIntegral_le_lintegral _ _

