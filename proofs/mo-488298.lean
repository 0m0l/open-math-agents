import OMAStatements.S_mo_488298

open scoped unitInterval

namespace OMA.S_mo_488298_Proof

universe u

private noncomputable def circleRetractY (y t : ℝ) : ℝ :=
  (max (y - t / 2) 0 - max (-y - t / 2) 0) / (1 - t / 2)

private lemma circleRetractY_mem {y t : ℝ} (hy : |y| ≤ 1) (ht1 : t ≤ 1) :
    |circleRetractY y t| ≤ 1 := by
  have hden : 0 < 1 - t / 2 := by linarith
  have hy1 : -1 ≤ y := (abs_le.mp hy).1
  have hy2 : y ≤ 1 := (abs_le.mp hy).2
  unfold circleRetractY
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  constructor
  · have h1 : 0 ≤ max (y - t / 2) 0 := le_max_right _ _
    have h2 : max (-y - t / 2) 0 ≤ 1 - t / 2 := max_le (by linarith) (by linarith)
    linarith
  · have h1 : max (y - t / 2) 0 ≤ 1 - t / 2 := max_le (by linarith) (by linarith)
    have h2 : 0 ≤ max (-y - t / 2) 0 := le_max_right _ _
    linarith

private lemma circleRetractY_eq_zero_of_abs_le {y t : ℝ} (h : |y| ≤ t / 2) :
    circleRetractY y t = 0 := by
  have hy1 : -t / 2 ≤ y := by linarith [(abs_le.mp h).1]
  have hy2 : y ≤ t / 2 := (abs_le.mp h).2
  unfold circleRetractY
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  simp

private lemma circleRetractY_zero (y : ℝ) : circleRetractY y 0 = y := by
  unfold circleRetractY
  simp only [zero_div, sub_zero, div_one]
  by_cases hy : 0 ≤ y
  · rw [max_eq_left hy, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, neg_neg]

private lemma circleRetractY_abs_one {y t : ℝ} (hy : |y| = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    circleRetractY y t = y := by
  have hden : 1 - t / 2 ≠ 0 := by linarith
  unfold circleRetractY
  rcases eq_or_eq_neg_of_abs_eq hy with rfl | rfl
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), sub_zero, div_self hden]
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), zero_sub, neg_neg, neg_div, div_self hden]

private noncomputable def circleRetractComplex (p : Circle × I) : ℂ :=
  let z : ℂ := (p.1 : ℂ)
  let t : ℝ := (p.2 : ℝ)
  let y' : ℝ := circleRetractY z.im t
  if 0 ≤ z.re then
    ⟨Real.sqrt (1 - y' ^ 2), y'⟩
  else
    z

private lemma norm_circleRetractComplex (p : Circle × I) : ‖circleRetractComplex p‖ = 1 := by
  unfold circleRetractComplex
  dsimp only
  split_ifs with hre
  · have hnorm : ‖(p.1 : ℂ)‖ = 1 := Circle.norm_coe p.1
    have him : |(p.1 : ℂ).im| ≤ 1 := by
      simpa [hnorm] using Complex.abs_im_le_norm (p.1 : ℂ)
    have hy' : |circleRetractY (p.1 : ℂ).im (p.2 : ℝ)| ≤ 1 :=
      circleRetractY_mem him p.2.2.2
    have hsq : circleRetractY (p.1 : ℂ).im (p.2 : ℝ) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (circleRetractY (p.1 : ℂ).im (p.2 : ℝ)), abs_nonneg (circleRetractY (p.1 : ℂ).im (p.2 : ℝ))]
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Real.mul_self_sqrt (sub_nonneg.mpr hsq)]
    have : 1 - circleRetractY (p.1 : ℂ).im (p.2 : ℝ) ^ 2 +
        circleRetractY (p.1 : ℂ).im (p.2 : ℝ) * circleRetractY (p.1 : ℂ).im (p.2 : ℝ) = 1 := by ring
    rw [this, Real.sqrt_one]
  · exact Circle.norm_coe p.1

private lemma continuous_circleRetractY :
    Continuous (fun p : Circle × I => circleRetractY (p.1 : ℂ).im (p.2 : ℝ)) := by
  unfold circleRetractY
  have him : Continuous (fun p : Circle × I => (p.1 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous (fun p : Circle × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.div ?_ (continuous_const.sub (ht.div_const 2)) (fun p => by linarith [p.2.2.2])
  exact ((him.sub (ht.div_const 2)).max continuous_const).sub
    ((him.neg.sub (ht.div_const 2)).max continuous_const)

private lemma continuous_circleRetractComplex : Continuous circleRetractComplex := by
  unfold circleRetractComplex
  have hre : Continuous (fun p : Circle × I => (p.1 : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  have hy' := continuous_circleRetractY
  have h1 : Continuous (fun p : Circle × I =>
      (⟨Real.sqrt (1 - circleRetractY (p.1 : ℂ).im (p.2 : ℝ) ^ 2),
        circleRetractY (p.1 : ℂ).im (p.2 : ℝ)⟩ : ℂ)) := by
    have h1' : Continuous (fun p : Circle × I =>
        ((Real.sqrt (1 - circleRetractY (p.1 : ℂ).im (p.2 : ℝ) ^ 2) : ℝ) : ℂ) +
          ((circleRetractY (p.1 : ℂ).im (p.2 : ℝ) : ℝ) : ℂ) * Complex.I) := by
      refine (Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp (continuous_const.sub (hy'.pow 2)))).add
        ((Complex.continuous_ofReal.comp hy').mul continuous_const)
    refine h1'.congr (fun p => ?_)
    apply Complex.ext <;> simp
  have h2 : Continuous (fun p : Circle × I => (p.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  refine Continuous.if_le h1 h2 continuous_const hre (fun p hp => ?_)
  have hre0 : (p.1 : ℂ).re = 0 := hp.symm
  have hnorm : ‖(p.1 : ℂ)‖ = 1 := Circle.norm_coe p.1
  have hsq : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
    have hns : Complex.normSq (p.1 : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [Complex.normSq_apply] at hns
    linarith
  have habs : |(p.1 : ℂ).im| = 1 := by
    rw [hre0] at hsq
    have : (p.1 : ℂ).im ^ 2 = 1 := by linarith
    exact sq_eq_one_iff.mp this |>.elim (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  have hy'eq : circleRetractY (p.1 : ℂ).im (p.2 : ℝ) = (p.1 : ℂ).im :=
    circleRetractY_abs_one habs p.2.2.1 p.2.2.2
  apply Complex.ext
  · simp only [hy'eq, hre0]
    have : 1 - (p.1 : ℂ).im ^ 2 = 0 := by rw [hre0] at hsq; linarith
    rw [this, Real.sqrt_zero]
  · simp only [hy'eq]

private noncomputable def circleRetractT (p : Circle × I) : ℝ :=
  if 0 ≤ (p.1 : ℂ).re then max ((p.2 : ℝ) - 2 * |(p.1 : ℂ).im|) 0 else 0

private lemma circleRetractT_mem (p : Circle × I) : circleRetractT p ∈ I := by
  unfold circleRetractT
  split_ifs
  · exact ⟨le_max_right _ _, max_le (by linarith [p.2.2.2, abs_nonneg (p.1 : ℂ).im]) zero_le_one⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma continuous_circleRetractT : Continuous circleRetractT := by
  unfold circleRetractT
  have hre : Continuous (fun p : Circle × I => (p.1 : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  have him : Continuous (fun p : Circle × I => (p.1 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous (fun p : Circle × I => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.if_le ((ht.sub (continuous_const.mul him.abs)).max continuous_const)
    continuous_const continuous_const hre (fun p hp => ?_)
  have hre0 : (p.1 : ℂ).re = 0 := hp.symm
  have hnorm : ‖(p.1 : ℂ)‖ = 1 := Circle.norm_coe p.1
  have hsq : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
    have hns : Complex.normSq (p.1 : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [Complex.normSq_apply] at hns
    linarith
  have habs : |(p.1 : ℂ).im| = 1 := by
    rw [hre0] at hsq
    have : (p.1 : ℂ).im ^ 2 = 1 := by linarith
    exact sq_eq_one_iff.mp this |>.elim (fun h => by rw [h, abs_one]) (fun h => by rw [h, abs_neg, abs_one])
  rw [habs]
  exact max_eq_right (by linarith [p.2.2.2])

private noncomputable def circleRetract : C(Circle × I, Circle × I) where
  toFun p := (⟨circleRetractComplex p,
    by change circleRetractComplex p ∈ Metric.sphere (0 : ℂ) 1
       rw [mem_sphere_zero_iff_norm]
       exact norm_circleRetractComplex p⟩,
    ⟨circleRetractT p, circleRetractT_mem p⟩)
  continuous_toFun :=
    (continuous_circleRetractComplex.subtype_mk (fun p => by
      change circleRetractComplex p ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm]
      exact norm_circleRetractComplex p)).prodMk
      (continuous_circleRetractT.subtype_mk circleRetractT_mem)

private lemma circleRetract_zero (z : Circle) : circleRetract (z, 0) = (z, 0) := by
  ext
  · change circleRetractComplex (z, 0) = (z : ℂ)
    unfold circleRetractComplex
    dsimp only [Set.Icc.coe_zero]
    split_ifs with hre
    · rw [circleRetractY_zero]
      have hnorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have hns : Complex.normSq (z : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
        rw [Complex.normSq_apply] at hns
        linarith
      apply Complex.ext
      · simp only
        have : 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 := by linarith
        rw [this, Real.sqrt_sq hre]
      · rfl
    · rfl
  · change circleRetractT (z, 0) = 0
    unfold circleRetractT
    dsimp only [Set.Icc.coe_zero]
    split_ifs
    · exact max_eq_right (by linarith [abs_nonneg (z : ℂ).im])
    · rfl

private lemma circleRetract_one (t : I) : circleRetract (1, t) = (1, t) := by
  ext
  · change circleRetractComplex (1, t) = (1 : ℂ)
    unfold circleRetractComplex
    simp only [Circle.coe_one, Complex.one_re, zero_le_one, ↓reduceIte, Complex.one_im]
    rw [circleRetractY_eq_zero_of_abs_le (by rw [abs_zero]; linarith [t.2.1])]
    apply Complex.ext <;> simp
  · change circleRetractT (1, t) = (t : ℝ)
    unfold circleRetractT
    simp only [Circle.coe_one, Complex.one_re, zero_le_one, ↓reduceIte, Complex.one_im,
      abs_zero, mul_zero, sub_zero]
    exact max_eq_left t.2.1

private lemma circleRetract_range (p : Circle × I) :
    (circleRetract p).2 = 0 ∨ (circleRetract p).1 = 1 := by
  by_cases hre : 0 ≤ (p.1 : ℂ).re
  · by_cases h : |(p.1 : ℂ).im| ≤ (p.2 : ℝ) / 2
    · right
      ext
      change circleRetractComplex p = (1 : ℂ)
      unfold circleRetractComplex
      simp only [hre, ↓reduceIte]
      rw [circleRetractY_eq_zero_of_abs_le h]
      apply Complex.ext <;> simp
    · left
      ext
      change circleRetractT p = 0
      unfold circleRetractT
      simp only [hre, ↓reduceIte]
      exact max_eq_right (by linarith)
  · left
    ext
    change circleRetractT p = 0
    unfold circleRetractT
    simp only [hre, ↓reduceIte]

private noncomputable def intervalRetract : C(I × I, I × I) where
  toFun p :=
    (⟨max ((p.1 : ℝ) - (p.2 : ℝ)) 0,
        le_max_right _ _, max_le (by linarith [p.1.2.2, p.2.2.1]) zero_le_one⟩,
     ⟨max ((p.2 : ℝ) - (p.1 : ℝ)) 0,
        le_max_right _ _, max_le (by linarith [p.2.2.2, p.1.2.1]) zero_le_one⟩)
  continuous_toFun := by
    have h1 : Continuous (fun p : I × I => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun p : I × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    exact (((h1.sub h2).max continuous_const).subtype_mk _).prodMk
      (((h2.sub h1).max continuous_const).subtype_mk _)

private lemma intervalRetract_zero_snd (s : I) : intervalRetract (s, 0) = (s, 0) := by
  ext
  · change max ((s : ℝ) - 0) 0 = (s : ℝ)
    rw [sub_zero, max_eq_left s.2.1]
  · change max (0 - (s : ℝ)) 0 = 0
    exact max_eq_right (by linarith [s.2.1])

private lemma intervalRetract_zero_fst (t : I) : intervalRetract (0, t) = (0, t) := by
  ext
  · change max (0 - (t : ℝ)) 0 = 0
    exact max_eq_right (by linarith [t.2.1])
  · change max ((t : ℝ) - 0) 0 = (t : ℝ)
    rw [sub_zero, max_eq_left t.2.1]

private lemma intervalRetract_range (p : I × I) :
    (intervalRetract p).2 = 0 ∨ (intervalRetract p).1 = 0 := by
  by_cases h : (p.1 : ℝ) ≤ (p.2 : ℝ)
  · right
    ext
    change max ((p.1 : ℝ) - (p.2 : ℝ)) 0 = 0
    exact max_eq_right (by linarith)
  · left
    ext
    change max ((p.2 : ℝ) - (p.1 : ℝ)) 0 = 0
    exact max_eq_right (by linarith)

private noncomputable def prodRetract : C((Circle × I) × I, (Circle × I) × I) where
  toFun p :=
    let q1 := circleRetract (p.1.1, p.2)
    let q2 := intervalRetract (p.1.2, q1.2)
    ((q1.1, q2.1), q2.2)
  continuous_toFun := by
    have hq1 : Continuous (fun p : (Circle × I) × I => circleRetract (p.1.1, p.2)) :=
      circleRetract.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hq2 : Continuous (fun p : (Circle × I) × I =>
        intervalRetract (p.1.2, (circleRetract (p.1.1, p.2)).2)) :=
      intervalRetract.continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp hq1))
    exact ((continuous_fst.comp hq1).prodMk (continuous_fst.comp hq2)).prodMk
      (continuous_snd.comp hq2)

private lemma prodRetract_zero (x : Circle × I) : prodRetract (x, 0) = (x, 0) := by
  change (( (circleRetract (x.1, 0)).1, (intervalRetract (x.2, (circleRetract (x.1, 0)).2)).1 ),
    (intervalRetract (x.2, (circleRetract (x.1, 0)).2)).2) = (x, 0)
  rw [circleRetract_zero, intervalRetract_zero_snd]

private lemma prodRetract_base (t : I) : prodRetract ((1, 0), t) = ((1, 0), t) := by
  change (( (circleRetract (1, t)).1, (intervalRetract (0, (circleRetract (1, t)).2)).1 ),
    (intervalRetract (0, (circleRetract (1, t)).2)).2) = ((1, 0), t)
  rw [circleRetract_one, intervalRetract_zero_fst]

private lemma prodRetract_range (p : (Circle × I) × I) :
    (prodRetract p).2 = 0 ∨ (prodRetract p).1 = (1, 0) := by
  rcases circleRetract_range (p.1.1, p.2) with h1 | h1
  · left
    change (intervalRetract (p.1.2, (circleRetract (p.1.1, p.2)).2)).2 = 0
    rw [h1, intervalRetract_zero_snd]
  · rcases intervalRetract_range (p.1.2, (circleRetract (p.1.1, p.2)).2) with h2 | h2
    · left
      exact h2
    · right
      exact Prod.ext h1 h2

private lemma normalSpace_ulift_prod : NormalSpace (ULift.{u, 0} (Circle × I)) :=
  Homeomorph.ulift.{u, 0}.isClosedEmbedding.normalSpace

private theorem main_proof :
    ¬ (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (A : Set X) (a : X),
      a ∈ A → IsClosed ({a} : Set X) →
      (∃ r : ContinuousMap (X × unitInterval) (X × unitInterval),
        (∀ x : X, r (x, 0) = (x, 0)) ∧
        (∀ t : unitInterval, r (a, t) = (a, t)) ∧
        (∀ z : X × unitInterval, (r z).2 = 0 ∨ (r z).1 = a)) →
      (∃ H : ContinuousMap (X × unitInterval) X,
        (∀ x : X, H (x, 0) = x) ∧ (∀ x : X, H (x, 1) ∈ A)) →
      ∃ K : ContinuousMap (X × unitInterval) X,
        (∀ x : X, K (x, 0) = x) ∧ (∀ x : X, K (x, 1) ∈ A) ∧
        (∀ t : unitInterval, K (a, t) = a)) := by
  intro hall
  let X := ULift.{u, 0} (Circle × I)
  let : NormalSpace X := normalSpace_ulift_prod.{u}
  let a : X := ULift.up (1, 0)
  let A : Set X := {a} ∪ {x : X | x.down.2 = 1}
  have haA : a ∈ A := Or.inl rfl
  have haClosed : IsClosed ({a} : Set X) := isClosed_singleton
  have hr : ∃ r : C(X × I, X × I),
      (∀ x : X, r (x, 0) = (x, 0)) ∧
      (∀ t : I, r (a, t) = (a, t)) ∧
      (∀ z : X × I, (r z).2 = 0 ∨ (r z).1 = a) := by
    let r : C(X × I, X × I) :=
      { toFun := fun z => (ULift.up (prodRetract (z.1.down, z.2)).1, (prodRetract (z.1.down, z.2)).2)
        continuous_toFun := by
          have hp : Continuous (fun z : X × I => prodRetract (z.1.down, z.2)) :=
            prodRetract.continuous.comp ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd)
          exact (continuous_uliftUp.comp (continuous_fst.comp hp)).prodMk (continuous_snd.comp hp) }
    refine ⟨r, ?_, ?_, ?_⟩
    · intro x
      change (ULift.up (prodRetract (x.down, 0)).1, (prodRetract (x.down, 0)).2) = (x, 0)
      rw [prodRetract_zero]
    · intro t
      change (ULift.up (prodRetract ((1, 0), t)).1, (prodRetract ((1, 0), t)).2) = (a, t)
      rw [prodRetract_base]
    · intro z
      rcases prodRetract_range (z.1.down, z.2) with h | h
      · exact Or.inl h
      · right
        change ULift.up (prodRetract (z.1.down, z.2)).1 = ULift.up (1, 0)
        rw [h]
  have hH : ∃ H : C(X × I, X),
      (∀ x : X, H (x, 0) = x) ∧ (∀ x : X, H (x, 1) ∈ A) := by
    let H : C(X × I, X) :=
      { toFun := fun z => ULift.up (z.1.down.1,
          ⟨(1 - (z.2 : ℝ)) * (z.1.down.2 : ℝ) + (z.2 : ℝ),
            by nlinarith [z.1.down.2.2.1, z.2.2.1, z.2.2.2],
            by nlinarith [z.1.down.2.2.2, z.2.2.1, z.2.2.2]⟩)
        continuous_toFun := by
          have hz1 : Continuous (fun z : X × I => z.1.down.1) :=
            continuous_fst.comp (continuous_uliftDown.comp continuous_fst)
          have hz2 : Continuous (fun z : X × I => (z.1.down.2 : ℝ)) :=
            continuous_subtype_val.comp (continuous_snd.comp (continuous_uliftDown.comp continuous_fst))
          have ht : Continuous (fun z : X × I => (z.2 : ℝ)) :=
            continuous_subtype_val.comp continuous_snd
          exact continuous_uliftUp.comp
            (hz1.prodMk ((((continuous_const.sub ht).mul hz2).add ht).subtype_mk _)) }
    refine ⟨H, ?_, ?_⟩
    · intro x
      apply ULift.ext
      apply Prod.ext
      · rfl
      · ext
        change (1 - (0 : ℝ)) * (x.down.2 : ℝ) + 0 = (x.down.2 : ℝ)
        ring
    · intro x
      right
      ext
      change (1 - (1 : ℝ)) * (x.down.2 : ℝ) + 1 = 1
      ring
  obtain ⟨K, hK0, hK1, hKa⟩ := hall X A a haA haClosed hr hH
  -- Step 1: By connectedness of X, K (x, 1) = a for all x : X
  have hXconn : PreconnectedSpace X :=
    ⟨by
      rw [← Set.image_univ_of_surjective Homeomorph.ulift.{u, 0}.symm.surjective]
      exact isPreconnected_univ.image _ Homeomorph.ulift.{u, 0}.symm.continuous.continuousOn⟩
  have hK1_eq_a : ∀ x : X, K (x, 1) = a := by
    let φ : X → ℝ := fun x => ((K (x, 1)).down.2 : ℝ)
    have hφ_cont : Continuous φ :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_uliftDown.comp
        (K.continuous.comp (continuous_id.prodMk continuous_const))))
    have hφ_mem : ∀ x : X, φ x < 1 / 2 ∨ 1 / 2 < φ x := by
      intro x
      rcases hK1 x with hx | hx
      · left
        have hxa : K (x, 1) = a := Set.mem_singleton_iff.mp hx
        change ((K (x, 1)).down.2 : ℝ) < 1 / 2
        rw [hxa]
        dsimp [a]
        norm_num
      · right
        change 1 / 2 < ((K (x, 1)).down.2 : ℝ)
        rw [hx]
        norm_num
    have hφ_sub : Set.range φ ⊆ Set.Iio (1 / 2 : ℝ) ∪ Set.Ioi (1 / 2 : ℝ) := by
      rintro _ ⟨x, rfl⟩
      exact hφ_mem x
    have hφ_conn : IsPreconnected (Set.range φ) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image φ hφ_cont.continuousOn
    have hφ_a : (0 : ℝ) ∈ Set.range φ ∩ Set.Iio (1 / 2 : ℝ) := by
      refine ⟨⟨a, ?_⟩, by norm_num⟩
      change ((K (a, 1)).down.2 : ℝ) = 0
      rw [hKa 1]
      rfl
    have hφ_lt : Set.range φ ⊆ Set.Iio (1 / 2 : ℝ) :=
      hφ_conn.subset_left_of_subset_union isOpen_Iio isOpen_Ioi
        (Set.disjoint_iff.mpr fun y ⟨hy1, hy2⟩ => by linarith [Set.mem_Iio.mp hy1, Set.mem_Ioi.mp hy2])
        hφ_sub ⟨0, hφ_a⟩
    intro x
    rcases hK1 x with hx | hx
    · exact hx
    · exfalso
      have hlt : φ x < 1 / 2 := hφ_lt ⟨x, rfl⟩
      change ((K (x, 1)).down.2 : ℝ) < 1 / 2 at hlt
      rw [hx] at hlt
      norm_num at hlt
  -- Step 2: Construct null-homotopy of the identity loop on AddCircle (1 : ℝ)
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have he0 : e 0 = 1 := by
    change Real.Angle.toCircle (AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero (by positivity) 0) = 1
    rw [map_zero]
    exact Real.Angle.toCircle_zero
  let G : C(I × I, AddCircle (1 : ℝ)) :=
    { toFun := fun p => e.symm (K (ULift.up (e ((p.2 : ℝ) : AddCircle (1 : ℝ)), 0), p.1)).down.1
      continuous_toFun := by
        have hloop : Continuous (fun p : I × I => e ((p.2 : ℝ) : AddCircle (1 : ℝ))) :=
          e.continuous.comp ((QuotientAddGroup.continuous_mk).comp
            (continuous_subtype_val.comp continuous_snd))
        have harg : Continuous (fun p : I × I =>
            (ULift.up (e ((p.2 : ℝ) : AddCircle (1 : ℝ)), (0 : I)), p.1)) :=
          (continuous_uliftUp.comp (hloop.prodMk continuous_const)).prodMk continuous_fst
        exact e.symm.continuous.comp
          (continuous_fst.comp (continuous_uliftDown.comp (K.continuous.comp harg))) }
  have hG0 : ∀ s : I, G (0, s) = ((s : ℝ) : AddCircle (1 : ℝ)) := by
    intro s
    change e.symm (K (ULift.up (e ((s : ℝ) : AddCircle (1 : ℝ)), 0), 0)).down.1 = _
    rw [hK0]
    exact e.symm_apply_apply _
  have hG1 : ∀ s : I, G (1, s) = 0 := by
    intro s
    change e.symm (K (ULift.up (e ((s : ℝ) : AddCircle (1 : ℝ)), 0), 1)).down.1 = 0
    rw [hK1_eq_a]
    change e.symm 1 = 0
    rw [← he0, e.symm_apply_apply]
  have hGs0 : ∀ t : I, G (t, 0) = 0 := by
    intro t
    change e.symm (K (ULift.up (e ((0 : ℝ) : AddCircle (1 : ℝ)), 0), t)).down.1 = 0
    have h0 : ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 := QuotientAddGroup.mk_zero _
    rw [h0, he0, hKa t]
    change e.symm 1 = 0
    rw [← he0, e.symm_apply_apply]
  have hGs1 : ∀ t : I, G (t, 1) = 0 := by
    intro t
    change e.symm (K (ULift.up (e ((1 : ℝ) : AddCircle (1 : ℝ)), 0), t)).down.1 = 0
    have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period (1 : ℝ)
    rw [h1, he0, hKa t]
    change e.symm 1 = 0
    rw [← he0, e.symm_apply_apply]
  -- Step 3: Lift G along the universal covering map ℝ → AddCircle (1 : ℝ)
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f : C(I, ℝ) := ⟨fun s => (s : ℝ), continuous_subtype_val⟩
  let G' : C(I × I, ℝ) := cov.liftHomotopy G f hG0
  have hG'_lifts : ∀ t s : I, ((G' (t, s) : ℝ) : AddCircle (1 : ℝ)) = G (t, s) := fun t s =>
    congr_fun (cov.liftHomotopy_lifts G f hG0) (t, s)
  have hG'_zero : ∀ s : I, G' (0, s) = (s : ℝ) := cov.liftHomotopy_zero G f hG0
  have hcol0 : G' (1, 0) = G' (0, 0) :=
    cov.const_of_comp (G'.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t₁ t₂ => by
        change ((G' (t₁, 0) : ℝ) : AddCircle (1 : ℝ)) = ((G' (t₂, 0) : ℝ) : AddCircle (1 : ℝ))
        rw [hG'_lifts, hG'_lifts, hGs0, hGs0]) 1 0
  have hcol1 : G' (1, 1) = G' (0, 1) :=
    cov.const_of_comp (G'.continuous.comp (continuous_id.prodMk continuous_const))
      (fun t₁ t₂ => by
        change ((G' (t₁, 1) : ℝ) : AddCircle (1 : ℝ)) = ((G' (t₂, 1) : ℝ) : AddCircle (1 : ℝ))
        rw [hG'_lifts, hG'_lifts, hGs1, hGs1]) 1 0
  have hrow1 : G' (1, 0) = G' (1, 1) :=
    cov.const_of_comp (G'.continuous.comp (continuous_const.prodMk continuous_id))
      (fun s₁ s₂ => by
        change ((G' (1, s₁) : ℝ) : AddCircle (1 : ℝ)) = ((G' (1, s₂) : ℝ) : AddCircle (1 : ℝ))
        rw [hG'_lifts, hG'_lifts, hG1, hG1]) 0 1
  have h01 : (0 : ℝ) = 1 := by
    calc (0 : ℝ) = G' (0, 0) := (hG'_zero 0).symm
      _ = G' (1, 0) := hcol0.symm
      _ = G' (1, 1) := hrow1
      _ = G' (0, 1) := hcol1
      _ = 1 := hG'_zero 1
  exact zero_ne_one h01

end OMA.S_mo_488298_Proof

theorem OMA.solution : type_of% @OMA.S_mo_488298.main :=
  OMA.S_mo_488298_Proof.main_proof
