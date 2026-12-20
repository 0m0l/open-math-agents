import OMAStatements.S_mo_469101

/-! Exact Gaussian root-gap integration. Credit: @seionwon. -/

namespace OMA.S_mo_469101
open MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators

private instance normalNull : NullSingletonClass normal :=
  nullSingletonClass_gaussianReal (by norm_num)

private def ordered : Option ℝ → Option ℝ → Prop
  | some a, some b => a < b
  | _, _ => True

private theorem in_gap (l r : Option ℝ) (h : ordered l r) :
    representative l r ∈ gap l r := by
  cases l <;> cases r <;> simp_all [gap,lower,upper,ordered,representative] <;> constructor <;> linarith

private theorem gap_open (l r : Option ℝ) : IsOpen (gap l r) := by
  cases l <;> cases r
  · simpa [gap,lower,upper] using (isOpen_univ : IsOpen (univ : Set ℝ))
  · simpa [gap,lower,upper,Set.Iio] using (isOpen_Iio (a := _))
  · simpa [gap,lower,upper,Set.Ioi] using (isOpen_Ioi (a := _))
  · exact isOpen_Ioo

private theorem gap_connected (l r : Option ℝ) : IsPreconnected (gap l r) := by
  cases l <;> cases r
  · simpa [gap,lower,upper] using (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
  · simpa [gap,lower,upper,Set.Iio] using (isPreconnected_Iio (a := _))
  · simpa [gap,lower,upper,Set.Ioi] using (isPreconnected_Ioi (a := _))
  · exact isPreconnected_Ioo

private theorem gap_real (l r : Option ℝ) (h : ordered l r) :
    normal.real (gap l r) = upperCDF r - lowerCDF l := by
  cases l with
  | none =>
    cases r with
    | none => simp [gap,lower,upper,lowerCDF,upperCDF,probReal_univ]
    | some b =>
      simpa [gap,lower,upper,lowerCDF,upperCDF,Set.Iio] using
        (measureReal_congr (μ:=normal) (Iio_ae_eq_Iic (a:=b)))
  | some a =>
    cases r with
    | none =>
      simpa [gap,lower,upper,lowerCDF,upperCDF,Set.Ioi] using
        (measureReal_compl (μ:=normal) (measurableSet_Iic (a:=a)))
    | some b =>
      change normal.real (Ioo a b) = normal.real (Iic b) - normal.real (Iic a)
      rw [measureReal_congr (μ:=normal) (Ioo_ae_eq_Ioc (a:=a) (b:=b)), ← Iic_sdiff_Iic]
      exact measureReal_sdiff (Iic_subset_Iic.mpr (show a<b from h).le) measurableSet_Iic

private theorem gap_order {l r : Option ℝ} {q : ℝ} (hq : q ∈ gap l r) :
    ordered l (some q) ∧ ordered (some q) r := by
  cases l <;> cases r <;> simpa [gap,lower,upper,ordered] using hq

private theorem left_inside {l r : Option ℝ} {q x : ℝ} (hq : q ∈ gap l r)
    (hx : x ∈ gap l (some q)) : x ∈ gap l r := by
  refine ⟨hx.1, ?_⟩
  cases r with
  | none => trivial
  | some b => exact lt_trans hx.2 hq.2

private theorem right_inside {l r : Option ℝ} {q x : ℝ} (hq : q ∈ gap l r)
    (hx : x ∈ gap (some q) r) : x ∈ gap l r := by
  refine ⟨?_, hx.2⟩
  cases l with
  | none => trivial
  | some a => exact lt_trans hq.1 hx.1

private theorem same_sign (p : ℝ[X]) {l r : Option ℝ}
    (noRoot : ∀ x ∈ gap l r, p.eval x ≠ 0) {x y : ℝ}
    (hx : x ∈ gap l r) (hy : y ∈ gap l r) :
    p.eval x ≤ 0 ↔ p.eval y ≤ 0 := by
  have direction : ∀ {u v : ℝ}, u ∈ gap l r → v ∈ gap l r → p.eval u ≤ 0 → p.eval v ≤ 0 := by
    intro u v hu hv hn
    by_contra! H
    obtain ⟨t,ht,he⟩ := (gap_connected l r).intermediate_value hu hv p.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (p.eval u) (p.eval v) from ⟨hn,H.le⟩)
    exact noRoot _ ht he
  exact ⟨direction hx hy,direction hy hx⟩

private def below (p : ℝ[X]) (l r : Option ℝ) : Set ℝ :=
  gap l r ∩ {t | p.eval t ≤ 0}

private theorem below_meas (p : ℝ[X]) (l r : Option ℝ) : MeasurableSet (below p l r) :=
  (gap_open l r).measurableSet.inter (measurableSet_le p.continuous.measurable measurable_const)

private theorem below_split (p : ℝ[X]) {l r : Option ℝ} {q : ℝ} (hq : q ∈ gap l r) :
    normal.real (below p l r) = normal.real (below p l (some q)) + normal.real (below p (some q) r) := by
  rw [← measureReal_union (s₁ := below p l (some q)) (s₂ := below p (some q) r)
    (Set.disjoint_left.mpr (by intro x hx hy; exact (not_lt_of_gt (show x<q from hx.1.2)) hy.1.1))
    (below_meas p _ _)]
  apply measureReal_congr
  filter_upwards [normal.ae_ne q] with x hx
  apply propext
  constructor
  · intro h
    rcases lt_or_gt_of_ne hx with left | right
    · exact Or.inl ⟨⟨h.1.1,left⟩,h.2⟩
    · exact Or.inr ⟨⟨right,h.1.2⟩,h.2⟩
  · rintro (h|h)
    · exact ⟨left_inside hq h.1,h.2⟩
    · exact ⟨right_inside hq h.1,h.2⟩

private theorem compute_gaps (p : ℝ[X]) (qs : List ℝ) (l r : Option ℝ) (ho : ordered l r)
    (covers : ∀ t ∈ gap l r, p.eval t = 0 → t ∈ qs) :
    gapSum p qs l r = normal.real (below p l r) := by
  classical
  induction qs generalizing l r with
  | nil =>
    have noRoot : ∀ t ∈ gap l r, p.eval t ≠ 0 := fun t ht e => by simpa using covers t ht e
    have hp := in_gap l r ho
    by_cases he : p.eval (representative l r) ≤ 0
    · have setEq : below p l r = gap l r := by
        ext x; exact ⟨fun h => h.1,fun h => ⟨h,(same_sign p noRoot hp h).mp he⟩⟩
      simp [gapSum,he,setEq,gap_real l r ho]
    · have setEq : below p l r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx; exact he ((same_sign p noRoot hx.1 hp).mp hx.2)
      simp [gapSum,he,setEq]
  | cons q qs ih =>
    by_cases hq : q ∈ gap l r
    · rw [gapSum,if_pos hq,below_split p hq]
      congr 1
      · apply ih _ _ (gap_order hq).1
        intro x hx he
        exact (List.mem_cons.mp (covers x (left_inside hq hx) he)).resolve_left
          (ne_of_lt hx.2)
      · apply ih _ _ (gap_order hq).2
        intro x hx he
        exact (List.mem_cons.mp (covers x (right_inside hq hx) he)).resolve_left
          (ne_of_gt hx.1)
    · rw [gapSum,if_neg hq]
      apply ih _ _ ho
      intro x hx he
      exact (List.mem_cons.mp (covers x hx he)).resolve_left (by rintro rfl; exact hq hx)

theorem normalSection_eq (p : ℝ[X]) :
    normalSection p = normal.real {t | p.eval t ≤ 0} := by
  classical
  by_cases h : p=0
  · subst p; simp [normalSection,probReal_univ]
  · rw [normalSection,if_neg h]
    simpa [below,gap,lower,upper] using
      (compute_gaps p p.roots.toList none none trivial (fun t _ ht =>
        Multiset.mem_toList.mpr ((Polynomial.mem_roots h).mpr ht)))

end OMA.S_mo_469101

namespace OMA.S_mo_469101
open MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ComplexConjugate

theorem squaredQuadratic_eval (a b c : ℂ) (t : ℝ) :
    (squaredQuadratic a b c).eval t = Complex.normSq (a*(t:ℂ)^2+b*(t:ℂ)+c) := by
  simp [squaredQuadratic,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]
  <;> ring

theorem section_degree {n : ℕ} (k s : ℝ) (x : Fin n → ℝ) : (sectionPoly k s x).natDegree ≤ 4 := by
  have four (a b c : ℂ) : (squaredQuadratic a b c).natDegree ≤ 4 := by
    unfold squaredQuadratic
    compute_degree
  unfold sectionPoly pencil
  exact (natDegree_sub_le _ _).trans (max_le (four ..) ((natDegree_C_mul_le ..).trans (four ..)))

theorem pencil_eval (a b c : ℂ) (s t : ℝ) :
    (pencil a b c s).eval t =
      Complex.normSq (((t:ℂ)+shift)*((a^2-b)*((t:ℂ)+shift)+2*a*c)) -
        s * Complex.normSq ((a*((t:ℂ)+shift)+c)^2) := by
  simp only [pencil,eval_sub,eval_mul,eval_C,squaredQuadratic_eval]
  congr 2 <;> congr 1 <;> ring

theorem double_all {m : ℕ} (w : Fin m → ℂ) :
    (∑ i, ∑ j, w i*w j) = (∑ i,w i)^2 := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,pow_two]

theorem double_off {m : ℕ} (w : Fin m → ℂ) :
    (∑ i, ∑ j, if i=j then 0 else w i*w j) = (∑ i,w i)^2 - ∑ i,w i^2 := by
  classical
  have row (i : Fin m) :
      (∑ j, if i=j then 0 else w i*w j) = (∑ j,w i*w j)-w i^2 := by
    apply eq_sub_of_add_eq
    calc
      _ = (∑ j, if i=j then 0 else w i*w j) + ∑ j : Fin m, if i=j then w i^2 else 0 := by simp
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i=j
        · subst j; simp [pow_two]
        · simp [h]
  simp_rw [row]
  rw [Finset.sum_sub_distrib,double_all]

theorem score_eq {n : ℕ} (k : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    score k x t =
      let a := ∑ j : Fin n, mode k j.val (x j)
      let b := ∑ j : Fin n, mode k j.val (x j)^2
      let u := mode k n t
      Complex.normSq (((a+u)^2-(b+u^2))/(a+u)^2) := by
  dsimp only [score]
  rw [double_off,double_all]
  simp [Fin.sum_univ_castSucc]

theorem shift_ne_zero (t : ℝ) : (t:ℂ)+shift ≠ 0 := by
  intro h
  have z := congrArg Complex.im h
  norm_num [shift,Complex.add_im,Complex.div_ofNat_im] at z

theorem ratio_clear (a b c z : ℂ) (hz : z ≠ 0) (hv : a*z+c ≠ 0) :
    ((a+c/z)^2-(b+(c/z)^2))/(a+c/z)^2 =
      (z*((a^2-b)*z+2*a*c))/(a*z+c)^2 := by
  have hu : a+c/z ≠ 0 := by
    intro h; apply hv
    field_simp [hz] at h
    linear_combination h
  field_simp [hz,hu,hv]
  <;> ring

theorem score_section_at {n : ℕ} (k s : ℝ) (x : Fin n → ℝ) (t : ℝ)
    (h : (∑ j : Fin n, mode k j.val (x j))*((t:ℂ)+shift)+phase k n ≠ 0) :
    score k x t ≤ s ↔ (sectionPoly k s x).eval t ≤ 0 := by
  rw [score_eq]
  dsimp only
  unfold sectionPoly
  rw [pencil_eval]
  unfold mode at *
  rw [ratio_clear _ _ _ _ (shift_ne_zero t) h,Complex.normSq_div,
    div_le_iff₀ (Complex.normSq_pos.mpr (pow_ne_zero 2 h))]
  constructor <;> intro H <;> linarith

theorem denom_ae (a c : ℂ) (hc : c ≠ 0) :
    ∀ᵐ t : ℝ ∂normal, a*((t:ℂ)+shift)+c ≠ 0 := by
  letI : NullSingletonClass normal := nullSingletonClass_gaussianReal (by norm_num)
  by_cases ha : a=0
  · simp [ha,hc]
  filter_upwards [normal.ae_ne ((-c/a-shift).re)] with t ht
  intro h
  apply ht
  have H : (t:ℂ) = -c/a-shift := by
    field_simp [ha]
    linear_combination h
  simpa using congrArg Complex.re H

theorem section_ae {n : ℕ} (k s : ℝ) (x : Fin n → ℝ) :
    {t | score k x t ≤ s} =ᵐ[normal] {t | (sectionPoly k s x).eval t ≤ 0} := by
  filter_upwards [denom_ae (∑ j : Fin n, mode k j.val (x j))
    (phase k n) (Complex.exp_ne_zero _)] with t ht
  exact propext (score_section_at k s x t ht)

end OMA.S_mo_469101

namespace OMA.S_mo_469101
open MeasureTheory ProbabilityTheory Set Polynomial
open scoped BigOperators

private instance prefixProb (n : ℕ) : IsProbabilityMeasure (prefixLaw n) := by
  unfold prefixLaw
  infer_instance

private theorem score_meas {n : ℕ} (k : ℝ) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => score k z.1 z.2) := by
  simp_rw [score_eq]
  unfold mode
  apply Complex.continuous_normSq.measurable.comp
  fun_prop

private theorem cdfFubini {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X × ℝ → ℝ) (hf : Measurable f) (s : ℝ) :
    (∫ z, (if f z ≤ s then (1:ℝ) else 0) ∂(μ.prod normal)) =
      ∫ x, normal.real {t | f (x,t) ≤ s} ∂μ := by
  classical
  let E := {z | f z ≤ s}
  have hE : MeasurableSet E := measurableSet_le hf measurable_const
  have ind : (fun z => if f z ≤ s then (1:ℝ) else 0) = E.indicator (fun _ => (1:ℝ)) := by
    funext z; by_cases h : f z ≤ s <;> simp [E,Set.indicator,h]
  have hI : Integrable (E.indicator (fun _ => (1:ℝ))) (μ.prod normal) :=
    (integrable_const 1).indicator hE
  rw [ind,integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards with x
  let A := {t | f (x,t) ≤ s}
  have hA : MeasurableSet A := hE.preimage (measurable_const.prodMk measurable_id)
  have ix : (fun t => E.indicator (fun _ => (1:ℝ)) (x,t)) = A.indicator 1 := by
    funext t; by_cases h : f (x,t) ≤ s <;> simp [E,A,Set.indicator,h]
  rw [ix, integral_indicator_one hA]

theorem cdf_formula (n : ℕ) (k s : ℝ) :
    cdf n k s = ∫ x : Fin n → ℝ, normalSection (sectionPoly k s x) ∂(prefixLaw n) := by
  unfold cdf
  rw [cdfFubini (prefixLaw n) (fun z => score k z.1 z.2) (score_meas k) s]
  apply integral_congr_ae
  filter_upwards with x
  exact (measureReal_congr (section_ae k s x)).trans (normalSection_eq _).symm

theorem single_mode (k s : ℝ) : cdf 0 k s = (if (0 : ℝ) ≤ s then (1:ℝ) else 0) := by
  unfold cdf
  have hz (x : Fin 0→ℝ) (t : ℝ) : score k x t = 0 := by simp [score_eq]
  simp only [hz]
  by_cases h : (0:ℝ) ≤ s <;> simp [h,probReal_univ]

end OMA.S_mo_469101

theorem OMA.solution : type_of% @OMA.S_mo_469101.main := by
  refine ⟨OMA.S_mo_469101.cdf_formula, ?_, OMA.S_mo_469101.single_mode⟩
  intro n k s x
  have h := OMA.S_mo_469101.section_degree k s x
  exact ⟨h, (Polynomial.card_roots' _).trans h⟩
