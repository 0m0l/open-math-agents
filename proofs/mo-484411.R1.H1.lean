import OMAReductions.R_mo_484411_R1

/-!
Condition on the position x of the sampled point. The probability that all
n other points are farther away than t is the n-th power of the unit
interval's length left after removing [x - t, x + t]. The layer-cake
formula gives the conditional mean by integrating this tail over t.

The two breakpoints are min(x, 1 - x) and max(x, 1 - x). Integrate the
corresponding powers of affine functions, and then average over x. The
other m - 1 coordinates disappear by the product-measure projection.
-/

open scoped BigOperators
open Set MeasureTheory

namespace OMA.NearestIntegral

private noncomputable def uniform : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩

private theorem real_tail (x t : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    uniform.real {y | t < |x-y|} = max (x-t) 0 + max (1-x-t) 0 := by
  have E : {y : ℝ | t < |x-y|} ∩ Icc 0 1 = Ico 0 (x-t) ∪ Ioc (x+t) 1 := by
    ext y
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc, lt_abs]
    obtain ⟨hx0, hx1⟩ := hx
    constructor
    · rintro ⟨hl | hr, hy⟩
      · exact Or.inl ⟨hy.1, by linarith⟩
      · exact Or.inr ⟨by linarith, hy.2⟩
    · rintro (hl | hr)
      · exact ⟨Or.inl (by linarith [hl.2]), hl.1, by linarith [hl.2]⟩
      · exact ⟨Or.inr (by linarith [hr.1]), by linarith [hr.1], hr.2⟩
  have hmeas : MeasurableSet {y : ℝ | t < |x-y|} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).abs
  have hd : Disjoint (Ico (0:ℝ) (x-t)) (Ioc (x+t) 1) := by
    rw [Set.disjoint_left]
    intro y hy hz
    exact (by linarith [hy.2, hz.1] : False)
  rw [uniform, measureReal_restrict_apply hmeas, E, measureReal_union hd measurableSet_Ioc (by simp [Real.volume_Ico]) (by simp [Real.volume_Ioc]),
    Real.volume_real_Ico, Real.volume_real_Ioc, sub_zero]
  congr 2
  ring

private noncomputable def nearest {n : ℕ} (x : ℝ) (y : Fin n → ℝ) : ℝ :=
  ⨅ j, |x-y j|

private theorem pi_tail {n : ℕ} [Nonempty (Fin n)] (x t : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n => uniform)).real {y | t < nearest x y} =
      (max (x-t) 0 + max (1-x-t) 0)^n := by
  let s : Set ℝ := {z | t < |x-z|}
  have E : {y : Fin n → ℝ | t < nearest x y} = Set.pi univ (fun _ => s) := by
    ext y
    simp [nearest, ← Finset.inf'_univ_eq_ciInf, Finset.lt_inf'_iff, s]
  rw [E, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← measureReal_def, show s = {z | t < |x-z|} by rfl, real_tail x t hx ht]

private theorem integral_linear_power (A B l r : ℝ) (hB : B ≠ 0) (n : ℕ) :
    (∫ x in l..r, (A-B*x)^n) =
      ((A-B*l)^(n+1)-(A-B*r)^(n+1))/(B*((n:ℝ)+1)) := by
  rw [intervalIntegral.integral_comp_sub_mul (f := fun x : ℝ => x^n) hB A, integral_pow]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

private def tailFun (n : ℕ) (x t : ℝ) : ℝ := (max (x-t) 0 + max (1-x-t) 0)^n

private theorem integrated_tail (n : ℕ) (hn : n ≠ 0) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ t in Ioi (0 : ℝ), tailFun n x t) =
      (1 + (1 - 2*min x (1-x))^(n+1)) / (2*((n:ℝ)+1)) := by
  let a := min x (1-x)
  let b := max x (1-x)
  have ha : 0 ≤ a := le_min hx.1 (by linarith [hx.2])
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have hb : 0 ≤ b := ha.trans hab
  have hs : a+b = 1 := by dsimp [a,b]; rw [min_add_max]; ring
  have hag (t : ℝ) : tailFun n x t = (max (a-t) 0 + max (b-t) 0)^n := by
    rcases le_total x (1-x) with h|h
    · simp [tailFun, a, b, min_eq_left h, max_eq_right h]
    · simp [tailFun, a, b, min_eq_right h, max_eq_left h, add_comm]
  have hsmall : EqOn (tailFun n x) (fun t => (1-2*t)^n) (Ioc 0 a) := by
    intro t ht
    rw [hag, max_eq_left (sub_nonneg.mpr ht.2),
      max_eq_left (sub_nonneg.mpr (ht.2.trans hab))]
    congr 1
    linarith
  have hmid : EqOn (tailFun n x) (fun t => (b-t)^n) (Ioc a b) := by
    intro t ht
    rw [hag, max_eq_right (sub_nonpos.mpr ht.1.le), max_eq_left (sub_nonneg.mpr ht.2),
      zero_add]
  have hout : EqOn (tailFun n x) (fun _ => 0) (Ioi b) := by
    intro t ht
    rw [hag, max_eq_right (sub_nonpos.mpr (hab.trans ht.le)), max_eq_right (sub_nonpos.mpr ht.le),
      zero_add, zero_pow hn]
  have hc : Continuous (tailFun n x) := by unfold tailFun; fun_prop
  have hIoc (l r : ℝ) : IntegrableOn (tailFun n x) (Ioc l r) :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have houtint : IntegrableOn (tailFun n x) (Ioi b) :=
    (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0:ℝ)) (Ioi b) volume).congr_fun
      hout.symm measurableSet_Ioi
  have hdis1 : Disjoint (Ioc (0:ℝ) b) (Ioi b) := Set.disjoint_left.mpr fun _ h h' =>
    (not_lt_of_ge h.2) h'
  have hdis2 : Disjoint (Ioc (0:ℝ) a) (Ioc a b) := Set.disjoint_left.mpr fun _ h h' =>
    (not_lt_of_ge h.2) h'.1
  have hsplit :
      (∫ t in Ioi (0:ℝ), tailFun n x t) =
        (∫ t in 0..a, (1-2*t)^n) + (∫ t in a..b, (b-t)^n) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hb,
      setIntegral_union hdis1 measurableSet_Ioi (hIoc _ _) houtint,
      setIntegral_congr_fun measurableSet_Ioi hout, integral_zero, add_zero,
      ← Set.Ioc_union_Ioc_eq_Ioc ha hab, setIntegral_union hdis2 measurableSet_Ioc (hIoc _ _) (hIoc _ _),
      setIntegral_congr_fun measurableSet_Ioc hsmall, setIntegral_congr_fun measurableSet_Ioc hmid,
      intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hab]
  rw [hsplit, integral_linear_power 1 2 0 a (by norm_num) n,
    show (∫ t in a..b, (b-t)^n) = ∫ t in a..b, (b-1*t)^n by simp,
    integral_linear_power b 1 a b (by norm_num) n]
  change ((1-2*0)^(n+1) - (1-2*a)^(n+1))/(2*((n:ℝ)+1)) +
    ((b-1*a)^(n+1) - (b-1*b)^(n+1))/(1*((n:ℝ)+1)) = _
  rw [mul_zero, sub_zero, one_pow, one_mul, one_mul, sub_self,
    zero_pow (Nat.succ_ne_zero _), sub_zero, one_mul,
    show b-a = 1-2*a by linarith [hs]]
  field_simp
  ring

private noncomputable def sampleMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => uniform)

private instance sampleProbability (n : ℕ) : IsProbabilityMeasure (sampleMeasure n) := by
  unfold sampleMeasure
  infer_instance

private theorem sample_restrict (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (Set.pi univ (fun _ => Icc 0 1)) = sampleMeasure n :=
  Measure.restrict_pi_pi (fun _ : Fin n => volume) (fun _ => Icc 0 1)

private theorem sample_compact (n : ℕ) : IsCompact (Set.pi univ (fun _ : Fin n => Icc (0:ℝ) 1)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem continuous_nearest {n : ℕ} [Nonempty (Fin n)] {A : Type*} [TopologicalSpace A]
    {x : A → ℝ} {y : A → Fin n → ℝ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => nearest (x p) (y p)) := by
  simp_rw [nearest, ← Finset.inf'_univ_eq_ciInf]
  apply Continuous.finset_inf'_apply
  intro j _
  exact (hx.sub ((continuous_apply j).comp hy)).abs

private noncomputable def meanAt (n : ℕ) (x : ℝ) : ℝ :=
  (1 + (1 - 2*min x (1-x))^(n+1)) / (2*((n:ℝ)+1))

private theorem continuous_meanAt (n : ℕ) : Continuous (meanAt n) := by unfold meanAt; fun_prop

private theorem conditional_mean {n : ℕ} [Nonempty (Fin n)] (hn : n ≠ 0)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ y, nearest x y ∂sampleMeasure n) = meanAt n x := by
  have hc : Continuous (nearest (n := n) x) :=
    continuous_nearest (x := fun _ => x) continuous_const continuous_id
  have hI : Integrable (nearest x) (sampleMeasure n) := by
    rw [← sample_restrict]
    exact hc.continuousOn.integrableOn_compact (sample_compact n)
  have hnneg : ∀ᵐ y ∂sampleMeasure n, 0 ≤ nearest x y :=
    Filter.Eventually.of_forall fun y => le_ciInf fun j => abs_nonneg _
  rw [hI.integral_eq_integral_meas_lt hnneg]
  calc
    (∫ t in Ioi (0 : ℝ), (sampleMeasure n).real {y | t < nearest x y})
        = ∫ t in Ioi (0 : ℝ), tailFun n x t := by
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => pi_tail x t hx ht.le)
    _ = _ := integrated_tail n hn x hx

private theorem integrate_meanAt (n : ℕ) :
    (∫ x, meanAt n x ∂uniform) = ((n:ℝ)+3)/(2*((n:ℝ)+1)*((n:ℝ)+2)) := by
  rw [uniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let f : ℝ → ℝ := fun x => (1-2*min x (1-x))^(n+1)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have heval : (∫ x in (0:ℝ)..1, f x) = 1/((n:ℝ)+2) := by
    have h₁ : IntervalIntegrable f volume 0 (1/2) := hf.intervalIntegrable _ _
    have h₂ : IntervalIntegrable f volume (1/2) 1 := hf.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
    have he₁ : ∫ t in (0:ℝ)..1/2, f t = ∫ t in (0:ℝ)..1/2, (1-2*t)^(n+1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      simp [f, min_eq_left (by linarith [ht.2] : t ≤ 1 - t)]
    have he₂ : ∫ t in (1/2:ℝ)..1, f t = ∫ t in (1/2:ℝ)..1, (-1-(-2)*t)^(n+1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      simp only [f, min_eq_right (by linarith [ht.1] : 1 - t ≤ t)]
      congr 1
      ring
    rw [he₁, he₂, integral_linear_power 1 2 0 (1/2) (by norm_num) (n+1),
      integral_linear_power (-1) (-2) (1/2) 1 (by norm_num) (n+1)]
    norm_num [zero_pow (show n+1+1 ≠ 0 by omega)]
    field_simp
    ring
  change (∫ x in (0:ℝ)..1, ((1 : ℝ) + f x) / (2 * ((n:ℝ)+1))) = _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const, heval]
  simp
  field_simp
  ring

private theorem product_integrable {m n : ℕ} {f : (Fin m → ℝ) × (Fin n → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f ((sampleMeasure m).prod (sampleMeasure n)) := by
  rw [← sample_restrict, ← sample_restrict, Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact ((sample_compact m).prod (sample_compact n))

private theorem product_mean {m n : ℕ} [Nonempty (Fin n)] (hn : n ≠ 0) (i : Fin m) :
    (∫ p : (Fin m → ℝ) × (Fin n → ℝ), nearest (p.1 i) p.2
        ∂(sampleMeasure m).prod (sampleMeasure n)) =
      ((n:ℝ)+3)/(2*((n:ℝ)+1)*((n:ℝ)+2)) := by
  have hi := product_integrable
    (continuous_nearest ((continuous_apply i).comp continuous_fst) continuous_snd :
      Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) => nearest (p.1 i) p.2))
  rw [integral_prod _ hi]
  have hev : ∀ᵐ x ∂sampleMeasure m, x i ∈ Icc (0:ℝ) 1 :=
    (measurePreserving_eval (fun _ : Fin m => uniform) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  calc
    _ = ∫ x, meanAt n (x i) ∂sampleMeasure m := by
      apply integral_congr_ae
      filter_upwards [hev] with x hx using conditional_mean hn (x i) hx
    _ = ∫ x, meanAt n x ∂uniform :=
      integral_comp_eval (continuous_meanAt n).aestronglyMeasurable
    _ = _ := integrate_meanAt n

private theorem split_sample (m n : ℕ) :
    MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ)
        (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)).symm).trans
          (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)))
      (sampleMeasure (m+n)) ((sampleMeasure m).prod (sampleMeasure n)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => uniform)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => uniform) finSumFinEquiv.symm)

private theorem solve (m n : ℕ) (hmn : m ≤ n) (i : Fin m) :
    (∫ u in Set.pi univ (fun _ : Fin (m+n) => Icc (0:ℝ) 1),
      nearest (u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))) =
      ((n:ℝ)+3)/(2*((n:ℝ)+1)*((n:ℝ)+2)) := by
  have : Nonempty (Fin n) := ⟨Fin.castLE hmn i⟩
  have hn : n ≠ 0 := by have := (Fin.castLE hmn i).isLt; omega
  rw [sample_restrict]
  let f : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun p => nearest (p.1 i) p.2
  have he := (split_sample m n).integral_comp' f
  simp only [f, MeasurableEquiv.trans_apply] at he
  rw [← product_mean hn i]
  simpa [MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using he

end OMA.NearestIntegral

theorem OMA.solution : OMA.R_mo_484411_R1.H1 := by
  intro m n h i
  exact OMA.NearestIntegral.solve m n h i
