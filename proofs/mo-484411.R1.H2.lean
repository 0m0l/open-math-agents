import OMAReductions.R_mo_484411_R1

open Set Finset MeasureTheory
open scoped BigOperators

/-! For a sample of size `m`, exchangeability of the rank of one extra uniform
point gives the mean `(i + 1) / (m + 1)` of the zero-indexed order statistic.
Sorting preserves the sum of squares. Independence then reduces the cross
term to a sum of squares of the rank means. -/

namespace RankMoment

private noncomputable def uniform : Measure ℝ := volume.restrict (Icc 0 1)

private instance uniformProbability : IsProbabilityMeasure uniform := ⟨by simp [uniform]⟩

private instance uniformNoAtoms : NullSingletonClass uniform := by
  unfold uniform
  infer_instance

private noncomputable def sample (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => uniform)

private instance sampleProbability (n : ℕ) : IsProbabilityMeasure (sample n) := by
  unfold sample
  infer_instance

private theorem sample_restrict (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (Set.pi univ (fun _ => Icc 0 1)) = sample n :=
  Measure.restrict_pi_pi (fun _ : Fin n => volume) (fun _ => Icc 0 1)

private theorem sample_compact (n : ℕ) :
    IsCompact (Set.pi univ (fun _ : Fin n => Icc (0 : ℝ) 1)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private noncomputable def ordered {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x (Tuple.sort x i)

private theorem card_sorted {n : ℕ} (x : Fin n → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j => P (ordered x j)).card =
      (Finset.univ.filter fun j => P (x j)).card := by
  simp_rw [Finset.card_filter]
  exact Equiv.sum_comp (Tuple.sort x) (fun j => if P (x j) then (1 : ℕ) else 0)

private theorem ordered_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ordered x i ≤ t ↔ i.val < (Finset.univ.filter fun j => x j ≤ t).card := by
  rw [← card_sorted x (· ≤ t)]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := t)
    (Tuple.monotone_sort x)).symm

private theorem ordered_lt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ordered x i < t ↔ i.val < (Finset.univ.filter fun j => x j < t).card := by
  rw [← card_sorted x (· < t)]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := i) (a := t)
    (Tuple.monotone_sort x)).symm

private theorem ordered_mono {n : ℕ} {x y : Fin n → ℝ} (h : x ≤ y) (i : Fin n) :
    ordered x i ≤ ordered y i := by
  have he := (ordered_le y i (ordered y i)).mp le_rfl
  apply (ordered_le x i (ordered y i)).mpr
  apply he.trans_le
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h j).trans (Finset.mem_filter.mp hj).2⟩

private theorem ordered_add_const {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    ordered (fun j => x j + c) i = ordered x i + c := by
  let cadd := fun j => x j + c
  have h : Monotone (cadd ∘ Tuple.sort x) := fun j k hjk =>
    add_le_add_left (Tuple.monotone_sort x hjk) _
  exact (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr h) i).symm

private theorem continuous_ordered {n : ℕ} (i : Fin n) :
    Continuous (fun x : Fin n → ℝ => ordered x i) := by
  apply (show LipschitzWith 1 (fun x : Fin n → ℝ => ordered x i) from
    LipschitzWith.of_dist_le_mul fun x y => ?_).continuous
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · have h : y ≤ fun j => x j + dist x y := by
      intro j
      have h := dist_le_pi_dist x y j
      rw [Real.dist_eq, abs_le] at h
      linarith [h.1]
    have he := ordered_mono h i
    rw [ordered_add_const] at he
    linarith
  · have h : x ≤ fun j => y j + dist x y := by
      intro j
      have h := dist_le_pi_dist x y j
      rw [Real.dist_eq, abs_le] at h
      linarith [h.2]
    have he := ordered_mono h i
    rw [ordered_add_const] at he
    linarith

private theorem ae_sample_mem (n : ℕ) :
    ∀ᵐ x ∂sample n, ∀ j, x j ∈ Icc (0 : ℝ) 1 := by
  apply ae_all_iff.mpr
  intro j
  exact (measurePreserving_eval (fun _ : Fin n => uniform) j).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Icc)

private theorem split_coordinate {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j)
      (sample (n + 1)) (uniform.prod (sample n)) :=
  measurePreserving_piFinSuccAbove (fun _ => uniform) j

private theorem ae_distinct (n : ℕ) : ∀ᵐ x ∂sample (n + 1), Function.Injective x := by
  change ∀ᵐ x ∂sample (n + 1), ∀ j k, x j = x k → j = k
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
  by_cases e : j = k
  · exact Filter.Eventually.of_forall fun _ _ => e
  obtain ⟨l, rfl⟩ : k ∈ Set.range j.succAbove := by
    rwa [Fin.range_succAbove, Set.mem_compl_iff, Set.mem_singleton_iff, eq_comm]
  have f : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂uniform.prod (sample n), p.1 ≠ p.2 l := by
    have hs : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ≠ p.2 l} := by
      have hd : IsClosed {p : ℝ × (Fin n → ℝ) | p.1 = p.2 l} :=
        isClosed_eq continuous_fst ((continuous_apply l).comp continuous_snd)
      exact hd.measurableSet.compl
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    refine Filter.Eventually.of_forall fun z => ?_
    filter_upwards [(measurePreserving_eval (fun _ : Fin n => uniform) l).quasiMeasurePreserving.ae
      (uniform.ae_ne z)] with y hy
    exact Ne.symm hy
  filter_upwards [(split_coordinate j).quasiMeasurePreserving.ae f] with x hx h
  exact (hx h).elim

private noncomputable def rankIndicator {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  if x j ≤ ordered x i then 1 else 0

private theorem integrable_indicator_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun x => if f x ≤ g x then (1 : ℝ) else 0) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by split <;> simp

private theorem integrable_rankIndicator {n : ℕ} (i j : Fin n) :
    Integrable (rankIndicator i j) (sample n) :=
  integrable_indicator_le (measurable_pi_apply _) (continuous_ordered i).measurable

private theorem sum_rankIndicator {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x)
    (i : Fin n) : ∑ j, rankIndicator i j x = (i.val : ℝ) + 1 := by
  have hstrict : StrictMono (ordered x) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)
  calc
    (∑ j, rankIndicator i j x) = (((Finset.univ.filter fun j => x j ≤ ordered x i).card : ℕ) : ℝ) :=
      Finset.sum_boole _ _
    _ = (((Finset.Iic i).card : ℕ) : ℝ) := by
      rw [← card_sorted x (· ≤ ordered x i)]
      congr 2
      ext j
      simp [hstrict.le_iff_le]
    _ = _ := by simp [Fin.card_Iic]

private theorem integral_rankIndicator_eq {n : ℕ} (i j k : Fin n) :
    (∫ x, rankIndicator i j x ∂sample n) = ∫ x, rankIndicator i k x ∂sample n := by
  let e := Equiv.swap j k
  have he := (measurePreserving_piCongrLeft (fun _ : Fin n => uniform) e).integral_comp'
    (rankIndicator i j)
  refine he.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  have hr : MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x = x ∘ e.symm := by
    ext t
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have h : ordered (x ∘ e.symm) i = ordered x i :=
    congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := e.symm)) i
  change rankIndicator i j (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = rankIndicator i k x
  have heval : (x ∘ e.symm) j = x k := by simp [e]
  rw [hr]
  unfold rankIndicator
  rw [h, heval]

private theorem integral_rankIndicator {n : ℕ} (i j : Fin (n + 1)) :
    (∫ x, rankIndicator i j x ∂sample (n + 1)) = ((i.val : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hs : (∫ x, ∑ k, rankIndicator i k x ∂sample (n + 1)) = (i.val : ℝ) + 1 := by
    calc
      _ = ∫ _ : Fin (n + 1) → ℝ, ((i.val : ℝ) + 1) ∂sample (n + 1) := by
        apply integral_congr_ae
        filter_upwards [ae_distinct n] with x hx using sum_rankIndicator x hx i
      _ = _ := by simp
  rw [integral_finsetSum _ (fun k _ => integrable_rankIndicator i k)] at hs
  simp_rw [integral_rankIndicator_eq i _ j] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hs
  apply (eq_div_iff (by positivity)).mpr
  linarith

private theorem rankIndicator_last {n : ℕ} (i : Fin n) (x : Fin (n + 1) → ℝ) :
    rankIndicator i.castSucc (Fin.last n) x =
      if x (Fin.last n) ≤ ordered (fun j => x ((Fin.last n).succAbove j)) i then 1 else 0 := by
  have h : x (Fin.last n) ≤ ordered x i.castSucc ↔
      x (Fin.last n) ≤ ordered (fun j => x ((Fin.last n).succAbove j)) i := by
    simp only [← not_lt, ordered_lt, Fin.val_castSucc, Finset.card_filter]
    rw [Fin.sum_univ_succAbove _ (Fin.last n)]
    simp
  simp [rankIndicator, h]

private theorem integral_uniform_below {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ z, (if z ≤ c then (1 : ℝ) else 0) ∂uniform) = c := by
  have hset : Iic c ∩ Icc (0 : ℝ) 1 = Icc 0 c := by
    ext z
    constructor
    · exact fun hz => ⟨hz.2.1, hz.1⟩
    · exact fun hz => ⟨hz.2, hz.1, hz.2.trans hc.2⟩
  calc
    _ = uniform.real (Iic c) := by
      simpa [Set.indicator] using (integral_indicator_one (μ := uniform) (s := Iic c)
        measurableSet_Iic)
    _ = c := by
      rw [uniform, measureReal_restrict_apply measurableSet_Iic, hset, Real.volume_real_Icc_of_le hc.1,
        sub_zero]

/-- Integrating the rank of one extra observation avoids any density formula for order statistics. -/
private theorem integral_ordered {n : ℕ} (i : Fin n) :
    (∫ x, ordered x i ∂sample n) = ((i.val : ℝ) + 1) / ((n : ℝ) + 1) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  let f : ℝ × (Fin n → ℝ) → ℝ := fun p => if p.1 ≤ ordered p.2 i then 1 else 0
  have hcomp (x : Fin (n + 1) → ℝ) : f (e x) = rankIndicator i.castSucc (Fin.last n) x :=
    (rankIndicator_last i x).symm
  have hI : Integrable f (uniform.prod (sample n)) := integrable_indicator_le measurable_fst
    ((continuous_ordered i).measurable.comp measurable_snd)
  have hmean : (∫ p, f p ∂uniform.prod (sample n)) = ∫ x, ordered x i ∂sample n := by
    rw [integral_prod_symm _ hI]
    apply integral_congr_ae
    filter_upwards [ae_sample_mem n] with x hx using integral_uniform_below (hx (Tuple.sort x i))
  calc
    _ = ∫ p, f p ∂uniform.prod (sample n) := hmean.symm
    _ = ∫ x, f (e x) ∂sample (n + 1) := ((split_coordinate (Fin.last n)).integral_comp' f).symm
    _ = ∫ x, rankIndicator i.castSucc (Fin.last n) x ∂sample (n + 1) :=
      integral_congr_ae (Filter.Eventually.of_forall hcomp)
    _ = _ := integral_rankIndicator i.castSucc (Fin.last n)

private theorem sample_integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (sample n) := by
  rw [← sample_restrict]
  exact hf.continuousOn.integrableOn_compact (sample_compact n)

private theorem product_integrable {m n : ℕ} {f : (Fin m → ℝ) × (Fin n → ℝ) → ℝ}
    (hf : Continuous f) : Integrable f ((sample m).prod (sample n)) := by
  rw [← sample_restrict, ← sample_restrict, Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact ((sample_compact m).prod (sample_compact n))

private theorem integral_uniform_square : (∫ x, x ^ 2 ∂uniform) = 1 / 3 := by
  rw [uniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  norm_num

private theorem integral_sum_squares (n : ℕ) :
    (∫ x, ∑ i, ordered x i ^ 2 ∂sample n) = (n : ℝ) / 3 := by
  have h (x : Fin n → ℝ) : ∑ i, ordered x i ^ 2 = ∑ i, x i ^ 2 :=
    Equiv.sum_comp (Tuple.sort x) (fun j => x j ^ 2)
  simp_rw [h]
  rw [integral_finsetSum _ (f := fun i (x : Fin n → ℝ) => x i ^ 2)
    (fun i _ => sample_integrable ((continuous_apply i).pow 2))]
  have hm (i : Fin n) : (∫ x, x i ^ 2 ∂sample n) = 1 / 3 := by
    have hc : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
    exact (integral_comp_eval (μ := fun _ : Fin n => uniform) (i := i)
      (f := fun x : ℝ => x ^ 2) hc.aestronglyMeasurable).trans integral_uniform_square
  simp [hm, div_eq_mul_inv]

private theorem sum_index_squares (n : ℕ) :
    (∑ i : Fin n, ((i.val : ℝ) + 1) ^ 2) = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

private noncomputable def squareDifference (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ i, (ordered p.1 i - ordered p.2 i) ^ 2

private theorem continuous_squareDifference (n : ℕ) : Continuous (squareDifference n) :=
  continuous_finsetSum _ fun i _ =>
    (((continuous_ordered i).comp continuous_fst).sub
      ((continuous_ordered i).comp continuous_snd)).pow 2

private theorem integral_squareDifference (n : ℕ) :
    (∫ p, squareDifference n p ∂(sample n).prod (sample n)) = (n : ℝ) / (3 * ((n : ℝ) + 1)) := by
  let F : (Fin n → ℝ) → ℝ := fun x => ∑ i, ordered x i ^ 2
  let G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun p => ∑ i, ordered p.1 i * ordered p.2 i
  have hF : Continuous F := continuous_finsetSum _ fun i _ => (continuous_ordered i).pow 2
  have hG i : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ordered p.1 i * ordered p.2 i) :=
    ((continuous_ordered i).comp continuous_fst).mul ((continuous_ordered i).comp continuous_snd)
  have hGint : Integrable G ((sample n).prod (sample n)) :=
    product_integrable (continuous_finsetSum _ fun i _ => hG i)
  have hcross : (∫ p, G p ∂(sample n).prod (sample n)) =
      (n : ℝ) * (2 * (n : ℝ) + 1) / (6 * ((n : ℝ) + 1)) := by
    have hc (i : Fin n) :
        (∫ p : (Fin n → ℝ) × (Fin n → ℝ), ordered p.1 i * ordered p.2 i
            ∂(sample n).prod (sample n)) = ((i.val : ℝ) + 1)^2 / ((n : ℝ) + 1)^2 := by
      rw [integral_prod_mul (fun x => ordered x i) (fun x => ordered x i), integral_ordered,
        ← pow_two, div_pow]
    unfold G
    rw [integral_finsetSum _ (fun i _ => product_integrable (hG i))]
    simp only [hc]
    rw [← Finset.sum_div, sum_index_squares]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp
    <;> ring
  have hx : (∫ p : (Fin n → ℝ) × (Fin n → ℝ), F p.1 ∂(sample n).prod (sample n)) = (n : ℝ) / 3 := by
    rw [integral_fun_fst]
    simp [F, measureReal_def, integral_sum_squares]
  have hy : (∫ p : (Fin n → ℝ) × (Fin n → ℝ), F p.2 ∂(sample n).prod (sample n)) = (n : ℝ) / 3 := by
    rw [integral_fun_snd]
    simp [F, measureReal_def, integral_sum_squares]
  have hexpand : squareDifference n = (fun p => F p.1 + F p.2) - (fun p => 2 * G p) := by
    funext p
    simp only [squareDifference, F, G, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hleft : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1)
      ((sample n).prod (sample n)) := product_integrable (hF.comp continuous_fst)
  have hright : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.2)
      ((sample n).prod (sample n)) := product_integrable (hF.comp continuous_snd)
  rw [hexpand]
  change (∫ p, (F p.1 + F p.2) - 2 * G p ∂(sample n).prod (sample n)) = _
  have hsub : (∫ p, (F p.1 + F p.2) - 2 * G p ∂(sample n).prod (sample n)) =
      (∫ p, F p.1 + F p.2 ∂(sample n).prod (sample n)) -
        (∫ p, 2 * G p ∂(sample n).prod (sample n)) := by
    simpa only [Pi.add_apply] using integral_sub (hleft.add hright) (hGint.const_mul 2)
  have hadd : (∫ p, F p.1 + F p.2 ∂(sample n).prod (sample n)) =
      (∫ p, F p.1 ∂(sample n).prod (sample n)) + (∫ p, F p.2 ∂(sample n).prod (sample n)) :=
    integral_add hleft hright
  rw [hsub, hadd, integral_const_mul, hx, hy, hcross]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  <;> ring

private def splitSample (m n : ℕ) :
    (Fin (m + n) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin n → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => ℝ)
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

private theorem splitSample_preserving (m n : ℕ) :
    MeasurePreserving (splitSample m n) (sample (m + n)) ((sample m).prod (sample n)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => uniform)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => uniform) finSumFinEquiv.symm)

private theorem splitSample_apply (m n : ℕ) (u : Fin (m + n) → ℝ) :
    splitSample m n u = (fun i => u (Fin.castAdd n i), fun j => u (Fin.natAdd m j)) := by
  ext <;> simp [splitSample, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

private def selectedPair (m k : ℕ) (u : Fin (m + (m + k)) → ℝ) :
    (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun i => u (Fin.castAdd (m + k) i), fun i => u (Fin.natAdd m (Fin.castAdd k i)))

private theorem selectedPair_preserving (m k : ℕ) :
    MeasurePreserving (selectedPair m k) (sample (m + (m + k))) ((sample m).prod (sample m)) := by
  let first : (Fin (m + k) → ℝ) → (Fin m → ℝ) := Prod.fst ∘ splitSample m k
  have hfirst : MeasurePreserving first (sample (m + k)) (sample m) :=
    measurePreserving_fst.comp (splitSample_preserving m k)
  have hpair : MeasurePreserving (Prod.map id first) ((sample m).prod (sample (m + k)))
      ((sample m).prod (sample m)) := by
    refine ⟨measurable_id.prodMap hfirst.measurable, ?_⟩
    rw [← Measure.map_prod_map _ _ measurable_id hfirst.measurable, Measure.map_id, hfirst.map_eq]
  have he : Prod.map id first ∘ splitSample m (m + k) = selectedPair m k := by
    funext u
    simp [first, selectedPair, splitSample_apply]
  exact he ▸ hpair.comp (splitSample_preserving m (m + k))

private noncomputable def matchingSquares {m n : ℕ} (h : m ≤ n) (u : Fin (m + n) → ℝ) : ℝ :=
  ∑ i, (ordered (fun j => u (Fin.castAdd n j)) i -
    ordered (fun j => u (Fin.natAdd m (Fin.castLE h j))) i) ^ 2

theorem solve (m n : ℕ) (h : m ≤ n) :
    IntegrableOn (matchingSquares h) (Set.pi univ (fun _ => Icc 0 1)) ∧
      (∫ u in Set.pi univ (fun _ => Icc 0 1), matchingSquares h u) = (m : ℝ) / (3 * ((m : ℝ) + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have he : matchingSquares h = squareDifference m ∘ selectedPair m k := by
    funext u
    rfl
  unfold IntegrableOn
  rw [sample_restrict, he]
  have hp := selectedPair_preserving m k
  have hc := continuous_squareDifference m
  refine ⟨(hp.integrable_comp hc.aestronglyMeasurable).mpr (product_integrable hc), ?_⟩
  have hi := integral_map (μ := sample (m + (m + k))) hp.measurable.aemeasurable
    (f := squareDifference m) hc.aestronglyMeasurable
  rw [hp.map_eq] at hi
  exact hi.symm.trans (integral_squareDifference m)

end RankMoment

theorem OMA.solution : OMA.R_mo_484411_R1.H2 := RankMoment.solve
