import FormalConjectures.Paper.RiemannHypothesisEquivalents
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.PiSystem

/-! # Upper-half step lifts for Beurling–Nyman density

The exact upper-half lift leaves a lower-half approximation problem.
Credit: @bigdegenenergy.
-/

namespace OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2

open Set MeasureTheory Filter RiemannHypothesis
open scoped ENNReal Topology BigOperators

/-- Every upper-half step function has an exact admissible lift. A jump at
`1/2` encodes the constant term; jumps use the left-continuous convention. -/
def H1 : Prop :=
  ∀ (m : ℕ) (a t : Fin m → ℝ), (∀ i, t i ∈ Ico (1 / 2) 1) →
    ∃ (n : ℕ) (c θ : Fin n → ℝ), (∀ i, θ i ∈ Ioc 0 1) ∧
      (∑ i, c i * θ i = 0) ∧
      ∀ x ∈ Ioc (1 / 2 : ℝ) 1,
        ∑ i, c i * fractScalarInv (θ i) x =
          ∑ i, (Ioi (t i)).indicator (fun _ => a i) x

/-- The open remainder: all functions supported on the lower half can be
approximated globally by admissible sums. -/
def H2 : Prop :=
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, x ∈ Ioi (1 / 2 : ℝ) → f x = 0) →
    f ∈ closure { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) }

lemma jump_formula (t x : ℝ) (ht : t ∈ Ico (1 / 2 : ℝ) 1)
    (hx : x ∈ Ioc (1 / 2 : ℝ) 1) :
    fractScalarInv t x - fractScalarInv 1 x +
      2 * (1 - t) * fractScalarInv (1 / 2) x = (Ioi t).indicator (fun _ => 1) x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hf (y : ℝ) (hy : 0 ≤ y) (hy' : y < x) : ⌊y / x⌋ = 0 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨div_nonneg hy hx0.le, (div_lt_one hx0).2 hy'⟩
  have hg (y : ℝ) (hy : x ≤ y) (hy' : y ≤ 1) : ⌊y / x⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨(one_le_div hx0).2 hy, (div_lt_iff₀ hx0).2 (by linarith [hx.1])⟩
  by_cases h : t < x
  · rw [indicator_of_mem (show x ∈ Ioi t from h)]
    simp only [fractScalarInv, Int.fract, hf _ (by norm_num) hx.1, hg _ hx.2 le_rfl,
      hf _ (by linarith [ht.1]) h, Int.cast_zero, Int.cast_one]
    ring
  · rw [indicator_of_notMem (show x ∉ Ioi t from h)]
    simp only [fractScalarInv, Int.fract, hf _ (by norm_num) hx.1, hg _ hx.2 le_rfl,
      hg _ (le_of_not_gt h) ht.2.le, Int.cast_zero, Int.cast_one]
    ring

lemma upper_step_lift : H1 := by
  classical
  intro m
  induction m with
  | zero =>
    intro a t ht
    refine ⟨0, a, t, ?_, by simp, ?_⟩
    · intro i
      exact Fin.elim0 i
    · simp
  | succ m ih =>
    intro a t ht
    obtain ⟨n, c, θ, hθ, hc, he⟩ := ih (a ∘ Fin.succ) (t ∘ Fin.succ) (fun i => ht i.succ)
    let d : Fin 3 → ℝ := ![a 0, -a 0, a 0 * (2 * (1 - t 0))]
    let τ : Fin 3 → ℝ := ![t 0, 1, 1 / 2]
    refine ⟨3 + n, Fin.append d c, Fin.append τ θ, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        fin_cases j
        · change t 0 ∈ Ioc (0 : ℝ) 1
          exact ⟨by linarith [(ht 0).1], (ht 0).2.le⟩
        · norm_num [τ]
        · norm_num [τ]
      · simpa using hθ j
    · rw [Fin.sum_univ_add]
      simp [Fin.sum_univ_three, d, τ, hc]
      <;> ring
    · intro x hx
      rw [Fin.sum_univ_add]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_three]
      rw [he x hx]
      simp only [Function.comp_apply]
      congr 1
      change a 0 * fractScalarInv (t 0) x + (-a 0) * fractScalarInv 1 x +
        (a 0 * (2 * (1 - t 0))) * fractScalarInv (1 / 2) x = _
      rw [← show a 0 * (Ioi (t 0)).indicator (fun _ => 1) x =
          (Ioi (t 0)).indicator (fun _ => a 0) x by
        by_cases hx' : x ∈ Ioi (t 0) <;> simp [hx'] ]
      rw [← jump_formula _ _ (ht 0) hx]
      ring

private lemma sum_ae (n : ℕ) (c θ : Fin n → ℝ) :
    ⇑(fractScalarInvSumL2 n c θ) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x => ∑ i, c i * fractScalarInv (θ i) x := by
  classical
  unfold fractScalarInvSumL2
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (i : Fin n) :
      ⇑(c i • (fractScalarInv_memLp2 (θ i)).toLp _) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun x => c i * fractScalarInv (θ i) x := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(fractScalarInv_memLp2 (θ i)).coeFn_toLp] with x hx
    change c i * _ = _
    rw [hx]
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [Finset.sum_apply, hx]

private lemma exists_submodule :
    ∃ W : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))),
    (W : Set _) = { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) } := by
  classical
  refine ⟨{ carrier := _, zero_mem' := ?zero, add_mem' := ?add, smul_mem' := ?smul }, rfl⟩
  case zero =>
    refine ⟨0, Fin.elim0, Fin.elim0, (fun i => Fin.elim0 i), by simp, ?_⟩
    simp [fractScalarInvSumL2]
  case add =>
    rintro _ _ ⟨n, c, θ, hθ, hc, rfl⟩ ⟨m, d, τ, hτ, hd, rfl⟩
    refine ⟨n + m, Fin.append c d, Fin.append θ τ, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hθ j
      · simpa using hτ j
    · simp [Fin.sum_univ_add, hc, hd]
    · simp [fractScalarInvSumL2, Fin.sum_univ_add]
  case smul =>
    rintro r _ ⟨n, c, θ, hθ, hc, rfl⟩
    refine ⟨n, (fun i => r * c i), θ, hθ, ?_, ?_⟩
    · simp only [mul_assoc, ← Finset.mul_sum, hc, mul_zero]
    · simp [fractScalarInvSumL2, Finset.smul_sum, mul_smul]

-- Half-line indicators generate the Borel sigma algebra. The closed-submodule
-- condition passes their span to all measurable indicators by π-system induction.
private lemma of_halfLines {μ : Measure ℝ} [IsFiniteMeasure μ]
    (C : Submodule ℝ (Lp ℝ 2 μ)) (hC : IsClosed (C : Set (Lp ℝ 2 μ)))
    (hRay : ∀ (t a : ℝ), indicatorConstLp (μ := μ) 2
      (measurableSet_Ioi (a := t)) (measure_ne_top μ _) a ∈ C) :
    ∀ f : Lp ℝ 2 μ, f ∈ C := by
  classical
  have lim_union (f : ℕ → Set ℝ) (hf : Monotone f) (hm : ∀ n, MeasurableSet (f n))
      (a : ℝ) : Tendsto
      (fun n => indicatorConstLp (μ := μ) 2 (hm n) (measure_ne_top μ _) a) atTop
      (𝓝 (indicatorConstLp 2 (MeasurableSet.iUnion hm) (measure_ne_top μ _) a)) := by
    apply tendsto_indicatorConstLp_set (by norm_num)
    have hsub (n : ℕ) : f n ⊆ ⋃ i, f i := subset_iUnion f n
    have hdiff (n : ℕ) : μ (symmDiff (f n) (⋃ i, f i)) = μ (⋃ i, f i) - μ (f n) := by
      rw [symmDiff_of_le (show f n ≤ ⋃ i, f i from hsub n),
        measure_sdiff (hsub n) (hm n).nullMeasurableSet (measure_ne_top μ _)]
    simp_rw [hdiff]
    exact (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top μ _)
      (fun n => measure_mono (hsub n))).2 (tendsto_measure_iUnion_atTop hf)
  have ind_congr {s t : Set ℝ} (e : s = t) (hs : MeasurableSet s) (ht : MeasurableSet t) (a : ℝ) :
      indicatorConstLp (μ := μ) 2 hs (measure_ne_top μ _) a =
        indicatorConstLp (μ := μ) 2 ht (measure_ne_top μ _) a := by
    subst t
    rfl
  have hall (a : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
      indicatorConstLp (μ := μ) 2 hs (measure_ne_top μ _) a ∈ C := by
    have huniv : indicatorConstLp (μ := μ) 2 MeasurableSet.univ (measure_ne_top μ _) a ∈ C := by
      have monot : Monotone (fun n : ℕ => Ioi (-(n : ℝ))) := by
        intro i j hij x hx
        exact (neg_le_neg (by exact_mod_cast hij : (i : ℝ) ≤ j)).trans_lt hx
      have union : (⋃ n : ℕ, Ioi (-(n : ℝ))) = univ := by
        refine eq_univ_of_forall fun x => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt (-x)
        exact mem_iUnion.mpr ⟨n, by exact neg_lt.mpr hn⟩
      have hlim := lim_union _ monot (fun _ => measurableSet_Ioi) a
      have hmem := hC.mem_of_tendsto hlim (Eventually.of_forall fun n => hRay (-(n : ℝ)) a)
      rwa [ind_congr union (MeasurableSet.iUnion (fun _ => measurableSet_Ioi)) MeasurableSet.univ a] at hmem
    refine MeasurableSpace.induction_on_inter (C := fun s hs =>
      indicatorConstLp (μ := μ) 2 hs (measure_ne_top μ _) a ∈ C)
      ((BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Ioi ℝ))
      isPiSystem_Ioi ?_ ?_ ?_ ?_ s hs
    · simp
    · rintro _ ⟨t, rfl⟩
      exact hRay t a
    · intro t ht hmem
      have h := indicatorConstLp_disjoint_union (μ := μ) (p := 2) ht ht.compl
        (measure_ne_top μ _) (measure_ne_top μ _) disjoint_compl_right a
      have hh : indicatorConstLp (μ := μ) 2 (ht.union ht.compl) (measure_ne_top μ _) a ∈ C := by
        rw [ind_congr (union_compl_self t) (ht.union ht.compl) MeasurableSet.univ a]
        exact huniv
      have hh' := C.sub_mem hh hmem
      rwa [h, add_sub_cancel_left] at hh'
    · intro f hd hm hmem
      have hma : ∀ n, MeasurableSet (accumulate f n) := fun n =>
        .iUnion fun i => .iUnion fun _ => hm i
      have ha (n : ℕ) : indicatorConstLp (μ := μ) 2 (hma n) (measure_ne_top μ _) a ∈ C := by
        induction n with
        | zero =>
          rw [ind_congr (accumulate_zero_nat f) (hma 0) (hm 0) a]
          exact hmem 0
        | succ n ih =>
          rw [ind_congr (accumulate_succ f n) (hma (n + 1)) ((hma n).union (hm (n + 1))) a,
            indicatorConstLp_disjoint_union (hma n) (hm (n + 1))
              (measure_ne_top μ _) (measure_ne_top μ _) (disjoint_accumulate hd (Nat.lt_succ_self n))]
          exact C.add_mem ih (hmem (n + 1))
      have hlim := lim_union (accumulate f) monotone_accumulate hma a
      have hlim' := hC.mem_of_tendsto hlim (Eventually.of_forall ha)
      rwa [ind_congr iUnion_accumulate (MeasurableSet.iUnion hma) (MeasurableSet.iUnion hm) a] at hlim'
  apply Lp.induction (by norm_num) (fun f => f ∈ C) ?_ ?_ hC
  · intro a s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact hall a s hs
  · intro f g hf hg hd h₁ h₂
    exact C.add_mem h₁ h₂

-- Subtracting an admissible upper-half lift from an indicator leaves an
-- L² function supported on the lower half, precisely where H2 applies.
theorem main : H1 → H2 → type_of% @RiemannHypothesis.beurling_nyman_criterion_rhs := by
  classical
  intro h1 h2
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  obtain ⟨W, hW⟩ := exists_submodule
  let C := W.topologicalClosure
  have hC : IsClosed (C : Set (Lp ℝ 2 μ)) := isClosed_closure
  rw [← hW]
  · intro f
    change f ∈ C
    refine of_halfLines C hC (fun t a => ?_) f
    let u := indicatorConstLp (μ := μ) 2 (measurableSet_Ioi (a := t)) (measure_ne_top μ _) a
    change u ∈ C
    have haex : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have hu := indicatorConstLp_coeFn (p := 2) (μ := μ)
      (hs := measurableSet_Ioi (a := t)) (hμs := measure_ne_top μ _) (c := a)
    have hlower (g : Lp ℝ 2 μ) (hg : ∀ᵐ x ∂μ, x ∈ Ioi (1 / 2 : ℝ) → g x = 0) : g ∈ C := by
      change g ∈ closure (W : Set (Lp ℝ 2 μ))
      rw [hW]
      exact h2 g hg
    by_cases ht : t < 1
    · let t' := max t (1 / 2)
      have ht' : t' ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_max_right _ _, max_lt ht (by norm_num)⟩
      obtain ⟨n, c, θ, hθ, hc, he⟩ := h1 1 (fun _ => a) (fun _ => t') (fun _ => ht')
      let v := fractScalarInvSumL2 n c θ
      have hv : v ∈ W := by
        change v ∈ (W : Set (Lp ℝ 2 μ))
        rw [hW]
        exact ⟨n, c, θ, hθ, hc, rfl⟩
      have huv : u - v ∈ C := by
        apply hlower
        filter_upwards [haex, hu, sum_ae n c θ, Lp.coeFn_sub u v] with x hx hux hvx hs hx'
        have hxu : x ∈ Ioc (1 / 2 : ℝ) 1 := ⟨hx', hx.2⟩
        have hcut : x ∈ Ioi t' ↔ x ∈ Ioi t := by
          change max t (1 / 2) < x ↔ t < x
          rw [max_lt_iff, and_iff_left (show (1 / 2 : ℝ) < x from hx')]
        have hstep := he x hxu
        simp only [Fin.sum_univ_one] at hstep
        change u x = _ at hux
        change v x = _ at hvx
        change (u - v) x = u x - v x at hs
        rw [hs, hux, hvx, hstep]
        by_cases hxt : x ∈ Ioi t
        · rw [indicator_of_mem hxt, indicator_of_mem (hcut.mpr hxt), sub_self]
        · rw [indicator_of_notMem hxt, indicator_of_notMem (fun h => hxt (hcut.mp h)), sub_self]
      simpa using C.add_mem huv (show v ∈ C from subset_closure hv)
    · apply hlower
      filter_upwards [haex, hu] with x hx hux hx'
      change u x = _ at hux
      rw [hux, indicator_of_notMem (show x ∉ Ioi t from
        not_lt_of_ge (hx.2.trans (le_of_not_gt ht)))]

end OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R2
