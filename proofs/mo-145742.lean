import OMAStatements.S_mo_145742
import Mathlib

namespace OMA.P145742
open MeasureTheory Set Filter Topology OMA.S_mo_145742

def S (δ : ℝ) : Set Phase := Ioc 0 δ ×ˢ (Ioc 0 1 ×ˢ (Ioc 0 1 ×ˢ univ))

theorem hS (δ : ℝ) : MeasurableSet (S δ) :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod (measurableSet_Ioc.prod MeasurableSet.univ))

noncomputable def phi (ε : ℝ) (_t : ℝ) (x : Phase) : ℝ :=
  (S ((ε - 1 / 2) ^ 2)).indicator (fun _ => (ε - 1 / 2)⁻¹) x

theorem phase_S (ν : Measure Velocity) [IsFiniteMeasure ν] (δ : ℝ) (hδ : 0 ≤ δ) :
    (phaseMeasure ν).real (S δ) = δ * ν.real univ := by
  simp only [measureReal_def, phaseMeasure, S, Measure.prod_prod, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hδ)]
  norm_num

theorem phase_S_ne_top (ν : Measure Velocity) [IsFiniteMeasure ν] (δ : ℝ) :
    phaseMeasure ν (S δ) ≠ ⊤ := by
  simp only [phaseMeasure, S, Measure.prod_prod, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)))

theorem phi_sq (ε t : ℝ) : (fun x => phi ε t x ^ 2) =
    (S ((ε - 1 / 2) ^ 2)).indicator (fun _ => ((ε - 1 / 2)⁻¹) ^ 2) := by
  funext x
  by_cases h : x ∈ S ((ε - 1 / 2) ^ 2)
  · simp only [phi, Set.indicator_of_mem h]
  · simp only [phi, Set.indicator_of_notMem h]
    ring

theorem transformed_eq (ε : ℝ) : transformed phi ε =
    (univ ×ˢ S ((ε - 1 / 2) ^ 2)).indicator
      (fun _ => 2 * (ε - 1 / 2)⁻¹ + ε * ((ε - 1 / 2)⁻¹) ^ 2) := by
  funext p
  show 2 * phi ε p.1 p.2 + ε * phi ε p.1 p.2 ^ 2 = _
  by_cases h : p.2 ∈ S ((ε - 1 / 2) ^ 2)
  · rw [Set.indicator_of_mem (show p ∈ univ ×ˢ S ((ε - 1 / 2) ^ 2) from ⟨mem_univ _, h⟩)]
    simp only [phi, Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (show p ∉ univ ×ˢ S ((ε - 1 / 2) ^ 2) from fun hp => h hp.2)]
    simp only [phi, Set.indicator_of_notMem h]
    ring

theorem box_A (ν : Measure Velocity) [IsFiniteMeasure ν] (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (boxMeasure ν).real (univ ×ˢ S δ) = δ * ν.real univ := by
  have h1 : Ioc (0:ℝ) δ ∩ Ioc 0 1 = Ioc 0 δ := inter_eq_left.2 (Ioc_subset_Ioc_right hδ1)
  simp only [measureReal_def, boxMeasure, S, Measure.prod_prod,
    Measure.restrict_apply' measurableSet_Ioc, univ_inter, h1, inter_self, Real.volume_Ioc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hδ)]
  norm_num

theorem box_null (ν : Measure Velocity) [IsFiniteMeasure ν] :
    boxMeasure ν (univ ×ˢ (Iic 0 ×ˢ univ)) = 0 := by
  have h : Iic (0:ℝ) ∩ Ioc 0 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  simp only [boxMeasure, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioc, h,
    measure_empty, zero_mul, mul_zero]

noncomputable def setInt {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in s, f x ∂μ
      map_add' := fun f g => by
        rw [← integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_restrict_of_ae ((Lp.coeFn_smul c f).mono fun x hx => by
          rw [hx]; rfl)) }
    1 (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [L1.norm_eq_integral_norm]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral (L1.integrable_coeFn f).norm
          (Eventually.of_forall fun _ => norm_nonneg _)))

theorem setInt_apply {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) (f : Lp ℝ 1 μ) :
    setInt μ s f = ∫ x in s, f x ∂μ := rfl

end OMA.P145742

open MeasureTheory Set Filter Topology OMA.S_mo_145742 OMA.P145742 in
theorem OMA.solution : type_of% @OMA.S_mo_145742.main := by
  intro ν hfin hν
  haveI := hfin
  haveI : IsFiniteMeasure (boxMeasure ν) := by unfold boxMeasure; infer_instance
  have hνr : 0 < ν.real univ := ENNReal.toReal_pos hν.ne' (measure_ne_top _ _)
  have hm : ∀ ε, MemLp (transformed phi ε) 1 (boxMeasure ν) := fun ε => by
    rw [transformed_eq]
    exact memLp_indicator_const 1 (MeasurableSet.univ.prod (hS _)) _ (Or.inr (measure_ne_top _ _))
  refine ⟨phi, ν.real univ + 1, by linarith, fun ε _ t x => rfl, fun ε _ t => ?_,
    fun ε _ t _ => ⟨?_, ?_⟩, ⟨fun ε => toWeakSpace ℝ _ ((hm ε).toLp _), fun ε _ => ?_, ?_⟩⟩
  · exact (locallyIntegrable_const _).indicator (hS _)
  · exact memLp_indicator_const 2 (hS _) _ (Or.inr (phase_S_ne_top ν _))
  · rw [phi_sq, integral_indicator_const _ (hS _), phase_S ν _ (sq_nonneg _), smul_eq_mul]
    have : (ε - 1 / 2) ^ 2 * ν.real univ * ((ε - 1 / 2)⁻¹) ^ 2 ≤ ν.real univ := by
      rcases eq_or_ne (ε - 1 / 2) 0 with h | h
      · rw [h]; simp
      · have h2 : (ε - 1 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 h
        rw [inv_pow, mul_comm ((ε - 1 / 2) ^ 2) _, mul_assoc, mul_inv_cancel₀ h2, mul_one]
    linarith
  · simp only [weakToL1, LinearEquiv.symm_apply_apply]
    exact (hm ε).coeFn_toLp
  · intro hK
    set μ := boxMeasure ν with hμ
    let T : ℕ → Set (ℝ × Phase) := fun m => {p | p.2.1 ≤ 1 / ((m:ℝ) + 1)}
    have hT : ∀ m, MeasurableSet (T m) := fun m =>
      measurableSet_le (measurable_fst.comp measurable_snd) measurable_const
    let εs : ℕ → ℝ := fun n => 1 / 2 + 1 / ((n:ℝ) + 2)
    have hεs : ∀ n, εs n ∈ Ioc (0:ℝ) 1 := by
      intro n
      have h1 : 0 < 1 / ((n:ℝ) + 2) := by positivity
      have h2 : 1 / ((n:ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      exact ⟨by simp only [εs]; linarith, by simp only [εs]; linarith⟩
    obtain ⟨g, -, hg⟩ := hK (f := map (fun n => toWeakSpace ℝ (Lp ℝ 1 μ) ((hm (εs n)).toLp _)) atTop)
      (le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun n =>
        subset_closure (mem_image_of_mem _ (hεs n)))))
    have hval : ∀ m n, m ≤ n → ν.real univ / 2 ≤
        setInt μ (T m) ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm
          (toWeakSpace ℝ (Lp ℝ 1 μ) ((hm (εs n)).toLp _))) := by
      intro m n hmn
      rw [LinearEquiv.symm_apply_apply, setInt_apply,
        integral_congr_ae (ae_restrict_of_ae (hm (εs n)).coeFn_toLp), transformed_eq,
        integral_indicator_const _ (MeasurableSet.univ.prod (hS _)),
        measureReal_restrict_apply (MeasurableSet.univ.prod (hS _))]
      have hs : εs n - 1 / 2 = 1 / ((n:ℝ) + 2) := by simp only [εs]; ring
      rw [hs]
      have ha : (0:ℝ) < (n:ℝ) + 2 := by positivity
      have h1 : 1 / ((n:ℝ) + 2) ≤ 1 / ((m:ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by
        have : (m:ℝ) ≤ n := by exact_mod_cast hmn
        linarith)
      have h3 : 1 / ((n:ℝ) + 2) ≤ 1 := by
        rw [div_le_one ha]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have h2 : (1 / ((n:ℝ) + 2)) ^ 2 ≤ 1 / ((n:ℝ) + 2) := by
        rw [sq]; exact mul_le_of_le_one_left (by positivity) h3
      have hsub : univ ×ˢ S ((1 / ((n:ℝ) + 2)) ^ 2) ⊆ T m := by
        intro p hp
        simp only [mem_prod, S, mem_Ioc] at hp
        show p.2.1 ≤ 1 / ((m:ℝ) + 1)
        linarith [hp.2.1.2]
      rw [inter_eq_left.2 hsub, box_A ν _ (sq_nonneg _) (h2.trans h3), smul_eq_mul]
      simp only [εs, one_div, inv_inv]
      have : ((((n:ℝ) + 2)⁻¹) ^ 2 * ν.real univ) * (2 * ((n:ℝ) + 2) +
          (2⁻¹ + ((n:ℝ) + 2)⁻¹) * ((n:ℝ) + 2) ^ 2) = ν.real univ / 2 + 3 * ν.real univ * ((n:ℝ) + 2)⁻¹ := by
        field_simp
        ring
      rw [this]
      have : 0 < 3 * ν.real univ * ((n:ℝ) + 2)⁻¹ := by positivity
      linarith
    have hcont : ∀ m, Continuous fun x : WeakSpace ℝ (Lp ℝ 1 μ) =>
        setInt μ (T m) ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm x) :=
      fun m => WeakBilin.eval_continuous _ (setInt μ (T m))
    have hge : ∀ m, ν.real univ / 2 ≤ setInt μ (T m) ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm g) := by
      intro m
      have hcl : IsClosed {x : WeakSpace ℝ (Lp ℝ 1 μ) |
          ν.real univ / 2 ≤ setInt μ (T m) ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm x)} :=
        isClosed_le continuous_const (hcont m)
      have : ClusterPt g (𝓟 {x : WeakSpace ℝ (Lp ℝ 1 μ) |
          ν.real univ / 2 ≤ setInt μ (T m) ((toWeakSpace ℝ (Lp ℝ 1 μ)).symm x)}) :=
        hg.mono (le_principal_iff.2 (Filter.mem_map.2
          (Filter.eventually_atTop.2 ⟨m, fun n hn => hval m n hn⟩)))
      exact hcl.closure_subset (mem_closure_iff_clusterPt.2 this)
    set g' := (toWeakSpace ℝ (Lp ℝ 1 μ)).symm g
    have hint : Integrable g' μ := L1.integrable_coeFn g'
    have hanti : Antitone T := by
      intro a b hab p hp
      simp only [T, mem_setOf_eq] at hp ⊢
      exact hp.trans (one_div_le_one_div_of_le (by positivity) (by
        have : (a:ℝ) ≤ b := by exact_mod_cast hab
        linarith))
    have htend := tendsto_setIntegral_of_antitone (μ := μ) (f := g') hT hanti
      ⟨0, hint.integrableOn⟩
    have hnull : μ (⋂ n, T n) = 0 := by
      refine measure_mono_null (fun p hp => ?_) (box_null ν)
      simp only [mem_iInter, T, mem_setOf_eq] at hp
      refine ⟨mem_univ _, ?_, mem_univ _⟩
      show p.2.1 ≤ 0
      by_contra h
      push Not at h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      linarith [hp n]
    rw [setIntegral_measure_zero _ hnull] at htend
    have := ge_of_tendsto' htend (fun m => (setInt_apply μ (T m) g') ▸ hge m)
    linarith
