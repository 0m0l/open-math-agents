import OMAStatements.S_mo_478796
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_478796.main := by
  intro Ω _ μ _ K f _ _ hint
  constructor
  · intro H y
    set g : Ω → ℝ := fun x => K x y * f x with hg
    have hA : ∀ n, MeasurableSet (spanningSets μ n) := fun n => measurableSet_spanningSets μ n
    have hAE : AEStronglyMeasurable g μ := by
      have : AEStronglyMeasurable g (μ.restrict (⋃ n, spanningSets μ n)) := by
        rw [aestronglyMeasurable_iUnion_iff]
        intro n
        have h1 : MemLp ((spanningSets μ n).indicator (fun _ => (1:ℝ))) 2 μ := by
          rw [memLp_indicator_iff_restrict (hA n)]
          haveI : IsFiniteMeasure (μ.restrict (spanningSets μ n)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top μ n⟩
          exact memLp_const _
        have h2 := (hint _ h1 y).aestronglyMeasurable
        have h3 : (fun x => K x y * f x * (spanningSets μ n).indicator (fun _ => (1:ℝ)) x)
            = (spanningSets μ n).indicator g := by
          funext x
          by_cases hx : x ∈ spanningSets μ n <;> simp [hx, hg]
        rw [h3] at h2
        exact (aestronglyMeasurable_indicator_iff (hA n)).mp h2
      rwa [iUnion_spanningSets, Measure.restrict_univ] at this
    set g'' := hAE.mk g with hg''
    have hm : StronglyMeasurable g'' := hAE.stronglyMeasurable_mk
    have heq : g =ᵐ[μ] g'' := hAE.ae_eq_mk
    have key : ∀ n m : ℕ, ∀ᵐ x ∂μ, x ∈ spanningSets μ n → |g'' x| ≤ m → g'' x = 0 := by
      intro n m
      set S : Set Ω := spanningSets μ n ∩ {x | |g'' x| ≤ m} with hS
      have hSm : MeasurableSet S := (hA n).inter (measurableSet_le hm.measurable.abs measurable_const)
      haveI : IsFiniteMeasure (μ.restrict S) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) (measure_spanningSets_lt_top μ n)⟩
      have hh : MemLp (S.indicator g'') 2 μ := by
        rw [memLp_indicator_iff_restrict hSm]
        refine MemLp.of_bound hm.aestronglyMeasurable (m:ℝ) ?_
        rw [ae_restrict_iff' hSm]
        filter_upwards with x hx using by simpa using hx.2
      have hI := hint _ hh y
      have h0 := H _ hh y
      have hc : (fun x => K x y * f x * S.indicator g'' x) =ᵐ[μ] S.indicator (fun x => g'' x ^ 2) := by
        filter_upwards [heq] with x hx
        by_cases hxS : x ∈ S
        · simp only [Set.indicator_of_mem hxS]
          have : K x y * f x = g'' x := hx
          rw [this]; ring
        · simp [Set.indicator_of_notMem hxS]
      have hI2 : Integrable (S.indicator (fun x => g'' x ^ 2)) μ := hI.congr hc
      have h2 : ∫ x, S.indicator (fun x => g'' x ^ 2) x ∂μ = 0 := by
        rw [← integral_congr_ae hc]; exact h0
      have h3 := (integral_eq_zero_iff_of_nonneg (fun x => Set.indicator_nonneg (fun x _ => sq_nonneg _) x) hI2).mp h2
      filter_upwards [h3] with x hx hxA hxm
      have hxS : x ∈ S := ⟨hxA, hxm⟩
      simp only [Set.indicator_of_mem hxS, Pi.zero_apply] at hx
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hx
    have key2 : ∀ᵐ x ∂μ, ∀ n m : ℕ, x ∈ spanningSets μ n → |g'' x| ≤ m → g'' x = 0 := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; exact key n
    filter_upwards [heq, key2] with x hx hk
    obtain ⟨n, hn⟩ : ∃ n, x ∈ spanningSets μ n := by
      have : x ∈ ⋃ n, spanningSets μ n := by rw [iUnion_spanningSets]; trivial
      exact Set.mem_iUnion.mp this
    obtain ⟨m, hm'⟩ := exists_nat_ge |g'' x|
    have : g'' x = 0 := hk n m hn hm'
    show K x y * f x = 0
    have hx2 : K x y * f x = g'' x := hx
    rw [hx2, this]
  · intro H h _ y
    have : (fun x => K x y * f x * h x) =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [H y] with x hx
      rw [hx]; ring
    rw [integral_congr_ae this]; simp
