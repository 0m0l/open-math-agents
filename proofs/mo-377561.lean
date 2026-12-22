import OMAStatements.S_mo_377561
import Mathlib

open MeasureTheory

namespace MO377561

lemma intb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ ω, 0 ≤ f ω ∧ f ω ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hC ω).1]; exact (hC ω).2))

lemma general {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {n : ℕ}
    (h : Fin n → ℝ) (hh : ∀ i, 0 ≤ h i) :
    ∀ s : Finset (Fin n), ∀ (S : Ω → ℝ) (β : Fin n → ℝ), Measurable S →
      (∀ ω, 0 ≤ S ω ∧ S ω ≤ ∑ i ∈ s, h i) → ∑ i ∈ s, β i = ∫ ω, S ω ∂μ →
      (∀ A ⊆ s, ∑ i ∈ A, β i ≤ ∫ ω, min (S ω) (∑ i ∈ A, h i) ∂μ) →
      ∃ Y : Fin n → Ω → ℝ, (∀ i, Measurable (Y i)) ∧
        (∀ i ∈ s, ∀ ω, 0 ≤ Y i ω ∧ Y i ω ≤ h i) ∧ (∀ ω, ∑ i ∈ s, Y i ω = S ω) ∧
        (∀ i ∈ s, ∫ ω, Y i ω ∂μ = β i) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro S β _ hb _ _
    refine ⟨fun _ _ => 0, fun _ => measurable_const, by simp, ?_, by simp⟩
    intro ω
    have := hb ω
    simp only [Finset.sum_empty] at this ⊢
    linarith [this.1, this.2]
  | insert j s hj ih =>
    intro S β hS hb hsum hA
    rw [Finset.sum_insert hj] at hsum
    set H := ∑ i ∈ s, h i with hHdef
    have hH : 0 ≤ H := Finset.sum_nonneg (fun i _ => hh i)
    have hSb : ∀ ω, 0 ≤ S ω ∧ S ω ≤ h j + H := by
      intro ω; have := hb ω; rwa [Finset.sum_insert hj] at this
    have hj0 := hh j
    have intS : Integrable S μ := intb μ hS (h j + H) hSb
    have intmin : ∀ c, 0 ≤ c → Integrable (fun ω => min (S ω) c) μ := fun c hc =>
      intb μ (hS.min measurable_const) c (fun ω => ⟨le_min (hSb ω).1 hc, min_le_right _ _⟩)
    let g : ℝ → Ω → ℝ := fun x ω => max 0 (min (S ω - x) (h j))
    have g_meas : ∀ x, Measurable (g x) := fun x =>
      measurable_const.max ((hS.sub measurable_const).min measurable_const)
    have g_bd : ∀ x ω, 0 ≤ g x ω ∧ g x ω ≤ h j := fun x ω =>
      ⟨le_max_left _ _, max_le hj0 (min_le_right _ _)⟩
    have intg : ∀ x, Integrable (g x) μ := fun x => intb μ (g_meas x) (h j) (g_bd x)
    have hcont : Continuous (fun x => ∫ ω, g x ω ∂μ) := by
      refine continuous_of_dominated (bound := fun _ => h j)
        (fun x => (g_meas x).aestronglyMeasurable) (fun x => ae_of_all _ (fun ω => ?_))
        (integrable_const _) (ae_of_all _ (fun ω => ?_))
      · rw [Real.norm_eq_abs, abs_of_nonneg (g_bd x ω).1]; exact (g_bd x ω).2
      · exact continuous_const.max ((continuous_const.sub continuous_id).min continuous_const)
    have f0 : β j ≤ ∫ ω, g 0 ω ∂μ := by
      have h1 := hA {j} (by simp)
      simp only [Finset.sum_singleton] at h1
      refine h1.trans (le_of_eq (integral_congr_ae (ae_of_all _ (fun ω => ?_))))
      simp only [g, sub_zero]
      exact (max_eq_right (le_min (hSb ω).1 hj0)).symm
    have fH : ∫ ω, g H ω ∂μ ≤ β j := by
      have h1 := hA s (Finset.subset_insert j s)
      have e : ∀ ω, g H ω = S ω - min (S ω) H := by
        intro ω
        have := hSb ω
        simp only [g, max_def, min_def]
        split_ifs <;> linarith
      rw [integral_congr_ae (ae_of_all _ e), integral_sub intS (intmin H hH)]
      rw [← hHdef] at h1
      linarith
    obtain ⟨x, ⟨hx0, hxH⟩, hx⟩ := intermediate_value_Icc' hH hcont.continuousOn ⟨fH, f0⟩
    simp only at hx
    have hS' : ∀ ω, 0 ≤ S ω - g x ω ∧ S ω - g x ω ≤ H := by
      intro ω
      have := hSb ω
      simp only [g, max_def, min_def]
      split_ifs <;> constructor <;> linarith
    have hsum' : ∑ i ∈ s, β i = ∫ ω, (S ω - g x ω) ∂μ := by
      rw [integral_sub intS (intg x), hx]; linarith
    have hA' : ∀ A ⊆ s, ∑ i ∈ A, β i ≤ ∫ ω, min (S ω - g x ω) (∑ i ∈ A, h i) ∂μ := by
      intro A hAs
      have hc0 : 0 ≤ ∑ i ∈ A, h i := Finset.sum_nonneg (fun i _ => hh i)
      rcases le_total (∑ i ∈ A, h i) x with hc | hc
      · have e : ∀ ω, min (S ω - g x ω) (∑ i ∈ A, h i) = min (S ω) (∑ i ∈ A, h i) := by
          intro ω
          have := hSb ω
          simp only [g, max_def, min_def]
          split_ifs <;> linarith
        rw [integral_congr_ae (ae_of_all _ e)]
        exact hA A (hAs.trans (Finset.subset_insert j s))
      · have e : ∀ ω, min (S ω - g x ω) (∑ i ∈ A, h i) =
            min (S ω) (h j + ∑ i ∈ A, h i) - g x ω := by
          intro ω
          have := hSb ω
          simp only [g, max_def, min_def]
          split_ifs <;> linarith
        rw [integral_congr_ae (ae_of_all _ e), integral_sub (intmin _ (by linarith)) (intg x), hx]
        have hjA : j ∉ A := fun hm => hj (hAs hm)
        have h1 := hA (insert j A) (Finset.insert_subset_insert j hAs)
        rw [Finset.sum_insert hjA, Finset.sum_insert hjA] at h1
        linarith
    obtain ⟨Y, hYm, hYb, hYs, hYi⟩ := ih (fun ω => S ω - g x ω) β (hS.sub (g_meas x)) hS' hsum' hA'
    have hne : ∀ i ∈ s, i ≠ j := fun i hi e => hj (e ▸ hi)
    refine ⟨fun i => if i = j then g x else Y i, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · simp only [hi, if_true]; exact g_meas x
      · simp only [hi, if_false]; exact hYm i
    · intro i hi ω
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp only [if_true]; exact g_bd x ω
      · simp only [hne i hi', if_false]; exact hYb i hi' ω
    · intro ω
      rw [Finset.sum_insert hj]
      show (if j = j then g x else Y j) ω + ∑ i ∈ s, (if i = j then g x else Y i) ω = S ω
      rw [if_pos rfl, Finset.sum_congr rfl (fun i hi =>
        show (if i = j then g x else Y i) ω = Y i ω by rw [if_neg (hne i hi)]), hYs ω]
      ring
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp only [if_true]; exact hx
      · simp only [hne i hi', if_false]; exact hYi i hi'

theorem final : type_of% @OMA.S_mo_377561.main := by
  intro Ω _ μ _ n h α S hh hsum hα hS hS01
  have intX : ∀ X : Ω → ℝ, Measurable X → (∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) → Integrable X μ :=
    fun X hX hb => intb μ hX 1 (fun ω => hb ω)
  constructor
  · rintro ⟨X, hXm, hX01, hXs, hXi⟩
    have intT : ∀ A : Finset (Fin n), Integrable (fun ω => ∑ i ∈ A, h i * X i ω) μ :=
      fun A => integrable_finsetSum _ (fun i _ => (intX _ (hXm i) (hX01 i)).const_mul _)
    have eqA : ∀ A : Finset (Fin n), ∫ ω, ∑ i ∈ A, h i * X i ω ∂μ = ∑ i ∈ A, h i * α i := by
      intro A
      rw [integral_finsetSum _ (fun i _ => (intX _ (hXm i) (hX01 i)).const_mul _)]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [integral_const_mul, hXi i]
    constructor
    · rw [← eqA Finset.univ]
      exact integral_congr_ae (hXs.mono (fun ω hω => hω.symm))
    · intro A
      rw [← eqA A]
      have hc0 : 0 ≤ ∑ i ∈ A, h i := Finset.sum_nonneg (fun i _ => hh i)
      refine integral_mono_ae (intT A) (intb μ (hS.min measurable_const) (∑ i ∈ A, h i)
        (fun ω => ⟨le_min (hS01 ω).1 hc0, min_le_right _ _⟩)) (hXs.mono (fun ω hω => ?_))
      refine le_min ?_ ?_
      · rw [← hω]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun i _ _ => mul_nonneg (hh i) (hX01 i ω).1)
      · exact Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (hh i) (hX01 i ω).2)
  · rintro ⟨hE, hA⟩
    obtain ⟨Y, hYm, hYb, hYs, hYi⟩ := general μ h hh Finset.univ S (fun i => h i * α i) hS
      (fun ω => ⟨(hS01 ω).1, hsum ▸ (hS01 ω).2⟩) hE.symm (fun A _ => hA A)
    have hY0 : ∀ i, h i = 0 → ∀ ω, Y i ω = 0 := by
      intro i hi ω
      have := hYb i (Finset.mem_univ i) ω
      rw [hi] at this
      linarith [this.1, this.2]
    refine ⟨fun i ω => if h i = 0 then α i else Y i ω / h i, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : h i = 0
      · simp only [hi, if_true]; exact measurable_const
      · simp only [hi, if_false]; exact (hYm i).div_const _
    · intro i ω
      by_cases hi : h i = 0
      · simp only [hi, if_true]; exact ⟨(hα i).1.le, (hα i).2.le⟩
      · simp only [hi, if_false]
        have hp : 0 < h i := lt_of_le_of_ne (hh i) (Ne.symm hi)
        have := hYb i (Finset.mem_univ i) ω
        exact ⟨div_nonneg this.1 hp.le, (div_le_one hp).2 this.2⟩
    · refine ae_of_all _ (fun ω => ?_)
      rw [← hYs ω]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : h i = 0
      · simp only [hi, if_true, zero_mul]; exact (hY0 i hi ω).symm
      · simp only [hi, if_false]; field_simp
    · intro i
      by_cases hi : h i = 0
      · simp [hi]
      · simp only [hi, if_false]
        rw [integral_div, hYi i (Finset.mem_univ i)]
        field_simp

end MO377561

theorem OMA.solution : type_of% @OMA.S_mo_377561.main := MO377561.final
