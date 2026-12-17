import OMAStatements.S_mo_427805
import Mathlib

-- Problem: a group in a neighbourhood of a Zariski dense subgroup (MathOverflow 427805)
-- Iwasawa decomposition SL(2,ℝ) = SO(2) · B with B upper triangular: SO(2) is compact, so it
-- lies in some ball B_r(1) of the given metric, hence every g ∈ SL(2,ℝ) is in B_r(1) · B, while
-- the subgroup B lies in the Zariski-closed set {g₁₀ = 0}.

namespace OMA.P427805

open OMA.S_mo_427805

noncomputable def F (z : Metric.sphere (0 : ℂ) 1) : SL2 :=
  ⟨!![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re], by
    have h : Complex.normSq (z : ℂ) = 1 := by
      have hz := z.2
      rw [mem_sphere_zero_iff_norm] at hz
      rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    rw [Complex.normSq_apply] at h
    rw [Matrix.det_fin_two_of]
    linarith⟩

theorem F_cont : Continuous F := by
  apply Continuous.subtype_mk
  have hre : Continuous fun z : Metric.sphere (0 : ℂ) 1 => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun z : Metric.sphere (0 : ℂ) 1 => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · simpa using hre
  · exact him.neg.congr (fun z => by simp)
  · simpa using him
  · simpa using hre

def Bsub : Subgroup SL2 where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_setOf_eq] at *
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, hh]
    ring
  inv_mem' := by
    intro g hg
    simp only [Set.mem_setOf_eq] at *
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [hg]

def g0 : SL2 := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩

end OMA.P427805

open OMA.S_mo_427805 OMA.P427805 in
theorem OMA.solution : type_of% @OMA.S_mo_427805.main := by
  intro m hm _
  have hcs : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK : IsCompact (Set.range F) := isCompact_range F_cont
  have hK' : @IsCompact SL2 m.toUniformSpace.toTopologicalSpace (Set.range F) := by
    rw [hm]; exact hK
  have hb := @IsCompact.isBounded SL2 m.toPseudoMetricSpace _ hK'
  obtain ⟨r, hr⟩ := (@Metric.isBounded_iff_subset_ball SL2 (Set.range F) m.toPseudoMetricSpace 1).1 hb
  have h1 : (1 : SL2) ∈ Set.range F := by
    refine ⟨⟨1, by simp⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  have hr0 : 0 < r := by
    have := hr h1
    rw [@Metric.mem_ball SL2 m.toPseudoMetricSpace, @dist_self SL2 m.toPseudoMetricSpace] at this
    exact this
  refine ⟨r, (Bsub : Set SL2), hr0, fun Γ _ g _ => ?_, ?_⟩
  · set a := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    set b := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    set c := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    set d := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    have hdet : a * d - b * c = 1 := by
      have := g.2
      rw [Matrix.det_fin_two] at this
      exact this
    have hpos : 0 < a ^ 2 + c ^ 2 := by
      by_contra hn
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
      have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
      rw [ha, hc] at hdet
      simp at hdet
    set ρ := Real.sqrt (a ^ 2 + c ^ 2) with hρdef
    have hρ : 0 < ρ := Real.sqrt_pos.2 hpos
    have hρ2 : ρ ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt hpos.le
    have hz : (⟨a / ρ, c / ρ⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      field_simp
      linarith
    let l : SL2 := ⟨!![ρ, (a * b + c * d) / ρ; 0, 1 / ρ], by
      rw [Matrix.det_fin_two_of]; field_simp; ring⟩
    refine ⟨F ⟨_, hz⟩, hr ⟨⟨_, hz⟩, rfl⟩, l, ?_, ?_⟩
    · show (l : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
      simp [l]
    · ext i j
      rw [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [F, l, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
      all_goals first
        | rfl
        | linear_combination b * hρ2 - c * hdet
        | linear_combination -(b * hρ2 - c * hdet)
        | linear_combination d * hρ2 + a * hdet
        | linear_combination -(d * hρ2 + a * hdet)
  · intro hd
    rw [Subgroup.closure_eq] at hd
    have := hd (MvPolynomial.X (1, 0)) (fun g hg => by rw [MvPolynomial.eval_X]; exact hg) g0
    simp [g0] at this
