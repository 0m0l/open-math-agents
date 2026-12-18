import OMAStatements.S_mo_206074
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped InnerProductSpace
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_206074.main := by
  constructor
  · intro V _ _ _ K _ _ _ μ _ _ ρ hρ_mul hρ_unit hρ_int v₀ hv₀_norm hv₀_fix h_sph A
    have : CompleteSpace V := FiniteDimensional.complete ℂ V
    have hv₀_inner : ⟪v₀, v₀⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv₀_norm]
      simp
    have hP : ∀ v : V, (∫ k, ρ k v ∂μ) = ⟪v₀, v⟫_ℂ • v₀ := by
      intro v
      have hfix : ∀ g : K, ρ g (∫ k, ρ k v ∂μ) = ∫ k, ρ k v ∂μ := by
        intro g
        rw [← (ρ g).integral_comp_comm (hρ_int v)]
        have hcomp : (fun k => ρ g (ρ k v)) = fun k => ρ (g * k) v := by
          funext k
          rw [hρ_mul g k]
          rfl
        rw [hcomp]
        exact MeasureTheory.integral_mul_left_eq_self (fun k => ρ k v) g
      have hmem : (∫ k, ρ k v ∂μ) ∈ Submodule.span ℂ ({v₀} : Set V) := h_sph _ hfix
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hc_eq : c = ⟪v₀, v⟫_ℂ := by
        have h1 : ⟪v₀, ∫ k, ρ k v ∂μ⟫_ℂ = c := by
          rw [← hc, inner_smul_right, hv₀_inner, mul_one]
        rw [← h1]
        have h2 : ⟪v₀, ∫ k, ρ k v ∂μ⟫_ℂ = ∫ k, ⟪v₀, ρ k v⟫_ℂ ∂μ := by
          exact ((innerSL ℂ v₀).integral_comp_comm (hρ_int v)).symm
        rw [h2]
        have h3 : (fun k => ⟪v₀, ρ k v⟫_ℂ) = fun _ => ⟪v₀, v⟫_ℂ := by
          funext k
          calc ⟪v₀, ρ k v⟫_ℂ
              = ⟪ρ k v₀, ρ k v⟫_ℂ := by rw [hv₀_fix k]
            _ = ⟪v₀, v⟫_ℂ := hρ_unit k v₀ v
        rw [h3, integral_const, probReal_univ, one_smul]
      rw [← hc, hc_eq]
    let b := stdOrthonormalBasis ℂ V
    have htr : ∀ k : K,
        LinearMap.trace ℂ V (A.toLinearMap.comp (ρ k).toLinearMap) =
          ∑ i, ⟪b i, A (ρ k (b i))⟫_ℂ := by
      intro k
      rw [LinearMap.trace_eq_sum_inner _ b]
      rfl
    simp_rw [htr]
    rw [integral_finsetSum]
    · have hterm : ∀ i, (∫ k, ⟪b i, A (ρ k (b i))⟫_ℂ ∂μ) = ⟪v₀, b i⟫_ℂ * ⟪b i, A v₀⟫_ℂ := by
        intro i
        have hcomm :
            (∫ k, ⟪b i, A (ρ k (b i))⟫_ℂ ∂μ) =
              ⟪b i, A (∫ k, ρ k (b i) ∂μ)⟫_ℂ := by
          exact ((innerSL ℂ (b i)).comp A).integral_comp_comm (hρ_int (b i))
        rw [hcomm, hP (b i), map_smul, inner_smul_right]
      simp_rw [hterm]
      exact b.sum_inner_mul_inner v₀ (A v₀)
    · intro i _
      exact ((innerSL ℂ (b i)).comp A).integrable_comp (hρ_int (b i))
  · intro m hm lam hdom hnn
    constructor
    · rintro ⟨mu, hinter, hmu0⟩ i hi
      have hi1 : i.1 - 1 < m - 1 := by omega
      let j : Fin (m - 1) := ⟨i.1 - 1, hi1⟩
      have hj := (hinter j).1
      have hidx : (⟨j.1 + 1, by omega⟩ : Fin m) = i := by
        ext
        simp [j]
        omega
      rw [hidx, hmu0 j] at hj
      exact le_antisymm hj (hnn i)
    · intro hzero
      refine ⟨fun _ => 0, fun i => ?_, fun _ => rfl⟩
      constructor
      · have hge1 : 1 ≤ i.1 + 1 := by omega
        rw [hzero ⟨i.1 + 1, by omega⟩ hge1]
      · exact hnn ⟨i.1, by omega⟩
