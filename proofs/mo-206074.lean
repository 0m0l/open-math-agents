import OMAStatements.S_mo_206074

open OMA.S_mo_206074
open MeasureTheory
open scoped InnerProductSpace BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_206074.main := by
  constructor
  · intro V _ _ _ K _ _ _ μ _ _ ρ hmul hunit hint v₀ hnorm hfix hsph A
    classical
    letI : CompleteSpace V := FiniteDimensional.complete ℂ V
    have hself : ⟪v₀, v₀⟫_ℂ = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hnorm]
    have havg (v : V) : (∫ k, ρ k v ∂μ) = ⟪v₀, v⟫_ℂ • v₀ := by
      let w := ∫ k, ρ k v ∂μ
      have hw (g : K) : ρ g w = w := by
        calc
          ρ g w = ∫ k, ρ g (ρ k v) ∂μ :=
            ((ρ g).integral_comp_comm (hint v)).symm
          _ = ∫ k, ρ (g * k) v ∂μ := by
            congr 1
            funext k
            rw [hmul]
            rfl
          _ = w := integral_mul_left_eq_self (fun k => ρ k v) g
      have hc : ⟪v₀, w⟫_ℂ = ⟪v₀, v⟫_ℂ := by
        calc
          ⟪v₀, w⟫_ℂ = ∫ k, ⟪v₀, ρ k v⟫_ℂ ∂μ :=
            ((innerSL ℂ v₀).integral_comp_comm (hint v)).symm
          _ = ∫ _ : K, ⟪v₀, v⟫_ℂ ∂μ := by
            congr 1
            funext k
            simpa only [hfix k] using hunit k v₀ v
          _ = _ := by simp [integral_const, measureReal_def]
      obtain ⟨c, heq⟩ := Submodule.mem_span_singleton.mp (hsph w hw)
      have hc' : c = ⟪v₀, v⟫_ℂ := by
        simpa only [← heq, inner_smul_right, hself, mul_one] using hc
      exact heq.symm.trans (congrArg (fun z : ℂ => z • v₀) hc')
    let b := stdOrthonormalBasis ℂ V
    let L (i : Fin (Module.finrank ℂ V)) := (innerSL ℂ (b i)).comp A
    have htrace (k : K) :
        LinearMap.trace ℂ V (A.toLinearMap.comp (ρ k).toLinearMap) =
          ∑ i, L i (ρ k (b i)) :=
      LinearMap.trace_eq_sum_inner _ b
    simp_rw [htrace]
    rw [integral_finsetSum Finset.univ (fun i _ => (L i).integrable_comp (hint (b i)))]
    simp_rw [fun i => (L i).integral_comp_comm (hint (b i)), havg]
    calc
      (∑ i, L i (⟪v₀, b i⟫_ℂ • v₀)) =
          LinearMap.trace ℂ V (InnerProductSpace.rankOne ℂ (A v₀) v₀).toLinearMap := by
        rw [LinearMap.trace_eq_sum_inner _ b]
        apply Finset.sum_congr rfl
        intro i _
        change ⟪b i, A (⟪v₀, b i⟫_ℂ • v₀)⟫_ℂ =
          ⟪b i, InnerProductSpace.rankOne ℂ (A v₀) v₀ (b i)⟫_ℂ
        rw [map_smul, InnerProductSpace.rankOne_apply]
      _ = _ := InnerProductSpace.trace_rankOne _ _
  · intro m hm lam hdom hnn
    constructor
    · rintro ⟨mu, hinter, hzero⟩ i hi
      let j : Fin (m - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hj : (⟨j.val + 1, by have := j.isLt; omega⟩ : Fin m) = i := by
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega
      have h := (hinter j).1
      rw [hzero j, hj] at h
      exact le_antisymm h (hnn i)
    · intro h
      refine ⟨fun _ => 0, fun i => ⟨?_, hnn _⟩, fun _ => rfl⟩
      exact (h ⟨i.val + 1, by have := i.isLt; omega⟩ (by simp)).le
