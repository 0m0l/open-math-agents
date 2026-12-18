import OMAStatements.S_mo_230591

open OMA.S_mo_230591

namespace OMA.P_mo_230591

lemma tangent_const (t : ℝ) : tangent (fun s _ => s) t = fun _ => (1 : ℝ) := by
  funext x
  simp [tangent]

lemma energy_zero (v : ℝ) :
    energyDensity (fun _ : ℝ => v) (fun _ : ℝ => v) = fun _ => (0 : ℝ) := by
  funext x
  simp [energyDensity]

end OMA.P_mo_230591

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230591.main) := by
  intro h
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (fun (s : ℝ) (_ : ℝ) => s) p.1 p.2) := by
    simpa using (contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1))
  have hE : Topology.IsEmbedding (fun (s : ℝ) (_ : ℝ) => s) := by
    apply Topology.IsEmbedding.of_comp (g := fun f : ℝ → ℝ => f 0)
    · exact continuous_pi (fun _ => continuous_id)
    · exact continuous_apply 0
    · exact Topology.IsEmbedding.id
  have hI : ∀ s t, MeasureTheory.Integrable
      (energyDensity (tangent (fun (s : ℝ) (_ : ℝ) => s) s) (tangent (fun (s : ℝ) (_ : ℝ) => s) t)) := by
    intro s t
    rw [OMA.P_mo_230591.tangent_const, OMA.P_mo_230591.tangent_const,
      OMA.P_mo_230591.energy_zero]
    exact MeasureTheory.integrable_zero _ _ _
  have hne : tangent (fun (s : ℝ) (_ : ℝ) => s) 0 ≠ 0 := by
    rw [OMA.P_mo_230591.tangent_const]
    intro h0
    have := congrFun h0 0
    simp at this
  have := h _ hF hE hI 0 hne
  rw [OMA.P_mo_230591.tangent_const, OMA.P_mo_230591.energy_zero] at this
  simp at this
