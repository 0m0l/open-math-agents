import OMAStatements.S_mo_401862

open OMA.S_mo_401862

namespace OMA.P_mo_401862

open Matrix MeasureTheory ProbabilityTheory

lemma phase_normSq {n : ℕ} (θ : Fin n → ℝ) :
    Complex.normSq (phaseMatrix θ).det = 1 := by
  unfold phaseMatrix
  rw [Matrix.det_diagonal, map_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma key {n : ℕ} (A C : Fin n → Fin n → ℂ) (θ : Fin n → ℝ) :
    gramDeterminant A C θ = determinantMagnitude A * determinantMagnitude C := by
  unfold gramDeterminant determinantMagnitude
  dsimp only
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, phase_normSq, mul_one]

lemma cont {n : ℕ} : Continuous (determinantMagnitude (n := n)) := by
  unfold determinantMagnitude
  exact Complex.continuous_normSq.comp (Continuous.matrix_det
    (continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp (continuous_apply i)))

end OMA.P_mo_401862

theorem OMA.solution : type_of% @OMA.S_mo_401862.main := by
  intro n Ω _ μ _ A C θ hA hC a c mul
  have hm : Measurable (determinantMagnitude (n := n)) := OMA.P_mo_401862.cont.measurable
  have hmul : Measurable mul := measurable_fst.mul measurable_snd
  have ha : Measurable a := hm.comp hA
  have hc : Measurable c := hm.comp hC
  have hpt : (fun ω => gramDeterminant (A ω) (C ω) (θ ω)) = mul ∘ (fun ω => (a ω, c ω)) :=
    funext fun ω => OMA.P_mo_401862.key (A ω) (C ω) (θ ω)
  rw [hpt, ← MeasureTheory.Measure.map_map hmul (ha.prodMk hc)]
  refine ⟨rfl, fun hind => ?_⟩
  have h2 : ProbabilityTheory.IndepFun a c μ := hind.comp hm hm
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hc.aemeasurable).1 h2]
