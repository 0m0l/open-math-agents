import OMAStatements.S_mo_236183
open MeasureTheory Set
-- Lower bound: the box univ.pi B lies in the preimage (Measure.pi_pi is simp). Upper bound: apply the lower
-- bound to the complement and use prob_compl_le_one_sub_of_le_prob.
theorem OMA.solution : type_of% @OMA.S_mo_236183.main := fun m _ μ _ Y hY hsel A hA =>
  have L (B : Set ℝ) : μ B ^ m ≤ Measure.pi (fun _ => μ) (Y ⁻¹' B) :=
    le_of_eq_of_le (by simp) (measure_mono (s := univ.pi fun _ => B) fun x hx => by cases hsel x; simp_all)
  Measure.map_apply hY hA ▸ ⟨L A, by simpa [prob_compl_eq_one_sub hA] using prob_compl_le_one_sub_of_le_prob (L Aᶜ) (hY hA.compl)⟩
