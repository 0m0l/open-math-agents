import OMAStatements.S_arxiv_2104_02766

namespace OMAAux2104

open OMA.S_arxiv_2104_02766

theorem hol {V E G : Type} [Group G] {src dst : E → V} (g : V → G) (c : E → G) :
    ∀ {u v : V} (w : Walk src dst u v),
      holonomy (fun e => g (src e) * c e * (g (dst e))⁻¹) w = g u * holonomy c w * (g v)⁻¹ := by
  intro u v w
  induction w with
  | nil v => simp [holonomy]
  | forward e p ih => simp only [holonomy, ih]; group
  | backward e p ih => simp only [holonomy, ih]; group

end OMAAux2104

open OMA.S_arxiv_2104_02766 OMAAux2104 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  have flat : ∀ (g : V → G) (c : (E → G) × (P → X)), FullyFlat D c →
      FullyFlat D (gaugeTransform D g c) := by
    intro g c hc
    refine ⟨fun p => ?_, fun e => ?_⟩
    · simp only [gaugeTransform]
      rw [hol, hc.1 p]
      group
    · simp only [gaugeTransform]
      rw [hol, hol]
      simp only [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
      rw [hc.2 e]
  refine ⟨{ smul := fun g c => ⟨gaugeTransform D g c.1, flat g c.1 c.2⟩,
            one_smul := fun c => by
              apply Subtype.ext
              change gaugeTransform D 1 c.1 = c.1
              apply Prod.ext
              · funext e; simp [gaugeTransform]
              · funext p; simp [gaugeTransform],
            mul_smul := fun g h c => by
              apply Subtype.ext
              change gaugeTransform D (g * h) c.1 = gaugeTransform D g (gaugeTransform D h c.1)
              apply Prod.ext
              · funext e; simp only [gaugeTransform, Pi.mul_apply]; group
              · funext p; simp [gaugeTransform, mul_smul] }, fun g c => rfl⟩
