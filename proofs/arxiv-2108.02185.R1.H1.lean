import OMAReductions.R_arxiv_2108_02185_R1
import Mathlib
open MeasureTheory Finset OMA.S_arxiv_2108_02185

theorem OMA.solution : OMA.R_arxiv_2108_02185_R1.H1 := by
  classical
  intro n p hp h1
  let t : unitInterval := ⟨p,hp,h1⟩
  let μ := SimpleGraph.binomialRandom (Fin n) t
  have point (G : OMA.S_arxiv_2108_02185.Graph n) :
      graphWeight p G = μ.real {G} := by
    unfold graphWeight edgeCount μ
    rw [measureReal_def,SimpleGraph.binomialRandom_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.coe_toReal,
      unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
      Nat.card_eq_fintype_card, Fintype.card_fin, SimpleGraph.edgeFinset_card,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  haveI : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
    constructor
    intro G
    have e : {G} = SimpleGraph.edgeSet ⁻¹' {G.edgeSet} := by
      ext H
      simp
    rw [e]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton _)
  simp_rw [point]
  rw [sum_measureReal_singleton]
  simp
