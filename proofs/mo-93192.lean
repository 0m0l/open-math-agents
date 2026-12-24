import OMAStatements.S_mo_93192

open OMA.S_mo_93192 Filter Set
open scoped Topology

private lemma product_criterion (k : ℕ) {ι : Type} :
    ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      (U : Set E) (f : E → ι → ℝ),
      Bastiani k U f ↔ ∀ i, Bastiani k U (fun x => f x i) := by
  induction k with
  | zero =>
    intro E _ _ _ U f
    exact continuousOn_pi
  | succ k ih =>
    intro E _ _ _ U f
    constructor
    · rintro ⟨hc,df,hd,hk⟩ i
      exact ⟨continuousOn_pi.mp hc i, fun p => df p i,
        fun x hx v => tendsto_pi_nhds.mp (hd x hx v) i, (ih _ _).mp hk i⟩
    · intro h
      choose df hd hk using fun i => (h i).2
      refine ⟨continuousOn_pi.mpr (fun i => (h i).1), fun p i => df i p, ?_, (ih _ _).mpr hk⟩
      intro x hx v
      exact tendsto_pi_nhds.mpr fun i => hd i x hx v

theorem OMA.solution : type_of% @OMA.S_mo_93192.main := by
  intro E ι _ _ _ _ _ _ U _ f
  exact ⟨fun h i k => (product_criterion _ _ _).mp (h k) i,
    fun h k => (product_criterion _ _ _).mpr (fun i => h i k)⟩
