import OMAStatements.S_mo_54338

open OMA.S_mo_54338
open Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_54338.main) := by
  intro h
  letI : ChartedSpace PUnit ℕ := ChartedSpace.ofDiscreteTopology
  letI : IsManifold (modelWithCornersSelf ℂ PUnit) ⊤ ℕ :=
    IsManifold.of_discreteTopology _
  have hex : ∃ f : ℕ → ℝ, Exhaustion (E := PUnit) f := by
    refine ⟨fun n => (n : ℝ), ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      have heq : ((fun n : ℕ => (n : ℝ)) ∘ e.symm) =
          (fun _ : PUnit => (e.symm PUnit.unit : ℝ)) := by
        funext y
        rw [Subsingleton.elim y PUnit.unit]
        rfl
      rw [heq]
      exact contDiffOn_const
    · intro e he x v r hr hd
      have heq : (fun z : ℂ => (e.symm (x + z • v) : ℝ)) =
          (fun _ : ℂ => (e.symm x : ℝ)) := by
        funext z
        rw [Subsingleton.elim (x + z • v) x]
      change (e.symm x : ℝ) ≤ Real.circleAverage _ 0 r
      rw [heq, Real.circleAverage_const]
    · intro a
      obtain ⟨N, hN⟩ := exists_nat_gt a
      apply (Set.finite_Iic N).subset _ |>.isCompact
      intro n hn
      change (n : ℝ) ≤ a at hn
      change n ≤ N
      exact_mod_cast (hn.trans hN.le)
  obtain ⟨f, hf, K, hK, hder⟩ := h PUnit ℕ hex
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem K).mp hK.ne_univ
  exact hder x hx (hasFDerivAt_of_subsingleton _ _).fderiv
