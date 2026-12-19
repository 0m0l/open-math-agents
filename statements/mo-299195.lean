import Mathlib

/-!
# A topology on the algebraic numbers with continuous Galois action

Source: https://mathoverflow.net/questions/299195

The normalized trace to the rationals gives each algebraic number two coordinates:
its rational trace and its deviation from that trace. Give the first coordinate its
usual topology and the second coordinate the discrete topology. The completion uses
the same coordinates with the rationals replaced by the reals. The absolute Galois
group has its Krull topology throughout.
-/

namespace OMA.S_mo_299195

abbrev Qbar := AlgebraicClosure ℚ
abbrev GaloisGroup := Qbar ≃ₐ[ℚ] Qbar

instance : Algebra.IsIntegral ℚ Qbar :=
  Algebra.isAlgebraic_iff_isIntegral.mp (AlgebraicClosure.isAlgebraic ℚ)

noncomputable def trace : Qbar →ₗ[ℚ] ℚ := Algebra.normalizedTrace ℚ Qbar

/-- The discrete coordinate consists of the elements of normalized trace zero. -/
structure TraceZero where
  val : Qbar
  trace_val : trace val = 0

instance : UniformSpace TraceZero := ⊥
instance : DiscreteUniformity TraceZero := ⟨rfl⟩

/-- Remove the rational trace from an algebraic number. -/
noncomputable def tracePart (x : Qbar) : TraceZero :=
  ⟨x - algebraMap ℚ Qbar (trace x), by
    unfold trace
    rw [map_sub, Algebra.normalizedTrace_algebraMap_apply ℚ ℚ Qbar,
      Algebra.normalizedTrace_self_apply, sub_self]⟩

noncomputable def coordinates (x : Qbar) : ℚ × TraceZero := (trace x, tracePart x)

/-- The embedding into the real product defining the uniformity. -/
noncomputable def completionMap (x : Qbar) : ℝ × TraceZero := (↑(trace x), tracePart x)

noncomputable scoped instance : UniformSpace Qbar :=
  UniformSpace.comap completionMap inferInstance

/-- A Galois automorphism fixes the real coordinate and acts on the trace-zero coordinate. -/
noncomputable def actOnTraceZero (p : GaloisGroup × TraceZero) : TraceZero :=
  ⟨p.1 p.2.val, by
    change Algebra.normalizedTrace ℚ Qbar (p.1.toAlgHom p.2.val) = 0
    rw [Algebra.normalizedTrace_map]
    exact p.2.trace_val⟩

noncomputable def actOnCompletion (p : GaloisGroup × (ℝ × TraceZero)) : ℝ × TraceZero :=
  (p.2.1, actOnTraceZero (p.1, p.2.2))

/-- The topology is Hausdorff and nondiscrete. Both Galois actions are jointly continuous,
and the real product identifies the Hausdorff uniform completion and its embedding. -/
theorem main :
    T2Space Qbar ∧ ¬ DiscreteTopology Qbar ∧
    IsUniformEmbedding coordinates ∧ Function.Surjective coordinates ∧
    Continuous (fun p : GaloisGroup × Qbar => p.1 p.2) ∧
    Continuous actOnCompletion ∧
    (∀ (g : GaloisGroup) (x : Qbar),
      completionMap (g x) = actOnCompletion (g, completionMap x)) ∧
    ∃ e : UniformSpace.Completion Qbar ≃ᵤ (ℝ × TraceZero),
      ∀ x : Qbar, e (x : UniformSpace.Completion Qbar) = completionMap x := by
  sorry

end OMA.S_mo_299195
