import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
Formal statement of the physics problem golay-logical-zero-five-cnot-layers:
Can five layers prepare the Golay logical zero with at most 44 CNOTs?
https://lefttosolve.com/physics/p/golay-logical-zero-five-cnot-layers

Ancilla-free preparation of the binary quantum Golay logical zero.
Wire k carries the coefficient of x^k in the specified cyclic coordinates.

Written by @magnusbjorklof (https://github.com/lefttosolve2/open-math-agents/pull/217933).
-/

namespace OMA.S_golay_logical_zero_five_cnot_layers

abbrev Wire := Fin 23
abbrev Bits := Wire → Bool
abbrev State := Bits → ℂ

/-- The nonzero positions of x^j (1 + x² + x⁴ + x⁵ + x⁶ + x¹⁰ + x¹¹). -/
def row (j : Fin 12) : Finset Wire :=
  Finset.univ.filter fun k =>
    k.val ∈ ([0, 2, 4, 5, 6, 10, 11] : List ℕ).map (fun d => j.val + d)

/-- Orthogonality to each generator row over the field of two elements. -/
def inDual (x : Bits) : Prop :=
  ∀ j : Fin 12, ((row j).filter (fun k => x k = true)).card % 2 = 0

noncomputable def logicalZero (x : Bits) : ℂ := by
  classical
  exact if inDual x then ((Real.sqrt (2 ^ 11) : ℝ) : ℂ)⁻¹ else 0

def initial (x : Bits) : ℂ :=
  if x = (fun _ => false) then 1 else 0

inductive LocalGate
  | hadamard (wire : Wire)
  | phase (wire : Wire)

/-- Action on amplitudes in the computational basis. -/
noncomputable def applyLocal (v : State) : LocalGate → State
  | .hadamard k => fun x =>
      (v (Function.update x k false) +
        (if x k then -v (Function.update x k true) else v (Function.update x k true))) /
        (Real.sqrt 2 : ℂ)
  | .phase k => fun x => (if x k then Complex.I else 1) * v x

/-- A pair stores the control first and the target second. CNOT is its own inverse. -/
def applyCnot (v : State) (gate : Wire × Wire) : State :=
  fun x => v (Function.update x gate.2 (xor (x gate.1) (x gate.2)))

structure Layer where
  localBefore : List LocalGate
  cnots : List (Wire × Wire)
  disjoint : (cnots.flatMap (fun p => [p.1, p.2])).Nodup

noncomputable def applyLayer (v : State) (layer : Layer) : State :=
  layer.cnots.foldl applyCnot (layer.localBefore.foldl applyLocal v)

/-- Free local Cliffords are allowed before each layer and after the last.
The wire order in the final amplitude comparison is fixed. -/
theorem main :
    ∃ (layers : List Layer) (localAfter : List LocalGate) (phase : ℂ),
      layers.length ≤ 5 ∧ (layers.map (fun layer => layer.cnots.length)).sum ≤ 44 ∧
      ‖phase‖ = 1 ∧ ∀ x : Bits,
        (localAfter.foldl applyLocal (layers.foldl applyLayer initial)) x =
          phase * logicalZero x := by
  sorry

end OMA.S_golay_logical_zero_five_cnot_layers
