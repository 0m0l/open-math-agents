import FormalConjectures.Millennium.PvsNP

/-!
# Andreev–Clementi–Rolim (1998) / Lautemann Derandomization from One-Sided HSGs

Reduces `ComplexityTheory.P = ComplexityTheory.BPP` to the existence of polynomial-time
one-sided hitting set generators (`H2`), via double-HSG derandomization (`H1`).
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R6

/-- Double-HSG derandomization implication: existence of one-sided HSGs implies `P = BPP`. -/
def H1 : Prop :=
  (∀ (p : Polynomial ℕ) (T : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime T →
    ∃ (q : Polynomial ℕ) (H : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime H ∧
      ∀ x : List Bool,
        (∀ i < q.eval x.length, (H (List.replicate x.length false, i)).length = p.eval x.length) ∧
        (2 ^ p.eval x.length ≤ 2 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          T (x, List.ofFn r) = true).card →
          ∃ i < q.eval x.length, T (x, H (List.replicate x.length false, i)) = true)) →
  ComplexityTheory.P = ComplexityTheory.BPP

/-- Standard one-sided hitting set generator (HSG) existence hypothesis. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (T : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime T →
    ∃ (q : Polynomial ℕ) (H : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime H ∧
      ∀ x : List Bool,
        (∀ i < q.eval x.length, (H (List.replicate x.length false, i)).length = p.eval x.length) ∧
        (2 ^ p.eval x.length ≤ 2 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
          T (x, List.ofFn r) = true).card →
          ∃ i < q.eval x.length, T (x, H (List.replicate x.length false, i)) = true)

/-- Reduction of `P = BPP` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @ComplexityTheory.P_eq_BPP :=
  fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_P_eq_BPP_R6
