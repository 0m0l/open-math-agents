import Mathlib

/-!
# Is P strictly smaller than NP ∩ coNP?

Source: https://www.math.ias.edu/files/mathandcomp.pdf
Reference: TCS500 (https://vaclavrozhon.github.io/TCS500/catalog.csv),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Computation.lean#L121
Credit: @sbkoth

Open problem: is there a decision language `L ⊆ {0, 1}*` such that both `L` and its
complement `Lᶜ` belong to `NP`, yet `L` does not belong to `P`?

Conventions:
* Deterministic polynomial-time deciders are modeled by Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool`, outputting a single Boolean bit
  `fun b => [b]`, with finite stack alphabets `∀ k, Finite (machine.tm.Γ k)`.
* `InNP L` uses a deterministic polynomial-time verifier `V` taking a self-delimiting pair
  encoding `encodePair x w := x.flatMap (fun b => [true, b]) ++ [false, false] ++ w` of the
  input `x` and a witness `w` of length at most `p.eval x.length` for a fixed polynomial `p`.
* `coNP` is simply `InNP (fun x => ¬ L x)`.
* `main` states that `P ≠ NP ∩ coNP` (i.e., `∃ L, InNP L ∧ InNP (¬L) ∧ ¬ InP L`). A proof of
  either `main` or its negation resolves the problem.
-/

namespace OMA.S_p_vs_np_cap_conp

/-- Self-delimiting bit encoding of a pair `(x, w)` of Boolean strings. -/
def encodePair (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Language `L ⊆ {0, 1}*` belongs to `P`. -/
def InP (L : List Bool → Prop) : Prop :=
  ∃ f : List Bool → Bool,
    PolyTimeBool f ∧ ∀ x : List Bool, L x ↔ f x = true

/-- Language `L ⊆ {0, 1}*` belongs to `NP`: decided by a polynomial-time verifier with a
polynomially bounded witness. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ),
    PolyTimeBool V ∧
    ∀ x : List Bool, L x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (encodePair x w) = true

/-- Is there a language `L` such that both `L` and its complement are in `NP`, yet `L`
is not in `P`? (A proof of either this statement or its negation resolves the problem.) -/
theorem main :
    ∃ L : List Bool → Prop,
      InNP L ∧ InNP (fun x => ¬ L x) ∧ ¬ InP L := by
  sorry

end OMA.S_p_vs_np_cap_conp
