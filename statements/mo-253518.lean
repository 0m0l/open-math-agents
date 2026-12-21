import Mathlib

/-!
# Does graph isomorphism belong to βP?

Source: https://mathoverflow.net/questions/253518
Posed by Arthur Kexu-Wang. Formalization: @rongou.

A pair of labeled finite simple graphs is encoded by its two adjacency matrices.
Each matrix starts with its dimension in terminated unary, so both the empty
graph and pairs with different vertex counts have unambiguous encodings.

The limited-nondeterminism class βP allows a polynomial-time machine to guess
at most O((log n)^k) bits for some fixed k, where n is the input length. A
deterministic verifier reads these guesses as its certificate. A single verifier
and bound apply to every binary input, including malformed graph encodings.
The theorem states the affirmative answer to the membership question.
-/

namespace OMA.S_mo_253518

/-- A self-delimiting binary code for one graph, with row-major adjacency bits. -/
noncomputable def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact List.replicate n true ++ [false] ++
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten

/-- The binary language of pairs of isomorphic finite simple graphs. -/
def graphIsomorphism (w : List Bool) : Prop :=
  ∃ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    w = encodeGraph G ++ encodeGraph H ∧ Nonempty (G ≃g H)

/-- Encode the verifier's two inputs. The unary prefix gives the exact length
of the graph-pair word and the remaining bits after that word form the witness. -/
def verifierInput (word witness : List Bool) : List Bool :=
  List.replicate word.length true ++ [false] ++ word ++ witness

/-- A polynomial-time verifier with a polylogarithmic binary witness.
The factor and exponent are uniform, and every work stack has a finite alphabet. -/
def InBetaP (L : List Bool → Prop) : Prop :=
  ∃ (verify : List Bool → Bool) (factor exponent : ℕ)
      (M : Turing.TM2ComputableInPolyTime (fun bits : List Bool => bits)
        (fun b : Bool => [b]) verify),
    (∀ s : M.tm.K, Finite (M.tm.Γ s)) ∧
    ∀ word : List Bool, L word ↔ ∃ witness : List Bool,
      witness.length ≤ factor * (Nat.log2 (word.length + 2)) ^ exponent ∧
        verify (verifierInput word witness) = true

theorem main : InBetaP graphIsomorphism := by
  sorry

end OMA.S_mo_253518
