import Mathlib

/-!
# Do hitting-set generators imply pseudorandom generators (cryptographic regime)?

Source: A. E. Andreev, A. E. F. Clementi and J. D. P. Rolim, A new general derandomization method,
J. ACM 45 (1998); TCS500 card TCS-5341 (https://github.com/vaclavrozhon/TCS500).
Problem: https://lefttosolve.com/cs/p/prg-from-hsg
Credit: @nlhoahiep

If there is a polynomial-time hitting-set generator secure against all polynomial-size circuits,
must there be a polynomial-time pseudorandom generator secure against all polynomial-size
circuits (both uniform, with seed shorter than output and negligible error)?

Conventions (following the TCS500 card):
* A generator is a seed length `s n` with `1 ≤ s n < n` and maps `G n : {0,1}^{s n} → {0,1}ⁿ`
  (for `n ≥ 2`), with an error `ε n ∈ (0, 1]` that is negligible (`ε n ≤ n^{-k}` for all large
  `n`, for every `k`). Uniformity: `n ↦ s n` (from `n` in unary to `s n` in binary) and
  `(n, u) ↦ G n u` (from `n` in unary, followed by `false`, and the seed `u`) are computable in
  deterministic polynomial time (Mathlib's `Turing.TM2ComputableInPolyTime`, finite stack
  alphabets).
* Tests are De Morgan circuits on `n` inputs (fan-in-2 AND and OR, NOT; constants free; wire
  `i < n` is input `i`, wires `n`, `n + 1` the constants, wire `n + 2 + j` gate `j`; one output
  wire) with at most `n^c` gates.
* Security, for every `c ≥ 1` and all large `n`, against every such test `C` with acceptance
  probability `μ = Pr_x[C x]`: for a hitting-set generator, `ε n ≤ μ` implies that `C` accepts
  some `G n z`; for a pseudorandom generator, `|Pr_z[C (G n z)] - μ| ≤ ε n`.
* `main` states that a secure hitting-set generator yields a secure pseudorandom generator. Its
  negation answers the question too.
-/

namespace OMA.S_prg_from_hsg

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- A gate of a De Morgan circuit, with the indices of the wires it reads. -/
inductive Gate
  | and (i j : ℕ)
  | or (i j : ℕ)
  | not (i : ℕ)

/-- The value of a gate, given the values `v` of the wires before it. -/
def Gate.eval (v : List Bool) : Gate → Bool
  | .and i j => v.getD i false && v.getD j false
  | .or i j => v.getD i false || v.getD j false
  | .not i => !v.getD i false

/-- The wires a gate reads. -/
def Gate.wires : Gate → List ℕ
  | .and i j => [i, j]
  | .or i j => [i, j]
  | .not i => [i]

/-- A circuit: its gates in order and its output wire. -/
structure Circuit where
  gates : List Gate
  out : ℕ

/-- On `n` inputs, every gate reads only earlier wires and the output is a wire. -/
def Circuit.Valid (C : Circuit) (n : ℕ) : Prop :=
  (∀ k : Fin C.gates.length, ∀ w ∈ C.gates[k].wires, w < n + 2 + k.val) ∧
    C.out < n + 2 + C.gates.length

/-- The values of all wires on input `x` (inputs, the constants `false` and `true`, gates). -/
def Circuit.wireValues (C : Circuit) (x : List Bool) : List Bool :=
  C.gates.foldl (fun v g => v ++ [g.eval v]) (x ++ [false, true])

/-- The output of the circuit on input `x`. -/
def Circuit.eval (C : Circuit) (x : List Bool) : Bool :=
  (C.wireValues x).getD C.out false

/-- The fraction of `r ∈ {0,1}^t` with `P r`. -/
noncomputable def frac {t : ℕ} (P : (Fin t → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter fun r => P r = true).card : ℝ) / 2 ^ t

/-- A uniform generator secure against polynomial-size circuits: hitting-set generator if
`hitting`, pseudorandom generator otherwise. -/
def SecureGenerator (hitting : Bool) : Prop :=
  ∃ (s : ℕ → ℕ) (G : (n : ℕ) → (Fin (s n) → Bool) → Fin n → Bool) (ε : ℕ → ℝ)
    (Sf Gf : List Bool → List Bool),
    PolyTimeFun Sf ∧ PolyTimeFun Gf ∧
    (∀ n ≥ 2, 1 ≤ s n ∧ s n < n ∧ 0 < ε n ∧ ε n ≤ 1 ∧
      Sf (List.replicate n true) = Nat.bits (s n) ∧
      ∀ u, Gf (List.replicate n true ++ [false] ++ List.ofFn u) = List.ofFn (G n u)) ∧
    (∀ k : ℕ, ∃ N, ∀ n ≥ N, ε n ≤ 1 / (n : ℝ) ^ k) ∧
    ∀ c : ℕ, 1 ≤ c → ∃ N, ∀ n ≥ max 2 N, ∀ C : Circuit, C.Valid n → C.gates.length ≤ n ^ c →
      let μ := frac fun x : Fin n → Bool => C.eval (List.ofFn x)
      if hitting then (ε n ≤ μ → ∃ z, C.eval (List.ofFn (G n z)) = true)
      else |frac (fun z : Fin (s n) → Bool => C.eval (List.ofFn (G n z))) - μ| ≤ ε n

/-- A secure hitting-set generator yields a secure pseudorandom generator. (A proof of the
negation answers the question too.) -/
theorem main : SecureGenerator true → SecureGenerator false := by
  sorry

end OMA.S_prg_from_hsg
