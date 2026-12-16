import OMAStatements.S_opg_p_vs_np

/-!
# P = NP collapses the linear-exponential hierarchy into `E`

This reduction combines the collapse of the polynomial hierarchy (as in `R2`) with the padding
argument (as in `R3`). If `PClass = NPClass`, then every language at every finite level of the
exponential hierarchy with linear exponent (`Σₖᴱ`, of which `NE = Σ₁ᴱ` is the first level) is
in `E = DTIME(2^O(n))`. Contrapositively, a single language of this hierarchy outside `E`
separates `P` from `NP`. That separation is `H3`.

The classes use the statement's own conventions (identity input encoding, `encodeBool` output,
pairs written with `encodeBitPair`):
* the polynomial hierarchy is the one of `R2`: level `0` is `PClass`, and level `k + 1`
  consists of the existential projections, with polynomially bounded certificates, of
  complements of level-`k` languages on the paired input;
* `E` is the class of languages `L` decided by a multi-stack Turing machine
  (`Turing.TM2ComputableInTime id encodeBool L`) whose running time on inputs of length `n` is
  at most `2 ^ (C n + C)` for a constant `C`;
* `L ∈ Σₖᴱ` iff for some constant `c` the padding `x ↦ encodeBitsWithEnd x ++ 1^(2^(c|x|+c))`
  maps `L` onto a level-`k` language on padded inputs. This is the padding characterization
  of the `k`-th level of the exponential hierarchy with linear exponent: alternating witnesses
  of length `2^O(n)` checked in time `2^O(n)`.

The proof of `main`. Assume `PClass = NPClass`. By induction on `k`, every level of the
polynomial hierarchy is inside `PClass`: at level `k + 1` the complement of the level-`k`
language is in `PClass` by negation closure (`H1`), a polynomial-time decider run on an encoded
pair is a polynomial-time verifier (the verifier input encoding is `encodeBitPair`), so the
projection is in `NPClass = PClass`. Now let `L ∈ Σₖᴱ` via `c` and `L'`. Then `L'` is in
`PClass`, and deciding `L` means writing down the padded input and running the polynomial-time
decider of `L'` on it. That takes time polynomial in `2^(c|x|+c)`, so `2^O(|x|)` (`H2`).
So `L ∈ E`, which contradicts `H3`.

`H1` and `H2` are closure properties of the Turing-machine model. `H3` is the open separation
`EH ⊄ E`. It is weaker than the `NEXP ⊄ EXP` core of the `R3` reduction (padding turns
`NEXP ⊄ EXP` into `NE ⊄ E`, and `NE = Σ₁ᴱ`).
-/

namespace OMA.R_opg_p_vs_np_R8

open Computability OMA.S_opg_p_vs_np

/-- Polynomial-time decision problems are closed under Boolean negation. -/
def H1 : Prop :=
  ∀ L : List Bool → Bool, IsPolyTimeDecision L → IsPolyTimeDecision (fun x => !L x)

/-- Padding an input `x` to `encodeBitsWithEnd x ++ 1^(2^(c|x|+c))` and running a
polynomial-time decider on the result takes time `2 ^ (C n + C)` for some constant `C`. -/
def H2 : Prop :=
  ∀ (c : ℕ) (D : List Bool → Bool), IsPolyTimeDecision D →
    ∃ (C : ℕ) (m : Turing.TM2ComputableInTime id encodeBool
        (fun x : List Bool =>
          D (encodeBitsWithEnd x ++ List.replicate (2 ^ (c * x.length + c)) true))),
      ∀ n : ℕ, m.time n ≤ 2 ^ (C * n + C)

/-- Some language at a finite level of the linear-exponential hierarchy is not in `E`: its
padding by `1^(2^(c|x|+c))` agrees on padded inputs with a language `L'` at level `k` of the
polynomial hierarchy, but no Turing machine decides it in time `2 ^ (C n + C)`. -/
def H3 : Prop :=
  ∃ (k c : ℕ) (L L' : List Bool → Bool),
    L' ∈ Nat.rec (motive := fun _ => Set (List Bool → Bool)) PClass
      (fun _ S => {L | ∃ p : Polynomial ℕ, ∃ L' ∈ S, ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ L' (encodeBitPair (x, w)) = false}) k ∧
    (∀ x : List Bool,
      L x = L' (encodeBitsWithEnd x ++ List.replicate (2 ^ (c * x.length + c)) true)) ∧
    ¬ ∃ (C : ℕ) (m : Turing.TM2ComputableInTime id encodeBool L),
      ∀ n : ℕ, m.time n ≤ 2 ^ (C * n + C)

/-- A polynomial-time decider, run on an encoded pair, is a polynomial-time verifier: the
verifier input encoding is exactly `encodeBitPair`. -/
theorem verifier_of_decision (D : List Bool → Bool) (hD : IsPolyTimeDecision D) :
    IsPolyTimeVerifier (fun q => D (encodeBitPair q)) := by
  obtain ⟨M⟩ := hD
  exact ⟨⟨M.toTM2ComputableAux, M.time, fun q => M.outputsFun (encodeBitPair q)⟩⟩

/-- Under `PClass = NPClass`, the complement of a `PClass` language projected existentially
with a polynomial certificate bound is again in `PClass`. -/
theorem project_mem (neg : H1) (eq : PClass = NPClass) (L L' : List Bool → Bool)
    (p : Polynomial ℕ) (hL' : L' ∈ PClass)
    (hL : ∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ L' (encodeBitPair (x, w)) = false) :
    L ∈ PClass := by
  have hneg : IsPolyTimeDecision (fun z => !L' z) := neg L' hL'
  have hNP : L ∈ NPClass := by
    refine ⟨p, fun q => !L' (encodeBitPair q), verifier_of_decision _ hneg, fun x => ?_⟩
    rw [hL x]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
  rw [eq]
  exact hNP

/-- Under `PClass = NPClass` and `H1`, every level of the polynomial hierarchy is inside
`PClass`. -/
theorem collapse (neg : H1) (eq : PClass = NPClass) (k : ℕ) :
    ∀ L : List Bool → Bool,
      L ∈ Nat.rec (motive := fun _ => Set (List Bool → Bool)) PClass
        (fun _ S => {L | ∃ p : Polynomial ℕ, ∃ L' ∈ S, ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ p.eval x.length ∧ L' (encodeBitPair (x, w)) = false}) k →
      L ∈ PClass := by
  induction k with
  | zero => exact fun L hL => hL
  | succ k ih =>
    rintro L ⟨p, L', hL', hL⟩
    exact project_mem neg eq L L' p (ih L' hL') hL

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_p_vs_np.main := by
  rintro neg pad ⟨k, c, L, L', hk, hL, hnot⟩ eq
  have hP : L' ∈ PClass := collapse neg eq k L' hk
  have hfun : L = fun x : List Bool =>
      L' (encodeBitsWithEnd x ++ List.replicate (2 ^ (c * x.length + c)) true) := funext hL
  subst hfun
  exact hnot (pad c L' hP)

end OMA.R_opg_p_vs_np_R8
