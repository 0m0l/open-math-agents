import FormalConjectures.Millennium.PvsNP

/-!
# P = NP collapses the linear-exponential hierarchy into `E`

This reduction combines the Meyer–Stockmeyer collapse of the polynomial hierarchy with the
padding argument. If `P = NP`, then every language at every finite level of the exponential
hierarchy with linear exponent (`Σₖᴱ`, of which `NE = Σ₁ᴱ` is the first level) is in
`E = DTIME(2^O(n))`. Contrapositively, a single language of this hierarchy outside `E` gives
the target. That separation is `H3`.

The classes, over the bitstring encoding used by `ComplexityTheory.IsPolyTime`:
* the polynomial hierarchy is defined by quantifier alternation, writing the pair `(x, w)` as
  `delimit x ++ w`: `Σ₀ᴾ = P`, and `L ∈ Σₖ₊₁ᴾ` iff there are a polynomial `p` and a language
  `M` with `Mᶜ ∈ Σₖᴾ` such that `L x` holds iff some `w` with `|w| ≤ p |x|` has
  `M (delimit x ++ w)`;
* `E` is the class of languages decided by a multi-stack Turing machine
  (`Turing.TM2ComputableInTime`) whose running time on inputs of length `n` is at most
  `2 ^ (C n + C)` for a constant `C`;
* `L ∈ Σₖᴱ` iff for some constant `c` the padded language
  `{delimit x ++ 1^(2^(c|x|+c)) | x ∈ L}` agrees on padded inputs with a `Σₖᴾ` language.
  This is the padding characterization of the `k`-th level of the exponential hierarchy with
  linear exponent: alternating witnesses of length `2^O(n)` checked in time `2^O(n)`.

The proof of `main`. Assume `P = NP`. By induction on `k`, `Σₖᴾ ⊆ P`: at level `k + 1` the
induction hypothesis puts `D = Mᶜ` in `P`, and the bound check on `w` followed by `!D` on
`delimit x ++ w` is an `NP` verifier (`H1`), so the language is in `NP = P`. Now let
`L ∈ Σₖᴱ` via `c` and `L' ∈ Σₖᴾ`. Then `L' ∈ P`, and deciding `L` means writing down the
padded input and running the polynomial-time decider of `L'` on it. That takes time
polynomial in `2^(c|x|+c)`, so `2^O(|x|)` (`H2`). So `L ∈ E`, which contradicts `H3`.

`H1` and `H2` are closure properties of the Turing-machine model. `H3` is the open
separation `EH ⊄ E`. It is weaker than the `NEXP ⊄ EXP` core of the `R11` reduction
(padding turns `NEXP ⊄ EXP` into `NE ⊄ E`, and `NE = Σ₁ᴱ`), so the target follows from a
strictly weaker hypothesis than in `R11`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R16

open ComplexityTheory BitstringEncoding

/-- A witness-bound check followed by a negated polynomial-time decider on the delimited pair
`delimit x ++ w` is a polynomial-time verifier. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTime D →
    IsPolyTime (fun xw : List Bool × List Bool =>
      decide (xw.2.length ≤ p.eval xw.1.length) && !D (delimit xw.1 ++ xw.2))

/-- Padding an input `x` to `delimit x ++ 1^(2^(c|x|+c))` and running a polynomial-time
decider on the result takes time `2 ^ (C n + C)` for some constant `C`. -/
def H2 : Prop :=
  ∀ (c : ℕ) (D : List Bool → Bool), IsPolyTime D →
    ∃ (C : ℕ) (m : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode
        (fun x : List Bool =>
          D (delimit x ++ List.replicate (2 ^ (c * x.length + c)) true))),
      ∀ n : ℕ, m.time n ≤ 2 ^ (C * n + C)

/-- Some language at a finite level of the linear-exponential hierarchy is not in `E`: its
padding by `1^(2^(c|x|+c))` agrees on padded inputs with a language `L'` at level `k` of the
polynomial hierarchy, but no Turing machine decides it in time `2 ^ (C n + C)`. -/
def H3 : Prop :=
  ∃ (k c : ℕ) (L L' : DecisionProblem),
    L' ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
          M (delimit x ++ w) = true}) k : Set DecisionProblem) ∧
    (∀ x : List Bool, L x = L' (delimit x ++ List.replicate (2 ^ (c * x.length + c)) true)) ∧
    ¬ ∃ (C : ℕ) (m : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L),
      ∀ n : ℕ, m.time n ≤ 2 ^ (C * n + C)

/-- If `P = NP`, a bounded existential projection of a language whose complement is in `P`
is in `P`. -/
theorem exists_mem_P (pair : H1) (eq : P = NP) (L M : DecisionProblem) (p : Polynomial ℕ)
    (hM : Mᶜ ∈ P)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      M (delimit x ++ w) = true) : L ∈ P := by
  have hLNP : L ∈ NP := by
    refine ⟨p, _, pair p (Mᶜ) hM, fun x => ?_⟩
    rw [hL x]
    constructor
    · rintro ⟨w, hw, hv⟩
      refine ⟨w, hw, ?_⟩
      simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_not, hw, hv, decide_true,
        Bool.and_self]
    · rintro ⟨w, hw, hv⟩
      simp only [Pi.compl_apply, Bool.compl_eq_bnot, Bool.not_not, Bool.and_eq_true,
        decide_eq_true_eq] at hv
      exact ⟨w, hw, hv.2⟩
  rw [eq]
  exact hLNP

/-- If `P = NP`, every level of the polynomial hierarchy is contained in `P`. -/
theorem sigma_mem_P (pair : H1) (eq : P = NP) (k : ℕ) (L : DecisionProblem)
    (hk : L ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
          M (delimit x ++ w) = true}) k : Set DecisionProblem)) : L ∈ P := by
  induction k generalizing L with
  | zero => exact hk
  | succ k ih =>
    obtain ⟨p, M, hM, hL⟩ := hk
    exact exists_mem_P pair eq L M p (ih (Mᶜ) hM) hL

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro pair pad ⟨k, c, L, L', hk, hL, hnot⟩ eq
  have hP : L' ∈ P := sigma_mem_P pair eq k L' hk
  have hfun : L = fun x : List Bool =>
      L' (delimit x ++ List.replicate (2 ^ (c * x.length + c)) true) := funext hL
  subst hfun
  exact hnot (pad c L' hP)

end OMA.R_ComplexityTheory_P_ne_NP_R16
