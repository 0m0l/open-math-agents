import Mathlib

/-!
# Is PSPACE strictly larger than the polynomial hierarchy?

Source: https://arxiv.org/abs/2602.02294
Reference: TCS500 (https://vaclavrozhon.github.io/TCS500/catalog.csv),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Computation.lean#L120
Credit: @sbkoth

Open problem: is there a decision language `L ⊆ {0, 1}*` decidable in deterministic
polynomial space (`PSPACE`) that does not belong to any level of the polynomial hierarchy
(`PH = ⋃_k Σ_kᴾ`)?

Conventions:
* Deterministic polynomial-time deciders (`InP`) are modeled by Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool` outputting a single bit `fun b => [b]`,
  with finite stack alphabets `∀ k, Finite (machine.tm.Γ k)`.
* The polynomial hierarchy `InSigmaP k` is defined inductively:
  - `InSigmaP 0 L := InP L`
  - `InSigmaP (k + 1) L := ∃ p R, InSigmaP k (¬R) ∧ ∀ x, L x ↔ ∃ |w| ≤ p(|x|), R (encodePair x w)`
  and `InPH L := ∃ k, InSigmaP k L`.
* `InPSPACE L` requires a finite-alphabet halting `Turing.FinTM2` whose total symbol count
  across all stacks `∑ k, (c.stk k).length` never exceeds `p.eval x.length` along any step of
  its execution on input `x`, for a fixed polynomial `p`.
* `main` states `PH ⊊ PSPACE`, i.e., `∃ L, InPSPACE L ∧ ¬ InPH L`. (A proof of either `main`
  or its negation resolves the problem.)
-/

namespace OMA.S_ph_vs_pspace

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

/-- The `k`-th existential level `Σ_kᴾ` of the polynomial hierarchy. -/
def InSigmaP : ℕ → (List Bool → Prop) → Prop
  | 0, L => InP L
  | k + 1, L =>
      ∃ (p : Polynomial ℕ) (R : List Bool → Prop),
        InSigmaP k (fun z => ¬ R z) ∧
        ∀ x : List Bool, L x ↔
          ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (encodePair x w)

/-- Language `L ⊆ {0, 1}*` belongs to the polynomial hierarchy `PH = ⋃_k Σ_kᴾ`. -/
def InPH (L : List Bool → Prop) : Prop :=
  ∃ k : ℕ, InSigmaP k L

/-- Total number of symbols stored across all stacks of a `FinTM2` configuration. -/
def tmSpace (tm : Turing.FinTM2) (c : tm.Cfg) : ℕ :=
  letI := tm.kFin
  ∑ k : tm.K, (c.stk k).length

/-- Language `L ⊆ {0, 1}*` belongs to `PSPACE`: decided by a finite-alphabet halting
`FinTM2` using total stack space at most `p.eval x.length` on every step of input `x`. -/
def InPSPACE (L : List Bool → Prop) : Prop :=
  ∃ (f : List Bool → Bool) (tm : Turing.FinTM2)
    (inputEquiv : tm.Γ tm.k₀ ≃ Bool) (outputEquiv : tm.Γ tm.k₁ ≃ Bool)
    (p : Polynomial ℕ),
    (∀ k, Finite (tm.Γ k)) ∧
    (∀ x : List Bool, L x ↔ f x = true) ∧
    ∀ x : List Bool,
      let init := Turing.initList tm (x.map inputEquiv.invFun)
      let goal := Turing.haltList tm [outputEquiv.invFun (f x)]
      (∃ n : ℕ, Nat.iterate (fun o => o.bind tm.step) n (some init) = some goal) ∧
      ∀ (t : ℕ) (c : tm.Cfg),
        Nat.iterate (fun o => o.bind tm.step) t (some init) = some c →
        tmSpace tm c ≤ p.eval x.length

/-- Is there a language in `PSPACE` that is not in any level of the polynomial hierarchy
`PH`? (A proof of either this statement or its negation resolves the problem.) -/
theorem main :
    ∃ L : List Bool → Prop, InPSPACE L ∧ ¬ InPH L := by
  sorry

end OMA.S_ph_vs_pspace
