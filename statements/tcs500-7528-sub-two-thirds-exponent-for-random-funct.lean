import Mathlib

/-!
# Sub-two-thirds exponent for random-function inversion

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_tcs500_7528_sub_two_thirds_exponent_for_random_funct

open Classical

/-- An adaptive oracle algorithm making at most `t` queries: a decision tree that either returns a
value or asks a query and continues according to the answer. -/
inductive QTree (Q A V : Type) : ℕ → Type where
  | ret {t : ℕ} (v : V) : QTree Q A V t
  | ask {t : ℕ} (q : Q) (next : A → QTree Q A V t) : QTree Q A V (t + 1)

/-- The output of the decision tree when its queries are answered by the oracle `f`. -/
def QTree.run {Q A V : Type} {t : ℕ} (f : Q → A) : QTree Q A V t → V
  | .ret v => v
  | .ask q k => (k (f q)).run f

/-- The probability that `p` holds for a uniformly random element of a finite type. -/
noncomputable def frac {α : Type} [Fintype α] (p : α → Prop) : ℝ :=
  ((Finset.univ.filter p).card : ℝ) / Fintype.card α

/-- TCS500 problem 7528, in the model of its Lean declaration (Atlas500, GroupB/Combinatorics.lean,
`tcs7528`): there are `0 < ε < 2/3`, `C > 0` and `N₀ ≥ 2` such that for every `N ≥ N₀` there are an
advice map `P_N` producing `s_N` bits and an adaptive decoder `D_N` making `t_N` oracle queries,
with `s_N, t_N ≤ C N^(2/3 - ε)`, such that for at least half of all `f : [N] → [N]`, the decoder,
given `f(x)` and `P_N(f)`, finds a preimage of `f(x)` for at least half of all `x`. -/
theorem main : ∃ ε C : ℝ, 0 < ε ∧ ε < 2 / 3 ∧ 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    ∃ s t : ℕ, (s : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3 - ε) ∧ (t : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3 - ε) ∧
    ∃ (P : (Fin N → Fin N) → (Fin s → Bool)) (D : Fin N → (Fin s → Bool) → QTree (Fin N) (Fin N) (Fin N) t),
      1 / 2 ≤ frac (fun f : Fin N → Fin N =>
        1 / 2 ≤ frac (fun x : Fin N => f ((D (f x) (P f)).run f) = f x)) := by
  sorry

end OMA.S_tcs500_7528_sub_two_thirds_exponent_for_random_funct
