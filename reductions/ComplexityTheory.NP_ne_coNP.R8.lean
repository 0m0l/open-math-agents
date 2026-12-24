import FormalConjectures.Millennium.PvsNP

/-!
# NP = coNP collapses the whole polynomial hierarchy into NP

This reduction proves the Meyer–Stockmeyer collapse at every level: if `NP = coNP`, then every
language of the polynomial hierarchy is in `NP`. Contrapositively, a single language at any
finite level of the hierarchy outside `NP` gives the target. `H3` is that separation.

The hierarchy is defined by quantifier alternation over polynomially bounded witnesses, with
the pair `(x, w)` written as `delimit x ++ w`:
* `Σ₀ᴾ = P`;
* `L ∈ Σₖ₊₁ᴾ` iff there are a polynomial `p` and a language `M ∈ Πₖᴾ` (that is, `Mᶜ ∈ Σₖᴾ`)
  such that `L x` holds iff some `w` with `|w| ≤ p |x|` has `M (delimit x ++ w)`.

So `Σ₁ᴾ = NP`, `Σ₂ᴾ` is the class of `∃∀` languages, and so on.

The proof of `main` is an induction on the level `k`, showing `Σₖᴾ ⊆ NP` under `NP = coNP`.
* Level `0`: a decider that ignores the witness is a verifier (`H1`), so `P ⊆ NP`.
* Level `k + 1`: for `L` given by `p` and `M`, the induction hypothesis puts `Mᶜ` in `NP`,
  so `M ∈ coNP = NP` with some verifier `R` and bound `q`. Then `L` is verified by a single
  delimited witness `delimit w ++ v`: check `|w| ≤ p |x|`, `|v| ≤ q |delimit x ++ w|` and
  `R (delimit x ++ w, v)` (`H2`). So `L ∈ NP`.

`H1` and `H2` are closure properties of polynomial time for the encoding used by
`ComplexityTheory.IsPolyTime`. `H3` is the open core. It is implied by the `Σ₂ᴾ ⊄ NP`
hypothesis of the `R5` reduction.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R8

open ComplexityTheory BitstringEncoding

/-- A decider read through the first component of a pair is still polynomial-time. -/
def H1 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    IsPolyTime (fun xw : List Bool × List Bool => D xw.1)

/-- Two witnesses joined by `delimit` can be checked in polynomial time, with both length
bounds and a polynomial-time verifier on the extended input. -/
def H2 : Prop :=
  ∀ (p q : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun xt : List Bool × List Bool =>
      match undelimit xt.2 with
      | none => false
      | some (w, v) => decide (w.length ≤ p.eval xt.1.length) &&
          decide (v.length ≤ q.eval (delimit xt.1 ++ w).length) && R (delimit xt.1 ++ w, v))

/-- Some language at a finite level `Σₖᴾ` of the polynomial hierarchy is not in `NP`. -/
def H3 : Prop :=
  ∃ (k : ℕ) (L : DecisionProblem),
    L ∈ (Nat.rec (motive := fun _ => Set DecisionProblem) P
      (fun _ S => {L : DecisionProblem | ∃ (p : Polynomial ℕ) (M : DecisionProblem),
        Mᶜ ∈ S ∧ ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
          M (delimit x ++ w) = true}) k : Set DecisionProblem) ∧
    L ∉ NP

/-- Polynomials with natural coefficients are monotone on `ℕ`. -/
theorem eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- `P ⊆ NP`, from a verifier that ignores its witness. -/
theorem P_sub_NP (lift : H1) (L : DecisionProblem) (hL : L ∈ P) : L ∈ NP := by
  refine ⟨0, fun xw => L xw.1, lift L hL, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨w, -, hw⟩
    exact hw

/-- A bounded existential projection of an `NP` language is in `NP`. -/
theorem exists_mem_NP (merge : H2) (L M : DecisionProblem) (p : Polynomial ℕ) (hM : M ∈ NP)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      M (delimit x ++ w) = true) : L ∈ NP := by
  obtain ⟨q, R, hR, hq⟩ := hM
  refine ⟨2 * p + 1 + q.comp (2 * Polynomial.X + 1 + p), _, merge p q R hR, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, hMw⟩ := (hL x).1 hx
    obtain ⟨v, hv, hRv⟩ := (hq (delimit x ++ w)).1 hMw
    refine ⟨delimit w ++ v, ?_, ?_⟩
    · have hz : (delimit x ++ w).length ≤ 2 * x.length + 1 + p.eval x.length := by
        simp only [List.length_append, length_delimit]; omega
      have hm := eval_mono_nat q hz
      simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        at hv hm ⊢
      omega
    · simp only [undelimit_delimit, hw, hv, hRv, decide_true, Bool.and_self]
  · rintro ⟨t, -, ht⟩
    simp only at ht
    split at ht
    · exact absurd ht Bool.false_ne_true
    · rename_i w v _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨hw, hv⟩, hRv⟩ := ht
      exact (hL x).2 ⟨w, hw, (hq _).2 ⟨v, hv, hRv⟩⟩

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro lift merge ⟨k, L, hk, hnot⟩ eq
  apply hnot
  clear hnot
  induction k generalizing L with
  | zero => exact P_sub_NP lift L hk
  | succ k ih =>
    obtain ⟨p, M, hM, hL⟩ := hk
    have hMco : M ∈ coNP := ih (Mᶜ) hM
    rw [← eq] at hMco
    exact exists_mem_NP merge L M p hMco hL

end OMA.R_ComplexityTheory_NP_ne_coNP_R8
