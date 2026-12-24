import FormalConjectures.Millennium.PvsNP

/-!
# NP = coNP collapses the polynomial hierarchy to `Σ₂ᴾ = Π₂ᴾ`

This reduction proves the second-level collapse of the polynomial hierarchy: if `NP = coNP`,
then `Σ₂ᴾ` is closed under complement. Contrapositively, a single `Σ₂ᴾ` language whose
complement is not in `Σ₂ᴾ` (that is, `Σ₂ᴾ ≠ Π₂ᴾ`) gives the target. `H4` is that separation,
written with explicit `Σ₂ᴾ` verifiers.

A `Σ₂ᴾ` language has a polynomial `p` and a polynomial-time `R` such that
`L x` holds iff some `w` of length at most `p |x|` makes `R (delimit x ++ w, y)` hold for
every `y` of length at most `p |delimit x ++ w|`.

The proof of `main`:
* (Meyer–Stockmeyer.) The inner universal language `U z ↔ ∀ y, |y| ≤ p |z| → R (z, y)` is in
  `coNP`, because its complement is verified by `!R` (`H1`). Under `NP = coNP`, `U` has an `NP`
  verifier, and `L` is verified by one delimited witness `delimit w ++ v` (`H2`). So `L ∈ NP`.
* Then `L ∈ coNP`, so the complement of `L` has an `NP` verifier `R₁` with bound `p₁`.
* Every `NP` language is in `Σ₂ᴾ` with a verifier that ignores the universal witness:
  `R' (z, y) = R₁ (undelimit z)` (`H3`). So the complement of `L` is in `Σ₂ᴾ`,
  contradicting `H4`.

`H1`, `H2` and `H3` are closure properties of polynomial time for the encoding used by
`ComplexityTheory.IsPolyTime`. `H4` is the open core. It implies the `Σ₂ᴾ ⊄ NP` hypothesis of the
`R5` reduction, since `Σ₂ᴾ ⊆ NP` gives `Σ₂ᴾ = NP` and `Π₂ᴾ = coNP ⊆ Σ₂ᴾ`.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R7

open ComplexityTheory BitstringEncoding

/-- Negating a Boolean verifier preserves polynomial time. -/
def H1 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTime R → IsPolyTime (fun q => !R q)

/-- Two witnesses joined by `delimit` can be checked in polynomial time, with both length
bounds and a polynomial-time verifier on the extended input. -/
def H2 : Prop :=
  ∀ (p q : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun xt : List Bool × List Bool =>
      match undelimit xt.2 with
      | none => false
      | some (w, v) => decide (w.length ≤ p.eval xt.1.length) &&
          decide (v.length ≤ q.eval (delimit xt.1 ++ w).length) && R (delimit xt.1 ++ w, v))

/-- A verifier can read its input through `undelimit`, ignoring the second component. -/
def H3 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTime R →
    IsPolyTime (fun zy : List Bool × List Bool =>
      match undelimit zy.1 with
      | none => false
      | some xw => R xw)

/-- `Σ₂ᴾ ≠ Π₂ᴾ`: some `Σ₂ᴾ` language has a complement that is not in `Σ₂ᴾ`. -/
def H4 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      ∀ y : List Bool, y.length ≤ p.eval (delimit x ++ w).length →
        R (delimit x ++ w, y) = true) ∧
    ∀ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool), IsPolyTime R' →
      ¬ ∀ x, L x = false ↔ ∃ w : List Bool, w.length ≤ p'.eval x.length ∧
        ∀ y : List Bool, y.length ≤ p'.eval (delimit x ++ w).length →
          R' (delimit x ++ w, y) = true

/-- Polynomials with natural coefficients are monotone on `ℕ`. -/
theorem eval_mono_nat (f : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : f.eval a ≤ f.eval b := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval_add]; exact Nat.add_le_add hf hg
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- If `NP = coNP`, every `Σ₂ᴾ` language given by `p` and `R` is in `NP`. -/
theorem sigma2_mem_NP (neg : H1) (merge : H2) (eq : NP = coNP) (L : DecisionProblem)
    (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (hR : IsPolyTime R)
    (hL : ∀ x, L x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      ∀ y : List Bool, y.length ≤ p.eval (delimit x ++ w).length →
        R (delimit x ++ w, y) = true) : L ∈ NP := by
  classical
  let U : DecisionProblem := fun z =>
    decide (∀ y : List Bool, y.length ≤ p.eval z.length → R (z, y) = true)
  have hU : U ∈ coNP := by
    refine ⟨p, fun q => !R q, neg R hR, fun z => ?_⟩
    change (!U z) = true ↔ _
    simp only [U, decide_eq_false_iff_not, not_forall, exists_prop, Bool.not_eq_eq_eq_not,
      Bool.not_true, Bool.not_eq_true]
  rw [← eq] at hU
  obtain ⟨p₃, R₃, hR₃, hU₃⟩ := hU
  have key : ∀ z, U z = true ↔ ∀ y : List Bool, y.length ≤ p.eval z.length → R (z, y) = true :=
    fun z => by simp only [U, decide_eq_true_eq]
  refine ⟨2 * p + 1 + p₃.comp (2 * Polynomial.X + 1 + p), _, merge p p₃ R₃ hR₃, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨w, hw, hall⟩ := (hL x).1 hx
    obtain ⟨v, hv, hRv⟩ := (hU₃ (delimit x ++ w)).1 ((key _).2 hall)
    refine ⟨delimit w ++ v, ?_, ?_⟩
    · have hz : (delimit x ++ w).length ≤ 2 * x.length + 1 + p.eval x.length := by
        simp only [List.length_append, length_delimit]; omega
      have hm := eval_mono_nat p₃ hz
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
      exact (hL x).2 ⟨w, hw, (key _).1 ((hU₃ _).2 ⟨v, hv, hRv⟩)⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro neg merge lift ⟨L, p, R, hR, hL, hnot⟩ eq
  have hNP : L ∈ NP := sigma2_mem_NP neg merge eq L p R hR hL
  rw [eq] at hNP
  obtain ⟨p₁, R₁, hR₁, h₁⟩ := hNP
  refine hnot p₁ _ (lift R₁ hR₁) fun x => ?_
  have hx := h₁ x
  simp only [undelimit_delimit]
  constructor
  · intro hf
    obtain ⟨w, hw, hRw⟩ := hx.1 (by simpa using hf)
    exact ⟨w, hw, fun _ _ => hRw⟩
  · rintro ⟨w, hw, hall⟩
    have := hx.2 ⟨w, hw, hall [] (Nat.zero_le _)⟩
    simpa using this

end OMA.R_ComplexityTheory_NP_ne_coNP_R7
