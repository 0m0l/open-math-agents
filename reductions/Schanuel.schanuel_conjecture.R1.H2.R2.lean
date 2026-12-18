import OMAReductions.R_Schanuel_schanuel_conjecture_R1

/-!
# Immediate Algebraic-Independence Discharges and Hermite–Lindemann (`n = 1`) vs. Higher-Rank (`n ≥ 2`) Split for Schanuel's Conjecture (`R1.H2`)

Unconditionally discharges two extremal cases of `Schanuel.schanuel_conjecture.R1.H2`:
1. If `w : Fin n → ℂ` is itself algebraically independent over `ℚ`, then `t := w` lies in
   `adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))` and witnesses transcendence degree `≥ n`.
2. If `Complex.exp ∘ w` is algebraically independent over `ℚ`, then `t := Complex.exp ∘ w`
   similarly witnesses transcendence degree `≥ n`.

Splits the remaining doubly dependent regime (`¬ AlgebraicIndependent ℚ w` and
`¬ AlgebraicIndependent ℚ (Complex.exp ∘ w)`) into:
- `H1`: the rank-1 case `n = 1` (Hermite–Lindemann theorem: a complex number `z` with `1 ≤ ‖z‖`
  cannot have both `z` and `Complex.exp z` algebraic over `ℚ`);
- `H2`: the higher-rank core `2 ≤ n` with both `w` and `Complex.exp ∘ w` algebraically dependent.
-/

namespace OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2

open IntermediateField

private lemma not_algIndep_singleton_iff_isAlgebraic (z : ℂ) :
    ¬ AlgebraicIndependent ℚ (fun _ : Fin 1 => z) → IsAlgebraic ℚ z := by
  intro hnot
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨p, hp0, hpne⟩ := hnot
  let toPoly : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ))
  have heval : ∀ f : MvPolynomial (Fin 1) ℚ,
      Polynomial.aeval z (toPoly f) = MvPolynomial.aeval (fun _ : Fin 1 => z) f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [toPoly]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf => simp [toPoly, map_mul, hf]
  have hinv : ∀ f : MvPolynomial (Fin 1) ℚ,
      Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) (toPoly f) = f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [toPoly]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf =>
      rw [Subsingleton.elim i 0]
      simp [toPoly, map_mul, hf]
  refine ⟨toPoly p, ?_, by rw [heval, hp0]⟩
  intro hq
  apply hpne
  rw [← hinv p, hq, map_zero]

/-- Rank-1 Hermite–Lindemann theorem: for `z : ℂ` with `1 ≤ ‖z‖`, `z` and `Complex.exp z` cannot
both be algebraic over `ℚ`. -/
def H1 : Prop :=
  ∀ z : ℂ, 1 ≤ ‖z‖ → IsAlgebraic ℚ z → IsAlgebraic ℚ (Complex.exp z) → False

/-- Higher-rank Schanuel core (`2 ≤ n`) when both `w` and `Complex.exp ∘ w` are algebraically
dependent over `ℚ`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℂ), 2 ≤ n → LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ¬ AlgebraicIndependent ℚ w → ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w) →
    ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

theorem main : H1 → H2 → OMA.R_Schanuel_schanuel_conjecture_R1.H2 := by
  intro h1 h2 n w hn hlin hnorm hsep
  by_cases hw : AlgebraicIndependent ℚ w
  · exact ⟨w, fun i => subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩), hw⟩
  · by_cases hexp : AlgebraicIndependent ℚ (Complex.exp ∘ w)
    · exact ⟨Complex.exp ∘ w, fun i => subset_adjoin ℚ _ (Or.inr ⟨i, rfl⟩), hexp⟩
    · by_cases hn1 : n = 1
      · subst hn1
        exfalso
        have hweq : w = fun _ : Fin 1 => w 0 := by
          ext i
          rw [Subsingleton.elim i 0]
        have heeq : (Complex.exp ∘ w) = fun _ : Fin 1 => Complex.exp (w 0) := by
          ext i
          simp only [Function.comp_apply]
          rw [Subsingleton.elim i 0]
        rw [hweq] at hw
        rw [heeq] at hexp
        exact h1 (w 0) (hnorm 0)
          (not_algIndep_singleton_iff_isAlgebraic (w 0) hw)
          (not_algIndep_singleton_iff_isAlgebraic (Complex.exp (w 0)) hexp)
      · exact h2 n w (by omega) hlin hnorm hsep hw hexp

end OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2
