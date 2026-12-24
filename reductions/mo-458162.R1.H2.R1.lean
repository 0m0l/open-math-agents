import OMAReductions.R_mo_458162_R1

/-!
# Trivial-group and zero-variable cases for smooth finite quotients of `ℂⁿ`

Reduction of `OMA.R_mo_458162_R1.H2`:
1. Proves unconditionally that when `G = ⊥` (trivial subgroup), `invariants n G = ⊤`, so
   `Subalgebra.topEquiv` gives `invariants n G ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ`.
2. Proves unconditionally that when `n = 0`, every `p : MvPolynomial (Fin 0) ℂ` lies in the
   image of `algebraMap ℂ _` and is therefore fixed by every `ℂ`-algebra automorphism, so
   again `invariants 0 G = ⊤`.
3. Splits the remaining nontrivial cases (`G ≠ ⊥`) into `H1` (`n = 1`) and `H2` (`n >= 2`).
-/

namespace OMA.R_mo_458162_R1_H2_R1

open OMA.S_mo_458162 (invariants)
open MvPolynomial (C X)

private lemma equiv_of_eq_top {n : ℕ}
    {G : Subgroup (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)}
    (htop : invariants n G = ⊤) :
    Nonempty (invariants n G ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  exact ⟨(Subalgebra.equivOfEq _ _ htop).trans Subalgebra.topEquiv⟩

private lemma invariants_bot_eq_top (n : ℕ) :
    invariants n ⊥ = ⊤ := by
  ext p
  refine iff_of_true (fun g hg => ?_) trivial
  rw [Subgroup.mem_bot.mp hg]
  rfl

private lemma invariants_zero_eq_top
    (G : Subgroup (MvPolynomial (Fin 0) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 0) ℂ)) :
    invariants 0 G = ⊤ := by
  ext p
  refine iff_of_true (fun g _ => ?_) trivial
  have hp : p = algebraMap ℂ (MvPolynomial (Fin 0) ℂ) (MvPolynomial.constantCoeff p) := by
    ext m
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
  rw [hp, g.commutes]

/-- Nontrivial finite group acting on `ℂ[x]` (`n = 1`). -/
def H1 : Prop :=
  ∀ (G : Subgroup (MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)),
    Finite G → G ≠ ⊥ → Algebra.Smooth ℂ (invariants 1 G) →
    (¬ ∃ (e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)
         (d : Fin 1 → ℕ) (ζ : Fin 1 → ℂ),
      (∀ i, 0 < d i ∧ IsPrimitiveRoot (ζ i) (d i)) ∧
      (∀ g ∈ G, ∃ a : Fin 1 → ℕ, ∀ i,
        g (e (X i)) = C (ζ i ^ a i) * e (X i)) ∧
      (∀ i, ∃ g ∈ G, ∀ j,
        g (e (X j)) = C (if j = i then ζ i else 1) * e (X j))) →
    Nonempty (invariants 1 G ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)

/-- Nontrivial finite group acting on `ℂ[x₁, ..., xₙ]` (`n >= 2`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Subgroup (MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)),
    2 ≤ n → Finite G → G ≠ ⊥ → Algebra.Smooth ℂ (invariants n G) →
    (¬ ∃ (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
         (d : Fin n → ℕ) (ζ : Fin n → ℂ),
      (∀ i, 0 < d i ∧ IsPrimitiveRoot (ζ i) (d i)) ∧
      (∀ g ∈ G, ∃ a : Fin n → ℕ, ∀ i,
        g (e (X i)) = C (ζ i ^ a i) * e (X i)) ∧
      (∀ i, ∃ g ∈ G, ∀ j,
        g (e (X j)) = C (if j = i then ζ i else 1) * e (X j))) →
    Nonempty (invariants n G ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)

theorem main : H1 → H2 → OMA.R_mo_458162_R1.H2 := by
  intro h1 h2 n G hfin hsmooth hno
  by_cases hG : G = ⊥
  · subst hG
    exact equiv_of_eq_top (invariants_bot_eq_top n)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact equiv_of_eq_top (invariants_zero_eq_top G)
    · exact h1 G hfin hG hsmooth hno
  · exact h2 n G hn hfin hG hsmooth hno

end OMA.R_mo_458162_R1_H2_R1
