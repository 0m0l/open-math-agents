import OMAStatements.S_mo_453974

-- Credit: @bigdegenenergy

namespace OMA.R_mo_453974_R1

open OMA.S_mo_453974
open scoped BigOperators

noncomputable section

/-- Reversal times the full column: an explicit subset formula in rank `n + 1`.
A subset records the rows whose extra factor contributes a parameter difference.
The final row end is always deleted. The chosen row ends are deleted from top
to bottom, so the complementary word is sorted in decreasing order. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n)
    (lw : Equiv.Perm (Fin (n + 1)) → List (Fin ((n + 1) - 1))),
    (∀ w, IsReducedWord (n + 1) (lw w) (w⁻¹ * revPerm (n + 1))) →
    doubleSchur (n + 1) (n - 1) (fun _ => 1) (by omega)
        (by intro; change n - 1 + 1 ≤ n + 1; omega) *
        doubleSchubertZ (n + 1) (lw (embedPerm (by omega) (revPerm n))) =
      ∑ s : Finset (Fin (n - 1)),
        (∏ i ∈ s, (MvPolynomial.X (Sum.inr (Sum.inl (0 : Fin (n + 1)))) -
          MvPolynomial.X (Sum.inr (Sum.inr (⟨n - 1 - i.val, by omega⟩ : Fin (n + 1)))))) *
        doubleSchubertZ (n + 1) (lw (revPerm (n + 1) *
          (((insert ⟨n - 1, by omega⟩
            (s.image (fun i : Fin (n - 1) => (⟨i.val, by omega⟩ : Fin ((n + 1) - 1))))).sort
              (· ≥ ·)).foldr (fun i acc => adjSwap (n + 1) i * acc) 1)⁻¹))

/-- The open remainder consists of the admissible inputs outside the
reversal/full-column family in their given rank. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (u : Equiv.Perm (Fin n)) (m : Fin n) (lam : Fin k → ℕ),
    0 < k → IsLastDescent u m → Antitone lam →
    (∀ i : Fin k, m.val + 1 - k ≤ lam i) →
    (u ≠ revPerm n ∨ k ≠ n - 1 ∨ lam ≠ (fun _ => 1)) →
    ∃ (M : ℕ) (hn : n ≤ M) (hk : k ≤ M) (hlam : ∀ i : Fin k, k + lam i ≤ M),
      ∀ (lw : Equiv.Perm (Fin M) → List (Fin (M - 1))),
        (∀ w, IsReducedWord M (lw w) (w⁻¹ * revPerm M)) →
        ∃ p : Equiv.Perm (Fin M) → MvPolynomial (Var M) ℤ,
          doubleSchur M k lam hk hlam * doubleSchubertZ M (lw (embedPerm hn u)) =
            ∑ w, p w * doubleSchubertZ M (lw w) ∧
          ∀ w, IsPosInDiffs M (p w)

/-- Group subset terms by their permutation labels, keeping coefficients
as evaluations of polynomials over `ℕ`. No injectivity of the labels is needed. -/
lemma groupTerms {M : ℕ} {ι : Type*} [Fintype ι]
    (label : ι → Equiv.Perm (Fin M))
    (Q : ι → MvPolynomial (Fin M × Fin M) ℕ)
    (B : Equiv.Perm (Fin M) → MvPolynomial (Var M) ℤ) :
    ∃ p : Equiv.Perm (Fin M) → MvPolynomial (Var M) ℤ,
      (∑ i, (MvPolynomial.eval₂
        ((Int.castRingHom (MvPolynomial (Var M) ℤ)).comp (Nat.castRingHom ℤ))
        (fun ij : Fin M × Fin M =>
          MvPolynomial.X (Sum.inr (Sum.inl ij.1)) - MvPolynomial.X (Sum.inr (Sum.inr ij.2)))
        (Q i)) * B (label i)) = ∑ w, p w * B w ∧
      ∀ w, IsPosInDiffs M (p w) := by
  classical
  let E := MvPolynomial.eval₂Hom
    ((Int.castRingHom (MvPolynomial (Var M) ℤ)).comp (Nat.castRingHom ℤ))
    (fun ij : Fin M × Fin M =>
      MvPolynomial.X (Sum.inr (Sum.inl ij.1)) - MvPolynomial.X (Sum.inr (Sum.inr ij.2)))
  let P (w : Equiv.Perm (Fin M)) := ∑ i, if label i = w then Q i else 0
  refine ⟨fun w => E (P w), ?_, fun w => ⟨P w, rfl⟩⟩
  change (∑ i, E (Q i) * B (label i)) = ∑ w, E (P w) * B w
  symm
  simp only [P, map_sum, Finset.sum_mul, apply_ite E, map_zero]
  rw [Finset.sum_comm]
  simp [eq_comm]

theorem main : H1 → H2 → type_of% @OMA.S_mo_453974.main := by
  classical
  intro h1 h2 n k u m lam hk hm hanti hfat
  by_cases hu : u = revPerm n
  · by_cases hkn : k = n - 1
    · by_cases hlam : lam = (fun _ => 1)
      · have hn : 2 ≤ n := by
          obtain ⟨hm', _, _⟩ := hm
          omega
        subst u
        subst k
        subst lam
        refine ⟨n + 1, by omega, by omega, by intro; change n - 1 + 1 ≤ n + 1; omega, ?_⟩
        intro lw hlw
        rw [h1 n hn lw hlw]
        let label (s : Finset (Fin (n - 1))) : Equiv.Perm (Fin (n + 1)) :=
          revPerm (n + 1) *
            (((insert ⟨n - 1, by omega⟩
              (s.image (fun i : Fin (n - 1) => (⟨i.val, by omega⟩ : Fin ((n + 1) - 1))))).sort
                (· ≥ ·)).foldr (fun i acc => adjSwap (n + 1) i * acc) 1)⁻¹
        let Q (s : Finset (Fin (n - 1))) : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℕ :=
          ∏ i ∈ s, MvPolynomial.X (0, ⟨n - 1 - i.val, by omega⟩)
        obtain ⟨p, hp, hpos⟩ := groupTerms label Q (fun w => doubleSchubertZ (n + 1) (lw w))
        refine ⟨p, ?_, hpos⟩
        simpa only [label, Q, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_X] using hp
      · exact h2 n k u m lam hk hm hanti hfat (Or.inr (Or.inr hlam))
    · exact h2 n k u m lam hk hm hanti hfat (Or.inr (Or.inl hkn))
  · exact h2 n k u m lam hk hm hanti hfat (Or.inl hu)

end

end OMA.R_mo_453974_R1
