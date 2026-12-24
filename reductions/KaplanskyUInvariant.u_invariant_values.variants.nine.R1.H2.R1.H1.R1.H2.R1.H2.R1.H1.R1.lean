import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @xdaybreakerx

/-!
# Reduction R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1 of `KaplanskyUInvariant.u_invariant_values.variants.nine.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`

The parent is the residue claim inside Izhboldin's proof of Lemma 7.9 [Izhboldin 2001, §7]: over
`K(t)` the eleven-form `b ⊥ ⟨-t⟩` is not similar modulo `I^4` to any nine-form `a` from `K`. Its
proof has two independent classical inputs, which are the two hypotheses here:
* `H1`: the second residue for the `t`-adic valuation maps `I^4(K(t))` into `I^3(K)`; it sends
  `a ⊥ -λ(b ⊥ ⟨-t⟩)` to the odd-dimensional `⟨ū⟩` when `λ` has even valuation and to `-ū b` when
  it has odd valuation, so a relation modulo `I^4` puts `b` in `I^3(K)`;
* `H2`: Pfister's theorem that an anisotropic ten-dimensional form is not in `I^3`.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-- The residue computation in Izhboldin's proof of Lemma 7.9: for the `t`-adic valuation of
`K(t)` the second residue of `a ⊥ -λ(b ⊥ ⟨-t⟩)` is `⟨ū⟩` (odd, impossible in `I^3`) or `-ū b`,
and the second residue maps `I^4(K(t))` into `I^3(K)`; so a relation modulo `I^4` puts `b` in
`I^3(K)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a : Fin 9 → K), (∀ i, a i ≠ 0) →
    ∀ b : Fin 10 → K, (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
    ∀ (F : Type) [Field F] [Algebra K F] (t : F), Transcendental K t →
      IntermediateField.adjoin K {t} = ⊤ →
      ∀ lam : F, lam ≠ 0 → ∀ (n r s : ℕ) (cp : Fin n → F) (u : Fin n → Fin 4 → F),
        (∀ k, cp k ≠ 0) → (∀ k j, u k j ≠ 0) →
        ∀ e : ((Fin 9 → F) × (Fin 11 → F) × (Fin r → F × F)) ≃ₗ[F]
          ((Fin n → (Fin 4 → Bool) → F) × (Fin s → F × F)),
          (∀ x, (∑ i, algebraMap K F (a i) * (x.1 i) ^ 2) -
              lam * ((∑ j : Fin 10, algebraMap K F (b j) * (x.2.1 j.castSucc) ^ 2) -
                t * (x.2.1 (Fin.last 10)) ^ 2) + ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
            (∑ k, cp k * ∑ v : Fin 4 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
              ∑ j, ((e x).2 j).1 * ((e x).2 j).2) →
        ∃ (n r s : ℕ) (cp : Fin n → K) (u : Fin n → Fin 3 → K),
          (∀ k, cp k ≠ 0) ∧ (∀ k j, u k j ≠ 0) ∧
          ∃ e : ((Fin 10 → K) × (Fin r → K × K)) ≃ₗ[K]
              ((Fin n → (Fin 3 → Bool) → K) × (Fin s → K × K)),
            ∀ x, (∑ j, b j * (x.1 j) ^ 2) + ∑ j, (x.2 j).1 * (x.2 j).2 =
              (∑ k, cp k * ∑ v : Fin 3 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
                ∑ j, ((e x).2 j).1 * ((e x).2 j).2

/-- Pfister's theorem (1966; Lam, *Introduction to quadratic forms over fields*, Ch. XII): an
anisotropic ten-dimensional form does not lie in `I^3`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (b : Fin 10 → K),
    (∀ y : Fin 10 → K, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
      ¬ ∃ (n r s : ℕ) (cp : Fin n → K) (u : Fin n → Fin 3 → K),
        (∀ k, cp k ≠ 0) ∧ (∀ k j, u k j ≠ 0) ∧
        ∃ e : ((Fin 10 → K) × (Fin r → K × K)) ≃ₗ[K]
            ((Fin n → (Fin 3 → Bool) → K) × (Fin s → K × K)),
          ∀ x, (∑ j, b j * (x.1 j) ^ 2) + ∑ j, (x.2 j).1 * (x.2 j).2 =
            (∑ k, cp k * ∑ v : Fin 3 → Bool, (∏ j, if v j then u k j else 1) * ((e x).1 k v) ^ 2) +
              ∑ j, ((e x).2 j).1 * ((e x).2 j).2

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hres hpf K _ _ a ha b hb F _ _ t ht hgen lam hlam n r s cp u hcp hu e he
  exact hpf K b hb (hres K a ha b hb F t ht hgen lam hlam n r s cp u hcp hu e he)

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
