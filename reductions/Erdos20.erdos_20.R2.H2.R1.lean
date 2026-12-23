import OMAReductions.R_Erdos20_erdos_20_R2

-- Reduction Erdos20.erdos_20.R2.H2.R1 of step Erdos20.erdos_20.R2.H2

/-!
# Ground-set standardization and `m = 1` base-case elimination for the Spread Sunflower Conjecture

Reduces `Erdos20.erdos_20.R2.H2` (the constant-spread sunflower conjecture over arbitrary ambient
types `α : Type` and uniformities `m ≥ 1`) to finite canonical ground sets `Fin n` and uniformity
`m ≥ 2`:

* `H1`: Any strictly `r`-spread `m`-uniform family `G` (`m ≥ 1`, `r ≥ k`, `r^m < |G|`) over an
  arbitrary type `α` reduces either to pairwise disjoint singletons (`m = 1`) or, via a bijection
  between the finite union `⋃ G` and `Fin n`, to an isomorphic strictly `r`-spread `m`-uniform
  family on `Fin n` (`m ≥ 2`).
* `H2`: The constant-spread sunflower conjecture on `Fin n` for uniformity `m ≥ 2`.
-/

namespace OMA.R_Erdos20_erdos_20_R2_H2_R1

/-- Ground-set standardization to `Fin n` and elimination of the `m = 1` singleton case for
strictly `r`-spread `m`-uniform families. -/
def H1 : Prop :=
  ∀ (k r : ℕ), 1 ≤ r → k ≤ r →
    (∀ (n m : ℕ) (G : Finset (Finset (Fin n))),
      2 ≤ m → (∀ B ∈ G, B.card = m) → r ^ m < G.card →
      (∀ T : Finset (Fin n), T.Nonempty → r ^ T.card * (G.filter (fun B => T ⊆ B)).card < G.card) →
      ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K) →
    ∀ (α : Type) [DecidableEq α] (m : ℕ) (G : Finset (Finset α)),
      0 < m → (∀ B ∈ G, B.card = m) → r ^ m < G.card →
      (∀ T : Finset α, T.Nonempty → r ^ T.card * (G.filter (fun B => T ⊆ B)).card < G.card) →
      ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset α, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

/-- Constant-spread sunflower conjecture standardized to canonical ground sets `Fin n` and
uniformity `m ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ r : ℕ, 1 ≤ r ∧
    ∀ (n m : ℕ) (G : Finset (Finset (Fin n))),
      2 ≤ m → (∀ B ∈ G, B.card = m) → r ^ m < G.card →
      (∀ T : Finset (Fin n), T.Nonempty → r ^ T.card * (G.filter (fun B => T ⊆ B)).card < G.card) →
      ∃ S ⊆ G, S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K

open scoped Classical in
theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R2.H2 := by
  intro hstd hfin k hk
  obtain ⟨r, hr, hGr⟩ := hfin k hk
  let r' : ℕ := max r k
  have hr'1 : 1 ≤ r' := hr.trans (le_max_left r k)
  have hkr' : k ≤ r' := le_max_right r k
  have hrr' : r ≤ r' := le_max_left r k
  refine ⟨r', hr'1, fun α m G hm hunif hcard hspr => ?_⟩
  have hGr' : ∀ (n m : ℕ) (G' : Finset (Finset (Fin n))),
      2 ≤ m → (∀ B ∈ G', B.card = m) → r' ^ m < G'.card →
      (∀ T : Finset (Fin n), T.Nonempty →
        r' ^ T.card * (G'.filter (fun B => T ⊆ B)).card < G'.card) →
      ∃ S ⊆ G', S.card = k ∧ ∃ K : Finset (Fin n), ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = K := by
    intro n m' G' hm' hunif' hcard' hspr'
    refine hGr n m' G' hm' hunif' (lt_of_le_of_lt (Nat.pow_le_pow_left hrr' m') hcard') ?_
    intro T hT
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hrr' T.card)) (hspr' T hT)
  exact hstd k r' hr'1 hkr' hGr' α m G hm hunif hcard hspr

end OMA.R_Erdos20_erdos_20_R2_H2_R1
