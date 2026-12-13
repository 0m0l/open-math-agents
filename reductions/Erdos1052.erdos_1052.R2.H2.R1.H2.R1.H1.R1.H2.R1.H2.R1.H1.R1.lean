import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction R1 of the q=3 Mersenne-leaf bound

Parent asks for a uniform L on Mersenne leaves for every even e ≥ 4 (since e ≠ 2 from
`q^e ≠ 9`). Split by the core exponent so the smallest cases can be closed by direct
arithmetic / ACCEPTED proofs, leaving the large-e residue open:

* H1 — e = 4 (`c = 81`)
* H2 — e = 6 (`c = 729`)
* H3 — e ≥ 8 even
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset

/-- Uniform Mersenne-leaf bound for the core `3^4`. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    5 ≤ a → Odd a →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ 4)) →
    4 ≤ S.card →
    S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ 4)) →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (S.filter (fun p => p % 3 = 2)).card ≤ 4 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ 4 → r ∈ S) →
    (1 + 2 ^ a) * (1 + 3 ^ 4) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 3 ^ 4 * (∏ p ∈ S, p) →
    (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

/-- Uniform Mersenne-leaf bound for the core `3^6`. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    5 ≤ a → Odd a →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ 6)) →
    4 ≤ S.card →
    S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ 6)) →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (S.filter (fun p => p % 3 = 2)).card ≤ 6 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ 6 → r ∈ S) →
    (1 + 2 ^ a) * (1 + 3 ^ 6) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * 3 ^ 6 * (∏ p ∈ S, p) →
    (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

/-- Uniform Mersenne-leaf bound for even e ≥ 8. -/
def H3 : Prop :=
  ∀ e : ℕ, 8 ≤ e → Even e →
    (1 + 3 ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → Odd a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (S.filter (fun p => p % 3 = 2)).card ≤ e →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro ⟨L4, h4⟩ ⟨L6, h6⟩ h8
  intro q e hq hqP hq2 he hev hne hmod hsq
  subst hq
  -- e even, e ≥ 2, e ≠ 2 ⇒ e = 4 ∨ e = 6 ∨ e ≥ 8
  have hne2 : e ≠ 2 := fun h => by subst h; exact hne (by decide)
  have he4 : 4 ≤ e := by
    have ⟨k, hk⟩ := hev
    omega
  -- case split
  by_cases h4e : e = 4
  · subst h4e
    refine ⟨L4, ?_⟩
    intro a S ha hodd _hcyc hsqa hcop hcard hsub hpS hfil _h3S hseed hcore heq
    exact h4 a S ha hodd hsqa hcop hcard hsub hpS hfil hseed hcore heq
  by_cases h6e : e = 6
  · subst h6e
    refine ⟨L6, ?_⟩
    intro a S ha hodd _hcyc hsqa hcop hcard hsub hpS hfil _h3S hseed hcore heq
    exact h6 a S ha hodd hsqa hcop hcard hsub hpS hfil hseed hcore heq
  · have he8 : 8 ≤ e := by
      have ⟨k, hk⟩ := hev
      omega
    obtain ⟨L, hL⟩ := h8 e he8 hev hmod hsq
    refine ⟨L, ?_⟩
    intro a S ha hodd _hcyc hsqa hcop hcard hsub hpS hfil _h3S hseed hcore heq
    exact hL a S ha hodd hsqa hcop hcard hsub hpS hfil hseed hcore heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
