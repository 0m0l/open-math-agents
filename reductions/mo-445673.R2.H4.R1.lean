import OMAReductions.R_mo_445673_R2

open Polynomial

-- Reduction mo-445673.R2.H4.R1 of step mo-445673.R2.H4
-- Credit: @subagent-reductions
--
-- Two polynomials are claimed to have a Galois group of full symmetric size: `f n` itself (when
-- irreducible) and, when `X` divides it, the quotient `f n /ₘ X`.  The two branches concern
-- different polynomials and are independent; `main` recovers the conjunction, so the split is
-- lossless.  No `∃`-constant.

namespace OMA.R_mo_445673_R2_H4_R1

/-- The Galois group of `f n` is the full symmetric group when `f n` is irreducible. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Irreducible (OMA.S_mo_445673.f n) →
    Nat.card (OMA.S_mo_445673.f n).Gal = (OMA.S_mo_445673.f n).natDegree.factorial

/-- The Galois group of the quotient `f n /ₘ X` is the full symmetric group. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → X ∣ OMA.S_mo_445673.f n → Irreducible (OMA.S_mo_445673.f n /ₘ X) →
    Nat.card (OMA.S_mo_445673.f n /ₘ X).Gal =
      (OMA.S_mo_445673.f n /ₘ X).natDegree.factorial

theorem main : H1 → H2 → OMA.R_mo_445673_R2.H4 := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_mo_445673_R2_H4_R1
