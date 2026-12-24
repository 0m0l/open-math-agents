import Mathlib

/-!
# Simple groups with Sylow orders as character degrees

Source: https://mathoverflow.net/questions/232254
Credit: BHZ (MathOverflow question); the alternating-group case is
described in Glasby's comment. The PSL(2,q) case uses the ordinary
character tables, as summarized by Donald L. White in
https://www.math.kent.edu/~white/papers/autpsl2.pdf.

These are classifications within the alternating groups and the
projective special linear groups of rank one. For even q in the latter
family, both q − 1 and q + 1 must be prime powers. For odd q, one of
q − 1 and q + 1 must be a power of two and half the other must be an
odd prime power. These conditions give the six field sizes below.
-/

namespace OMA.S_mo_232254

def HasDegree (G : Type) [Group G] (d : ℕ) : Prop :=
  0 < d ∧ ∃ ρ : Representation ℂ G (Fin d → ℂ),
    ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ (g : G) (v : Fin d → ℂ), v ∈ W → ρ g v ∈ W) →
      W = ⊥ ∨ W = ⊤

def HasSylowDegrees (G : Type) [Group G] : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ Nat.card G →
    HasDegree G (p ^ (Nat.card G).factorization p)

theorem main :
    (∀ n : ℕ, 5 ≤ n →
      (HasSylowDegrees (alternatingGroup (Fin n)) ↔ n = 5 ∨ n = 6)) ∧
    (∀ (F : Type) [Field F] [Fintype F],
      let q := Fintype.card F
      4 ≤ q →
      (HasSylowDegrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔
        q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ))) := by
  sorry

end OMA.S_mo_232254
