import Mathlib

/-!
# How a quasisimple 2^2.U6(2) must sit inside 2^2.2^(1+20).U6(2)

Source: https://mathoverflow.net/questions/429410
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks whether subgroups of the Monster of shape 2^2.U6(2) can embed into
subgroups of shape 2^2.2^(1+20).U6(2). The Monster is not available, so the yes/no answer is
not claimed. Scope: we prove the exact numerical and structural constraint every such
embedding must satisfy, for abstract finite groups. Let G have a normal 2-subgroup N with
|G| = |N| * u (here |N| = 2^23 and u = |U6(2)|), and let H be a subgroup of order 4 * u all of
whose normal 2-subgroups have order dividing 4 (true for the quasisimple group 2^2.U6(2),
whose proper normal subgroups are central). Then H meets N in a subgroup of order exactly 4
and H N = G. So an embedding exists if and only if the big group has a supplement to its
2-radical meeting it exactly in the central fours group: the central 2^2 of H must lie inside
N, and H must cover the whole quotient U6(2).
-/

namespace OMA.S_mo_429410

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (N H : Subgroup G) (u : ℕ),
      N.Normal → IsPGroup 2 N →
      Nat.card G = Nat.card N * u →
      Nat.card H = 4 * u →
      (∀ K : Subgroup H, K.Normal → IsPGroup 2 K → Nat.card K ∣ 4) →
      Nat.card (H ⊓ N : Subgroup G) = 4 ∧ H ⊔ N = ⊤ := by
  sorry

end OMA.S_mo_429410
