import Mathlib

/-!
# A group of prime order carries a nondegenerate bilinear pairing

Source: https://mathoverflow.net/questions/510495 ("Is Diffie-Hellman in NP ∩ coNP without
discrete log witness?"), comment by Wojowu on the question. The question's update defines a
bilinear map e : G_1 × G_2 → G_T, for groups of prime order q, by e(u^a, v^b) = e(u, v)^{ab} for
all u, v and a, b ∈ Z_q. The comment says the pairing must be nontrivial ("e(g,h) = 1 implies
g = 1 or h = 1") and that "any cyclic group has a pairing - fixing a generator c, it is given by
e(g,h) = c^{ab} where g = c^a, h = c^b".

Stated here for the setting of the question, G_1 = G_2 = G_T = G a group of prime order q
(`Nat.card G = q`): there is e : G → G → G with e(u^a, v^b) = e(u, v)^{ab} for all u, v ∈ G and
all integers a, b, and with e(g, h) = 1 only when g = 1 or h = 1.

Credit: @yhay81

Not stated: the question itself (whether the Diffie-Hellman relation can be verified in
NP ∩ coNP without revealing discrete logarithms), and efficient computability of the pairing.
-/

namespace OMA.S_mo_510495

theorem main :
    ∀ (G : Type) [Group G] (q : ℕ), q.Prime → Nat.card G = q →
      ∃ e : G → G → G, (∀ (u v : G) (a b : ℤ), e (u ^ a) (v ^ b) = e u v ^ (a * b)) ∧
        ∀ g h : G, e g h = 1 → g = 1 ∨ h = 1 := by
  sorry

end OMA.S_mo_510495
