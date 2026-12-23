import Mathlib

/-!
# Additive reduction at 5 on the noncuspidal locus of X₀(15)

MathOverflow 135540, question 2, asks for an obstruction to semistability
of the four noncuspidal elliptic curves without computing a Néron model.
The four rational j-invariants are the published classification of the
noncuspidal points of X₀(15). Taking these values as input, the statement
covers every rational twist and every minimal model at 5. It also gives the
local criterion at an arbitrary prime. The enumeration of X₀(15)(ℚ) is
a separate question.

Source: https://mathoverflow.net/questions/135540
Four j-invariants: González-Jiménez and Lozano-Robledo, "Torsion of rational
elliptic curves over quartic fields", proof of Theorem 8, p. 11.
https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2014/01/gonzalez-lozano-torsion_quartic_v10b.pdf#page=11
Formalization: @manolosake with Codex.
-/

namespace OMA.S_mo_135540

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def fourJ : Set ℚ :=
  {-(5:ℚ)^2/2, -(5:ℚ)^2*241^3/2^3, -(5:ℚ)*29^3/2^5, (5:ℚ)*211^3/2^15}

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic]
      [W.IsMinimal ℤ_[p]], 0 < W.j.valuation → ¬ (3 : ℤ) ∣ W.j.valuation →
      W.HasAdditiveReduction ℤ_[p]) ∧
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∈ fourJ →
      let L := E.map (Rat.castHom ℚ_[5])
      (∃ C : WeierstrassCurve.VariableChange ℚ_[5], (C • L).HasAdditiveReduction ℤ_[5]) ∧
      ∀ C : WeierstrassCurve.VariableChange ℚ_[5], (C • L).IsMinimal ℤ_[5] →
        (C • L).HasAdditiveReduction ℤ_[5]) := by
  sorry

end OMA.S_mo_135540
