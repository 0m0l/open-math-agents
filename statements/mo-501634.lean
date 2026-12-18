import Mathlib

/-!
# Non-solvable closed pro-p subgroups of the first congruence subgroup of SL2(F_p[[T]])
Source: https://mathoverflow.net/questions/501634
The asker asks whether every closed non-solvable pro-p subgroup of
`SL_2^1(F_p[[T]]) = ker (SL_2(F_p[[T]]) -> SL_2(F_p))` has finite index (this holds over `Z_p`).
The claim below answers this negatively for every odd prime `p`: there is a closed subgroup `G` of the
first congruence subgroup which is a pro-`p` group (every finite quotient by an open normal subgroup
is a `p`-group, i.e. every element of such a quotient has `p`-power order), is not solvable and has
infinite index. (Concretely `G` consists of the matrices of the congruence subgroup whose entries
are power series in `T^2`.)
-/

open scoped PowerSeries.WithPiTopology

namespace OMA.S_mo_501634

/-- The first congruence subgroup `SL_2^1(F_p[[T]])`: the kernel of reduction modulo `T`. -/
noncomputable abbrev Gamma1 (p : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p))) :=
  (Matrix.SpecialLinearGroup.map (PowerSeries.constantCoeff (R := ZMod p))).ker

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∃ G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p))),
      G ≤ Gamma1 p ∧ IsClosed (G : Set (Matrix.SpecialLinearGroup (Fin 2) (PowerSeries (ZMod p)))) ∧
      (∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPGroup p (G ⧸ N)) ∧
      ¬ Group.IsSolvable G ∧ G.relIndex (Gamma1 p) = 0 := by
  sorry

end OMA.S_mo_501634
