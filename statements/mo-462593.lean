import Mathlib

/-!
# A finitely presented simple group with prescribed finite subgroups

Source: https://mathoverflow.net/questions/462593
Credit: @petepp2

Is there a finitely presented simple group with exactly 8 conjugacy classes of finite subgroups,
of the isomorphism types `C₁, C₂, C₃, C₂², C₆, S₃, A₄, D₆`? (`D₆` is the dihedral group of order
12, as `S₃` is listed separately.)

We encode the classes by representatives `H 0, …, H 7` of the given types such that every finite
subgroup is conjugate to exactly one of them. We state the positive answer.
-/

namespace OMA.S_mo_462593

/-- MathOverflow 462593: such a finitely presented simple group exists. -/
theorem main : ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧ IsSimpleGroup G ∧
    ∃ H : Fin 8 → Subgroup G,
      Nonempty (H 0 ≃* Multiplicative (ZMod 1)) ∧ Nonempty (H 1 ≃* Multiplicative (ZMod 2)) ∧
      Nonempty (H 2 ≃* Multiplicative (ZMod 3)) ∧
      Nonempty (H 3 ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      Nonempty (H 4 ≃* Multiplicative (ZMod 6)) ∧ Nonempty (H 5 ≃* Equiv.Perm (Fin 3)) ∧
      Nonempty (H 6 ≃* alternatingGroup (Fin 4)) ∧ Nonempty (H 7 ≃* DihedralGroup 6) ∧
      ∀ K : Subgroup G, Finite K →
        ∃! i : Fin 8, ∃ g : G, K = (H i).map (MulAut.conj g).toMonoidHom := by
  sorry

end OMA.S_mo_462593
