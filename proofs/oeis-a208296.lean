import OMAStatements.S_oeis_a208296
import Mathlib

namespace OMA.OEISA208296

open OMA.S_oeis_a208296

theorem units3 : ∀ a : (ZMod 3)ˣ, a = 1 ∨ a = -1 := by decide

theorem nine : IsCyclic (ModdUnits (3 * 3)) := by
  haveI : IsCyclic (ZMod (3 * 3))ˣ :=
    (ZMod.isCyclic_units_iff (3 * 3)).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨3, 2, Nat.prime_three, by decide, by norm_num, Or.inl (by norm_num)⟩))))
  exact isCyclic_of_surjective (QuotientGroup.mk' (signs (3 * 3))) (QuotientGroup.mk'_surjective _)

noncomputable def E (p : ℕ) (h : Nat.Coprime 3 p) : (ZMod (3 * p))ˣ ≃* (ZMod 3)ˣ × (ZMod p)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

theorem E_neg_one (p : ℕ) (h : Nat.Coprime 3 p) : E p h (-1) = (-1, -1) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · show ((ZMod.chineseRemainder h) (-1 : ZMod (3 * p))).1 = -1
    rw [map_neg, map_one]
    rfl
  · show ((ZMod.chineseRemainder h) (-1 : ZMod (3 * p))).2 = -1
    rw [map_neg, map_one]
    rfl

noncomputable def ψ (p : ℕ) (h : Nat.Coprime 3 p) : (ZMod p)ˣ →* ModdUnits (3 * p) :=
  (QuotientGroup.mk' (signs (3 * p))).comp
    ((E p h).symm.toMonoidHom.comp (MonoidHom.inr (ZMod 3)ˣ (ZMod p)ˣ))

theorem ψ_apply (p : ℕ) (h : Nat.Coprime 3 p) (b : (ZMod p)ˣ) :
    ψ p h b = QuotientGroup.mk' (signs (3 * p)) ((E p h).symm (1, b)) := rfl

theorem coprime_case (p : ℕ) (hp : p.Prime) (h : Nat.Coprime 3 p) :
    IsCyclic (ModdUnits (3 * p)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine isCyclic_of_surjective (ψ p h) ?_
  intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (signs (3 * p)) x
  rcases units3 (E p h u).1 with ha | ha
  · refine ⟨(E p h u).2, ?_⟩
    rw [ψ_apply]
    have hu : (E p h).symm (1, (E p h u).2) = u := by
      have h1 : ((1 : (ZMod 3)ˣ), (E p h u).2) = E p h u := Prod.ext ha.symm rfl
      rw [h1, MulEquiv.symm_apply_apply]
    rw [hu]
  · refine ⟨-(E p h u).2, ?_⟩
    rw [ψ_apply]
    have hu : (E p h).symm (1, -(E p h u).2) = -1 * u := by
      apply (E p h).injective
      rw [MulEquiv.apply_symm_apply, map_mul, E_neg_one]
      refine Prod.ext ?_ ?_
      · show (1 : (ZMod 3)ˣ) = -1 * (E p h u).1
        rw [ha]
        simp
      · show -(E p h u).2 = -1 * (E p h u).2
        simp
    rw [hu]
    show ((-1 * u : (ZMod (3 * p))ˣ) : ModdUnits (3 * p)) = (u : ModdUnits (3 * p))
    apply QuotientGroup.eq.mpr
    have h2 : (-1 * u)⁻¹ * u = (-1 : (ZMod (3 * p))ˣ) := by
      rw [mul_inv, inv_mul_cancel_right]
      simp
    rw [h2]
    exact Subgroup.mem_zpowers _

end OMA.OEISA208296

theorem OMA.solution : type_of% @OMA.S_oeis_a208296.main := by
  intro p hp _
  by_cases h3 : p = 3
  · subst h3
    exact OMA.OEISA208296.nine
  · exact OMA.OEISA208296.coprime_case p hp
      ((Nat.coprime_primes Nat.prime_three hp).mpr (Ne.symm h3))
