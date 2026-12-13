import OMAStatements.S_mo_277997
import Mathlib

namespace OMA.P277997

open scoped Cardinal
open OMA.S_mo_277997

theorem fixEq {S : Type*} (a : S → ℕ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Nat.card (Fixed a n σ) = Nat.card (MulAction.fixedBy (Structures a n) σ) := by
  apply Nat.card_congr
  refine
    { toFun := fun R => ⟨R.1, ?_⟩
      invFun := fun R => ⟨R.1, ?_⟩
      left_inv := fun R => rfl
      right_inv := fun R => rfl }
  · show (fun t => R.1 ⟨t.1, σ.symm ∘ t.2⟩) = R.1
    funext t
    exact R.2 t
  · intro t
    have h : (fun t => R.1 ⟨t.1, σ.symm ∘ t.2⟩) = R.1 := R.2
    exact congrFun h t

theorem fin_part {S : Type*} (a : S → ℕ) (n : ℕ) [Finite (Tuples a n)] :
    Nat.card (IsoTypes a n) =
      (∑ σ : Equiv.Perm (Fin n), Nat.card (Fixed a n σ)) / n.factorial := by
  classical
  have : Fintype (Structures a n) := Fintype.ofFinite _
  have : Fintype (IsoTypes a n) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n))
    (Structures a n)
  simp_rw [fixEq, Nat.card_eq_fintype_card]
  rw [hB, Fintype.card_perm, Fintype.card_fin, Nat.mul_div_cancel _ (Nat.factorial_pos n)]

theorem inf_part {S : Type*} (a : S → ℕ) (n : ℕ) [Infinite (Tuples a n)] :
    #(IsoTypes a n) = 2 ^ #(Tuples a n) := by
  have hX : #(Structures a n) = 2 ^ #(Tuples a n) := by
    rw [Cardinal.mk_arrow]
    simp
  apply le_antisymm
  · rw [← hX]
    exact Cardinal.mk_le_of_surjective Quotient.mk''_surjective
  · rw [← hX]
    have hle : #(Structures a n) ≤ #(IsoTypes a n) * #(ULift (Equiv.Perm (Fin n))) := by
      have : Function.Surjective
          (fun p : IsoTypes a n × ULift (Equiv.Perm (Fin n)) => p.2.down • p.1.out) := by
        intro R
        obtain ⟨g, hg⟩ := (Quotient.mk_out (s := MulAction.orbitRel (Equiv.Perm (Fin n))
          (Structures a n)) R : Quotient.out (⟦R⟧ : IsoTypes a n) ∈ MulAction.orbit _ R)
        refine ⟨(⟦R⟧, ULift.up g⁻¹), ?_⟩
        simp only
        rw [← hg, inv_smul_smul]
      calc #(Structures a n) ≤ #(IsoTypes a n × ULift (Equiv.Perm (Fin n))) :=
            Cardinal.mk_le_of_surjective this
        _ = _ := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hinfX : Cardinal.aleph0 ≤ #(Structures a n) := by
      rw [hX]
      exact (Cardinal.infinite_iff.1 inferInstance).trans (Cardinal.cantor _).le
    have hfin : #(ULift (Equiv.Perm (Fin n))) < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite _
    have hpos : #(ULift (Equiv.Perm (Fin n))) ≠ 0 := Cardinal.mk_ne_zero _
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge (#(IsoTypes a n)) Cardinal.aleph0 with h1 | h1
    · have := Cardinal.mul_lt_aleph0 h1 hfin
      exact absurd (hle.trans_lt this) (not_lt.2 hinfX)
    · have hm : #(IsoTypes a n) * #(ULift (Equiv.Perm (Fin n))) = #(IsoTypes a n) :=
        Cardinal.mul_eq_left h1 (hfin.le.trans h1) hpos
      rw [hm] at hle
      exact absurd hle (not_le.2 hlt)

end OMA.P277997

theorem OMA.solution : type_of% @OMA.S_mo_277997.main :=
  fun _ a n => ⟨fun {_} => OMA.P277997.fin_part a n, fun {_} => OMA.P277997.inf_part a n⟩
