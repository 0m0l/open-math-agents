import OMAStatements.S_mo_356154
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Fintype.BigOperators

open OMA.S_mo_356154
open scoped BigOperators Function

theorem OMA.solution : type_of% @OMA.S_mo_356154.main := by
  intro G _ _
  classical
  let n := Fintype.card G
  let S := n.primeFactors
  let q (p : ℕ) : ℤ := ((p ^ n.factorization p : ℕ) : ℤ)
  let A (p : S) := Submodule.torsionBy ℤ G (q p)
  have hn : n ≠ 0 := Fintype.card_ne_zero
  have hprod : (∏ p ∈ S, q p) = (n : ℤ) := by
    rw [← Nat.cast_prod]
    exact congrArg (fun k : ℕ => (k : ℤ)) (Nat.prod_primeFactors_pow_factorization hn).symm
  have hcop : (S : Set ℕ).Pairwise (IsCoprime on q) := by
    intro p hp r hr hpr
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Function.onFun, q, Int.natAbs_natCast] using
      (Nat.pairwise_coprime_pow_primeFactors_factorization (n := n)
        (i := (⟨p, hp⟩ : S)) (j := (⟨r, hr⟩ : S))
        (fun h => hpr (congrArg Subtype.val h)))
  have htor : Module.IsTorsionBy ℤ G (∏ p ∈ S, q p) := by
    rw [hprod]
    intro x
    simpa only [natCast_zsmul] using (card_nsmul_eq_zero (x := x))
  have hi : DirectSum.IsInternal A := Submodule.torsionBy_isInternal hcop htor
  let de := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hi
  have hmem (p : S) (x : G) : x ∈ A p ↔ x ∈ AddCommGroup.primaryComponent G p.1 := by
    change x ∈ Submodule.torsionBy ℤ G (q p) ↔ _
    rw [Submodule.mem_torsionBy_iff]
    simp only [q, natCast_zsmul]
    constructor
    · exact fun h => ⟨n.factorization p, h⟩
    · intro hx
      have hp := Nat.prime_of_mem_primeFactors p.2
      letI : Fact (Nat.Prime p.1) := ⟨hp⟩
      obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent_iff_addOrderOf.mp hx
      have hd : p.1 ^ k ∣ n := hk ▸ addOrderOf_dvd_card (x := x)
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp <| by
        rw [hk]
        exact pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hn).mp hd)
  let c (p : S) : A p ≃+ AddCommGroup.primaryComponent G p.1 :=
    { toFun := fun x => ⟨x.1, (hmem p x.1).mp x.2⟩
      invFun := fun x => ⟨x.1, (hmem p x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e := (de.symm.toAddEquiv.trans
    (DirectSum.linearEquivFunOnFintype ℤ S fun p => A p).toAddEquiv).trans
      (AddEquiv.piCongrRight c)
  letI (p : S) : Fintype (AddCommGroup.primaryComponent G p.1) := Fintype.ofFinite _
  refine ⟨⟨e⟩, ?_⟩
  calc
    Fintype.card G = Fintype.card (∀ p : S, AddCommGroup.primaryComponent G p.1) :=
      Fintype.card_congr e.toEquiv
    _ = ∏ p : S, Fintype.card (AddCommGroup.primaryComponent G p.1) := Fintype.card_pi
    _ = ∏ p ∈ S, Nat.card (AddCommGroup.primaryComponent G p) := by
      simp only [← Nat.card_eq_fintype_card]
      exact Finset.prod_coe_sort S (fun p : ℕ => Nat.card (AddCommGroup.primaryComponent G p))
