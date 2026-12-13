import OMAStatements.S_mo_238820
import Mathlib

namespace OMA.P238820

abbrev KF := AlgebraicClosure (ZMod 2)

lemma torsion (u : KFˣ) : ∃ m, 0 < m ∧ u ^ m = 1 := by
  have hint : IsIntegral (ZMod 2) (u : KF) := Algebra.IsIntegral.isIntegral _
  let L := IntermediateField.adjoin (ZMod 2) {(u : KF)}
  have : FiniteDimensional (ZMod 2) L := IntermediateField.adjoin.finiteDimensional hint
  have : Finite L := Module.finite_of_finite (ZMod 2)
  have hmem : (u : KF) ∈ L := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  let x : L := ⟨u, hmem⟩
  have hx : x ≠ 0 := by
    intro h; apply u.ne_zero; exact congrArg Subtype.val h
  let v := Units.mk0 x hx
  obtain ⟨m, hm, hvm⟩ := (isOfFinOrder_of_finite v).exists_pow_eq_one
  refine ⟨m, hm, ?_⟩
  ext
  have := congrArg (fun w : Lˣ => ((w : L) : KF)) hvm
  simpa [v, x] using this

lemma divisible (g : KFˣ) (m : ℕ) (hm : 0 < m) : ∃ z : KFˣ, z ^ m = g := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (g : KF) hm
  have hz0 : z ≠ 0 := by
    intro h; rw [h, zero_pow hm.ne'] at hz; exact g.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, by ext; simpa using hz⟩

lemma tprod_eq_zero (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Additive KFˣ) :
    PiTensorProduct.tprod ℤ f = 0 := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨m, hm, hum⟩ := torsion (Additive.toMul (f i0))
  obtain ⟨z, hz⟩ := divisible (Additive.toMul (f i1)) m hm
  have hf1 : f = Function.update f i1 ((m : ℤ) • Additive.ofMul z) := by
    funext i
    by_cases hi : i = i1
    · subst hi
      rw [Function.update_self, natCast_zsmul, ← ofMul_pow, hz, ofMul_toMul]
    · rw [Function.update_of_ne hi]
  rw [hf1, MultilinearMap.map_update_smul]
  set g := Function.update f i1 (Additive.ofMul z) with hg
  have hg0 : g i0 = f i0 := by rw [hg, Function.update_of_ne h01]
  have hz0 : (m : ℤ) • g i0 = 0 := by
    rw [hg0, natCast_zsmul, ← ofMul_toMul (f i0), ← ofMul_pow, hum]
    rfl
  have : g = Function.update g i0 (g i0) := by rw [Function.update_eq_self]
  rw [this, ← MultilinearMap.map_update_smul, hz0, MultilinearMap.map_update_zero]

end OMA.P238820

open OMA.P238820 OMA.S_mo_238820 in
theorem OMA.solution : type_of% @OMA.S_mo_238820.main := by
  refine ⟨KF, inferInstance, inferInstance, fun n hn => ?_⟩
  have hT : ∀ t : TensorPower KF n, t = 0 := by
    intro t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r f => rw [tprod_eq_zero n hn f, smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on with
  | H a =>
    induction b using Submodule.Quotient.induction_on with
    | H b => rw [hT a, hT b]
