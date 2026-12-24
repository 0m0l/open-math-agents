import OMAStatements.S_mo_477302

open OMA.S_mo_477302
open OMA.S_mo_477302.LocalBrauer

namespace BrauerProof

variable {K : Type} [Field K] {n : ℕ}

lemma evaluate (c : cycles K) (m : ℤ) (s t : G K) :
    (c ^ m).val (s,t) = c.val (s,t) ^ m := by
  rw [Subgroup.coe_zpow]
  exact map_zpow (LocallyConstant.evalMonoidHom (s,t)) c.val m

lemma reps (x y : torsion K n) (m : ℤ) : PowerRep x y m ↔ x ^ m = y := by
  have aux (c d : cycles K) (hc : cls K c = x.val) (hd : cls K d = y.val) :
      x ^ m = y ↔ (c ^ m)⁻¹ * d ∈ boundaries K := by
    rw [← Subtype.coe_inj, Subgroup.coe_zpow, ← hc, ← hd, ← map_zpow (cls K) c m]
    exact QuotientGroup.eq
  constructor
  · intro h
    obtain ⟨c,hc⟩ := QuotientGroup.mk'_surjective (boundaries K) x.val
    obtain ⟨d,hd⟩ := QuotientGroup.mk'_surjective (boundaries K) y.val
    apply (aux c d hc hd).mpr
    obtain ⟨b,hb⟩ := h c d hc hd
    refine ⟨b, ?_⟩
    intro s t
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, LocallyConstant.mul_apply,
      LocallyConstant.inv_apply, evaluate] using hb s t
  · intro h c d hc hd
    obtain ⟨b,hb⟩ := (aux c d hc hd).mp h
    refine ⟨b, ?_⟩
    intro s t
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, LocallyConstant.mul_apply,
      LocallyConstant.inv_apply, evaluate] using hb s t

lemma coordinates (e : torsion K n ≃* Multiplicative (ZMod n))
    (x y : torsion K n) (m : ℤ) :
    PowerRep x y m ↔ (m : ZMod n) * (e x).toAdd = (e y).toAdd := by
  rw [reps, ← e.injective.eq_iff, ← Multiplicative.toAdd.injective.eq_iff,
    map_zpow, toAdd_zpow, zsmul_eq_mul]

end BrauerProof

open BrauerProof

theorem OMA.solution : type_of% @OMA.S_mo_477302.main := by
  intro p hp K L hK hL algK finK algL finL n e u hu
  let prod := fun x y => e.symm (Multiplicative.ofAdd ((e x).toAdd * (e y).toAdd))
  have value (x y) : (e (prod x y)).toAdd = (e x).toAdd * (e y).toAdd := by
    simp [prod]
  refine ⟨prod, value, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨m,hm⟩ := ZMod.intCast_surjective (e x).toAdd
    exact ⟨m, (coordinates e u x m).mpr (by rw [hu, mul_one, hm])⟩
  · intro x y z m h
    rw [coordinates e, hu, mul_one] at h
    rw [coordinates e, h, ← value, Multiplicative.toAdd.injective.eq_iff,
      e.injective.eq_iff]
  · intro x
    apply e.injective
    apply Multiplicative.toAdd.injective
    rw [value, value, map_inv, toAdd_inv, neg_mul_neg]
