import OMAStatements.S_mo_219089

open OMA.S_mo_219089

namespace OMA.P_mo_219089

theorem fwd {G : Type*} [Group G] (q s p : G) (h : q * s * q = p) :
    (q * s) ^ 2 = p * s := by
  rw [← h, sq]; group

theorem bwd {G : Type*} [Group G] (r s p : G) (h : r ^ 2 = p * s) :
    r * s⁻¹ * s * (r * s⁻¹) = p := by
  have hp : p = r ^ 2 * s⁻¹ := by rw [h]; group
  rw [hp, sq]; group

end OMA.P_mo_219089

theorem OMA.solution : type_of% @OMA.S_mo_219089.main := by
  intro n k _ _ p
  refine ⟨{ toFun := fun q => ⟨q.val * indexShift n k,
                OMA.P_mo_219089.fwd q.val (indexShift n k) p q.property⟩
            invFun := fun r => ⟨r.val * (indexShift n k)⁻¹,
                OMA.P_mo_219089.bwd r.val (indexShift n k) p r.property⟩
            left_inv := ?_
            right_inv := ?_ }, ?_, ?_⟩
  · intro q
    apply Subtype.ext
    show q.val * indexShift n k * (indexShift n k)⁻¹ = q.val
    group
  · intro r
    apply Subtype.ext
    show r.val * (indexShift n k)⁻¹ * indexShift n k = r.val
    group
  · intro q
    rfl
  · intro r
    rfl
