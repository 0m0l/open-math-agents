import OMAStatements.S_mo_232753
import Mathlib

/-!
Multiplicativity of θ k on (1, n) * (a, 1) = (α n a, n) gives β k (α n a) = α (γ k n) (β k a),
that is α ∘ γ k = conj (β k) ∘ α. So SemidirectProduct.lift α β defines δ with
δ (n, k) = α n * β k. The regrouping map ((a, n), k) ↦ (a, (n, k)) is a bijection, and it is
multiplicative because both products have coordinates (a α_n(β_k a'), n γ_k(n'), k k').
-/

theorem OMA.solution : type_of% @OMA.S_mo_232753.main := by
  intro A N K _ _ _ α θ β γ hθ
  have hrel : ∀ k n a, β k (α n a) = α (γ k n) (β k a) := by
    intro k n a
    have h1 := congrArg SemidirectProduct.left (map_mul (θ k) ⟨1, n⟩ ⟨a, 1⟩)
    simpa only [SemidirectProduct.mul_def, hθ, map_one, one_mul, mul_one] using h1
  have hcond : ∀ k, α.comp (γ k).toMonoidHom = (MulAut.conj (β k)).toMonoidHom.comp α := by
    intro k
    refine MonoidHom.ext fun n => MulEquiv.ext fun a => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      MulAut.mul_apply]
    rw [hrel, MulAut.apply_inv_self]
  refine ⟨SemidirectProduct.lift α β hcond,
    { toFun := fun x => ⟨x.left.left, ⟨x.left.right, x.right⟩⟩
      invFun := fun y => ⟨⟨y.left, y.right.left⟩, y.right.right⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := ?_ }, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  rintro ⟨⟨a1, n1⟩, k1⟩ ⟨⟨a2, n2⟩, k2⟩
  simp only [SemidirectProduct.mul_def, hθ]
  rfl
