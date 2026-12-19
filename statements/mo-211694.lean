import Mathlib

/-!
# Realization of braiding on infinite dimensional vector space via Yetter-Drinfeld structure over Hopf algebra

Source: https://mathoverflow.net/questions/211694
Credit: @Andyi955

Question (MathOverflow 211694):
For a finite-dimensional vector space V over a field k, a braiding Psi on V can be realized via a
Yetter-Drinfeld module structure over a Hopf algebra with invertible antipode if and only if Psi is
biinvertible (rigid). Is this equivalence true in general when V is an arbitrary (possibly
infinite-dimensional) vector space?

Conventions:
- A braiding on a k-vector space V is a k-linear automorphism Psi of V ⊗[k] V satisfying the braid
  equation (Psi ⊗ id) ∘ (id ⊗ Psi) ∘ (Psi ⊗ id) = (id ⊗ Psi) ∘ (Psi ⊗ id) ∘ (id ⊗ Psi).
- Biinvertibility (rigidity) of Psi means that the canonical contraction map
  flatEval Psi : V^* ⊗[k] V -> End_k(V), sending f ⊗ v to (w |-> (f ⊗ id)(Psi(v ⊗ w))),
  factors through the canonical map V ⊗[k] V^* -> End_k(V) via a k-linear isomorphism
  flat : V^* ⊗[k] V ≃ₗ[k] V ⊗[k] V^*.
  For finite-dimensional V this coincides with the standard Takeuchi / Majid biinvertibility
  condition, and for arbitrary (even infinite-dimensional) left-left Yetter-Drinfeld modules over a
  Hopf algebra with invertible antipode, this biinvertibility condition holds automatically.
- A left-left Yetter-Drinfeld module over a k-Hopf algebra H consists of a k-linear left H-action
  (an algebra map H -> End_k(V)) and a left H-coaction V -> H ⊗[k] V (coassociative and counital)
  satisfying the standard Yetter-Drinfeld compatibility condition
  h_(1) v_(-1) ⊗ h_(2) · v_(0) = (h_(1) · v)_(-1) h_(2) ⊗ (h_(1) · v)_(0),
  with induced braiding Psi(v ⊗ w) = (v_(-1) · w) ⊗ v_(0).
-/

namespace OMA.S_mo_211694

open scoped TensorProduct

/-- A braiding (invertible Yang-Baxter operator) on a `k`-vector space `V`. -/
structure Braiding (k V : Type) [Field k] [AddCommGroup V] [Module k V] where
  toEquiv : (V ⊗[k] V) ≃ₗ[k] (V ⊗[k] V)
  braid_eq :
    let f12 := toEquiv.toLinearMap.rTensor V
    let f23 :=
      (TensorProduct.assoc k V V V).symm.toLinearMap ∘ₗ
        toEquiv.toLinearMap.lTensor V ∘ₗ
        (TensorProduct.assoc k V V V).toLinearMap
    f12 ∘ₗ f23 ∘ₗ f12 = f23 ∘ₗ f12 ∘ₗ f23

/-- The canonical contraction `V^* ⊗ V -> End_k(V)` induced by `Ψ : V ⊗ V -> V ⊗ V`,
sending `f ⊗ v` to `w ↦ (f ⊗ id)(Ψ(v ⊗ w))`. -/
noncomputable def flatEval (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (Ψ : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V)) :
    (Module.Dual k V ⊗[k] V) →ₗ[k] (V →ₗ[k] V) :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun (f : Module.Dual k V) (v : V) =>
        (TensorProduct.lid k V).toLinearMap ∘ₗ f.rTensor V ∘ₗ Ψ ∘ₗ TensorProduct.mk k V V v)
      (fun f₁ f₂ v => by
        ext w
        simp [LinearMap.rTensor_add])
      (fun c f v => by
        ext w
        simp [LinearMap.rTensor_smul])
      (fun f v₁ v₂ => by
        ext w
        simp)
      (fun c f v => by
        ext w
        simp))

/-- The canonical map `V ⊗ V^* -> End_k(V)` sending `u ⊗ g` to `w ↦ g(w) • u`. -/
noncomputable def dualTensorToEnd (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    (V ⊗[k] Module.Dual k V) →ₗ[k] (V →ₗ[k] V) :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun (u : V) (g : Module.Dual k V) => g.smulRight u)
      (fun u₁ u₂ g => by
        ext w
        simp [smul_add])
      (fun c u g => by
        ext w
        change g w • (c • u) = c • (g w • u)
        rw [smul_comm])
      (fun u g₁ g₂ => by
        ext w
        simp [add_smul])
      (fun c u g => by
        ext w
        simp [mul_smul]))

/-- A braiding `Ψ` on `V` is biinvertible (rigid) if `flatEval Ψ` factors through
`dualTensorToEnd` via a linear isomorphism `V^* ⊗ V ≃ₗ V ⊗ V^*`. -/
def IsBiinvertible (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (Ψ : Braiding k V) : Prop :=
  ∃ flat : (Module.Dual k V ⊗[k] V) ≃ₗ[k] (V ⊗[k] Module.Dual k V),
    dualTensorToEnd k V ∘ₗ flat.toLinearMap = flatEval k V Ψ.toEquiv.toLinearMap

/-- Helper bilinear map for the LHS of the left-left Yetter-Drinfeld compatibility axiom:
`(h₁ ⊗ h₂, h' ⊗ v') ↦ (h₁ * h') ⊗ (h₂ · v')`. -/
noncomputable def ydCombineLHS (k H V : Type) [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module k V] (action : H →ₐ[k] Module.End k V) :
    (H ⊗[k] H) →ₗ[k] (H ⊗[k] V) →ₗ[k] (H ⊗[k] V) :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun h₁ h₂ =>
        TensorProduct.lift
          (LinearMap.mk₂ k
            (fun h' v' => (h₁ * h') ⊗ₜ[k] (action h₂ v'))
            (fun h'₁ h'₂ v' => by simp [mul_add, TensorProduct.add_tmul])
            (fun c h' v' => by simp [TensorProduct.smul_tmul'])
            (fun h' v'₁ v'₂ => by simp [TensorProduct.tmul_add])
            (fun c h' v' => by simp [TensorProduct.tmul_smul])))
      (fun h₁ h₁' h₂ => by
        apply TensorProduct.ext'
        intro h' v'
        simp [add_mul, TensorProduct.add_tmul]
        rfl)
      (fun c h₁ h₂ => by
        apply TensorProduct.ext'
        intro h' v'
        simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, smul_mul_assoc]
        rw [← TensorProduct.smul_tmul']
        rfl)
      (fun h₁ h₂ h₂' => by
        apply TensorProduct.ext'
        intro h' v'
        simp [TensorProduct.tmul_add]
        rfl)
      (fun c h₁ h₂ => by
        apply TensorProduct.ext'
        intro h' v'
        simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul]
        rw [TensorProduct.tmul_smul]
        rfl))

/-- Helper linear map for the RHS of the left-left Yetter-Drinfeld compatibility axiom:
`h₁ ⊗ h₂ ↦ (h₁ · v)_(-1) * h₂ ⊗ (h₁ · v)_(0)`. -/
noncomputable def ydCombineRHS (k H V : Type) [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module k V] (action : H →ₐ[k] Module.End k V)
    (coaction : V →ₗ[k] H ⊗[k] V) (v : V) :
    (H ⊗[k] H) →ₗ[k] (H ⊗[k] V) :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun h₁ h₂ => (LinearMap.mulRight k h₂).rTensor V (coaction (action h₁ v)))
      (fun h₁ h₁' h₂ => by simp [map_add])
      (fun c h₁ h₂ => by simp [map_smul])
      (fun h₁ h₂ h₂' => by
        have hmul : LinearMap.mulRight k (h₂ + h₂') =
            LinearMap.mulRight k h₂ + LinearMap.mulRight k h₂' := by
          ext x
          simp [mul_add]
        rw [hmul, LinearMap.rTensor_add, LinearMap.add_apply])
      (fun c h₁ h₂ => by
        have hmul : LinearMap.mulRight k (c • h₂) = c • LinearMap.mulRight k h₂ := by
          ext x
          simp
        rw [hmul, LinearMap.rTensor_smul, LinearMap.smul_apply]))

/-- A left-left Yetter-Drinfeld module over a `k`-Hopf algebra `H`. -/
structure LeftYetterDrinfeld (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] where
  action : H →ₐ[k] Module.End k V
  coaction : V →ₗ[k] H ⊗[k] V
  coassoc :
    (TensorProduct.assoc k H H V).toLinearMap ∘ₗ
      (Coalgebra.comul (R := k) (A := H)).rTensor V ∘ₗ coaction =
      coaction.lTensor H ∘ₗ coaction
  counit_coaction :
    (TensorProduct.lid k V).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k) (A := H)).rTensor V ∘ₗ coaction =
      LinearMap.id
  yd_compat :
    ∀ (h : H) (v : V),
      ydCombineLHS k H V action (Coalgebra.comul (R := k) h) (coaction v) =
        ydCombineRHS k H V action coaction v (Coalgebra.comul (R := k) h)

/-- Helper map sending `(h ⊗ u)` and `w` to `(h · w) ⊗ u`. -/
noncomputable def ydActSwap (k H V : Type) [Field k] [Ring H] [Algebra k H]
    [AddCommGroup V] [Module k V] (action : H →ₐ[k] Module.End k V) :
    (H ⊗[k] V) →ₗ[k] V →ₗ[k] (V ⊗[k] V) :=
  TensorProduct.lift
    (LinearMap.mk₂ k
      (fun h u => (TensorProduct.mk k V V).flip u ∘ₗ action h)
      (fun h₁ h₂ u => by
        ext w
        simp)
      (fun c h u => by
        ext w
        simp)
      (fun h u₁ u₂ => by
        ext w
        simp)
      (fun c h u => by
        ext w
        simp))

/-- The braiding `v ⊗ w ↦ (v_(-1) · w) ⊗ v_(0)` induced by a left-left Yetter-Drinfeld module. -/
noncomputable def ydBraiding (k H V : Type) [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] (yd : LeftYetterDrinfeld k H V) :
    (V ⊗[k] V) →ₗ[k] (V ⊗[k] V) :=
  TensorProduct.lift (ydActSwap k H V yd.action ∘ₗ yd.coaction)

/-- A braiding `Ψ` on `V` is realizable via a Yetter-Drinfeld structure over a Hopf algebra with
invertible antipode if there exist a `k`-Hopf algebra `H` with bijective antipode and a left-left
Yetter-Drinfeld structure on `V` over `H` whose induced braiding equals `Ψ`. -/
def IsRealizableViaYD (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (Ψ : Braiding k V) : Prop :=
  ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra k H),
    Function.Bijective (HopfAlgebra.antipode k (A := H)) ∧
    ∃ yd : LeftYetterDrinfeld k H V,
      ydBraiding k H V yd = Ψ.toEquiv.toLinearMap

theorem main :
    ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V]
      (Ψ : Braiding k V),
      IsRealizableViaYD k V Ψ ↔ IsBiinvertible k V Ψ := by
  sorry

end OMA.S_mo_211694
