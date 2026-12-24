import OMAStatements.S_mo_312486

open OMA.S_mo_312486

open scoped TensorProduct

namespace OMA.P_mo_312486

lemma key (k A : Type*) [Field k] [Ring A] [Algebra k A]
    (y : A ⊗[k] (k ∙ (1 : A))) :
    ((k ∙ (1 : A)).subtype.lTensor A) y
      = (LinearMap.mul' k A ((k ∙ (1 : A)).subtype.lTensor A y)) ⊗ₜ[k] (1 : A) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    obtain ⟨b, hb⟩ := b
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp [LinearMap.mul'_apply, TensorProduct.smul_tmul]
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.add_tmul, ← hx, ← hy]

end OMA.P_mo_312486

theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  set p : Submodule k A := k ∙ (1 : A) with hp
  let f : LinearMap.ker (LinearMap.mul' k A) →ₗ[k] A ⊗[k] (A ⧸ p) :=
    (p.mkQ.lTensor A).comp (LinearMap.ker (LinearMap.mul' k A)).subtype
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hx' : x.val ∈ LinearMap.ker (p.mkQ.lTensor A) := hx
      rw [lTensor_mkQ] at hx'
      obtain ⟨y, hy⟩ := hx'
      have h0 : LinearMap.mul' k A x.val = 0 := x.2
      have := OMA.P_mo_312486.key k A y
      rw [hy, h0, TensorProduct.zero_tmul] at this
      exact Subtype.ext this
    · intro z
      obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective A (Submodule.mkQ_surjective p) z
      refine ⟨⟨w - (LinearMap.mul' k A w) ⊗ₜ[k] (1 : A), ?_⟩, ?_⟩
      · simp [LinearMap.mul'_apply]
      · have h1 : p.mkQ (1 : A) = 0 :=
          (Submodule.Quotient.mk_eq_zero p).mpr (Submodule.mem_span_singleton_self _)
        simp [f, h1]
  exact ⟨LinearEquiv.ofBijective f hbij, fun x => rfl⟩
