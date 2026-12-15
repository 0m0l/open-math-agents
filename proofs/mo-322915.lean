import OMAStatements.S_mo_322915
import Mathlib

/-!
Take X = Unit and Y = Bool (discrete), based at () and true. All generalized loops
into Unit agree, and a generalized loop into Bool is constant (the cube is
connected) and equals true on the boundary, so every homotopy group is trivial on
both sides. But free homotopy classes S³ → Unit form a subsingleton, while the
constant maps false and true are not homotopic into Bool (a homotopy evaluated at
a point would be a continuous path from false to true in a discrete space).
-/

theorem OMA.solution : type_of% @OMA.S_mo_322915.main := by
  have mk : ∀ (G H : Type) [Mul G] [Mul H] [Inhabited G] [Inhabited H],
      (∀ a b : G, a = b) → (∀ a b : H, a = b) → Nonempty (G ≃* H) :=
    fun G H _ _ _ _ hG hH =>
      ⟨{ toFun := fun _ => default
         invFun := fun _ => default
         left_inv := fun _ => hG _ _
         right_inv := fun _ => hH _ _
         map_mul' := fun _ _ => hH _ _ }⟩
  refine ⟨Unit, Bool, inferInstance, inferInstance, (), true, fun n => ?_, ?_⟩
  · have hB : ∀ p : GenLoop (Fin (n+1)) Bool true, ∀ y, p y = true := by
      intro p y
      have hb : p (fun _ => 0) = true := p.2 _ ⟨0, Or.inl rfl⟩
      have hc : p y = p (fun _ => 0) :=
        (isPreconnected_univ_pi fun _ => isPreconnected_univ).constant
          p.1.continuous.continuousOn (Set.mem_univ_pi.2 fun _ => trivial)
          (Set.mem_univ_pi.2 fun _ => trivial)
      exact hc.trans hb
    refine mk _ _ (fun a b => ?_) (fun a b => ?_)
    · refine Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin (n+1)) ())
        (s₂ := GenLoop.Homotopic.setoid (Fin (n+1)) ()) a b fun p q => ?_
      rw [GenLoop.ext p q fun _ => Subsingleton.elim _ _]
    · refine Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin (n+1)) true)
        (s₂ := GenLoop.Homotopic.setoid (Fin (n+1)) true) a b fun p q => ?_
      rw [GenLoop.ext p q fun y => (hB p y).trans (hB q y).symm]
  · have hU : ∀ a b : OMA.S_mo_322915.Classes Unit, a = b := fun a b =>
      Quotient.inductionOn₂ a b fun f g => by
        rw [ContinuousMap.ext fun _ => Subsingleton.elim (f _) (g _)]
    have hne : (⟦ContinuousMap.const OMA.S_mo_322915.S3 false⟧ : OMA.S_mo_322915.Classes Bool)
        ≠ ⟦ContinuousMap.const OMA.S_mo_322915.S3 true⟧ := by
      intro h
      have h2 : ContinuousMap.Homotopic (ContinuousMap.const OMA.S_mo_322915.S3 false)
          (ContinuousMap.const OMA.S_mo_322915.S3 true) := Quotient.exact h
      obtain ⟨H⟩ := h2
      let pt : OMA.S_mo_322915.S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
      have e := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
        (f := fun t => H (t, pt)) (by fun_prop) (x := 0) (y := 1)
      simp at e
    rintro ⟨e⟩
    exact hne (e.symm.injective (hU _ _))
