import OMAStatements.S_mo_370007
namespace OMA.S_mo_370007

noncomputable def raw {A B} (f : Map A B) : Free A →ₗ[ℝ] Tangent B := Finsupp.linearCombination ℝ (fun t : Gen A => inc (push f t.1) t.2)
@[simp] theorem raw_gen {A B} (f : Map A B) (p : Plot A) (v) : raw f (gen p v) = inc (push f p) v := by simp [raw,gen]
theorem vanish {A} {x : Free A} (h : Rel A x) : (relations A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
noncomputable def der {A B} (f : Map A B) : Tangent A →ₗ[ℝ] Tangent B :=
  (relations A).liftQ (raw f) <| Submodule.span_le.2 fun x hx => by
    cases hx with
    | add p v w => simpa [inc] using vanish (.add (push f p) v w)
    | scale p r v => simpa [inc] using vanish (.scale (push f p) r v)
    | change p q h sm hz maps t v => simpa [inc] using vanish (.change (push f p) (push f q) h sm hz maps (fun z => congrArg f.f (t z)) v)
@[simp] theorem action {A B} (f : Map A B) (p : Plot A) (v) : der f (inc p v) = inc (push f p) v := raw_gen f p v
theorem uniq {A B} (l m : Tangent A →ₗ[ℝ] Tangent B) (h : ∀ p v, l (inc p v) = m (inc p v)) : l = m :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext_ring (h t.1 t.2))
end OMA.S_mo_370007
open OMA.S_mo_370007
theorem OMA.solution : type_of% @OMA.S_mo_370007.main :=
  ⟨fun _ _ => der, fun _ _ => action, fun _ => uniq _ _ fun _ _ => action _ _ _, fun _ _ _ _ _ => uniq _ _ fun _ _ => by simp; rfl⟩
