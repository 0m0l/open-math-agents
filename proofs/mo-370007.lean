import OMAStatements.S_mo_370007
open OMA.S_mo_370007
noncomputable def raw {A B} (f : Map A B) : Free A →ₗ[ℝ] Tangent B := Finsupp.linearCombination ℝ (fun t => inc (push f t.1) t.2)
lemma rg {A B} (f : Map A B) (p : Plot A) (v) : raw f (gen p v) = inc (push f p) v := by simp [raw,gen]
lemma vn {A} {x : Free A} (h : Rel A x) : (relations A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
lemma rs {A B} (f : Map A B) : relations A ≤ (raw f).ker := by
  refine Submodule.span_le.mpr (fun x hx => ?_)
  change raw f x = 0
  cases hx with
  | add p v w => simpa only [map_sub, rg, inc] using vn (Rel.add (push f p) v w)
  | scale p r v => simpa only [map_sub, map_smul, rg, inc] using vn (Rel.scale (push f p) r v)
  | change p q h sm hz maps tri v => simpa only [map_sub, rg, inc] using vn (Rel.change (push f p) (push f q) h sm hz maps (fun z => congrArg f.f (tri z)) v)
noncomputable def dr {A B} (f : Map A B) : Tangent A →ₗ[ℝ] Tangent B := (relations A).liftQ (raw f) (rs f)
lemma ac {A B} (f : Map A B) (p : Plot A) (v) : dr f (inc p v) = inc (push f p) v := rg f p v
lemma uq {A B} (l m : Tangent A →ₗ[ℝ] Tangent B) (h : ∀ p v, l (inc p v) = m (inc p v)) : l = m := by
  have he : l.comp (relations A).mkQ = m.comp (relations A).mkQ := by
    apply Finsupp.lhom_ext'
    intro t
    apply LinearMap.ext_ring
    exact h t.1 t.2
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (relations A).mkQ_surjective x
  exact LinearMap.congr_fun he y
theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  refine ⟨fun _ _ f => dr f, fun _ _ => ac, ?_, ?_⟩
  · intro A
    apply uq
    intro p v
    rw [ac]
    rfl
  · intro A B C f g
    apply uq
    intro p v
    change dr (comp g f) (inc p v) = dr g (dr f (inc p v))
    rw [ac, ac f, ac g]
    rfl
-- shorter proof (prooflen 1325 vs 1581 on main, comments/whitespace removed); replacement under the 5%/20-char rule
