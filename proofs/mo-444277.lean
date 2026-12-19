import OMAStatements.S_mo_444277

namespace OMA.S_mo_444277

noncomputable section

private theorem lengthFunctor_property : ObjectSurjectiveHomwiseHomeomorphism lengthFunctor := by
  constructor
  · intro x
    change PositiveLength at x
    exact ⟨FreeSemigroup.of x, FreeSemigroup.lift_of id x⟩
  · intro a b
    refine ⟨Homeomorph.refl PUnit, ?_⟩
    rintro ⟨⟩
    rfl

private theorem no_map_to_free (f : PositiveLength → FreeSemigroup PositiveLength)
    (hf : ∀ x y, f (x * y) = f x * f y) : False := by
  have lower : ∀ n : ℕ, ∀ x : PositiveLength, n < (f x).length := by
    intro n
    induction n with
    | zero => intro x; exact Nat.zero_lt_succ _
    | succ n ih =>
      intro x
      let y : PositiveLength := ⟨x.val / 2, half_pos x.property⟩
      have hy : y * y = x := Subtype.ext (add_halves x.val)
      have hn := ih y
      rw [← hy, hf, FreeSemigroup.length_mul]
      omega
  let one : PositiveLength := ⟨1, by norm_num⟩
  exact (Nat.lt_irrefl _) (lower (f one).length one)

end

end OMA.S_mo_444277

open OMA.S_mo_444277

theorem OMA.solution : type_of% @OMA.S_mo_444277.main := by
  refine ⟨lengthFunctor_property, ?_⟩
  rintro C e he ⟨l, _⟩
  apply no_map_to_free (fun x => l.obj (e.symm x))
  intro x y
  have he' : e.symm (x * y) = C.mulObj (e.symm x) (e.symm y) := by
    apply e.injective
    simp [he]
  rw [he', l.map_mulObj]
  rfl

