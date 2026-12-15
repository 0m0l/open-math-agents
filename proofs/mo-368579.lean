import OMAStatements.S_mo_368579

open Cardinal OMA.S_mo_368579

namespace OMA.P_mo_368579

theorem family_le_power (α : Type) (μ : Cardinal.{0}) (hμ : μ < #α)
    (A : Set (Set α)) (hsize : ∀ X ∈ A, #X = #α)
    (hinter : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) :
    #A ≤ (#α) ^ μ := by
  classical
  have embeddings (X : A) : Nonempty (μ.out ↪ (X : Set α)) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_out, hsize X.val X.property]
    exact hμ.le
  let e (X : A) : μ.out ↪ (X : Set α) := Classical.choice (embeddings X)
  let f (X : A) (i : μ.out) : α := (e X i).val
  have hf : Function.Injective f := by
    intro X Y h
    by_contra hne
    have hXY : X.val ≠ Y.val := fun he => hne (Subtype.ext he)
    let g (i : μ.out) : (X.val ∩ Y.val : Set α) :=
      ⟨f X i, (e X i).property, by rw [h]; exact (e Y i).property⟩
    have hg : Function.Injective g := by
      intro i j hij
      exact (e X).injective (Subtype.ext (congrArg (fun z : (X.val ∩ Y.val : Set α) => z.val) hij))
    have hle := Cardinal.mk_le_of_injective hg
    rw [Cardinal.mk_out] at hle
    exact (not_lt_of_ge hle) (hinter X.val X.property Y.val Y.property hXY)
  simpa only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_out] using
    Cardinal.mk_le_of_injective hf

theorem obstruction (α : Type) (hp : ∀ μ < #α, (#α) ^ μ ≤ #α) :
    ¬ IsIntersectionallyStrange α := by
  rintro ⟨_, μ, hμ, A, hsize, hlarge, hinter⟩
  exact (not_lt_of_ge ((family_le_power α μ hμ A hsize hinter).trans (hp μ hμ))) hlarge

end OMA.P_mo_368579

theorem OMA.solution : type_of% @OMA.S_mo_368579.main := by
  refine ⟨?_, OMA.P_mo_368579.obstruction, OMA.P_mo_368579.obstruction ℕ ?_⟩
  · intro α μ _ hμ A hsize hinter
    exact OMA.P_mo_368579.family_le_power α μ hμ A hsize hinter
  · rw [Cardinal.mk_nat]
    exact fun μ hμ => Cardinal.pow_le le_rfl hμ
