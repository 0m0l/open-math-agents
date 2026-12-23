import OMAStatements.S_mo_368579

namespace OMA.P_mo_368579
open Cardinal

theorem part1 (α : Type) (μ : Cardinal.{0}) (hα : ℵ₀ ≤ #α) (hμ : μ < #α)
    (A : Set (Set α)) (hX : ∀ X ∈ A, #X = #α)
    (hI : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) : #A ≤ (#α) ^ μ := by
  have hex : ∀ X : A, ∃ p ⊆ (X : Set α), #p = μ := fun X =>
    Cardinal.le_mk_iff_exists_subset.mp (by rw [hX X X.2]; exact hμ.le)
  choose f hfs hfc using hex
  let g : A → {t : Set α // #t ≤ μ} := fun X => ⟨f X, (hfc X).le⟩
  have hg : Function.Injective g := by
    intro X Y hXY
    by_contra hne
    have heq : f X = f Y := congrArg Subtype.val hXY
    have hsub : f X ⊆ (X : Set α) ∩ Y := fun x hx =>
      ⟨hfs X hx, hfs Y (heq ▸ hx)⟩
    have h1 := Cardinal.mk_le_mk_of_subset hsub
    rw [hfc X] at h1
    exact absurd (hI X X.2 Y Y.2 (fun h => hne (Subtype.ext h))) (not_lt.mpr h1)
  calc #A ≤ #{t : Set α // #t ≤ μ} := Cardinal.mk_le_of_injective hg
    _ ≤ max #α ℵ₀ ^ μ := Cardinal.mk_bounded_set_le α μ
    _ = (#α) ^ μ := by rw [max_eq_left hα]

end OMA.P_mo_368579

open Cardinal OMA.S_mo_368579 in
/-- Choose a μ-subset of each member; this is injective, so #A ≤ #{t | #t ≤ μ} ≤ κ^μ. -/
theorem OMA.solution : type_of% @OMA.S_mo_368579.main := by
  have p2 : ∀ (α : Type), (∀ μ < #α, (#α) ^ μ ≤ #α) → ¬ IsIntersectionallyStrange α := by
    rintro α h ⟨hα, μ, hμ, A, hX, hA, hI⟩
    have := OMA.P_mo_368579.part1 α μ hα hμ A hX hI
    exact absurd (this.trans (h μ hμ)) (not_le.mpr hA)
  refine ⟨fun α μ hα hμ A hX hI => OMA.P_mo_368579.part1 α μ hα hμ A hX hI, p2, ?_⟩
  apply p2
  intro μ hμ
  rw [Cardinal.mk_nat] at hμ ⊢
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hμ
  exact Cardinal.power_nat_le le_rfl
