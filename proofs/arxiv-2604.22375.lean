import OMAStatements.S_arxiv_2604_22375
import Mathlib

namespace OMA.P_arxiv_2604_22375

theorem anisimov_main : ∀ (G : Type) [Group G] (S : Set G), S.Finite →
    (∀ {g : G}, g ∈ S → g⁻¹ ∈ S) →
    Function.Surjective (FreeMonoid.lift ((↑) : S → G)) →
    (Language.IsRegular {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1} ↔
      Finite G) := by
  intro G _ S _ _ hsurj
  set π : List S → G := fun w => FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) with hπ
  have hmul : ∀ u v : List S, π (u ++ v) = π u * π v := by
    intro u v
    simp only [hπ, FreeMonoid.ofList_append, map_mul]
  have hπs : ∀ g : G, ∃ w : List S, π w = g := by
    intro g
    obtain ⟨x, hx⟩ := hsurj g
    exact ⟨FreeMonoid.toList x, by simp only [hπ, FreeMonoid.ofList_toList]; exact hx⟩
  set L : Language S := {w | FreeMonoid.lift ((↑) : S → G) (FreeMonoid.ofList w) = 1} with hL
  let f : G → Language S := fun g => {y | g * π y = 1}
  have hq : ∀ u : List S, L.leftQuotient u = f (π u) := by
    intro u
    ext y
    show u ++ y ∈ L ↔ π u * π y = 1
    rw [← hmul]
    rfl
  have hrange : Set.range L.leftQuotient = Set.range f := by
    ext s
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨π u, (hq u).symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨u, rfl⟩ := hπs g
      exact ⟨u, hq u⟩
  have hinj : Function.Injective f := by
    intro g g' h
    obtain ⟨v, hv⟩ := hπs g⁻¹
    have h1 : v ∈ f g := by
      show g * π v = 1
      rw [hv, mul_inv_cancel]
    rw [h] at h1
    have h2 : g' * g⁻¹ = 1 := by
      have : g' * π v = 1 := h1
      rwa [hv] at this
    exact (mul_inv_eq_one.mp h2).symm
  rw [Language.isRegular_iff_finite_range_leftQuotient, hrange]
  constructor
  · intro hfin
    have : Finite (Set.range f) := hfin.to_subtype
    exact Finite.of_injective (fun g => (⟨f g, g, rfl⟩ : Set.range f))
      (fun a b hab => hinj (congrArg Subtype.val hab))
  · intro _
    exact Set.finite_range f

end OMA.P_arxiv_2604_22375

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main :=
  OMA.P_arxiv_2604_22375.anisimov_main
