import OMAStatements.S_mo_338437

/-!
Credit: @bigdegenenergy.

For an open first-coordinate half-plane, if no other point shares the
first coordinate of `s₀`, horizontal translations alone suffice. Center
`s₀` on the boundary and move it by less than the positive projection gap
in either direction. The complementary instances constitute the remainder.
-/

namespace OMA.R_mo_338437_R2

open OMA.S_mo_338437 (Plane)
open MeasureTheory
open scoped symmDiff

private lemma first_coord_translate (x : Plane) (t : ℝ) :
    (x + EuclideanSpace.single 0 t : Plane).ofLp 0 = x 0 + t := by
  simp [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply]

/-- In the separated half-plane case the two copies can be taken to be
horizontal translates, with the first copy putting `s₀` inside. -/
def H1 : Prop :=
  ∀ (S : Set Plane), S.Finite → ∀ s₀ ∈ S,
    (∀ x ∈ S, x ≠ s₀ → x 0 ≠ s₀ 0) →
    ∀ (A : Set Plane) (c : ℝ),
      (A = {x | x 0 < c} ∨ A = {x | c < x 0}) →
      ∃ a b : ℝ,
        s₀ + EuclideanSpace.single 0 a ∈ A ∧
        s₀ + EuclideanSpace.single 0 b ∉ A ∧
        ∀ x ∈ S, x ≠ s₀ →
          (x + EuclideanSpace.single 0 a ∈ A ↔ x + EuclideanSpace.single 0 b ∈ A)

/-- The remaining cases: no open first-coordinate half-plane description,
or a collision with the distinguished first coordinate. -/
def H2 : Prop :=
  ∀ (S : Set Plane), S.Finite → ∀ s₀ ∈ S,
    ∀ (A : Set Plane), volume A ≠ 0 → volume Aᶜ ≠ 0 →
      ((¬ ∃ c : ℝ, A = {x | x 0 < c} ∨ A = {x | c < x 0}) ∨
        (∃ x ∈ S, x ≠ s₀ ∧ x 0 = s₀ 0)) →
      ∃ e₁ e₂ : Plane ≃ᵢ Plane,
        (S ∩ e₁ ⁻¹' A) ∆ (S ∩ e₂ ⁻¹' A) = {s₀}

theorem halfPlaneTranslations : H1 := by
  intro S hS s₀ _hs₀ hsep A c hA
  let T := S \ {s₀}
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, x ≠ s₀ → δ ≤ |x 0 - s₀ 0| := by
    by_cases hT : T.Nonempty
    · obtain ⟨y, hy, hmin⟩ := Set.exists_min_image T (fun x => |x 0 - s₀ 0|)
        (hS.subset (fun _ hx => hx.1)) hT
      have hyne : y ≠ s₀ := fun h => hy.2 (Set.mem_singleton_iff.mpr h)
      refine ⟨|y 0 - s₀ 0|, abs_pos.mpr (sub_ne_zero.mpr (hsep y hy.1 hyne)), ?_⟩
      intro x hx hne
      exact hmin x ⟨hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩
    · refine ⟨1, zero_lt_one, ?_⟩
      intro x hx hne
      exact (hT ⟨x, hx, fun h => hne (Set.mem_singleton_iff.mp h)⟩).elim
  obtain ⟨δ, hδ, hmin⟩ := hgap
  let l := c - s₀ 0 - δ / 2
  let r := c - s₀ 0 + δ / 2
  have hl : s₀ 0 + l < c := by dsimp [l]; linarith
  have hr : c < s₀ 0 + r := by dsimp [r]; linarith
  have stable (x : Plane) (hx : x ∈ S) (hne : x ≠ s₀) :
      (x 0 + l < c ∧ x 0 + r < c) ∨ (c < x 0 + l ∧ c < x 0 + r) := by
    have hgapx := hmin x hx hne
    rcases lt_or_gt_of_ne (hsep x hx hne) with hneg | hpos
    · rw [abs_of_neg (sub_neg.mpr hneg)] at hgapx
      left
      dsimp [l, r]
      constructor <;> linarith
    · rw [abs_of_pos (sub_pos.mpr hpos)] at hgapx
      right
      dsimp [l, r]
      constructor <;> linarith
  rcases hA with hA | hA
  · refine ⟨l, r, ?_, ?_, ?_⟩
    · simpa only [hA, Set.mem_ofPred_eq, first_coord_translate] using hl
    · simpa only [hA, Set.mem_ofPred_eq, first_coord_translate] using (not_lt_of_gt hr)
    · intro x hx hne
      simp only [hA, Set.mem_ofPred_eq, first_coord_translate]
      rcases stable x hx hne with ⟨hxl, hxr⟩ | ⟨hxl, hxr⟩
      · simp [hxl, hxr]
      · simp [not_lt_of_gt hxl, not_lt_of_gt hxr]
  · refine ⟨r, l, ?_, ?_, ?_⟩
    · simpa only [hA, Set.mem_ofPred_eq, first_coord_translate] using hr
    · simpa only [hA, Set.mem_ofPred_eq, first_coord_translate] using (not_lt_of_gt hl)
    · intro x hx hne
      simp only [hA, Set.mem_ofPred_eq, first_coord_translate]
      rcases stable x hx hne with ⟨hxl, hxr⟩ | ⟨hxl, hxr⟩
      · simp [not_lt_of_gt hxl, not_lt_of_gt hxr]
      · simp [hxl, hxr]

theorem main : H1 → H2 → type_of% @OMA.S_mo_338437.main := by
  classical
  intro h₁ h₂ S hS s₀ hs₀ A hA hAc
  by_cases hcut : ∃ c : ℝ, A = {x | x 0 < c} ∨ A = {x | c < x 0}
  · by_cases hcollision : ∃ x ∈ S, x ≠ s₀ ∧ x 0 = s₀ 0
    · exact h₂ S hS s₀ hs₀ A hA hAc (Or.inr hcollision)
    · have hsep (x : Plane) (hx : x ∈ S) (hne : x ≠ s₀) : x 0 ≠ s₀ 0 :=
        fun he => hcollision ⟨x, hx, hne, he⟩
      obtain ⟨c, hc⟩ := hcut
      obtain ⟨a, b, ha, hb, hab⟩ := h₁ S hS s₀ hs₀ hsep A c hc
      refine ⟨IsometryEquiv.addRight (EuclideanSpace.single 0 a),
        IsometryEquiv.addRight (EuclideanSpace.single 0 b), ?_⟩
      ext x
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage,
        IsometryEquiv.addRight_apply, Set.mem_singleton_iff]
      by_cases hx : x ∈ S
      · by_cases he : x = s₀
        · subst x
          simp [hs₀, ha, hb]
        · rw [hab x hx he]
          simp [hx, he]
      · have he : x ≠ s₀ := fun h => hx (h.symm ▸ hs₀)
        simp [hx, he]
  · exact h₂ S hS s₀ hs₀ A hA hAc (Or.inl hcut)

end OMA.R_mo_338437_R2
