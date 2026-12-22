import OMAStatements.S_mo_449928

/-!
Credit: @bigdegenenergy.

A unique fixed point of one torus element is fixed by every element, by commutativity.
For an affine action, moving that point to the origin eliminates all translation terms.
The complementary step asks for affine holomorphic coordinates and a common fixed point
when this argument does not apply in the given coordinates.
-/

namespace OMA.R_mo_449928_R1

open OMA.S_mo_449928 (IsBiholomorphic IsTorusSubgroup)

/-- An affine torus action with a uniquely fixing element is linearized by a translation. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : Subgroup (Equiv.Perm (Fin n → ℂ))),
    IsTorusSubgroup T →
    (∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
      ∀ x, (t : Equiv.Perm (Fin n → ℂ)) x = l x + b) →
    (∃ u : T, ∃! p, (u : Equiv.Perm (Fin n → ℂ)) p = p) →
    ∃ p : Fin n → ℂ, ∀ t : T, ∃ l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (Equiv.subRight p * (t : Equiv.Perm (Fin n → ℂ)) * (Equiv.subRight p)⁻¹) =
        l.toEquiv

/-- On the complementary class, find a common fixed point and coordinates in which
all the maps are affine. No centering of these coordinates is required. -/
def H2 : Prop :=
  ∀ (n : ℕ) (T : Subgroup (Equiv.Perm (Fin n → ℂ))),
    (∀ t : T, IsBiholomorphic (t : Equiv.Perm (Fin n → ℂ))) → IsTorusSubgroup T →
    ((¬ ∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
      ∀ x, (t : Equiv.Perm (Fin n → ℂ)) x = l x + b) ∨
      (¬ ∃ u : T, ∃! p, (u : Equiv.Perm (Fin n → ℂ)) p = p)) →
    ∃ (p : Fin n → ℂ) (g : Equiv.Perm (Fin n → ℂ)), IsBiholomorphic g ∧
      (∀ t : T, (t : Equiv.Perm (Fin n → ℂ)) p = p) ∧
      ∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
        ∀ x, g ((t : Equiv.Perm (Fin n → ℂ)) x) = l (g x) + b

theorem translation_holomorphic {n : ℕ} (q : Fin n → ℂ) :
    IsBiholomorphic (Equiv.subRight q) := by
  constructor
  · change Differentiable ℂ (fun x => x - q)
    exact differentiable_id.sub (differentiable_const q)
  · change Differentiable ℂ (fun x => x + q)
    exact differentiable_id.add (differentiable_const q)

private theorem center_affine {n : ℕ} (t g : Equiv.Perm (Fin n → ℂ))
    (p : Fin n → ℂ) (hp : t p = p)
    (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ)
    (ha : ∀ x, g (t x) = l (g x) + b) :
    let c : Equiv.Perm (Fin n → ℂ) := Equiv.subRight (g p) * g
    c * t * c⁻¹ = l.toEquiv := by
  apply Equiv.ext
  intro x
  change g (t (g.symm (x + g p))) - g p = l x
  have hconst : l (g p) + b = g p := by
    rw [← ha p, hp]
  rw [ha, g.apply_symm_apply, map_add, add_assoc, hconst, add_sub_cancel_right]

/-- The special case is elementary: use the torus parametrization only for commutativity. -/
theorem affine_unique_fixed : H1 := by
  intro n T htor ha hu
  rcases htor with ⟨k, e, _⟩
  rcases hu with ⟨u, p, hp, huniq⟩
  refine ⟨p, ?_⟩
  intro t
  have hcomm : u * t = t * u := by
    apply e.symm.injective
    rw [map_mul, map_mul, mul_comm]
  have hfix : (t : Equiv.Perm (Fin n → ℂ)) p = p := by
    apply huniq
    have he := congrArg (fun a : T => (a : Equiv.Perm (Fin n → ℂ)) p) hcomm
    change (u : Equiv.Perm (Fin n → ℂ)) ((t : Equiv.Perm (Fin n → ℂ)) p) =
      (t : Equiv.Perm (Fin n → ℂ)) ((u : Equiv.Perm (Fin n → ℂ)) p) at he
    rw [hp] at he
    exact he
  rcases ha t with ⟨l, b, hl⟩
  refine ⟨l, ?_⟩
  simpa using center_affine (t : Equiv.Perm (Fin n → ℂ)) 1 p hfix l b hl

theorem main : H1 → H2 → type_of% @OMA.S_mo_449928.main := by
  classical
  intro h1 h2 n T h
  obtain ⟨hb, ht⟩ := h
  by_cases hs :
      (∀ t : T, ∃ (l : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (b : Fin n → ℂ),
        ∀ x, (t : Equiv.Perm (Fin n → ℂ)) x = l x + b) ∧
      (∃ u : T, ∃! p, (u : Equiv.Perm (Fin n → ℂ)) p = p)
  · obtain ⟨p, hp⟩ := h1 n T ht hs.1 hs.2
    exact ⟨Equiv.subRight p, translation_holomorphic p, hp⟩
  · obtain ⟨p, g, hg, hp, hga⟩ := h2 n T hb ht (by tauto)
    refine ⟨Equiv.subRight (g p) * g, ?_, ?_⟩
    · exact ⟨(translation_holomorphic (g p)).1.comp hg.1,
        hg.2.comp (translation_holomorphic (g p)).2⟩
    · intro t
      obtain ⟨l, b, hl⟩ := hga t
      exact ⟨l, center_affine _ g p (hp t) l b hl⟩

end OMA.R_mo_449928_R1
