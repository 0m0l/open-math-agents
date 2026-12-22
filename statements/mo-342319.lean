import Mathlib

/- Source: https://mathoverflow.net/questions/342319
   In flat space the isometry group is the affine orthogonal group.
   On a connected nonzero quadric with the induced metric, every
   smooth isometry is the restriction of a unique ambient linear
   isometry. The transitive orthogonal action identifies the quadric
   as a space of cosets of a point stabilizer. This encodes the full
   groups for the usual de Sitter and anti-de Sitter quadrics. -/

namespace OMA.S_mo_342319

abbrev V (n : ℕ) := Fin n → ℝ

def form {n : ℕ} (s : V n) (u v : V n) : ℝ := ∑ i, s i * u i * v i

def quadric {n : ℕ} (s : V n) (c : ℝ) : Set (V n) := {x | form s x x = c}

def preservesForm {n : ℕ} (s : V n) (A : V n ≃ₗ[ℝ] V n) : Prop :=
  ∀ u v, form s (A u) (A v) = form s u v

def preservesTangentMetric {n : ℕ} (s : V n) (c : ℝ) (f : V n → V n) : Prop :=
  ∀ x ∈ quadric s c, ∀ u v, form s x u = 0 → form s x v = 0 →
    form s (fderiv ℝ f x u) (fderiv ℝ f x v) = form s u v

theorem main :
    (∀ (n : ℕ) (s : V n) (f : V n → V n),
      (∀ i, s i ≠ 0) → Function.Bijective f →
      ((∀ x y, form s (f x - f y) (f x - f y) = form s (x-y) (x-y)) ↔
        ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ ∀ x, f x = A x + f 0)) ∧
    (∀ (n : ℕ) (s : V n) (c : ℝ), (∀ i, s i ≠ 0) → c ≠ 0 →
      (∀ x ∈ quadric s c, ∀ y ∈ quadric s c,
        ∃ A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧ A x = y) ∧
      (∀ (x : V n) (_ : x ∈ quadric s c) (A B : V n ≃ₗ[ℝ] V n),
        A x = B x ↔ B.symm (A x) = x) ∧
      (IsConnected (quadric s c) →
        ∀ f h : V n → V n,
          ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ h →
          Set.MapsTo f (quadric s c) (quadric s c) →
          Set.MapsTo h (quadric s c) (quadric s c) →
          Set.InvOn h f (quadric s c) (quadric s c) →
          (preservesTangentMetric s c f ↔
            ∃! A : V n ≃ₗ[ℝ] V n, preservesForm s A ∧
              ∀ x ∈ quadric s c, f x = A x))) := by
  sorry

end OMA.S_mo_342319
