import OMAStatements.S_mo_397360
import Mathlib

namespace OMA.S_mo_397360

theorem t1 (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] (K : KoszulConnection A V) :
      (∀ X Y, torsion K X Y = -torsion K Y X) ∧
      (∀ (f : A) X Y, torsion K (f • X) Y = f • torsion K X Y) ∧
      (∀ (f : A) X Y, torsion K X (f • Y) = f • torsion K X Y) ∧
      (∀ X Y, K.nabla X Y = 0 → K.nabla Y X = 0 → K.br X Y = -torsion K X Y) ∧
      (∀ X Y, K.br X Y = 0 → K.nabla X Y = 0 → K.nabla Y X = 0 → torsion K X Y = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    show K.nabla X Y - K.nabla Y X - K.br X Y = -(K.nabla Y X - K.nabla X Y - K.br Y X)
    rw [K.br_antisymm X Y]
    abel
  · intro f X Y
    show K.nabla (f • X) Y - K.nabla Y (f • X) - K.br (f • X) Y
      = f • (K.nabla X Y - K.nabla Y X - K.br X Y)
    rw [K.nabla_smul_left, K.nabla_smul_right, K.br_antisymm (f • X) Y, K.br_smul_right,
      K.br_antisymm Y X]
    first
      | module
      | (simp only [smul_sub, smul_neg, smul_add, neg_add_rev, neg_neg]; abel)
  · intro f X Y
    show K.nabla X (f • Y) - K.nabla (f • Y) X - K.br X (f • Y)
      = f • (K.nabla X Y - K.nabla Y X - K.br X Y)
    rw [K.nabla_smul_right, K.nabla_smul_left, K.br_smul_right]
    first
      | module
      | (simp only [smul_sub, smul_neg, smul_add, neg_add_rev, neg_neg]; abel)
  · intro X Y h1 h2
    show K.br X Y = -(K.nabla X Y - K.nabla Y X - K.br X Y)
    rw [h1, h2]
    abel
  · intro X Y h0 h1 h2
    show K.nabla X Y - K.nabla Y X - K.br X Y = 0
    rw [h0, h1, h2]
    abel

theorem t2 (n : ℕ) (Γ : Fin n → Fin n → Fin n → ℝ) :
      (∀ i j k, Γ i j k - Γ j i k = 0) ↔
      ∃ Q : Fin n → Fin n → Fin n → ℝ,
        (∀ i j k, Q i j k = Q j i k) ∧ ∀ i j k, Γ i j k - Q i j k = 0 := by
  constructor
  · intro h
    exact ⟨Γ, fun i j k => sub_eq_zero.mp (h i j k), fun i j k => sub_self _⟩
  · rintro ⟨Q, hs, hq⟩ i j k
    have h1 := hq i j k
    have h2 := hq j i k
    have h3 := hs i j k
    linarith

end OMA.S_mo_397360

theorem OMA.solution : type_of% @OMA.S_mo_397360.main := by
  refine ⟨?_, ?_⟩
  · intro A V _ _ _ K
    exact OMA.S_mo_397360.t1 A V K
  · intro n Γ
    exact OMA.S_mo_397360.t2 n Γ
