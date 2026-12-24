import OMAStatements.S_mo_221562
import Mathlib

namespace OMA.W237.S221562

open OMA.S_mo_221562

theorem bij_of (k d : ℕ) (hd : 0 < d) (c : CoverPartition k d) (i : Fin k) :
    Function.Bijective (fun j : Fin d => c.1 (i, j)) := by
  have hs : Function.Surjective (fun j : Fin d => c.1 (i, j)) := by
    intro a
    obtain ⟨y, hy1, hy2⟩ := c.2.1 (i, ⟨0, hd⟩) a
    refine ⟨y.2, ?_⟩
    simp only at hy1
    subst hy1
    simpa using hy2
  exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩

def fiberEquiv (k d : ℕ) (σ : Fin k → Equiv.Perm (Fin d)) (a : Fin d) :
    { y : Vertex k d // σ y.1 y.2 = a } ≃ Fin k where
  toFun y := y.1.1
  invFun i := ⟨(i, (σ i).symm a), by simp⟩
  left_inv y := by
    obtain ⟨⟨i, j⟩, h⟩ := y
    simp only at h
    subst h
    simp
  right_inv i := rfl

noncomputable def equivPerm (k d : ℕ) (hd : 0 < d) :
    CoverPartition k d ≃ (Fin k → Equiv.Perm (Fin d)) where
  toFun c i := Equiv.ofBijective _ (bij_of k d hd c i)
  invFun σ := ⟨fun y => σ y.1 y.2, fun x a => ⟨(x.1, (σ x.1).symm a), rfl, by simp⟩,
    fun a => by rw [Nat.card_congr (fiberEquiv k d σ a), Nat.card_eq_fintype_card,
      Fintype.card_fin]⟩
  left_inv c := by
    apply Subtype.ext
    funext y
    rfl
  right_inv σ := by
    funext i
    ext j
    rfl

end OMA.W237.S221562

theorem OMA.solution : type_of% @OMA.S_mo_221562.main := by
  intro k d hd
  rw [Nat.card_congr (OMA.W237.S221562.equivPerm k d hd)]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]
