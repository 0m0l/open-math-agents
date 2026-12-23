import OMAStatements.S_mo_81741
import Mathlib

open scoped BigOperators Matrix
open OMA.S_mo_81741

theorem OMA.entry {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    (p.permMatrix ℂ * B * (p.permMatrix ℂ)ᵀ) i j = B (p i) (p j) := by
  simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  simp only [Equiv.symm_apply_eq]
  simp

theorem OMA.key {n : ℕ} (T B : Matrix (Fin n) (Fin n) ℂ) (p : Equiv.Perm (Fin n)) :
    loss T B p = (∑ i, ∑ j, Complex.normSq (T i j)) + (∑ i, ∑ j, Complex.normSq (B i j))
      - 2 * score T B p := by
  have h1 : (∑ i, ∑ j, Complex.normSq (B (p i) (p j))) = ∑ i, ∑ j, Complex.normSq (B i j) := by
    rw [Equiv.sum_comp p (fun i => ∑ j, Complex.normSq (B i (p j)))]
    exact Finset.sum_congr rfl (fun i _ => Equiv.sum_comp p (fun j => Complex.normSq (B i j)))
  rw [← h1]
  unfold loss score
  simp only [Complex.normSq_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Complex.star_def]

theorem OMA.solution : type_of% @OMA.S_mo_81741.main := by
  intro n Q B _ _ T
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp only [OMA.entry]
    rfl
  · intro p q
    rw [OMA.key T B p, OMA.key T B q]
    constructor <;> intro h <;> linarith
  · obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (loss T B) Finset.univ_nonempty
    exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩
