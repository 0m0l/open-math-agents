import OMAStatements.S_mo_452110
import Mathlib

open Matrix MvPolynomial

private noncomputable def G (K : Type*) [Field K] (m n : ℕ) : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K) := fun i j => X (i,j)

private lemma minor_ne {K : Type*} [Field K] {m n k : ℕ} (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n) :
    ((G K m n).submatrix r c).det ≠ 0 := by
  classical
  let f : Fin m × Fin n → K := fun p => if ∃ i, p = (r i,c i) then 1 else 0
  intro h
  have e := congrArg (eval f) h
  rw [RingHom.map_det] at e
  have he : (eval f).mapMatrix ((G K m n).submatrix r c) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [G,f, RingHom.mapMatrix_apply, Matrix.submatrix, Matrix.one_apply]
    · simp [G,f, RingHom.mapMatrix_apply, Matrix.submatrix, Matrix.one_apply, hij, r.injective.eq_iff, c.injective.eq_iff]
      grind
  simp [he] at e

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  classical
  intro K _ _ m n
  let I := (k : Fin (m+1)) × (Fin k.val ↪ Fin m) × (Fin k.val ↪ Fin n)
  let P : I → MvPolynomial (Fin m × Fin n) K := fun t => ((G K m n).submatrix t.2.1 t.2.2).det
  have hn : (∏ t, P t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => minor_ne _ _
  have ex : ∃ f, eval f (∏ t, P t) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext (by simpa using h))
  obtain ⟨f,hf⟩ := ex
  refine ⟨fun i j => f (i,j), ?_⟩
  intro k r c
  have hk : k ≤ m := by simpa using Fintype.card_le_of_injective r r.injective
  let t : I := ⟨⟨k,by omega⟩,r,c⟩
  rw [map_prod] at hf
  have h := Finset.prod_ne_zero_iff.mp hf t (Finset.mem_univ _)
  simpa [P,t,G,RingHom.map_det,RingHom.mapMatrix_apply,Matrix.submatrix,Matrix.map] using h
