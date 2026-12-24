import OMAStatements.S_mo_137857
import Mathlib

namespace OMA_H_C

open MvPolynomial OMA.S_mo_137857.Lines137857

theorem vanish {k K I : Type} [Field k] [Infinite k] [Field K]
    (m : k →+* K) (p : MvPolynomial I K) (w : I → K)
    (h : ∀ t : k, t ≠ 0 → eval (fun i => m t * w i) p = 0) (z : K) :
    eval (fun i => z * w i) p = 0 := by
  let F := eval₂Hom Polynomial.C (fun i => Polynomial.X * Polynomial.C (w i))
  have E (x : K) : (Polynomial.evalRingHom x).comp F = eval (fun i => x * w i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [F, eval, eval₂Hom_C]
    · intro i
      simp [F, eval, eval₂Hom_X']
      exact mul_comm _ _
  have A (x : K) : (F p).eval x = eval (fun i => x * w i) p :=
    DFunLike.congr_fun (E x) p
  have Z : F p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton 0).infinite_compl
    exact (hi.image m.injective.injOn).mono (by
      rintro x ⟨t, ht, rfl⟩
      exact (A (m t)).trans (h t (by simpa using ht)))
  rw [← A, Z, Polynomial.eval_zero]

theorem minor_form {R : Type} [CommRing R] (u v : Fin 3 → R)
    (hu : u 0 = 0) (hv : v 0 = 0) (ij : Fin 3 × Fin 3) :
    minors u v ij = minors u v (1, 2) *
      (if ij = (1, 2) then 1 else if ij = (2, 1) then -1 else 0) := by
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [minors, hu, hv] <;> ring

end OMA_H_C

open MvPolynomial OMA.S_mo_137857.Lines137857

theorem OMA.solution : type_of% @OMA.S_mo_137857.main := by
  intro k _ _
  classical
  refine ⟨2, le_rfl, X 0, ⟨X_ne_zero _, isHomogeneous_X k _, ?_⟩, ?_⟩
  · intro x hx hf
    exact ⟨0, by simp [pderiv_X_self]⟩
  · intro p hp u v huv hv
    let m := algebraMap k (AlgebraicClosure k)
    have hu0 : u 0 = 0 := by simpa [eval₂Hom_X'] using hv 1 0
    have hv0 : v 0 = 0 := by simpa [eval₂Hom_X'] using hv 0 1
    let w : Fin 3 × Fin 3 → AlgebraicClosure k := fun ij =>
      if ij = (1, 2) then 1 else if ij = (2, 1) then -1 else 0
    have H (t : k) (ht : t ≠ 0) : eval (fun i => m t * w i) p = 0 := by
      let a : Fin 3 → k := ![0, t, 0]
      let b : Fin 3 → k := ![0, 0, 1]
      have hab : minors a b (1, 2) = t := by simp [minors, a, b]
      have hn : minors a b ≠ 0 := by
        intro e
        apply ht
        rw [← hab, e]
        rfl
      have hx : onX (X (0 : Fin 3)) (m ∘ a) (m ∘ b) := by
        intro c d
        simp [eval₂Hom_X', a, b, m]
      have he : m ∘ minors a b = fun i => m t * w i := by
        funext i
        change m (minors a b i) = _
        rw [OMA_H_C.minor_form a b (by simp [a]) (by simp [b]), hab, map_mul]
        dsimp only [w]
        split_ifs <;> simp
      rw [← he]
      exact hp a b hn hx
    have he : minors u v = fun i => minors u v (1, 2) * w i :=
      _root_.funext (OMA_H_C.minor_form u v hu0 hv0)
    rw [he]
    exact OMA_H_C.vanish m p w H (minors u v (1, 2))
