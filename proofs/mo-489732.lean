import OMAStatements.S_mo_489732
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_489732.main := by
  intro p q T
  let build : ((n : ℕ) → Fin (OMA.S_mo_489732.digitCount p q n)) → (n : ℕ) → T.Level n :=
    fun d n => Nat.rec (motive := fun n => T.Level n) T.root
      (fun k x => (T.child k x (d k)).1) n
  have hb0 : ∀ d, build d 0 = T.root := fun d => rfl
  have hbs : ∀ d k, build d (k + 1) = (T.child k (build d k) (d k)).1 := fun d k => rfl
  let e : OMA.S_mo_489732.Ray T ≃ ((n : ℕ) → Fin (OMA.S_mo_489732.digitCount p q n)) :=
    { toFun := fun a n => (T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩
      invFun := fun d => ⟨build d, hb0 d, fun k => (T.child k (build d k) (d k)).2⟩
      left_inv := fun a => by
        have key : ∀ n, build (fun n => (T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩) n
            = a.1 n := by
          intro n
          induction n with
          | zero => exact a.2.1.symm
          | succ k ih =>
            rw [hbs, ih]
            simp
        exact Subtype.ext (funext key)
      right_inv := fun d => by
        funext n
        rw [Equiv.symm_apply_eq] }
  refine ⟨e, fun a n => ?_⟩
  show (T.child n (a.1 n) ((T.child n (a.1 n)).symm ⟨a.1 (n + 1), a.2.2 n⟩)).1 = a.1 (n + 1)
  rw [Equiv.apply_symm_apply]
