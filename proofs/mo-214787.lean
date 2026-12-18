import OMAStatements.S_mo_214787
import Mathlib
open OMA.S_mo_214787 Matrix
private def sgn {m : ℕ} (i t : Fin m) : ℝ := if t = i then -1 else 1
private noncomputable def p {m : ℕ} (a b c : Fin m) (x : V m) (i j : Fin m) : ℝ :=
  if i = a ∧ j = b then x c else if i = b ∧ j = c then x a else if i = c ∧ j = a then x b else if i = b ∧ j = a then -x c else if i = c ∧ j = b then -x a else if i = a ∧ j = c then -x b else 0
private theorem derivCoord {m : ℕ} (x : V m) (i l : Fin m) : fderiv ℝ (fun y : V m => y i) x (Pi.single l 1) = (if i = l then 1 else 0) := by
  rw [(hasFDerivAt_apply i x).fderiv]; simp [Pi.single_apply, eq_comm]
private theorem cases3 {m : ℕ} (i a b c : Fin m) : i = a ∨ i = b ∨ i = c ∨ (i ≠ a ∧ i ≠ b ∧ i ≠ c) := by tauto
set_option maxHeartbeats 4000000 in
private theorem jp {m : ℕ} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : V m) (i j k : Fin m) : ∑ l, (term (p a b c) x i j k l + term (p a b c) x j k i l + term (p a b c) x k i j l) = 0 := by
  classical
  have evalTerm (u v w : Fin m) : ∑ l, term (p a b c) x u v w l = (if v = a ∧ w = b then p a b c x u c else if v = b ∧ w = c then p a b c x u a else if v = c ∧ w = a then p a b c x u b else if v = b ∧ w = a then -p a b c x u c else if v = c ∧ w = b then -p a b c x u a else if v = a ∧ w = c then -p a b c x u b else 0) := by
    unfold term
    generalize hF : (fun l => p a b c x u l) = F
    simp_all
    rcases cases3 v a b c with hv|hv|hv|⟨hv,hv',hv''⟩ <;> rcases cases3 w a b c with hw|hw|hw|⟨hw,hw',hw''⟩ <;> simp [p, *, Ne.symm hab, Ne.symm hac, Ne.symm hbc, fderiv_fun_neg, derivCoord, mul_ite] <;> subst F <;> rfl
  simp only [Finset.sum_add_distrib, evalTerm]
  rcases cases3 i a b c with hi|hi|hi|⟨hi,hi',hi''⟩ <;> rcases cases3 j a b c with hj|hj|hj|⟨hj,hj',hj''⟩ <;> rcases cases3 k a b c with hk|hk|hk|⟨hk,hk',hk''⟩ <;> simp [p, *, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_214787.main := by
  classical
  intro n hn
  constructor
  · let a : Fin (2*n+1) := ⟨0, by omega⟩
    let b : Fin (2*n+1) := ⟨1, by omega⟩
    let c : Fin (2*n+1) := ⟨2, by omega⟩
    have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b,c] at this
    have hac : a ≠ c := by intro h; have := congrArg Fin.val h; simp [a,b,c] at this
    have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; simp [a,b,c] at this
    refine ⟨p a b c, ?_, ?_, ?_, jp a b c hab hac hbc, Pi.single c 1, ?_, ?_⟩
    · intro i j; unfold p; split_ifs <;> fun_prop
    · intro x i j
      rcases cases3 i a b c with hi|hi|hi|⟨hi,hi',hi''⟩ <;> rcases cases3 j a b c with hj|hj|hj|⟨hj,hj',hj''⟩ <;> simp [p, *, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    · intro x i
      rcases cases3 i a b c with hi|hi|hi|⟨hi,hi',hi''⟩ <;> simp [p, *, Ne.symm hab, Ne.symm hac, Ne.symm hbc, ite_mul, Finset.sum_ite, Finset.filter_eq', mul_comm]
    · simp [Pi.single_apply, apply_ite (fun z : ℝ => z^2)]
    · intro h; have := congrFun (congrFun h a) b; simp [p,hab,hac,hbc] at this
  · intro B hs hf
    ext i j
    by_cases hij : i = j
    · subst j; have := hs i i; simp; linarith
    · obtain ⟨k,hk⟩ : ∃ k : Fin (2*n), k ∉ ({i,j} : Finset _) := by
        by_contra! h
        have he : ({i,j} : Finset _) = Finset.univ := Finset.eq_univ_of_forall h
        have hh := Finset.card_insert_le i ({j} : Finset _)
        rw [he] at hh; simp at hh; omega
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
      let d := fun t => sgn i t * sgn k t
      have tr : (diagonal d).transpose = diagonal d := by ext r s; simp [transpose_apply, diagonal_apply, eq_comm]; split_ifs <;> simp_all
      have hd : diagonal d * (diagonal d).transpose = 1 := by
        rw [tr, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext t; dsimp [d,sgn]; split_ifs <;> norm_num
      have hdet : (diagonal d).det = 1 := by rw [det_diagonal]; dsimp only [d]; rw [Finset.prod_mul_distrib]; simp [sgn, Finset.prod_ite_eq']
      have h := congrFun (congrFun (hf _ hd hdet) i) j
      change ((diagonal d * B) * (diagonal d).transpose) i j = B i j at h
      rw [tr, mul_diagonal, diagonal_mul] at h
      simp [d,sgn,hij,Ne.symm hij,hk.1,hk.2,Ne.symm hk.1,Ne.symm hk.2] at h
      simpa using (show B i j = 0 by linarith)
