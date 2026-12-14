import OMAStatements.S_mo_281364

open OMA.S_mo_281364

private lemma mo281364_survive_diag {n : ℕ} (t : ℕ) (a : Cell n) :
    survive t a a = 0 := by
  cases t <;> simp [survive]

private lemma mo281364_sum {n : ℕ} (t : ℕ) (s : Live n) :
    (Q n).mulVec (fun b => survive t b.val.1 b.val.2) s =
      ∑ d : Bool × Bool, ∑ e : Bool × Bool,
        survive t (move s.val.1 d) (move s.val.2 e) / 16 := by
  classical
  unfold Matrix.mulVec dotProduct Q P
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases h : move s.val.1 d ≠ move s.val.2 e
  · let z : Live n := ⟨(move s.val.1 d, move s.val.2 e), h⟩
    rw [Finset.sum_eq_single z]
    · change ((if move s.val.1 d = move s.val.1 d then (1 : ℚ) / 4 else 0) *
        (if move s.val.2 e = move s.val.2 e then (1 : ℚ) / 4 else 0)) *
          survive t (move s.val.1 d) (move s.val.2 e) = _
      simp <;> ring
    · intro b hb hbz
      by_cases hx : move s.val.1 d = b.val.1
      · have hy : move s.val.2 e ≠ b.val.2 := by
          intro hy
          exact hbz (Subtype.ext (Prod.ext hx.symm hy.symm))
        simp [hy]
      · simp [hx]
    · simp
  · have hm : move s.val.1 d = move s.val.2 e := not_ne_iff.mp h
    have hz : survive t (move s.val.1 d) (move s.val.2 e) = 0 := by
      rw [hm, mo281364_survive_diag]
    rw [hz, zero_div]
    apply Finset.sum_eq_zero
    intro b hb
    by_cases hx : move s.val.1 d = b.val.1
    · have hy : move s.val.2 e ≠ b.val.2 := by
        intro hy
        exact b.property (hx.symm.trans (hm.trans hy))
      simp [hy]
    · simp [hx]

theorem OMA.solution : type_of% @OMA.S_mo_281364.main := by
  intro n t
  induction t with
  | zero =>
      intro s
      simp [survive, s.property]
  | succ t ih =>
      intro s
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have hv : (Q n ^ t).mulVec (fun _ => 1) =
          fun b : Live n => survive t b.val.1 b.val.2 :=
        funext fun b => (ih b).symm
      rw [hv]
      rw [mo281364_sum]
      simp [survive, s.property]
