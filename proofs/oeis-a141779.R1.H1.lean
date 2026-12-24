import OMAReductions.R_oeis_a141779_R1

-- Credit: @Deldor14
-- The determinant expression also appears in OEIS A120292.
open Matrix OMA.S_oeis_a141779

private lemma reducedNum (x d : ℕ) (hd : d ≠ 0) :
    ((x : ℚ) / d).num.natAbs = x / x.gcd d := by
  have eq : (x : ℚ) / d = Rat.divInt x d := by simp [Rat.divInt_eq_div]
  rw [eq, Rat.num_divInt, Int.sign_natCast_of_ne_zero hd, one_mul,
    Int.gcd_natCast_natCast, Nat.gcd_comm d x, ← Int.natCast_ediv, Int.natAbs_natCast]

theorem OMA.solution : OMA.R_oeis_a141779_R1.H1 := by
  intro n hn
  let a : Fin n → ℕ := fun i => 1 + Nat.nth Nat.Prime i.val
  let P := ∏ i, a i
  let X := (∑ i, a i) - 1
  have ha (i : Fin n) : 0 < a i := by unfold a; omega
  have hp : 0 < P := Finset.prod_pos fun i _ => ha i
  have hs : 1 ≤ ∑ i, a i :=
    Finset.sum_pos (fun i _ => ha i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let u : Fin n → ℚ := fun i => -(a i : ℚ)
  let v : Fin n → ℚ := fun _ => 1
  -- Clearing the row denominators leaves the identity plus a rank-one matrix.
  have mat : -(diagonal (fun i => (a i : ℚ)) * M n) =
      1 + replicateCol Unit u * replicateRow Unit v := by
    ext i j
    rw [Matrix.neg_apply, diagonal_mul, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    by_cases h : i = j
    · subst j
      simp [M, a, u, v]
      <;> field_simp <;> ring
    · simp [M, h, u, v]
  have detEq : (-1 : ℚ)^n * ((P : ℚ) * (M n).det) = -(X : ℚ) := by
    have e := congrArg Matrix.det mat
    rw [det_neg, Fintype.card_fin, det_mul, det_diagonal,
      det_one_add_replicateCol_mul_replicateRow] at e
    unfold X P
    rw [Nat.cast_prod, Nat.cast_sub hs, Nat.cast_sum, Nat.cast_one, e]
    simp only [dotProduct, u, v, one_mul, Finset.sum_neg_distrib]
    ring
  change (M n).det.num.natAbs = X / X.gcd P
  have hP : (P : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, one_mul] at detEq
    have hdet : (M n).det = -((X : ℚ) / P) := by
      rw [← neg_div, eq_div_iff hP, mul_comm, detEq]
    rw [hdet]
    simpa using reducedNum X P hp.ne'
  · rw [h.neg_one_pow, neg_one_mul, neg_inj] at detEq
    have hdet : (M n).det = (X : ℚ) / P := (eq_div_iff hP).mpr ((mul_comm _ _).trans detEq)
    rw [hdet, reducedNum X P hp.ne']
