import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1

import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Turyn squaring removes the square orders with a smaller conference core. -/

open scoped Kronecker

namespace ButsonTuryn

/-- Turyn's squaring of a normalized conference core, as in Mathon (1978),
    equation (1.10), https://doi.org/10.4153/CJM-1978-029-1. -/
theorem squareCore {n : Type*} [Fintype n] [DecidableEq n] (V : Matrix n n ℤ)
    (hdiag : ∀ i, V i i = 0)
    (hsign : ∀ i j, i ≠ j → V i j = 1 ∨ V i j = -1)
    (htrans : V.transpose = V ∨ V.transpose = -V)
    (hrow : ∀ i, ∑ j, V i j = 0)
    (hgram : V * V.transpose = (Fintype.card n : ℤ) • 1 - Matrix.of (fun _ _ => 1)) :
    ∃ W : Matrix (n × n) (n × n) ℤ,
      (∀ i, W i i = 0) ∧
      (∀ i j, i ≠ j → W i j = 1 ∨ W i j = -1) ∧
      W.transpose = W ∧
      (∀ i, ∑ j, W i j = 0) ∧
      W * W.transpose =
        (Fintype.card (n × n) : ℤ) • 1 - Matrix.of (fun _ _ => 1) := by
  let J : Matrix n n ℤ := Matrix.of fun _ _ => 1
  let E : Matrix n n ℤ := 1
  let W := V ⊗ₖ V + E ⊗ₖ J - J ⊗ₖ E
  have j_apply (i j : n) : J i j = 1 := rfl
  have e_apply (i j : n) : E i j = if i = j then 1 else 0 := Matrix.one_apply
  have w_apply (i j k l : n) :
      W (i, k) (j, l) = V i j * V k l + (if i = j then 1 else 0) - (if k = l then 1 else 0) := by
    change V i j * V k l + E i j * J k l - J i j * E k l = _
    simp [e_apply, j_apply]
  have hcol : ∀ i, ∑ j, V j i = 0 := by
    intro i
    rcases htrans with h | h
    · have h' (j : n) : V j i = V i j := congr_fun (congr_fun h i) j
      simpa only [h'] using hrow i
    · have h' (j : n) : V j i = -V i j := congr_fun (congr_fun h i) j
      simp only [h', Finset.sum_neg_distrib, hrow, neg_zero]
  have vj : V * J = 0 := by ext i j; simp [Matrix.mul_apply, j_apply, hrow]
  have jvt : J * V.transpose = 0 := by
    ext i j; simp [Matrix.mul_apply, j_apply, hrow]
  have jj : J * J = (Fintype.card n : ℤ) • J := by
    ext i j; simp [Matrix.mul_apply, j_apply]
  have jt : J.transpose = J := by ext i j; simp [j_apply]
  have et : E.transpose = E := Matrix.transpose_one
  have wt : W.transpose = W := by
    ext ⟨i,k⟩ ⟨j,l⟩
    change W (j,l) (i,k) = W (i,k) (j,l)
    rw [w_apply, w_apply]
    simp only [eq_comm (a := j) (b := i), eq_comm (a := l) (b := k)]
    rcases htrans with h | h
    · have h' (a b : n) : V b a = V a b := congr_fun (congr_fun h a) b
      rw [h' i j, h' k l]
    · have h' (a b : n) : V b a = -V a b := congr_fun (congr_fun h a) b
      rw [h' i j, h' k l, neg_mul_neg]
  refine ⟨W, ?_, ?_, wt, ?_, ?_⟩
  · rintro ⟨i,k⟩
    simp [w_apply, hdiag]
  · rintro ⟨i,k⟩ ⟨j,l⟩ hn
    rw [w_apply]
    by_cases hij : i = j
    · have hkl : k ≠ l := fun e => hn (Prod.ext hij e)
      subst j
      simp [hdiag, hkl]
    · by_cases hkl : k = l
      · subst l
        simp [hdiag, hij]
      · simp only [hij, hkl, if_false, add_zero, sub_zero]
        rcases hsign i j hij with h | h <;> rcases hsign k l hkl with h' | h' <;>
          norm_num [h, h']
  · rintro ⟨i,k⟩
    rw [Fintype.sum_prod_type]
    simp only [w_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hrow, mul_zero, zero_add]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_one, sub_self]
  · have gram : W * W.transpose =
        ((Fintype.card n : ℤ) • E - J) ⊗ₖ ((Fintype.card n : ℤ) • E - J) +
          E ⊗ₖ ((Fintype.card n : ℤ) • J) + ((Fintype.card n : ℤ) • J) ⊗ₖ E -
          J ⊗ₖ J - J ⊗ₖ J := by
      change (V ⊗ₖ V + E ⊗ₖ J - J ⊗ₖ E) *
        (V ⊗ₖ V + E ⊗ₖ J - J ⊗ₖ E).transpose = _
      simp only [Matrix.transpose_sub, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, jt, et]
      have gramV : V * V.transpose = (Fintype.card n : ℤ) • E - J := hgram
      simp only [sub_mul, add_mul, mul_sub, mul_add, ← Matrix.mul_kronecker_mul,
        gramV, vj, jvt, show E = 1 from rfl, Matrix.one_mul, Matrix.mul_one,
        jj, Matrix.zero_kronecker, Matrix.kronecker_zero]
      abel
    rw [gram]
    ext ⟨i,k⟩ ⟨j,l⟩
    change (((Fintype.card n : ℤ) * E i j - J i j) *
         ((Fintype.card n : ℤ) * E k l - J k l) +
       E i j * ((Fintype.card n : ℤ) * J k l) + ((Fintype.card n : ℤ) * J i j) * E k l -
       J i j * J k l - J i j * J k l) =
        (Fintype.card (n × n) : ℤ) * (1 : Matrix (n × n) (n × n) ℤ) (i,k) (j,l) - 1
    rw [Fintype.card_prod, Nat.cast_mul, Matrix.one_apply]
    by_cases hi : i = j <;> by_cases hk : k = l <;>
      simp [e_apply, j_apply, hi, hk, Prod.mk.injEq]; ring

end ButsonTuryn

namespace ButsonTuryn

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
/-- The order-36 skew conference matrix from Goethals–Seidel (1970), Theorem 2,
    https://doi.org/10.1017/S144678870000673X, dephased at its first row. -/
theorem core35 : ∃ V : Matrix (Fin 35) (Fin 35) ℤ,
    (∀ i, V i i = 0) ∧
    (∀ i j, i ≠ j → V i j = 1 ∨ V i j = -1) ∧
    V.transpose = -V ∧ (∀ i, ∑ j, V i j = 0) ∧
    V * V.transpose = (35 : ℤ) • 1 - Matrix.of (fun _ _ => 1) := by
  let a : Fin 9 → ℤ := ![0, 1, 1, -1, 1, -1, 1, -1, -1]
  let b : Fin 9 → ℤ := ![1, -1, 1, 1, -1, -1, 1, 1, -1]
  let c : Fin 9 → ℤ := ![-1, -1, 1, 1, 1, 1, 1, 1, -1]
  let d : Fin 9 → ℤ := ![1, 1, 1, -1, 1, 1, -1, 1, 1]
  let raw (i j : Fin 36) : ℤ :=
    let x : Fin 9 := Fin.ofNat 9 i.val
    let y : Fin 9 := Fin.ofNat 9 j.val
    let v := a (y - x)
    let r := -(x+y)
    let rows : Fin 4 → Fin 4 → ℤ :=
      ![![v, b r, c r, d r], ![-b r, v, -d r, c r],
        ![-c r, d r, v, -b r], ![-d r, -c r, b r, v]]
    rows (Fin.ofNat 4 (i.val / 9)) (Fin.ofNat 4 (j.val / 9))
  let V : Matrix (Fin 35) (Fin 35) ℤ := Matrix.of fun i j =>
    raw 0 i.succ * raw i.succ j.succ * raw 0 j.succ
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (by decide : ∀ i, V i i = 0) i
  · intro i j h
    have signs : ∀ i j : Fin 35, V i j ^ 2 = (if i = j then 0 else 1) := by decide
    exact sq_eq_one_iff.mp (by simpa only [h, if_false] using signs i j)
  · ext i j
    exact (by decide : ∀ i j, V j i = -V i j) i j
  · exact (by decide : ∀ i, ∑ j, V i j = 0)
  · ext i j
    have gram : ∀ i j, (∑ k, V i k * V j k) = (if i = j then 35 else 0) - 1 := by
      decide
    change (∑ k, V i k * V j k) =
      (35 : ℤ) • ((1 : Matrix (Fin 35) (Fin 35) ℤ) i j) - 1
    by_cases h : i = j <;>
      simpa [Matrix.one_apply, zsmul_eq_mul, h]
        using gram i j

end ButsonTuryn

namespace ButsonTuryn

open ButsonHadamardMatrix

/-- Border a symmetric core by ones and add the imaginary unit on the diagonal. -/
theorem complete {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℤ)
    (hdiag : ∀ i, B i i = 0)
    (hsign : ∀ i j, i ≠ j → B i j = 1 ∨ B i j = -1)
    (hsym : B.transpose = B)
    (hrow : ∀ i, ∑ j, B i j = 0)
    (hgram : B * B.transpose = (Fintype.card n : ℤ) • 1 - Matrix.of (fun _ _ => 1)) :
    ∃ M, IsButsonHadamard (n := Fintype.card n + 1) 4 M := by
  classical
  let X : Matrix (Option n) (Option n) ℂ := fun i j =>
    match i, j with
    | none, none => 0
    | some a, some b => (B a b : ℂ)
    | _, _ => 1
  have sym (i j : n) : B j i = B i j := congr_fun (congr_fun hsym i) j
  have hxstar : X.conjTranspose = X := by
    ext i j
    change star (X j i) = X i j
    cases i <;> cases j <;> simp [X, sym]
  have hrows (i : n) : ∑ j, (B i j : ℂ) = 0 := by exact_mod_cast hrow i
  have dots (i j : n) : ∑ k, (B i k : ℂ) * (B j k : ℂ) =
      (if i = j then (Fintype.card n : ℂ) else 0) - 1 := by
    have g := congr_fun (congr_fun hgram i) j
    change (∑ k, B i k * B j k) =
      (Fintype.card n : ℤ) • ((1 : Matrix n n ℤ) i j) - 1 at g
    simp only [Matrix.one_apply, zsmul_eq_mul] at g
    by_cases h : i = j
    · simp only [h, if_true, mul_one] at g ⊢
      exact_mod_cast g
    · simp only [h, if_false, mul_zero] at g ⊢
      exact_mod_cast g
  have xgram : X * X = (Fintype.card n : ℂ) • 1 := by
    ext i j
    change (∑ k, X i k * X k j) = (Fintype.card n : ℂ) *
      (1 : Matrix (Option n) (Option n) ℂ) i j
    rw [Fintype.sum_option, Matrix.one_apply]
    cases i with
    | none =>
      cases j with
      | none => simp [X]
      | some b => simp [X, sym b, hrows]
    | some a =>
      cases j with
      | none => simp [X, hrows]
      | some b =>
        simp only [X, mul_one, sym b, Option.some.injEq]
        rw [dots a b]
        by_cases h : a = b <;> simp [h]
  let A := X + Complex.I • (1 : Matrix (Option n) (Option n) ℂ)
  have astar : A.conjTranspose = X - Complex.I • 1 := by
    simp [A, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hxstar,
      sub_eq_add_neg]
  have agram : A * A.conjTranspose = ((Fintype.card n : ℂ) + 1) • 1 := by
    rw [astar]
    change (X + Complex.I • (1 : Matrix (Option n) (Option n) ℂ)) * (X - Complex.I • 1) = _
    simp only [add_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, xgram, smul_smul, Complex.I_mul_I, neg_one_smul, add_smul, one_smul]
    abel
  have adiag (i : Option n) : X i i = 0 := by cases i <;> simp [X, hdiag]
  have aroot (i j : Option n) : A i j ^ 4 = 1 := by
    by_cases h : i = j
    · subst j
      simp [A, Matrix.smul_apply, adiag]
    · have off : X i j = 1 ∨ X i j = -1 := by
        cases i with
        | none => cases j <;> simp_all [X]
        | some a =>
          cases j with
          | none => simp [X]
          | some b =>
            rcases hsign a b (fun e => h (congrArg some e)) with ha | ha
            · left; simp [X, ha]
            · right; simp [X, ha]
      rcases off with h' | h' <;> norm_num [A, Matrix.smul_apply, Matrix.one_apply, h, h']
  let e : Fin (Fintype.card n+1) ≃ Option n :=
    (Fintype.equivFinOfCardEq (α := Option n) (by simp)).symm
  let M : Matrix (Fin (Fintype.card n+1)) (Fin (Fintype.card n+1)) ℂ := fun i j => A (e i) (e j)
  refine ⟨M, by decide, fun i j => aroot (e i) (e j), ?_⟩
  ext i j
  change (∑ k, A (e i) (e k) * star (A (e j) (e k))) = _
  rw [Equiv.sum_comp e (fun k => A (e i) k * star (A (e j) k))]
  have g := congr_fun (congr_fun agram (e i)) (e j)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, Nat.cast_add] using g

end ButsonTuryn
namespace ButsonTuryn

open ButsonHadamardMatrix

private theorem corePowers (k : ℕ) :
    ∃ V : Matrix (Fin (35 ^ (2 ^ k))) (Fin (35 ^ (2 ^ k))) ℤ,
      (∀ i, V i i = 0) ∧
      (∀ i j, i ≠ j → V i j = 1 ∨ V i j = -1) ∧
      (V.transpose = V ∨ V.transpose = -V) ∧
      (∀ i, ∑ j, V i j = 0) ∧
      V * V.transpose = (↑(35 ^ (2 ^ k) : ℕ) : ℤ) • 1 - Matrix.of (fun _ _ => 1) := by
  induction k with
  | zero =>
    obtain ⟨V, hd, hs, ht, hr, hg⟩ := core35
    exact ⟨V, hd, hs, Or.inr ht, hr, hg⟩
  | succ k ih =>
    obtain ⟨V, hd, hs, ht, hr, hg⟩ := ih
    let q := 35 ^ (2 ^ k)
    have he : 35 ^ (2 ^ (k + 1)) = q * q := by rw [pow_succ 2 k, pow_mul, pow_two]
    rw [he]
    obtain ⟨W, wd, ws, wt, wr, wg⟩ := squareCore V hd hs ht hr (by simpa using hg)
    let e : Fin (q * q) ≃ Fin q × Fin q := finProdFinEquiv.symm
    let Z := W.submatrix e e
    refine ⟨Z, fun i => wd (e i), fun i j h => ws (e i) (e j) (fun h' => h (e.injective h')),
      Or.inl ?_, ?_, ?_⟩
    · change (W.submatrix e e).transpose = W.submatrix e e
      rw [Matrix.transpose_submatrix, wt]
    · intro i
      exact (e.sum_comp (fun j => W (e i) j)).trans (wr (e i))
    · change W.submatrix e e * (W.submatrix e e).transpose = _
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, wg,
        Matrix.submatrix_sub, Matrix.submatrix_smul]
      have hOne : (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℤ).submatrix e e = 1 :=
        Matrix.submatrix_one_equiv e
      change (Fintype.card (Fin q × Fin q) : ℤ) •
        ((1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℤ).submatrix e e) -
          Matrix.of (fun _ _ => 1) = _
      rw [hOne, Fintype.card_prod, Fintype.card_fin]

/-- Repeated Turyn squaring of the order-36 seed gives these fourth-root matrices. -/
theorem orders (k : ℕ) : ∃ M, IsButsonHadamard (n := 35 ^ (2 ^ (k+1)) + 1) 4 M := by
  obtain ⟨V, hd, hs, ht, hr, hg⟩ := corePowers k
  obtain ⟨W, wd, ws, wt, wr, wg⟩ := squareCore V hd hs ht hr (by simpa using hg)
  have he : 35 ^ (2 ^ (k + 1)) = Fintype.card (Fin (35 ^ (2 ^ k)) × Fin (35 ^ (2 ^ k))) := by
    rw [pow_succ 2 k, pow_mul, pow_two, Fintype.card_prod, Fintype.card_fin]
  rw [he]
  exact complete W wd ws wt wr wg

/-- First application, already beyond the finite part of the parent reduction. -/
theorem order1226 : ∃ M, IsButsonHadamard (n := 1226) 4 M := orders 0

end ButsonTuryn
namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1

open ButsonHadamardMatrix

/-- Square cores for which neither type of smaller conference core is available. -/
def H1 : Prop :=
  ∀ m q : ℕ, 221 < m → Odd m → 2 * m = q * q + 1 →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = p ^ k + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    (¬ ∃ V : Matrix (Fin q) (Fin q) ℤ,
      (∀ i, V i i = 0) ∧ (∀ i j, i ≠ j → V i j = 1 ∨ V i j = -1) ∧
      (V.transpose = V ∨ V.transpose = -V) ∧ (∀ i, ∑ j, V i j = 0) ∧
      V * V.transpose = (q : ℤ) • 1 - Matrix.of (fun _ _ => 1)) →
    let phase (k : ZMod 4) : ℂ := ![1, Complex.I, -1, -Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M

/-- Residual orders for which the order less one is nonsquare. -/
def H2 : Prop :=
  ∀ m : ℕ, 221 < m → Odd m → (¬ ∃ q : ℕ, 2 * m = q * q + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = p ^ k + 1) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    let phase (k : ZMod 4) : ℂ := ![1, Complex.I, -1, -Complex.I] k
    (¬ ∃ u v : Fin m → ZMod 4, ∀ i k : Fin m, i ≠ k →
      (∑ j : Fin m, (phase (u (j+i)) * star (phase (u (j+k))) +
        phase (v (j+i)) * star (phase (v (j+k))))) = 0) →
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1.H4 := by
  classical
  intro squareRest nonsquareRest m hm odd noDirect noHalf phase noPair
  by_cases hq : ∃ q : ℕ, 2 * m = q * q + 1
  · obtain ⟨q, hq⟩ := hq
    by_cases seed : ∃ V : Matrix (Fin q) (Fin q) ℤ,
        (∀ i, V i i = 0) ∧ (∀ i j, i ≠ j → V i j = 1 ∨ V i j = -1) ∧
        (V.transpose = V ∨ V.transpose = -V) ∧ (∀ i, ∑ j, V i j = 0) ∧
        V * V.transpose = (q : ℤ) • 1 - Matrix.of (fun _ _ => 1)
    · obtain ⟨V, hd, hs, ht, hr, hg⟩ := seed
      obtain ⟨W, wd, ws, wt, wr, wg⟩ := ButsonTuryn.squareCore V hd hs ht hr (by simpa using hg)
      have hCard : Fintype.card (Fin q × Fin q) = q * q := by simp
      rw [hq, ← hCard]
      exact ButsonTuryn.complete W wd ws wt wr wg
    · exact squareRest m q hm odd hq noDirect noHalf seed noPair
  · exact nonsquareRest m hm odd hq noDirect noHalf noPair

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R1_H2_R1_H4_R1
