import OMAReductions.R_OeisA24356_conjecture_R1

/-!
The leading two-by-two block of the prime Hankel matrix has determinant one.
Its integral Schur complement is symmetric and entrywise even. Dividing it
by two gives a smaller matrix whose determinant modulo four can be checked
using the prime residues modulo eight. In particular it can certify orders
for which the first binary test vanishes. The residual hypotheses separate
binary corank at least two from the one-dimensional kernel case.
-/

namespace OMA.R_OeisA24356_conjecture_R1_H2_R2

open Matrix

private theorem prime_mod_two (k : ℕ) (hk : 0 < k) :
    (Nat.nth Nat.Prime k : ZMod 2) = 1 := by
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hp : Nat.Prime (Nat.nth Nat.Prime k) := Nat.nth_mem_of_infinite hi k
  have hl := (Nat.nth_lt_nth hi (k := 0) (n := k)).mpr hk
  rw [Nat.nth_prime_zero_eq_two] at hl
  obtain ⟨q, hq⟩ := hp.eq_two_or_odd'.resolve_left (by omega)
  rw [hq]
  have htwo : (2 : ZMod 2) = 0 := by decide
  simp [Nat.cast_add, Nat.cast_mul, htwo]

private theorem schur_normalized_det (m : ℕ) :
    let p (k : ℕ) : ℤ := Nat.nth Nat.Prime k
    OeisA24356.a (m + 2) = 2 ^ m *
      (Matrix.of fun (i j : Fin m) =>
        (p (i.val + j.val + 4) - 5 * p (i.val + 2) * p (j.val + 2) +
          3 * (p (i.val + 2) * p (j.val + 3) + p (i.val + 3) * p (j.val + 2)) -
          2 * p (i.val + 3) * p (j.val + 3)) / 2).det := by
  classical
  dsimp only
  let p (k : ℕ) : ℤ := Nat.nth Nat.Prime k
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 3, 5]
  let AI : Matrix (Fin 2) (Fin 2) ℤ := !![5, -3; -3, 2]
  let B : Matrix (Fin 2) (Fin m) ℤ := Matrix.of fun i j => p (i.val + j.val + 2)
  let C : Matrix (Fin m) (Fin 2) ℤ := Matrix.of fun i j => p (i.val + j.val + 2)
  let D : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => p (i.val + j.val + 4)
  let N : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    p (i.val + j.val + 4) - 5 * p (i.val + 2) * p (j.val + 2) +
      3 * (p (i.val + 2) * p (j.val + 3) + p (i.val + 3) * p (j.val + 2)) -
      2 * p (i.val + 3) * p (j.val + 3)
  let U : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ :=
    Matrix.fromBlocks 1 0 (-(C * AI)) 1
  let e : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
    (finSumFinEquiv : Fin 2 ⊕ Fin m ≃ Fin (2 + m)).trans (finCongr (Nat.add_comm 2 m))
  let H : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
    Matrix.of fun i j => p (i.val + j.val)
  have hH : H.submatrix e e = Matrix.fromBlocks A B C D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        norm_num [H, A, e, p, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
          Nat.nth_prime_two_eq_five, Matrix.submatrix_apply]
    · simp [H, B, e, Matrix.submatrix_apply, Nat.add_assoc]
    · simp [H, C, e, Matrix.submatrix_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [H, D, e, Matrix.submatrix_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hinv : AI * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [AI, A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have ha : A.det = 1 := by norm_num [A, Matrix.det_fin_two]
  have hu : U.det = 1 := by
    simp [U]
  have hprod : U * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks A B 0 (D - C * AI * B) := by
    simp [U, Matrix.fromBlocks_multiply, Matrix.mul_assoc, hinv, sub_eq_add_neg, add_comm]
  have hf : D - C * AI * B = N := by
    ext i j
    simp [D, C, AI, B, N, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hdet : OeisA24356.a (m + 2) = N.det := by
    change H.det = N.det
    rw [← Matrix.det_submatrix_equiv_self e H, hH, ← one_mul (Matrix.fromBlocks A B C D).det,
      ← hu, ← Matrix.det_mul, hprod, hf, Matrix.det_fromBlocks_zero₂₁, ha, one_mul]
  have heven (i j : Fin m) : (2 : ℤ) ∣ N i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (N i j) 2).mp
    change ((p (i.val + j.val + 4) - 5 * p (i.val + 2) * p (j.val + 2) +
      3 * (p (i.val + 2) * p (j.val + 3) + p (i.val + 3) * p (j.val + 2)) -
      2 * p (i.val + 3) * p (j.val + 3) : ℤ) : ZMod 2) = 0
    have h1 : (p (i.val + j.val + 4) : ZMod 2) = 1 := by
      simpa [p] using prime_mod_two (i.val + j.val + 4) (by omega)
    have h2 : (p (i.val + 2) : ZMod 2) = 1 := by
      simpa [p] using prime_mod_two (i.val + 2) (by omega)
    have h3 : (p (j.val + 2) : ZMod 2) = 1 := by
      simpa [p] using prime_mod_two (j.val + 2) (by omega)
    have h4 : (p (i.val + 3) : ZMod 2) = 1 := by
      simpa [p] using prime_mod_two (i.val + 3) (by omega)
    have h5 : (p (j.val + 3) : ZMod 2) = 1 := by
      simpa [p] using prime_mod_two (j.val + 3) (by omega)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, h1, h2, h3, h4, h5]
    decide
  rw [hdet]
  have hscale : N = (2 : ℤ) • Matrix.of (fun i j : Fin m => N i j / 2) := by
    ext i j
    change N i j = 2 * (N i j / 2)
    have hh := heven i j
    omega
  conv_lhs => rw [hscale, Matrix.det_smul]
  rw [Fintype.card_fin]
  rfl

/-- Residual orders whose normalized Schur complement has binary corank at least two. -/
def H1 : Prop :=
  ∀ m : ℕ, let p (k : ℕ) : ℤ := Nat.nth Nat.Prime k
    let S := Matrix.of fun (i j : Fin m) =>
      (p (i.val + j.val + 4) - 5 * p (i.val + 2) * p (j.val + 2) +
        3 * (p (i.val + 2) * p (j.val + 3) + p (i.val + 3) * p (j.val + 2)) -
        2 * p (i.val + 3) * p (j.val + 3)) / 2
    (S.map (Int.castRingHom (ZMod 2))).rank + 1 < m →
      OeisA24356.a (m + 2) = 0 → m + 2 = 4

/-- Residual orders with binary corank at most one, after the modulo-four screen. -/
def H2 : Prop :=
  ∀ m : ℕ, let p (k : ℕ) : ℤ := Nat.nth Nat.Prime k
    let S := Matrix.of fun (i j : Fin m) =>
      (p (i.val + j.val + 4) - 5 * p (i.val + 2) * p (j.val + 2) +
        3 * (p (i.val + 2) * p (j.val + 3) + p (i.val + 3) * p (j.val + 2)) -
        2 * p (i.val + 3) * p (j.val + 3)) / 2
    m ≤ (S.map (Int.castRingHom (ZMod 2))).rank + 1 →
      (S.map (Int.castRingHom (ZMod 4))).det = 0 →
      OeisA24356.a (m + 2) = 0 → m + 2 = 4

theorem main : H1 → H2 → OMA.R_OeisA24356_conjecture_R1.H2 := by
  intro h1 h2 n hn
  rcases n with _ | n
  · simp [OeisA24356.a_0] at hn
  rcases n with _ | m
  · simp [OeisA24356.a_1] at hn
  let p (k : ℕ) : ℤ := Nat.nth Nat.Prime k
  let S := Matrix.of fun (i j : Fin m) =>
    (p (i.val + j.val + 4) - 5 * p (i.val + 2) * p (j.val + 2) +
      3 * (p (i.val + 2) * p (j.val + 3) + p (i.val + 3) * p (j.val + 2)) -
      2 * p (i.val + 3) * p (j.val + 3)) / 2
  have hd : (2 : ℤ) ^ m * S.det = 0 := (schur_normalized_det m).symm.trans hn
  have hz : S.det = 0 := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ (by norm_num))
  have h4 : (S.map (Int.castRingHom (ZMod 4))).det = 0 := by
    change ((Int.castRingHom (ZMod 4)).mapMatrix S).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  by_cases hc : (S.map (Int.castRingHom (ZMod 2))).rank + 1 < m
  · exact h1 m hc hn
  · exact h2 m (le_of_not_gt hc) h4 hn

end OMA.R_OeisA24356_conjecture_R1_H2_R2

