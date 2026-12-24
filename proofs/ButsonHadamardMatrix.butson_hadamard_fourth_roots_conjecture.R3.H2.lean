import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3

/-!
# Proof of `ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R3.H2`

Constructs a `BH(2m, 4)` matrix from either:
1. An amicable `±1` quadruple `W : Fin 4 → Matrix (Fin m) (Fin m) ℤ` via Turyn's complex
   block matrix `[[X, Y], [-Ȳ, X̄]]` with `X = ((1+I)/2) W₀ + ((1-I)/2) W₁`,
   `Y = ((1+I)/2) W₂ + ((1-I)/2) W₃`.
2. A normalized quaternary Legendre pair `a, b : Fin (m - 1) → ℂ` via the bordered
   two-circulant matrix of size `2 + 2(m - 1) = 2m`.
-/

-- Step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R3.H2
-- Credit: @josephabickel

namespace ButsonR3H2

open ButsonHadamardMatrix

private lemma fourth_root_of_pm1_pair {u v : ℤ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    (((1 + Complex.I) / 2) * (u : ℂ) + ((1 - Complex.I) / 2) * (v : ℂ)) ^ 4 = 1 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp only [Int.cast_one, Int.cast_neg]
  · have h : ((1 + Complex.I) / 2) * (1 : ℂ) + ((1 - Complex.I) / 2) * (1 : ℂ) = 1 := by ring
    rw [h]; norm_num
  · have h : ((1 + Complex.I) / 2) * (1 : ℂ) + ((1 - Complex.I) / 2) * (-1 : ℂ) = Complex.I := by ring
    rw [h]; exact Complex.I_pow_four
  · have h : ((1 + Complex.I) / 2) * (-1 : ℂ) + ((1 - Complex.I) / 2) * (1 : ℂ) = -Complex.I := by ring
    rw [h]; rw [neg_pow]; norm_num [Complex.I_pow_four]
  · have h : ((1 + Complex.I) / 2) * (-1 : ℂ) + ((1 - Complex.I) / 2) * (-1 : ℂ) = -1 := by ring
    rw [h]; norm_num

private lemma mul_star_eq_one_of_pow_four {z : ℂ} (hz : z ^ 4 = 1) : z * star z = 1 := by
  have hnorm : ‖z‖ ^ 4 = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hnorm1 : ‖z‖ = 1 := by
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ ^ 2 - 1)]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
  norm_num

private lemma bh_of_amicable (m : ℕ) (W : Fin 4 → Matrix (Fin m) (Fin m) ℤ)
    (hpm : ∀ a i j, W a i j = 1 ∨ W a i j = -1)
    (hcomm : ∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j)
    (hsum : ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
      (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) = if i = k then 4 * (m : ℤ) else 0) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  classical
  let α : ℂ := (1 + Complex.I) / 2
  let β : ℂ := (1 - Complex.I) / 2
  have hαs : star α = β := by
    simp only [α, β, Complex.star_def, map_div₀, map_add, map_one, Complex.conj_I, map_ofNat]
    ring
  have hβs : star β = α := by
    simp only [α, β, Complex.star_def, map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat]
    ring
  have hαβ : α * β = (1 : ℂ) / 2 := by
    simp only [α, β]; ring_nf; rw [Complex.I_sq]; ring
  have hα2 : α * α = Complex.I / 2 := by
    simp only [α]; ring_nf; rw [Complex.I_sq]; ring
  have hβ2 : β * β = -Complex.I / 2 := by
    simp only [β]; ring_nf; rw [Complex.I_sq]; ring
  let X : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => α * (W 0 i j : ℂ) + β * (W 1 i j : ℂ)
  let Y : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => α * (W 2 i j : ℂ) + β * (W 3 i j : ℂ)
  let Xb : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => star (X i j)
  let Yb : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => star (Y i j)
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks X Y (-Yb) Xb
  have hB4 : ∀ u v, B u v ^ 4 = 1 := by
    intro u v
    cases u with
    | inl i => cases v with
      | inl j => exact fourth_root_of_pm1_pair (hpm 0 i j) (hpm 1 i j)
      | inr j => exact fourth_root_of_pm1_pair (hpm 2 i j) (hpm 3 i j)
    | inr i => cases v with
      | inl j =>
        change (-star (Y i j)) ^ 4 = 1
        have hY4 : Y i j ^ 4 = 1 := fourth_root_of_pm1_pair (hpm 2 i j) (hpm 3 i j)
        rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, ← star_pow, hY4, star_one]
      | inr j =>
        change (star (X i j)) ^ 4 = 1
        have hX4 : X i j ^ 4 = 1 := fourth_root_of_pm1_pair (hpm 0 i j) (hpm 1 i j)
        rw [← star_pow, hX4, star_one]
  -- Cast integer hypotheses to ℂ
  have hcommC : ∀ a b i k, (∑ j : Fin m, (W a i j : ℂ) * (W b k j : ℂ)) =
      ∑ j : Fin m, (W b i j : ℂ) * (W a k j : ℂ) := fun a b i k => by
    have h := congrArg (Int.cast (R := ℂ)) (hcomm a b i k)
    simpa only [Int.cast_sum, Int.cast_mul] using h
  have hsumC : ∀ i k, (∑ j : Fin m, (((W 0 i j : ℂ) * W 0 k j + W 1 i j * W 1 k j) +
      (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) = if i = k then 4 * (m : ℂ) else 0 := fun i k => by
    have h := congrArg (Int.cast (R := ℂ)) (hsum i k)
    by_cases hik : i = k <;>
      simpa only [hik, ite_true, ite_false, Int.cast_sum, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Int.cast_zero] using h
  -- Verify Gram matrix B * Bᴴ = (2m) • 1
  have hXX_YY : ∀ i k : Fin m, (∑ j, X i j * star (X k j)) + (∑ j, Y i j * star (Y k j)) =
      if i = k then 2 * (m : ℂ) else 0 := by
    intro i k
    have hX : ∑ j, X i j * star (X k j) =
        (1 / 2 : ℂ) * ((∑ j, (W 0 i j : ℂ) * W 0 k j) + (∑ j, (W 1 i j : ℂ) * W 1 k j)) := by
      have hterm : ∀ j, X i j * star (X k j) =
          (1 / 2 : ℂ) * ((W 0 i j : ℂ) * W 0 k j + (W 1 i j : ℂ) * W 1 k j) +
          (Complex.I / 2) * ((W 0 i j : ℂ) * W 1 k j - (W 1 i j : ℂ) * W 0 k j) := by
        intro j
        simp only [X, Matrix.of_apply, star_add, star_mul, hαs, hβs, star_intCast]
        calc _ = (α * β) * ((W 0 i j : ℂ) * W 0 k j + W 1 i j * W 1 k j) +
              (α * α) * (W 0 i j * W 1 k j) + (β * β) * (W 1 i j * W 0 k j) := by ring
          _ = (1 / 2 : ℂ) * (W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
              (Complex.I / 2) * (W 0 i j * W 1 k j - W 1 i j * W 0 k j) := by
              rw [hαβ, hα2, hβ2]; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hcommC 0 1 i k, sub_self, mul_zero, add_zero]
    have hY : ∑ j, Y i j * star (Y k j) =
        (1 / 2 : ℂ) * ((∑ j, (W 2 i j : ℂ) * W 2 k j) + (∑ j, (W 3 i j : ℂ) * W 3 k j)) := by
      have hterm : ∀ j, Y i j * star (Y k j) =
          (1 / 2 : ℂ) * ((W 2 i j : ℂ) * W 2 k j + (W 3 i j : ℂ) * W 3 k j) +
          (Complex.I / 2) * ((W 2 i j : ℂ) * W 3 k j - (W 3 i j : ℂ) * W 2 k j) := by
        intro j
        simp only [Y, Matrix.of_apply, star_add, star_mul, hαs, hβs, star_intCast]
        calc _ = (α * β) * ((W 2 i j : ℂ) * W 2 k j + W 3 i j * W 3 k j) +
              (α * α) * (W 2 i j * W 3 k j) + (β * β) * (W 3 i j * W 2 k j) := by ring
          _ = (1 / 2 : ℂ) * (W 2 i j * W 2 k j + W 3 i j * W 3 k j) +
              (Complex.I / 2) * (W 2 i j * W 3 k j - W 3 i j * W 2 k j) := by
              rw [hαβ, hα2, hβ2]; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hcommC 2 3 i k, sub_self, mul_zero, add_zero]
    rw [hX, hY, ← mul_add]
    have hcomb : ((∑ j, (W 0 i j : ℂ) * W 0 k j) + ∑ j, (W 1 i j : ℂ) * W 1 k j) +
        ((∑ j, (W 2 i j : ℂ) * W 2 k j) + ∑ j, (W 3 i j : ℂ) * W 3 k j) =
        if i = k then 4 * (m : ℂ) else 0 := by
      rw [← hsumC i k]
      simp only [Finset.sum_add_distrib]
    rw [hcomb]
    split_ifs <;> ring
  have hXY_off : ∀ i k : Fin m, (∑ j, X i j * star (-Yb k j)) + (∑ j, Y i j * star (Xb k j)) = 0 := by
    intro i k
    have h1 : ∑ j, X i j * star (-Yb k j) =
        -((Complex.I / 2) * ((∑ j, (W 0 i j : ℂ) * W 2 k j) - ∑ j, (W 1 i j : ℂ) * W 3 k j) +
          (1 / 2 : ℂ) * ((∑ j, (W 0 i j : ℂ) * W 3 k j) + ∑ j, (W 1 i j : ℂ) * W 2 k j)) := by
      have hterm : ∀ j, X i j * star (-Yb k j) =
          -((Complex.I / 2) * ((W 0 i j : ℂ) * W 2 k j - (W 1 i j : ℂ) * W 3 k j) +
            (1 / 2 : ℂ) * ((W 0 i j : ℂ) * W 3 k j + (W 1 i j : ℂ) * W 2 k j)) := by
        intro j
        simp only [X, Yb, Y, Matrix.of_apply, star_neg, star_star]
        calc (α * W 0 i j + β * W 1 i j) * -(α * W 2 k j + β * W 3 k j)
            = -((α * α) * (W 0 i j * W 2 k j) + (β * β) * (W 1 i j * W 3 k j) +
                (α * β) * (W 0 i j * W 3 k j + W 1 i j * W 2 k j)) := by ring
          _ = -((Complex.I / 2) * (W 0 i j * W 2 k j - W 1 i j * W 3 k j) +
                (1 / 2 : ℂ) * (W 0 i j * W 3 k j + W 1 i j * W 2 k j)) := by
                rw [hα2, hβ2, hαβ]; ring
      simp only [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
    have h2 : ∑ j, Y i j * star (Xb k j) =
        (Complex.I / 2) * ((∑ j, (W 2 i j : ℂ) * W 0 k j) - ∑ j, (W 3 i j : ℂ) * W 1 k j) +
        (1 / 2 : ℂ) * ((∑ j, (W 2 i j : ℂ) * W 1 k j) + ∑ j, (W 3 i j : ℂ) * W 0 k j) := by
      have hterm : ∀ j, Y i j * star (Xb k j) =
          (Complex.I / 2) * ((W 2 i j : ℂ) * W 0 k j - (W 3 i j : ℂ) * W 1 k j) +
          (1 / 2 : ℂ) * ((W 2 i j : ℂ) * W 1 k j + (W 3 i j : ℂ) * W 0 k j) := by
        intro j
        simp only [Y, Xb, X, Matrix.of_apply, star_star]
        calc (α * W 2 i j + β * W 3 i j) * (α * W 0 k j + β * W 1 k j)
            = (α * α) * (W 2 i j * W 0 k j) + (β * β) * (W 3 i j * W 1 k j) +
              (α * β) * (W 2 i j * W 1 k j + W 3 i j * W 0 k j) := by ring
          _ = (Complex.I / 2) * (W 2 i j * W 0 k j - W 3 i j * W 1 k j) +
              (1 / 2 : ℂ) * (W 2 i j * W 1 k j + W 3 i j * W 0 k j) := by
              rw [hα2, hβ2, hαβ]; ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, hcommC 2 0 i k, hcommC 3 1 i k, hcommC 2 1 i k, hcommC 3 0 i k]
    ring
  have hB_gram : B * B.conjTranspose = ((2 * m : ℕ) : ℂ) • 1 := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_sum_type, B]
    cases u with
    | inl i => cases v with
      | inl k =>
        simpa [Nat.cast_mul, Nat.cast_ofNat] using hXX_YY i k
      | inr k =>
        simpa using hXY_off i k
    | inr i => cases v with
      | inl k =>
        have h := congrArg star (hXY_off k i)
        simp only [star_add, star_sum, star_mul, star_star, star_zero] at h
        have hsum_eq : (∑ j, (-Yb i j) * star (X k j)) + (∑ j, Xb i j * star (Y k j)) =
            (∑ j, star (X k j) * (-Yb i j)) + (∑ j, star (Y k j) * Xb i j) := by
          congr 1 <;> (refine Finset.sum_congr rfl fun j _ => mul_comm _ _)
        simpa only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, reduceCtorEq, if_false, hsum_eq] using h
      | inr k =>
        have h := congrArg star (hXX_YY i k)
        simp only [star_add, star_sum, star_mul, star_star] at h
        have hsum_eq : (∑ j, (-Yb i j) * star (-Yb k j)) + (∑ j, Xb i j * star (Xb k j)) =
            (∑ j, X k j * star (X i j)) + (∑ j, Y k j * star (Y i j)) := by
          rw [add_comm]
          simp only [Yb, Xb, Matrix.of_apply, star_neg, neg_mul, mul_neg, neg_neg, star_star,
            mul_comm]
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
          Sum.inr.injEq, hsum_eq]
        by_cases hik : i = k
        · rw [if_pos hik] at h ⊢
          have hcast : star (2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) := by
            simp [Complex.star_def]
          rw [h, hcast]
        · rw [if_neg hik] at h ⊢
          rw [h, star_zero]
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨B.submatrix e e, by decide, fun i j => hB4 (e i) (e j), ?_⟩
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hB_gram]
  change ((2 * m : ℕ) : ℂ) • ((1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ).submatrix e e) = _
  rw [Matrix.submatrix_one_equiv]

private lemma bh_of_legendre (m : ℕ) (hm : 1 < m) (a b : Fin (m - 1) → ℂ)
    (h4 : ∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1)
    (hsa : (∑ j, a j) = 0) (hsb : (∑ j, b j) = 1 + Complex.I)
    (hpaf : ∀ i k : Fin (m - 1), i ≠ k →
      (∑ j : Fin (m - 1), (a (j + i) * star (a (j + k)) + b (j + i) * star (b (j + k)))) = -2) :
    ∃ M, IsButsonHadamard (n := 2 * m) 4 M := by
  classical
  haveI : NeZero (m - 1) := ⟨by omega⟩
  -- Index rows and columns by Option (Fin (m - 1)) ⊕ Option (Fin (m - 1)), of cardinality 2m!
  -- Row (inl none):      col (inl none) = -1, col (inr none) = I,  col (inl j) = -1,            col (inr j) = 1
  -- Row (inr none):      col (inl none) = I,  col (inr none) = -1, col (inl j) = 1,             col (inr j) = 1
  -- Row (inl (some i)):  col (inl none) = 1,  col (inr none) = 1,  col (inl j) = a (j + i),     col (inr j) = b (j + i)
  -- Row (inr (some i)):  col (inl none) = 1,  col (inr none) = -1, col (inl j) = -star(b(i-j)), col (inr j) = star(a(i-j))
  let B : Matrix (Option (Fin (m - 1)) ⊕ Option (Fin (m - 1)))
                 (Option (Fin (m - 1)) ⊕ Option (Fin (m - 1))) ℂ :=
    Matrix.of fun r c =>
      match r, c with
      | Sum.inl none,     Sum.inl none     => -1
      | Sum.inl none,     Sum.inr none     => Complex.I
      | Sum.inl none,     Sum.inl (some _) => -1
      | Sum.inl none,     Sum.inr (some _) => 1
      | Sum.inr none,     Sum.inl none     => Complex.I
      | Sum.inr none,     Sum.inr none     => -1
      | Sum.inr none,     Sum.inl (some _) => 1
      | Sum.inr none,     Sum.inr (some _) => 1
      | Sum.inl (some _), Sum.inl none     => 1
      | Sum.inl (some _), Sum.inr none     => 1
      | Sum.inl (some i), Sum.inl (some j) => a (j + i)
      | Sum.inl (some i), Sum.inr (some j) => b (j + i)
      | Sum.inr (some _), Sum.inl none     => 1
      | Sum.inr (some _), Sum.inr none     => -1
      | Sum.inr (some i), Sum.inl (some j) => -star (b (i - j))
      | Sum.inr (some i), Sum.inr (some j) => star (a (i - j))
  have hB4 : ∀ r c, B r c ^ 4 = 1 := by
    intro r c
    rcases r with (rfl | i) | (rfl | i) <;> rcases c with (rfl | j) | (rfl | j) <;>
      dsimp only [B, Matrix.of_apply]
    · norm_num
    · norm_num
    · exact Complex.I_pow_four
    · norm_num
    · norm_num
    · exact (h4 (j + i)).1
    · norm_num
    · exact (h4 (j + i)).2
    · exact Complex.I_pow_four
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, ← star_pow, (h4 (i - j)).2, star_one]
    · norm_num
    · rw [← star_pow, (h4 (i - j)).1, star_one]
  -- Helper sums over Fin (m - 1)
  have hstarI : star Complex.I = -Complex.I := by simp [Complex.star_def]
  have hstar1I : star (1 + Complex.I) = 1 - Complex.I := by
    simp [sub_eq_add_neg]
  have hsum_a_shift : ∀ i : Fin (m - 1), ∑ j : Fin (m - 1), a (j + i) = 0 := fun i => by
    rw [Fintype.sum_equiv (Equiv.addRight i) (fun j => a (j + i)) a (fun _ => rfl), hsa]
  have hsum_b_shift : ∀ i : Fin (m - 1), ∑ j : Fin (m - 1), b (j + i) = 1 + Complex.I := fun i => by
    rw [Fintype.sum_equiv (Equiv.addRight i) (fun j => b (j + i)) b (fun _ => rfl), hsb]
  have hsum_a_sub : ∀ i : Fin (m - 1), ∑ j : Fin (m - 1), star (a (i - j)) = 0 := fun i => by
    rw [← star_sum, Fintype.sum_equiv (Equiv.subLeft i) (fun j => a (i - j)) a (fun _ => rfl),
      hsa, star_zero]
  have hsum_b_sub : ∀ i : Fin (m - 1), ∑ j : Fin (m - 1), star (b (i - j)) = 1 - Complex.I := fun i => by
    rw [← star_sum, Fintype.sum_equiv (Equiv.subLeft i) (fun j => b (i - j)) b (fun _ => rfl),
      hsb, hstar1I]
  have hdiag_ab : ∀ i : Fin (m - 1),
      (∑ j : Fin (m - 1), a (j + i) * star (a (j + i))) +
      (∑ j : Fin (m - 1), b (j + i) * star (b (j + i))) = 2 * ((m - 1 : ℕ) : ℂ) := fun i => by
    have ha1 : ∀ j : Fin (m - 1), a (j + i) * star (a (j + i)) = 1 :=
      fun j => mul_star_eq_one_of_pow_four (h4 (j + i)).1
    have hb1 : ∀ j : Fin (m - 1), b (j + i) * star (b (j + i)) = 1 :=
      fun j => mul_star_eq_one_of_pow_four (h4 (j + i)).2
    simp_rw [ha1, hb1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hdiag_ab2 : ∀ i : Fin (m - 1),
      (∑ j : Fin (m - 1), (-star (b (i - j))) * star (-star (b (i - j)))) +
      (∑ j : Fin (m - 1), star (a (i - j)) * star (star (a (i - j)))) = 2 * ((m - 1 : ℕ) : ℂ) := fun i => by
    have hb1 : ∀ j : Fin (m - 1), (-star (b (i - j))) * star (-star (b (i - j))) = 1 := fun j => by
      rw [star_neg, neg_mul, mul_neg, neg_neg, star_star, mul_comm]
      exact mul_star_eq_one_of_pow_four (h4 (i - j)).2
    have ha1 : ∀ j : Fin (m - 1), star (a (i - j)) * star (star (a (i - j))) = 1 := fun j => by
      rw [star_star, mul_comm]
      exact mul_star_eq_one_of_pow_four (h4 (i - j)).1
    simp_rw [hb1, ha1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  have hoff_ab2 : ∀ i k : Fin (m - 1), i ≠ k →
      (∑ j : Fin (m - 1), (-star (b (i - j))) * star (-star (b (k - j)))) +
      (∑ j : Fin (m - 1), star (a (i - j)) * star (star (a (k - j)))) = -2 := by
    intro i k hik
    have h1 := congrArg star (hpaf i k hik)
    simp only [star_sum, star_add, star_mul, star_star, star_neg, star_ofNat] at h1
    have hre : (∑ j : Fin (m - 1), (a (j + k) * star (a (j + i)) + b (j + k) * star (b (j + i)))) =
        (∑ j : Fin (m - 1), (star (a (i - j)) * a (k - j) + star (b (i - j)) * b (k - j))) := by
      refine Fintype.sum_equiv (Equiv.neg (Fin (m - 1))) _ _ fun j => ?_
      have hji : j + i = i - (-j) := by abel
      have hjk : j + k = k - (-j) := by abel
      simp only [Equiv.neg_apply, ← hji, ← hjk, mul_comm]
    rw [hre, Finset.sum_add_distrib] at h1
    have hterm : (∑ j : Fin (m - 1), (-star (b (i - j))) * star (-star (b (k - j)))) +
        (∑ j : Fin (m - 1), star (a (i - j)) * star (star (a (k - j)))) =
        (∑ j : Fin (m - 1), star (a (i - j)) * a (k - j)) +
        (∑ j : Fin (m - 1), star (b (i - j)) * b (k - j)) := by
      rw [add_comm]
      congr 1 <;> (refine Finset.sum_congr rfl fun j _ => by simp)
    rw [hterm, h1]
  have hcross : ∀ i k : Fin (m - 1),
      (∑ j : Fin (m - 1), a (j + i) * star (-star (b (k - j)))) +
      (∑ j : Fin (m - 1), b (j + i) * star (star (a (k - j)))) = 0 := by
    intro i k
    have h1 : ∑ j : Fin (m - 1), a (j + i) * star (-star (b (k - j))) =
        -(∑ j : Fin (m - 1), a (j + i) * b (k - j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp
    have h2 : ∑ j : Fin (m - 1), b (j + i) * star (star (a (k - j))) =
        ∑ j : Fin (m - 1), a (j + i) * b (k - j) := by
      simp only [star_star]
      refine Fintype.sum_equiv (Equiv.subLeft (k - i)) _ _ fun j => ?_
      have he1 : k - j = (k - i) - j + i := by abel
      have he2 : j + i = k - ((k - i) - j) := by abel
      simp only [Equiv.subLeft_apply, ← he1, ← he2, mul_comm]
    rw [h1, h2, neg_add_cancel]
  have h2m_eq : 2 + 2 * ((m - 1 : ℕ) : ℂ) = ((2 * m : ℕ) : ℂ) := by
    have : 2 + 2 * (m - 1) = 2 * m := by omega
    exact_mod_cast this
  have hB_gram : B * B.conjTranspose = ((2 * m : ℕ) : ℂ) • 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Fintype.sum_sum_type, Fintype.sum_option]
    rcases r with (rfl | i) | (rfl | i) <;> rcases s with (rfl | k) | (rfl | k)
    · -- (inl none, inl none)
      rw [if_pos rfl]
      simp only [B, Matrix.of_apply, star_neg, star_one, hstarI,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]]
      linear_combination h2m_eq
    · -- (inl none, inl (some k))
      rw [if_neg (by simp)]
      simp only [B, Matrix.of_apply, neg_mul, one_mul, star_one]
      rw [Finset.sum_neg_distrib, ← star_sum, ← star_sum, hsum_a_shift k, hsum_b_shift k,
        star_zero, hstar1I]
      ring
    · -- (inl none, inr none)
      simp only [B, Matrix.of_apply, reduceCtorEq, if_false, star_neg, star_one,
        hstarI, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    · -- (inl none, inr (some k))
      simp only [B, Matrix.of_apply, reduceCtorEq, if_false, star_one, star_neg, star_star,
        neg_mul, mul_neg, neg_neg, one_mul]
      have hba : ∑ j : Fin (m - 1), b (k - j) = 1 + Complex.I := by
        rw [Fintype.sum_equiv (Equiv.subLeft k) (fun j => b (k - j)) b (fun _ => rfl), hsb]
      have haa : ∑ j : Fin (m - 1), a (k - j) = 0 := by
        rw [Fintype.sum_equiv (Equiv.subLeft k) (fun j => a (k - j)) a (fun _ => rfl), hsa]
      rw [hba, haa]; ring
    · -- (inl (some i), inl none)
      simp only [B, Matrix.of_apply, reduceCtorEq, Sum.inl.injEq, if_false,
        star_neg, star_one, hstarI, mul_neg, mul_one,
        Finset.sum_neg_distrib, hsum_a_shift i, hsum_b_shift i]
      ring
    · -- (inl (some i), inl (some k))
      simp only [B, Matrix.of_apply, Sum.inl.injEq, Option.some.injEq, star_one, mul_one]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl]
        have h := hdiag_ab i
        linear_combination h + h2m_eq
      · rw [if_neg hik]
        have h := hpaf i k hik
        rw [Finset.sum_add_distrib] at h
        linear_combination h
    · -- (inl (some i), inr none)
      simp only [B, Matrix.of_apply, reduceCtorEq, if_false, star_neg, star_one,
        hstarI, mul_one, hsum_a_shift i, hsum_b_shift i]
      ring
    · -- (inl (some i), inr (some k))
      simp only [B, Matrix.of_apply, reduceCtorEq, if_false, star_one, star_neg, star_star,
        mul_one, mul_neg]
      have h := hcross i k
      simp only [star_neg, mul_neg, star_star] at h
      linear_combination h
    · -- (inr none, inl none)
      simp only [B, Matrix.of_apply, reduceCtorEq, if_false, star_neg, star_one,
        hstarI, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    · -- (inr none, inl (some k))
      simp only [B, Matrix.of_apply, reduceCtorEq, if_false, star_one, one_mul, mul_one,
        ← star_sum, hsum_a_shift k, hsum_b_shift k, star_zero, hstar1I]
      ring
    · -- (inr none, inr none)
      rw [if_pos rfl]
      simp only [B, Matrix.of_apply, star_neg, star_one, hstarI,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg]]
      linear_combination h2m_eq
    · -- (inr none, inr (some k))
      simp only [B, Matrix.of_apply, reduceCtorEq, Sum.inr.injEq, if_false, star_one, star_neg,
        star_star, one_mul, mul_neg, mul_one]
      have hba : ∑ j : Fin (m - 1), b (k - j) = 1 + Complex.I := by
        rw [Fintype.sum_equiv (Equiv.subLeft k) (fun j => b (k - j)) b (fun _ => rfl), hsb]
      have haa : ∑ j : Fin (m - 1), a (k - j) = 0 := by
        rw [Fintype.sum_equiv (Equiv.subLeft k) (fun j => a (k - j)) a (fun _ => rfl), hsa]
      rw [Finset.sum_neg_distrib, hba, haa]; ring
    · -- (inr (some i), inl none)
      simp only [B, Matrix.of_apply, reduceCtorEq, if_false, star_neg, star_one,
        hstarI, mul_neg, neg_mul, neg_neg, mul_one,
        hsum_b_sub i, hsum_a_sub i]
      ring
    · -- (inr (some i), inl (some k))
      simp only [B, Matrix.of_apply, reduceCtorEq, if_false, star_one, mul_one]
      have h := congrArg star (hcross k i)
      simp only [star_add, star_sum, star_mul, star_star, star_zero] at h
      have hterm : (∑ j : Fin (m - 1), (-star (b (i - j))) * star (a (j + k))) +
          (∑ j : Fin (m - 1), star (a (i - j)) * star (b (j + k))) = 0 := by
        simpa [mul_comm] using h
      linear_combination hterm
    · -- (inr (some i), inr none)
      simp only [B, Matrix.of_apply, reduceCtorEq, Sum.inr.injEq, if_false, star_neg, star_one,
        hstarI, mul_neg, neg_neg, mul_one,
        Finset.sum_neg_distrib, hsum_b_sub i, hsum_a_sub i]
      ring
    · -- (inr (some i), inr (some k))
      simp only [B, Matrix.of_apply, Sum.inr.injEq, Option.some.injEq, star_one, star_neg,
        star_star, mul_one, mul_neg, neg_mul, neg_neg]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl]
        have h := hdiag_ab2 i
        simp only [star_neg, neg_mul, mul_neg, neg_neg, star_star] at h
        linear_combination h + h2m_eq
      · rw [if_neg hik]
        have h := hoff_ab2 i k hik
        simp only [star_neg, neg_mul, mul_neg, neg_neg, star_star] at h
        linear_combination h
  let e : Fin (2 * m) ≃ Option (Fin (m - 1)) ⊕ Option (Fin (m - 1)) :=
    Fintype.equivOfCardEq (by simp; omega)
  refine ⟨B.submatrix e e, by decide, fun i j => hB4 (e i) (e j), ?_⟩
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hB_gram]
  change ((2 * m : ℕ) : ℂ) • ((1 : Matrix _ _ ℂ).submatrix e e) = _
  rw [Matrix.submatrix_one_equiv]

end ButsonR3H2

open ButsonR3H2 in
theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3.H2 := by
  intro m hm h
  rcases h with ⟨W, hpm, hcomm, hsum⟩ | ⟨a, b, h4, hsa, hsb, hpaf⟩
  · exact bh_of_amicable m W hpm hcomm hsum
  · exact bh_of_legendre m hm a b h4 hsa hsb hpaf
