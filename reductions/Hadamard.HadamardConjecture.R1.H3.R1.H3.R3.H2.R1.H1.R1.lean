import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1
import Mathlib

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H1.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H2.R1.H1

/-!
# Four classical families among the residual prime powers `k ≡ 1 (mod 4)`

Four known families of Hadamard orders are proved in sibling branches of the same tree. Their merged
proofs are reused here unchanged (scoped in sections), and settle these orders in this step:
* the Spence tower `q^t (q + 1)` for prime powers `q ≡ 3 (mod 4)`
  (`proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H2.R1.H1.lean`, @chenyangsu);
* the Spence–Singer family `4 (q^2 + q + 1)` for odd prime powers `q` with `q^2 + q + 1` prime or
  `2 (q^2 + q + 1) + 1` a prime power;
* the Seberry–Whiteman family `2 (5 · 9^m + 1)` for `¬ 8 ∣ m`, and the sporadic order `2572`
  (both `proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H1.lean` / `.H2.lean`, @MatthewTomas).

For example `k = 757 = 27^2 + 27 + 1` (prime, Spence–Singer with `q = 27`, order `3028`) is outside
all the previous exclusions: `3027 = 3 · 1009` and `1513 = 17 · 89` are not prime powers, `3028` is
not a square, and `756 = 2^a (r + 1)` only for `r ∈ {755, 377, 188}`, none a prime power. Likewise `k = 59049 = 3^10` (Spence tower with `q = 3`, `t = 10`).

The remaining orders split as:
* `H1`: `k` prime;
* `H2`: `k` a prime power that is not prime.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H1_R1

-- Adapted from proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H2.R1.H1.lean (@chenyangsu)
section
open scoped BigOperators Kronecker
open Matrix Hadamard

namespace OMA.Proof_Hadamard_SpenceTower

private lemma transpose_kronecker {α β : Type*} (X : Matrix α α ℝ) (Y : Matrix β β ℝ) :
    (X ⊗ₖ Y)ᵀ = Xᵀ ⊗ₖ Yᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

private lemma neg_kronecker {α β : Type*} (X : Matrix α α ℝ) (Y : Matrix β β ℝ) :
    (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

private lemma pm_mem_mul {x y : ℝ}
    (hx : x ∈ ({1, -1} : Finset ℝ)) (hy : y ∈ ({1, -1} : Finset ℝ)) :
    x * y ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma quad_correlation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (x y : F) :
    (∑ t : F, quadraticChar F (x - t) * quadraticChar F (y - t)) =
      if x = y then (Fintype.card F : ℤ) - 1 else -1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have hterm : ∀ t : F,
        quadraticChar F (x - t) * quadraticChar F (x - t) =
          1 - (if t = x then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = x
      · subst ht; simp
      · have hne : x - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hsq := quadraticChar_sq_one hne
        rw [if_neg ht, sub_zero, ← sq, hsq]
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp
  · rw [if_neg hxy]
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    let e : F ≃ F := ((Equiv.subLeft y).trans (Equiv.divLeft₀ (x - y) hd)).trans (Equiv.addLeft 1)
    have he : ∀ t : F, e t = 1 + (x - y) / (y - t) := fun _ => rfl
    have hterm : ∀ t : F,
        quadraticChar F (x - t) * quadraticChar F (y - t) =
          quadraticChar F (e t) - (if t = y then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = y
      · subst ht
        simp [he]
      · have hyt : y - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hsplit : (x - t) * (y - t) = e t * (y - t) ^ 2 := by
          rw [he]
          field_simp [hyt]
          ring
        rw [← map_mul, hsplit, map_mul, quadraticChar_sq_one' hyt, mul_one, if_neg ht, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [e.sum_comp (quadraticChar F), quadraticChar_sum_zero hF]
    simp

private lemma spence_pair_step {F : Type*} [Fintype F] [DecidableEq F]
    {q : ℕ} (hcard : Fintype.card F = q)
    (C : Matrix F F ℝ)
    (hC_diag : ∀ i, C i i = 0)
    (hC_off : ∀ i j, i ≠ j → C i j ∈ ({1, -1} : Finset ℝ))
    (hC_skew : Cᵀ = -C)
    (hC_J : C * Matrix.of (fun _ _ : F => (1 : ℝ)) = 0)
    (hJ_C : Matrix.of (fun _ _ : F => (1 : ℝ)) * C = 0)
    (hC_gram : C * Cᵀ = (q : ℝ) • (1 : Matrix F F ℝ) - Matrix.of (fun _ _ : F => (1 : ℝ))) :
    ∀ t : ℕ, ∃ A B : Matrix (Fin (q ^ t)) (Fin (q ^ t)) ℝ,
      (∀ i j, A i j ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ i j, B i j ∈ ({1, -1} : Finset ℝ)) ∧
      A * Aᵀ + (q : ℝ) • (B * Bᵀ) = (((q + 1) * q ^ t : ℕ) : ℝ) • 1 ∧
      A * Bᵀ = B * Aᵀ := by
  let J : Matrix F F ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hJ_tr : Jᵀ = J := by ext i j; rfl
  have hJJ : J * J = (q : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply, hcard]
  intro t
  induction t with
  | zero =>
    refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
    · intro i j
      have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; simp at *; omega)
      subst hij
      simp
    · intro i j
      have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; simp at *; omega)
      subst hij
      simp
    · simp only [transpose_one, mul_one, pow_zero, Nat.cast_add, Nat.cast_one]
      rw [add_smul, one_smul, add_comm]
    · simp
  | succ t ih =>
    obtain ⟨A, B, hA_pm, hB_pm, hgram, hcomm⟩ := ih
    let A' : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ := J ⊗ₖ B
    let B' : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ := (1 : Matrix F F ℝ) ⊗ₖ A + C ⊗ₖ B
    have hA'_pm : ∀ u v, A' u v ∈ ({1, -1} : Finset ℝ) := by
      rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      change J i₁ j₁ * B i₂ j₂ ∈ ({1, -1} : Finset ℝ)
      simp only [J, Matrix.of_apply, one_mul]
      exact hB_pm i₂ j₂
    have hB'_pm : ∀ u v, B' u v ∈ ({1, -1} : Finset ℝ) := by
      rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      change (1 : Matrix F F ℝ) i₁ j₁ * A i₂ j₂ + C i₁ j₁ * B i₂ j₂ ∈ ({1, -1} : Finset ℝ)
      by_cases h1 : i₁ = j₁
      · subst h1
        simp only [Matrix.one_apply_eq, one_mul, hC_diag, zero_mul, add_zero]
        exact hA_pm i₂ j₂
      · simp only [Matrix.one_apply_ne h1, zero_mul, zero_add]
        exact pm_mem_mul (hC_off i₁ j₁ h1) (hB_pm i₂ j₂)
    have hA'_sq : A' * A'ᵀ = (q : ℝ) • (J ⊗ₖ (B * Bᵀ)) := by
      dsimp only [A']
      rw [transpose_kronecker, hJ_tr, ← Matrix.mul_kronecker_mul, hJJ, Matrix.smul_kronecker]
    have hB'_sq : B' * B'ᵀ =
        (((q + 1) * q ^ t : ℕ) : ℝ) • (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) -
          J ⊗ₖ (B * Bᵀ) := by
      dsimp only [B']
      rw [Matrix.transpose_add, transpose_kronecker, transpose_kronecker,
        Matrix.transpose_one, hC_skew, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, one_mul, one_mul, mul_one, neg_kronecker, hcomm]
      have hCC : C * (-C) = (q : ℝ) • (1 : Matrix F F ℝ) - J := by
        rw [← hC_skew]; exact hC_gram
      rw [hCC, sub_eq_add_neg, Matrix.add_kronecker, neg_kronecker, ← sub_eq_add_neg,
        Matrix.smul_kronecker, ← Matrix.kronecker_smul]
      have h1 : (1 : Matrix F F ℝ) ⊗ₖ (A * Aᵀ) + (1 : Matrix F F ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ)) =
          (((q + 1) * q ^ t : ℕ) : ℝ) • (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) := by
        rw [← Matrix.kronecker_add, hgram, Matrix.kronecker_smul, Matrix.one_kronecker_one]
      have h2 : -(C ⊗ₖ (B * Aᵀ)) + C ⊗ₖ (B * Aᵀ) = 0 := neg_add_cancel _
      calc
        ((1 : Matrix F F ℝ) ⊗ₖ (A * Aᵀ) + -(C ⊗ₖ (B * Aᵀ))) +
            (C ⊗ₖ (B * Aᵀ) + ((1 : Matrix F F ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ)) - J ⊗ₖ (B * Bᵀ)))
            = (((1 : Matrix F F ℝ) ⊗ₖ (A * Aᵀ) + (1 : Matrix F F ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ))) -
                J ⊗ₖ (B * Bᵀ)) +
              (-(C ⊗ₖ (B * Aᵀ)) + C ⊗ₖ (B * Aᵀ)) := by abel
        _ = _ := by rw [h1, h2, add_zero]
    have hgram' : A' * A'ᵀ + (q : ℝ) • (B' * B'ᵀ) =
        (((q + 1) * q ^ (t + 1) : ℕ) : ℝ) • (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) := by
      rw [hA'_sq, hB'_sq, smul_sub, smul_smul]
      have hcancel : (q : ℝ) • (J ⊗ₖ (B * Bᵀ)) +
          (((q : ℝ) * (((q + 1) * q ^ t : ℕ) : ℝ)) •
            (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) -
            (q : ℝ) • (J ⊗ₖ (B * Bᵀ))) =
          ((q : ℝ) * (((q + 1) * q ^ t : ℕ) : ℝ)) •
            (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) := by abel
      rw [hcancel]
      congr 1
      push_cast
      ring
    have hcomm' : A' * B'ᵀ = B' * A'ᵀ := by
      dsimp only [A', B']
      rw [Matrix.transpose_add, transpose_kronecker, transpose_kronecker,
        transpose_kronecker, Matrix.transpose_one, hJ_tr, hC_skew, Matrix.mul_add,
        Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        Matrix.mul_neg, hJ_C, neg_zero, Matrix.zero_kronecker, add_zero, hC_J,
        Matrix.zero_kronecker, add_zero, hcomm]
    let e : Fin (q ^ (t + 1)) ≃ F × Fin (q ^ t) :=
      Fintype.equivOfCardEq (by simp [hcard, pow_succ, mul_comm])
    refine ⟨A'.submatrix e e, B'.submatrix e e,
      fun i j => hA'_pm (e i) (e j), fun i j => hB'_pm (e i) (e j), ?_, ?_⟩
    · rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv]
      ext i j
      have h := congr_fun (congr_fun hgram' (e i)) (e j)
      simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
        smul_eq_mul, e.injective.eq_iff] using h
    · rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, hcomm']

private lemma spence_tower_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {q : ℕ} (hcard : Fintype.card F = q) (hq3 : q % 4 = 3) (t : ℕ) :
    ∃ M, IsHadamard' (n := q ^ t * (q + 1)) M := by
  have hcard3 : Fintype.card F % 4 = 3 := by rw [hcard]; exact hq3
  have hneg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => FiniteField.isSquare_neg_one_iff.mp h hcard3)
  let chi (x : F) : ℝ := ((quadraticChar F x : ℤ) : ℝ)
  have hchi_neg : ∀ x : F, chi (-x) = -chi x := fun x => by
    dsimp only [chi]
    rw [show -x = (-1 : F) * x by ring, map_mul, hneg]
    push_cast
    ring
  have hchi_sum : (∑ x : F, chi x) = 0 := by
    dsimp only [chi]
    rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
  have hchi_corr : ∀ x y : F,
      (∑ z : F, chi (x - z) * chi (y - z)) = if x = y then (q : ℝ) - 1 else -1 := by
    intro x y
    dsimp only [chi]
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (quad_correlation hF x y)
    rw [hcard] at hc
    by_cases hxy : x = y <;> simpa only [hxy, ↓reduceIte, Int.cast_sum, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_neg] using hc
  let C : Matrix F F ℝ := Matrix.of fun i j => chi (i - j)
  have hC_diag : ∀ i : F, C i i = 0 := fun i => by simp [C, chi]
  have hC_off : ∀ i j : F, i ≠ j → C i j ∈ ({1, -1} : Finset ℝ) := by
    intro i j hij
    simp only [C, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr hij) with h | h
    · left; dsimp only [chi]; rw [h]; norm_num
    · right; dsimp only [chi]; rw [h]; norm_num
  have hC_skew : Cᵀ = -C := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, C, Matrix.of_apply]
    rw [← neg_sub i j, hchi_neg]
  have hC_J : C * Matrix.of (fun _ _ : F => (1 : ℝ)) = 0 := by
    ext i k
    simp only [Matrix.mul_apply, C, Matrix.of_apply, mul_one, Matrix.zero_apply]
    exact ((Equiv.subLeft i).sum_comp chi).trans hchi_sum
  have hJ_C : Matrix.of (fun _ _ : F => (1 : ℝ)) * C = 0 := by
    ext i k
    simp only [Matrix.mul_apply, C, Matrix.of_apply, one_mul, Matrix.zero_apply]
    exact ((Equiv.subRight k).sum_comp chi).trans hchi_sum
  have hC_gram : C * Cᵀ = (q : ℝ) • (1 : Matrix F F ℝ) - Matrix.of (fun _ _ : F => (1 : ℝ)) := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hchi_corr i k]
    by_cases hik : i = k <;> simp [hik]
  obtain ⟨A, B, hA_pm, hB_pm, hgram, hcomm⟩ :=
    spence_pair_step hcard C hC_diag hC_off hC_skew hC_J hJ_C hC_gram t
  let S : Matrix (Option F) (Option F) ℝ
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some i, some j => C i j
  have hS_diag : ∀ u : Option F, S u u = 0 := by
    rintro (_ | i)
    · rfl
    · exact hC_diag i
  have hS_off : ∀ u v : Option F, u ≠ v → S u v ∈ ({1, -1} : Finset ℝ) := by
    rintro (_ | i) (_ | j) huv
    · exact (huv rfl).elim
    · simp [S]
    · simp [S]
    · exact hC_off i j (fun h => huv (congrArg some h))
  have hS_skew : Sᵀ = -S := by
    ext u v
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    rcases u with _ | i <;> rcases v with _ | j
    · simp [S]
    · simp [S]
    · simp [S]
    · have h := congr_fun (congr_fun hC_skew i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simpa [S] using h
  have hS_gram : S * Sᵀ = (q : ℝ) • (1 : Matrix (Option F) (Option F) ℝ) := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases u with _ | i <;> rcases v with _ | k
    · simp [Fintype.sum_option, S, hcard]
    · simp only [Fintype.sum_option, S, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, one_mul,
        zero_add, C, Matrix.of_apply]
      exact ((Equiv.subLeft k).sum_comp chi).trans hchi_sum
    · simp only [Fintype.sum_option, S, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, mul_one,
        zero_add, C, Matrix.of_apply]
      exact ((Equiv.subLeft i).sum_comp chi).trans hchi_sum
    · simp only [Fintype.sum_option, S, neg_mul, mul_neg, neg_neg, one_mul, Option.some.injEq,
        C, Matrix.of_apply]
      rw [hchi_corr i k]
      by_cases hik : i = k <;> simp [hik] <;> ring
  let H : Matrix (Option F × Fin (q ^ t)) (Option F × Fin (q ^ t)) ℝ :=
    (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ A + S ⊗ₖ B
  have hH_pm : ∀ u v, H u v ∈ ({1, -1} : Finset ℝ) := by
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change (1 : Matrix (Option F) (Option F) ℝ) i₁ j₁ * A i₂ j₂ + S i₁ j₁ * B i₂ j₂ ∈
      ({1, -1} : Finset ℝ)
    by_cases h1 : i₁ = j₁
    · subst h1
      simp only [Matrix.one_apply_eq, one_mul, hS_diag, zero_mul, add_zero]
      exact hA_pm i₂ j₂
    · simp only [Matrix.one_apply_ne h1, zero_mul, zero_add]
      exact pm_mem_mul (hS_off i₁ j₁ h1) (hB_pm i₂ j₂)
  have hH_orth : H * Hᵀ =
      ((q ^ t * (q + 1) : ℕ) : ℝ) •
        (1 : Matrix (Option F × Fin (q ^ t)) (Option F × Fin (q ^ t)) ℝ) := by
    have htr_kron : ∀ (X : Matrix (Option F) (Option F) ℝ) (Y : Matrix (Fin (q ^ t)) (Fin (q ^ t)) ℝ),
        (X ⊗ₖ Y)ᵀ = Xᵀ ⊗ₖ Yᵀ := fun X Y => by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.kroneckerMap_apply]
    dsimp only [H]
    rw [Matrix.transpose_add, htr_kron, htr_kron,
      Matrix.transpose_one, hS_skew, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, one_mul, mul_one, neg_kronecker, hcomm]
    have hSS : S * (-S) = (q : ℝ) • (1 : Matrix (Option F) (Option F) ℝ) := by
      rw [← hS_skew]; exact hS_gram
    rw [hSS, Matrix.smul_kronecker, ← Matrix.kronecker_smul]
    have h1 : (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ (A * Aᵀ) +
        (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ)) =
        ((q ^ t * (q + 1) : ℕ) : ℝ) •
          (1 : Matrix (Option F × Fin (q ^ t)) (Option F × Fin (q ^ t)) ℝ) := by
      rw [← Matrix.kronecker_add, hgram, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        mul_comm (q + 1) (q ^ t)]
    have h2 : -(S ⊗ₖ (B * Aᵀ)) + S ⊗ₖ (B * Aᵀ) = 0 := neg_add_cancel _
    calc
      ((1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ (A * Aᵀ) + -(S ⊗ₖ (B * Aᵀ))) +
          (S ⊗ₖ (B * Aᵀ) + (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ)))
          = ((1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ (A * Aᵀ) +
              (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ))) +
            (-(S ⊗ₖ (B * Aᵀ)) + S ⊗ₖ (B * Aᵀ)) := by abel
      _ = _ := by rw [h1, h2, add_zero]
  let e : Fin (q ^ t * (q + 1)) ≃ Option F × Fin (q ^ t) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_option, hcard, mul_comm])
  refine ⟨(Hᵀ).submatrix e e, fun i j => hH_pm (e j) (e i), ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.transpose_transpose, Matrix.submatrix_mul_equiv, hH_orth]
  ext i j
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  simp only [e.injective.eq_iff]
  by_cases hij : i = j <;> simp [hij]

end OMA.Proof_Hadamard_SpenceTower
end

-- Adapted from proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H1.lean (@MatthewTomas)
section
/-!
# Spence (1977) Singer-Design Hadamard Family (`H1`)

Modular blueprint:
1. `isHadamard'_of_real_row_orth`, `quad_char_corr`, `quad_char_neg_one_mod4`, `gs_abelian`:
   standard Goethals–Seidel and quadratic-character autocorrelation utilities.
2. `spence_ab_of_prime_pow`: for an odd prime power `q = p ^ k`, constructs `{±1}` functions
   `a, b : ZMod (q ^ 2 + q + 1) → ℝ` with autocorrelation sum `2 * v` at `0` and `2` off `0`,
   via `Tr(x) = x + x ^ q + x ^ (q ^ 2)` on `K = GaloisField p (3 * k)`.
3. `spence_cd_of_prime`: for odd prime `v`, constructs `{±1}` functions `c, d : ZMod v → ℝ`
   with autocorrelation sum `2 * v` at `0` and `-2` off `0`, via `1` at `0` and `±χ` off `0`.
4. `spence_cd_of_two_v_add_one`: for odd `v` with `IsPrimePow (2 * v + 1)`, constructs `{±1}`
   functions `c, d : ZMod v → ℝ` with autocorrelation sum `2 * v` at `0` and `-2` off `0`,
   via `c(i) = 1` at `0`, `χ(ω^(2i) - 1)` off `0`, and `d(i) = χ(ω^(2i+1) - 1)`.
5. `family_H1`: plugs `(a, b, c, d)` into `gs_abelian` to obtain `Hadamard.IsHadamard'`
   at order `4 * (q ^ 2 + q + 1)`.
-/

open Matrix Polynomial
open scoped BigOperators Matrix

namespace SpenceH1

private lemma isHadamard'_of_real_row_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (H : Matrix ι ι ℝ)
    (hpm : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (n : ℝ) • (1 : Matrix ι ι ℝ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let M : Matrix (Fin n) (Fin n) ℝ := (H.submatrix e e)ᵀ
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rcases hpm (e j) (e i) with h | h <;> simp [M, h]
  · change (H.submatrix e e) * (H.submatrix e e)ᵀ = (n : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hgram]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff, Matrix.natCast_apply]

private lemma quad_char_corr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    (∑ x : F, (quadraticChar F x : ℤ) * (quadraticChar F (x + c) : ℤ)) = -1 := by
  let f : F → F := fun x => if x = 0 then 1 else 1 + c * x⁻¹
  have hf_ne : ∀ {x : F}, x ≠ 0 → f x ≠ 1 := by
    intro x hx h
    simp only [f, hx, if_false] at h
    have hmul : c * x⁻¹ = 0 := by linear_combination h
    exact (mul_ne_zero hc (inv_ne_zero hx)) hmul
  have hf_inj : Function.Injective f := by
    intro x y h
    by_cases hx : x = 0
    · by_contra hne
      have hy : y ≠ 0 := fun hy0 => hne (hx.trans hy0.symm)
      exact hf_ne hy (h.symm.trans (by simp [f, hx]))
    · by_cases hy : y = 0
      · exact (hf_ne hx (h.trans (by simp [f, hy]))).elim
      · simp only [f, hx, hy, if_false] at h
        have h1 : c * x⁻¹ = c * y⁻¹ := by linear_combination h
        have h2 : x⁻¹ = y⁻¹ := mul_left_cancel₀ hc h1
        exact inv_injective h2
  let e : F ≃ F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hval : ∀ x : F, (quadraticChar F (e x) : ℤ) =
      (quadraticChar F x : ℤ) * (quadraticChar F (x + c) : ℤ) + if x = 0 then 1 else 0 := by
    intro x
    change quadraticChar F (f x) = _
    by_cases hx : x = 0
    · simp [f, hx]
    · simp only [f, hx, if_false, add_zero]
      rw [← map_mul]
      have hmul : x * (x + c) = (1 + c * x⁻¹) * x ^ 2 := by
        field_simp [hx]
      rw [hmul, map_mul, quadraticChar_sq_one' hx, mul_one]
  have hsum : (∑ x : F, (quadraticChar F (e x) : ℤ)) = 0 := by
    rw [e.sum_comp (fun x : F => (quadraticChar F x : ℤ))]
    exact quadraticChar_sum_zero hF
  simp_rw [hval, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  linarith

private lemma quad_char_neg_one_mod4 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    (Fintype.card F % 4 = 3 → quadraticChar F (-1) = -1) ∧
    (Fintype.card F % 4 = 1 → quadraticChar F (-1) = 1) := by
  constructor
  · intro h3
    rw [quadraticChar_neg_one hF]
    exact ZMod.χ₄_nat_three_mod_four h3
  · intro h1
    rw [quadraticChar_neg_one hF]
    exact ZMod.χ₄_nat_one_mod_four h1

private lemma gs_abelian {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n : ℕ}
    (hcardG : Fintype.card G = n) (seq : Fin 4 → G → ℝ)
    (hpm : ∀ j : Fin 4, ∀ g : G, seq j g = 1 ∨ seq j g = -1)
    (hauto : ∀ d : G, (∑ j : Fin 4, ∑ g : G, seq j g * seq j (g + d)) =
      if d = 0 then (4 * (n : ℝ)) else 0) :
    ∃ M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ, Hadamard.IsHadamard' M := by
  let circ : (G → ℝ) → Matrix G G ℝ := fun x => Matrix.of fun i j => x (j - i)
  let R : Matrix G G ℝ := Matrix.of fun i j => if i + j = 0 then 1 else 0
  have hneg_pm : ∀ {x : ℝ}, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
    intro x hx; rcases hx with rfl | rfl <;> [right; left] <;> norm_num
  have hcirc_T : ∀ x : G → ℝ, (circ x)ᵀ = circ (fun t => x (-t)) := by
    intro x; ext i j; simp [circ, neg_sub]
  have hcirc_neg_T : ∀ x : G → ℝ, (circ (fun t => x (-t)))ᵀ = circ x := by
    intro x; rw [← hcirc_T x, Matrix.transpose_transpose]
  have hcirc_comm : ∀ x y : G → ℝ, circ x * circ y = circ y * circ x := by
    intro x y; ext i j
    simp only [Matrix.mul_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => i + j - k
        invFun := fun k => i + j - k
        left_inv := fun k => by dsimp; abel
        right_inv := fun k => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k - i = j - k := by change (i + j - k) - i = j - k; abel
    have h2 : j - e k = k - i := by change j - (i + j - k) = k - i; abel
    rw [h1, h2, mul_comm]
  have hcirc_T_mul : ∀ x : G → ℝ, circ (fun t => x (-t)) * circ x = circ x * (circ x)ᵀ := by
    intro x; rw [hcirc_comm (fun t => x (-t)) x, ← hcirc_T x]
  have hRT : Rᵀ = R := by
    ext i j; simp [R, add_comm]
  have hmul_R : ∀ (M : Matrix G G ℝ) (i j : G), (M * R) i j = M i (-j) := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-j)]
    · simp [R]
    · intro k _ hk
      have hne : k + j ≠ 0 := fun h => hk (by
        calc k = (k + j) - j := by abel
          _ = 0 - j := by rw [h]
          _ = -j := zero_sub j)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-j)) h
  have hR_mul : ∀ (M : Matrix G G ℝ) (i j : G), (R * M) i j = M (-i) j := by
    intro M i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (-i)]
    · simp [R]
    · intro k _ hk
      have hne : i + k ≠ 0 := fun h => hk (by
        calc k = (i + k) - i := by abel
          _ = 0 - i := by rw [h]
          _ = -i := zero_sub i)
      simp [R, hne]
    · intro h; exact absurd (Finset.mem_univ (-i)) h
  have hRR : R * R = 1 := by
    ext i j
    rw [hR_mul, Matrix.one_apply]
    simp only [R, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : -i + j ≠ 0 := fun h => hij (by
        calc i = i + (-i + j) := by rw [h, add_zero]
          _ = j := by abel)
      rw [if_neg hne, if_neg hij]
  have hR_circ_R : ∀ x : G → ℝ, R * circ x * R = (circ x)ᵀ := by
    intro x; ext i j
    rw [hmul_R, hR_mul]
    simp only [Matrix.transpose_apply, circ, Matrix.of_apply]
    congr 1; abel
  have hcirc_R_T : ∀ x : G → ℝ, (circ x * R)ᵀ = circ x * R := by
    intro x
    rw [Matrix.transpose_mul, hRT, ← hR_circ_R x, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hRR, Matrix.one_mul]
  have hcirc_R_mul : ∀ x y : G → ℝ, (circ x * R) * (circ y * R) = circ x * (circ y)ᵀ := by
    intro x y
    calc (circ x * R) * (circ y * R)
        = circ x * (R * circ y * R) := by simp only [Matrix.mul_assoc]
      _ = circ x * (circ y)ᵀ := by rw [hR_circ_R]
  have hcirc_R_mul_T : ∀ x y : G → ℝ, (circ x * R) * (circ y)ᵀ = circ y * (circ x * R) := by
    intro x y
    calc (circ x * R) * (circ y)ᵀ
        = (circ x * R) * (R * circ y * R) := by rw [hR_circ_R]
      _ = circ x * (R * R) * circ y * R := by simp only [Matrix.mul_assoc]
      _ = (circ x * circ y) * R := by rw [hRR, Matrix.mul_one]
      _ = (circ y * circ x) * R := by rw [hcirc_comm]
      _ = circ y * (circ x * R) := by rw [Matrix.mul_assoc]
  have hcirc_mul_T_apply : ∀ (x : G → ℝ) (i j : G),
      (circ x * (circ x)ᵀ) i j = ∑ t : G, x t * x (t + (i - j)) := by
    intro x i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, Matrix.of_apply]
    let e : G ≃ G :=
      { toFun := fun k => k - i
        invFun := fun t => t + i
        left_inv := fun k => by dsimp; abel
        right_inv := fun t => by dsimp; abel }
    refine Fintype.sum_equiv e _ _ fun k => ?_
    have h1 : e k + (i - j) = k - j := by change (k - i) + (i - j) = k - j; abel
    rw [h1]; rfl
  let a := seq 0
  let b := seq 1
  let c := seq 2
  let d := seq 3
  let block : Fin 4 → Fin 4 → Matrix G G ℝ := fun r s =>
    match r, s with
    | 0, 0 => circ a
    | 0, 1 => circ b * R
    | 0, 2 => circ c * R
    | 0, 3 => circ d * R
    | 1, 0 => -(circ b * R)
    | 1, 1 => circ a
    | 1, 2 => -(circ (fun t => d (-t)) * R)
    | 1, 3 => circ (fun t => c (-t)) * R
    | 2, 0 => -(circ c * R)
    | 2, 1 => circ (fun t => d (-t)) * R
    | 2, 2 => circ a
    | 2, 3 => -(circ (fun t => b (-t)) * R)
    | 3, 0 => -(circ d * R)
    | 3, 1 => -(circ (fun t => c (-t)) * R)
    | 3, 2 => circ (fun t => b (-t)) * R
    | 3, 3 => circ a
  let H : Matrix (Fin 4 × G) (Fin 4 × G) ℝ := Matrix.of fun p q => block p.1 q.1 p.2 q.2
  have hcard : Fintype.card (Fin 4 × G) = 4 * n := by
    simp [Fintype.card_prod, hcardG]
  refine isHadamard'_of_real_row_orth hcard H ?_ ?_
  · rintro ⟨r, i⟩ ⟨s, j⟩
    simp only [H, Matrix.of_apply]
    fin_cases r <;> fin_cases s <;>
      simp only [block, Matrix.neg_apply, hmul_R, circ, Matrix.of_apply]
    · exact hpm 0 _
    · exact hpm 1 _
    · exact hpm 2 _
    · exact hpm 3 _
    · exact hneg_pm (hpm 1 _)
    · exact hpm 0 _
    · exact hneg_pm (hpm 3 _)
    · exact hpm 2 _
    · exact hneg_pm (hpm 2 _)
    · exact hpm 3 _
    · exact hpm 0 _
    · exact hneg_pm (hpm 1 _)
    · exact hneg_pm (hpm 3 _)
    · exact hneg_pm (hpm 2 _)
    · exact hpm 1 _
    · exact hpm 0 _
  · have hsum_block : ∀ r s : Fin 4,
        block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
        block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ =
          if r = s then
            circ a * (circ a)ᵀ + circ b * (circ b)ᵀ +
            circ c * (circ c)ᵀ + circ d * (circ d)ᵀ
          else 0 := by
      intro r s
      fin_cases r <;> fin_cases s <;>
        simp only [block, Matrix.transpose_neg, neg_mul, mul_neg, neg_neg,
          hcirc_R_T, hcirc_R_mul, hcirc_R_mul_T, hcirc_neg_T, hcirc_T_mul]
      · rfl
      · rw [if_neg (by decide), hcirc_comm c d]; abel
      · rw [if_neg (by decide), hcirc_comm b d]; abel
      · rw [if_neg (by decide), hcirc_comm b c]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm b (fun t => c (-t))]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm b (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T d,
          hcirc_comm (fun t => d (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm c (fun t => b (-t))]; abel
      · rw [if_pos trivial]; abel
      · rw [if_neg (by decide), hcirc_T d, hcirc_comm c (fun t => d (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_T c,
          hcirc_comm (fun t => c (-t)) (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T b, hcirc_comm d (fun t => b (-t))]; abel
      · rw [if_neg (by decide), hcirc_T c, hcirc_comm d (fun t => c (-t))]; abel
      · rw [if_pos trivial]; abel
    ext ⟨r, i⟩ ⟨s, j⟩
    have hmul_eq : (H * Hᵀ) (r, i) (s, j) =
        (block r 0 * (block s 0)ᵀ + block r 1 * (block s 1)ᵀ +
         block r 2 * (block s 2)ᵀ + block r 3 * (block s 3)ᵀ) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, H, Matrix.of_apply]
    rw [hmul_eq, hsum_block r s]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      simp only [Matrix.add_apply, hcirc_mul_T_apply]
      have htot := hauto (i - j)
      rw [Fin.sum_univ_four] at htot
      change (∑ t : G, seq 0 t * seq 0 (t + (i - j))) +
        (∑ t : G, seq 1 t * seq 1 (t + (i - j))) +
        (∑ t : G, seq 2 t * seq 2 (t + (i - j))) +
        (∑ t : G, seq 3 t * seq 3 (t + (i - j))) = _
      rw [htot]
      by_cases hij : i = j
      · subst hij; simp
      · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
        have hpair : (r, i) ≠ (r, j) := fun h => hij (Prod.mk.inj h).2
        rw [if_neg hsub, if_neg hpair, mul_zero]
    · have hpair : (r, i) ≠ (s, j) := fun h => hrs (Prod.mk.inj h).1
      rw [if_neg hrs, if_neg hpair, Matrix.zero_apply, mul_zero]

/- ## Section 2: Spence Singer-Design Pair `(a, b)` over `GF(q^3)` -/

set_option maxHeartbeats 1000000 in
private lemma spence_ab_of_prime_pow {q : ℕ} (hq : IsPrimePow q) (hq_odd : Odd q)
    [NeZero (q ^ 2 + q + 1)] :
    ∃ a b : ZMod (q ^ 2 + q + 1) → ℝ,
      (∀ x, a x = 1 ∨ a x = -1) ∧
      (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ h : ZMod (q ^ 2 + q + 1),
        (∑ x : ZMod (q ^ 2 + q + 1), (a x * a (x + h) + b x * b (x + h))) =
        if h = 0 then (2 * ((q ^ 2 + q + 1 : ℕ) : ℝ)) else 2) := by
  classical
  let v := q ^ 2 + q + 1
  change ∃ a b : ZMod v → ℝ,
      (∀ x, a x = 1 ∨ a x = -1) ∧
      (∀ x, b x = 1 ∨ b x = -1) ∧
      (∀ h : ZMod v, (∑ x : ZMod v, (a x * a (x + h) + b x * b (x + h))) =
        if h = 0 then (2 * (v : ℝ)) else 2)
  obtain ⟨p, k, hp, hk, hq_eq⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have h3k : 3 * k ≠ 0 := by omega
  let K := GaloisField p (3 * k)
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (3 * k) h3k, ← hq_eq]
    ring
  have hq_ge : 3 ≤ q := by
    rcases hq_odd with ⟨t, ht⟩
    have hq_gt1 : 1 < q := hq.one_lt
    omega
  have hv_pos : 0 < v := by positivity
  have hv_odd : Odd v := by
    rcases hq_odd with ⟨t, rfl⟩
    refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
    dsimp [v]; ring
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hcardK_units : Fintype.card Kˣ = (q - 1) * v := by
    rw [Fintype.card_units, hcardK]
    have : q ^ 3 = (q - 1) * (q ^ 2 + q + 1) + 1 := by
      zify [show 1 ≤ q by omega]; ring
    dsimp [v]; omega
  -- Frobenius x ↦ x ^ q is a field automorphism of K with order dividing 3
  have hcharK : ringChar K = p := by
    have := Algebra.ringChar_eq (ZMod p) K
    rw [ZMod.ringChar_zmod_n] at this
    exact this.symm
  have hchar_p : CharP K p := ringChar.of_eq hcharK
  have hadd_pow_q : ∀ x y : K, (x + y) ^ q = x ^ q + y ^ q := by
    intro x y
    rw [← hq_eq]
    exact add_pow_char_pow x y p k
  have hneg_pow_q : ∀ x : K, (-x) ^ q = -(x ^ q) := by
    intro x
    rw [hq_odd.neg_pow]
  -- Fixed subfield F = {x : K | x ^ q = x}
  let F : Subfield K :=
    { carrier := {x : K | x ^ q = x}
      mul_mem' := fun {x y} hx hy => by simp only [Set.mem_ofPred_eq] at *; rw [mul_pow, hx, hy]
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [hadd_pow_q, hx, hy]
      zero_mem' := by simp [show q ≠ 0 by omega]
      neg_mem' := fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [hneg_pow_q, hx]
      inv_mem' := fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [inv_pow, hx] }
  let _ : Fintype F := Fintype.ofFinite F
  have hK_pow_q3 : ∀ x : K, x ^ (q ^ 3) = x := by
    intro x
    simpa [hcardK] using FiniteField.pow_card x
  -- Trace Tr : K → F, x ↦ x + x^q + x^(q^2)
  have hTr_mem : ∀ x : K, x + x ^ q + x ^ (q ^ 2) ∈ F := by
    intro x
    change (x + x ^ q + x ^ (q ^ 2)) ^ q = x + x ^ q + x ^ (q ^ 2)
    rw [hadd_pow_q, hadd_pow_q, ← pow_mul, ← pow_mul]
    have h1 : q * q = q ^ 2 := by ring
    have h2 : q ^ 2 * q = q ^ 3 := by ring
    rw [h1, h2, hK_pow_q3]
    ring
  let Tr : K → F := fun x => ⟨x + x ^ q + x ^ (q ^ 2), hTr_mem x⟩
  have hTr_add : ∀ x y : K, Tr (x + y) = Tr x + Tr y := by
    intro x y
    ext
    simp only [Tr, Subfield.coe_add]
    have hq2 : (x + y) ^ (q ^ 2) = x ^ (q ^ 2) + y ^ (q ^ 2) := by
      have : q ^ 2 = p ^ (2 * k) := by rw [← hq_eq]; ring
      rw [this]; exact add_pow_char_pow x y p (2 * k)
    rw [hadd_pow_q, hq2]; ring
  have hTr_smul : ∀ (a : F) (x : K), Tr ((a : K) * x) = a * Tr x := by
    intro a x
    ext
    have ha : (a : K) ^ q = a := a.2
    have ha2 : (a : K) ^ (q ^ 2) = a := by
      rw [pow_two, pow_mul, ha, ha]
    simp only [Tr, Subfield.coe_mul]
    rw [mul_pow, mul_pow, ha, ha2]; ring
  -- Tr is nonzero (a degree q^2 polynomial has at most q^2 < q^3 roots)
  have hTr_ne_zero : ∃ x : K, Tr x ≠ 0 := by
    by_contra hall
    push Not at hall
    let P : K[X] := X + X ^ q + X ^ (q ^ 2)
    have hdeg : P.natDegree = q ^ 2 := by
      have h1 : (X + X ^ q : K[X]).natDegree < (X ^ (q ^ 2) : K[X]).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        have hlt1 : (X : K[X]).natDegree < q ^ 2 := by
          rw [Polynomial.natDegree_X]; nlinarith
        have hlt2 : (X ^ q : K[X]).natDegree < q ^ 2 := by
          rw [Polynomial.natDegree_X_pow]; nlinarith
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hlt1 hlt2)
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      nlinarith
    have hroots : ∀ x : K, x ∈ P.roots := by
      intro x
      rw [Polynomial.mem_roots hP_ne]
      have hx := congrArg Subtype.val (hall x)
      simpa [P, Tr] using hx
    have hcard_le : Fintype.card K ≤ P.roots.card := by
      calc Fintype.card K = (Finset.univ : Finset K).card := rfl
        _ ≤ P.roots.toFinset.card :=
            Finset.card_le_card (fun x _ => Multiset.mem_toFinset.mpr (hroots x))
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
    have hcard_roots : P.roots.card ≤ q ^ 2 := by
      rw [← hdeg]; exact Polynomial.card_roots' P
    rw [hcardK] at hcard_le
    nlinarith
  -- Cyclic generator g of Kˣ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = (q - 1) * v := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardK_units]
  -- Elements of Fˣ are exactly powers of g ^ v
  have hgv_mem : ((g ^ v : Kˣ) : K) ∈ F := by
    change ((g ^ v : Kˣ) : K) ^ q = ((g ^ v : Kˣ) : K)
    have h1 : (g ^ v) ^ (q - 1) = 1 := by
      rw [← pow_mul, mul_comm v (q - 1), ← hord_g, pow_orderOf_eq_one]
    have h2 : (g ^ v) ^ q = g ^ v := by
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this, pow_add, pow_one, h1, one_mul]
    exact congrArg Units.val h2
  let gvF : Fˣ := Units.mk0 ⟨((g ^ v : Kˣ) : K), hgv_mem⟩ (by
    intro h0
    have := congrArg Subtype.val h0
    exact (g ^ v).ne_zero this)
  have hF_card : Fintype.card F = q := by
    -- Every nonzero x ∈ F satisfies x ^ (q - 1) = 1, hence is a power of g ^ v
    have hbi : Function.Bijective (fun j : Option (Fin (q - 1)) =>
        match j with
        | none => (0 : F)
        | some i => ((gvF ^ i.val : Fˣ) : F)) := by
      constructor
      · intro a b hab
        cases a with
        | none =>
          cases b with
          | none => rfl
          | some j => exact absurd hab.symm (gvF ^ j.val).ne_zero
        | some i =>
          cases b with
          | none => exact absurd hab (gvF ^ i.val).ne_zero
          | some j =>
            congr 1
            have hKeq : (g ^ (v * i.val) : Kˣ) = g ^ (v * j.val) := by
              apply Units.ext
              have := congrArg Subtype.val hab
              simpa [gvF, pow_mul] using this
            have hmod : v * i.val ≡ v * j.val [MOD orderOf g] :=
              pow_eq_pow_iff_modEq.mp hKeq
            rw [hord_g, Nat.ModEq] at hmod
            have hi : v * i.val < (q - 1) * v := by
              rw [mul_comm (q - 1) v]; exact Nat.mul_lt_mul_of_pos_left i.2 hv_pos
            have hj : v * j.val < (q - 1) * v := by
              rw [mul_comm (q - 1) v]; exact Nat.mul_lt_mul_of_pos_left j.2 hv_pos
            rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
            exact Fin.ext (Nat.eq_of_mul_eq_mul_left hv_pos hmod)
      · intro x
        by_cases hx : x = 0
        · exact ⟨none, hx.symm⟩
        · have hxK : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
          let u : Kˣ := Units.mk0 (x : K) hxK
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
          -- Replace m by m % orderOf g
          have huq : u ^ (q - 1) = 1 := by
            apply Units.ext
            have hxpow : (x : K) ^ q = x := x.2
            have h1 : (x : K) ^ (q - 1) * (x : K) = 1 * (x : K) := by
              rw [← pow_succ, show q - 1 + 1 = q by omega, hxpow, one_mul]
            exact mul_right_cancel₀ hxK h1
          -- Work in ZMod (orderOf g): use nat representative r < orderOf g
          obtain ⟨r, hr_lt, hr_eq⟩ : ∃ r : ℕ, r < orderOf g ∧ g ^ r = u := by
            let r := (m % (orderOf g : ℤ)).toNat
            have hpos : (0 : ℤ) < orderOf g := by
              rw [hord_g]; exact_mod_cast Nat.mul_pos (by omega : 0 < q - 1) hv_pos
            have hr_nonneg : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m hpos.ne'
            have hr_lt_int : m % (orderOf g : ℤ) < orderOf g := Int.emod_lt_of_pos m hpos
            refine ⟨r, by omega, ?_⟩
            have hcast : (r : ℤ) = m % (orderOf g : ℤ) := Int.toNat_of_nonneg hr_nonneg
            rw [← zpow_natCast, hcast, zpow_mod_orderOf, hm]
          have hpow1 : g ^ (r * (q - 1)) = 1 := by
            rw [pow_mul, hr_eq, huq]
          have hdvd : (q - 1) * v ∣ r * (q - 1) := by
            rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hpow1
          have hv_dvd : v ∣ r := by
            rw [mul_comm r (q - 1)] at hdvd
            exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q - 1) hdvd
          obtain ⟨j, rfl⟩ := hv_dvd
          have hj_lt : j < q - 1 := by
            rw [hord_g, mul_comm (q - 1) v] at hr_lt
            exact Nat.lt_of_mul_lt_mul_left hr_lt
          refine ⟨some ⟨j, hj_lt⟩, ?_⟩
          ext
          have := congrArg Units.val hr_eq
          simpa [gvF, pow_mul, u] using this
    have hcard_opt := Fintype.card_of_bijective hbi
    simp [Fintype.card_option, Fintype.card_fin] at hcard_opt
    omega
  have hF_char2 : ringChar F ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := F)).mp h2
    rw [hF_card] at heven
    rcases hq_odd with ⟨t, ht⟩
    omega
  -- gvF generates Fˣ, so quadraticChar F gvF = -1
  have hchi_gv : (quadraticChar F (gvF : F) : ℤ) = -1 := by
    have hnot_sq : ¬ IsSquare (gvF : F) := by
      rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hy; exact gvF.ne_zero hy
      have hcard_Fu : Fintype.card Fˣ = q - 1 := by
        rw [Fintype.card_units, hF_card]
      let yu : Fˣ := Units.mk0 y hy0
      have hpow_half : (gvF : Fˣ) ^ ((q - 1) / 2) = 1 := by
        have hsq : gvF = yu ^ 2 := by
          apply Units.ext; simpa [yu, sq] using hy
        rw [hsq, ← pow_mul]
        have h2 : 2 * ((q - 1) / 2) = q - 1 := by
          rcases hq_odd with ⟨t, ht⟩; omega
        rw [h2, ← hcard_Fu, pow_card_eq_one]
      have hKpow : (g ^ (v * ((q - 1) / 2)) : Kˣ) = 1 := by
        apply Units.ext
        have := congrArg (fun u : Fˣ => ((u : F) : K)) hpow_half
        simpa [gvF, pow_mul] using this
      have hdvd : (q - 1) * v ∣ v * ((q - 1) / 2) := by
        rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one hKpow
      have hle : (q - 1) * v ≤ v * ((q - 1) / 2) :=
        Nat.le_of_dvd (by
          have : 0 < (q - 1) / 2 := by omega
          positivity) hdvd
      have hle' : q - 1 ≤ (q - 1) / 2 :=
        Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using hle) hv_pos
      omega
    rw [quadraticChar_apply]; simp [quadraticCharFun, gvF.ne_zero, hnot_sq]
  -- Define w and n_ind on ZMod v
  let w : ZMod v → ℤ := fun x => (-1 : ℤ) ^ x.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K))
  let nind : ZMod v → ℤ := fun x => if Tr ((g ^ x.val : Kˣ) : K) = 0 then 1 else 0
  -- Periodicity of w and nind for arbitrary natural exponent m
  have hw_nat : ∀ m : ℕ, (-1 : ℤ) ^ m * quadraticChar F (Tr ((g ^ m : Kˣ) : K)) = w (m : ZMod v) := by
    intro m
    have hdiv : m = v * (m / v) + m % v := (Nat.div_add_mod m v).symm
    have hval : (m : ZMod v).val = m % v := ZMod.val_natCast v m
    dsimp only [w]
    rw [hval]
    have hgdiv : ((g ^ m : Kˣ) : K) = ((g ^ v : Kˣ) : K) ^ (m / v) * ((g ^ (m % v) : Kˣ) : K) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      simp
    have hmdiv : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m / v) * (-1 : ℤ) ^ (m % v) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, hv_odd.neg_one_pow]
    rw [hgdiv, hmdiv]
    have hTr_pow : Tr (((g ^ v : Kˣ) : K) ^ (m / v) * ((g ^ (m % v) : Kˣ) : K)) =
        (gvF : F) ^ (m / v) * Tr ((g ^ (m % v) : Kˣ) : K) := by
      have h1 : (((gvF : F) ^ (m / v) : F) : K) = ((g ^ v : Kˣ) : K) ^ (m / v) := by
        simp [gvF]
      rw [← h1, hTr_smul]
    rw [hTr_pow, map_mul, map_pow, hchi_gv]
    have hsq : ((-1 : ℤ) ^ (m / v)) * ((-1 : ℤ) ^ (m / v)) = 1 := by
      rw [← mul_pow]; norm_num
    calc ((-1 : ℤ) ^ (m / v) * (-1 : ℤ) ^ (m % v)) *
          ((-1 : ℤ) ^ (m / v) * quadraticChar F (Tr ((g ^ (m % v) : Kˣ) : K)))
        = (((-1 : ℤ) ^ (m / v)) * ((-1 : ℤ) ^ (m / v))) *
          ((-1 : ℤ) ^ (m % v) * quadraticChar F (Tr ((g ^ (m % v) : Kˣ) : K))) := by ring
      _ = (-1 : ℤ) ^ (m % v) * quadraticChar F (Tr ((g ^ (m % v) : Kˣ) : K)) := by
          rw [hsq, one_mul]
  have hnind_nat : ∀ m : ℕ, (if Tr ((g ^ m : Kˣ) : K) = 0 then (1 : ℤ) else 0) = nind (m : ZMod v) := by
    intro m
    have hdiv : m = v * (m / v) + m % v := (Nat.div_add_mod m v).symm
    have hval : (m : ZMod v).val = m % v := ZMod.val_natCast v m
    dsimp only [nind]
    rw [hval]
    have hgdiv : ((g ^ m : Kˣ) : K) = ((g ^ v : Kˣ) : K) ^ (m / v) * ((g ^ (m % v) : Kˣ) : K) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      simp
    rw [hgdiv]
    have hTr_pow : Tr (((g ^ v : Kˣ) : K) ^ (m / v) * ((g ^ (m % v) : Kˣ) : K)) =
        (gvF : F) ^ (m / v) * Tr ((g ^ (m % v) : Kˣ) : K) := by
      have h1 : (((gvF : F) ^ (m / v) : F) : K) = ((g ^ v : Kˣ) : K) ^ (m / v) := by
        simp [gvF]
      rw [← h1, hTr_smul]
    rw [hTr_pow]
    have hne : (gvF : F) ^ (m / v) ≠ 0 := pow_ne_zero _ gvF.ne_zero
    simp [mul_eq_zero, hne]
  -- Parameterization of Kˣ by Fin (q - 1) × ZMod v
  let param : Fin (q - 1) × ZMod v → Kˣ := fun p => (g ^ v) ^ p.1.val * g ^ p.2.val
  have hparam_bij : Function.Bijective param := by
    refine (Fintype.bijective_iff_injective_and_card param).mpr ⟨?_, ?_⟩
    · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
      have heq' : g ^ (v * i₁.val + x₁.val) = g ^ (v * i₂.val + x₂.val) := by
        simpa [param, pow_add, pow_mul] using heq
      have hmod : v * i₁.val + x₁.val ≡ v * i₂.val + x₂.val [MOD orderOf g] :=
        pow_eq_pow_iff_modEq.mp heq'
      rw [hord_g, Nat.ModEq] at hmod
      have hlt1 : v * i₁.val + x₁.val < (q - 1) * v := by
        have hx1 := x₁.val_lt
        have hi1 := i₁.2
        nlinarith
      have hlt2 : v * i₂.val + x₂.val < (q - 1) * v := by
        have hx2 := x₂.val_lt
        have hi2 := i₂.2
        nlinarith
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      have hx_eq : x₁.val = x₂.val := by
        have := congrArg (· % v) hmod
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt x₁.val_lt,
          Nat.mod_eq_of_lt x₂.val_lt] at this
        exact this
      have hi_eq : i₁.val = i₂.val := by
        have : v * i₁.val = v * i₂.val := by omega
        exact Nat.eq_of_mul_eq_mul_left hv_pos this
      exact Prod.ext (Fin.ext hi_eq) (ZMod.val_injective v hx_eq)
    · simp [Fintype.card_prod, Fintype.card_fin, ZMod.card, hcardK_units]
  let eParam : Fin (q - 1) × ZMod v ≃ Kˣ := Equiv.ofBijective param hparam_bij
  -- For h ≠ 0, T_h : K → F × F, y ↦ (Tr y, Tr (g ^ h.val * y)) is surjective with fiber size q
  have hfiber : ∀ h : ZMod v, h ≠ 0 →
      ∀ ab : F × F, (Finset.univ.filter (fun y : K =>
        (Tr y, Tr (((g ^ h.val : Kˣ) : K) * y)) = ab)).card = q := by
    intro h hh
    let gh : K := ((g ^ h.val : Kˣ) : K)
    have hgh_not_F : gh ∉ F := by
      intro hmem
      have hpow1 : (g ^ h.val) ^ (q - 1) = 1 := by
        apply Units.ext
        have h1 : gh ^ q = gh := hmem
        have h2 : gh ^ (q - 1) * gh = 1 * gh := by
          rw [← pow_succ, show q - 1 + 1 = q by omega, h1, one_mul]
        exact mul_right_cancel₀ (g ^ h.val).ne_zero h2
      have hdvd : (q - 1) * v ∣ h.val * (q - 1) := by
        rw [← hord_g]; exact orderOf_dvd_of_pow_eq_one (by rw [← pow_mul] at hpow1; exact hpow1)
      have hvd : v ∣ h.val := by
        rw [mul_comm h.val (q - 1)] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q - 1) hdvd
      have h0 : h.val = 0 := Nat.eq_zero_of_dvd_of_lt hvd h.val_lt
      exact hh (ZMod.val_injective v (by simpa using h0))
    let T : K →+ F × F :=
      { toFun := fun y => (Tr y, Tr (gh * y))
        map_zero' := by
          ext <;> simp [Tr, show q ≠ 0 by omega]
        map_add' := fun x y => by
          ext
          · exact congrArg Subtype.val (hTr_add x y)
          · rw [mul_add]; exact congrArg Subtype.val (hTr_add (gh * x) (gh * y)) }
    have hT_smul : ∀ (a : F) (y : K), T ((a : K) * y) = (a * (T y).1, a * (T y).2) := by
      intro a y
      apply Prod.ext
      · exact hTr_smul a y
      · change Tr (gh * ((a : K) * y)) = a * Tr (gh * y)
        rw [show gh * ((a : K) * y) = (a : K) * (gh * y) by ring, hTr_smul]
    have hT_surj : Function.Surjective T := by
      -- First show no nonzero (c, d) ∈ F × F satisfies ∀ y, c * Tr y + d * Tr (gh * y) = 0
      have hno_ann : ∀ c d : F, (c ≠ 0 ∨ d ≠ 0) → ∃ y : K, c * Tr y + d * Tr (gh * y) ≠ 0 := by
        intro c d hcd
        have hcd_ne : (c : K) + (d : K) * gh ≠ 0 := by
          intro h0
          by_cases hd0 : d = 0
          · have hc0 : c = 0 := Subtype.ext (by simpa [hd0] using h0)
            rcases hcd with hc | hd
            · exact hc hc0
            · exact hd hd0
          · have hdK : (d : K) ≠ 0 := fun h => hd0 (Subtype.ext h)
            have hgh_eq : gh = -((c : K) * (d : K)⁻¹) := by
              have h1 : (d : K) * gh = -(c : K) := by linear_combination h0
              calc gh = (d : K)⁻¹ * ((d : K) * gh) := by rw [← mul_assoc, inv_mul_cancel₀ hdK, one_mul]
                _ = (d : K)⁻¹ * (-(c : K)) := by rw [h1]
                _ = -((c : K) * (d : K)⁻¹) := by ring
            apply hgh_not_F
            rw [hgh_eq]
            exact F.neg_mem (F.mul_mem c.2 (F.inv_mem d.2))
        obtain ⟨x0, hx0⟩ := hTr_ne_zero
        refine ⟨((c : K) + (d : K) * gh)⁻¹ * x0, ?_⟩
        have hTr_eq : c * Tr (((c : K) + (d : K) * gh)⁻¹ * x0) +
            d * Tr (gh * (((c : K) + (d : K) * gh)⁻¹ * x0)) =
            Tr (((c : K) + (d : K) * gh) * (((c : K) + (d : K) * gh)⁻¹ * x0)) := by
          rw [add_mul, hTr_add, hTr_smul, mul_assoc, hTr_smul]
        rw [hTr_eq, ← mul_assoc, mul_inv_cancel₀ hcd_ne, one_mul]
        exact hx0
      -- Pick y₁ with T y₁ ≠ 0, and y₂ linearly independent of T y₁ in F × F
      obtain ⟨y₁, hy₁⟩ := hno_ann 1 0 (Or.inl one_ne_zero)
      have hTy₁_ne : T y₁ ≠ 0 := by
        intro h0; apply hy₁; simp [show Tr y₁ = 0 from congrArg Prod.fst h0]
      obtain ⟨y₂, hy₂⟩ := hno_ann (-(T y₁).2) (T y₁).1 (by
        by_contra h
        push Not at h
        apply hTy₁_ne
        exact Prod.ext h.2 (neg_eq_zero.mp h.1))
      let a₁ := (T y₁).1; let b₁ := (T y₁).2
      let a₂ := (T y₂).1; let b₂ := (T y₂).2
      have hdet : a₁ * b₂ - b₁ * a₂ ≠ 0 := by
        have : -(T y₁).2 * Tr y₂ + (T y₁).1 * Tr (gh * y₂) = a₁ * b₂ - b₁ * a₂ := by
          dsimp [a₁, b₁, a₂, b₂, T]; ring
        rwa [← this]
      intro ⟨u, v'⟩
      let s : F := (u * b₂ - v' * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹
      let t : F := (a₁ * v' - b₁ * u) * (a₁ * b₂ - b₁ * a₂)⁻¹
      refine ⟨(s : K) * y₁ + (t : K) * y₂, ?_⟩
      rw [map_add, hT_smul, hT_smul]
      apply Prod.ext
      · change s * a₁ + t * a₂ = u
        dsimp [s, t]
        have : (u * b₂ - v' * a₂) * a₁ + (a₁ * v' - b₁ * u) * a₂ = u * (a₁ * b₂ - b₁ * a₂) := by ring
        calc (u * b₂ - v' * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ * a₁ +
              (a₁ * v' - b₁ * u) * (a₁ * b₂ - b₁ * a₂)⁻¹ * a₂
            = ((u * b₂ - v' * a₂) * a₁ + (a₁ * v' - b₁ * u) * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ := by ring
          _ = u * (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ := by rw [this]
          _ = u := by rw [mul_assoc, mul_inv_cancel₀ hdet, mul_one]
      · change s * b₁ + t * b₂ = v'
        dsimp [s, t]
        have : (u * b₂ - v' * a₂) * b₁ + (a₁ * v' - b₁ * u) * b₂ = v' * (a₁ * b₂ - b₁ * a₂) := by ring
        calc (u * b₂ - v' * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ * b₁ +
              (a₁ * v' - b₁ * u) * (a₁ * b₂ - b₁ * a₂)⁻¹ * b₂
            = ((u * b₂ - v' * a₂) * b₁ + (a₁ * v' - b₁ * u) * b₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ := by ring
          _ = v' * (a₁ * b₂ - b₁ * a₂) * (a₁ * b₂ - b₁ * a₂)⁻¹ := by rw [this]
          _ = v' := by rw [mul_assoc, mul_inv_cancel₀ hdet, mul_one]
    have hfiber_eq : ∀ ab : F × F,
        (Finset.univ.filter (fun y : K => T y = ab)).card =
        (Finset.univ.filter (fun y : K => T y = 0)).card := by
      intro ab
      obtain ⟨y0, rfl⟩ := hT_surj ab
      refine Finset.card_bij (fun y _ => y - y0) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [map_sub, hy, sub_self]
      · intro y₁ _ y₂ _ heq
        exact sub_left_inj.mp heq
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨z + y0, ?_, by ring⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_add, hz, zero_add]
    have hsum_fibers : ∑ ab : F × F, (Finset.univ.filter (fun y : K => T y = ab)).card =
        Fintype.card K := by
      rw [← Finset.card_biUnion]
      · congr 1; ext y; simp
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun y _ h1 h2 => hab (h1.symm.trans h2)
    have hker_card : (Finset.univ.filter (fun y : K => T y = 0)).card = q := by
      have h1 : Fintype.card (F × F) * (Finset.univ.filter (fun y : K => T y = 0)).card =
          Fintype.card K := by
        rw [← hsum_fibers]
        simp_rw [hfiber_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [Fintype.card_prod, hF_card, hcardK] at h1
      have hq2_pos : 0 < q * q := by positivity
      have : q * q * q = q ^ 3 := by ring
      rw [← this] at h1
      exact Nat.eq_of_mul_eq_mul_left hq2_pos h1
    intro ab
    exact (hfiber_eq ab).trans hker_card
  -- Autocorrelation of w and nind for h ≠ 0
  have hw_corr : ∀ h : ZMod v, h ≠ 0 → ∑ x : ZMod v, w x * w (x + h) = 0 := by
    intro h hh
    have hmul : ((q - 1 : ℕ) : ℤ) * (∑ x : ZMod v, w x * w (x + h)) =
        (-1 : ℤ) ^ h.val *
          ∑ u : Kˣ, (quadraticChar F (Tr (u : K)) : ℤ) *
            (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * (u : K))) : ℤ) := by
      rw [← eParam.sum_comp]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (i : Fin (q - 1)) (x : ZMod v),
          (quadraticChar F (Tr ((eParam (i, x) : Kˣ) : K)) : ℤ) *
          (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K))) : ℤ) =
          (-1 : ℤ) ^ h.val * (w x * w (x + h)) := by
        intro i x
        have he : ((eParam (i, x) : Kˣ) : K) =
            ((gvF : F) ^ i.val : F) * ((g ^ x.val : Kˣ) : K) := by
          simp [eParam, param, gvF]
        have h1 : Tr ((eParam (i, x) : Kˣ) : K) =
            (gvF : F) ^ i.val * Tr ((g ^ x.val : Kˣ) : K) := by
          rw [he, hTr_smul]
        have h2 : Tr (((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K)) =
            (gvF : F) ^ i.val * Tr ((g ^ (x.val + h.val) : Kˣ) : K) := by
          have : ((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K) =
              ((gvF : F) ^ i.val : F) * ((g ^ (x.val + h.val) : Kˣ) : K) := by
            rw [he, pow_add, Units.val_mul]; ring
          rw [this, hTr_smul]
        rw [h1, h2, map_mul, map_mul, map_pow, hchi_gv]
        have hsq1 : ((-1 : ℤ) ^ i.val) * ((-1 : ℤ) ^ i.val) = 1 := by
          rw [← mul_pow]; norm_num
        have hxh : ((x.val + h.val : ℕ) : ZMod v) = x + h := by
          push_cast; simp
        have hw2 := hw_nat (x.val + h.val)
        rw [hxh] at hw2
        rw [← hw2]
        dsimp only [w]
        have hsqx : ((-1 : ℤ) ^ x.val) * ((-1 : ℤ) ^ x.val) = 1 := by
          rw [← mul_pow]; norm_num
        have hsqh : ((-1 : ℤ) ^ h.val) * ((-1 : ℤ) ^ h.val) = 1 := by
          rw [← mul_pow]; norm_num
        have hpow_neg : (-1 : ℤ) ^ (x.val + h.val) = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ h.val :=
          pow_add (-1 : ℤ) x.val h.val
        rw [hpow_neg]
        calc ((-1 : ℤ) ^ i.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K))) *
              ((-1 : ℤ) ^ i.val * quadraticChar F (Tr ((g ^ (x.val + h.val) : Kˣ) : K)))
            = (((-1 : ℤ) ^ i.val) * ((-1 : ℤ) ^ i.val)) *
              (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) *
                quadraticChar F (Tr ((g ^ (x.val + h.val) : Kˣ) : K))) := by ring
          _ = (((-1 : ℤ) ^ h.val) * ((-1 : ℤ) ^ h.val)) * (((-1 : ℤ) ^ x.val) * ((-1 : ℤ) ^ x.val)) *
              (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) *
                quadraticChar F (Tr ((g ^ (x.val + h.val) : Kˣ) : K))) := by
                rw [hsq1, hsqh, hsqx]; ring
          _ = (-1 : ℤ) ^ h.val *
              (((-1 : ℤ) ^ x.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K))) *
                (((-1 : ℤ) ^ x.val * (-1 : ℤ) ^ h.val) *
                  quadraticChar F (Tr ((g ^ (x.val + h.val) : Kˣ) : K)))) := by ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsqh : ((-1 : ℤ) ^ h.val) * ((-1 : ℤ) ^ h.val) = 1 := by
        rw [← mul_pow]; norm_num
      rw [← mul_assoc, hsqh, one_mul]
    have hsumK : ∑ y : K, (quadraticChar F (Tr y) : ℤ) *
        (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * y)) : ℤ) = 0 := by
      have hpart : ∑ y : K, (quadraticChar F (Tr y) : ℤ) *
          (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * y)) : ℤ) =
          ∑ ab : F × F, ∑ y ∈ Finset.univ.filter (fun y : K =>
            (Tr y, Tr (((g ^ h.val : Kˣ) : K) * y)) = ab),
            (quadraticChar F ab.1 : ℤ) * (quadraticChar F ab.2 : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun y : K => (Tr y, Tr (((g ^ h.val : Kˣ) : K) * y)))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun y hy => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [← (Prod.mk.inj hy).1, ← (Prod.mk.inj hy).2]
      rw [hpart]
      simp_rw [Finset.sum_const, nsmul_eq_mul, hfiber h hh, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, quadraticChar_sum_zero hF_char2, mul_zero, Finset.sum_const_zero,
        mul_zero]
    have hsumKu : ∑ u : Kˣ, (quadraticChar F (Tr (u : K)) : ℤ) *
        (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * (u : K))) : ℤ) = 0 := by
      have h0 : (quadraticChar F (Tr (0 : K)) : ℤ) *
          (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * 0)) : ℤ) = 0 := by
        have hTr0 : Tr (0 : K) = 0 := by
          ext; simp [Tr, show q ≠ 0 by omega]
        simp [hTr0]
      have hsplit : ∑ y : K, (quadraticChar F (Tr y) : ℤ) *
          (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * y)) : ℤ) =
          (∑ u : Kˣ, (quadraticChar F (Tr (u : K)) : ℤ) *
            (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * (u : K))) : ℤ)) +
          (quadraticChar F (Tr (0 : K)) : ℤ) *
            (quadraticChar F (Tr (((g ^ h.val : Kˣ) : K) * 0)) : ℤ) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
        congr 1
        symm
        refine Finset.sum_bij (fun u _ => (u : K)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ heq; exact Units.ext heq
        · intro y hy
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
        · intro u _; rfl
      linarith
    rw [hsumKu, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (by omega)
  have hnind_corr : ∀ h : ZMod v, h ≠ 0 → ∑ x : ZMod v, nind x * nind (x + h) = 1 := by
    intro h hh
    have hmul : ((q - 1 : ℕ) : ℤ) * (∑ x : ZMod v, nind x * nind (x + h)) =
        ∑ u : Kˣ, (if Tr (u : K) = 0 then (1 : ℤ) else 0) *
          (if Tr (((g ^ h.val : Kˣ) : K) * (u : K)) = 0 then (1 : ℤ) else 0) := by
      rw [← eParam.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (i : Fin (q - 1)) (x : ZMod v),
          (if Tr ((eParam (i, x) : Kˣ) : K) = 0 then (1 : ℤ) else 0) *
          (if Tr (((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K)) = 0 then (1 : ℤ) else 0) =
          nind x * nind (x + h) := by
        intro i x
        have he : ((eParam (i, x) : Kˣ) : K) =
            ((gvF : F) ^ i.val : F) * ((g ^ x.val : Kˣ) : K) := by
          simp [eParam, param, gvF]
        have h1 : Tr ((eParam (i, x) : Kˣ) : K) =
            (gvF : F) ^ i.val * Tr ((g ^ x.val : Kˣ) : K) := by
          rw [he, hTr_smul]
        have h2 : Tr (((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K)) =
            (gvF : F) ^ i.val * Tr ((g ^ (x.val + h.val) : Kˣ) : K) := by
          have : ((g ^ h.val : Kˣ) : K) * ((eParam (i, x) : Kˣ) : K) =
              ((gvF : F) ^ i.val : F) * ((g ^ (x.val + h.val) : Kˣ) : K) := by
            rw [he, pow_add, Units.val_mul]; ring
          rw [this, hTr_smul]
        have hne : (gvF : F) ^ i.val ≠ 0 := pow_ne_zero _ gvF.ne_zero
        have hxh : ((x.val + h.val : ℕ) : ZMod v) = x + h := by
          push_cast; simp
        have hn2 := hnind_nat (x.val + h.val)
        rw [hxh] at hn2
        rw [h1, h2]
        simp only [mul_eq_zero, hne, false_or]
        rw [hn2]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsumK : ∑ y : K, (if Tr y = 0 then (1 : ℤ) else 0) *
        (if Tr (((g ^ h.val : Kˣ) : K) * y) = 0 then (1 : ℤ) else 0) = (q : ℤ) := by
      have hrew : ∀ y : K, (if Tr y = 0 then (1 : ℤ) else 0) *
          (if Tr (((g ^ h.val : Kˣ) : K) * y) = 0 then (1 : ℤ) else 0) =
          if (Tr y, Tr (((g ^ h.val : Kˣ) : K) * y)) = (0, 0) then 1 else 0 := by
        intro y
        by_cases h1 : Tr y = 0 <;> by_cases h2 : Tr (((g ^ h.val : Kˣ) : K) * y) = 0
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1]
        · simp [h1]
      simp_rw [hrew, Finset.sum_boole, hfiber h hh (0, 0)]
    have hsumKu : ∑ u : Kˣ, (if Tr (u : K) = 0 then (1 : ℤ) else 0) *
        (if Tr (((g ^ h.val : Kˣ) : K) * (u : K)) = 0 then (1 : ℤ) else 0) = ((q - 1 : ℕ) : ℤ) := by
      have hTr0 : Tr (0 : K) = 0 := by
        ext; simp [Tr, show q ≠ 0 by omega]
      have hsplit : ∑ y : K, (if Tr y = 0 then (1 : ℤ) else 0) *
          (if Tr (((g ^ h.val : Kˣ) : K) * y) = 0 then (1 : ℤ) else 0) =
          (∑ u : Kˣ, (if Tr (u : K) = 0 then (1 : ℤ) else 0) *
            (if Tr (((g ^ h.val : Kˣ) : K) * (u : K)) = 0 then (1 : ℤ) else 0)) + 1 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
        have h0 : (if Tr (0 : K) = 0 then (1 : ℤ) else 0) *
            (if Tr (((g ^ h.val : Kˣ) : K) * 0) = 0 then (1 : ℤ) else 0) = 1 := by
          simp [hTr0]
        rw [h0]
        congr 1
        symm
        refine Finset.sum_bij (fun u _ => (u : K)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ heq; exact Units.ext heq
        · intro y hy
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
        · intro u _; rfl
      omega
    rw [hsumKu] at hmul
    have hq1 : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hq1 (by linarith)
  -- Build a = w + nind, b = w - nind
  refine ⟨fun x => ((w x + nind x : ℤ) : ℝ), fun x => ((w x - nind x : ℤ) : ℝ), ?_, ?_, ?_⟩
  · intro x
    by_cases h0 : Tr ((g ^ x.val : Kˣ) : K) = 0
    · left; simp only [w, nind, h0, quadraticChar_zero, mul_zero, ↓reduceIte, zero_add, Int.cast_one]
    · have hchi_pm : (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) = 1 ∨
          (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) = -1 := by
        have hsq := quadraticChar_sq_one h0
        have : (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) ^ 2 = 1 := hsq
        rcases sq_eq_one_iff.mp this with h | h <;> [left; right] <;> exact h
      have hsign_pm : (-1 : ℤ) ^ x.val = 1 ∨ (-1 : ℤ) ^ x.val = -1 := neg_one_pow_eq_or ℤ x.val
      simp only [w, nind, h0, ↓reduceIte, add_zero]
      rcases hsign_pm with hs | hs <;> rcases hchi_pm with hc | hc <;>
        (rw [hs, hc]; norm_num)
  · intro x
    by_cases h0 : Tr ((g ^ x.val : Kˣ) : K) = 0
    · right; simp only [w, nind, h0, quadraticChar_zero, mul_zero, ↓reduceIte, zero_sub,
        Int.cast_neg, Int.cast_one]
    · have hchi_pm : (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) = 1 ∨
          (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) = -1 := by
        rcases sq_eq_one_iff.mp (quadraticChar_sq_one h0) with h | h <;> [left; right] <;> exact h
      have hsign_pm : (-1 : ℤ) ^ x.val = 1 ∨ (-1 : ℤ) ^ x.val = -1 := neg_one_pow_eq_or ℤ x.val
      simp only [w, nind, h0, ↓reduceIte, sub_zero]
      rcases hsign_pm with hs | hs <;> rcases hchi_pm with hc | hc <;>
        (rw [hs, hc]; norm_num)
  · intro h
    have halg : ∀ x : ZMod v,
        ((w x + nind x : ℤ) : ℝ) * ((w (x + h) + nind (x + h) : ℤ) : ℝ) +
        ((w x - nind x : ℤ) : ℝ) * ((w (x + h) - nind (x + h) : ℤ) : ℝ) =
        ((2 * (w x * w (x + h) + nind x * nind (x + h)) : ℤ) : ℝ) := by
      intro x; push_cast; ring
    simp_rw [halg]
    rw [← Int.cast_sum]
    by_cases hh : h = 0
    · subst hh
      rw [if_pos rfl]
      have hsq1 : ∀ x : ZMod v, w x * w x + nind x * nind x = 1 := by
        intro x
        by_cases h0 : Tr ((g ^ x.val : Kˣ) : K) = 0
        · simp only [w, nind, h0, quadraticChar_zero, mul_zero, ↓reduceIte, zero_add, mul_one]
        · have hchi2 : (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) ^ 2 = 1 :=
            quadraticChar_sq_one h0
          have hs2 : ((-1 : ℤ) ^ x.val) ^ 2 = 1 := by
            rcases neg_one_pow_eq_or ℤ x.val with hs | hs <;> (rw [hs]; norm_num)
          simp only [w, nind, h0, ↓reduceIte, mul_zero, add_zero]
          calc ((-1 : ℤ) ^ x.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K))) *
                ((-1 : ℤ) ^ x.val * quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)))
              = ((-1 : ℤ) ^ x.val) ^ 2 *
                (quadraticChar F (Tr ((g ^ x.val : Kˣ) : K)) : ℤ) ^ 2 := by ring
            _ = 1 := by rw [hs2, hchi2, one_mul]
      simp only [add_zero, hsq1, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul]
      push_cast; ring
    · rw [if_neg hh]
      have hsumZ : ∑ x : ZMod v, 2 * (w x * w (x + h) + nind x * nind (x + h)) = 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hw_corr h hh, hnind_corr h hh]
        ring
      rw [hsumZ]; norm_num

/- ## Section 3: Complementary Pair `(c, d)` — Prime `v` and Prime-Power `2v + 1` -/

private lemma spence_cd_of_prime {v : ℕ} [NeZero v] (hv_prime : Nat.Prime v) (hv_odd : Odd v) :
    ∃ c d : ZMod v → ℝ,
      (∀ x, c x = 1 ∨ c x = -1) ∧
      (∀ x, d x = 1 ∨ d x = -1) ∧
      (∀ h : ZMod v, (∑ x : ZMod v, (c x * c (x + h) + d x * d (x + h))) =
        if h = 0 then (2 * (v : ℝ)) else -2) := by
  have : Fact v.Prime := ⟨hv_prime⟩
  have hchar : ringChar (ZMod v) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rcases hv_odd with ⟨t, ht⟩; omega
  let cZ : ZMod v → ℤ := fun x => if x = 0 then 1 else quadraticChar (ZMod v) x
  let dZ : ZMod v → ℤ := fun x => if x = 0 then 1 else -(quadraticChar (ZMod v) x)
  refine ⟨fun x => (cZ x : ℝ), fun x => (dZ x : ℝ), ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · left; simp [cZ, hx]
    · rcases sq_eq_one_iff.mp (quadraticChar_sq_one hx) with h | h
      · left; simp only [cZ, hx, ↓reduceIte, h, Int.cast_one]
      · right; simp only [cZ, hx, ↓reduceIte, h, Int.cast_neg, Int.cast_one]
  · intro x
    by_cases hx : x = 0
    · left; simp [dZ, hx]
    · rcases sq_eq_one_iff.mp (quadraticChar_sq_one hx) with h | h
      · right; simp only [dZ, hx, ↓reduceIte, h, Int.cast_neg, Int.cast_one]
      · left; simp only [dZ, hx, ↓reduceIte, h, neg_neg, Int.cast_one]
  · intro h
    by_cases hh : h = 0
    · subst hh
      rw [if_pos rfl]
      have hterm : ∀ x : ZMod v, (cZ x : ℝ) * (cZ (x + 0) : ℝ) + (dZ x : ℝ) * (dZ (x + 0) : ℝ) = 2 := by
        intro x
        rw [add_zero]
        by_cases hx : x = 0
        · simp [cZ, dZ, hx]; norm_num
        · have hsq : (quadraticChar (ZMod v) x : ℤ) ^ 2 = 1 := quadraticChar_sq_one hx
          have hsqR : ((quadraticChar (ZMod v) x : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast hsq
          simp only [cZ, dZ, hx, if_false, Int.cast_neg]
          linarith
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    · rw [if_neg hh]
      have hterm : ∀ x : ZMod v, (cZ x : ℝ) * (cZ (x + h) : ℝ) + (dZ x : ℝ) * (dZ (x + h) : ℝ) =
          (2 : ℝ) * ((quadraticChar (ZMod v) x : ℤ) : ℝ) * ((quadraticChar (ZMod v) (x + h) : ℤ) : ℝ) := by
        intro x
        by_cases hx : x = 0
        · subst hx
          simp only [cZ, dZ, ↓reduceIte, zero_add, hh, Int.cast_one, Int.cast_neg,
            quadraticChar_zero, Int.cast_zero]
          ring
        · by_cases hxh : x + h = 0
          · simp only [cZ, dZ, hx, hxh, ↓reduceIte, Int.cast_one, Int.cast_neg,
              quadraticChar_zero, Int.cast_zero]
            ring
          · simp only [cZ, dZ, hx, hxh, ↓reduceIte, Int.cast_neg]
            ring
      simp_rw [hterm, mul_assoc, ← Finset.mul_sum]
      have hcorr : ∑ x : ZMod v, ((quadraticChar (ZMod v) x : ℤ) : ℝ) *
          ((quadraticChar (ZMod v) (x + h) : ℤ) : ℝ) = -1 := by
        exact_mod_cast quad_char_corr hchar hh
      rw [hcorr]; norm_num

private lemma spence_cd_of_two_v_add_one {v : ℕ} [NeZero v] (hv_odd : Odd v)
    (hr : IsPrimePow (2 * v + 1)) :
    ∃ c d : ZMod v → ℝ,
      (∀ x, c x = 1 ∨ c x = -1) ∧
      (∀ x, d x = 1 ∨ d x = -1) ∧
      (∀ h : ZMod v, (∑ x : ZMod v, (c x * c (x + h) + d x * d (x + h))) =
        if h = 0 then (2 * (v : ℝ)) else -2) := by
  classical
  have hv_pos : 0 < v := hv_odd.pos
  obtain ⟨p, k, hp, hk, hr_eq⟩ := (isPrimePow_nat_iff (2 * v + 1)).mp hr
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 * v + 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne', hr_eq]
  have hcharK : ringChar K ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := K)).mp h2
    rw [hcardK] at heven; omega
  have hr4 : Fintype.card K % 4 = 3 := by
    rw [hcardK]; rcases hv_odd with ⟨t, rfl⟩; omega
  have hchi_neg1 : (quadraticChar K (-1) : ℤ) = -1 :=
    (quad_char_neg_one_mod4 hcharK).1 hr4
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf ω = 2 * v := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardK]
    omega
  have hω_pow_2v : ω ^ (2 * v) = 1 := by rw [← hord, pow_orderOf_eq_one]
  let cZ : ZMod v → ℤ := fun i =>
    if i = 0 then 1 else quadraticChar K (((ω ^ (2 * i.val) : Kˣ) : K) - 1)
  let dZ : ZMod v → ℤ := fun i =>
    quadraticChar K (((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1)
  have heven_ne : ∀ i : ZMod v, i ≠ 0 → ((ω ^ (2 * i.val) : Kˣ) : K) - 1 ≠ 0 := by
    intro i hi h0
    have h1 : ω ^ (2 * i.val) = 1 := Units.ext (sub_eq_zero.mp h0)
    have hdvd : 2 * v ∣ 2 * i.val := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
    have hvd : v ∣ i.val := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) hdvd
    have hi0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hvd i.val_lt
    exact hi (ZMod.val_injective v (by simpa using hi0))
  have hodd_ne : ∀ i : ZMod v, ((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1 ≠ 0 := by
    intro i h0
    have h1 : ω ^ (2 * i.val + 1) = 1 := Units.ext (sub_eq_zero.mp h0)
    have hdvd : 2 * v ∣ 2 * i.val + 1 := by
      rw [← hord]; exact orderOf_dvd_of_pow_eq_one h1
    have h2 : 2 ∣ 2 * i.val + 1 := dvd_trans (dvd_mul_right 2 v) hdvd
    omega
  refine ⟨fun x => (cZ x : ℝ), fun x => (dZ x : ℝ), ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · left; simp [cZ, hi]
    · rcases sq_eq_one_iff.mp (quadraticChar_sq_one (heven_ne i hi)) with h | h
      · left; simp only [cZ, hi, ↓reduceIte, h, Int.cast_one]
      · right; simp only [cZ, hi, ↓reduceIte, h, Int.cast_neg, Int.cast_one]
  · intro i
    rcases sq_eq_one_iff.mp (quadraticChar_sq_one (hodd_ne i)) with h | h
    · left; simp only [dZ, h, Int.cast_one]
    · right; simp only [dZ, h, Int.cast_neg, Int.cast_one]
  · intro h
    by_cases hh : h = 0
    · subst hh
      rw [if_pos rfl]
      have hterm : ∀ i : ZMod v, (cZ i : ℝ) * (cZ (i + 0) : ℝ) + (dZ i : ℝ) * (dZ (i + 0) : ℝ) = 2 := by
        intro i
        rw [add_zero]
        have hd2 : (dZ i : ℤ) ^ 2 = 1 := quadraticChar_sq_one (hodd_ne i)
        have hc2 : (cZ i : ℤ) ^ 2 = 1 := by
          by_cases hi : i = 0
          · simp [cZ, hi]
          · simp only [cZ, hi, if_false]; exact quadraticChar_sq_one (heven_ne i hi)
        have hcR : (cZ i : ℝ) ^ 2 = 1 := by exact_mod_cast hc2
        have hdR : (dZ i : ℝ) ^ 2 = 1 := by exact_mod_cast hd2
        linarith
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    · rw [if_neg hh]
      suffices hsumZ : ∑ i : ZMod v, (cZ i * cZ (i + h) + dZ i * dZ (i + h)) = -2 by
        have hcast := congrArg (Int.cast : ℤ → ℝ) hsumZ
        simpa using hcast
      let aU : Kˣ := ω ^ (2 * h.val)
      let a : K := (aU : K)
      have ha_ne0 : a ≠ 0 := aU.ne_zero
      have ha_ne1 : a ≠ 1 := sub_ne_zero.mp (heven_ne h hh)
      have hchi_a : (quadraticChar K a : ℤ) = 1 := by
        have hsq : a = ((ω ^ h.val : Kˣ) : K) ^ 2 := by
          dsimp [a, aU]; rw [mul_comm, pow_mul]
        rw [hsq, quadraticChar_sq_one' (ω ^ h.val).ne_zero]
      have hω_shift : ∀ (i : ZMod v) (b : ℕ),
          ω ^ (2 * (i + h).val + b) = aU * ω ^ (2 * i.val + b) := by
        intro i b
        have hmod : (i + h).val ≡ i.val + h.val [MOD v] := by
          rw [Nat.ModEq, ZMod.val_add]
          exact Nat.mod_modEq _ _
        have hmod2 : 2 * (i + h).val + b ≡ 2 * h.val + (2 * i.val + b) [MOD orderOf ω] := by
          rw [hord]
          have h1 : 2 * (i + h).val ≡ 2 * (i.val + h.val) [MOD 2 * v] :=
            hmod.mul_left' 2
          have h2 : 2 * (i + h).val + b ≡ 2 * (i.val + h.val) + b [MOD 2 * v] :=
            h1.add_right b
          simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2
        rw [← pow_add]
        exact pow_eq_pow_iff_modEq.mpr hmod2
      let f0 : ZMod v → ℤ := fun i =>
        quadraticChar K (((ω ^ (2 * i.val) : Kˣ) : K) - 1) *
        quadraticChar K (a * ((ω ^ (2 * i.val) : Kˣ) : K) - 1)
      have hneg_h_ne0 : -h ≠ 0 := neg_ne_zero.mpr hh
      have hneg_h_val : (((ω ^ (2 * (-h).val) : Kˣ) : K)) = a⁻¹ := by
        have h1 : ω ^ (2 * (-h).val) = aU⁻¹ := by
          have := hω_shift (-h) 0
          simp only [neg_add_cancel, ZMod.val_zero, mul_zero, add_zero, pow_zero] at this
          exact eq_inv_of_mul_eq_one_right this.symm
        rw [h1, Units.val_inv_eq_inv_val]
      have hdiff_c : ∀ i : ZMod v, cZ i * cZ (i + h) = f0 i +
          (if i = 0 then quadraticChar K (a - 1) else 0) +
          (if i = -h then -(quadraticChar K (a - 1)) else 0) := by
        intro i
        by_cases hi0 : i = 0
        · subst hi0
          have h0ne : (0 : ZMod v) ≠ -h := hneg_h_ne0.symm
          simp only [cZ, f0, ↓reduceIte, zero_add, hh, h0ne, ZMod.val_zero, mul_zero,
            pow_zero, Units.val_one, sub_self, quadraticChar_zero, zero_mul, add_zero, one_mul,
            zero_add, a, aU]
        · by_cases hih : i = -h
          · subst hih
            have hinv_chi : (quadraticChar K (a⁻¹ - 1) : ℤ) = -(quadraticChar K (a - 1) : ℤ) := by
              have heq : a⁻¹ - 1 = (-1) * a⁻¹ * (a - 1) := by
                rw [mul_sub, mul_one, neg_one_mul, neg_mul, inv_mul_cancel₀ ha_ne0]; ring
              have hchi_ainv : (quadraticChar K a⁻¹ : ℤ) = 1 := by
                have h1 : (quadraticChar K a : ℤ) * (quadraticChar K a⁻¹ : ℤ) = 1 := by
                  rw [← map_mul, mul_inv_cancel₀ ha_ne0, map_one]
                rw [hchi_a, one_mul] at h1; exact h1
              rw [heq, map_mul, map_mul, hchi_neg1, hchi_ainv]; ring
            simp only [cZ, f0, hi0, ↓reduceIte, neg_add_cancel, mul_one, hneg_h_val,
              mul_inv_cancel₀ ha_ne0, sub_self, quadraticChar_zero, mul_zero, zero_add, hinv_chi]
          · have hih' : i + h ≠ 0 := fun h0 => hih (eq_neg_of_add_eq_zero_left h0)
            have hsh := congrArg Units.val (hω_shift i 0)
            simp only [add_zero, Units.val_mul] at hsh
            simp only [cZ, f0, hi0, hih, hih', ↓reduceIte, add_zero, hsh]
            rfl
      have hsum_c : ∑ i : ZMod v, cZ i * cZ (i + h) = ∑ i : ZMod v, f0 i := by
        simp_rw [hdiff_c, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      have hsum_d : ∑ i : ZMod v, dZ i * dZ (i + h) =
          ∑ i : ZMod v, quadraticChar K (((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1) *
            quadraticChar K (a * ((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsh := congrArg Units.val (hω_shift i 1)
        simp only [Units.val_mul] at hsh
        simp only [dZ, hsh]; rfl
      rw [Finset.sum_add_distrib, hsum_c, hsum_d]
      let eEO : Bool × ZMod v → Kˣ := fun p =>
        if p.1 then ω ^ (2 * p.2.val + 1) else ω ^ (2 * p.2.val)
      have heEO_bij : Function.Bijective eEO := by
        refine (Fintype.bijective_iff_injective_and_card eEO).mpr ⟨?_, ?_⟩
        · rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ heq
          let n₁ := 2 * i₁.val + if b₁ then 1 else 0
          let n₂ := 2 * i₂.val + if b₂ then 1 else 0
          have heq' : ω ^ n₁ = ω ^ n₂ := by
            cases b₁ <;> cases b₂ <;> simpa [eEO, n₁, n₂] using heq
          have hmod : n₁ ≡ n₂ [MOD orderOf ω] := pow_eq_pow_iff_modEq.mp heq'
          rw [hord, Nat.ModEq] at hmod
          have hlt1 : n₁ < 2 * v := by cases b₁ <;> dsimp [n₁] <;> have := i₁.val_lt <;> omega
          have hlt2 : n₂ < 2 * v := by cases b₂ <;> dsimp [n₂] <;> have := i₂.val_lt <;> omega
          rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
          have hb : b₁ = b₂ := by
            cases b₁ <;> cases b₂ <;> dsimp [n₁, n₂] at hmod <;> first | rfl | omega
          subst hb
          have hi : i₁.val = i₂.val := by cases b₁ <;> dsimp [n₁, n₂] at hmod <;> omega
          exact Prod.ext rfl (ZMod.val_injective v hi)
        · rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_units, hcardK]
          omega
      let eqvEO : Bool × ZMod v ≃ Kˣ := Equiv.ofBijective eEO heEO_bij
      have hcomb : (∑ i : ZMod v, f0 i) +
          (∑ i : ZMod v, quadraticChar K (((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1) *
            quadraticChar K (a * ((ω ^ (2 * i.val + 1) : Kˣ) : K) - 1)) =
          ∑ u : Kˣ, (quadraticChar K ((u : K) - 1) : ℤ) *
            (quadraticChar K (a * (u : K) - 1) : ℤ) := by
        rw [← eqvEO.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        rfl
      rw [hcomb]
      have hsplit : ∑ x : K, (quadraticChar K (x - 1) : ℤ) * (quadraticChar K (a * x - 1) : ℤ) =
          (∑ u : Kˣ, (quadraticChar K ((u : K) - 1) : ℤ) *
            (quadraticChar K (a * (u : K) - 1) : ℤ)) + 1 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
        have h0 : (quadraticChar K ((0 : K) - 1) : ℤ) * (quadraticChar K (a * 0 - 1) : ℤ) = 1 := by
          simp [hchi_neg1]
        rw [h0]
        congr 1
        symm
        refine Finset.sum_bij (fun u _ => (u : K)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ heq; exact Units.ext heq
        · intro y hy
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
        · intro u _; rfl
      have hfull : ∑ x : K, (quadraticChar K (x - 1) : ℤ) * (quadraticChar K (a * x - 1) : ℤ) = -1 := by
        let eShift : K ≃ K := Equiv.subRight (1 : K)
        have hrew : ∀ x : K, (quadraticChar K (x - 1) : ℤ) * (quadraticChar K (a * x - 1) : ℤ) =
            (quadraticChar K (eShift x) : ℤ) * (quadraticChar K (eShift x + (1 - a⁻¹)) : ℤ) := by
          intro x
          have hax : a * x - 1 = a * ((x - 1) + (1 - a⁻¹)) := by
            rw [mul_add, mul_sub, mul_sub, mul_one, mul_inv_cancel₀ ha_ne0]; ring
          rw [hax, map_mul, hchi_a, one_mul]; rfl
        simp_rw [hrew]
        rw [eShift.sum_comp (fun t : K => (quadraticChar K t : ℤ) *
          (quadraticChar K (t + (1 - a⁻¹)) : ℤ))]
        have hc0 : (1 : K) - a⁻¹ ≠ 0 := by
          intro h0
          have : a⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          exact ha_ne1 (by simpa using congrArg Inv.inv this)
        exact quad_char_corr hcharK hc0
      linarith

/- ## Section 4: Assembly of `H1` -/

theorem family_H1 :
    ∀ q : ℕ, IsPrimePow q → Odd q →
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) →
      ∃ M, Hadamard.IsHadamard' (n := 4 * (q ^ 2 + q + 1)) M := by
  intro q hq hq_odd hcase
  let v := q ^ 2 + q + 1
  have hv_odd : Odd v := by
    rcases hq_odd with ⟨t, rfl⟩
    refine ⟨2 * t ^ 2 + 3 * t + 1, ?_⟩
    dsimp [v]; ring
  have hv_pos : 0 < v := hv_odd.pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  obtain ⟨a, b, ha_pm, hb_pm, hab_corr⟩ := spence_ab_of_prime_pow hq hq_odd
  obtain ⟨c, d, hc_pm, hd_pm, hcd_corr⟩ :
      ∃ c d : ZMod v → ℝ,
        (∀ x, c x = 1 ∨ c x = -1) ∧
        (∀ x, d x = 1 ∨ d x = -1) ∧
        (∀ h : ZMod v, (∑ x : ZMod v, (c x * c (x + h) + d x * d (x + h))) =
          if h = 0 then (2 * (v : ℝ)) else -2) := by
    rcases hcase with hprime | hpp
    · exact spence_cd_of_prime hprime hv_odd
    · exact spence_cd_of_two_v_add_one hv_odd hpp
  let seq : Fin 4 → ZMod v → ℝ := ![a, b, c, d]
  refine gs_abelian (G := ZMod v) (ZMod.card v) seq ?_ ?_
  · intro j x
    fin_cases j <;> simp [seq, ha_pm, hb_pm, hc_pm, hd_pm]
  · intro h
    rw [Fin.sum_univ_four]
    have h1 := hab_corr h
    have h2 := hcd_corr h
    have hs0 : seq 0 = a := rfl
    have hs1 : seq 1 = b := rfl
    have hs2 : seq 2 = c := rfl
    have hs3 : seq 3 = d := rfl
    rw [hs0, hs1, hs2, hs3]
    simp only [Finset.sum_add_distrib] at h1 h2
    by_cases hh : h = 0
    · rw [if_pos hh] at h1 h2 ⊢; linarith
    · rw [if_neg hh] at h1 h2 ⊢; linarith

end SpenceH1
end

-- Adapted from proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1.H2.lean (@MatthewTomas)
section
variable {ι κ : Type*}
/-!
# Seberry–Whiteman Hadamard Family `2 * (5 * 9 ^ m + 1)` (`H2.1`)

We prove `∀ m : ℕ, 1 ≤ m → ∃ M, Hadamard.IsHadamard' (n := 2 * (5 * 9 ^ m + 1)) M`,
which in particular yields the `¬ 8 ∣ m` hypothesis in `H2`.
-/


namespace SeberryWhitemanH2_1
open Matrix
open scoped BigOperators Matrix Kronecker

private lemma isHadamard'_of_int_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (H : Matrix ι ι ℤ)
    (hpm : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let HR : Matrix ι ι ℝ := H.map (Int.cast : ℤ → ℝ)
  let M : Matrix (Fin n) (Fin n) ℝ := (HR.submatrix e e)ᵀ
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rcases hpm (e j) (e i) with h | h <;> simp [M, HR, h]
  · change (HR.submatrix e e) * (HR.submatrix e e)ᵀ = (n : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    have hgramR : HR * HRᵀ = (n : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      have hij := congrArg (fun X : Matrix ι ι ℤ => (X i j : ℝ)) hgram
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
        Int.cast_zero] at hij ⊢
      simpa [HR] using hij
    rw [hgramR]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff, Matrix.natCast_apply]

/- ## Section 1: Basic matrix utilities (`Jmat`, Kronecker, tensor product) -/

private def Jmat (ι : Type*) : Matrix ι ι ℤ := Matrix.of (fun _ _ => 1)

@[simp] private lemma Jmat_apply {ι : Type*} (i j : ι) : Jmat ι i j = 1 := rfl

private lemma Jmat_transpose (ι : Type*) : (Jmat ι)ᵀ = Jmat ι := by
  ext i j; rfl

private lemma Jmat_mul_Jmat (ι : Type*) [Fintype ι] :
    Jmat ι * Jmat ι = (Fintype.card ι : ℤ) • Jmat ι := by
  ext i j
  simp [Matrix.mul_apply, Jmat]

private lemma Jmat_kronecker_Jmat (ι κ : Type*) :
    Jmat ι ⊗ₖ Jmat κ = Jmat (ι × κ) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.kronecker_apply, Jmat]

private lemma one_kronecker_one (ι κ : Type*) [DecidableEq ι] [DecidableEq κ] :
    (1 : Matrix ι ι ℤ) ⊗ₖ (1 : Matrix κ κ ℤ) = (1 : Matrix (ι × κ) (ι × κ) ℤ) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
    simp [Matrix.kronecker_apply, Matrix.one_apply, hi, hj]

private lemma kron_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι ι ℤ) (C D : Matrix κ κ ℤ) :
    (A ⊗ₖ C) * (B ⊗ₖ D) = (A * B) ⊗ₖ (C * D) :=
  (Matrix.mul_kronecker_mul A B C D).symm

private lemma kron_neg_left {ι κ : Type*} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kronecker_apply]

private lemma kron_neg_right {ι κ : Type*} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kronecker_apply]

private lemma kron_sub_left {ι κ : Type*} (A B : Matrix ι ι ℤ) (C : Matrix κ κ ℤ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kronecker_apply, sub_mul]

private lemma kron_sub_right {ι κ : Type*} (A : Matrix ι ι ℤ) (B C : Matrix κ κ ℤ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kronecker_apply, mul_sub]

private lemma kron_smul_left {ι κ : Type*} (c : ℤ) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kronecker_apply, mul_assoc]

private lemma kron_smul_right {ι κ : Type*} (c : ℤ) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kronecker_apply]; ring

private lemma sum_zmod5 {α : Type*} [AddCommMonoid α] (f : ZMod 5 → α) :
    ∑ t : ZMod 5, f t = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma kron_transpose {ι κ : Type*} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rfl

private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; left; rfl
  · right; right; right; right; rfl

private lemma int_mat_cancel_pos {ι κ : Type*} {c : ℤ} (hc : c ≠ 0) {X Y : Matrix ι κ ℤ}
    (h : c • X = c • Y) : X = Y := by
  ext i j
  have hij := congrArg (fun M : Matrix ι κ ℤ => M i j) h
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hc hij

private def tensorProd {κ ι : Type*} [Fintype κ] (T : κ → Matrix ι ι ℤ) :
    Matrix (κ → ι) (κ → ι) ℤ :=
  Matrix.of fun x y => ∏ k : κ, T k (x k) (y k)

@[simp] private lemma tensorProd_apply {κ ι : Type*} [Fintype κ] (T : κ → Matrix ι ι ℤ)
    (x y : κ → ι) : tensorProd T x y = ∏ k : κ, T k (x k) (y k) := rfl

private lemma tensorProd_transpose {κ ι : Type*} [Fintype κ] (T : κ → Matrix ι ι ℤ) :
    (tensorProd T)ᵀ = tensorProd (fun k => (T k)ᵀ) := by
  ext x y; rfl

private lemma tensorProd_mul {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (T₁ T₂ : κ → Matrix ι ι ℤ) :
    tensorProd T₁ * tensorProd T₂ = tensorProd (fun k => T₁ k * T₂ k) := by
  ext x y
  simp only [Matrix.mul_apply, tensorProd_apply]
  have h1 : ∀ z : κ → ι,
      (∏ k : κ, T₁ k (x k) (z k)) * (∏ k : κ, T₂ k (z k) (y k)) =
      ∏ k : κ, T₁ k (x k) (z k) * T₂ k (z k) (y k) := fun z =>
    (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun k z => T₁ k (x k) z * T₂ k z (y k))).symm

private lemma tensorProd_Jmat {κ ι : Type*} [Fintype κ] :
    tensorProd (fun _ : κ => Jmat ι) = Jmat (κ → ι) := by
  ext x y; simp [tensorProd_apply]

/- ## Section 2: `RegularPair` and `ConfCore` structures -/

private structure RegularPair (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) where
  B : Matrix ι ι ℤ
  C : Matrix ι ι ℤ
  hcard : Fintype.card ι = r ^ 2
  hB_pm : ∀ i j, B i j = 1 ∨ B i j = -1
  hC_pm : ∀ i j, C i j = 1 ∨ C i j = -1
  hBB : B * B = Jmat ι
  hCC : C * C = Jmat ι
  hBC : B * C = Jmat ι
  hCB : C * B = Jmat ι
  hBtC : Bᵀ * C = Jmat ι
  hCBt : C * Bᵀ = Jmat ι
  hBJ : B * Jmat ι = (r : ℤ) • Jmat ι
  hJB : Jmat ι * B = (r : ℤ) • Jmat ι
  hCJ : C * Jmat ι = (r : ℤ) • Jmat ι
  hJC : Jmat ι * C = (r : ℤ) • Jmat ι
  hgram : B * Bᵀ + Bᵀ * B + C * Cᵀ + Cᵀ * C = (4 * (r : ℤ) ^ 2) • (1 : Matrix ι ι ℤ)

namespace RegularPair

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (P : RegularPair ι r)

private lemma hBtBt : P.Bᵀ * P.Bᵀ = Jmat ι := by
  have h := congrArg Matrix.transpose P.hBB
  simpa [Matrix.transpose_mul, Jmat_transpose] using h

private lemma hCtCt : P.Cᵀ * P.Cᵀ = Jmat ι := by
  have h := congrArg Matrix.transpose P.hCC
  simpa [Matrix.transpose_mul, Jmat_transpose] using h

private lemma hCtBt : P.Cᵀ * P.Bᵀ = Jmat ι := by
  have h := congrArg Matrix.transpose P.hBC
  simpa [Matrix.transpose_mul, Jmat_transpose] using h

private lemma hBtCt : P.Bᵀ * P.Cᵀ = Jmat ι := by
  have h := congrArg Matrix.transpose P.hCB
  simpa [Matrix.transpose_mul, Jmat_transpose] using h

private lemma hCtB : P.Cᵀ * P.B = Jmat ι := by
  have h := congrArg Matrix.transpose P.hBtC
  simpa [Matrix.transpose_mul, Jmat_transpose] using h

private lemma hBCt : P.B * P.Cᵀ = Jmat ι := by
  have h := congrArg Matrix.transpose P.hCBt
  simpa [Matrix.transpose_mul, Jmat_transpose] using h

private lemma hBtJ : P.Bᵀ * Jmat ι = (r : ℤ) • Jmat ι := by
  rw [← Jmat_transpose, ← Matrix.transpose_mul, P.hJB, Matrix.transpose_smul, Jmat_transpose]

private lemma hJBt : Jmat ι * P.Bᵀ = (r : ℤ) • Jmat ι := by
  rw [← Jmat_transpose, ← Matrix.transpose_mul, P.hBJ, Matrix.transpose_smul, Jmat_transpose]

private lemma hCtJ : P.Cᵀ * Jmat ι = (r : ℤ) • Jmat ι := by
  rw [← Jmat_transpose, ← Matrix.transpose_mul, P.hJC, Matrix.transpose_smul, Jmat_transpose]

private lemma hJCt : Jmat ι * P.Cᵀ = (r : ℤ) • Jmat ι := by
  rw [← Jmat_transpose, ← Matrix.transpose_mul, P.hCJ, Matrix.transpose_smul, Jmat_transpose]

private def CommSign (X : Matrix ι ι ℤ) (σ : ℤ) : Prop :=
  X * P.B = σ • (P.B * X) ∧ X * P.C = σ • (P.C * X)

private lemma commSign_one : P.CommSign (1 : Matrix ι ι ℤ) 1 := by
  simp [CommSign]

private lemma commSign_Jmat : P.CommSign (Jmat ι) 1 := by
  simp [CommSign, P.hBJ, P.hJB, P.hCJ, P.hJC]

private lemma commSign_transpose {X : Matrix ι ι ℤ} {σ : ℤ}
    (hX : Xᵀ = X) (hσ : σ = 1 ∨ σ = -1) (hc : P.CommSign X σ) :
    X * P.Bᵀ = σ • (P.Bᵀ * X) ∧ X * P.Cᵀ = σ • (P.Cᵀ * X) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  constructor
  · have h := congrArg Matrix.transpose hc.1
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, hX] at h
    have h2 := congrArg (fun M => σ • M) h.symm
    simp only [smul_smul, hσ2, one_smul] at h2
    exact h2
  · have h := congrArg Matrix.transpose hc.2
    simp only [Matrix.transpose_mul, Matrix.transpose_smul, hX] at h
    have h2 := congrArg (fun M => σ • M) h.symm
    simp only [smul_smul, hσ2, one_smul] at h2
    exact h2

private def copyR {r' : ℕ} (hr : r = r') : RegularPair ι r' where
  B := P.B
  C := P.C
  hcard := hr ▸ P.hcard
  hB_pm := P.hB_pm
  hC_pm := P.hC_pm
  hBB := P.hBB
  hCC := P.hCC
  hBC := P.hBC
  hCB := P.hCB
  hBtC := P.hBtC
  hCBt := P.hCBt
  hBJ := hr ▸ P.hBJ
  hJB := hr ▸ P.hJB
  hCJ := hr ▸ P.hCJ
  hJC := hr ▸ P.hJC
  hgram := hr ▸ P.hgram

private lemma commSign_copyR {r' : ℕ} (hr : r = r') {X : Matrix ι ι ℤ} {σ : ℤ} :
    (P.copyR hr).CommSign X σ ↔ P.CommSign X σ := Iff.rfl

private def reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    RegularPair κ r where
  B := P.B.submatrix e.symm e.symm
  C := P.C.submatrix e.symm e.symm
  hcard := by rw [← Fintype.card_congr e, P.hcard]
  hB_pm := fun i j => P.hB_pm (e.symm i) (e.symm j)
  hC_pm := fun i j => P.hC_pm (e.symm i) (e.symm j)
  hBB := by rw [Matrix.submatrix_mul_equiv, P.hBB]; rfl
  hCC := by rw [Matrix.submatrix_mul_equiv, P.hCC]; rfl
  hBC := by rw [Matrix.submatrix_mul_equiv, P.hBC]; rfl
  hCB := by rw [Matrix.submatrix_mul_equiv, P.hCB]; rfl
  hBtC := by rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, P.hBtC]; rfl
  hCBt := by rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, P.hCBt]; rfl
  hBJ := by
    have hJ : Jmat κ = (Jmat ι).submatrix e.symm e.symm := rfl
    rw [hJ, Matrix.submatrix_mul_equiv, P.hBJ]; rfl
  hJB := by
    have hJ : Jmat κ = (Jmat ι).submatrix e.symm e.symm := rfl
    rw [hJ, Matrix.submatrix_mul_equiv, P.hJB]; rfl
  hCJ := by
    have hJ : Jmat κ = (Jmat ι).submatrix e.symm e.symm := rfl
    rw [hJ, Matrix.submatrix_mul_equiv, P.hCJ]; rfl
  hJC := by
    have hJ : Jmat κ = (Jmat ι).submatrix e.symm e.symm := rfl
    rw [hJ, Matrix.submatrix_mul_equiv, P.hJC]; rfl
  hgram := by
    have h1 : ∀ X Y : Matrix ι ι ℤ,
        X.submatrix e.symm e.symm * Y.submatrix e.symm e.symm =
        (X * Y).submatrix e.symm e.symm := fun X Y => Matrix.submatrix_mul_equiv X Y _ _ _
    simp only [Matrix.transpose_submatrix, h1]
    have hadd : ∀ X Y : Matrix ι ι ℤ,
        X.submatrix e.symm e.symm + Y.submatrix e.symm e.symm =
        (X + Y).submatrix e.symm e.symm := fun _ _ => rfl
    simp only [hadd, P.hgram]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.symm.injective.eq_iff]

private lemma commSign_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {X : Matrix ι ι ℤ} {σ : ℤ} (h : P.CommSign X σ) :
    (P.reindex e).CommSign (X.submatrix e.symm e.symm) σ := by
  constructor
  · change X.submatrix e.symm e.symm * P.B.submatrix e.symm e.symm =
      σ • (P.B.submatrix e.symm e.symm * X.submatrix e.symm e.symm)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h.1]; rfl
  · change X.submatrix e.symm e.symm * P.C.submatrix e.symm e.symm =
      σ • (P.C.submatrix e.symm e.symm * X.submatrix e.symm e.symm)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h.2]; rfl

end RegularPair

private structure ConfCore (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) where
  A : Matrix ι ι ℤ
  hcard : Fintype.card ι = q
  hdiag : ∀ i, A i i = 0
  hoff : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1
  hsym : Aᵀ = A
  hAJ : A * Jmat ι = 0
  hAA : A * A = (q : ℤ) • (1 : Matrix ι ι ℤ) - Jmat ι

private lemma ConfCore.hJA {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (C : ConfCore ι q) : Jmat ι * C.A = 0 := by
  have h := congrArg Matrix.transpose C.hAJ
  simpa [Matrix.transpose_mul, Jmat_transpose, C.hsym] using h

/- ## Section 3: Order-9 base `(A₁, B₁, C₁)` on `Fin 3 × Fin 3` -/

private def baseA9 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2 = q.2 then 0
    else if p.1 = q.1 ∨ p.2 = q.2 then 1
    else -1

private def baseB9 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ :=
  Matrix.of fun p q => if p.1 + p.2 = q.1 then -1 else 1

private def baseC9 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ :=
  Matrix.of fun p q => if p.1 - p.2 = q.2 then -1 else 1

private def baseConf9 : ConfCore (Fin 3 × Fin 3) 9 where
  A := baseA9
  hcard := by decide
  hdiag := fun p => by simp [baseA9]
  hoff := fun p q hpq => by
    simp only [baseA9, Matrix.of_apply]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1.1 h1.2) hpq
    · left; rfl
    · right; rfl
  hsym := by decide
  hAJ := by decide
  hAA := by decide

private def baseReg9 : RegularPair (Fin 3 × Fin 3) 3 where
  B := baseB9
  C := baseC9
  hcard := by decide
  hB_pm := fun p q => by simp only [baseB9, Matrix.of_apply]; split_ifs <;> tauto
  hC_pm := fun p q => by simp only [baseC9, Matrix.of_apply]; split_ifs <;> tauto
  hBB := by decide
  hCC := by decide
  hBC := by decide
  hCB := by decide
  hBtC := by decide
  hCBt := by decide
  hBJ := by decide
  hJB := by decide
  hCJ := by decide
  hJC := by decide
  hgram := by decide

private lemma base9_anticomm : baseReg9.CommSign baseConf9.A (-1) := by
  constructor <;> decide

/- ## Section 4: Seberry–Whiteman Lemma 2 (`regPair_mul`) -/

private def halfSym (M : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if M i j = M j i then M i j else 0

private def halfSkew (M : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if M i j = M j i then 0 else M i j

private lemma two_smul_halfSym {ι : Type*} (M : Matrix ι ι ℤ)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (2 : ℤ) • halfSym M = M + Mᵀ := by
  ext i j
  simp only [Matrix.smul_apply, halfSym, Matrix.of_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rcases hpm i j with h1 | h1 <;> rcases hpm j i with h2 | h2 <;> simp [h1, h2]

private lemma two_smul_halfSkew {ι : Type*} (M : Matrix ι ι ℤ)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (2 : ℤ) • halfSkew M = M - Mᵀ := by
  ext i j
  simp only [Matrix.smul_apply, halfSkew, Matrix.of_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rcases hpm i j with h1 | h1 <;> rcases hpm j i with h2 | h2 <;> simp [h1, h2]

private def regPair_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {r₁ r₂ : ℕ} (P₁ : RegularPair ι r₁) (P₂ : RegularPair κ r₂) :
    RegularPair (ι × κ) (r₁ * r₂) := by
  let Bp := halfSym P₂.B
  let Bm := halfSkew P₂.B
  let Cp := halfSym P₂.C
  let Cm := halfSkew P₂.C
  let B12 : Matrix (ι × κ) (ι × κ) ℤ := P₁.B ⊗ₖ Bp + P₁.C ⊗ₖ Bm
  let C12 : Matrix (ι × κ) (ι × κ) ℤ := -(P₁.B ⊗ₖ Cm) + P₁.C ⊗ₖ Cp
  have h2Bp : (2 : ℤ) • Bp = P₂.B + P₂.Bᵀ := two_smul_halfSym P₂.B P₂.hB_pm
  have h2Bm : (2 : ℤ) • Bm = P₂.B - P₂.Bᵀ := two_smul_halfSkew P₂.B P₂.hB_pm
  have h2Cp : (2 : ℤ) • Cp = P₂.C + P₂.Cᵀ := two_smul_halfSym P₂.C P₂.hC_pm
  have h2Cm : (2 : ℤ) • Cm = P₂.C - P₂.Cᵀ := two_smul_halfSkew P₂.C P₂.hC_pm
  have h2B12 : (2 : ℤ) • B12 =
      P₁.B ⊗ₖ (P₂.B + P₂.Bᵀ) + P₁.C ⊗ₖ (P₂.B - P₂.Bᵀ) := by
    simp only [B12, smul_add, ← kron_smul_right, h2Bp, h2Bm]
  have h2C12 : (2 : ℤ) • C12 =
      -(P₁.B ⊗ₖ (P₂.C - P₂.Cᵀ)) + P₁.C ⊗ₖ (P₂.C + P₂.Cᵀ) := by
    simp only [C12, smul_add, smul_neg, ← kron_smul_right, h2Cp, h2Cm]
  have h2B12t : (2 : ℤ) • B12ᵀ =
      P₁.Bᵀ ⊗ₖ (P₂.B + P₂.Bᵀ) - P₁.Cᵀ ⊗ₖ (P₂.B - P₂.Bᵀ) := by
    have h := congrArg Matrix.transpose h2B12
    have ht1 : (P₂.B + P₂.Bᵀ)ᵀ = P₂.B + P₂.Bᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    have ht2 : (P₂.B - P₂.Bᵀ)ᵀ = -(P₂.B - P₂.Bᵀ) := by
      rw [Matrix.transpose_sub, Matrix.transpose_transpose]; abel
    simp only [Matrix.transpose_smul, Matrix.transpose_add, kron_transpose,
      ht1, ht2, kron_neg_right] at h
    rw [sub_eq_add_neg]; exact h
  have h2C12t : (2 : ℤ) • C12ᵀ =
      P₁.Bᵀ ⊗ₖ (P₂.C - P₂.Cᵀ) + P₁.Cᵀ ⊗ₖ (P₂.C + P₂.Cᵀ) := by
    have h := congrArg Matrix.transpose h2C12
    have ht1 : (P₂.C + P₂.Cᵀ)ᵀ = P₂.C + P₂.Cᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
    have ht2 : (P₂.C - P₂.Cᵀ)ᵀ = -(P₂.C - P₂.Cᵀ) := by
      rw [Matrix.transpose_sub, Matrix.transpose_transpose]; abel
    simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_neg,
      kron_transpose, ht1, ht2, kron_neg_right, neg_neg] at h
    exact h
  let SB := P₂.B + P₂.Bᵀ
  let DB := P₂.B - P₂.Bᵀ
  let SC := P₂.C + P₂.Cᵀ
  let DC := P₂.C - P₂.Cᵀ
  have hSB_DC : SB * DC = 0 := by
    simp [SB, DC, mul_sub, add_mul, P₂.hBC, P₂.hBCt, P₂.hBtC, P₂.hBtCt]
  have hDB_SC : DB * SC = 0 := by
    simp [DB, SC, mul_add, sub_mul, P₂.hBC, P₂.hBCt, P₂.hBtC, P₂.hBtCt]
  have hDC_SB : DC * SB = 0 := by
    simp [DC, SB, mul_add, sub_mul, P₂.hCB, P₂.hCBt, P₂.hCtB, P₂.hCtBt]
  have hSC_DB : SC * DB = 0 := by
    simp [SC, DB, mul_sub, add_mul, P₂.hCB, P₂.hCBt, P₂.hCtB, P₂.hCtBt]
  have hDB_DC : DB * DC = 0 := by
    simp [DB, DC, mul_sub, sub_mul, P₂.hBC, P₂.hBCt, P₂.hBtC, P₂.hBtCt]
  have hDC_DB : DC * DB = 0 := by
    simp [DC, DB, mul_sub, sub_mul, P₂.hCB, P₂.hCBt, P₂.hCtB, P₂.hCtBt]
  have hSB_SC : SB * SC = (4 : ℤ) • Jmat κ := by
    have h : SB * SC = Jmat κ + Jmat κ + Jmat κ + Jmat κ := by
      simp [SB, SC, mul_add, add_mul, P₂.hBC, P₂.hBCt, P₂.hBtC, P₂.hBtCt, add_assoc]
    rw [h]; ext i j; simp
  have hSC_SB : SC * SB = (4 : ℤ) • Jmat κ := by
    have h : SC * SB = Jmat κ + Jmat κ + Jmat κ + Jmat κ := by
      simp [SC, SB, mul_add, add_mul, P₂.hCB, P₂.hCBt, P₂.hCtB, P₂.hCtBt, add_assoc]
    rw [h]; ext i j; simp
  have hSB_J : SB * Jmat κ = (2 * (r₂ : ℤ)) • Jmat κ := by
    simp only [SB, add_mul, P₂.hBJ, P₂.hBtJ, ← add_smul, two_mul]
  have hJ_SB : Jmat κ * SB = (2 * (r₂ : ℤ)) • Jmat κ := by
    simp only [SB, mul_add, P₂.hJB, P₂.hJBt, ← add_smul, two_mul]
  have hDB_J : DB * Jmat κ = 0 := by simp [DB, sub_mul, P₂.hBJ, P₂.hBtJ]
  have hJ_DB : Jmat κ * DB = 0 := by simp [DB, mul_sub, P₂.hJB, P₂.hJBt]
  have hSC_J : SC * Jmat κ = (2 * (r₂ : ℤ)) • Jmat κ := by
    simp only [SC, add_mul, P₂.hCJ, P₂.hCtJ, ← add_smul, two_mul]
  have hJ_SC : Jmat κ * SC = (2 * (r₂ : ℤ)) • Jmat κ := by
    simp only [SC, mul_add, P₂.hJC, P₂.hJCt, ← add_smul, two_mul]
  have hDC_J : DC * Jmat κ = 0 := by simp [DC, sub_mul, P₂.hCJ, P₂.hCtJ]
  have hJ_DC : Jmat κ * DC = 0 := by simp [DC, mul_sub, P₂.hJC, P₂.hJCt]
  have hSB2_DC2 : SB * SB - DC * DC = (4 * (r₂ : ℤ) ^ 2) • (1 : Matrix κ κ ℤ) := by
    have h1 : SB * SB = Jmat κ + P₂.B * P₂.Bᵀ + P₂.Bᵀ * P₂.B + Jmat κ := by
      simp only [SB, add_mul, mul_add, P₂.hBB, P₂.hBtBt]; abel
    have h2 : DC * DC = Jmat κ - P₂.C * P₂.Cᵀ - P₂.Cᵀ * P₂.C + Jmat κ := by
      simp only [DC, sub_mul, mul_sub, P₂.hCC, P₂.hCtCt]; abel
    rw [h1, h2, ← P₂.hgram]
    abel
  have hSC2_DB2 : SC * SC - DB * DB = (4 * (r₂ : ℤ) ^ 2) • (1 : Matrix κ κ ℤ) := by
    have h1 : SC * SC = Jmat κ + P₂.C * P₂.Cᵀ + P₂.Cᵀ * P₂.C + Jmat κ := by
      simp only [SC, add_mul, mul_add, P₂.hCC, P₂.hCtCt]; abel
    have h2 : DB * DB = Jmat κ - P₂.B * P₂.Bᵀ - P₂.Bᵀ * P₂.B + Jmat κ := by
      simp only [DB, sub_mul, mul_sub, P₂.hBB, P₂.hBtBt]; abel
    rw [h1, h2, ← P₂.hgram]
    abel
  refine
    { B := B12
      C := C12
      hcard := by rw [Fintype.card_prod, P₁.hcard, P₂.hcard]; ring
      hB_pm := by
        intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [B12, Bp, Bm, halfSym, halfSkew, Matrix.add_apply, Matrix.kronecker_apply,
          Matrix.of_apply]
        by_cases h : P₂.B j₁ j₂ = P₂.B j₂ j₁
        · rw [if_pos h, if_pos h, mul_zero, add_zero]
          rcases P₁.hB_pm i₁ i₂ with h1 | h1 <;> rcases P₂.hB_pm j₁ j₂ with h2 | h2 <;>
            simp [h1, h2]
        · rw [if_neg h, if_neg h, mul_zero, zero_add]
          rcases P₁.hC_pm i₁ i₂ with h1 | h1 <;> rcases P₂.hB_pm j₁ j₂ with h2 | h2 <;>
            simp [h1, h2]
      hC_pm := by
        intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [C12, Cp, Cm, halfSym, halfSkew, Matrix.add_apply, Matrix.neg_apply,
          Matrix.kronecker_apply, Matrix.of_apply]
        by_cases h : P₂.C j₁ j₂ = P₂.C j₂ j₁
        · rw [if_pos h, if_pos h, mul_zero, neg_zero, zero_add]
          rcases P₁.hC_pm i₁ i₂ with h1 | h1 <;> rcases P₂.hC_pm j₁ j₂ with h2 | h2 <;>
            simp [h1, h2]
        · rw [if_neg h, if_neg h, mul_zero, add_zero]
          rcases P₁.hB_pm i₁ i₂ with h1 | h1 <;> rcases P₂.hC_pm j₁ j₂ with h2 | h2 <;>
            simp [h1, h2]
      hBB := by
        apply int_mat_cancel_pos (c := 4) (by norm_num)
        have h : (4 : ℤ) • (B12 * B12) = ((2 : ℤ) • B12) * ((2 : ℤ) • B12) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        rw [h, h2B12]
        change (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) * (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) = (4 : ℤ) • Jmat (ι × κ)
        simp only [add_mul, mul_add, kron_mul, P₁.hBB, P₁.hBC, P₁.hCB, P₁.hCC]
        rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, ← Matrix.kronecker_add]
        have hsum : SB * SB + DB * SB + (SB * DB + DB * DB) = (4 : ℤ) • Jmat κ := by
          have hfac : SB * SB + DB * SB + (SB * DB + DB * DB) = (SB + DB) * (SB + DB) := by
            noncomm_ring
          rw [hfac, show SB + DB = (2 : ℤ) • P₂.B by ext i j; simp [SB, DB]; ring,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, P₂.hBB]; norm_num
        rw [hsum, kron_smul_right, Jmat_kronecker_Jmat]
      hCC := by
        apply int_mat_cancel_pos (c := 4) (by norm_num)
        have h : (4 : ℤ) • (C12 * C12) = ((2 : ℤ) • C12) * ((2 : ℤ) • C12) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        rw [h, h2C12]
        change (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) * (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) =
          (4 : ℤ) • Jmat (ι × κ)
        simp only [add_mul, mul_add, neg_mul, mul_neg, neg_neg, kron_mul,
          P₁.hBB, P₁.hBC, P₁.hCB, P₁.hCC]
        simp only [← kron_neg_right, ← Matrix.kronecker_add]
        have hsum : -(-(DC * DC) + SC * DC) + (-(DC * SC) + SC * SC) = (4 : ℤ) • Jmat κ := by
          have hfac : -(-(DC * DC) + SC * DC) + (-(DC * SC) + SC * SC) = (SC - DC) * (SC - DC) := by
            noncomm_ring
          rw [hfac, show SC - DC = (2 : ℤ) • P₂.Cᵀ by ext i j; simp [SC, DC]; ring,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, P₂.hCtCt]; norm_num
        rw [hsum, kron_smul_right, Jmat_kronecker_Jmat]
      hBC := by
        apply int_mat_cancel_pos (c := 4) (by norm_num)
        have h : (4 : ℤ) • (B12 * C12) = ((2 : ℤ) • B12) * ((2 : ℤ) • C12) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        rw [h, h2B12, h2C12]
        change (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) * (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) =
          (4 : ℤ) • Jmat (ι × κ)
        simp only [add_mul, mul_add, mul_neg, kron_mul, P₁.hBB, P₁.hBC, P₁.hCB, P₁.hCC,
          hSB_DC, hDB_DC, hDB_SC, hSB_SC, Matrix.kronecker_zero, neg_zero, zero_add, add_zero,
          kron_smul_right, Jmat_kronecker_Jmat]
      hCB := by
        apply int_mat_cancel_pos (c := 4) (by norm_num)
        have h : (4 : ℤ) • (C12 * B12) = ((2 : ℤ) • C12) * ((2 : ℤ) • B12) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        rw [h, h2C12, h2B12]
        change (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) * (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) =
          (4 : ℤ) • Jmat (ι × κ)
        simp only [add_mul, mul_add, neg_mul, kron_mul, P₁.hBB, P₁.hBC, P₁.hCB, P₁.hCC,
          hDC_SB, hDC_DB, hSC_DB, hSC_SB, Matrix.kronecker_zero, neg_zero, zero_add, add_zero,
          kron_smul_right, Jmat_kronecker_Jmat]
      hBtC := by
        apply int_mat_cancel_pos (c := 4) (by norm_num)
        have h : (4 : ℤ) • (B12ᵀ * C12) = ((2 : ℤ) • B12ᵀ) * ((2 : ℤ) • C12) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        rw [h, h2B12t, h2C12]
        change (P₁.Bᵀ ⊗ₖ SB - P₁.Cᵀ ⊗ₖ DB) * (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) =
          (4 : ℤ) • Jmat (ι × κ)
        simp only [sub_mul, mul_add, mul_neg, kron_mul, P₁.hBtC,
          hSB_DC, hDB_DC, hDB_SC, hSB_SC, Matrix.kronecker_zero, neg_zero, zero_add, sub_zero,
          kron_smul_right, Jmat_kronecker_Jmat]
      hCBt := by
        apply int_mat_cancel_pos (c := 4) (by norm_num)
        have h : (4 : ℤ) • (C12 * B12ᵀ) = ((2 : ℤ) • C12) * ((2 : ℤ) • B12ᵀ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        rw [h, h2C12, h2B12t]
        change (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) * (P₁.Bᵀ ⊗ₖ SB - P₁.Cᵀ ⊗ₖ DB) =
          (4 : ℤ) • Jmat (ι × κ)
        simp only [add_mul, mul_sub, neg_mul, kron_mul, P₁.hCBt,
          hDC_SB, hDC_DB, hSC_DB, hSC_SB, Matrix.kronecker_zero, neg_zero, sub_zero, zero_add,
          kron_smul_right, Jmat_kronecker_Jmat]
      hBJ := by
        apply int_mat_cancel_pos (c := 2) (by norm_num)
        rw [← Matrix.smul_mul, h2B12, ← Jmat_kronecker_Jmat]
        change (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) * (Jmat ι ⊗ₖ Jmat κ) = _
        simp only [add_mul, kron_mul, P₁.hBJ, hSB_J, hDB_J, Matrix.kronecker_zero, add_zero,
          kron_smul_left, kron_smul_right, smul_smul, Nat.cast_mul]
        rw [Jmat_kronecker_Jmat]; congr 1; ring
      hJB := by
        apply int_mat_cancel_pos (c := 2) (by norm_num)
        rw [← Matrix.mul_smul, h2B12, ← Jmat_kronecker_Jmat]
        change (Jmat ι ⊗ₖ Jmat κ) * (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) = _
        simp only [mul_add, kron_mul, P₁.hJB, hJ_SB, hJ_DB, Matrix.kronecker_zero, add_zero,
          kron_smul_left, kron_smul_right, smul_smul, Nat.cast_mul]
        rw [Jmat_kronecker_Jmat]; congr 1; ring
      hCJ := by
        apply int_mat_cancel_pos (c := 2) (by norm_num)
        rw [← Matrix.smul_mul, h2C12, ← Jmat_kronecker_Jmat]
        change (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) * (Jmat ι ⊗ₖ Jmat κ) = _
        simp only [add_mul, neg_mul, kron_mul, P₁.hCJ, hSC_J, hDC_J, Matrix.kronecker_zero,
          neg_zero, zero_add, kron_smul_left, kron_smul_right,
          smul_smul, Nat.cast_mul]
        rw [Jmat_kronecker_Jmat]; congr 1; ring
      hJC := by
        apply int_mat_cancel_pos (c := 2) (by norm_num)
        rw [← Matrix.mul_smul, h2C12, ← Jmat_kronecker_Jmat]
        change (Jmat ι ⊗ₖ Jmat κ) * (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) = _
        simp only [mul_add, mul_neg, kron_mul, P₁.hJC, hJ_SC, hJ_DC, Matrix.kronecker_zero,
          neg_zero, zero_add, kron_smul_left, kron_smul_right,
          smul_smul, Nat.cast_mul]
        rw [Jmat_kronecker_Jmat]; congr 1; ring
      hgram := by
        apply int_mat_cancel_pos (c := 4) (by norm_num)
        have h4 : ∀ X Y : Matrix (ι × κ) (ι × κ) ℤ,
            (4 : ℤ) • (X * Y) = ((2 : ℤ) • X) * ((2 : ℤ) • Y) := fun X Y => by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        simp only [smul_add, h4, h2B12, h2B12t, h2C12, h2C12t]
        change
          (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) * (P₁.Bᵀ ⊗ₖ SB - P₁.Cᵀ ⊗ₖ DB) +
          (P₁.Bᵀ ⊗ₖ SB - P₁.Cᵀ ⊗ₖ DB) * (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) +
          (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) * (P₁.Bᵀ ⊗ₖ DC + P₁.Cᵀ ⊗ₖ SC) +
          (P₁.Bᵀ ⊗ₖ DC + P₁.Cᵀ ⊗ₖ SC) * (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) = _
        have hBBt :
            (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) * (P₁.Bᵀ ⊗ₖ SB - P₁.Cᵀ ⊗ₖ DB) +
            (P₁.Bᵀ ⊗ₖ SB - P₁.Cᵀ ⊗ₖ DB) * (P₁.B ⊗ₖ SB + P₁.C ⊗ₖ DB) =
            (P₁.B * P₁.Bᵀ + P₁.Bᵀ * P₁.B) ⊗ₖ (SB * SB) -
            (P₁.C * P₁.Cᵀ + P₁.Cᵀ * P₁.C) ⊗ₖ (DB * DB) := by
          simp only [add_mul, sub_mul, mul_add, mul_sub, kron_mul,
            P₁.hBCt, P₁.hCBt, P₁.hBtC, P₁.hCtB, Matrix.add_kronecker]
          abel
        have hCCt :
            (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) * (P₁.Bᵀ ⊗ₖ DC + P₁.Cᵀ ⊗ₖ SC) +
            (P₁.Bᵀ ⊗ₖ DC + P₁.Cᵀ ⊗ₖ SC) * (-(P₁.B ⊗ₖ DC) + P₁.C ⊗ₖ SC) =
            -(P₁.B * P₁.Bᵀ + P₁.Bᵀ * P₁.B) ⊗ₖ (DC * DC) +
            (P₁.C * P₁.Cᵀ + P₁.Cᵀ * P₁.C) ⊗ₖ (SC * SC) := by
          simp only [add_mul, mul_add, neg_mul, mul_neg, kron_mul,
            P₁.hBCt, P₁.hCBt, P₁.hBtC, P₁.hCtB, Matrix.add_kronecker, kron_neg_left]
          abel
        rw [add_assoc, hCCt, ← add_assoc, hBBt]
        have hcomb :
            ((P₁.B * P₁.Bᵀ + P₁.Bᵀ * P₁.B) ⊗ₖ (SB * SB) -
              (P₁.C * P₁.Cᵀ + P₁.Cᵀ * P₁.C) ⊗ₖ (DB * DB)) +
            (-(P₁.B * P₁.Bᵀ + P₁.Bᵀ * P₁.B) ⊗ₖ (DC * DC) +
              (P₁.C * P₁.Cᵀ + P₁.Cᵀ * P₁.C) ⊗ₖ (SC * SC)) =
            (P₁.B * P₁.Bᵀ + P₁.Bᵀ * P₁.B) ⊗ₖ (SB * SB - DC * DC) +
            (P₁.C * P₁.Cᵀ + P₁.Cᵀ * P₁.C) ⊗ₖ (SC * SC - DB * DB) := by
          simp only [kron_sub_right, kron_neg_left]
          abel
        rw [add_assoc, hcomb, hSB2_DC2, hSC2_DB2, ← Matrix.add_kronecker]
        have hsum1 : (P₁.B * P₁.Bᵀ + P₁.Bᵀ * P₁.B) + (P₁.C * P₁.Cᵀ + P₁.Cᵀ * P₁.C) =
            (4 * (r₁ : ℤ) ^ 2) • (1 : Matrix ι ι ℤ) := by
          rw [← P₁.hgram]; abel
        rw [hsum1, kron_smul_left, kron_smul_right, one_kronecker_one,
          smul_smul, smul_smul, Nat.cast_mul]
        congr 1; ring }

private lemma regPair_mul_commSign
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {r₁ r₂ : ℕ} (P₁ : RegularPair ι r₁) (P₂ : RegularPair κ r₂)
    {X₁ : Matrix ι ι ℤ} {X₂ : Matrix κ κ ℤ} {σ₁ σ₂ : ℤ}
    (hX₂_sym : X₂ᵀ = X₂) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h1 : P₁.CommSign X₁ σ₁) (h2 : P₂.CommSign X₂ σ₂) :
    (regPair_mul P₁ P₂).CommSign (X₁ ⊗ₖ X₂) (σ₁ * σ₂) := by
  have h2t := P₂.commSign_transpose hX₂_sym hσ₂ h2
  have h2Bp : (2 : ℤ) • halfSym P₂.B = P₂.B + P₂.Bᵀ := two_smul_halfSym P₂.B P₂.hB_pm
  have h2Bm : (2 : ℤ) • halfSkew P₂.B = P₂.B - P₂.Bᵀ := two_smul_halfSkew P₂.B P₂.hB_pm
  have h2Cp : (2 : ℤ) • halfSym P₂.C = P₂.C + P₂.Cᵀ := two_smul_halfSym P₂.C P₂.hC_pm
  have h2Cm : (2 : ℤ) • halfSkew P₂.C = P₂.C - P₂.Cᵀ := two_smul_halfSkew P₂.C P₂.hC_pm
  constructor
  · apply int_mat_cancel_pos (c := 2) (by norm_num)
    have hL : (2 : ℤ) • ((X₁ ⊗ₖ X₂) * (regPair_mul P₁ P₂).B) =
        (X₁ ⊗ₖ X₂) * (P₁.B ⊗ₖ (P₂.B + P₂.Bᵀ) + P₁.C ⊗ₖ (P₂.B - P₂.Bᵀ)) := by
      rw [← Matrix.mul_smul]
      congr 1
      simp only [regPair_mul, smul_add, ← kron_smul_right, h2Bp, h2Bm]
    have hR : (2 : ℤ) • ((σ₁ * σ₂) • ((regPair_mul P₁ P₂).B * (X₁ ⊗ₖ X₂))) =
        (σ₁ * σ₂) • ((P₁.B ⊗ₖ (P₂.B + P₂.Bᵀ) + P₁.C ⊗ₖ (P₂.B - P₂.Bᵀ)) * (X₁ ⊗ₖ X₂)) := by
      rw [smul_comm, ← Matrix.smul_mul]
      congr 2
      simp only [regPair_mul, smul_add, ← kron_smul_right, h2Bp, h2Bm]
    rw [hL, hR]
    simp only [mul_add, add_mul, kron_mul, h1.1, h1.2, h2.1, h2t.1, mul_sub, sub_mul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    ring
  · apply int_mat_cancel_pos (c := 2) (by norm_num)
    have hL : (2 : ℤ) • ((X₁ ⊗ₖ X₂) * (regPair_mul P₁ P₂).C) =
        (X₁ ⊗ₖ X₂) * (-(P₁.B ⊗ₖ (P₂.C - P₂.Cᵀ)) + P₁.C ⊗ₖ (P₂.C + P₂.Cᵀ)) := by
      rw [← Matrix.mul_smul]
      congr 1
      simp only [regPair_mul, smul_add, smul_neg, ← kron_smul_right, h2Cp, h2Cm]
    have hR : (2 : ℤ) • ((σ₁ * σ₂) • ((regPair_mul P₁ P₂).C * (X₁ ⊗ₖ X₂))) =
        (σ₁ * σ₂) • ((-(P₁.B ⊗ₖ (P₂.C - P₂.Cᵀ)) + P₁.C ⊗ₖ (P₂.C + P₂.Cᵀ)) * (X₁ ⊗ₖ X₂)) := by
      rw [smul_comm, ← Matrix.smul_mul]
      congr 2
      simp only [regPair_mul, smul_add, smul_neg, ← kron_smul_right, h2Cp, h2Cm]
    rw [hL, hR]
    simp only [mul_add, add_mul, mul_neg, neg_mul, kron_mul, h1.1, h1.2, h2.2, h2t.2, mul_sub, sub_mul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
    ring

/- ## Section 5: Tensor power of `RegularPair` -/

private def finProdEquiv (ι : Type*) (n : ℕ) :
    (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by ext <;> simp

private lemma tensorProd_fin_succ {ι : Type*} {n : ℕ} (T : Fin (n + 1) → Matrix ι ι ℤ) :
    tensorProd T =
      (T 0 ⊗ₖ tensorProd (fun i : Fin n => T i.succ)).submatrix
        (finProdEquiv ι n) (finProdEquiv ι n) := by
  ext x y
  simp [tensorProd_apply, Matrix.submatrix_apply, Matrix.kronecker_apply, finProdEquiv,
    Fin.prod_univ_succ]

private lemma prod_pm_one {κ : Type*} [Fintype κ] (σ : κ → ℤ) (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    (∏ k : κ, σ k) = 1 ∨ (∏ k : κ, σ k) = -1 := by
  classical
  have h : ∀ s : Finset κ, (∏ k ∈ s, σ k) = 1 ∨ (∏ k ∈ s, σ k) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => left; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hσ a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
  exact h Finset.univ

private lemma regPair_fin_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (P : RegularPair ι r) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ Q : RegularPair (Fin n → ι) (r ^ n),
        ∀ (T : Fin n → Matrix ι ι ℤ) (σ : Fin n → ℤ),
          (∀ k, (T k)ᵀ = T k) →
          (∀ k, σ k = 1 ∨ σ k = -1) →
          (∀ k, P.CommSign (T k) (σ k)) →
          Q.CommSign (tensorProd T) (∏ k : Fin n, σ k) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      let e : ι ≃ (Fin 1 → ι) :=
        { toFun := fun a _ => a
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => by ext i; fin_cases i; rfl }
      refine ⟨(P.reindex e).copyR (pow_one r).symm, ?_⟩
      intro T σ _ _ hcomm
      rw [RegularPair.commSign_copyR]
      have hT : tensorProd T = (T 0).submatrix e.symm e.symm := by
        ext x y; simp [tensorProd_apply, e]
      rw [hT, Fin.prod_univ_one]
      exact P.commSign_reindex e (hcomm 0)
    | succ k =>
      obtain ⟨Qk, hQk⟩ := ih (Nat.succ_pos k)
      let e := (finProdEquiv ι (k + 1)).symm
      let Q := ((regPair_mul P Qk).reindex e).copyR (pow_succ' r (k + 1)).symm
      refine ⟨Q, ?_⟩
      intro T σ hsym hpm hcomm
      rw [RegularPair.commSign_copyR]
      have hT : tensorProd T =
          (T 0 ⊗ₖ tensorProd (fun i : Fin (k + 1) => T i.succ)).submatrix e.symm e.symm :=
        tensorProd_fin_succ T
      rw [hT, Fin.prod_univ_succ]
      apply (regPair_mul P Qk).commSign_reindex e
      apply regPair_mul_commSign P Qk
      · rw [tensorProd_transpose]
        congr 1; funext i; exact hsym i.succ
      · exact prod_pm_one (fun i : Fin (k + 1) => σ i.succ) (fun i => hpm i.succ)
      · exact hcomm 0
      · exact hQk (fun i => T i.succ) (fun i => σ i.succ)
          (fun i => hsym i.succ) (fun i => hpm i.succ) (fun i => hcomm i.succ)

private def finEquivZMod (s : ℕ) [NeZero s] : Fin s ≃ ZMod s where
  toFun i := (i.val : ZMod s)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private lemma regPair_zmod_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (P : RegularPair ι r) (s : ℕ) [NeZero s] :
    ∃ Q : RegularPair (ZMod s → ι) (r ^ s),
      ∀ (T : ZMod s → Matrix ι ι ℤ) (σ : ZMod s → ℤ),
        (∀ k, (T k)ᵀ = T k) →
        (∀ k, σ k = 1 ∨ σ k = -1) →
        (∀ k, P.CommSign (T k) (σ k)) →
        Q.CommSign (tensorProd T) (∏ k : ZMod s, σ k) := by
  have hs : 1 ≤ s := Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨Qfin, hQfin⟩ := regPair_fin_pow P s hs
  let e : (Fin s → ι) ≃ (ZMod s → ι) := Equiv.arrowCongr (finEquivZMod s) (Equiv.refl ι)
  refine ⟨Qfin.reindex e, ?_⟩
  intro T σ hsym hpm hcomm
  let Tf : Fin s → Matrix ι ι ℤ := fun i => T (finEquivZMod s i)
  let σf : Fin s → ℤ := fun i => σ (finEquivZMod s i)
  have hT : tensorProd T = (tensorProd Tf).submatrix e.symm e.symm := by
    ext x y
    change ∏ k : ZMod s, T k (x k) (y k) =
      ∏ i : Fin s, T (finEquivZMod s i) (x (finEquivZMod s i)) (y (finEquivZMod s i))
    exact (Equiv.prod_comp (finEquivZMod s) (fun k => T k (x k) (y k))).symm
  have hprod : (∏ k : ZMod s, σ k) = ∏ i : Fin s, σf i :=
    (Equiv.prod_comp (finEquivZMod s) σ).symm
  rw [hT, hprod]
  exact Qfin.commSign_reindex e (hQfin Tf σf (fun i => hsym _) (fun i => hpm _) (fun i => hcomm _))

/- ## Section 6: 2×2 transfer matrix lemma -/

private def matMS (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; q, 0]
private def matME (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![q - 1, 1; q, 0]
private def vecU (q : ℤ) : Fin 2 → ℤ := ![-1, q]

private lemma matMS_mulVec (q : ℤ) : (matMS q).mulVec (vecU q) = (-1 : ℤ) • vecU q := by
  ext i; fin_cases i <;> simp [matMS, vecU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma matME_mulVec (q : ℤ) : (matME q).mulVec (vecU q) = (-1 : ℤ) • vecU q := by
  ext i; fin_cases i <;> simp [matME, vecU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma list_prod_mulVec (q : ℤ) (L : List (Matrix (Fin 2) (Fin 2) ℤ))
    (hL : ∀ M ∈ L, M = matMS q ∨ M = matME q) :
    L.prod.mulVec (vecU q) = ((-1 : ℤ) ^ L.length) • vecU q := by
  induction L with
  | nil => simp
  | cons M L ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ', ← Matrix.mulVec_mulVec]
    rw [ih (fun X hX => hL X (List.mem_cons_of_mem M hX)), Matrix.mulVec_smul]
    rcases hL M (List.mem_cons_self ..) with rfl | rfl
    · rw [matMS_mulVec, smul_smul]; ring_nf
    · rw [matME_mulVec, smul_smul]; ring_nf

private lemma trace_mul_matMS (q : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.trace (X * matMS q) = (X.mulVec (vecU q)) 0 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, matMS, vecU, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private lemma list_prod_trace_eq (q : ℤ) (L : List (Matrix (Fin 2) (Fin 2) ℤ))
    (hL : ∀ M ∈ L, M = matMS q ∨ M = matME q) (hmem : matMS q ∈ L) :
    Matrix.trace L.prod = (-1 : ℤ) ^ L.length := by
  rcases List.append_of_mem hmem with ⟨L₁, L₂, rfl⟩
  have hrot : Matrix.trace (L₁ ++ matMS q :: L₂).prod =
      Matrix.trace ((L₂ ++ L₁).prod * matMS q) := by
    simp only [List.prod_append, List.prod_cons]
    rw [Matrix.trace_mul_comm, mul_assoc, Matrix.trace_mul_comm]
  rw [hrot, trace_mul_matMS]
  have hsub : ∀ M ∈ L₂ ++ L₁, M = matMS q ∨ M = matME q := by
    intro M hM
    apply hL
    simp only [List.mem_append, List.mem_cons] at hM ⊢
    tauto
  rw [list_prod_mulVec q (L₂ ++ L₁) hsub]
  simp only [Pi.smul_apply, smul_eq_mul, vecU, Matrix.cons_val_zero, List.length_append,
    List.length_cons]
  have hlen : L₁.length + (L₂.length + 1) = (L₂.length + L₁.length) + 1 := by omega
  rw [hlen, pow_succ]

private lemma list_ofFn_prod_apply :
    ∀ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) ℤ) (a b : Fin 2),
      ((List.ofFn F).prod) a b =
        ∑ p : Fin (n + 1) → Fin 2,
          if p 0 = a ∧ p (Fin.last n) = b then
            ∏ i : Fin n, F i (p i.castSucc) (p i.succ)
          else 0 := by
  intro n
  induction n with
  | zero =>
    intro F a b
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, Fin.last_zero, Fin.prod_univ_zero]
    let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
      { toFun := fun p => p 0
        invFun := fun c _ => c
        left_inv := fun p => by ext i; fin_cases i; rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e.symm]
    by_cases hab : a = b
    · subst hab; simp [e]
    · simp only [hab, ↓reduceIte, e, Equiv.coe_fn_symm_mk]
      exact (Finset.sum_eq_zero fun x _ => if_neg (fun h => hab (h.1.symm.trans h.2))).symm
  | succ m ih =>
    intro F a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih (fun i : Fin m => F i.succ)]
    have hsum :
        (∑ c : Fin 2, F 0 a c *
          ∑ p : Fin (m + 1) → Fin 2,
            if p 0 = c ∧ p (Fin.last m) = b then
              ∏ i : Fin m, F i.succ (p i.castSucc) (p i.succ)
            else 0) =
        ∑ p : Fin (m + 1) → Fin 2,
          if p (Fin.last m) = b then
            F 0 a (p 0) * ∏ i : Fin m, F i.succ (p i.castSucc) (p i.succ)
          else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpb : p (Fin.last m) = b
      · simp [hpb]
      · simp [hpb]
    rw [hsum]
    let e : (Fin (m + 2) → Fin 2) ≃ Fin 2 × (Fin (m + 1) → Fin 2) :=
      finProdEquiv (Fin 2) (m + 1)
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hfirst : ∀ x : Fin 2,
        (∑ p : Fin (m + 1) → Fin 2,
          if e.symm (x, p) 0 = a ∧ e.symm (x, p) (Fin.last (m + 1)) = b then
            ∏ i : Fin (m + 1), F i (e.symm (x, p) i.castSucc) (e.symm (x, p) i.succ)
          else 0) =
        if x = a then
          ∑ p : Fin (m + 1) → Fin 2,
            if p (Fin.last m) = b then
              F 0 a (p 0) * ∏ i : Fin m, F i.succ (p i.castSucc) (p i.succ)
            else 0
        else 0 := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun p _ => ?_
        have h0 : e.symm (x, p) 0 = x := by simp [e, finProdEquiv]
        have hlast : e.symm (x, p) (Fin.last (m + 1)) = p (Fin.last m) := by
          rw [← Fin.succ_last]; simp [e, finProdEquiv]
        rw [h0, hlast]
        simp only [true_and]
        split_ifs with hpb
        · rw [Fin.prod_univ_succ]
          congr 1
        · rfl
      · simp only [hxa, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ => ?_
        have h0 : e.symm (x, p) 0 = x := by simp [e, finProdEquiv]
        simp [h0, hxa]
    simp_rw [hfirst]
    simp

private lemma trace_ofFn_eq_zmod_sum {s : ℕ} [NeZero s]
    (T : ZMod s → Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix.trace (List.ofFn (fun i : Fin s => T (finEquivZMod s i))).prod =
      ∑ b : ZMod s → Fin 2, ∏ k : ZMod s, T k (b (k - 1)) (b k) := by
  simp only [Matrix.trace, Matrix.diag, list_ofFn_prod_apply]
  rw [Finset.sum_comm]
  have hcollapse :
      (∑ p : Fin (s + 1) → Fin 2,
        ∑ a : Fin 2,
          if p 0 = a ∧ p (Fin.last s) = a then
            ∏ i : Fin s, T (finEquivZMod s i) (p i.castSucc) (p i.succ)
          else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (s + 1) → Fin 2 => p 0 = p (Fin.last s)),
        ∏ i : Fin s, T (finEquivZMod s i) (p i.castSucc) (p i.succ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p 0 = p (Fin.last s)
    · rw [if_pos h]
      have : (∑ a : Fin 2, if p 0 = a ∧ p (Fin.last s) = a then
          ∏ i : Fin s, T (finEquivZMod s i) (p i.castSucc) (p i.succ) else 0) =
          ∑ a : Fin 2, if a = p 0 then
          ∏ i : Fin s, T (finEquivZMod s i) (p i.castSucc) (p i.succ) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = p 0 <;> simp [ha, h, eq_comm]
      rw [this, Finset.sum_ite_eq']
      simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h (h1.trans h2.symm)
  rw [hcollapse]
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  refine Finset.sum_bij (fun p _ => fun k : ZMod s => p ((finEquivZMod s).symm k).succ)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ 0 = p₁ (Fin.last s) := (Finset.mem_filter.mp hp₁).2
    have hp₂' : p₂ 0 = p₂ (Fin.last s) := (Finset.mem_filter.mp hp₂).2
    have hsucc : ∀ i : Fin s, p₁ i.succ = p₂ i.succ := by
      intro i
      have h := congrFun heq (finEquivZMod s i)
      simpa using h
    funext j
    refine Fin.cases ?_ (fun i => hsucc i) j
    rw [hp₁', hp₂']
    have hlast : Fin.last s = (⟨s - 1, by omega⟩ : Fin s).succ := by
      ext; simp [Fin.last]; omega
    rw [hlast]
    exact hsucc ⟨s - 1, by omega⟩
  · intro b _
    let p : Fin (s + 1) → Fin 2 := Fin.cases (b (-1)) (fun i => b (finEquivZMod s i))
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hlast : Fin.last s = (⟨s - 1, by omega⟩ : Fin s).succ := by
        ext; simp [Fin.last]; omega
      rw [hlast]
      simp only [p, Fin.cases_zero, Fin.cases_succ]
      congr 1
      have hneg : (-1 : ZMod s) = ((s - 1 : ℕ) : ZMod s) := by
        have h1 : ((s - 1 : ℕ) : ZMod s) + ((1 : ℕ) : ZMod s) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hs_pos, ZMod.natCast_self]
        rw [Nat.cast_one] at h1
        exact (eq_neg_of_add_eq_zero_left h1).symm
      rw [hneg]; rfl
    · funext k
      simp [p]
  · intro p hp
    have hp' : p 0 = p (Fin.last s) := (Finset.mem_filter.mp hp).2
    rw [← Equiv.prod_comp (finEquivZMod s)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      have h0 : finEquivZMod s 0 - 1 = finEquivZMod s ⟨s - 1, by omega⟩ := by
        show ((0 : ℕ) : ZMod s) - 1 = ((s - 1 : ℕ) : ZMod s)
        rw [Nat.cast_zero, zero_sub]
        have h1 : ((s - 1 : ℕ) : ZMod s) + ((1 : ℕ) : ZMod s) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hs_pos, ZMod.natCast_self]
        rw [Nat.cast_one] at h1
        exact (eq_neg_of_add_eq_zero_left h1).symm
      rw [h0, Equiv.symm_apply_apply]
      have hlast : (⟨s - 1, by omega⟩ : Fin s).succ = Fin.last s := by
        ext; simp [Fin.last]; omega
      rw [hlast, ← hp']; rfl
    · have hprev : finEquivZMod s i - 1 = finEquivZMod s ⟨i.val - 1, by omega⟩ := by
        show ((i.val : ℕ) : ZMod s) - 1 = ((i.val - 1 : ℕ) : ZMod s)
        have h1 : ((i.val - 1 : ℕ) : ZMod s) + ((1 : ℕ) : ZMod s) = ((i.val : ℕ) : ZMod s) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
        rw [Nat.cast_one] at h1
        exact sub_eq_of_eq_add h1.symm
      rw [hprev, Equiv.symm_apply_apply]
      congr 1
      ext; simp; omega

/- ## Section 7: Turyn odd-power theorem (`turyn_odd_pow`) -/

private def GStrings (s : ℕ) [NeZero s] : Finset (ZMod s → Fin 3) :=
  Finset.univ.filter (fun g => ∀ k : ZMod s, g k = 1 ↔ g (k + 1) = 2)

private lemma gstring_card_one_eq_two {s : ℕ} [NeZero s] {g : ZMod s → Fin 3}
    (hg : g ∈ GStrings s) :
    (Finset.univ.filter (fun k : ZMod s => g k = 1)).card =
      (Finset.univ.filter (fun k : ZMod s => g k = 2)).card := by
  have hg' := (Finset.mem_filter.mp hg).2
  refine Finset.card_bij (fun k _ => k + 1) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (hg' k).mp hk
  · intro k₁ _ k₂ _ h; exact add_right_cancel h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k - 1, ?_, sub_add_cancel k 1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hg' (k - 1)).mpr (by simpa using hk)

private lemma gstring_odd_zeros {s : ℕ} [NeZero s] (hs : Odd s) {g : ZMod s → Fin 3}
    (hg : g ∈ GStrings s) :
    Odd (Finset.univ.filter (fun k : ZMod s => g k = 0)).card := by
  let S0 := Finset.univ.filter (fun k : ZMod s => g k = 0)
  let S1 := Finset.univ.filter (fun k : ZMod s => g k = 1)
  let S2 := Finset.univ.filter (fun k : ZMod s => g k = 2)
  have hunion : Finset.univ = (S0 ∪ S1) ∪ S2 := by
    ext k
    simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    rcases fin3_cases (g k) with h | h | h <;> simp [h]
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]; intro k _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_filter]; intro k _ h0 h2; rw [h0] at h2; exact absurd h2 (by decide)
    · rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
  have hcard : s = S0.card + S1.card + S2.card :=
    calc s = (Finset.univ : Finset (ZMod s)).card := (ZMod.card s).symm
      _ = ((S0 ∪ S1) ∪ S2).card := by rw [hunion]
      _ = S0.card + S1.card + S2.card := by
          rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  have h12 : S1.card = S2.card := gstring_card_one_eq_two hg
  rcases hs with ⟨m, hm⟩
  refine ⟨m - S1.card, ?_⟩
  change S0.card = 2 * (m - S1.card) + 1
  omega

private lemma gstring_exists_zero {s : ℕ} [NeZero s] (hs : Odd s) {g : ZMod s → Fin 3}
    (hg : g ∈ GStrings s) : ∃ k : ZMod s, g k = 0 := by
  have hodd := gstring_odd_zeros hs hg
  have hne : (Finset.univ.filter (fun k : ZMod s => g k = 0)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hodd
    exact Nat.not_odd_zero hodd
  rcases hne with ⟨k, hk⟩
  exact ⟨k, (Finset.mem_filter.mp hk).2⟩

private lemma gstring_sign_prod {s : ℕ} [NeZero s] (hs : Odd s) {g : ZMod s → Fin 3}
    (hg : g ∈ GStrings s) :
    (∏ k : ZMod s, if g k = 0 then (-1 : ℤ) else 1) = -1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  exact (gstring_odd_zeros hs hg).neg_one_pow

private lemma gstring_no_02_eq {s : ℕ} [NeZero s] (hs : Odd s)
    {g₁ g₂ : ZMod s → Fin 3} (hg₁ : g₁ ∈ GStrings s) (hg₂ : g₂ ∈ GStrings s)
    (hno : ∀ k : ZMod s, ¬ (g₁ k = 0 ∧ g₂ k = 2) ∧ ¬ (g₁ k = 2 ∧ g₂ k = 0)) :
    g₁ = g₂ := by
  have h1 := (Finset.mem_filter.mp hg₁).2
  have h2 := (Finset.mem_filter.mp hg₂).2
  by_contra hne
  have hex : ∃ k₀ : ZMod s, g₁ k₀ ≠ g₂ k₀ := by
    by_contra hall; push_neg at hall; exact hne (funext hall)
  rcases hex with ⟨k₀, hk₀⟩
  have hstep : ∀ k : ZMod s, g₁ k ≠ g₂ k →
      (g₁ (k + 1) = 1 ∧ g₂ (k + 1) = 2) ∨ (g₁ (k + 1) = 2 ∧ g₂ (k + 1) = 1) := by
    intro k hk
    have hnk := hno k
    have h12_or : g₁ k = 1 ∨ g₂ k = 1 := by
      have ha : g₁ k = 0 ∨ g₁ k = 1 ∨ g₁ k = 2 := fin3_cases (g₁ k)
      have hb : g₂ k = 0 ∨ g₂ k = 1 ∨ g₂ k = 2 := fin3_cases (g₂ k)
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
      · exact absurd (ha.trans hb.symm) hk
      · exact Or.inr hb
      · exact absurd ⟨ha, hb⟩ hnk.1
      · exact Or.inl ha
      · exact absurd (ha.trans hb.symm) hk
      · exact Or.inl ha
      · exact absurd ⟨ha, hb⟩ hnk.2
      · exact Or.inr hb
      · exact absurd (ha.trans hb.symm) hk
    rcases h12_or with hg1 | hg2
    · have hg2_ne : g₂ k ≠ 1 := fun h => hk (hg1.trans h.symm)
      have h1_next : g₁ (k + 1) = 2 := (h1 k).mp hg1
      have h2_next_ne2 : g₂ (k + 1) ≠ 2 := fun h => hg2_ne ((h2 k).mpr h)
      have h2_next_ne0 : g₂ (k + 1) ≠ 0 := fun h => (hno (k + 1)).2 ⟨h1_next, h⟩
      have h2_next : g₂ (k + 1) = 1 := by
        rcases fin3_cases (g₂ (k + 1)) with hx | hx | hx
        · exact absurd hx h2_next_ne0
        · exact hx
        · exact absurd hx h2_next_ne2
      right; exact ⟨h1_next, h2_next⟩
    · have hg1_ne : g₁ k ≠ 1 := fun h => hk (h.trans hg2.symm)
      have h2_next : g₂ (k + 1) = 2 := (h2 k).mp hg2
      have h1_next_ne2 : g₁ (k + 1) ≠ 2 := fun h => hg1_ne ((h1 k).mpr h)
      have h1_next_ne0 : g₁ (k + 1) ≠ 0 := fun h => (hno (k + 1)).1 ⟨h, h2_next⟩
      have h1_next : g₁ (k + 1) = 1 := by
        rcases fin3_cases (g₁ (k + 1)) with hx | hx | hx
        · exact absurd hx h1_next_ne0
        · exact hx
        · exact absurd hx h1_next_ne2
      left; exact ⟨h1_next, h2_next⟩
  have hind : ∀ j : ℕ, 1 ≤ j →
      (g₁ (k₀ + (j : ZMod s)) = 1 ∧ g₂ (k₀ + (j : ZMod s)) = 2) ∨
      (g₁ (k₀ + (j : ZMod s)) = 2 ∧ g₂ (k₀ + (j : ZMod s)) = 1) := by
    intro j hj
    induction j with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simpa using hstep k₀ hk₀
      | succ t =>
        have hprev := ih (Nat.succ_pos t)
        have hne' : g₁ (k₀ + ((t + 1 : ℕ) : ZMod s)) ≠ g₂ (k₀ + ((t + 1 : ℕ) : ZMod s)) := by
          rcases hprev with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> decide
        have hs' := hstep (k₀ + ((t + 1 : ℕ) : ZMod s)) hne'
        have hidx : k₀ + ((t + 1 : ℕ) : ZMod s) + 1 = k₀ + ((t + 2 : ℕ) : ZMod s) := by
          push_cast; ring
        rwa [hidx] at hs'
  obtain ⟨kz, hkz⟩ := gstring_exists_zero hs hg₁
  let j : ℕ := (kz - k₀).val + s
  have hj1 : 1 ≤ j := by
    have : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
    omega
  have hkz_eq : k₀ + (j : ZMod s) = kz := by
    simp only [j, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero,
      add_sub_cancel]
  have hres := hind j hj1
  rw [hkz_eq, hkz] at hres
  rcases hres with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

private lemma gstring_unique_cover {ι : Type*} [DecidableEq ι] {s : ℕ} [NeZero s]
    (x y : ZMod s → ι) (hxy : x ≠ y) :
    ∃! g : ZMod s → Fin 3,
      g ∈ GStrings s ∧ ∀ k : ZMod s, (g k = 0 → x k ≠ y k) ∧ (g k = 1 → x k = y k) := by
  have hex0 : ∃ k₀ : ZMod s, x k₀ ≠ y k₀ := by
    by_contra hall; push_neg at hall; exact hxy (funext hall)
  have hex_back : ∀ k : ZMod s, ∃ j : ℕ, x (k - (j : ZMod s)) ≠ y (k - (j : ZMod s)) := by
    intro k
    rcases hex0 with ⟨k₀, hk₀⟩
    refine ⟨(k - k₀).val, ?_⟩
    simpa [ZMod.natCast_zmod_val, sub_sub_cancel] using hk₀
  let b : ZMod s → ℕ := fun k => Nat.find (hex_back k)
  have hb_spec : ∀ k : ZMod s, x (k - (b k : ZMod s)) ≠ y (k - (b k : ZMod s)) :=
    fun k => Nat.find_spec (hex_back k)
  have hb_min : ∀ k : ZMod s, ∀ j < b k, x (k - (j : ZMod s)) = y (k - (j : ZMod s)) := by
    intro k j hj
    by_contra hne
    exact Nat.find_min (hex_back k) hj hne
  have hb_zero_iff : ∀ k : ZMod s, b k = 0 ↔ x k ≠ y k := by
    intro k
    constructor
    · intro h0
      have h := hb_spec k
      simpa [h0] using h
    · intro hne
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex_back k) (by simpa using hne))
  have hb_eq_step : ∀ k : ZMod s, x k = y k → b k = b (k - 1) + 1 := by
    intro k hkx
    have hpos : 0 < b k := Nat.pos_of_ne_zero (fun h0 => (hb_zero_iff k).mp h0 hkx)
    have hle1 : b (k - 1) ≤ b k - 1 := by
      apply Nat.find_min' (hex_back (k - 1))
      have hsub : k - 1 - ((b k - 1 : ℕ) : ZMod s) = k - (b k : ZMod s) := by
        rw [sub_sub, ← Nat.cast_one, ← Nat.cast_add, add_comm 1, Nat.sub_add_cancel hpos]
      rw [hsub]
      exact hb_spec k
    have hle2 : b k ≤ b (k - 1) + 1 := by
      apply Nat.find_min' (hex_back k)
      have hsub : k - ((b (k - 1) + 1 : ℕ) : ZMod s) = (k - 1) - (b (k - 1) : ZMod s) := by
        rw [Nat.cast_add, Nat.cast_one, sub_sub, add_comm (b (k - 1) : ZMod s) 1, ← sub_sub]
      rw [hsub]
      exact hb_spec (k - 1)
    omega
  let g0 : ZMod s → Fin 3 := fun k =>
    if Odd (b k) then 1 else if Odd (b (k - 1)) then 2 else 0
  have hg0_mem : g0 ∈ GStrings s := by
    simp only [GStrings, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k
    have hnext_even : Odd (b k) → ¬ Odd (b (k + 1)) := by
      intro hodd
      by_cases hkx : x (k + 1) = y (k + 1)
      · have hstep := hb_eq_step (k + 1) hkx
        rw [add_sub_cancel_right] at hstep
        rw [hstep]
        rcases hodd with ⟨m, hm⟩
        rw [hm]
        intro ⟨t, ht⟩; omega
      · have h0 : b (k + 1) = 0 := (hb_zero_iff (k + 1)).mpr hkx
        rw [h0]; exact Nat.not_odd_zero
    simp only [g0, add_sub_cancel_right]
    by_cases hodd : Odd (b k)
    · have hne := hnext_even hodd
      simp [hodd, hne]
    · simp only [hodd, ↓reduceIte]
      by_cases hodd1 : Odd (b (k + 1)) <;> simp [hodd1]
      · by_cases hprev : Odd (b (k - 1)) <;> simp [hprev]
      · by_cases hprev : Odd (b (k - 1)) <;> simp [hprev]
  have hg0_ok : ∀ k : ZMod s, (g0 k = 0 → x k ≠ y k) ∧ (g0 k = 1 → x k = y k) := by
    intro k
    constructor
    · intro h0
      by_contra hkx
      have hstep := hb_eq_step k hkx
      simp only [g0] at h0
      by_cases hodd : Odd (b k)
      · simp [hodd] at h0
      · have hodd_prev : Odd (b (k - 1)) := by
          have : ¬ Even (b (k - 1)) := by
            rintro ⟨m, hm⟩
            apply hodd
            refine ⟨m, ?_⟩; omega
          exact Nat.not_even_iff_odd.mp this
        simp [hodd, hodd_prev] at h0
    · intro h1
      have hodd : Odd (b k) := by
        by_contra hno
        simp only [g0, hno, ↓reduceIte] at h1
        split_ifs at h1 <;> exact absurd h1 (by decide)
      by_contra hne
      have h0 : b k = 0 := (hb_zero_iff k).mpr hne
      rw [h0] at hodd
      exact Nat.not_odd_zero hodd
  refine ⟨g0, ⟨hg0_mem, hg0_ok⟩, ?_⟩
  intro g ⟨hg_mem, hg_ok⟩
  have h1 := (Finset.mem_filter.mp hg_mem).2
  have h2 := (Finset.mem_filter.mp hg0_mem).2
  by_cases heq_some : ∃ m : ZMod s, g m = g0 m
  · rcases heq_some with ⟨m, hm⟩
    have hstep : ∀ k : ZMod s, g k = g0 k → g (k + 1) = g0 (k + 1) := by
      intro k hk
      have hiff2 : g (k + 1) = 2 ↔ g0 (k + 1) = 2 := by
        rw [← h1 k, ← h2 k, hk]
      by_cases h2k : g (k + 1) = 2
      · rw [h2k, (hiff2.mp h2k)]
      · have h2k0 : g0 (k + 1) ≠ 2 := fun h => h2k (hiff2.mpr h)
        by_cases hxy1 : x (k + 1) = y (k + 1)
        · have hg_ne0 : g (k + 1) ≠ 0 := fun h => (hg_ok (k + 1)).1 h hxy1
          have hg0_ne0 : g0 (k + 1) ≠ 0 := fun h => (hg0_ok (k + 1)).1 h hxy1
          have hg1 : g (k + 1) = 1 := by
            rcases fin3_cases (g (k + 1)) with hx | hx | hx
            · exact absurd hx hg_ne0
            · exact hx
            · exact absurd hx h2k
          have hg01 : g0 (k + 1) = 1 := by
            rcases fin3_cases (g0 (k + 1)) with hx | hx | hx
            · exact absurd hx hg0_ne0
            · exact hx
            · exact absurd hx h2k0
          rw [hg1, hg01]
        · have hg_ne1 : g (k + 1) ≠ 1 := fun h => hxy1 ((hg_ok (k + 1)).2 h)
          have hg0_ne1 : g0 (k + 1) ≠ 1 := fun h => hxy1 ((hg0_ok (k + 1)).2 h)
          have hg0' : g (k + 1) = 0 := by
            rcases fin3_cases (g (k + 1)) with hx | hx | hx
            · exact hx
            · exact absurd hx hg_ne1
            · exact absurd hx h2k
          have hg00 : g0 (k + 1) = 0 := by
            rcases fin3_cases (g0 (k + 1)) with hx | hx | hx
            · exact hx
            · exact absurd hx hg0_ne1
            · exact absurd hx h2k0
          rw [hg0', hg00]
    have hind : ∀ j : ℕ, g (m + (j : ZMod s)) = g0 (m + (j : ZMod s)) := by
      intro j
      induction j with
      | zero => simpa using hm
      | succ t ih =>
        simpa [Nat.cast_add, add_assoc] using hstep (m + (t : ZMod s)) ih
    funext k
    have hk := hind (k - m).val
    simpa [ZMod.natCast_zmod_val, add_sub_cancel] using hk
  · exfalso
    push_neg at heq_some
    rcases hex0 with ⟨k₀, hk₀⟩
    have hback : ∀ k : ZMod s,
        (g k = 2 ∧ g0 k ≠ 2) ∨ (g k ≠ 2 ∧ g0 k = 2) →
        x (k - 1) = y (k - 1) ∧
          ((g (k - 1) = 2 ∧ g0 (k - 1) ≠ 2) ∨ (g (k - 1) ≠ 2 ∧ g0 (k - 1) = 2)) := by
      intro k hk
      rcases hk with ⟨hg2, hg0n2⟩ | ⟨hgn2, hg02⟩
      · have hg_p1 : g (k - 1) = 1 := (h1 (k - 1)).mpr (by simpa using hg2)
        have hxy_p : x (k - 1) = y (k - 1) := (hg_ok (k - 1)).2 hg_p1
        have hg0_ne0 : g0 (k - 1) ≠ 0 := fun h => (hg0_ok (k - 1)).1 h hxy_p
        have hg0_ne1 : g0 (k - 1) ≠ 1 := fun h => hg0n2 (by simpa using (h2 (k - 1)).mp h)
        have hg0_p2 : g0 (k - 1) = 2 := by
          rcases fin3_cases (g0 (k - 1)) with hx | hx | hx
          · exact absurd hx hg0_ne0
          · exact absurd hx hg0_ne1
          · exact hx
        exact ⟨hxy_p, Or.inr ⟨by rw [hg_p1]; decide, hg0_p2⟩⟩
      · have hg0_p1 : g0 (k - 1) = 1 := (h2 (k - 1)).mpr (by simpa using hg02)
        have hxy_p : x (k - 1) = y (k - 1) := (hg0_ok (k - 1)).2 hg0_p1
        have hg_ne0 : g (k - 1) ≠ 0 := fun h => (hg_ok (k - 1)).1 h hxy_p
        have hg_ne1 : g (k - 1) ≠ 1 := fun h => hgn2 (by simpa using (h1 (k - 1)).mp h)
        have hg_p2 : g (k - 1) = 2 := by
          rcases fin3_cases (g (k - 1)) with hx | hx | hx
          · exact absurd hx hg_ne0
          · exact absurd hx hg_ne1
          · exact hx
        exact ⟨hxy_p, Or.inl ⟨hg_p2, by rw [hg0_p1]; decide⟩⟩
    have hbase : (g k₀ = 2 ∧ g0 k₀ ≠ 2) ∨ (g k₀ ≠ 2 ∧ g0 k₀ = 2) := by
      have hg_ne1 : g k₀ ≠ 1 := fun h => hk₀ ((hg_ok k₀).2 h)
      have hg0_ne1 : g0 k₀ ≠ 1 := fun h => hk₀ ((hg0_ok k₀).2 h)
      have hne0 := heq_some k₀
      rcases fin3_cases (g k₀) with ha | ha | ha <;>
        rcases fin3_cases (g0 k₀) with hb | hb | hb <;> simp_all
    have hind : ∀ j : ℕ, 1 ≤ j →
        x (k₀ - (j : ZMod s)) = y (k₀ - (j : ZMod s)) ∧
        ((g (k₀ - (j : ZMod s)) = 2 ∧ g0 (k₀ - (j : ZMod s)) ≠ 2) ∨
         (g (k₀ - (j : ZMod s)) ≠ 2 ∧ g0 (k₀ - (j : ZMod s)) = 2)) := by
      intro j hj
      induction j with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hback k₀ hbase
        | succ t =>
          have hprev := (ih (Nat.succ_pos t)).2
          have hres := hback (k₀ - ((t + 1 : ℕ) : ZMod s)) hprev
          have hidx : k₀ - ((t + 1 : ℕ) : ZMod s) - 1 = k₀ - ((t + 2 : ℕ) : ZMod s) := by
            push_cast; ring
          rwa [hidx] at hres
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (NeZero.ne s)
    have hcontra := (hind s hs1).1
    simp only [ZMod.natCast_self, sub_zero] at hcontra
    exact hk₀ hcontra

private lemma transfer_gstring_sum {s : ℕ} [NeZero s] (q : ℤ)
    (P : ZMod s → Prop) [DecidablePred P] (hP : ∃ k : ZMod s, P k) :
    (∑ g ∈ GStrings s,
      ∏ k : ZMod s,
        if g k = 0 then (if P k then (-1 : ℤ) else q - 1)
        else if g k = 1 then (if P k then 0 else 1)
        else q) = (-1 : ℤ) ^ s := by
  let T : ZMod s → Matrix (Fin 2) (Fin 2) ℤ := fun k => if P k then matMS q else matME q
  have h1 :
      (∑ g ∈ GStrings s,
        ∏ k : ZMod s,
          if g k = 0 then (if P k then (-1 : ℤ) else q - 1)
          else if g k = 1 then (if P k then 0 else 1)
          else q) =
      ∑ b : ZMod s → Fin 2, ∏ k : ZMod s, T k (b (k - 1)) (b k) := by
    let ValidB : Finset (ZMod s → Fin 2) :=
      Finset.univ.filter (fun b => ∀ k : ZMod s, ¬ (b (k - 1) = 1 ∧ b k = 1))
    have hsplit :
        (∑ b : ZMod s → Fin 2, ∏ k : ZMod s, T k (b (k - 1)) (b k)) =
        ∑ b ∈ ValidB, ∏ k : ZMod s, T k (b (k - 1)) (b k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hb
      · rfl
      · push_neg at hb
        rcases hb with ⟨k, hk1, hk2⟩
        refine Finset.prod_eq_zero (f := fun k => T k (b (k - 1)) (b k)) (Finset.mem_univ k) ?_
        simp only [T, hk1, hk2]
        split_ifs <;> simp [matMS, matME]
    rw [hsplit]
    refine Finset.sum_bij (fun g _ => fun k => if g k = 1 then 1 else 0) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [ValidB, Finset.mem_filter, Finset.mem_univ, true_and]
      have hg' := (Finset.mem_filter.mp hg).2
      intro k ⟨h1, h2⟩
      have hg1 : g (k - 1) = 1 := by
        by_contra hne; simp [hne] at h1
      have hg2 : g k = 1 := by
        by_contra hne; simp [hne] at h2
      have hgk2 : g k = 2 := by simpa using (hg' (k - 1)).mp hg1
      rw [hg2] at hgk2
      exact absurd hgk2 (by decide)
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1' := (Finset.mem_filter.mp hg₁).2
      have h2' := (Finset.mem_filter.mp hg₂).2
      have hiff1 : ∀ k, g₁ k = 1 ↔ g₂ k = 1 := by
        intro k
        have hk := congrFun heq k
        by_cases ha : g₁ k = 1 <;> by_cases hb : g₂ k = 1 <;> simp_all
      have hiff2 : ∀ k, g₁ k = 2 ↔ g₂ k = 2 := by
        intro k
        have ha := h1' (k - 1)
        have hb := h2' (k - 1)
        simp only [sub_add_cancel] at ha hb
        rw [← ha, ← hb, hiff1]
      funext k
      rcases fin3_cases (g₁ k) with ha | ha | ha <;>
        rcases fin3_cases (g₂ k) with hb | hb | hb
      · rw [ha, hb]
      · exact absurd ((hiff1 k).mpr hb) (by rw [ha]; decide)
      · exact absurd ((hiff2 k).mpr hb) (by rw [ha]; decide)
      · exact absurd ((hiff1 k).mp ha) (by rw [hb]; decide)
      · rw [ha, hb]
      · exact absurd ((hiff1 k).mp ha) (by rw [hb]; decide)
      · exact absurd ((hiff2 k).mp ha) (by rw [hb]; decide)
      · exact absurd ((hiff2 k).mp ha) (by rw [hb]; decide)
      · rw [ha, hb]
    · intro b hb
      have hb' := (Finset.mem_filter.mp hb).2
      let g : ZMod s → Fin 3 := fun k => if b k = 1 then 1 else if b (k - 1) = 1 then 2 else 0
      refine ⟨g, ?_, ?_⟩
      · simp only [GStrings, Finset.mem_filter, Finset.mem_univ, true_and]
        intro k
        simp only [g, add_sub_cancel_right]
        by_cases hbk : b k = 1
        · have hbnext : b (k + 1) ≠ 1 := fun h => hb' (k + 1) ⟨by simpa using hbk, h⟩
          simp [hbk, hbnext]
        · simp only [hbk, ↓reduceIte]
          by_cases hbnext : b (k + 1) = 1 <;> simp [hbnext]
          · by_cases hbp : b (k - 1) = 1 <;> simp [hbp]
          · by_cases hbp : b (k - 1) = 1 <;> simp [hbp]
      · funext k
        simp only [g]
        rcases fin2_cases (b k) with hbk | hbk
        · by_cases hbp : b (k - 1) = 1 <;> simp [hbk, hbp]
        · simp [hbk]
    · intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      refine Finset.prod_congr rfl fun k _ => ?_
      have hprev : g (k - 1) = 1 ↔ g k = 2 := by
        simpa using hg' (k - 1)
      rcases fin3_cases (g k) with hgk | hgk | hgk
      · have hne : g (k - 1) ≠ 1 := fun h => by rw [hgk] at hprev; exact absurd (hprev.mp h) (by decide)
        simp [T, hgk, hne]; split_ifs <;> simp [matMS, matME]
      · have hne : g (k - 1) ≠ 1 := fun h => by rw [hgk] at hprev; exact absurd (hprev.mp h) (by decide)
        simp [T, hgk, hne]; split_ifs <;> simp [matMS, matME]
      · have heq1 : g (k - 1) = 1 := hprev.mpr hgk
        simp [T, hgk, heq1]; split_ifs <;> simp [matMS, matME]
  rw [h1, ← trace_ofFn_eq_zmod_sum T]
  let L := List.ofFn (fun i : Fin s => T (finEquivZMod s i))
  have hlen : L.length = s := List.length_ofFn
  have htr : Matrix.trace L.prod = (-1 : ℤ) ^ L.length := by
    apply list_prod_trace_eq q L
    · intro M hM
      rw [List.mem_ofFn] at hM
      rcases hM with ⟨i, rfl⟩
      simp only [T]
      split_ifs <;> tauto
    · rw [List.mem_ofFn]
      rcases hP with ⟨k₀, hk₀⟩
      refine ⟨(finEquivZMod s).symm k₀, ?_⟩
      simp [T, hk₀]
  rwa [hlen] at htr

private lemma turyn_odd_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (C0 : ConfCore ι (r ^ 2)) (P0 : RegularPair ι r) (hanti : P0.CommSign C0.A (-1))
    (s : ℕ) [NeZero s] (hs : Odd s) :
    ∃ (Cs : ConfCore (ZMod s → ι) ((r ^ s) ^ 2)) (Ps : RegularPair (ZMod s → ι) (r ^ s)),
      Ps.CommSign Cs.A (-1) := by
  obtain ⟨Ps, hPs⟩ := regPair_zmod_pow P0 s
  let matOf : Fin 3 → Matrix ι ι ℤ := fun c =>
    if c = 0 then C0.A else if c = 1 then (1 : Matrix ι ι ℤ) else Jmat ι
  let M : (ZMod s → Fin 3) → Matrix (ZMod s → ι) (ZMod s → ι) ℤ := fun g =>
    tensorProd (fun k => matOf (g k))
  let W : Matrix (ZMod s → ι) (ZMod s → ι) ℤ := ∑ g ∈ GStrings s, M g
  have hmatOf_sym : ∀ c : Fin 3, (matOf c)ᵀ = matOf c := by
    intro c; fin_cases c <;> simp [matOf, C0.hsym, Jmat_transpose]
  have hM_sym : ∀ g, (M g)ᵀ = M g := by
    intro g
    simp only [M, tensorProd_transpose]
    congr 1; funext k; exact hmatOf_sym (g k)
  have hW_sym : Wᵀ = W := by
    simp only [W, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun g _ => hM_sym g
  have hM_J : ∀ g ∈ GStrings s, M g * Jmat (ZMod s → ι) = 0 := by
    intro g hg
    rw [← tensorProd_Jmat, tensorProd_mul]
    obtain ⟨k₀, hk₀⟩ := gstring_exists_zero hs hg
    ext x y
    simp only [tensorProd_apply, Matrix.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    simp [matOf, hk₀, C0.hAJ]
  have hW_J : W * Jmat (ZMod s → ι) = 0 := by
    simp only [W, Finset.sum_mul]
    exact Finset.sum_eq_zero fun g hg => hM_J g hg
  have hM_comm : ∀ g ∈ GStrings s, Ps.CommSign (M g) (-1) := by
    intro g hg
    have h := hPs (fun k => matOf (g k)) (fun k => if g k = 0 then (-1 : ℤ) else 1)
      (fun k => hmatOf_sym (g k))
      (fun k => by split_ifs <;> tauto)
      (fun k => by
        rcases fin3_cases (g k) with hc | hc | hc
        · rw [hc]; simpa [matOf] using hanti
        · rw [hc]; simpa [matOf] using P0.commSign_one
        · rw [hc]; simpa [matOf] using P0.commSign_Jmat)
    rwa [gstring_sign_prod hs hg] at h
  have hW_comm : Ps.CommSign W (-1) := by
    constructor
    · simp only [W, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g hg => (hM_comm g hg).1
    · simp only [W, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g hg => (hM_comm g hg).2
  have hW_diag : ∀ x, W x x = 0 := by
    intro x
    simp only [W, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun g hg => ?_
    obtain ⟨k₀, hk₀⟩ := gstring_exists_zero hs hg
    simp only [M, tensorProd_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [matOf, hk₀, C0.hdiag])
  have hW_off : ∀ x y, x ≠ y → W x y = 1 ∨ W x y = -1 := by
    intro x y hxy
    obtain ⟨g0, ⟨hg0_mem, hg0_ok⟩, hg0_uniq⟩ := gstring_unique_cover x y hxy
    have hzero : ∀ g ∈ GStrings s, g ≠ g0 → M g x y = 0 := by
      intro g hg hne
      by_contra hnz
      have hok : ∀ k, (g k = 0 → x k ≠ y k) ∧ (g k = 1 → x k = y k) := by
        intro k
        have hfk : matOf (g k) (x k) (y k) ≠ 0 := by
          intro h0
          exact hnz (Finset.prod_eq_zero (Finset.mem_univ k) h0)
        constructor
        · intro h0 heq
          apply hfk; simp [matOf, h0, heq, C0.hdiag]
        · intro h1
          by_contra hne'
          apply hfk; simp [matOf, h1, Matrix.one_apply, hne']
      exact hne (hg0_uniq g ⟨hg, hok⟩)
    have hWeq : W x y = M g0 x y := by
      simp only [W, Matrix.sum_apply]
      rw [Finset.sum_eq_single g0 hzero (fun h => absurd hg0_mem h)]
    rw [hWeq]
    apply prod_pm_one
    intro k
    dsimp only
    rcases fin3_cases (g0 k) with hc | hc | hc
    · rw [hc]; simp only [matOf, ↓reduceIte]
      exact C0.hoff (x k) (y k) ((hg0_ok k).1 hc)
    · rw [hc]; left; simp [matOf, Matrix.one_apply, (hg0_ok k).2 hc]
    · rw [hc]; left; simp [matOf]
  have hM_mul_zero : ∀ g₁ ∈ GStrings s, ∀ g₂ ∈ GStrings s, g₁ ≠ g₂ → M g₁ * M g₂ = 0 := by
    intro g₁ hg₁ g₂ hg₂ hne
    have hex02 : ∃ k : ZMod s, (g₁ k = 0 ∧ g₂ k = 2) ∨ (g₁ k = 2 ∧ g₂ k = 0) := by
      by_contra hall
      push_neg at hall
      exact hne (gstring_no_02_eq hs hg₁ hg₂
        (fun k => ⟨fun ⟨ha, hb⟩ => (hall k).1 ha hb, fun ⟨ha, hb⟩ => (hall k).2 ha hb⟩))
    rcases hex02 with ⟨k₀, h02⟩
    rw [tensorProd_mul]
    ext x y
    simp only [tensorProd_apply, Matrix.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    rcases h02 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [matOf, ha, hb, C0.hAJ]
    · simp [matOf, ha, hb, C0.hJA]
  have hcard_s : Fintype.card (ZMod s → ι) = (r ^ s) ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, C0.hcard]
    ring
  have hW_sq : W * W = (((r ^ s) ^ 2 : ℕ) : ℤ) • (1 : Matrix (ZMod s → ι) (ZMod s → ι) ℤ) -
      Jmat (ZMod s → ι) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        ↓reduceIte, smul_eq_mul, mul_one, Jmat_apply]
      have hterm : ∀ z : ZMod s → ι, W x z * W z x = if z = x then 0 else 1 := by
        intro z
        have hsym_xz : W z x = W x z := by
          have := congrArg (fun M : Matrix _ _ ℤ => M x z) hW_sym
          simpa [Matrix.transpose_apply] using this
        rw [hsym_xz]
        by_cases hz : z = x
        · subst hz; simp [hW_diag]
        · simp only [hz, ↓reduceIte]
          rcases hW_off x z (Ne.symm hz) with h | h <;> simp [h]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_ne : (Finset.univ.filter (fun z : ZMod s → ι => ¬ z = x)).card =
          Fintype.card (ZMod s → ι) - 1 := by
        have h1 : (Finset.univ.filter (fun z : ZMod s → ι => z ≠ x)) = Finset.univ.erase x := by
          ext z; simp [Finset.mem_erase]
        change (Finset.univ.filter (fun z : ZMod s → ι => z ≠ x)).card = _
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      rw [hcard_ne, hcard_s]
      have hpos : 1 ≤ (r ^ s) ^ 2 := by
        have h1 : 1 ≤ Fintype.card (ZMod s → ι) := Fintype.card_pos_iff.mpr ⟨x⟩
        omega
      omega
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hxy, ↓reduceIte,
        smul_eq_mul, mul_zero, Jmat_apply, zero_sub]
      have hW2 : W * W = ∑ g ∈ GStrings s, M g * M g := by
        simp only [W, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ hg₁ => ?_
        rw [Finset.sum_eq_single g₁]
        · intro g₂ hg₂ hne; exact hM_mul_zero g₂ hg₂ g₁ hg₁ hne
        · intro h; exact absurd hg₁ h
      rw [hW2, Matrix.sum_apply]
      have hM2 : ∀ g ∈ GStrings s,
          (M g * M g) x y = ∏ k : ZMod s,
            if g k = 0 then (if x k ≠ y k then (-1 : ℤ) else ((r ^ 2 : ℕ) : ℤ) - 1)
            else if g k = 1 then (if x k ≠ y k then 0 else 1)
            else ((r ^ 2 : ℕ) : ℤ) := by
        intro g _
        simp only [M, tensorProd_mul, tensorProd_apply]
        refine Finset.prod_congr rfl fun k _ => ?_
        rcases fin3_cases (g k) with hc | hc | hc
        · rw [hc]
          simp only [matOf, ↓reduceIte, C0.hAA, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul, Jmat_apply]
          by_cases hk : x k = y k <;> simp [hk]
        · rw [hc]
          simp only [matOf, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, mul_one,
            Matrix.one_apply]
          by_cases hk : x k = y k <;> simp [hk]
        · rw [hc]
          simp only [matOf, Fin.reduceEq, ↓reduceIte, Jmat_mul_Jmat, C0.hcard, Matrix.smul_apply,
            Jmat_apply, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hM2]
      have hexP : ∃ k : ZMod s, x k ≠ y k := by
        by_contra hall; push_neg at hall; exact hxy (funext hall)
      rw [transfer_gstring_sum ((r ^ 2 : ℕ) : ℤ) (fun k => x k ≠ y k) hexP]
      exact hs.neg_one_pow
  refine ⟨⟨W, hcard_s, hW_diag, hW_off, hW_sym, hW_J, hW_sq⟩, Ps, hW_comm⟩

/- ## Section 8: Belevitch squaring (`confCore_square`) -/

private lemma confCore_square {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (C0 : ConfCore ι (r ^ 2)) (P0 : RegularPair ι r) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hcomm : P0.CommSign C0.A ε) :
    ∃ (C2 : ConfCore (ι × ι) ((r * r) ^ 2)) (P2 : RegularPair (ι × ι) (r * r)),
      P2.CommSign C2.A 1 := by
  let A2 : Matrix (ι × ι) (ι × ι) ℤ :=
    C0.A ⊗ₖ C0.A + (1 : Matrix ι ι ℤ) ⊗ₖ Jmat ι - Jmat ι ⊗ₖ (1 : Matrix ι ι ℤ)
  let P2 := regPair_mul P0 P0
  have hcard2 : Fintype.card (ι × ι) = (r * r) ^ 2 := by
    rw [Fintype.card_prod, C0.hcard]; ring
  have hdiag2 : ∀ p : ι × ι, A2 p p = 0 := by
    intro ⟨i, j⟩
    simp [A2, Matrix.kronecker_apply, C0.hdiag]
  have hoff2 : ∀ p q : ι × ι, p ≠ q → A2 p q = 1 ∨ A2 p q = -1 := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    simp only [A2, Matrix.sub_apply, Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Jmat_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      simp [C0.hdiag, hj]
    · by_cases hj : j₁ = j₂
      · subst hj; simp [C0.hdiag, hi]
      · rw [if_neg hi, if_neg hj]
        simp only [zero_mul, mul_zero, add_zero, sub_zero]
        rcases C0.hoff i₁ i₂ hi with h1 | h1 <;> rcases C0.hoff j₁ j₂ hj with h2 | h2 <;>
          simp [h1, h2]
  have hsym2 : A2ᵀ = A2 := by
    simp [A2, Matrix.transpose_sub, Matrix.transpose_add, kron_transpose,
      C0.hsym, Matrix.transpose_one, Jmat_transpose]
  have hAJ2 : A2 * Jmat (ι × ι) = 0 := by
    rw [← Jmat_kronecker_Jmat]
    simp only [A2, sub_mul, add_mul, kron_mul, C0.hAJ, one_mul, Jmat_mul_Jmat,
      Matrix.kronecker_zero, zero_add, kron_smul_right, kron_smul_left, sub_self]
  have hAA2 : A2 * A2 = (((r * r) ^ 2 : ℕ) : ℤ) • (1 : Matrix (ι × ι) (ι × ι) ℤ) -
      Jmat (ι × ι) := by
    let X := C0.A ⊗ₖ C0.A
    let Y := (1 : Matrix ι ι ℤ) ⊗ₖ Jmat ι - Jmat ι ⊗ₖ (1 : Matrix ι ι ℤ)
    have hA2 : A2 = X + Y := by simp [A2, X, Y, add_sub_assoc]
    have hXY : X * Y = 0 := by
      simp [X, Y, mul_sub, kron_mul, C0.hAJ, Matrix.kronecker_zero, Matrix.zero_kronecker]
    have hYX : Y * X = 0 := by
      simp [X, Y, sub_mul, kron_mul, C0.hJA, Matrix.kronecker_zero, Matrix.zero_kronecker]
    have hXX : X * X =
        (((r ^ 2 : ℕ) : ℤ) ^ 2) • (1 : Matrix (ι × ι) (ι × ι) ℤ) -
        ((r ^ 2 : ℕ) : ℤ) • ((1 : Matrix ι ι ℤ) ⊗ₖ Jmat ι) -
        ((r ^ 2 : ℕ) : ℤ) • (Jmat ι ⊗ₖ (1 : Matrix ι ι ℤ)) + Jmat (ι × ι) := by
      simp only [X, kron_mul, C0.hAA, kron_sub_left, kron_sub_right,
        kron_smul_left, kron_smul_right, one_kronecker_one, Jmat_kronecker_Jmat,
        smul_smul]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_pow]
      ring
    have hYY : Y * Y =
        ((r ^ 2 : ℕ) : ℤ) • ((1 : Matrix ι ι ℤ) ⊗ₖ Jmat ι) +
        ((r ^ 2 : ℕ) : ℤ) • (Jmat ι ⊗ₖ (1 : Matrix ι ι ℤ)) -
        (2 : ℤ) • Jmat (ι × ι) := by
      simp only [Y, sub_mul, mul_sub, kron_mul, one_mul, mul_one, Jmat_mul_Jmat, C0.hcard,
        kron_smul_right, kron_smul_left, Jmat_kronecker_Jmat]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hA2, add_mul, mul_add, mul_add, hXY, hYX, add_zero, zero_add, hXX, hYY]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Nat.cast_pow, Nat.cast_mul]
    ring
  have hcomm2 : P2.CommSign A2 1 := by
    have hAAc := regPair_mul_commSign P0 P0 C0.hsym hε hcomm hcomm
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [hε2] at hAAc
    have h1Jc := regPair_mul_commSign P0 P0 (Jmat_transpose ι) (Or.inl rfl)
      P0.commSign_one P0.commSign_Jmat
    have hJ1c := regPair_mul_commSign P0 P0 Matrix.transpose_one (Or.inl rfl)
      P0.commSign_Jmat P0.commSign_one
    simp only [mul_one] at h1Jc hJ1c
    have hAA1 : (C0.A ⊗ₖ C0.A) * P2.B = P2.B * (C0.A ⊗ₖ C0.A) := by simpa using hAAc.1
    have hAA2' : (C0.A ⊗ₖ C0.A) * P2.C = P2.C * (C0.A ⊗ₖ C0.A) := by simpa using hAAc.2
    have h1J1 : ((1 : Matrix ι ι ℤ) ⊗ₖ Jmat ι) * P2.B = P2.B * ((1 : Matrix ι ι ℤ) ⊗ₖ Jmat ι) := by
      simpa using h1Jc.1
    have h1J2 : ((1 : Matrix ι ι ℤ) ⊗ₖ Jmat ι) * P2.C = P2.C * ((1 : Matrix ι ι ℤ) ⊗ₖ Jmat ι) := by
      simpa using h1Jc.2
    have hJ11 : (Jmat ι ⊗ₖ (1 : Matrix ι ι ℤ)) * P2.B = P2.B * (Jmat ι ⊗ₖ (1 : Matrix ι ι ℤ)) := by
      simpa using hJ1c.1
    have hJ12 : (Jmat ι ⊗ₖ (1 : Matrix ι ι ℤ)) * P2.C = P2.C * (Jmat ι ⊗ₖ (1 : Matrix ι ι ℤ)) := by
      simpa using hJ1c.2
    constructor
    · rw [one_smul]
      simp only [A2, sub_mul, add_mul, mul_sub, mul_add, hAA1, h1J1, hJ11]
    · rw [one_smul]
      simp only [A2, sub_mul, add_mul, mul_sub, mul_add, hAA2', h1J2, hJ12]
  exact ⟨⟨A2, hcard2, hdiag2, hoff2, hsym2, hAJ2, hAA2⟩, P2, hcomm2⟩

/- ## Section 9: Final Hadamard assemblies (`ε = -1` and `ε = +1`) -/

private lemma hadamard_of_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (C0 : ConfCore ι (r ^ 2)) (P0 : RegularPair ι r) (hanti : P0.CommSign C0.A (-1)) :
    ∃ M : Matrix (Fin (2 * (5 * r ^ 2 + 1))) (Fin (2 * (5 * r ^ 2 + 1))) ℝ,
      Hadamard.IsHadamard' M := by
  let blk : ZMod 5 → Matrix ι ι ℤ
    | 0 => C0.A
    | 1 => P0.B
    | 2 => -P0.C
    | 3 => -P0.Cᵀ
    | 4 => P0.Bᵀ
  let K : Matrix (ZMod 5 × ι) (ZMod 5 × ι) ℤ :=
    Matrix.of fun p q => blk (q.1 - p.1) p.2 q.2
  let C : Matrix (Option (ZMod 5 × ι)) (Option (ZMod 5 × ι)) ℤ :=
    Matrix.of fun x y => match x, y with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some p, some q => K p q
  have hblk_trans : ∀ d : ZMod 5, (blk d)ᵀ = blk (-d) := by
    intro d
    fin_cases d
    · exact C0.hsym
    · rfl
    · change (-P0.C)ᵀ = -P0.Cᵀ; simp
    · change (-P0.Cᵀ)ᵀ = -P0.C; simp
    · change (P0.Bᵀ)ᵀ = P0.B; simp
  have hC_sym : Cᵀ = C := by
    ext x y
    cases x <;> cases y <;> simp [C, K]
    rename_i p q
    have h := congrArg (fun M : Matrix ι ι ℤ => M q.2 p.2) (hblk_trans (q.1 - p.1))
    simpa [Matrix.transpose_apply, neg_sub] using h.symm
  have hC_diag : ∀ x, C x x = 0 := by
    intro x; cases x
    · rfl
    · simp [C, K, blk, C0.hdiag]
  have hC_off : ∀ x y, x ≠ y → C x y = 1 ∨ C x y = -1 := by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact absurd rfl hxy
      | some _ => left; rfl
    | some p =>
      cases y with
      | none => left; rfl
      | some q =>
        simp only [C, K, Matrix.of_apply]
        rcases zmod5_cases (q.1 - p.1) with h | h | h | h | h
        · rw [h]; simp only [blk]
          have hpq : p.2 ≠ q.2 := by
            intro heq
            apply hxy; congr 1; ext
            · exact (sub_eq_zero.mp h).symm
            · exact heq
          exact C0.hoff p.2 q.2 hpq
        · rw [h]; exact P0.hB_pm p.2 q.2
        · rw [h]; simp only [blk, Matrix.neg_apply]
          rcases P0.hC_pm p.2 q.2 with h1 | h1 <;> simp [h1]
        · rw [h]; simp only [blk, Matrix.neg_apply, Matrix.transpose_apply]
          rcases P0.hC_pm q.2 p.2 with h1 | h1 <;> simp [h1]
        · rw [h]; exact P0.hB_pm q.2 p.2
  have hsum_blk : (∑ d : ZMod 5, blk d) * Jmat ι = 0 := by
    have h5 : (∑ d : ZMod 5, blk d) = C0.A + P0.B + (-P0.C) + (-P0.Cᵀ) + P0.Bᵀ := by
      rw [sum_zmod5]
    rw [h5]
    simp only [add_mul, neg_mul, C0.hAJ, P0.hBJ, P0.hCJ, P0.hCtJ, P0.hBtJ]
    abel
  have hblk_conv : ∀ d : ZMod 5,
      ∑ t : ZMod 5, blk t * blk (d - t) =
        if d = 0 then (5 * (r : ℤ) ^ 2) • (1 : Matrix ι ι ℤ) - Jmat ι else -Jmat ι := by
    intro d
    have hAB : C0.A * P0.B + P0.B * C0.A = 0 := by
      rw [hanti.1, neg_one_smul, neg_add_cancel]
    have hAC : C0.A * P0.C + P0.C * C0.A = 0 := by
      rw [hanti.2, neg_one_smul, neg_add_cancel]
    have hAt := P0.commSign_transpose C0.hsym (Or.inr rfl) hanti
    have hABt : C0.A * P0.Bᵀ + P0.Bᵀ * C0.A = 0 := by
      rw [hAt.1, neg_one_smul, neg_add_cancel]
    have hACt : C0.A * P0.Cᵀ + P0.Cᵀ * C0.A = 0 := by
      rw [hAt.2, neg_one_smul, neg_add_cancel]
    rcases zmod5_cases d with rfl | rfl | rfl | rfl | rfl
    · rw [sum_zmod5, if_pos rfl]
      change blk 0 * blk 0 + blk 1 * blk 4 + blk 2 * blk 3 + blk 3 * blk 2 + blk 4 * blk 1 = _
      simp only [blk, mul_neg, neg_mul, neg_neg, C0.hAA]
      have hg := P0.hgram
      ext i j
      have hgij := congrArg (fun M : Matrix ι ι ℤ => M i j) hg
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.sub_apply, Jmat_apply, Nat.cast_pow] at hgij ⊢
      linarith
    · rw [sum_zmod5, if_neg (by decide)]
      change blk 0 * blk 1 + blk 1 * blk 0 + blk 2 * blk 4 + blk 3 * blk 3 + blk 4 * blk 2 = _
      simp only [blk, mul_neg, neg_mul, neg_neg, P0.hCBt, P0.hCtCt, P0.hBtC, hAB]
      abel
    · rw [sum_zmod5, if_neg (by decide)]
      change blk 0 * blk 2 + blk 1 * blk 1 + blk 2 * blk 0 + blk 3 * blk 4 + blk 4 * blk 3 = _
      simp only [blk, mul_neg, neg_mul, P0.hBB, P0.hCtBt, P0.hBtCt]
      have : -(C0.A * P0.C) + Jmat ι + -(P0.C * C0.A) + -Jmat ι + -Jmat ι =
          -(C0.A * P0.C + P0.C * C0.A) - Jmat ι := by abel
      rw [this, hAC, neg_zero, zero_sub]
    · rw [sum_zmod5, if_neg (by decide)]
      change blk 0 * blk 3 + blk 1 * blk 2 + blk 2 * blk 1 + blk 3 * blk 0 + blk 4 * blk 4 = _
      simp only [blk, mul_neg, neg_mul, P0.hBC, P0.hCB, P0.hBtBt]
      have : -(C0.A * P0.Cᵀ) + -Jmat ι + -Jmat ι + -(P0.Cᵀ * C0.A) + Jmat ι =
          -(C0.A * P0.Cᵀ + P0.Cᵀ * C0.A) - Jmat ι := by abel
      rw [this, hACt, neg_zero, zero_sub]
    · rw [sum_zmod5, if_neg (by decide)]
      change blk 0 * blk 4 + blk 1 * blk 3 + blk 2 * blk 2 + blk 3 * blk 1 + blk 4 * blk 0 = _
      simp only [blk, mul_neg, neg_mul, neg_neg, P0.hBCt, P0.hCC, P0.hCtB]
      have : C0.A * P0.Bᵀ + -Jmat ι + Jmat ι + -Jmat ι + P0.Bᵀ * C0.A =
          (C0.A * P0.Bᵀ + P0.Bᵀ * C0.A) - Jmat ι := by abel
      rw [this, hABt, zero_sub]
  have hC_sq : C * C = (5 * (r : ℤ) ^ 2) • (1 : Matrix (Option (ZMod 5 × ι)) _ ℤ) := by
    ext x y
    simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    cases x with
    | none =>
      cases y with
      | none =>
        simp [C, Fintype.card_prod, ZMod.card, C0.hcard]
      | some q =>
        simp only [C, K, Matrix.of_apply, zero_mul, one_mul, zero_add, reduceCtorEq, ↓reduceIte,
          mul_zero]
        rw [Fintype.sum_prod_type]
        have hre : (∑ a : ZMod 5, ∑ i : ι, blk (q.1 - a) i q.2) =
            ∑ d : ZMod 5, ∑ i : ι, blk d i q.2 := by
          let e : ZMod 5 ≃ ZMod 5 := Equiv.subLeft q.1
          exact Equiv.sum_comp e (fun d => ∑ i : ι, blk d i q.2)
        rw [hre, Finset.sum_comm]
        have hcol := congrArg Matrix.transpose hsum_blk
        simp only [Matrix.transpose_mul, Jmat_transpose, Matrix.transpose_zero] at hcol
        have hsum_t : (∑ d : ZMod 5, blk d)ᵀ = ∑ d : ZMod 5, blk d := by
          rw [Matrix.transpose_sum]
          simp_rw [hblk_trans]
          exact Equiv.sum_comp (Equiv.neg (ZMod 5)) blk
        rw [hsum_t] at hcol
        have hcol_ij := congrArg (fun M : Matrix ι ι ℤ => M q.2 q.2) hcol
        simp only [Matrix.mul_apply, Jmat_apply, one_mul, Matrix.sum_apply, Matrix.zero_apply] at hcol_ij
        exact hcol_ij
    | some p =>
      cases y with
      | none =>
        simp only [C, K, Matrix.of_apply, mul_zero, mul_one, zero_add, reduceCtorEq, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hre : (∑ b : ZMod 5, ∑ j : ι, blk (b - p.1) p.2 j) =
            ∑ d : ZMod 5, ∑ j : ι, blk d p.2 j :=
          Equiv.sum_comp (Equiv.subRight p.1) (fun d => ∑ j : ι, blk d p.2 j)
        rw [hre, Finset.sum_comm]
        have hrow_ij := congrArg (fun M : Matrix ι ι ℤ => M p.2 p.2) hsum_blk
        simp only [Matrix.mul_apply, Jmat_apply, mul_one, Matrix.sum_apply, Matrix.zero_apply] at hrow_ij
        exact hrow_ij
      | some q =>
        simp only [C, K, Matrix.of_apply, mul_one, Option.some.injEq]
        rw [Fintype.sum_prod_type]
        have hconv : (∑ c : ZMod 5, ∑ k : ι, blk (c - p.1) p.2 k * blk (q.1 - c) k q.2) =
            (∑ t : ZMod 5, blk t * blk ((q.1 - p.1) - t)) p.2 q.2 := by
          simp only [Matrix.sum_apply, Matrix.mul_apply]
          have hshift : (∑ c : ZMod 5, ∑ k : ι, blk (c - p.1) p.2 k * blk (q.1 - c) k q.2) =
              ∑ c : ZMod 5, ∑ k : ι, blk (c - p.1) p.2 k * blk ((q.1 - p.1) - (c - p.1)) k q.2 := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
            congr 2; ring
          rw [hshift]
          exact Equiv.sum_comp (Equiv.subRight p.1)
            (fun t => ∑ k : ι, blk t p.2 k * blk ((q.1 - p.1) - t) k q.2)
        rw [hconv, hblk_conv (q.1 - p.1)]
        by_cases h1 : q.1 = p.1
        · have hd : q.1 - p.1 = 0 := sub_eq_zero.mpr h1
          simp only [hd, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            Jmat_apply, smul_eq_mul]
          by_cases h2 : p.2 = q.2
          · have hpq : p = q := Prod.ext h1.symm h2
            simp [hpq, h2]
          · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
            simp [hpq, h2]
        · have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr h1
          have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h).symm
          simp [hd, hpq]
  -- Paley doubling: H = [[C + I, C - I], [C - I, -C - I]] on Bool × Option (ZMod 5 × ι)
  let Iopt : Matrix (Option (ZMod 5 × ι)) (Option (ZMod 5 × ι)) ℤ := 1
  let H : Matrix (Bool × Option (ZMod 5 × ι)) (Bool × Option (ZMod 5 × ι)) ℤ :=
    Matrix.of fun a b =>
      match a.1, b.1 with
      | false, false => (C + Iopt) a.2 b.2
      | false, true => (C - Iopt) a.2 b.2
      | true, false => (C - Iopt) a.2 b.2
      | true, true => (-C - Iopt) a.2 b.2
  refine isHadamard'_of_int_gram ?_ H ?_ ?_
  · simp [Fintype.card_prod, Fintype.card_option, ZMod.card, C0.hcard]
  · intro ⟨b₁, x⟩ ⟨b₂, y⟩
    by_cases hxy : x = y
    · subst hxy
      cases b₁ <;> cases b₂ <;> simp [H, Iopt, hC_diag x]
    · cases b₁ <;> cases b₂ <;> simp only [H, Iopt, Matrix.of_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply, hxy, ↓reduceIte, add_zero,
        sub_zero] <;>
        rcases hC_off x y hxy with h | h <;> simp [h]
  · ext ⟨b₁, x⟩ ⟨b₂, y⟩
    have hH_sym : Hᵀ = H := by
      ext ⟨c₁, u⟩ ⟨c₂, v⟩
      have hCuv : C v u = C u v := by
        have := congrArg (fun M : Matrix _ _ ℤ => M u v) hC_sym
        simpa [Matrix.transpose_apply] using this
      cases c₁ <;> cases c₂ <;> simp [H, Iopt, Matrix.transpose_apply, hCuv, Matrix.one_apply,
        eq_comm]
    rw [hH_sym]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hCI1 : (C + Iopt) * (C + Iopt) + (C - Iopt) * (C - Iopt) =
        ((2 * (5 * r ^ 2 + 1) : ℕ) : ℤ) • Iopt := by
      have : (C + Iopt) * (C + Iopt) + (C - Iopt) * (C - Iopt) = (2 : ℤ) • (C * C + Iopt) := by
        simp only [Iopt, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
        ext u v; simp; ring
      rw [this, hC_sq]
      ext u v
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Iopt, Nat.cast_mul,
        Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      ring
    have hCI2 : (C + Iopt) * (C - Iopt) + (C - Iopt) * (-C - Iopt) = 0 := by
      simp only [Iopt, add_mul, mul_add, sub_mul, mul_sub, mul_neg, one_mul, mul_one]
      abel
    have hCI3 : (C - Iopt) * (C + Iopt) + (-C - Iopt) * (C - Iopt) = 0 := by
      simp only [Iopt, add_mul, mul_add, sub_mul, mul_sub, neg_mul, one_mul, mul_one]
      abel
    have hCI4 : (C - Iopt) * (C - Iopt) + (-C - Iopt) * (-C - Iopt) =
        ((2 * (5 * r ^ 2 + 1) : ℕ) : ℤ) • Iopt := by
      have : (C - Iopt) * (C - Iopt) + (-C - Iopt) * (-C - Iopt) = (2 : ℤ) • (C * C + Iopt) := by
        simp only [Iopt, sub_mul, mul_sub, neg_mul, mul_neg, neg_neg, one_mul, mul_one]
        ext u v; simp; ring
      rw [this, hC_sq]
      ext u v
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Iopt, Nat.cast_mul,
        Nat.cast_add, Nat.cast_pow, Nat.cast_one]
      ring
    cases b₁ <;> cases b₂
    · have h := congrArg (fun M : Matrix _ _ ℤ => M x y) hCI1
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
      have hL : (∑ z, H (false, x) (true, z) * H (true, z) (false, y)) +
          (∑ z, H (false, x) (false, z) * H (false, z) (false, y)) =
          (∑ z, (C + Iopt) x z * (C + Iopt) z y) + (∑ z, (C - Iopt) x z * (C - Iopt) z y) := by
        simp only [H, Matrix.of_apply]; ring
      rw [hL, h]; simp [Iopt, Matrix.one_apply]
    · have h := congrArg (fun M : Matrix _ _ ℤ => M x y) hCI2
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply] at h
      have hL : (∑ z, H (false, x) (true, z) * H (true, z) (true, y)) +
          (∑ z, H (false, x) (false, z) * H (false, z) (true, y)) =
          (∑ z, (C + Iopt) x z * (C - Iopt) z y) + (∑ z, (C - Iopt) x z * (-C - Iopt) z y) := by
        simp only [H, Matrix.of_apply]; ring
      rw [hL, h]; simp
    · have h := congrArg (fun M : Matrix _ _ ℤ => M x y) hCI3
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply] at h
      have hL : (∑ z, H (true, x) (true, z) * H (true, z) (false, y)) +
          (∑ z, H (true, x) (false, z) * H (false, z) (false, y)) =
          (∑ z, (C - Iopt) x z * (C + Iopt) z y) + (∑ z, (-C - Iopt) x z * (C - Iopt) z y) := by
        simp only [H, Matrix.of_apply]; ring
      rw [hL, h]; simp
    · have h := congrArg (fun M : Matrix _ _ ℤ => M x y) hCI4
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
      have hL : (∑ z, H (true, x) (true, z) * H (true, z) (true, y)) +
          (∑ z, H (true, x) (false, z) * H (false, z) (true, y)) =
          (∑ z, (C - Iopt) x z * (C - Iopt) z y) + (∑ z, (-C - Iopt) x z * (-C - Iopt) z y) := by
        simp only [H, Matrix.of_apply]; ring
      rw [hL, h]; simp [Iopt, Matrix.one_apply]

private def matH2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
private def matR2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, -1]
private def matM1 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, -1; 1, -1]
private def matM2 : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; -1, -1]
private def matM3 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 1]
private def matM4 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -1, 1]

private lemma hadamard_of_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (C0 : ConfCore ι (r ^ 2)) (P0 : RegularPair ι r) (hcomm : P0.CommSign C0.A 1) :
    ∃ M : Matrix (Fin (2 * (5 * r ^ 2 + 1))) (Fin (2 * (5 * r ^ 2 + 1))) ℝ,
      Hadamard.IsHadamard' M := by
  have hH2t : matH2ᵀ = matH2 := by decide
  have hR2t : matR2ᵀ = matR2 := by decide
  have hH2H2 : matH2 * matH2ᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hR2R2 : matR2 * matR2ᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hM1M1 : matM1 * matM1ᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hM2M2 : matM2 * matM2ᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hM3M3 : matM3 * matM3ᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hM4M4 : matM4 * matM4ᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hHR : matH2 * matR2ᵀ + matR2 * matH2ᵀ = 0 := by decide
  have hMsum : matM1 + matM2 + matM3 + matM4 = 0 := by decide
  have hHM41 : matH2 * matM4ᵀ + matM1 * matH2ᵀ = 0 := by decide
  have hRM41 : matR2 * matM4ᵀ + matM1 * matR2ᵀ = 0 := by decide
  have hHM32 : matH2 * matM3ᵀ + matM2 * matH2ᵀ = 0 := by decide
  have hRM32 : matR2 * matM3ᵀ + matM2 * matR2ᵀ = 0 := by decide
  have hHM23 : matH2 * matM2ᵀ + matM3 * matH2ᵀ = 0 := by decide
  have hRM23 : matR2 * matM2ᵀ + matM3 * matR2ᵀ = 0 := by decide
  have hHM14 : matH2 * matM1ᵀ + matM4 * matH2ᵀ = 0 := by decide
  have hRM14 : matR2 * matM1ᵀ + matM4 * matR2ᵀ = 0 := by decide
  have hShift1 : matM2 * matM1ᵀ + matM3 * matM2ᵀ + matM4 * matM3ᵀ =
      (-2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hShift2 : matM1 * matM4ᵀ + matM3 * matM1ᵀ + matM4 * matM2ᵀ =
      (-2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hShift3 : matM4 * matM1ᵀ + matM1 * matM3ᵀ + matM2 * matM4ᵀ =
      (-2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  have hShift4 : matM1 * matM2ᵀ + matM2 * matM3ᵀ + matM3 * matM4ᵀ =
      (-2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  let blk : ZMod 5 → Matrix (ι × Fin 2) (ι × Fin 2) ℤ
    | 0 => C0.A ⊗ₖ matH2 + (1 : Matrix ι ι ℤ) ⊗ₖ matR2
    | 1 => P0.B ⊗ₖ matM1
    | 2 => P0.C ⊗ₖ matM2
    | 3 => P0.Cᵀ ⊗ₖ matM3
    | 4 => P0.Bᵀ ⊗ₖ matM4
  let H : Matrix (Option (ZMod 5 × ι) × Fin 2) (Option (ZMod 5 × ι) × Fin 2) ℤ :=
    Matrix.of fun x y =>
      match x.1, y.1 with
      | none, none => matR2 x.2 y.2
      | none, some _ => matH2 x.2 y.2
      | some _, none => matH2 x.2 y.2
      | some p, some q => blk (q.1 - p.1) (p.2, x.2) (q.2, y.2)
  have hH2_pm : ∀ a b, matH2 a b = 1 ∨ matH2 a b = -1 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hR2_pm : ∀ a b, matR2 a b = 1 ∨ matR2 a b = -1 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hM1_pm : ∀ a b, matM1 a b = 1 ∨ matM1 a b = -1 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hM2_pm : ∀ a b, matM2 a b = 1 ∨ matM2 a b = -1 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hM3_pm : ∀ a b, matM3 a b = 1 ∨ matM3 a b = -1 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hM4_pm : ∀ a b, matM4 a b = 1 ∨ matM4 a b = -1 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have hAB : C0.A * P0.B = P0.B * C0.A := by simpa using hcomm.1
  have hAC : C0.A * P0.C = P0.C * C0.A := by simpa using hcomm.2
  have hAt := P0.commSign_transpose C0.hsym (Or.inl rfl) hcomm
  have hABt : C0.A * P0.Bᵀ = P0.Bᵀ * C0.A := by simpa using hAt.1
  have hACt : C0.A * P0.Cᵀ = P0.Cᵀ * C0.A := by simpa using hAt.2
  have hblk_gram : ∀ d : ZMod 5,
      ∑ t : ZMod 5, blk t * (blk (t - d))ᵀ =
        if d = 0 then
          (2 * (5 * (r : ℤ) ^ 2 + 1)) • (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℤ) -
          (2 : ℤ) • (Jmat ι ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ))
        else
          (-2 : ℤ) • (Jmat ι ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
    intro d
    have h0t : (blk 0)ᵀ = C0.A ⊗ₖ matH2ᵀ + (1 : Matrix ι ι ℤ) ⊗ₖ matR2ᵀ := by
      simp [blk, Matrix.transpose_add, kron_transpose, C0.hsym, Matrix.transpose_one]
    have h1t : (blk 1)ᵀ = P0.Bᵀ ⊗ₖ matM1ᵀ := by simp [blk, kron_transpose]
    have h2t : (blk 2)ᵀ = P0.Cᵀ ⊗ₖ matM2ᵀ := by simp [blk, kron_transpose]
    have h3t : (blk 3)ᵀ = P0.C ⊗ₖ matM3ᵀ := by
      simp [blk, kron_transpose, Matrix.transpose_transpose]
    have h4t : (blk 4)ᵀ = P0.B ⊗ₖ matM4ᵀ := by
      simp [blk, kron_transpose, Matrix.transpose_transpose]
    rcases zmod5_cases d with rfl | rfl | rfl | rfl | rfl
    · rw [sum_zmod5, if_pos rfl]
      change blk 0 * (blk 0)ᵀ + blk 1 * (blk 1)ᵀ + blk 2 * (blk 2)ᵀ +
        blk 3 * (blk 3)ᵀ + blk 4 * (blk 4)ᵀ = _
      rw [h0t, h1t, h2t, h3t, h4t]
      simp only [blk, add_mul, mul_add, kron_mul, C0.hAA, one_mul, mul_one,
        hH2H2, hR2R2, hM1M1, hM2M2, hM3M3, hM4M4]
      ext ⟨i, a⟩ ⟨j, b⟩
      have hg := congrArg (fun M : Matrix ι ι ℤ => M i j) P0.hgram
      have hhr := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hHR
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply,
        Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Nat.cast_pow, Prod.mk.injEq] at hg hhr ⊢
      have h1 : (if i = j ∧ a = b then (1 : ℤ) else 0) =
          (if i = j then (1 : ℤ) else 0) * (if a = b then (1 : ℤ) else 0) := by
        by_cases hi : i = j <;> by_cases ha : a = b <;> simp [hi, ha]
      rw [h1]
      linear_combination 2 * (if a = b then (1 : ℤ) else 0) * hg + C0.A i j * hhr
    · rw [sum_zmod5, if_neg (by decide)]
      change blk 0 * (blk 4)ᵀ + blk 1 * (blk 0)ᵀ + blk 2 * (blk 1)ᵀ +
        blk 3 * (blk 2)ᵀ + blk 4 * (blk 3)ᵀ = _
      rw [h0t, h1t, h2t, h3t, h4t]
      simp only [blk, add_mul, mul_add, kron_mul, one_mul, mul_one, P0.hCBt, P0.hCtCt, P0.hBtC,
        hAB]
      ext ⟨i, a⟩ ⟨j, b⟩
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hHM41
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hRM41
      have h3 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hShift1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
        Matrix.zero_apply, smul_eq_mul] at h1 h2 h3 ⊢
      linear_combination (P0.B * C0.A) i j * h1 + P0.B i j * h2 + Jmat ι i j * h3
    · rw [sum_zmod5, if_neg (by decide)]
      change blk 0 * (blk 3)ᵀ + blk 1 * (blk 4)ᵀ + blk 2 * (blk 0)ᵀ +
        blk 3 * (blk 1)ᵀ + blk 4 * (blk 2)ᵀ = _
      rw [h0t, h1t, h2t, h3t, h4t]
      simp only [blk, add_mul, mul_add, kron_mul, one_mul, mul_one, P0.hBB, P0.hCtBt, P0.hBtCt,
        hAC]
      ext ⟨i, a⟩ ⟨j, b⟩
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hHM32
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hRM32
      have h3 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hShift2
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
        Matrix.zero_apply, smul_eq_mul] at h1 h2 h3 ⊢
      linear_combination (P0.C * C0.A) i j * h1 + P0.C i j * h2 + Jmat ι i j * h3
    · rw [sum_zmod5, if_neg (by decide)]
      change blk 0 * (blk 2)ᵀ + blk 1 * (blk 3)ᵀ + blk 2 * (blk 4)ᵀ +
        blk 3 * (blk 0)ᵀ + blk 4 * (blk 1)ᵀ = _
      rw [h0t, h1t, h2t, h3t, h4t]
      simp only [blk, add_mul, mul_add, kron_mul, one_mul, mul_one, P0.hBC, P0.hCB, P0.hBtBt,
        hACt]
      ext ⟨i, a⟩ ⟨j, b⟩
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hHM23
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hRM23
      have h3 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hShift3
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
        Matrix.zero_apply, smul_eq_mul] at h1 h2 h3 ⊢
      linear_combination (P0.Cᵀ * C0.A) i j * h1 + P0.Cᵀ i j * h2 + Jmat ι i j * h3
    · rw [sum_zmod5, if_neg (by decide)]
      change blk 0 * (blk 1)ᵀ + blk 1 * (blk 2)ᵀ + blk 2 * (blk 3)ᵀ +
        blk 3 * (blk 4)ᵀ + blk 4 * (blk 0)ᵀ = _
      rw [h0t, h1t, h2t, h3t, h4t]
      simp only [blk, add_mul, mul_add, kron_mul, one_mul, mul_one, P0.hBCt, P0.hCC, P0.hCtB,
        hABt]
      ext ⟨i, a⟩ ⟨j, b⟩
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hHM14
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hRM14
      have h3 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M a b) hShift4
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
        Matrix.zero_apply, smul_eq_mul] at h1 h2 h3 ⊢
      linear_combination (P0.Bᵀ * C0.A) i j * h1 + P0.Bᵀ i j * h2 + Jmat ι i j * h3
  have hsum_blk_J : (∑ d : ZMod 5, blk d) * (Jmat ι ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ)) =
      Jmat ι ⊗ₖ matR2 := by
    have h5 : (∑ d : ZMod 5, blk d) = blk 0 + blk 1 + blk 2 + blk 3 + blk 4 := by
      rw [sum_zmod5]
    rw [h5]
    simp only [blk, add_mul, kron_mul, C0.hAJ, one_mul, P0.hBJ, P0.hCJ, P0.hCtJ, P0.hBtJ,
      Matrix.zero_kronecker, zero_add, mul_one, kron_smul_left]
    have h4m :
        (r : ℤ) • (Jmat ι ⊗ₖ matM1) + (r : ℤ) • (Jmat ι ⊗ₖ matM2) +
        (r : ℤ) • (Jmat ι ⊗ₖ matM3) + (r : ℤ) • (Jmat ι ⊗ₖ matM4) =
        (r : ℤ) • (Jmat ι ⊗ₖ (matM1 + matM2 + matM3 + matM4)) := by
      simp only [Matrix.kronecker_add, smul_add]
    have hre :
        Jmat ι ⊗ₖ matR2 + (r : ℤ) • (Jmat ι ⊗ₖ matM1) + (r : ℤ) • (Jmat ι ⊗ₖ matM2) +
        (r : ℤ) • (Jmat ι ⊗ₖ matM3) + (r : ℤ) • (Jmat ι ⊗ₖ matM4) =
        Jmat ι ⊗ₖ matR2 +
        ((r : ℤ) • (Jmat ι ⊗ₖ matM1) + (r : ℤ) • (Jmat ι ⊗ₖ matM2) +
         (r : ℤ) • (Jmat ι ⊗ₖ matM3) + (r : ℤ) • (Jmat ι ⊗ₖ matM4)) := by abel
    rw [hre, h4m, hMsum, Matrix.kronecker_zero, smul_zero, add_zero]
  refine isHadamard'_of_int_gram ?_ H ?_ ?_
  · simp [Fintype.card_prod, Fintype.card_option, ZMod.card, C0.hcard]; ring
  · intro ⟨x, u⟩ ⟨y, v⟩
    cases x with
    | none =>
      cases y with
      | none => exact hR2_pm u v
      | some _ => exact hH2_pm u v
    | some p =>
      cases y with
      | none => exact hH2_pm u v
      | some q =>
        simp only [H, Matrix.of_apply]
        rcases zmod5_cases (q.1 - p.1) with h | h | h | h | h
        · rw [h]
          simp only [blk, Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply]
          by_cases hij : p.2 = q.2
          · rw [hij]; simp only [C0.hdiag, zero_mul, ↓reduceIte, one_mul, zero_add]
            exact hR2_pm u v
          · rw [if_neg hij]
            simp only [zero_mul, add_zero]
            rcases C0.hoff p.2 q.2 hij with h1 | h1 <;> rcases hH2_pm u v with h2 | h2 <;>
              simp [h1, h2]
        · rw [h]; simp only [blk, Matrix.kronecker_apply]
          rcases P0.hB_pm p.2 q.2 with h1 | h1 <;> rcases hM1_pm u v with h2 | h2 <;> simp [h1, h2]
        · rw [h]; simp only [blk, Matrix.kronecker_apply]
          rcases P0.hC_pm p.2 q.2 with h1 | h1 <;> rcases hM2_pm u v with h2 | h2 <;> simp [h1, h2]
        · rw [h]; simp only [blk, Matrix.kronecker_apply, Matrix.transpose_apply]
          rcases P0.hC_pm q.2 p.2 with h1 | h1 <;> rcases hM3_pm u v with h2 | h2 <;> simp [h1, h2]
        · rw [h]; simp only [blk, Matrix.kronecker_apply, Matrix.transpose_apply]
          rcases P0.hB_pm q.2 p.2 with h1 | h1 <;> rcases hM4_pm u v with h2 | h2 <;> simp [h1, h2]
  · ext ⟨x, u⟩ ⟨y, v⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    cases x with
    | none =>
      cases y with
      | none =>
        have h1 : (∑ w : Fin 2, matR2 u w * matR2 v w) = (matR2 * matR2ᵀ) u v := by
          simp [Matrix.mul_apply]
        have h2 : (∑ w : Fin 2, matH2 u w * matH2 v w) = (matH2 * matH2ᵀ) u v := by
          simp [Matrix.mul_apply]
        simp only [H, Matrix.of_apply]
        have hsum_mid : (∑ a : ZMod 5 × ι, ∑ w : Fin 2, matH2 u w * matH2 v w) =
            (5 * (r : ℤ) ^ 2) * (matH2 * matH2ᵀ) u v := by
          simp_rw [h2]
          simp [Fintype.card_prod, ZMod.card, C0.hcard]
        rw [h1, hsum_mid, hR2R2, hH2H2]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, true_and,
          Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
        split_ifs <;> ring
      | some q =>
        simp only [H, Matrix.of_apply, Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte,
          mul_zero]
        have h1 : (∑ w : Fin 2, matR2 u w * matH2 v w) = (matR2 * matH2ᵀ) u v := by
          simp [Matrix.mul_apply]
        have h2 : (∑ a : ZMod 5 × ι, ∑ w : Fin 2, matH2 u w * blk (a.1 - q.1) (q.2, v) (a.2, w)) =
            (matH2 * matR2ᵀ) u v := by
          rw [Finset.sum_comm]
          have hre : (∑ w : Fin 2, ∑ a : ZMod 5 × ι,
                matH2 u w * blk (a.1 - q.1) (q.2, v) (a.2, w)) =
              ∑ w : Fin 2, matH2 u w * ∑ a : ZMod 5, ∑ j : ι, blk (a - q.1) (q.2, v) (j, w) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.mul_sum, Fintype.sum_prod_type]
          rw [hre]
          have hinner : ∀ w : Fin 2,
              (∑ a : ZMod 5, ∑ j : ι, blk (a - q.1) (q.2, v) (j, w)) = matR2 v w := by
            intro w
            have hshift : (∑ a : ZMod 5, ∑ j : ι, blk (a - q.1) (q.2, v) (j, w)) =
                ∑ d : ZMod 5, ∑ j : ι, blk d (q.2, v) (j, w) :=
              Equiv.sum_comp (Equiv.subRight q.1) (fun d => ∑ j : ι, blk d (q.2, v) (j, w))
            rw [hshift, Finset.sum_comm]
            have hrow := congrArg (fun M : Matrix (ι × Fin 2) (ι × Fin 2) ℤ => M (q.2, v) (q.2, w))
              hsum_blk_J
            simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
              Jmat_apply, Matrix.one_apply, one_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply] at hrow
            simpa using hrow
          simp_rw [hinner]
          simp [Matrix.mul_apply]
        rw [h1, h2]
        have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M u v) hHR
        simp only [Matrix.add_apply, Matrix.zero_apply] at h0
        linarith
    | some p =>
      cases y with
      | none =>
        simp only [H, Matrix.of_apply, Prod.mk.injEq, reduceCtorEq, false_and, ↓reduceIte,
          mul_zero]
        have h1 : (∑ w : Fin 2, matH2 u w * matR2 v w) = (matH2 * matR2ᵀ) u v := by
          simp [Matrix.mul_apply]
        have h2 : (∑ a : ZMod 5 × ι, ∑ w : Fin 2, blk (a.1 - p.1) (p.2, u) (a.2, w) * matH2 v w) =
            (matR2 * matH2ᵀ) u v := by
          rw [Finset.sum_comm]
          have hre : (∑ w : Fin 2, ∑ a : ZMod 5 × ι,
                blk (a.1 - p.1) (p.2, u) (a.2, w) * matH2 v w) =
              ∑ w : Fin 2, (∑ a : ZMod 5, ∑ j : ι, blk (a - p.1) (p.2, u) (j, w)) * matH2 v w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.sum_mul, Fintype.sum_prod_type]
          rw [hre]
          have hinner : ∀ w : Fin 2,
              (∑ a : ZMod 5, ∑ j : ι, blk (a - p.1) (p.2, u) (j, w)) = matR2 u w := by
            intro w
            have hshift : (∑ a : ZMod 5, ∑ j : ι, blk (a - p.1) (p.2, u) (j, w)) =
                ∑ d : ZMod 5, ∑ j : ι, blk d (p.2, u) (j, w) :=
              Equiv.sum_comp (Equiv.subRight p.1) (fun d => ∑ j : ι, blk d (p.2, u) (j, w))
            rw [hshift, Finset.sum_comm]
            have hrow := congrArg (fun M : Matrix (ι × Fin 2) (ι × Fin 2) ℤ => M (p.2, u) (p.2, w))
              hsum_blk_J
            simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
              Jmat_apply, Matrix.one_apply, one_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply] at hrow
            simpa using hrow
          simp_rw [hinner]
          simp [Matrix.mul_apply]
        rw [h1, h2]
        have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M u v) hHR
        simp only [Matrix.add_apply, Matrix.zero_apply] at h0
        exact h0
      | some q =>
        simp only [H, Matrix.of_apply, Prod.mk.injEq, Option.some.injEq]
        have h1 : (∑ w : Fin 2, matH2 u w * matH2 v w) = (matH2 * matH2ᵀ) u v := by
          simp [Matrix.mul_apply]
        have h2 : (∑ a : ZMod 5 × ι, ∑ w : Fin 2,
              blk (a.1 - p.1) (p.2, u) (a.2, w) * blk (a.1 - q.1) (q.2, v) (a.2, w)) =
            (∑ t : ZMod 5, blk t * (blk (t - (q.1 - p.1)))ᵀ) (p.2, u) (q.2, v) := by
          rw [Fintype.sum_prod_type]
          simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Fintype.sum_prod_type]
          have hshift :
              (∑ a : ZMod 5, ∑ k : ι, ∑ w : Fin 2,
                blk (a - p.1) (p.2, u) (k, w) * blk (a - q.1) (q.2, v) (k, w)) =
              ∑ a : ZMod 5, ∑ k : ι, ∑ w : Fin 2,
                blk (a - p.1) (p.2, u) (k, w) * blk ((a - p.1) - (q.1 - p.1)) (q.2, v) (k, w) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun w _ => ?_
            congr 2; ring
          rw [hshift]
          exact Equiv.sum_comp (Equiv.subRight p.1)
            (fun t => ∑ k : ι, ∑ w : Fin 2,
              blk t (p.2, u) (k, w) * blk (t - (q.1 - p.1)) (q.2, v) (k, w))
        rw [h1, hH2H2, h2, hblk_gram (q.1 - p.1)]
        by_cases h1pq : q.1 = p.1
        · have hd : q.1 - p.1 = 0 := sub_eq_zero.mpr h1pq
          simp only [hd, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            Matrix.kronecker_apply, Jmat_apply, one_mul, smul_eq_mul, Prod.mk.injEq,
            Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
          by_cases h2pq : p.2 = q.2 <;> by_cases huv : u = v
          · have hpq : p = q := Prod.ext h1pq.symm h2pq
            simp [hpq, h2pq, huv]
          · have hpq : p = q := Prod.ext h1pq.symm h2pq
            simp [hpq, h2pq, huv]
          · have hpq : p ≠ q := fun h => h2pq (congrArg Prod.snd h)
            simp [hpq, h2pq, huv]
          · have hpq : p ≠ q := fun h => h2pq (congrArg Prod.snd h)
            simp [hpq, h2pq, huv]
        · have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr h1pq
          have hpq : p ≠ q := fun h => h1pq (congrArg Prod.fst h).symm
          simp only [hd, ↓reduceIte, hpq, false_and, Matrix.smul_apply, Matrix.one_apply,
            Matrix.kronecker_apply, Jmat_apply, one_mul, smul_eq_mul, mul_zero]
          ring

/- ## Section 10: Putting `H2.1` together for all `m ≥ 1` -/

private lemma exists_conf_reg_pow3 :
    ∀ a : ℕ, ∀ s : ℕ, Odd s →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (C : ConfCore ι ((3 ^ (2 ^ a * s)) ^ 2))
        (P : RegularPair ι (3 ^ (2 ^ a * s))) (ε : ℤ),
        (ε = 1 ∨ ε = -1) ∧ P.CommSign C.A ε := by
  intro a
  induction a with
  | zero =>
    intro s hs
    haveI : NeZero s := ⟨hs.pos.ne'⟩
    obtain ⟨Cs, Ps, hanti⟩ := turyn_odd_pow baseConf9 baseReg9 base9_anticomm s hs
    have h1 : 3 ^ s = 3 ^ (2 ^ 0 * s) := by simp
    refine ⟨ZMod s → Fin 3 × Fin 3, inferInstance, inferInstance, ?_, Ps.copyR h1, -1, Or.inr rfl, ?_⟩
    · exact
        { A := Cs.A
          hcard := by rw [Cs.hcard, h1]
          hdiag := Cs.hdiag
          hoff := Cs.hoff
          hsym := Cs.hsym
          hAJ := Cs.hAJ
          hAA := by simpa [h1] using Cs.hAA }
    · exact (Ps.commSign_copyR h1).mpr hanti
  | succ k ih =>
    intro s hs
    obtain ⟨ι, hfin, hdec, Ck, Pk, ε, hε, hcomm⟩ := ih s hs
    letI := hfin
    letI := hdec
    obtain ⟨C2, P2, hcomm2⟩ := confCore_square Ck Pk hε hcomm
    have hexp : 3 ^ (2 ^ k * s) * 3 ^ (2 ^ k * s) = 3 ^ (2 ^ (k + 1) * s) := by
      rw [← pow_add]; congr 1; ring
    refine ⟨ι × ι, inferInstance, inferInstance, ?_, P2.copyR hexp, 1, Or.inl rfl, ?_⟩
    · exact
        { A := C2.A
          hcard := by rw [C2.hcard, hexp]
          hdiag := C2.hdiag
          hoff := C2.hoff
          hsym := C2.hsym
          hAJ := C2.hAJ
          hAA := by simpa [hexp] using C2.hAA }
    · exact (P2.commSign_copyR hexp).mpr hcomm2

private lemma nat_eq_two_pow_mul_odd :
    ∀ m : ℕ, 1 ≤ m → ∃ a s : ℕ, Odd s ∧ m = 2 ^ a * s := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases heven : Even m
    · rcases heven with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hklt : k < k + k := by omega
      obtain ⟨a, s, hs, hks⟩ := ih k hklt hk1
      refine ⟨a + 1, s, hs, ?_⟩
      rw [hks]; ring
    · exact ⟨0, m, Nat.not_even_iff_odd.mp heven, (one_mul m).symm⟩

theorem family_H2_1 :
    ∀ m : ℕ, ¬ 8 ∣ m → ∃ M, Hadamard.IsHadamard' (n := 2 * (5 * 9 ^ m + 1)) M := by
  intro m hm
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    subst this
    exact hm (dvd_zero 8)
  obtain ⟨a, s, hs, rfl⟩ := nat_eq_two_pow_mul_odd m hm1
  obtain ⟨ι, hfin, hdec, C, P, ε, hε, hcomm⟩ := exists_conf_reg_pow3 a s hs
  letI := hfin
  letI := hdec
  have hpow : (3 ^ (2 ^ a * s)) ^ 2 = 9 ^ (2 ^ a * s) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← hpow]
  rcases hε with rfl | rfl
  · exact hadamard_of_comm C P hcomm
  · exact hadamard_of_anticomm C P hcomm

end SeberryWhitemanH2_1

/-!
# Sporadic Hadamard Matrix of Order `4 * 643 = 2572` (`H2.2`)

We prove `∃ M, Hadamard.IsHadamard' (n := 4 * 643) M` via the Complex Yamada–Kiyasu construction:
1. `turyn_doubling`: quaternary Hadamard matrix of order `2v` → real Hadamard matrix of order `4v`.
2. `yamada_alpha_beta`: for any prime `q ≡ 1 (mod 4)`, symmetric sequences `α, β : ZMod ((q+1)/2) → ℤ`
   constructed algebraically via the Frobenius trace on `GaloisField q 2`, with `M² + N² = q I`.
3. `dephased_core_of_szollosi`: zero-diagonal Szöllősi array over `ZMod m` → dephased quaternary core
   `Z = Zr + i Zi` of order `2m - 1` with zero row/column sums and `Z Z* = Z* Z = (2m - 1) I - J`.
4. `complex_yamada_kiyasu`: combines `(α, β)` and `(Zr, Zi)` into a quaternary Hadamard matrix of
   order `2(q + 2)` and applies `turyn_doubling` to obtain order `4(q + 2)`.
5. `szollosi_161`: verifies the 4 explicit length-161 sequences from the 2572 certificate using
   exact base-2048 Kronecker substitution in `ℕ` (kernel `rfl`, zero `native_decide`).
-/


namespace Sporadic2572
open Matrix Polynomial
open scoped BigOperators Matrix Kronecker

private lemma isHadamard'_of_int_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (H : Matrix ι ι ℤ)
    (hpm : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let HR : Matrix ι ι ℝ := H.map (Int.cast : ℤ → ℝ)
  let M : Matrix (Fin n) (Fin n) ℝ := (HR.submatrix e e)ᵀ
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rcases hpm (e j) (e i) with h | h <;> simp [M, HR, h]
  · change (HR.submatrix e e) * (HR.submatrix e e)ᵀ = (n : Matrix (Fin n) (Fin n) ℝ)
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    have hgramR : HR * HRᵀ = (n : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      have hij := congrArg (fun X : Matrix ι ι ℤ => (X i j : ℝ)) hgram
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
        Int.cast_zero] at hij ⊢
      simpa [HR] using hij
    rw [hgramR]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff, Matrix.natCast_apply]

private def Jmat2 (ι : Type*) : Matrix ι ι ℤ := Matrix.of (fun _ _ => 1)

@[simp] private lemma Jmat2_apply {ι : Type*} (i j : ι) : Jmat2 ι i j = 1 := rfl

private lemma kron_mul2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι ι ℤ) (C D : Matrix κ κ ℤ) :
    (A ⊗ₖ C) * (B ⊗ₖ D) = (A * B) ⊗ₖ (C * D) :=
  (Matrix.mul_kronecker_mul A B C D).symm

private lemma kron_transpose2 {ι κ : Type*} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

private lemma kron_sub2 {ι κ : Type*} (A : Matrix ι ι ℤ) (B C : Matrix κ κ ℤ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp [Matrix.kronecker_apply, mul_sub]

private lemma int_mat_cancel2 {ι κ : Type*} {c : ℤ} (hc : c ≠ 0) {X Y : Matrix ι κ ℤ}
    (h : c • X = c • Y) : X = Y := by
  ext i j
  have hij := congrArg (fun M : Matrix ι κ ℤ => M i j) h
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hc hij

/- ## Section 1: Turyn doubling -/

private def IsQuatUnit (a b : ℤ) : Prop :=
  ((a = 1 ∨ a = -1) ∧ b = 0) ∨ (a = 0 ∧ (b = 1 ∨ b = -1))

private lemma turyn_doubling {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℕ}
    (hcard : Fintype.card ι = 2 * v) (Kr Ki : Matrix ι ι ℤ)
    (hquat : ∀ i j, IsQuatUnit (Kr i j) (Ki i j))
    (hdiag : Kr * Krᵀ + Ki * Kiᵀ = (2 * v : ℤ) • (1 : Matrix ι ι ℤ))
    (hskew : Ki * Krᵀ = Kr * Kiᵀ) :
    ∃ M : Matrix (Fin (4 * v)) (Fin (4 * v)) ℝ, Hadamard.IsHadamard' M := by
  let X := Kr + Ki
  let Y := Kr - Ki
  let H : Matrix (Bool × ι) (Bool × ι) ℤ := Matrix.of fun a b =>
    match a.1, b.1 with
    | false, false => X a.2 b.2
    | false, true => Y a.2 b.2
    | true, false => (-Y) a.2 b.2
    | true, true => X a.2 b.2
  refine isHadamard'_of_int_gram ?_ H ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_bool, hcard]; ring
  · intro ⟨a, i⟩ ⟨b, j⟩
    rcases hquat i j with ⟨hr | hr, hi⟩ | ⟨hr, hi | hi⟩ <;>
      cases a <;> cases b <;> simp [H, X, Y, hr, hi]
  · have hXXYY : X * Xᵀ + Y * Yᵀ = (4 * v : ℤ) • (1 : Matrix ι ι ℤ) := by
      have h1 : X * Xᵀ + Y * Yᵀ = (2 : ℤ) • (Kr * Krᵀ + Ki * Kiᵀ) := by
        simp only [X, Y, Matrix.transpose_add, Matrix.transpose_sub, add_mul, mul_add,
          sub_mul, mul_sub]
        ext i j; simp; ring
      rw [h1, hdiag, smul_smul]; congr 1; ring
    have hXY : X * (-Y)ᵀ + Y * Xᵀ = 0 := by
      simp only [X, Y, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_sub,
        mul_neg, add_mul, mul_add, sub_mul, mul_sub]
      rw [hskew]; abel
    have hYX : (-Y) * Xᵀ + X * Yᵀ = 0 := by
      simp only [X, Y, Matrix.transpose_add, Matrix.transpose_sub,
        neg_mul, add_mul, mul_add, sub_mul, mul_sub]
      rw [hskew]; abel
    have hYYXX : (-Y) * (-Y)ᵀ + X * Xᵀ = (4 * v : ℤ) • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg, add_comm, hXXYY]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases a <;> cases b
    · have h := congrArg (fun M : Matrix ι ι ℤ => M i j) hXXYY
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h
      simpa [H, add_comm] using h
    · have h := congrArg (fun M : Matrix ι ι ℤ => M i j) hXY
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      simpa [H, add_comm] using h
    · have h := congrArg (fun M : Matrix ι ι ℤ => M i j) hYX
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
      simpa [H, add_comm] using h
    · have h := congrArg (fun M : Matrix ι ι ℤ => M i j) hYYXX
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h
      simpa [H, add_comm] using h

/- ## Section 2: Yamada's `(α, β)` over `GF(q²)` for prime `q ≡ 1 (mod 4)` -/

private lemma yamada_alpha_beta {q : ℕ} (hq : Nat.Prime q) (hq4 : q % 4 = 1) :
    let n := (q + 1) / 2
    have : NeZero n := ⟨by omega⟩
    ∃ α β : ZMod n → ℤ,
      (∀ x, α (-x) = α x) ∧
      (∀ x, β (-x) = β x) ∧
      (∀ x, α x = 1 ∨ α x = -1) ∧
      β 0 = 0 ∧
      (∀ x, x ≠ 0 → β x = 1 ∨ β x = -1) ∧
      (∀ k : ZMod n, (∑ x : ZMod n, (α x * α (x + k) + β x * β (x + k))) =
        if k = 0 then (q : ℤ) else 0) := by
  classical
  intro n _
  have : Fact q.Prime := ⟨hq⟩
  have hn_eq : 2 * n = q + 1 := by dsimp [n]; omega
  have hn_odd : Odd n := by refine ⟨(q - 1) / 4, ?_⟩; dsimp [n]; omega
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hq_ge5 : 5 ≤ q := by
    have := hq.two_le; omega
  have hq_odd : Odd q := by refine ⟨q / 2, ?_⟩; omega
  let K := GaloisField q 2
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card q 2 (by norm_num)]
  have hcardK_units : Fintype.card Kˣ = (q - 1) * (q + 1) := by
    rw [Fintype.card_units, hcardK]
    zify [show 1 ≤ q by omega, Nat.one_le_pow 2 q (by omega)]; ring
  have hcharK : ringChar K = q := by
    have := Algebra.ringChar_eq (ZMod q) K
    rw [ZMod.ringChar_zmod_n] at this
    exact this.symm
  have hchar_q : CharP K q := ringChar.of_eq hcharK
  have hadd_pow_q : ∀ x y : K, (x + y) ^ q = x ^ q + y ^ q := fun x y => by
    simpa [pow_one] using add_pow_char_pow (R := K) (p := q) (n := 1) (x := x) (y := y)
  have hneg_pow_q : ∀ x : K, (-x) ^ q = -(x ^ q) := fun x => hq_odd.neg_pow x
  let F : Subfield K :=
    { carrier := {x : K | x ^ q = x}
      mul_mem' := fun {x y} hx hy => by change (x * y) ^ q = x * y; rw [mul_pow, hx, hy]
      one_mem' := by simp
      add_mem' := fun {x y} hx hy => by change (x + y) ^ q = x + y; rw [hadd_pow_q, hx, hy]
      zero_mem' := by simp [show q ≠ 0 by omega]
      neg_mem' := fun {x} hx => by change (-x) ^ q = -x; rw [hneg_pow_q, hx]
      inv_mem' := fun {x} hx => by change x⁻¹ ^ q = x⁻¹; rw [inv_pow, hx] }
  let _ : Fintype F := Fintype.ofFinite F
  have hK_pow_q2 : ∀ x : K, x ^ (q ^ 2) = x := fun x => by
    simpa [hcardK] using FiniteField.pow_card x
  obtain ⟨ξ, hξ_gen⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_ξ : orderOf ξ = (q - 1) * (q + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξ_gen, Nat.card_eq_fintype_card, hcardK_units]
  let g : K := ξ
  have hg_ne : g ≠ 0 := ξ.ne_zero
  have hg_pow_eq_one_iff : ∀ m : ℕ, g ^ m = 1 ↔ (q - 1) * (q + 1) ∣ m := by
    intro m
    have h1 : g ^ m = 1 ↔ ξ ^ m = 1 := by
      constructor
      · intro h; exact Units.ext (by simpa [g] using h)
      · intro h; simpa [g] using congrArg Units.val h
    rw [h1, orderOf_dvd_iff_pow_eq_one.symm, hord_ξ]
  have hcardF : Fintype.card F = q := by
    have hle : Fintype.card F ≤ q := by
      let P : K[X] := X ^ q - X
      have hdeg : P.natDegree = q := by
        have hlt : (X : K[X]).natDegree < (X ^ q : K[X]).natDegree := by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      have hP_ne : P ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
      have hsub : (Finset.univ.image (fun x : F => (x : K))) ⊆ P.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        have ha : (a : K) ^ q = (a : K) := a.2
        simp [P, ha]
      calc Fintype.card F
          = (Finset.univ.image (fun x : F => (x : K))).card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = q := hdeg
    have hge : q ≤ Fintype.card F := by
      have hinj : Function.Injective (fun j : Fin (q - 1) => g ^ ((q + 1) * j.val)) := by
        have hlt_imp : ∀ a b : Fin (q - 1), a.val < b.val →
            g ^ ((q + 1) * a.val) = g ^ ((q + 1) * b.val) → False := by
          intro a b hlt hab
          have hdiff : g ^ ((q + 1) * (b.val - a.val)) = 1 := by
            have h1 : g ^ ((q + 1) * a.val) * g ^ ((q + 1) * (b.val - a.val)) =
                g ^ ((q + 1) * a.val) * 1 := by
              rw [← pow_add, ← mul_add, Nat.add_sub_of_le hlt.le, mul_one, hab]
            exact mul_left_cancel₀ (pow_ne_zero _ hg_ne) h1
          have hdvd := (hg_pow_eq_one_iff _).mp hdiff
          have hdvd2 : q - 1 ∣ b.val - a.val := by
            rcases hdvd with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            have : (q + 1) * (b.val - a.val) = (q + 1) * ((q - 1) * t) := by linarith
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          have hle' := Nat.le_of_dvd (by omega) hdvd2
          omega
        intro a b hab
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · exact hlt_imp a b hlt hab
        · exact hlt_imp b a hlt hab.symm
      let S : Finset K := insert 0 (Finset.univ.image (fun j : Fin (q - 1) => g ^ ((q + 1) * j.val)))
      have hS_card : S.card = q := by
        have h0 : (0 : K) ∉ Finset.univ.image (fun j : Fin (q - 1) => g ^ ((q + 1) * j.val)) := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro j; exact pow_ne_zero _ hg_ne
        rw [Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin]
        omega
      have hS_sub : S ⊆ Finset.univ.image (fun x : F => (x : K)) := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | ⟨j, rfl⟩
        · exact ⟨0, rfl⟩
        · refine ⟨⟨g ^ ((q + 1) * j.val), ?_⟩, rfl⟩
          change (g ^ ((q + 1) * j.val)) ^ q = g ^ ((q + 1) * j.val)
          rw [← pow_mul]
          have hmul : (q + 1) * j.val * q = (q + 1) * j.val + (q - 1) * (q + 1) * j.val := by
            zify [show 1 ≤ q by omega]; ring
          rw [hmul, pow_add,
            show g ^ ((q - 1) * (q + 1) * j.val) = (g ^ ((q - 1) * (q + 1))) ^ j.val from pow_mul _ _ _,
            (hg_pow_eq_one_iff _).mpr dvd_rfl, one_pow, mul_one]
      calc q = S.card := hS_card.symm
        _ ≤ (Finset.univ.image (fun x : F => (x : K))).card := Finset.card_le_card hS_sub
        _ = Fintype.card F := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    omega
  have hcharF_q : CharP F q := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff K q x]
    exact ⟨fun h => by simpa using congrArg F.subtype h,
           fun h => F.subtype.injective (by simpa using h)⟩⟩
  have hcharF_eq : ringChar F = q := ringChar.eq F q
  have hcharF : ringChar F ≠ 2 := by rw [hcharF_eq]; omega
  -- Trace Tr : K → F, x ↦ x + x^q
  have hTr_mem : ∀ x : K, x + x ^ q ∈ F := by
    intro x
    change (x + x ^ q) ^ q = x + x ^ q
    rw [hadd_pow_q, ← pow_mul, ← sq, hK_pow_q2, add_comm]
  let Tr : K → F := fun x => ⟨x + x ^ q, hTr_mem x⟩
  have hTr_add : ∀ x y : K, Tr (x + y) = Tr x + Tr y := by
    intro x y; ext; simp only [Tr, Subfield.coe_add]; rw [hadd_pow_q]; ring
  have hTr_smul : ∀ (a : F) (x : K), Tr ((a : K) * x) = a * Tr x := by
    intro a x; ext; simp only [Tr, Subfield.coe_mul]; rw [mul_pow, a.2]; ring
  have hTr_frob : ∀ x : K, Tr (x ^ q) = Tr x := by
    intro x; ext; simp only [Tr]; rw [← pow_mul, ← sq, hK_pow_q2, add_comm]
  -- c0 = g^(q+1) ∈ F is a non-square in F
  have hc0_mem : g ^ (q + 1) ∈ F := by
    change (g ^ (q + 1)) ^ q = g ^ (q + 1)
    rw [← pow_mul]
    have h1 : (q + 1) * q = (q + 1) + (q - 1) * (q + 1) := by zify [show 1 ≤ q by omega]; ring
    rw [h1, pow_add, (hg_pow_eq_one_iff _).mpr dvd_rfl, mul_one]
  let c0 : F := ⟨g ^ (q + 1), hc0_mem⟩
  have hc0_ne : c0 ≠ 0 := by
    intro h0; exact pow_ne_zero _ hg_ne (congrArg Subtype.val h0)
  have hc0_nsq : ¬ IsSquare c0 := by
    rintro ⟨y, hy⟩
    have hy_ne : y ≠ 0 := by rintro rfl; simp at hy; exact hc0_ne hy
    have hy_pow : y ^ (q - 1) = 1 := by
      have hcardFu : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, hcardF]
      have hu := pow_card_eq_one (x := Units.mk0 y hy_ne)
      rw [hcardFu] at hu
      exact congrArg Units.val hu
    have hc0_pow : c0 ^ ((q - 1) / 2) = 1 := by
      rw [hy, ← sq, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega, hy_pow]
    have hg_half : g ^ ((q + 1) * ((q - 1) / 2)) = 1 := by
      have := congrArg Subtype.val hc0_pow
      simpa [c0, ← pow_mul] using this
    have hdvd := (hg_pow_eq_one_iff _).mp hg_half
    have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
    have hlt : (q + 1) * ((q - 1) / 2) < (q - 1) * (q + 1) := by
      rw [mul_comm (q - 1)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hchi_c0 : (quadraticChar F c0 : ℤ) = -1 := by
    rw [quadraticChar_apply, quadraticCharFun]
    simp [hc0_ne, hc0_nsq]
  -- Define f(k) = χ_F(Tr(g^k))
  let f : ℕ → ℤ := fun k => (quadraticChar F (Tr (g ^ k)) : ℤ)
  have hf_shift : ∀ k : ℕ, f (k + (q + 1)) = -f k := by
    intro k
    dsimp only [f]
    rw [pow_add, mul_comm (g ^ k)]
    change (quadraticChar F (Tr ((c0 : K) * g ^ k)) : ℤ) = _
    rw [hTr_smul, map_mul, hchi_c0]; ring
  have hf_period2 : ∀ k : ℕ, f (k + 2 * (q + 1)) = f k := by
    intro k
    have h1 : k + 2 * (q + 1) = (k + (q + 1)) + (q + 1) := by ring
    rw [h1, hf_shift, hf_shift, neg_neg]
  have hf_period4n : ∀ k t : ℕ, f (k + 4 * n * t) = f k := by
    intro k t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : k + 4 * n * (t + 1) = (k + 4 * n * t) + 2 * (q + 1) := by rw [← hn_eq]; ring
      rw [h1, hf_period2, ih]
  have hf_mod4n : ∀ a b : ℕ, a % (4 * n) = b % (4 * n) → f a = f b := by
    intro a b hab
    have ha : a = a % (4 * n) + 4 * n * (a / (4 * n)) := by
      rw [add_comm]; exact (Nat.div_add_mod a (4 * n)).symm
    have hb : b = b % (4 * n) + 4 * n * (b / (4 * n)) := by
      rw [add_comm]; exact (Nat.div_add_mod b (4 * n)).symm
    rw [ha, hf_period4n, hab, ← hf_period4n (b % (4 * n)) (b / (4 * n)), ← hb]
  -- Zero criterion for Tr(g^k)
  have hneg1_eq : (-1 : K) = g ^ ((q - 1) * n) := by
    have h2 : (g ^ ((q - 1) * n)) ^ 2 = 1 := by
      rw [← pow_mul, (hg_pow_eq_one_iff _)]
      have : (q - 1) * n * 2 = (q - 1) * (q + 1) := by rw [← hn_eq]; ring
      rw [this]
    have hne1 : g ^ ((q - 1) * n) ≠ 1 := by
      intro h1
      have hdvd := (hg_pow_eq_one_iff _).mp h1
      have hle := Nat.le_of_dvd (Nat.mul_pos (by omega) hn_pos) hdvd
      have hlt : (q - 1) * n < (q - 1) * (q + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    rcases sq_eq_one_iff.mp h2 with h | h
    · exact absurd h hne1
    · exact h.symm
  have hTr_g_zero_iff : ∀ k : ℕ, Tr (g ^ k) = 0 ↔ k % (2 * n) = n := by
    intro k
    have h1 : Tr (g ^ k) = 0 ↔ g ^ (k * (q - 1)) = -1 := by
      constructor
      · intro h0
        have hval : g ^ k + (g ^ k) ^ q = 0 := congrArg Subtype.val h0
        have hq' : g ^ (k * q) = -(g ^ k) := by
          rw [pow_mul]; exact eq_neg_of_add_eq_zero_right hval
        have hmul : g ^ k * g ^ (k * (q - 1)) = g ^ k * (-1) := by
          rw [← pow_add, show k + k * (q - 1) = k * q by zify [show 1 ≤ q by omega]; ring, hq']
          ring
        exact mul_left_cancel₀ (pow_ne_zero _ hg_ne) hmul
      · intro hm1
        ext
        simp only [Tr, Subfield.coe_zero]
        rw [← pow_mul, show k * q = k + k * (q - 1) by zify [show 1 ≤ q by omega]; ring,
          pow_add, hm1]
        ring
    rw [h1, hneg1_eq]
    have h2 : g ^ (k * (q - 1)) = g ^ ((q - 1) * n) ↔
        (q - 1) * (q + 1) ∣ k * (q - 1) + (q - 1) * n := by
      have hneg_inv : g ^ ((q - 1) * n) * g ^ ((q - 1) * n) = 1 := by
        rw [← pow_add, (hg_pow_eq_one_iff _)]
        have : (q - 1) * n + (q - 1) * n = (q - 1) * (q + 1) := by rw [← hn_eq]; ring
        rw [this]
      constructor
      · intro heq
        apply (hg_pow_eq_one_iff _).mp
        rw [pow_add, heq, hneg_inv]
      · intro hdvd
        have hprod : g ^ (k * (q - 1)) * g ^ ((q - 1) * n) = 1 := by
          rw [← pow_add]; exact (hg_pow_eq_one_iff _).mpr hdvd
        calc g ^ (k * (q - 1))
            = g ^ (k * (q - 1)) * (g ^ ((q - 1) * n) * g ^ ((q - 1) * n)) := by
              rw [hneg_inv, mul_one]
          _ = (g ^ (k * (q - 1)) * g ^ ((q - 1) * n)) * g ^ ((q - 1) * n) := by ring
          _ = g ^ ((q - 1) * n) := by rw [hprod, one_mul]
    rw [h2]
    have h3 : (q - 1) * (q + 1) ∣ k * (q - 1) + (q - 1) * n ↔ 2 * n ∣ k + n := by
      rw [← hn_eq, show k * (q - 1) + (q - 1) * n = (q - 1) * (k + n) by ring]
      exact mul_dvd_mul_iff_left (by omega : q - 1 ≠ 0)
    rw [h3, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : n < 2 * n)]
    have hklt : k % (2 * n) < 2 * n := Nat.mod_lt k (by omega)
    constructor
    · intro hmod
      have hdiv := Nat.div_add_mod (k % (2 * n) + n) (2 * n)
      rw [hmod, add_zero] at hdiv
      have hq1 : (k % (2 * n) + n) / (2 * n) = 1 := by
        have hlt2 : (k % (2 * n) + n) / (2 * n) < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hpos1 : 0 < (k % (2 * n) + n) / (2 * n) := by
          by_contra hc
          have h0 : (k % (2 * n) + n) / (2 * n) = 0 := Nat.eq_zero_of_not_pos hc
          rw [h0, mul_zero] at hdiv; omega
        omega
      rw [hq1, mul_one] at hdiv; omega
    · intro hmod
      rw [hmod, show n + n = 2 * n by ring, Nat.mod_self]
  -- Symmetry formula for f
  have hf_sym_formula : ∀ t k : ℕ, k ≤ t * (q + 1) →
      f (t * (q + 1) - k) = (quadraticChar F c0 : ℤ) ^ (t + k) * f k := by
    intro t k hk
    have hpow : g ^ (t * (q + 1) - k) * g ^ (k * (q + 1)) =
        g ^ (t * (q + 1)) * (g ^ k) ^ q := by
      have h1 : g ^ (t * (q + 1) - k) * g ^ (k * (q + 1)) =
          g ^ ((t * (q + 1) - k) + k * (q + 1)) := (pow_add _ _ _).symm
      have h2 : g ^ (t * (q + 1)) * (g ^ k) ^ q = g ^ (t * (q + 1) + k * q) := by
        rw [← pow_mul, ← pow_add]
      rw [h1, h2]
      congr 1
      zify [hk]; ring
    have hc1 : g ^ (k * (q + 1)) = ((c0 ^ k : F) : K) := by
      rw [show ((c0 ^ k : F) : K) = (c0 : K) ^ k from map_pow F.subtype c0 k,
        show (c0 : K) = g ^ (q + 1) from rfl, ← pow_mul, mul_comm]
    have hc2 : g ^ (t * (q + 1)) = ((c0 ^ t : F) : K) := by
      rw [show ((c0 ^ t : F) : K) = (c0 : K) ^ t from map_pow F.subtype c0 t,
        show (c0 : K) = g ^ (q + 1) from rfl, ← pow_mul, mul_comm]
    have htr : c0 ^ k * Tr (g ^ (t * (q + 1) - k)) = c0 ^ t * Tr (g ^ k) := by
      rw [← hTr_smul, ← hc1, mul_comm (g ^ (k * (q + 1))), hpow, hc2, hTr_smul, hTr_frob]
    have hchi := congrArg (fun x : F => (quadraticChar F x : ℤ)) htr
    simp only [map_mul, map_pow] at hchi
    have hck : (quadraticChar F c0 : ℤ) ^ k * (quadraticChar F c0 : ℤ) ^ k = 1 := by
      rw [hchi_c0, ← pow_add, ← two_mul, pow_mul]; norm_num
    calc f (t * (q + 1) - k)
        = (quadraticChar F c0 : ℤ) ^ k * ((quadraticChar F c0 : ℤ) ^ k * f (t * (q + 1) - k)) := by
          rw [← mul_assoc, hck, one_mul]
      _ = (quadraticChar F c0 : ℤ) ^ k * ((quadraticChar F c0 : ℤ) ^ t * f k) := by
          rw [hchi]
      _ = (quadraticChar F c0 : ℤ) ^ (t + k) * f k := by rw [pow_add]; ring
  -- Define α, β on ZMod n
  let α : ZMod n → ℤ := fun x => f (4 * x.val)
  let β : ZMod n → ℤ := fun x => f (4 * x.val + n)
  have hα_val : ∀ m : ℕ, α (m : ZMod n) = f (4 * m) := by
    intro m
    dsimp [α]
    apply hf_mod4n
    rw [ZMod.val_natCast]
    have hdiv : 4 * (m % n) % (4 * n) = 4 * m % (4 * n) := by
      have hm : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
      conv_rhs => rw [hm, mul_add, show 4 * (n * (m / n)) = 4 * n * (m / n) by ring,
        Nat.mul_add_mod]
    exact hdiv
  have hβ_val : ∀ m : ℕ, β (m : ZMod n) = f (4 * m + n) := by
    intro m
    dsimp [β]
    apply hf_mod4n
    rw [ZMod.val_natCast]
    have hm : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
    conv_rhs => rw [hm, mul_add, show 4 * (n * (m / n)) + 4 * (m % n) + n =
      4 * n * (m / n) + (4 * (m % n) + n) by ring, Nat.mul_add_mod]
  refine ⟨α, β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- α(-x) = α(x)
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by rw [← ZMod.natCast_zmod_val x, h]; simp))
      have hx_lt : x.val < n := x.val_lt
      have hneg_val : (-x).val = n - x.val := by simp [ZMod.neg_val, hx]
      simp only [α, hneg_val]
      have heq : 4 * (n - x.val) = 2 * (q + 1) - 4 * x.val := by omega
      rw [heq, hf_sym_formula 2 (4 * x.val) (by omega), hchi_c0]
      have heven : Even (2 + 4 * x.val) := ⟨1 + 2 * x.val, by ring⟩
      rw [heven.neg_one_pow, one_mul]
  · -- β(-x) = β(x)
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_lt : x.val < n := x.val_lt
      have hneg_val : (-x).val = n - x.val := by simp [ZMod.neg_val, hx]
      simp only [β, hneg_val]
      have heq : 4 * (n - x.val) + n = 3 * (q + 1) - (4 * x.val + n) := by omega
      rw [heq, hf_sym_formula 3 (4 * x.val + n) (by omega), hchi_c0]
      rcases hn_odd with ⟨u, hu⟩
      have heven : Even (3 + (4 * x.val + n)) := ⟨2 + 2 * x.val + u, by omega⟩
      rw [heven.neg_one_pow, one_mul]
  · -- α x = ±1
    intro x
    have hnz : Tr (g ^ (4 * x.val)) ≠ 0 := by
      rw [ne_eq, hTr_g_zero_iff]
      intro hmod
      have hpar := congrArg (· % 2) hmod
      rw [Nat.mod_mod_of_dvd _ ⟨n, rfl⟩] at hpar
      rcases hn_odd with ⟨u, hu⟩; omega
    exact sq_eq_one_iff.mp (quadraticChar_sq_one hnz)
  · -- β 0 = 0
    simp only [β, ZMod.val_zero, mul_zero, zero_add, f]
    have hz : Tr (g ^ n) = 0 := (hTr_g_zero_iff n).mpr (Nat.mod_eq_of_lt (by omega))
    simp [hz]
  · -- β x = ±1 for x ≠ 0
    intro x hx
    have hnz : Tr (g ^ (4 * x.val + n)) ≠ 0 := by
      rw [ne_eq, hTr_g_zero_iff]
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by rw [← ZMod.natCast_zmod_val x, h]; simp))
      have hx_lt : x.val < n := x.val_lt
      intro hmod
      have hdvd : 2 * n ∣ 4 * x.val := by
        refine ⟨(4 * x.val + n) / (2 * n), ?_⟩
        have hdiv := Nat.div_add_mod (4 * x.val + n) (2 * n)
        rw [hmod] at hdiv; omega
      have hdvd2 : n ∣ 2 * x.val := by
        rcases hdvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h2 : 2 * (2 * x.val) = 2 * (n * t) := by
          calc 2 * (2 * x.val) = 4 * x.val := by ring
            _ = 2 * n * t := ht
            _ = 2 * (n * t) := by ring
        omega
      have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hn_odd
      have hdvd3 : n ∣ x.val := hcop.dvd_of_dvd_mul_left hdvd2
      have hle := Nat.le_of_dvd hx_pos hdvd3
      omega
    exact sq_eq_one_iff.mp (quadraticChar_sq_one hnz)
  · -- Autocorrelation
    intro k
    have hterm : ∀ x : ZMod n,
        α x * α (x + k) + β x * β (x + k) =
          f (4 * x.val) * f (4 * x.val + 4 * k.val) +
          f (4 * x.val + n) * f (4 * x.val + n + 4 * k.val) := by
      intro x
      have hx1 : x + k = ((x.val + k.val : ℕ) : ZMod n) := by simp
      rw [hx1, hα_val, hβ_val]
      simp only [α, β]
      congr 2 <;> congr 1 <;> ring
    simp_rw [hterm]
    -- Re-index sum over ZMod n as sum over r : Fin (q + 1) of f r * f (r + 4 * k.val)
    have hprod_per : ∀ a b : ℕ, a % (2 * n) = b % (2 * n) →
        f a * f (a + 4 * k.val) = f b * f (b + 4 * k.val) := by
      intro a b hab
      have hshift_prod : ∀ r t : ℕ,
          f (r + 2 * n * t) * f (r + 2 * n * t + 4 * k.val) = f r * f (r + 4 * k.val) := by
        intro r t
        induction t with
        | zero => simp
        | succ t ih =>
          have h1 : r + 2 * n * (t + 1) = (r + 2 * n * t) + (q + 1) := by rw [← hn_eq]; ring
          have h2 : r + 2 * n * (t + 1) + 4 * k.val = (r + 2 * n * t + 4 * k.val) + (q + 1) := by
            rw [← hn_eq]; ring
          rw [h2, h1, hf_shift, hf_shift, neg_mul_neg, ih]
      have ha : a = a % (2 * n) + 2 * n * (a / (2 * n)) := by
        rw [add_comm]; exact (Nat.div_add_mod a (2 * n)).symm
      have hb : b = b % (2 * n) + 2 * n * (b / (2 * n)) := by
        rw [add_comm]; exact (Nat.div_add_mod b (2 * n)).symm
      rw [ha, hshift_prod, hab, ← hshift_prod (b % (2 * n)) (b / (2 * n)), ← hb]
    have hsum_q1 :
        (∑ x : ZMod n, (f (4 * x.val) * f (4 * x.val + 4 * k.val) +
          f (4 * x.val + n) * f (4 * x.val + n + 4 * k.val))) =
        ∑ r : Fin (q + 1), f r.val * f (r.val + 4 * k.val) := by
      let ev : Bool × ZMod n → Fin (q + 1) := fun p =>
        ⟨(if p.1 then 4 * p.2.val + n else 4 * p.2.val) % (q + 1), Nat.mod_lt _ (by omega)⟩
      have hev_inj : Function.Injective ev := by
        intro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ heq
        have hval := congrArg Fin.val heq
        simp only [ev, ← hn_eq] at hval
        have hpar : b₁ = b₂ := by
          have h2 := congrArg (· % 2) hval
          rw [Nat.mod_mod_of_dvd _ ⟨n, rfl⟩, Nat.mod_mod_of_dvd _ ⟨n, rfl⟩] at h2
          rcases hn_odd with ⟨u, hu⟩
          cases b₁ <;> cases b₂ <;> simp at h2 ⊢ <;> omega
        subst hpar
        congr 1
        have hmod : (4 * x₁.val) % (2 * n) = (4 * x₂.val) % (2 * n) := by
          cases b₁
          · simpa using hval
          · simp only [↓reduceIte] at hval
            have hadd : (4 * x₁.val + n + n) % (2 * n) = (4 * x₂.val + n + n) % (2 * n) := by
              rw [Nat.add_mod, hval, ← Nat.add_mod]
            simpa [add_assoc, show n + n = 2 * n by ring, Nat.add_mod_right] using hadd
        have hmod_n : (2 * x₁.val) % n = (2 * x₂.val) % n := by
          have h1 : 2 * ((2 * x₁.val) % n) = 2 * ((2 * x₂.val) % n) := by
            rw [← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left,
              show 2 * (2 * x₁.val) = 4 * x₁.val by ring,
              show 2 * (2 * x₂.val) = 4 * x₂.val by ring]
            exact hmod
          omega
        have h2eq : (2 : ZMod n) * x₁ = (2 : ZMod n) * x₂ := by
          have : ((2 * x₁.val : ℕ) : ZMod n) = ((2 * x₂.val : ℕ) : ZMod n) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod_n
          simpa using this
        have hunit : IsUnit (2 : ZMod n) := by
          change IsUnit ((2 : ℕ) : ZMod n)
          rw [ZMod.isUnit_iff_coprime]
          exact Nat.coprime_two_left.mpr hn_odd
        exact hunit.mul_left_cancel h2eq
      have hcard_eq : Fintype.card (Bool × ZMod n) = Fintype.card (Fin (q + 1)) := by
        rw [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fin, hn_eq]
      let e : Bool × ZMod n ≃ Fin (q + 1) :=
        Equiv.ofBijective ev ((Fintype.bijective_iff_injective_and_card ev).mpr ⟨hev_inj, hcard_eq⟩)
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rw [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        apply hprod_per
        simp [e, ev, hn_eq]
      · refine Finset.sum_congr rfl fun x _ => ?_
        apply hprod_per
        simp [e, ev, hn_eq]
    rw [hsum_q1]
    -- Multiply by (q - 1) to get sum over all K
    have hmul_q1 :
        ((q - 1 : ℕ) : ℤ) * (∑ r : Fin (q + 1), f r.val * f (r.val + 4 * k.val)) =
        ∑ x : K, (quadraticChar F (Tr x) : ℤ) * (quadraticChar F (Tr (g ^ (4 * k.val) * x)) : ℤ) := by
      have h0 : (quadraticChar F (Tr (0 : K)) : ℤ) *
          (quadraticChar F (Tr (g ^ (4 * k.val) * 0)) : ℤ) = 0 := by
        have : Tr (0 : K) = 0 := by ext; simp [Tr, show q ≠ 0 by omega]
        simp [this]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K)), h0, add_zero]
      let φ : Fin (q - 1) × Fin (q + 1) → K := fun p =>
        g ^ ((q + 1) * p.1.val + p.2.val)
      have hφ_inj : Function.Injective φ := by
        intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
        have hlt_bound : ∀ (a : Fin (q - 1)) (b : Fin (q + 1)),
            (q + 1) * a.val + b.val < (q - 1) * (q + 1) := fun a b => by
          have ha1 : a.val + 1 ≤ q - 1 := a.isLt
          calc (q + 1) * a.val + b.val < (q + 1) * a.val + (q + 1) := Nat.add_lt_add_left b.isLt _
            _ = (a.val + 1) * (q + 1) := by ring
            _ ≤ (q - 1) * (q + 1) := Nat.mul_le_mul_right _ ha1
        have hlt1 := hlt_bound a₁ b₁
        have hlt2 := hlt_bound a₂ b₂
        have hidx : (q + 1) * a₁.val + b₁.val = (q + 1) * a₂.val + b₂.val := by
          have hlt_false : ∀ (x₁ : Fin (q - 1)) (y₁ : Fin (q + 1))
              (x₂ : Fin (q - 1)) (y₂ : Fin (q + 1)),
              (q + 1) * x₁.val + y₁.val < (q + 1) * x₂.val + y₂.val →
              g ^ ((q + 1) * x₁.val + y₁.val) = g ^ ((q + 1) * x₂.val + y₂.val) → False := by
            intro x₁ y₁ x₂ y₂ hlt heq'
            have h1 : g ^ (((q + 1) * x₂.val + y₂.val) - ((q + 1) * x₁.val + y₁.val)) = 1 := by
              have hm : g ^ ((q + 1) * x₁.val + y₁.val) *
                  g ^ (((q + 1) * x₂.val + y₂.val) - ((q + 1) * x₁.val + y₁.val)) =
                  g ^ ((q + 1) * x₁.val + y₁.val) * 1 := by
                rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]; exact heq'.symm
              exact mul_left_cancel₀ (pow_ne_zero _ hg_ne) hm
            have hdvd := (hg_pow_eq_one_iff _).mp h1
            have hle := Nat.le_of_dvd (by omega) hdvd
            have := hlt_bound x₂ y₂
            omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact hlt_false a₁ b₁ a₂ b₂ hlt heq
          · exact hlt_false a₂ b₂ a₁ b₁ hlt heq.symm
        have ha : a₁.val = a₂.val := by
          have h1 := congrArg (· / (q + 1)) hidx
          rwa [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt b₁.isLt, Nat.div_eq_of_lt b₂.isLt, add_zero, add_zero] at h1
        have hb : b₁.val = b₂.val := by rw [ha] at hidx; omega
        exact Prod.ext (Fin.ext ha) (Fin.ext hb)
      have hsum_er :
          (∑ x ∈ Finset.univ.erase (0 : K),
            (quadraticChar F (Tr x) : ℤ) * (quadraticChar F (Tr (g ^ (4 * k.val) * x)) : ℤ)) =
          ∑ p : Fin (q - 1) × Fin (q + 1),
            (quadraticChar F (Tr (φ p)) : ℤ) * (quadraticChar F (Tr (g ^ (4 * k.val) * φ p)) : ℤ) := by
        symm
        refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
        · intro p _; exact Finset.mem_erase.mpr ⟨pow_ne_zero _ hg_ne, Finset.mem_univ _⟩
        · intro p₁ _ p₂ _ h; exact hφ_inj h
        · intro x hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          obtain ⟨t, ht⟩ := hξ_gen (Units.mk0 x hx0)
          let m := (t % ((q - 1) * (q + 1) : ℤ)).toNat
          have hposZ : (0 : ℤ) < ((q - 1) * (q + 1) : ℤ) :=
            mul_pos (by omega) (by omega)
          have hm_lt : m < (q - 1) * (q + 1) := by
            have h1 := Int.emod_nonneg t hposZ.ne'
            have h2 := Int.emod_lt_of_pos t hposZ
            zify [show 1 ≤ q by omega]
            rw [Int.toNat_of_nonneg h1]
            exact h2
          have hgm : g ^ m = x := by
            have h1 : ξ ^ (m : ℤ) = ξ ^ t := by
              have hdiv : (((q - 1) * (q + 1) : ℕ) : ℤ) ∣ (m : ℤ) - t := by
                have hnn := Int.emod_nonneg t hposZ.ne'
                have hmeq : (m : ℤ) = t % ((q - 1) * (q + 1) : ℤ) := Int.toNat_of_nonneg hnn
                rw [hmeq]
                refine ⟨-(t / ((q - 1) * (q + 1) : ℤ)), ?_⟩
                have hdm := Int.mul_ediv_add_emod t ((q - 1) * (q + 1) : ℤ)
                push_cast [show 1 ≤ q by omega]
                linarith only [hdm]
              rw [← hord_ξ] at hdiv
              have hz : ξ ^ ((m : ℤ) - t) = 1 := orderOf_dvd_iff_zpow_eq_one.mp hdiv
              rw [zpow_sub ξ (m : ℤ) t] at hz
              exact eq_of_mul_inv_eq_one hz
            have h2 := congrArg Units.val (h1.trans ht)
            simpa [g] using h2
          refine ⟨(⟨m / (q + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm_lt)⟩,
                   ⟨m % (q + 1), Nat.mod_lt m (by omega)⟩), Finset.mem_univ _, ?_⟩
          simp only [φ, Nat.div_add_mod, hgm]
        · intro _ _; rfl
      rw [hsum_er, Fintype.sum_prod_type]
      have hinner : ∀ a : Fin (q - 1),
          (∑ b : Fin (q + 1),
            (quadraticChar F (Tr (φ (a, b))) : ℤ) *
            (quadraticChar F (Tr (g ^ (4 * k.val) * φ (a, b))) : ℤ)) =
          ∑ r : Fin (q + 1), f r.val * f (r.val + 4 * k.val) := by
        intro a
        refine Finset.sum_congr rfl fun r _ => ?_
        have hφa : φ (a, r) = ((c0 ^ a.val : F) : K) * g ^ r.val := by
          dsimp only [φ]
          rw [show ((c0 ^ a.val : F) : K) = (c0 : K) ^ a.val from map_pow F.subtype c0 a.val,
            show (c0 : K) = g ^ (q + 1) from rfl, ← pow_mul, ← pow_add]
        have hφa2 : g ^ (4 * k.val) * φ (a, r) = ((c0 ^ a.val : F) : K) * g ^ (r.val + 4 * k.val) := by
          rw [hφa, pow_add]; ring
        rw [hφa2, hφa, hTr_smul, hTr_smul, map_mul, map_mul]
        have hsq : (quadraticChar F (c0 ^ a.val) : ℤ) * (quadraticChar F (c0 ^ a.val) : ℤ) = 1 := by
          rw [map_pow, hchi_c0, ← pow_add, ← two_mul, pow_mul]; norm_num
        dsimp [f]
        calc (quadraticChar F (c0 ^ a.val) : ℤ) * (quadraticChar F (Tr (g ^ r.val)) : ℤ) *
              ((quadraticChar F (c0 ^ a.val) : ℤ) * (quadraticChar F (Tr (g ^ (r.val + 4 * k.val))) : ℤ))
            = ((quadraticChar F (c0 ^ a.val) : ℤ) * (quadraticChar F (c0 ^ a.val) : ℤ)) *
              ((quadraticChar F (Tr (g ^ r.val)) : ℤ) * (quadraticChar F (Tr (g ^ (r.val + 4 * k.val))) : ℤ)) := by
              ring
          _ = _ := by rw [hsq, one_mul]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hq1_ne : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
    apply mul_left_cancel₀ hq1_ne
    rw [hmul_q1]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, ZMod.val_zero, mul_zero, pow_zero, one_mul]
      -- Find x0 with Tr x0 ≠ 0 (g^0 = 1 has Tr 1 = 2 ≠ 0!)
      have hTr1 : Tr (1 : K) ≠ 0 := by
        intro h0
        have hv : (1 : K) + (1 : K) ^ q = 0 := congrArg Subtype.val h0
        rw [one_pow] at hv
        have h2 : (2 : K) = 0 := by linear_combination hv
        have hdvd : q ∣ 2 := (CharP.cast_eq_zero_iff K q 2).mp (by simpa using h2)
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega
      have hsurj : Function.Surjective Tr := by
        intro u
        refine ⟨((u * (Tr 1)⁻¹ : F) : K) * 1, ?_⟩
        rw [hTr_smul, mul_assoc, inv_mul_cancel₀ hTr1, mul_one]
      have hfiber_card : ∀ u : F, (Finset.univ.filter (fun x : K => Tr x = u)).card = q := by
        have hker : (Finset.univ.filter (fun x : K => Tr x = 0)).card = q := by
          have hcard_all : ∀ u : F,
              (Finset.univ.filter (fun x : K => Tr x = u)).card =
              (Finset.univ.filter (fun x : K => Tr x = 0)).card := by
            intro u
            obtain ⟨x0, hx0⟩ := hsurj u
            refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              have : Tr (x - x0) = Tr x - Tr x0 := by
                have := hTr_add (x - x0) x0
                rw [sub_add_cancel] at this
                exact eq_sub_of_add_eq this.symm
              rw [this, hx, hx0, sub_self]
            · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
            · intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              refine ⟨y + x0, ?_, add_sub_cancel_right y x0⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hTr_add, hy, hx0, zero_add]
          have hsum_fib := Finset.card_eq_sum_card_fiberwise
            (f := Tr) (s := (Finset.univ : Finset K)) (t := (Finset.univ : Finset F))
            (fun _ _ => Finset.mem_univ _)
          simp_rw [hcard_all, Finset.sum_const, Finset.card_univ, hcardK, hcardF, smul_eq_mul] at hsum_fib
          rw [sq] at hsum_fib
          exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hsum_fib).symm
        intro u
        obtain ⟨x0, hx0⟩ := hsurj u
        refine Eq.trans ?_ hker
        refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have : Tr (x - x0) = Tr x - Tr x0 := by
            have := hTr_add (x - x0) x0
            rw [sub_add_cancel] at this
            exact eq_sub_of_add_eq this.symm
          rw [this, hx, hx0, sub_self]
        · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨y + x0, ?_, add_sub_cancel_right y x0⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hTr_add, hy, hx0, zero_add]
      rw [← Finset.sum_fiberwise_of_maps_to (g := Tr) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      have hterm_u : ∀ u : F,
          (∑ x ∈ Finset.univ.filter (fun x : K => Tr x = u),
            (quadraticChar F (Tr x) : ℤ) * (quadraticChar F (Tr x) : ℤ)) =
          (q : ℤ) * (if u = 0 then 0 else 1) := by
        intro u
        have hconst : ∀ x ∈ Finset.univ.filter (fun x : K => Tr x = u),
            (quadraticChar F (Tr x) : ℤ) * (quadraticChar F (Tr x) : ℤ) =
            if u = 0 then 0 else 1 := by
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
          by_cases hu : u = 0
          · simp [hu]
          · simp only [hu, ↓reduceIte]
            rw [← sq]; exact quadraticChar_sq_one hu
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfiber_card u, nsmul_eq_mul]
      simp_rw [hterm_u, ← Finset.mul_sum]
      have hcount : (∑ u : F, (if u = 0 then (0 : ℤ) else 1)) = ((q - 1 : ℕ) : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
        have : (Finset.univ.filter (fun u : F => ¬ u = 0)) = Finset.univ.erase 0 := by
          ext u; simp [Finset.mem_erase]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardF]
      rw [hcount]; ring
    · -- k ≠ 0: map x ↦ (Tr x, Tr (g^(4k) * x)) is a bijection K ≃ F × F
      simp only [hk, ↓reduceIte, mul_zero]
      let a : K := g ^ (4 * k.val)
      have ha_not_F : a ^ q ≠ a := by
        intro haq
        have h1 : g ^ (4 * k.val * (q - 1)) = 1 := by
          have hm : g ^ (4 * k.val) * g ^ (4 * k.val * (q - 1)) = g ^ (4 * k.val) * 1 := by
            rw [← pow_add, show 4 * k.val + 4 * k.val * (q - 1) = 4 * k.val * q by
              zify [show 1 ≤ q by omega]; ring, pow_mul, mul_one]
            exact haq
          exact mul_left_cancel₀ (pow_ne_zero _ hg_ne) hm
        have hdvd := (hg_pow_eq_one_iff _).mp h1
        have hdvd2 : q + 1 ∣ 4 * k.val := by
          rw [mul_comm (4 * k.val)] at hdvd
          exact (mul_dvd_mul_iff_left (by omega : q - 1 ≠ 0)).mp hdvd
        have hdvd3 : n ∣ 2 * k.val := by
          rw [← hn_eq] at hdvd2
          rcases hdvd2 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have h2 : 2 * (2 * k.val) = 2 * (n * t) := by
            calc 2 * (2 * k.val) = 4 * k.val := by ring
              _ = 2 * n * t := ht
              _ = 2 * (n * t) := by ring
          omega
        have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hn_odd
        have hdvd4 : n ∣ k.val := hcop.dvd_of_dvd_mul_left hdvd3
        have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (by rw [← ZMod.natCast_zmod_val k, h]; simp))
        have hle := Nat.le_of_dvd hk_pos hdvd4
        have := k.val_lt
        omega
      let ψ : K → F × F := fun x => (Tr x, Tr (a * x))
      have hψ_inj : Function.Injective ψ := by
        intro x₁ x₂ heq
        have hsub1 : Tr (x₁ - x₂) = 0 := by
          have h1 := congrArg Prod.fst heq
          have h2 := hTr_add (x₁ - x₂) x₂
          rw [sub_add_cancel] at h2
          have : Tr (x₁ - x₂) + Tr x₂ = Tr x₂ := h2.symm.trans h1
          exact add_eq_right.mp this
        have hsub2 : Tr (a * (x₁ - x₂)) = 0 := by
          have h1 := congrArg Prod.snd heq
          have h2 := hTr_add (a * (x₁ - x₂)) (a * x₂)
          rw [← mul_add, sub_add_cancel] at h2
          have : Tr (a * (x₁ - x₂)) + Tr (a * x₂) = Tr (a * x₂) := h2.symm.trans h1
          exact add_eq_right.mp this
        by_contra hne
        have hd_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
        have hv1 : (x₁ - x₂) ^ q = -(x₁ - x₂) :=
          eq_neg_of_add_eq_zero_right (congrArg Subtype.val hsub1)
        have hv2 : (a * (x₁ - x₂)) ^ q = -(a * (x₁ - x₂)) :=
          eq_neg_of_add_eq_zero_right (congrArg Subtype.val hsub2)
        rw [mul_pow, hv1] at hv2
        have haq : a ^ q * (x₁ - x₂) = a * (x₁ - x₂) := by linear_combination -hv2
        exact ha_not_F (mul_right_cancel₀ hd_ne haq)
      have hcard_KF : Fintype.card K = Fintype.card (F × F) := by
        rw [Fintype.card_prod, hcardK, hcardF, sq]
      let eψ : K ≃ F × F :=
        Equiv.ofBijective ψ ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_KF⟩)
      have hrew :
          (∑ x : K, (quadraticChar F (Tr x) : ℤ) * (quadraticChar F (Tr (a * x)) : ℤ)) =
          ∑ p : F × F, (quadraticChar F p.1 : ℤ) * (quadraticChar F p.2 : ℤ) :=
        Equiv.sum_comp eψ (fun p : F × F => (quadraticChar F p.1 : ℤ) * (quadraticChar F p.2 : ℤ))
      change (∑ x : K, (quadraticChar F (Tr x) : ℤ) * (quadraticChar F (Tr (a * x)) : ℤ)) = 0
      rw [hrew, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, quadraticChar_sum_zero hcharF, mul_zero, Finset.sum_const_zero]

/- ## Section 3: Zero-diagonal Szöllősi array → dephased quaternary core `Z` -/

private lemma quat_gram_right_to_left {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℕ} (hc : c ≠ 0)
    (Cr Ci : Matrix ι ι ℤ)
    (hdiag : Cr * Crᵀ + Ci * Ciᵀ = (c : ℤ) • (1 : Matrix ι ι ℤ))
    (hskew : Ci * Crᵀ = Cr * Ciᵀ) :
    Crᵀ * Cr + Ciᵀ * Ci = (c : ℤ) • (1 : Matrix ι ι ℤ) ∧ Ciᵀ * Cr = Crᵀ * Ci := by
  let Mr : Matrix ι ι ℚ := Cr.map (Int.cast : ℤ → ℚ)
  let Mi : Matrix ι ι ℚ := Ci.map (Int.cast : ℤ → ℚ)
  let M : Matrix (Bool × ι) (Bool × ι) ℚ := Matrix.of fun a b =>
    match a.1, b.1 with
    | false, false => Mr a.2 b.2
    | false, true => -Mi a.2 b.2
    | true, false => Mi a.2 b.2
    | true, true => Mr a.2 b.2
  have hdiagQ : Mr * Mrᵀ + Mi * Miᵀ = (c : ℚ) • (1 : Matrix ι ι ℚ) := by
    ext i j
    have h := congrArg (fun X : Matrix ι ι ℤ => (X i j : ℚ)) hdiag
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Int.cast_ite, Int.cast_one, Int.cast_zero] at h ⊢
    simpa [Mr, Mi] using h
  have hskewQ : Mi * Mrᵀ = Mr * Miᵀ := by
    ext i j
    have h := congrArg (fun X : Matrix ι ι ℤ => (X i j : ℚ)) hskew
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul] at h ⊢
    simpa [Mr, Mi] using h
  have hMMt : M * Mᵀ = (c : ℚ) • (1 : Matrix (Bool × ι) (Bool × ι) ℚ) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases a <;> cases b
    · have h := congrArg (fun X : Matrix ι ι ℚ => X i j) hdiagQ
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h
      simpa [M, add_comm] using h
    · have h := congrArg (fun X : Matrix ι ι ℚ => X i j) hskewQ
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
      simp only [M, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, Prod.mk.injEq,
        Bool.false_eq_true, false_and, ↓reduceIte, mul_zero]
      linarith
    · have h := congrArg (fun X : Matrix ι ι ℚ => X i j) hskewQ
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
      simp only [M, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib, Prod.mk.injEq,
        Bool.true_eq_false, false_and, ↓reduceIte, mul_zero]
      linarith
    · have h := congrArg (fun X : Matrix ι ι ℚ => X i j) hdiagQ
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h
      simpa [M, add_comm] using h
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hright : M * ((c : ℚ)⁻¹ • Mᵀ) = 1 := by
    rw [Matrix.mul_smul, hMMt, smul_smul, inv_mul_cancel₀ hcQ, one_smul]
  have hleft : ((c : ℚ)⁻¹ • Mᵀ) * M = 1 := mul_eq_one_comm.mp hright
  have hMtM : Mᵀ * M = (c : ℚ) • (1 : Matrix (Bool × ι) (Bool × ι) ℚ) := by
    rw [Matrix.smul_mul] at hleft
    have := congrArg (fun X => (c : ℚ) • X) hleft
    rwa [smul_smul, mul_inv_cancel₀ hcQ, one_smul] at this
  constructor
  · ext i j
    have h := congrArg (fun X : Matrix (Bool × ι) (Bool × ι) ℚ => X (false, i) (false, j)) hMtM
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      M, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, true_and,
      smul_eq_mul] at h
    have hZ : ((Crᵀ * Cr + Ciᵀ * Ci) i j : ℚ) = (((c : ℤ) • (1 : Matrix ι ι ℤ)) i j : ℚ) := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
      simpa [Mr, Mi, add_comm] using h
    exact_mod_cast hZ
  · ext i j
    have h := congrArg (fun X : Matrix (Bool × ι) (Bool × ι) ℚ => X (false, i) (true, j)) hMtM
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      M, Matrix.of_apply, mul_neg, Finset.sum_neg_distrib, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero] at h
    have hZ : ((Ciᵀ * Cr) i j : ℚ) = ((Crᵀ * Ci) i j : ℚ) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
      change (∑ k, Mi k i * Mr k j) = ∑ k, Mr k i * Mi k j
      linarith
    exact_mod_cast hZ

private lemma dephased_core_of_szollosi {m : ℕ} [NeZero m] (hm : 1 ≤ m)
    (a b c d : ZMod m → ℤ)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha_pm : ∀ x, x ≠ 0 → a x = 1 ∨ a x = -1)
    (hb_pm : ∀ x, x ≠ 0 → b x = 1 ∨ b x = -1)
    (ha_sym : ∀ x, a (-x) = a x) (hb_sym : ∀ x, b (-x) = b x)
    (hc_pm : ∀ x, c x = 1 ∨ c x = -1) (hd_pm : ∀ x, d x = 1 ∨ d x = -1)
    (hpaf : ∀ k : ZMod m, k ≠ 0 →
      (∑ x : ZMod m, (a x * a (x + k) + b x * b (x + k) + c x * c (x + k) + d x * d (x + k))) = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (Zr Zi : Matrix ι ι ℤ),
      Fintype.card ι = 2 * m - 1 ∧
      (∀ i, Zr i i = 0 ∧ Zi i i = 0) ∧
      (∀ i j, i ≠ j → IsQuatUnit (Zr i j) (Zi i j)) ∧
      Zr * Jmat2 ι = 0 ∧ Jmat2 ι * Zr = 0 ∧
      Zi * Jmat2 ι = 0 ∧ Jmat2 ι * Zi = 0 ∧
      Zr * Zrᵀ + Zi * Ziᵀ = ((2 * m - 1 : ℕ) : ℤ) • (1 : Matrix ι ι ℤ) - Jmat2 ι ∧
      Zi * Zrᵀ = Zr * Ziᵀ ∧
      Zrᵀ * Zr + Ziᵀ * Zi = ((2 * m - 1 : ℕ) : ℤ) • (1 : Matrix ι ι ℤ) - Jmat2 ι ∧
      Ziᵀ * Zr = Zrᵀ * Zi := by
  let circ : (ZMod m → ℤ) → Matrix (ZMod m) (ZMod m) ℤ := fun f => Matrix.of fun i j => f (j - i)
  let R : Matrix (ZMod m) (ZMod m) ℤ := Matrix.of fun i j => if i + j = 0 then 1 else 0
  have hR_sym : Rᵀ = R := by
    ext i j; simp [R, add_comm]
  have hR_sq : R * R = 1 := by
    ext i j
    simp only [Matrix.mul_apply, R, Matrix.of_apply, Matrix.one_apply]
    have h1 : (∑ k : ZMod m, (if i + k = 0 then (1 : ℤ) else 0) * (if k + j = 0 then 1 else 0)) =
        ∑ k : ZMod m, if k = -i then (if -i + j = 0 then (1 : ℤ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = -i
      · subst hk; simp
      · have hne : i + k ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_right h)
        simp [hk, hne]
    rw [h1, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · have : -i + j ≠ 0 := fun h => hij (by linear_combination -h)
      simp [hij, this]
  have hcirc_comm : ∀ f g : ZMod m → ℤ, circ f * circ g = circ g * circ f := by
    intro f g; ext i j
    simp only [Matrix.mul_apply, circ, Matrix.of_apply]
    let e : ZMod m ≃ ZMod m :=
      { toFun := fun k => i + j - k
        invFun := fun k => i + j - k
        left_inv := fun k => by ring
        right_inv := fun k => by ring }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, Equiv.coe_fn_mk]
    have h1 : i + j - k - i = j - k := by ring
    have h2 : j - (i + j - k) = k - i := by ring
    rw [h1, h2, mul_comm]
  have hcirc_T : ∀ f : ZMod m → ℤ, (circ f)ᵀ = circ (fun t => f (-t)) := by
    intro f; ext i j; simp [circ, neg_sub]
  have hcirc_R : ∀ f : ZMod m → ℤ, R * circ f * R = (circ f)ᵀ := by
    intro f; ext i j
    simp only [Matrix.mul_apply, R, circ, Matrix.of_apply, Matrix.transpose_apply]
    have h1 : ∀ k : ZMod m, (∑ l : ZMod m, (if i + l = 0 then (1 : ℤ) else 0) * f (k - l)) =
        f (k + i) := by
      intro k
      have : (∑ l : ZMod m, (if i + l = 0 then (1 : ℤ) else 0) * f (k - l)) =
          ∑ l : ZMod m, if l = -i then f (k - (-i)) else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : l = -i
        · subst hl; simp
        · have hne : i + l ≠ 0 := fun h => hl (eq_neg_of_add_eq_zero_right h)
          simp [hl, hne]
      rw [this, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, sub_neg_eq_add]
    simp_rw [h1]
    have h2 : (∑ k : ZMod m, f (k + i) * (if k + j = 0 then (1 : ℤ) else 0)) =
        ∑ k : ZMod m, if k = -j then f (-j + i) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = -j
      · subst hk; simp
      · have hne : k + j ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
        simp [hk, hne]
    rw [h2, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1; ring
  have hcirc_R_mul : ∀ f : ZMod m → ℤ, circ f * R = R * (circ f)ᵀ := by
    intro f
    calc circ f * R = (R * R) * circ f * R := by rw [hR_sq, one_mul]
      _ = R * (R * circ f * R) := by simp only [Matrix.mul_assoc]
      _ = R * (circ f)ᵀ := by rw [hcirc_R]
  have hcirc_mul_T : ∀ f : ZMod m → ℤ, ∀ i j : ZMod m,
      (circ f * (circ f)ᵀ) i j = ∑ x : ZMod m, f x * f (x + (i - j)) := by
    intro f i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, Matrix.of_apply]
    let e : ZMod m ≃ ZMod m := Equiv.subRight i
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [e, Equiv.subRight_symm_apply]
    congr 2 <;> ring
  let XA := circ a
  let XB := circ b
  let XC := circ c
  let XD := circ d
  have hXA_sym : XAᵀ = XA := by rw [hcirc_T]; ext i j; simp [XA, circ, ha_sym]
  have hXB_sym : XBᵀ = XB := by rw [hcirc_T]; ext i j; simp [XB, circ, hb_sym]
  have hXA_R : XA * R = R * XA := by rw [hcirc_R_mul, hXA_sym]
  have hXB_R : XB * R = R * XB := by rw [hcirc_R_mul, hXB_sym]
  have hpaf_mat : XA * XAᵀ + XB * XBᵀ + XC * XCᵀ + XD * XDᵀ =
      (2 * (2 * m - 1 : ℕ) : ℤ) • (1 : Matrix (ZMod m) (ZMod m) ℤ) := by
    ext i j
    simp only [Matrix.add_apply, XA, XB, XC, XD, hcirc_mul_T, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, add_zero, ↓reduceIte, mul_one]
      have hsum_a : (∑ x : ZMod m, a x * a x) = (m : ℤ) - 1 := by
        have h : ∀ x : ZMod m, a x * a x = if x = 0 then 0 else 1 := by
          intro x; by_cases hx : x = 0
          · simp [hx, ha0]
          · simp only [hx, ↓reduceIte]; rcases ha_pm x hx with h | h <;> simp [h]
        simp_rw [h, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have : (Finset.univ.filter (fun x : ZMod m => ¬ x = 0)) = Finset.univ.erase 0 := by
          ext x; simp [Finset.mem_erase]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
        omega
      have hsum_b : (∑ x : ZMod m, b x * b x) = (m : ℤ) - 1 := by
        have h : ∀ x : ZMod m, b x * b x = if x = 0 then 0 else 1 := by
          intro x; by_cases hx : x = 0
          · simp [hx, hb0]
          · simp only [hx, ↓reduceIte]; rcases hb_pm x hx with h | h <;> simp [h]
        simp_rw [h, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have : (Finset.univ.filter (fun x : ZMod m => ¬ x = 0)) = Finset.univ.erase 0 := by
          ext x; simp [Finset.mem_erase]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
        omega
      have hsum_c : (∑ x : ZMod m, c x * c x) = (m : ℤ) := by
        have h : ∀ x : ZMod m, c x * c x = 1 := fun x => by rcases hc_pm x with h | h <;> simp [h]
        simp_rw [h, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      have hsum_d : (∑ x : ZMod m, d x * d x) = (m : ℤ) := by
        have h : ∀ x : ZMod m, d x * d x = 1 := fun x => by rcases hd_pm x with h | h <;> simp [h]
        simp_rw [h, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      simp only [Finset.sum_add_distrib, hsum_a, hsum_b, hsum_c, hsum_d]
      omega
    · simp only [hij, ↓reduceIte, mul_zero]
      exact hpaf (i - j) (sub_ne_zero.mpr hij)
  -- Build X = (XA + XB)/2 + i(XA - XB)/2, Y = (XC + XD R)/2 + i(XC - XD R)/2
  let Xr : Matrix (ZMod m) (ZMod m) ℤ := Matrix.of fun i j => if XA i j = XB i j then XA i j else 0
  let Xi : Matrix (ZMod m) (ZMod m) ℤ := Matrix.of fun i j => if XA i j = XB i j then 0 else XA i j
  let Yr : Matrix (ZMod m) (ZMod m) ℤ :=
    Matrix.of fun i j => if XC i j = (XD * R) i j then XC i j else 0
  let Yi : Matrix (ZMod m) (ZMod m) ℤ :=
    Matrix.of fun i j => if XC i j = (XD * R) i j then 0 else XC i j
  have hXDR_pm : ∀ i j : ZMod m, (XD * R) i j = 1 ∨ (XD * R) i j = -1 := by
    intro i j
    have hval : (XD * R) i j = d (-j - i) := by
      simp only [Matrix.mul_apply, XD, circ, R, Matrix.of_apply]
      have : (∑ k : ZMod m, d (k - i) * (if k + j = 0 then (1 : ℤ) else 0)) =
          ∑ k : ZMod m, if k = -j then d (-j - i) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = -j
        · subst hk; simp
        · have hne : k + j ≠ 0 := fun h => hk (eq_neg_of_add_eq_zero_left h)
          simp [hk, hne]
      rw [this, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hval]; exact hd_pm _
  have h2Xr : (2 : ℤ) • Xr = XA + XB := by
    ext i j
    simp only [Matrix.smul_apply, Xr, Matrix.of_apply, Matrix.add_apply, smul_eq_mul, XA, XB, circ]
    by_cases h : j - i = 0
    · simp [h, ha0, hb0]
    · rcases ha_pm _ h with h1 | h1 <;> rcases hb_pm _ h with h2 | h2 <;> simp [h1, h2]
  have h2Xi : (2 : ℤ) • Xi = XA - XB := by
    ext i j
    simp only [Matrix.smul_apply, Xi, Matrix.of_apply, Matrix.sub_apply, smul_eq_mul, XA, XB, circ]
    by_cases h : j - i = 0
    · simp [h, ha0, hb0]
    · rcases ha_pm _ h with h1 | h1 <;> rcases hb_pm _ h with h2 | h2 <;> simp [h1, h2]
  have h2Yr : (2 : ℤ) • Yr = XC + XD * R := by
    ext i j
    simp only [Matrix.smul_apply, Yr, Matrix.of_apply, Matrix.add_apply, smul_eq_mul]
    rcases hc_pm (j - i) with h1 | h1 <;> rcases hXDR_pm i j with h2 | h2 <;> simp [XC, circ, h1, h2]
  have h2Yi : (2 : ℤ) • Yi = XC - XD * R := by
    ext i j
    simp only [Matrix.smul_apply, Yi, Matrix.of_apply, Matrix.sub_apply, smul_eq_mul]
    rcases hc_pm (j - i) with h1 | h1 <;> rcases hXDR_pm i j with h2 | h2 <;> simp [XC, circ, h1, h2]
  -- Check X X* + Y Y* = (2m - 1) I and X Y = Y X
  have hXXYY : Xr * Xrᵀ + Xi * Xiᵀ + (Yr * Yrᵀ + Yi * Yiᵀ) =
      ((2 * m - 1 : ℕ) : ℤ) • (1 : Matrix (ZMod m) (ZMod m) ℤ) := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    simp only [smul_add, h4, ← Matrix.transpose_smul, h2Xr, h2Xi, h2Yr, h2Yi]
    have hX : (XA + XB) * (XA + XB)ᵀ + (XA - XB) * (XA - XB)ᵀ =
        (2 : ℤ) • (XA * XAᵀ + XB * XBᵀ) := by
      simp only [Matrix.transpose_add, Matrix.transpose_sub, add_mul, mul_add, sub_mul, mul_sub]
      ext i j; simp; ring
    have hY : (XC + XD * R) * (XC + XD * R)ᵀ + (XC - XD * R) * (XC - XD * R)ᵀ =
        (2 : ℤ) • (XC * XCᵀ + XD * XDᵀ) := by
      have hR2 : XD * R * (Rᵀ * XDᵀ) = XD * XDᵀ := by
        rw [hR_sym, Matrix.mul_assoc, ← Matrix.mul_assoc R R, hR_sq, one_mul]
      simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, add_mul, mul_add,
        sub_mul, mul_sub, hR2]
      ext i j; simp; ring
    rw [hX, hY, ← smul_add, show XA * XAᵀ + XB * XBᵀ + (XC * XCᵀ + XD * XDᵀ) =
      XA * XAᵀ + XB * XBᵀ + XC * XCᵀ + XD * XDᵀ by abel, hpaf_mat, smul_smul, smul_smul]
    congr 1; ring
  have hXskew : Xi * Xrᵀ = Xr * Xiᵀ := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [h4, h4, ← Matrix.transpose_smul, ← Matrix.transpose_smul, h2Xr, h2Xi]
    have hAB : XA * XB = XB * XA := hcirc_comm a b
    simp only [Matrix.transpose_add, Matrix.transpose_sub, hXA_sym, hXB_sym, add_mul, mul_add,
      sub_mul, mul_sub, hAB]
    abel
  have hYskew : Yi * Yrᵀ = Yr * Yiᵀ := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [h4, h4, ← Matrix.transpose_smul, ← Matrix.transpose_smul, h2Yr, h2Yi]
    have hCD : XC * R * XDᵀ = XD * R * XCᵀ := by
      calc XC * R * XDᵀ = XC * (XD * R) := by rw [hcirc_R_mul d, Matrix.mul_assoc]
        _ = (XC * XD) * R := by rw [Matrix.mul_assoc]
        _ = (XD * XC) * R := by rw [hcirc_comm c d]
        _ = XD * (XC * R) := by rw [Matrix.mul_assoc]
        _ = XD * (R * XCᵀ) := by rw [hcirc_R_mul c]
        _ = XD * R * XCᵀ := by rw [Matrix.mul_assoc]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, hR_sym,
      add_mul, mul_add, sub_mul, mul_sub]
    simp only [← Matrix.mul_assoc, hCD]
    abel
  have hXY_comm_rr : Xr * Yr = Yr * Xr := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [h4, h4, h2Xr, h2Yr]
    have hAC : XA * XC = XC * XA := hcirc_comm a c
    have hBC : XB * XC = XC * XB := hcirc_comm b c
    have hAD : XA * (XD * R) = (XD * R) * XA := by
      rw [← Matrix.mul_assoc, hcirc_comm a d, Matrix.mul_assoc, hXA_R, ← Matrix.mul_assoc]
    have hBD : XB * (XD * R) = (XD * R) * XB := by
      rw [← Matrix.mul_assoc, hcirc_comm b d, Matrix.mul_assoc, hXB_R, ← Matrix.mul_assoc]
    simp only [add_mul, mul_add, hAC, hBC, hAD, hBD]; abel
  have hXY_comm_ii : Xi * Yi = Yi * Xi := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [h4, h4, h2Xi, h2Yi]
    have hAC : XA * XC = XC * XA := hcirc_comm a c
    have hBC : XB * XC = XC * XB := hcirc_comm b c
    have hAD : XA * (XD * R) = (XD * R) * XA := by
      rw [← Matrix.mul_assoc, hcirc_comm a d, Matrix.mul_assoc, hXA_R, ← Matrix.mul_assoc]
    have hBD : XB * (XD * R) = (XD * R) * XB := by
      rw [← Matrix.mul_assoc, hcirc_comm b d, Matrix.mul_assoc, hXB_R, ← Matrix.mul_assoc]
    simp only [sub_mul, mul_sub, hAC, hBC, hAD, hBD]; abel
  have hXY_comm_ri : Xr * Yi = Yi * Xr := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [h4, h4, h2Xr, h2Yi]
    have hAC : XA * XC = XC * XA := hcirc_comm a c
    have hBC : XB * XC = XC * XB := hcirc_comm b c
    have hAD : XA * (XD * R) = (XD * R) * XA := by
      rw [← Matrix.mul_assoc, hcirc_comm a d, Matrix.mul_assoc, hXA_R, ← Matrix.mul_assoc]
    have hBD : XB * (XD * R) = (XD * R) * XB := by
      rw [← Matrix.mul_assoc, hcirc_comm b d, Matrix.mul_assoc, hXB_R, ← Matrix.mul_assoc]
    simp only [add_mul, mul_add, sub_mul, mul_sub, hAC, hBC, hAD, hBD]; abel
  have hXY_comm_ir : Xi * Yr = Yr * Xi := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [h4, h4, h2Xi, h2Yr]
    have hAC : XA * XC = XC * XA := hcirc_comm a c
    have hBC : XB * XC = XC * XB := hcirc_comm b c
    have hAD : XA * (XD * R) = (XD * R) * XA := by
      rw [← Matrix.mul_assoc, hcirc_comm a d, Matrix.mul_assoc, hXA_R, ← Matrix.mul_assoc]
    have hBD : XB * (XD * R) = (XD * R) * XB := by
      rw [← Matrix.mul_assoc, hcirc_comm b d, Matrix.mul_assoc, hXB_R, ← Matrix.mul_assoc]
    simp only [add_mul, mul_add, sub_mul, mul_sub, hAC, hBC, hAD, hBD]; abel
  -- Assemble quaternary conference matrix C = [[X, Y], [Y*, -X*]] on Bool × ZMod m
  let Cr : Matrix (Bool × ZMod m) (Bool × ZMod m) ℤ := Matrix.of fun p q =>
    match p.1, q.1 with
    | false, false => Xr p.2 q.2
    | false, true => Yr p.2 q.2
    | true, false => Yrᵀ p.2 q.2
    | true, true => (-Xrᵀ) p.2 q.2
  let Ci : Matrix (Bool × ZMod m) (Bool × ZMod m) ℤ := Matrix.of fun p q =>
    match p.1, q.1 with
    | false, false => Xi p.2 q.2
    | false, true => Yi p.2 q.2
    | true, false => (-Yiᵀ) p.2 q.2
    | true, true => Xiᵀ p.2 q.2
  have hC_diag : ∀ p : Bool × ZMod m, Cr p p = 0 ∧ Ci p p = 0 := by
    intro ⟨b, i⟩
    cases b <;> simp [Cr, Ci, Xr, Xi, XA, XB, circ, ha0, hb0]
  have hC_off : ∀ p q : Bool × ZMod m, p ≠ q → IsQuatUnit (Cr p q) (Ci p q) := by
    intro ⟨b₁, i⟩ ⟨b₂, j⟩ hne
    cases b₁ <;> cases b₂
    · have hij : j - i ≠ 0 := by
        intro h0; apply hne; congr 1; exact (sub_eq_zero.mp h0).symm
      simp only [Cr, Ci, Xr, Xi, Matrix.of_apply, XA, XB, circ]
      rcases ha_pm _ hij with h1 | h1 <;> rcases hb_pm _ hij with h2 | h2 <;>
        simp [IsQuatUnit, h1, h2]
    · simp only [Cr, Ci, Yr, Yi, Matrix.of_apply]
      rcases hc_pm (j - i) with h1 | h1 <;> rcases hXDR_pm i j with h2 | h2 <;>
        simp [IsQuatUnit, XC, circ, h1, h2]
    · simp only [Cr, Ci, Yr, Yi, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply]
      rcases hc_pm (i - j) with h1 | h1 <;> rcases hXDR_pm j i with h2 | h2 <;>
        simp [IsQuatUnit, XC, circ, h1, h2]
    · have hij : i - j ≠ 0 := by
        intro h0; apply hne; congr 1; exact sub_eq_zero.mp h0
      simp only [Cr, Ci, Xr, Xi, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        XA, XB, circ]
      rcases ha_pm _ hij with h1 | h1 <;> rcases hb_pm _ hij with h2 | h2 <;>
        simp [IsQuatUnit, h1, h2]
  have hC_gram_diag : Cr * Crᵀ + Ci * Ciᵀ =
      ((2 * m - 1 : ℕ) : ℤ) • (1 : Matrix (Bool × ZMod m) (Bool × ZMod m) ℤ) := by
    have hXr_sym : Xrᵀ = Xr := by
      apply int_mat_cancel2 (c := 2) (by norm_num)
      rw [← Matrix.transpose_smul, h2Xr, Matrix.transpose_add, hXA_sym, hXB_sym]
    have hXi_sym : Xiᵀ = Xi := by
      apply int_mat_cancel2 (c := 2) (by norm_num)
      rw [← Matrix.transpose_smul, h2Xi, Matrix.transpose_sub, hXA_sym, hXB_sym]
    have hYYt : Yrᵀ * Yr + Yiᵀ * Yi = Yr * Yrᵀ + Yi * Yiᵀ := by
      have hY_left : (Yrᵀ * Yr + Yiᵀ * Yi) =
          ((2 * m - 1 : ℕ) : ℤ) • (1 : Matrix (ZMod m) (ZMod m) ℤ) - (Xr * Xrᵀ + Xi * Xiᵀ) := by
        apply int_mat_cancel2 (c := 4) (by norm_num)
        have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
          fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        simp only [smul_sub, smul_add, h4, ← Matrix.transpose_smul, h2Yr, h2Yi, h2Xr, h2Xi]
        have h1 : (XC + XD * R)ᵀ * (XC + XD * R) + (XC - XD * R)ᵀ * (XC - XD * R) =
            (2 : ℤ) • (XCᵀ * XC + R * (XDᵀ * XD) * R) := by
          simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, hR_sym,
            add_mul, mul_add, sub_mul, mul_sub, Matrix.mul_assoc]
          ext i j; simp; ring
        have hCtC : XCᵀ * XC = XC * XCᵀ := by
          change (circ c)ᵀ * circ c = circ c * (circ c)ᵀ
          rw [hcirc_T c]
          exact hcirc_comm (fun t => c (-t)) c
        have hDtD : R * (XDᵀ * XD) * R = XD * XDᵀ := by
          calc R * (XDᵀ * XD) * R = (R * XDᵀ * R) * (R * XD * R) := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc R R, hR_sq, one_mul]
            _ = XD * XDᵀ := by
                have h1' : R * XDᵀ * R = XD := by
                  have := congrArg Matrix.transpose (hcirc_R d)
                  simpa [Matrix.transpose_mul, hR_sym, XD, Matrix.mul_assoc] using this
                rw [h1', hcirc_R d]
        rw [h1, hCtC, hDtD]
        have hX2 : (XA + XB) * (XA + XB)ᵀ + (XA - XB) * (XA - XB)ᵀ =
            (2 : ℤ) • (XA * XAᵀ + XB * XBᵀ) := by
          simp only [Matrix.transpose_add, Matrix.transpose_sub, add_mul, mul_add, sub_mul, mul_sub]
          ext i j; simp; ring
        rw [hX2]
        have htot := congrArg (fun X => (2 : ℤ) • X) hpaf_mat
        simp only [smul_add, smul_smul] at htot
        have hrew : (2 : ℤ) • (XC * XCᵀ + XD * XDᵀ) =
            (2 : ℤ) • (XA * XAᵀ + XB * XBᵀ + XC * XCᵀ + XD * XDᵀ) -
            (2 : ℤ) • (XA * XAᵀ + XB * XBᵀ) := by
          simp only [smul_add]; abel
        rw [hrew, hpaf_mat, smul_smul, smul_smul]
        congr 1; ring
      rw [hY_left, ← hXXYY]; abel
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases b₁ <;> cases b₂
    · have h := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hXXYY
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h
      simp only [Cr, Ci, Matrix.of_apply, Prod.mk.injEq, true_and]
      linarith
    · have h1 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hXY_comm_rr
      have h2 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hXY_comm_ii
      simp only [Matrix.mul_apply] at h1 h2
      simp only [Cr, Ci, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero,
        mul_neg, Finset.sum_neg_distrib]
      linarith
    · have h1 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X j i) hXY_comm_rr
      have h2 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X j i) hXY_comm_ii
      simp only [Matrix.mul_apply] at h1 h2
      simp only [Cr, Ci, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Prod.mk.injEq, Bool.true_eq_false, false_and, ↓reduceIte, mul_zero,
        neg_mul, Finset.sum_neg_distrib]
      have ha : (∑ k, Yr k i * Xr j k) = ∑ k, Xr j k * Yr k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hb : (∑ k, Xr k i * Yr j k) = ∑ k, Yr j k * Xr k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hc : (∑ k, Yi k i * Xi j k) = ∑ k, Xi j k * Yi k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hd : (∑ k, Xi k i * Yi j k) = ∑ k, Yi j k * Xi k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      linarith
    · have h2 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hXXYY
      have h3 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hYYt
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h2 h3
      simp only [Cr, Ci, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Prod.mk.injEq, true_and, neg_mul, mul_neg, neg_neg]
      have hXsym1 : ∀ k, Xr k i = Xr i k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X i k) hXr_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym1' : ∀ k, Xr k j = Xr j k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X j k) hXr_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym2 : ∀ k, Xi k i = Xi i k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X i k) hXi_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym2' : ∀ k, Xi k j = Xi j k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X j k) hXi_sym
        simpa [Matrix.transpose_apply] using this
      simp_rw [hXsym1, hXsym1', hXsym2, hXsym2']
      linarith
  have hC_gram_skew : Ci * Crᵀ = Cr * Ciᵀ := by
    have hXr_sym : Xrᵀ = Xr := by
      apply int_mat_cancel2 (c := 2) (by norm_num)
      rw [← Matrix.transpose_smul, h2Xr, Matrix.transpose_add, hXA_sym, hXB_sym]
    have hXi_sym : Xiᵀ = Xi := by
      apply int_mat_cancel2 (c := 2) (by norm_num)
      rw [← Matrix.transpose_smul, h2Xi, Matrix.transpose_sub, hXA_sym, hXB_sym]
    have hYskew_t : Yiᵀ * Yr = Yrᵀ * Yi := by
      apply int_mat_cancel2 (c := 4) (by norm_num)
      have h4 : ∀ U V : Matrix (ZMod m) (ZMod m) ℤ, (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
        fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      rw [h4, h4, ← Matrix.transpose_smul, ← Matrix.transpose_smul, h2Yr, h2Yi]
      have hCDt : XCᵀ * (XD * R) = R * XDᵀ * XC := by
        calc XCᵀ * (XD * R) = (XCᵀ * XD) * R := by rw [Matrix.mul_assoc]
          _ = (XD * XCᵀ) * R := by
                change ((circ c)ᵀ * circ d) * R = (circ d * (circ c)ᵀ) * R
                rw [hcirc_T c, hcirc_comm (fun t => c (-t)) d]
          _ = XD * (XCᵀ * R) := by rw [Matrix.mul_assoc]
          _ = XD * (R * XC) := by
                change circ d * ((circ c)ᵀ * R) = circ d * (R * circ c)
                rw [hcirc_T c, hcirc_R_mul (fun t => c (-t)), ← hcirc_T c, Matrix.transpose_transpose]
          _ = (XD * R) * XC := by rw [Matrix.mul_assoc]
          _ = (R * XDᵀ) * XC := by rw [hcirc_R_mul d]
      simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, hR_sym,
        add_mul, mul_add, sub_mul, mul_sub]
      simp only [← Matrix.mul_assoc, hCDt]
      abel
    ext ⟨b₁, i⟩ ⟨b₂, j⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b₁ <;> cases b₂
    · have h1 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hXskew
      have h2 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hYskew
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1 h2
      simp only [Cr, Ci, Matrix.of_apply]; linarith
    · have h1 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hXY_comm_ir
      have h2 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hXY_comm_ri
      simp only [Matrix.mul_apply] at h1 h2
      simp only [Cr, Ci, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        mul_neg, Finset.sum_neg_distrib]
      linarith
    · have h1 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X j i) hXY_comm_ir
      have h2 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X j i) hXY_comm_ri
      simp only [Matrix.mul_apply] at h1 h2
      simp only [Cr, Ci, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        neg_mul, Finset.sum_neg_distrib]
      have ha : (∑ k, Yi k i * Xr j k) = ∑ k, Xr j k * Yi k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hb : (∑ k, Xi k i * Yr j k) = ∑ k, Yr j k * Xi k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hc : (∑ k, Yr k i * Xi j k) = ∑ k, Xi j k * Yr k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hd : (∑ k, Xr k i * Yi j k) = ∑ k, Yi j k * Xr k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      linarith
    · have h1 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hXskew
      have h2 := congrArg (fun X : Matrix (ZMod m) (ZMod m) ℤ => X i j) hYskew_t
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1 h2
      simp only [Cr, Ci, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        neg_mul, mul_neg, Finset.sum_neg_distrib]
      have hXsym1 : ∀ k, Xr k i = Xr i k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X i k) hXr_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym1' : ∀ k, Xr k j = Xr j k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X j k) hXr_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym2 : ∀ k, Xi k i = Xi i k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X i k) hXi_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym2' : ∀ k, Xi k j = Xi j k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X j k) hXi_sym
        simpa [Matrix.transpose_apply] using this
      simp_rw [hXsym1, hXsym1', hXsym2, hXsym2']; linarith
  -- Dephase at o = (false, 0)
  let o : Bool × ZMod m := (false, 0)
  let ur : Bool × ZMod m → ℤ := fun p => if p = o then 1 else Cr o p
  let ui : Bool × ZMod m → ℤ := fun p => if p = o then 0 else -Ci o p
  let vr : Bool × ZMod m → ℤ := fun p => if p = o then 1 else Cr p o
  let vi : Bool × ZMod m → ℤ := fun p => if p = o then 0 else -Ci p o
  have hu_unit : ∀ p, IsQuatUnit (ur p) (ui p) := by
    intro p; by_cases hp : p = o
    · simp [ur, ui, hp, IsQuatUnit]
    · simp only [ur, ui, hp, ↓reduceIte]
      rcases hC_off o p (Ne.symm hp) with ⟨h | h, h0⟩ | ⟨h0, h | h⟩ <;> simp [IsQuatUnit, h, h0]
  have hv_unit : ∀ p, IsQuatUnit (vr p) (vi p) := by
    intro p; by_cases hp : p = o
    · simp [vr, vi, hp, IsQuatUnit]
    · simp only [vr, vi, hp, ↓reduceIte]
      rcases hC_off p o hp with ⟨h | h, h0⟩ | ⟨h0, h | h⟩ <;> simp [IsQuatUnit, h, h0]
  -- Dephased C' = D_v * C * D_u where (D_v)_p = vr p + i vi p, (D_u)_q = ur q + i ui q
  let C'r : Matrix (Bool × ZMod m) (Bool × ZMod m) ℤ := Matrix.of fun p q =>
    (vr p * Cr p q - vi p * Ci p q) * ur q - (vr p * Ci p q + vi p * Cr p q) * ui q
  let C'i : Matrix (Bool × ZMod m) (Bool × ZMod m) ℤ := Matrix.of fun p q =>
    (vr p * Cr p q - vi p * Ci p q) * ui q + (vr p * Ci p q + vi p * Cr p q) * ur q
  have hC'_row0 : ∀ q, q ≠ o → C'r o q = 1 ∧ C'i o q = 0 := by
    intro q hq
    simp only [C'r, C'i, Matrix.of_apply, vr, vi, ur, ui, ↓reduceIte, hq, one_mul, zero_mul,
      sub_zero, add_zero]
    rcases hC_off o q (Ne.symm hq) with ⟨h | h, h0⟩ | ⟨h0, h | h⟩ <;> simp [h, h0]
  have hC'_col0 : ∀ p, p ≠ o → C'r p o = 1 ∧ C'i p o = 0 := by
    intro p hp
    simp only [C'r, C'i, Matrix.of_apply, vr, vi, ur, ui, ↓reduceIte, hp, mul_one, mul_zero,
      sub_zero]
    rcases hC_off p o hp with ⟨h | h, h0⟩ | ⟨h0, h | h⟩ <;> simp [h, h0]
  have hC'_diag : ∀ p, C'r p p = 0 ∧ C'i p p = 0 := by
    intro p
    rcases hC_diag p with ⟨hr, hi⟩
    simp [C'r, C'i, hr, hi]
  have hC'_off : ∀ p q, p ≠ q → IsQuatUnit (C'r p q) (C'i p q) := by
    intro p q hpq
    simp only [C'r, C'i, Matrix.of_apply]
    rcases hv_unit p with ⟨hvr | hvr, hvi⟩ | ⟨hvr, hvi | hvi⟩ <;>
      rcases hu_unit q with ⟨hur | hur, hui⟩ | ⟨hur, hui | hui⟩ <;>
      rcases hC_off p q hpq with ⟨hr | hr, hi⟩ | ⟨hr, hi | hi⟩ <;>
      simp [IsQuatUnit, hvr, hvi, hur, hui, hr, hi]
  have hC'_gram_r : C'r * C'rᵀ + C'i * C'iᵀ =
      ((2 * m - 1 : ℕ) : ℤ) • (1 : Matrix (Bool × ZMod m) (Bool × ZMod m) ℤ) ∧
      C'i * C'rᵀ = C'r * C'iᵀ := by
    have hu_sq : ∀ k, ur k ^ 2 + ui k ^ 2 = 1 := fun k => by
      rcases hu_unit k with ⟨h | h, h0⟩ | ⟨h0, h | h⟩ <;> simp [h, h0]
    have hv_sq : ∀ p, vr p ^ 2 + vi p ^ 2 = 1 := fun p => by
      rcases hv_unit p with ⟨h | h, h0⟩ | ⟨h0, h | h⟩ <;> simp [h, h0]
    have hinner_d : ∀ p q k,
        C'r p k * C'r q k + C'i p k * C'i q k =
          (vr p * vr q + vi p * vi q) * (Cr p k * Cr q k + Ci p k * Ci q k) +
          (vr p * vi q - vi p * vr q) * (Ci p k * Cr q k - Cr p k * Ci q k) := by
      intro p q k
      simp only [C'r, C'i, Matrix.of_apply]
      calc ((vr p * Cr p k - vi p * Ci p k) * ur k - (vr p * Ci p k + vi p * Cr p k) * ui k) *
              ((vr q * Cr q k - vi q * Ci q k) * ur k - (vr q * Ci q k + vi q * Cr q k) * ui k) +
            ((vr p * Cr p k - vi p * Ci p k) * ui k + (vr p * Ci p k + vi p * Cr p k) * ur k) *
              ((vr q * Cr q k - vi q * Ci q k) * ui k + (vr q * Ci q k + vi q * Cr q k) * ur k)
          = ((vr p * Cr p k - vi p * Ci p k) * (vr q * Cr q k - vi q * Ci q k) +
              (vr p * Ci p k + vi p * Cr p k) * (vr q * Ci q k + vi q * Cr q k)) *
            (ur k ^ 2 + ui k ^ 2) := by ring
        _ = _ := by rw [hu_sq k, mul_one]; ring
    have hinner_s : ∀ p q k,
        C'i p k * C'r q k - C'r p k * C'i q k =
          (vr p * vr q + vi p * vi q) * (Ci p k * Cr q k - Cr p k * Ci q k) -
          (vr p * vi q - vi p * vr q) * (Cr p k * Cr q k + Ci p k * Ci q k) := by
      intro p q k
      simp only [C'r, C'i, Matrix.of_apply]
      calc ((vr p * Cr p k - vi p * Ci p k) * ui k + (vr p * Ci p k + vi p * Cr p k) * ur k) *
              ((vr q * Cr q k - vi q * Ci q k) * ur k - (vr q * Ci q k + vi q * Cr q k) * ui k) -
            ((vr p * Cr p k - vi p * Ci p k) * ur k - (vr p * Ci p k + vi p * Cr p k) * ui k) *
              ((vr q * Cr q k - vi q * Ci q k) * ui k + (vr q * Ci q k + vi q * Cr q k) * ur k)
          = ((vr p * Ci p k + vi p * Cr p k) * (vr q * Cr q k - vi q * Ci q k) -
              (vr p * Cr p k - vi p * Ci p k) * (vr q * Ci q k + vi q * Cr q k)) *
            (ur k ^ 2 + ui k ^ 2) := by ring
        _ = _ := by rw [hu_sq k, mul_one]; ring
    constructor
    · ext p q
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib]
      simp_rw [hinner_d, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hd := congrArg (fun X : Matrix _ _ ℤ => X p q) hC_gram_diag
      have hs := congrArg (fun X : Matrix _ _ ℤ => X p q) hC_gram_skew
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at hd hs
      have h1 : (∑ k, (Cr p k * Cr q k + Ci p k * Ci q k)) =
          ((2 * m - 1 : ℕ) : ℤ) * if p = q then 1 else 0 := by
        rw [Finset.sum_add_distrib]; exact hd
      have h2 : (∑ k, (Ci p k * Cr q k - Cr p k * Ci q k)) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      rw [h1, h2, mul_zero, add_zero]
      by_cases hpq : p = q
      · subst hpq
        have hp := hv_sq p
        simp only [↓reduceIte, mul_one]
        linear_combination (((2 * m - 1 : ℕ) : ℤ)) * hp
      · simp [hpq]
    · ext p q
      apply sub_eq_zero.mp
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Finset.sum_sub_distrib]
      simp_rw [hinner_s, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hd := congrArg (fun X : Matrix _ _ ℤ => X p q) hC_gram_diag
      have hs := congrArg (fun X : Matrix _ _ ℤ => X p q) hC_gram_skew
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at hd hs
      have h1 : (∑ k, (Cr p k * Cr q k + Ci p k * Ci q k)) =
          ((2 * m - 1 : ℕ) : ℤ) * if p = q then 1 else 0 := by
        rw [Finset.sum_add_distrib]; exact hd
      have h2 : (∑ k, (Ci p k * Cr q k - Cr p k * Ci q k)) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      rw [h1, h2, mul_zero, zero_sub]
      by_cases hpq : p = q
      · subst hpq; ring
      · simp [hpq]
  have hC'_gram_l := quat_gram_right_to_left (c := 2 * m - 1) (by omega) C'r C'i
    hC'_gram_r.1 hC'_gram_r.2
  -- Restrict to ι = {p : Bool × ZMod m // p ≠ o}
  let ι := {p : Bool × ZMod m // p ≠ o}
  let Zr : Matrix ι ι ℤ := Matrix.of fun x y => C'r x.1 y.1
  let Zi : Matrix ι ι ℤ := Matrix.of fun x y => C'i x.1 y.1
  have hsum_split : ∀ f : Bool × ZMod m → ℤ,
      (∑ p : Bool × ZMod m, f p) = f o + ∑ x : ι, f x.1 := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
    congr 1
    refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_erase.mp hp).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => congrArg Subtype.val h)
      (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  refine ⟨ι, inferInstance, inferInstance, Zr, Zi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ι, Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_bool, ZMod.card]
  · intro x; exact hC'_diag x.1
  · intro x y hxy; exact hC'_off x.1 y.1 (fun h => hxy (Subtype.ext h))
  · -- Zr * J = 0
    ext x y
    simp only [Matrix.mul_apply, Zr, Jmat2_apply, mul_one, Matrix.zero_apply, Matrix.of_apply]
    have h := congrArg (fun M : Matrix _ _ ℤ => M x.1 o) hC'_gram_r.1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, x.2, ↓reduceIte, smul_eq_mul, mul_zero] at h
    rw [hsum_split, hsum_split] at h
    simp only [(hC'_diag o).1, (hC'_diag o).2, mul_zero, zero_add] at h
    have h1 : ∀ z : ι, C'r x.1 z.1 * C'r o z.1 + C'i x.1 z.1 * C'i o z.1 = C'r x.1 z.1 := by
      intro z; rw [(hC'_row0 z.1 z.2).1, (hC'_row0 z.1 z.2).2]; ring
    rw [← Finset.sum_add_distrib] at h
    simp_rw [h1] at h
    exact h
  · -- J * Zr = 0
    ext x y
    simp only [Matrix.mul_apply, Zr, Jmat2_apply, one_mul, Matrix.zero_apply, Matrix.of_apply]
    have h := congrArg (fun M : Matrix _ _ ℤ => M o y.1) hC'_gram_l.1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, Ne.symm y.2, ↓reduceIte, smul_eq_mul, mul_zero] at h
    rw [hsum_split, hsum_split] at h
    simp only [(hC'_diag o).1, (hC'_diag o).2, zero_mul, zero_add] at h
    have h1 : ∀ z : ι, C'r z.1 o * C'r z.1 y.1 + C'i z.1 o * C'i z.1 y.1 = C'r z.1 y.1 := by
      intro z; rw [(hC'_col0 z.1 z.2).1, (hC'_col0 z.1 z.2).2]; ring
    rw [← Finset.sum_add_distrib] at h
    simp_rw [h1] at h
    exact h
  · -- Zi * J = 0
    ext x y
    simp only [Matrix.mul_apply, Zi, Jmat2_apply, mul_one, Matrix.zero_apply, Matrix.of_apply]
    have h := congrArg (fun M : Matrix _ _ ℤ => M x.1 o) hC'_gram_r.2
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [hsum_split, hsum_split] at h
    simp only [(hC'_diag o).1, (hC'_diag o).2, mul_zero, zero_add] at h
    have h1 : ∀ z : ι, C'i x.1 z.1 * C'r o z.1 = C'i x.1 z.1 := fun z => by
      rw [(hC'_row0 z.1 z.2).1, mul_one]
    have h2 : ∀ z : ι, C'r x.1 z.1 * C'i o z.1 = 0 := fun z => by
      rw [(hC'_row0 z.1 z.2).2, mul_zero]
    simp_rw [h1, h2, Finset.sum_const_zero] at h
    exact h
  · -- J * Zi = 0
    ext x y
    simp only [Matrix.mul_apply, Zi, Jmat2_apply, one_mul, Matrix.zero_apply, Matrix.of_apply]
    have h := congrArg (fun M : Matrix _ _ ℤ => M o y.1) hC'_gram_l.2
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [hsum_split, hsum_split] at h
    simp only [(hC'_diag o).1, (hC'_diag o).2, zero_mul, zero_add] at h
    have h1 : ∀ z : ι, C'i z.1 o * C'r z.1 y.1 = 0 := fun z => by
      rw [(hC'_col0 z.1 z.2).2, zero_mul]
    have h2 : ∀ z : ι, C'r z.1 o * C'i z.1 y.1 = C'i z.1 y.1 := fun z => by
      rw [(hC'_col0 z.1 z.2).1, one_mul]
    simp_rw [h1, h2, Finset.sum_const_zero] at h
    exact h.symm
  · -- Zr * Zrᵀ + Zi * Ziᵀ = (2m - 1) • 1 - J
    ext x y
    have h := congrArg (fun M : Matrix _ _ ℤ => M x.1 y.1) hC'_gram_r.1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at h
    rw [hsum_split, hsum_split] at h
    rw [(hC'_col0 x.1 x.2).1, (hC'_col0 y.1 y.2).1, (hC'_col0 x.1 x.2).2, (hC'_col0 y.1 y.2).2] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Jmat2_apply, smul_eq_mul, Zr, Zi, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte] at h ⊢; linarith
    · have hxy' : x.1 ≠ y.1 := fun heq => hxy (Subtype.ext heq)
      simp only [hxy, hxy', ↓reduceIte] at h ⊢; linarith
  · -- Zi * Zrᵀ = Zr * Ziᵀ
    ext x y
    have h := congrArg (fun M : Matrix _ _ ℤ => M x.1 y.1) hC'_gram_r.2
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [hsum_split, hsum_split] at h
    rw [(hC'_col0 x.1 x.2).1, (hC'_col0 y.1 y.2).1, (hC'_col0 x.1 x.2).2, (hC'_col0 y.1 y.2).2] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Zr, Zi, Matrix.of_apply]
    linarith
  · -- Zrᵀ * Zr + Ziᵀ * Zi = (2m - 1) • 1 - J
    ext x y
    have h := congrArg (fun M : Matrix _ _ ℤ => M x.1 y.1) hC'_gram_l.1
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at h
    rw [hsum_split, hsum_split] at h
    rw [(hC'_row0 x.1 x.2).1, (hC'_row0 y.1 y.2).1, (hC'_row0 x.1 x.2).2, (hC'_row0 y.1 y.2).2] at h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Jmat2_apply, smul_eq_mul, Zr, Zi, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte] at h ⊢; linarith
    · have hxy' : x.1 ≠ y.1 := fun heq => hxy (Subtype.ext heq)
      simp only [hxy, hxy', ↓reduceIte] at h ⊢; linarith
  · -- Ziᵀ * Zr = Zrᵀ * Zi
    ext x y
    have h := congrArg (fun M : Matrix _ _ ℤ => M x.1 y.1) hC'_gram_l.2
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    rw [hsum_split, hsum_split] at h
    rw [(hC'_row0 x.1 x.2).1, (hC'_row0 y.1 y.2).1, (hC'_row0 x.1 x.2).2, (hC'_row0 y.1 y.2).2] at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Zr, Zi, Matrix.of_apply]
    linarith

/- ## Section 4: Complex Yamada–Kiyasu assembly -/

private def matP2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, 1]
private def matJ2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 1]

private lemma complex_yamada_kiyasu {q n : ℕ} [NeZero n] (hqn : 2 * n = q + 1)
    (α β : ZMod n → ℤ)
    (hα_sym : ∀ x, α (-x) = α x) (hβ_sym : ∀ x, β (-x) = β x)
    (hα_pm : ∀ x, α x = 1 ∨ α x = -1)
    (hβ0 : β 0 = 0) (hβ_pm : ∀ x, x ≠ 0 → β x = 1 ∨ β x = -1)
    (hpaf : ∀ k : ZMod n, (∑ x : ZMod n, (α x * α (x + k) + β x * β (x + k))) =
      if k = 0 then (q : ℤ) else 0)
    (Zr Zi : Matrix (ZMod n) (ZMod n) ℤ)
    (hZ_diag : ∀ i, Zr i i = 0 ∧ Zi i i = 0)
    (hZ_off : ∀ i j, i ≠ j → IsQuatUnit (Zr i j) (Zi i j))
    (hZrJ : Zr * Jmat2 (ZMod n) = 0) (hJZr : Jmat2 (ZMod n) * Zr = 0)
    (hZiJ : Zi * Jmat2 (ZMod n) = 0) (hJZi : Jmat2 (ZMod n) * Zi = 0)
    (hZZr : Zr * Zrᵀ + Zi * Ziᵀ = (n : ℤ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) - Jmat2 (ZMod n))
    (hZZi : Zi * Zrᵀ = Zr * Ziᵀ)
    (hZtZr : Zrᵀ * Zr + Ziᵀ * Zi = (n : ℤ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) - Jmat2 (ZMod n))
    (hZtZi : Ziᵀ * Zr = Zrᵀ * Zi) :
    ∃ M : Matrix (Fin (4 * (q + 2))) (Fin (4 * (q + 2))) ℝ, Hadamard.IsHadamard' M := by
  let M : Matrix (ZMod n) (ZMod n) ℤ := Matrix.of fun i j => β (j - i)
  let N : Matrix (ZMod n) (ZMod n) ℤ := Matrix.of fun i j => α (j - i)
  have hM_sym : Mᵀ = M := by ext i j; simp [M, ← hβ_sym (i - j), neg_sub]
  have hN_sym : Nᵀ = N := by ext i j; simp [N, ← hα_sym (i - j), neg_sub]
  have hMN_comm : M * N = N * M := by
    ext i j
    simp only [Matrix.mul_apply, M, N, Matrix.of_apply]
    let e : ZMod n ≃ ZMod n :=
      { toFun := fun k => i + j - k, invFun := fun k => i + j - k,
        left_inv := fun k => by ring, right_inv := fun k => by ring }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, Equiv.coe_fn_mk]
    have h1 : i + j - k - i = j - k := by ring
    have h2 : j - (i + j - k) = k - i := by ring
    rw [h1, h2, mul_comm]
  have hM2N2 : M * M + N * N = (q : ℤ) • (1 : Matrix (ZMod n) (ZMod n) ℤ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, M, N, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    let e : ZMod n ≃ ZMod n := Equiv.subRight i
    have hre : (∑ k : ZMod n, (β (k - i) * β (j - k) + α (k - i) * α (j - k))) =
        ∑ x : ZMod n, (α x * α (x + (i - j)) + β x * β (x + (i - j))) := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [e, Equiv.subRight_symm_apply]
      have h1 : j - (x + i) = -(x + (i - j)) := by ring
      rw [h1, add_sub_cancel_right, hβ_sym, hα_sym, add_comm]
    rw [hre, hpaf (i - j)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, sub_ne_zero.mpr hij]
  have hP2_sym : matP2ᵀ = matP2 := by decide
  have hJ2_sym : matJ2ᵀ = matJ2 := by decide
  have hP2P2 : matP2 * matP2 = (2 : ℤ) • matP2 := by decide
  have hJ2J2 : matJ2 * matJ2 = (2 : ℤ) • matJ2 := by decide
  have hP2J2 : matP2 * matJ2 = 0 := by decide
  have hJ2P2 : matJ2 * matP2 = 0 := by decide
  have hPJ_sum : matP2 + matJ2 = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide
  let A : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ :=
    matP2 ⊗ₖ M + matJ2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)
  let B : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ := matP2 ⊗ₖ N
  have hA_sym : Aᵀ = A := by
    simp [A, Matrix.transpose_add, kron_transpose2, hP2_sym, hJ2_sym, hM_sym]
  have hB_sym : Bᵀ = B := by
    simp [B, kron_transpose2, hP2_sym, hN_sym]
  have hAB_comm : A * B = B * A := by
    simp only [A, B, add_mul, mul_add, kron_mul2, hJ2P2, hP2J2, Matrix.zero_kronecker,
      add_zero, zero_add, hMN_comm]
  have hA_pm : ∀ p q, A p q = 1 ∨ A p q = -1 := by
    intro ⟨a, i⟩ ⟨b, j⟩
    simp only [A, Matrix.add_apply, Matrix.kronecker_apply, M, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, hβ0, mul_zero, ↓reduceIte, mul_one, zero_add]
      fin_cases a <;> fin_cases b <;> left <;> decide
    · simp only [hij, ↓reduceIte, mul_zero, add_zero]
      have hP : matP2 a b = 1 ∨ matP2 a b = -1 := by fin_cases a <;> fin_cases b <;> decide
      rcases hP with h1 | h1 <;> rcases hβ_pm (j - i) (sub_ne_zero.mpr (Ne.symm hij)) with h2 | h2 <;>
        simp [h1, h2]
  have hB_pm : ∀ p q, B p q = 1 ∨ B p q = -1 := by
    intro ⟨a, i⟩ ⟨b, j⟩
    simp only [B, Matrix.kronecker_apply, N, Matrix.of_apply]
    have hP : matP2 a b = 1 ∨ matP2 a b = -1 := by fin_cases a <;> fin_cases b <;> decide
    rcases hP with h1 | h1 <;> rcases hα_pm (j - i) with h2 | h2 <;> simp [h1, h2]
  let X'r : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ :=
    Matrix.of fun p q => if A p q = B p q then A p q else 0
  let X'i : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ :=
    Matrix.of fun p q => if A p q = B p q then 0 else A p q
  have h2X'r : (2 : ℤ) • X'r = A + B := by
    ext p q; simp only [Matrix.smul_apply, X'r, Matrix.of_apply, Matrix.add_apply, smul_eq_mul]
    rcases hA_pm p q with h1 | h1 <;> rcases hB_pm p q with h2 | h2 <;> simp [h1, h2]
  have h2X'i : (2 : ℤ) • X'i = A - B := by
    ext p q; simp only [Matrix.smul_apply, X'i, Matrix.of_apply, Matrix.sub_apply, smul_eq_mul]
    rcases hA_pm p q with h1 | h1 <;> rcases hB_pm p q with h2 | h2 <;> simp [h1, h2]
  have hX'r_sym : X'rᵀ = X'r := by
    apply int_mat_cancel2 (c := 2) (by norm_num)
    rw [← Matrix.transpose_smul, h2X'r, Matrix.transpose_add, hA_sym, hB_sym]
  have hX'i_sym : X'iᵀ = X'i := by
    apply int_mat_cancel2 (c := 2) (by norm_num)
    rw [← Matrix.transpose_smul, h2X'i, Matrix.transpose_sub, hA_sym, hB_sym]
  let Y'r : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ :=
    matJ2 ⊗ₖ Zr + matP2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)
  let Y'i : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ := matJ2 ⊗ₖ Zi
  have hJ2_eq : Jmat2 (Fin 2 × ZMod n) = matJ2 ⊗ₖ Jmat2 (ZMod n) := by
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;> simp [Jmat2, matJ2, Matrix.kronecker_apply]
  have hP2_J : matP2 * matJ2 = 0 := hP2J2
  have hX'r_J : X'r * Jmat2 (Fin 2 × ZMod n) = Jmat2 (Fin 2 × ZMod n) := by
    apply int_mat_cancel2 (c := 2) (by norm_num)
    rw [← Matrix.smul_mul, h2X'r, hJ2_eq]
    simp only [A, B, add_mul, kron_mul2, hP2J2, hJ2J2, Matrix.zero_kronecker, zero_add, add_zero,
      one_mul, Matrix.smul_kronecker]
  have hX'i_J : X'i * Jmat2 (Fin 2 × ZMod n) = Jmat2 (Fin 2 × ZMod n) := by
    apply int_mat_cancel2 (c := 2) (by norm_num)
    rw [← Matrix.smul_mul, h2X'i, hJ2_eq]
    simp only [A, B, sub_mul, add_mul, kron_mul2, hP2J2, hJ2J2, Matrix.zero_kronecker, zero_add,
      sub_zero, one_mul, Matrix.smul_kronecker]
  have hJ_X'r : Jmat2 (Fin 2 × ZMod n) * X'r = Jmat2 (Fin 2 × ZMod n) := by
    have := congrArg Matrix.transpose hX'r_J
    simpa [Matrix.transpose_mul, hX'r_sym, show (Jmat2 (Fin 2 × ZMod n))ᵀ = Jmat2 _ by rfl] using this
  have hJ_X'i : Jmat2 (Fin 2 × ZMod n) * X'i = Jmat2 (Fin 2 × ZMod n) := by
    have := congrArg Matrix.transpose hX'i_J
    simpa [Matrix.transpose_mul, hX'i_sym, show (Jmat2 (Fin 2 × ZMod n))ᵀ = Jmat2 _ by rfl] using this
  have hY'r_J : Y'r * Jmat2 (Fin 2 × ZMod n) = 0 := by
    rw [hJ2_eq]; simp [Y'r, add_mul, kron_mul2, hZrJ, hP2J2]
  have hJ_Y'r : Jmat2 (Fin 2 × ZMod n) * Y'r = 0 := by
    rw [hJ2_eq]; simp [Y'r, mul_add, kron_mul2, hJZr, hJ2P2]
  have hY'i_J : Y'i * Jmat2 (Fin 2 × ZMod n) = 0 := by
    rw [hJ2_eq]; simp [Y'i, kron_mul2, hZiJ]
  have hJ_Y'i : Jmat2 (Fin 2 × ZMod n) * Y'i = 0 := by
    rw [hJ2_eq]; simp [Y'i, kron_mul2, hJZi]
  -- Commutation X' * Y' = Y' * X' (separately for real/imag pieces!)
  have hX'Y'_comm :
      X'r * Y'r = Y'r * X'r ∧ X'i * Y'i = Y'i * X'i ∧
      X'r * Y'i = Y'i * X'r ∧ X'i * Y'r = Y'r * X'i := by
    have hAYr : A * Y'r = Y'r * A := by
      simp only [A, Y'r, add_mul, mul_add, kron_mul2, hP2J2, hJ2P2, Matrix.zero_kronecker,
        zero_add, add_zero, one_mul, mul_one]
      abel
    have hBYr : B * Y'r = Y'r * B := by
      simp only [B, Y'r, add_mul, mul_add, kron_mul2, hP2J2, hJ2P2, Matrix.zero_kronecker,
        zero_add, add_zero, one_mul, mul_one]
    have hAYi : A * Y'i = Y'i * A := by
      simp only [A, Y'i, add_mul, mul_add, kron_mul2, hP2J2, hJ2P2, Matrix.zero_kronecker,
        zero_add, add_zero, one_mul, mul_one]
    have hBYi : B * Y'i = Y'i * B := by
      simp only [B, Y'i, kron_mul2, hP2J2, hJ2P2, Matrix.zero_kronecker]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply int_mat_cancel2 (c := 2) (by norm_num)
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, h2X'r, add_mul, hAYr, hBYr, ← mul_add]
    · apply int_mat_cancel2 (c := 2) (by norm_num)
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, h2X'i, sub_mul, hAYi, hBYi, ← mul_sub]
    · apply int_mat_cancel2 (c := 2) (by norm_num)
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, h2X'r, add_mul, hAYi, hBYi, ← mul_add]
    · apply int_mat_cancel2 (c := 2) (by norm_num)
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, h2X'i, sub_mul, hAYr, hBYr, ← mul_sub]
  -- Norm equations for X' and Y'
  have hX'2 : X'r * X'rᵀ + X'i * X'iᵀ =
      (q : ℤ) • (matP2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) +
      matJ2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ) := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ,
        (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [smul_add, h4, h4, ← Matrix.transpose_smul, ← Matrix.transpose_smul, h2X'r, h2X'i]
    have h1 : (A + B) * (A + B)ᵀ + (A - B) * (A - B)ᵀ = (2 : ℤ) • (A * A + B * B) := by
      simp only [Matrix.transpose_add, Matrix.transpose_sub, hA_sym, hB_sym, add_mul, mul_add,
        sub_mul, mul_sub]
      ext p q; simp; ring
    rw [h1]
    have hAB2 : A * A + B * B =
        (2 * (q : ℤ)) • (matP2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) +
        (2 : ℤ) • (matJ2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) := by
      simp only [A, B, add_mul, mul_add, kron_mul2, hP2P2, hJ2J2, hP2J2, hJ2P2,
        Matrix.zero_kronecker, zero_add, add_zero, one_mul, Matrix.smul_kronecker]
      have hre : (2 : ℤ) • (matP2 ⊗ₖ (M * M)) + (2 : ℤ) • (matJ2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) +
          (2 : ℤ) • (matP2 ⊗ₖ (N * N)) =
          (2 : ℤ) • (matP2 ⊗ₖ (M * M + N * N)) + (2 : ℤ) • (matJ2 ⊗ₖ 1) := by
        simp only [Matrix.kronecker_add, smul_add]; abel
      rw [hre, hM2N2, Matrix.kronecker_smul, smul_smul]
    rw [hAB2, smul_add, smul_smul, smul_smul, smul_add, smul_smul]
    congr 1; congr 1; ring
  have hX'skew : X'i * X'rᵀ = X'r * X'iᵀ := by
    apply int_mat_cancel2 (c := 4) (by norm_num)
    have h4 : ∀ U V : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ,
        (4 : ℤ) • (U * V) = ((2 : ℤ) • U) * ((2 : ℤ) • V) :=
      fun U V => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    rw [h4, h4, ← Matrix.transpose_smul, ← Matrix.transpose_smul, h2X'r, h2X'i]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, hA_sym, hB_sym, add_mul, mul_add,
      sub_mul, mul_sub, hAB_comm]
    abel
  have hY'2_r : Y'r * Y'rᵀ + Y'i * Y'iᵀ =
      (2 * (n : ℤ)) • (matJ2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) -
      (2 : ℤ) • Jmat2 (Fin 2 × ZMod n) +
      (2 : ℤ) • (matP2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) := by
    simp only [Y'r, Y'i, Matrix.transpose_add, kron_transpose2, hJ2_sym, hP2_sym,
      Matrix.transpose_one, add_mul, mul_add, kron_mul2, hJ2J2, hP2P2, hJ2P2, hP2J2,
      Matrix.zero_kronecker, zero_add, add_zero, one_mul, Matrix.smul_kronecker]
    have hre : (2 : ℤ) • (matJ2 ⊗ₖ (Zr * Zrᵀ)) + (2 : ℤ) • (matP2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) +
        (2 : ℤ) • (matJ2 ⊗ₖ (Zi * Ziᵀ)) =
        (2 : ℤ) • (matJ2 ⊗ₖ (Zr * Zrᵀ + Zi * Ziᵀ)) + (2 : ℤ) • (matP2 ⊗ₖ 1) := by
      simp only [Matrix.kronecker_add, smul_add]; abel
    rw [hre, hZZr, kron_sub2, Matrix.kronecker_smul, smul_sub, smul_smul, ← hJ2_eq]
  have hY'2_l : Y'rᵀ * Y'r + Y'iᵀ * Y'i =
      (2 * (n : ℤ)) • (matJ2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) -
      (2 : ℤ) • Jmat2 (Fin 2 × ZMod n) +
      (2 : ℤ) • (matP2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) := by
    simp only [Y'r, Y'i, Matrix.transpose_add, kron_transpose2, hJ2_sym, hP2_sym,
      Matrix.transpose_one, add_mul, mul_add, kron_mul2, hJ2J2, hP2P2, hJ2P2, hP2J2,
      Matrix.zero_kronecker, zero_add, add_zero, one_mul, Matrix.smul_kronecker]
    have hre : (2 : ℤ) • (matJ2 ⊗ₖ (Zrᵀ * Zr)) + (2 : ℤ) • (matP2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) +
        (2 : ℤ) • (matJ2 ⊗ₖ (Ziᵀ * Zi)) =
        (2 : ℤ) • (matJ2 ⊗ₖ (Zrᵀ * Zr + Ziᵀ * Zi)) + (2 : ℤ) • (matP2 ⊗ₖ 1) := by
      simp only [Matrix.kronecker_add, smul_add]; abel
    rw [hre, hZtZr, kron_sub2, Matrix.kronecker_smul, smul_sub, smul_smul, ← hJ2_eq]
  have hY'skew_r : Y'i * Y'rᵀ = Y'r * Y'iᵀ := by
    simp only [Y'r, Y'i, Matrix.transpose_add, kron_transpose2, hJ2_sym, hP2_sym,
      Matrix.transpose_one, add_mul, mul_add, kron_mul2, hJ2P2, hP2J2, Matrix.zero_kronecker,
      add_zero, hZZi]
  have hY'skew_l : Y'iᵀ * Y'r = Y'rᵀ * Y'i := by
    simp only [Y'r, Y'i, Matrix.transpose_add, kron_transpose2, hJ2_sym, hP2_sym,
      Matrix.transpose_one, add_mul, mul_add, kron_mul2, hJ2P2, hP2J2, Matrix.zero_kronecker,
      add_zero, hZtZi]
  have hX'Y'_sum :
      X'r * X'rᵀ + X'i * X'iᵀ + (Y'r * Y'rᵀ + Y'i * Y'iᵀ) + (2 : ℤ) • Jmat2 (Fin 2 × ZMod n) =
      (2 * ((q + 2 : ℕ) : ℤ)) • (1 : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ) := by
    rw [hX'2, hY'2_r]
    have h1 : (1 : Matrix (Fin 2 × ZMod n) (Fin 2 × ZMod n) ℤ) =
        (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ) := by
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hi : i₁ = i₂ <;>
        simp [Matrix.one_apply, ha, hi]
    have hqnZ : (2 * (n : ℤ)) = (q : ℤ) + 1 := by exact_mod_cast hqn
    have hcomb :
        ((q : ℤ) • (matP2 ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) + matJ2 ⊗ₖ 1) +
        ((2 * (n : ℤ)) • (matJ2 ⊗ₖ 1) - (2 : ℤ) • Jmat2 (Fin 2 × ZMod n) + (2 : ℤ) • (matP2 ⊗ₖ 1)) +
        (2 : ℤ) • Jmat2 (Fin 2 × ZMod n) =
        ((q : ℤ) + 2) • ((matP2 + matJ2) ⊗ₖ (1 : Matrix (ZMod n) (ZMod n) ℤ)) := by
      rw [Matrix.add_kronecker, smul_add, hqnZ]
      ext p r
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomb, hPJ_sum, Matrix.smul_kronecker, ← h1, smul_smul]
    congr 1; push_cast; ring
  -- Border to X, Y on Option (Fin 2 × ZMod n)
  let Xr : Matrix (Option (Fin 2 × ZMod n)) (Option (Fin 2 × ZMod n)) ℤ := Matrix.of fun a b =>
    match a, b with
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some p, some r => X'r p r
  let Xi : Matrix (Option (Fin 2 × ZMod n)) (Option (Fin 2 × ZMod n)) ℤ := Matrix.of fun a b =>
    match a, b with
    | none, none => 0
    | none, some _ => 0
    | some _, none => 0
    | some p, some r => X'i p r
  let Yr : Matrix (Option (Fin 2 × ZMod n)) (Option (Fin 2 × ZMod n)) ℤ := Matrix.of fun a b =>
    match a, b with
    | none, none => 1
    | none, some _ => 0
    | some _, none => 0
    | some p, some r => Y'r p r
  let Yi : Matrix (Option (Fin 2 × ZMod n)) (Option (Fin 2 × ZMod n)) ℤ := Matrix.of fun a b =>
    match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some p, some r => Y'i p r
  -- Helper row/col sum lemmas for X'r, X'i, Y'r, Y'i
  have hX'r_row : ∀ p, (∑ k, X'r p k) = 1 := fun p => by
    have := congrArg (fun X : Matrix _ _ ℤ => X p p) hX'r_J
    simpa [Matrix.mul_apply, Jmat2_apply] using this
  have hX'i_row : ∀ p, (∑ k, X'i p k) = 1 := fun p => by
    have := congrArg (fun X : Matrix _ _ ℤ => X p p) hX'i_J
    simpa [Matrix.mul_apply, Jmat2_apply] using this
  have hX'r_col : ∀ p, (∑ k, X'r k p) = 1 := fun p => by
    have := congrArg (fun X : Matrix _ _ ℤ => X p p) hJ_X'r
    simpa [Matrix.mul_apply, Jmat2_apply] using this
  have hX'i_col : ∀ p, (∑ k, X'i k p) = 1 := fun p => by
    have := congrArg (fun X : Matrix _ _ ℤ => X p p) hJ_X'i
    simpa [Matrix.mul_apply, Jmat2_apply] using this
  have hY'r_row : ∀ p, (∑ k, Y'r p k) = 0 := fun p => by
    have := congrArg (fun X : Matrix _ _ ℤ => X p p) hY'r_J
    simpa [Matrix.mul_apply, Jmat2_apply] using this
  have hY'i_row : ∀ p, (∑ k, Y'i p k) = 0 := fun p => by
    have := congrArg (fun X : Matrix _ _ ℤ => X p p) hY'i_J
    simpa [Matrix.mul_apply, Jmat2_apply] using this
  have hY'r_col : ∀ p, (∑ k, Y'r k p) = 0 := fun p => by
    have := congrArg (fun X : Matrix _ _ ℤ => X p p) hJ_Y'r
    simpa [Matrix.mul_apply, Jmat2_apply] using this
  have hY'i_col : ∀ p, (∑ k, Y'i k p) = 0 := fun p => by
    have := congrArg (fun X : Matrix _ _ ℤ => X p p) hJ_Y'i
    simpa [Matrix.mul_apply, Jmat2_apply] using this
  -- Check bordered X, Y equations
  have hXY_r : Xr * Xrᵀ + Xi * Xiᵀ + (Yr * Yrᵀ + Yi * Yiᵀ) =
      (2 * ((q + 2 : ℕ) : ℤ)) • (1 : Matrix (Option (Fin 2 × ZMod n)) _ ℤ) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases a <;> cases b
    · simp [Xr, Xi, Yr, Yi, Fintype.card_prod, Fintype.card_fin, ZMod.card]; omega
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_neg, mul_one, mul_zero, one_mul, zero_mul,
        zero_add, add_zero, Finset.sum_const_zero, reduceCtorEq, ↓reduceIte, hX'r_row, hY'i_row]
      ring
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_one, mul_zero, add_zero,
        Finset.sum_const_zero, reduceCtorEq, ↓reduceIte, hX'r_row, hY'i_row]
      ring
    · rename_i p r
      have h := congrArg (fun X : Matrix _ _ ℤ => X p r) hX'Y'_sum
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Jmat2_apply, smul_eq_mul, mul_one] at h
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, Option.some.injEq]
      linarith
  have hXY_l : Xrᵀ * Xr + Xiᵀ * Xi + (Yrᵀ * Yr + Yiᵀ * Yi) =
      (2 * ((q + 2 : ℕ) : ℤ)) • (1 : Matrix (Option (Fin 2 × ZMod n)) _ ℤ) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases a <;> cases b
    · simp [Xr, Xi, Yr, Yi, Fintype.card_prod, Fintype.card_fin, ZMod.card]; omega
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, neg_mul, mul_one, mul_zero, one_mul,
        zero_mul, zero_add, add_zero, Finset.sum_const_zero, reduceCtorEq, ↓reduceIte,
        Finset.sum_neg_distrib, hX'r_col, hY'i_col]
      ring
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_neg, mul_one, mul_zero,
        zero_add, add_zero, Finset.sum_const_zero, reduceCtorEq, ↓reduceIte,
        Finset.sum_neg_distrib, hX'r_col, hY'i_col]
      ring
    · rename_i p r
      have h1 := congrArg (fun X : Matrix _ _ ℤ => X p r) hX'Y'_sum
      have h2 := congrArg (fun X : Matrix _ _ ℤ => X p r) (hY'2_l.trans hY'2_r.symm)
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, Jmat2_apply, smul_eq_mul, mul_one] at h1 h2
      have hXsym1 : ∀ k, X'r k p = X'r p k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X p k) hX'r_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym1' : ∀ k, X'r k r = X'r r k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X r k) hX'r_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym2 : ∀ k, X'i k p = X'i p k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X p k) hX'i_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym2' : ∀ k, X'i k r = X'i r k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X r k) hX'i_sym
        simpa [Matrix.transpose_apply] using this
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, Option.some.injEq]
      simp_rw [hXsym1, hXsym1', hXsym2, hXsym2']
      linarith
  have hXY_skew_r : Xi * Xrᵀ + Yi * Yrᵀ = Xr * Xiᵀ + Yr * Yiᵀ := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option]
    cases a <;> cases b
    · simp [Xr, Xi, Yr, Yi]
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_zero, one_mul, zero_mul,
        zero_add, add_zero, Finset.sum_const_zero, hX'i_row, hY'r_row]
      ring
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_one, mul_zero,
        zero_add, add_zero, Finset.sum_const_zero, hX'i_row, hY'r_row]
      ring
    · rename_i p r
      have h1 := congrArg (fun X : Matrix _ _ ℤ => X p r) hX'skew
      have h2 := congrArg (fun X : Matrix _ _ ℤ => X p r) hY'skew_r
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1 h2
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply]; linarith
  have hXY_skew_l : Xiᵀ * Xr + Yiᵀ * Yr = Xrᵀ * Xi + Yrᵀ * Yi := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option]
    cases a <;> cases b
    · simp [Xr, Xi, Yr, Yi]
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_one, mul_zero, one_mul, zero_mul,
        zero_add, add_zero, Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib,
        hX'i_col, hY'r_col]
      ring
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_one, mul_zero,
        zero_add, add_zero, Finset.sum_const_zero, mul_neg, Finset.sum_neg_distrib,
        hX'i_col, hY'r_col]
      ring
    · rename_i p r
      have h1 := congrArg (fun X : Matrix _ _ ℤ => X p r) hX'skew
      have h2 := congrArg (fun X : Matrix _ _ ℤ => X p r) hY'skew_l
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at h1 h2
      have hXsym1 : ∀ k, X'r k p = X'r p k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X p k) hX'r_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym1' : ∀ k, X'r k r = X'r r k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X r k) hX'r_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym2 : ∀ k, X'i k p = X'i p k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X p k) hX'i_sym
        simpa [Matrix.transpose_apply] using this
      have hXsym2' : ∀ k, X'i k r = X'i r k := fun k => by
        have := congrArg (fun X : Matrix _ _ ℤ => X r k) hX'i_sym
        simpa [Matrix.transpose_apply] using this
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply]
      simp_rw [hXsym1, hXsym1', hXsym2, hXsym2']
      linarith
  have hXY_comm_re : Xr * Yr - Xi * Yi = Yr * Xr - Yi * Xi := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_option]
    cases a <;> cases b
    · simp [Xr, Xi, Yr, Yi]
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_one, mul_zero, one_mul, zero_mul,
        zero_add, add_zero, Finset.sum_const_zero, hY'r_row, hY'r_col, hX'i_row, hX'i_col]
      ring
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_one, mul_zero, one_mul, zero_mul,
        zero_add, add_zero, Finset.sum_const_zero, neg_mul, mul_neg, Finset.sum_neg_distrib,
        hY'r_row, hY'r_col, hX'i_row, hX'i_col]
      ring
    · rename_i p r
      have h1 := congrArg (fun X : Matrix _ _ ℤ => X p r) hX'Y'_comm.1
      have h2 := congrArg (fun X : Matrix _ _ ℤ => X p r) hX'Y'_comm.2.1
      simp only [Matrix.mul_apply] at h1 h2
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply]; linarith
  have hXY_comm_im : Xr * Yi + Xi * Yr = Yr * Xi + Yi * Xr := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_option]
    cases a <;> cases b
    · simp [Xr, Xi, Yr, Yi]
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_one, mul_zero, one_mul, zero_mul,
        zero_add, add_zero, Finset.sum_const_zero, hY'i_row, hY'i_col, hX'r_row, hX'r_col]
    · rename_i p
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply, mul_one, mul_zero, one_mul, zero_mul,
        zero_add, add_zero, Finset.sum_const_zero, neg_mul, mul_neg, Finset.sum_neg_distrib,
        hY'i_row, hY'i_col, hX'r_row, hX'r_col]
      ring
    · rename_i p r
      have h1 := congrArg (fun X : Matrix _ _ ℤ => X p r) hX'Y'_comm.2.2.1
      have h2 := congrArg (fun X : Matrix _ _ ℤ => X p r) hX'Y'_comm.2.2.2
      simp only [Matrix.mul_apply] at h1 h2
      simp only [Xr, Xi, Yr, Yi, Matrix.of_apply]; linarith
  -- Assemble K = [[X, Y], [Y*, -X*]] on Bool × Option (Fin 2 × ZMod n)
  let Kr : Matrix (Bool × Option (Fin 2 × ZMod n)) (Bool × Option (Fin 2 × ZMod n)) ℤ :=
    Matrix.of fun a b =>
      match a.1, b.1 with
      | false, false => Xr a.2 b.2
      | false, true => Yr a.2 b.2
      | true, false => Yrᵀ a.2 b.2
      | true, true => (-Xrᵀ) a.2 b.2
  let Ki : Matrix (Bool × Option (Fin 2 × ZMod n)) (Bool × Option (Fin 2 × ZMod n)) ℤ :=
    Matrix.of fun a b =>
      match a.1, b.1 with
      | false, false => Xi a.2 b.2
      | false, true => Yi a.2 b.2
      | true, false => (-Yiᵀ) a.2 b.2
      | true, true => Xiᵀ a.2 b.2
  have hX_quat : ∀ a b, IsQuatUnit (Xr a b) (Xi a b) := by
    intro a b
    cases a <;> cases b <;> simp only [Xr, Xi, Matrix.of_apply]
    · simp [IsQuatUnit]
    · simp [IsQuatUnit]
    · simp [IsQuatUnit]
    · rename_i p r
      simp only [X'r, X'i, Matrix.of_apply]
      rcases hA_pm p r with h1 | h1 <;> rcases hB_pm p r with h2 | h2 <;>
        simp [IsQuatUnit, h1, h2]
  have hY_quat : ∀ a b, IsQuatUnit (Yr a b) (Yi a b) := by
    intro a b
    cases a <;> cases b <;> simp only [Yr, Yi, Matrix.of_apply]
    · simp [IsQuatUnit]
    · simp [IsQuatUnit]
    · simp [IsQuatUnit]
    · rename_i p r
      rcases p with ⟨u, i⟩; rcases r with ⟨w, j⟩
      simp only [Y'r, Y'i, Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [(hZ_diag i).1, (hZ_diag i).2, mul_zero, ↓reduceIte, mul_one, zero_add]
        fin_cases u <;> fin_cases w <;> simp [IsQuatUnit, matP2]
      · simp only [hij, ↓reduceIte, mul_zero, add_zero]
        have hJ : matJ2 u w = 1 := by fin_cases u <;> fin_cases w <;> decide
        rw [hJ, one_mul, one_mul]
        exact hZ_off i j hij
  refine turyn_doubling (v := q + 2) ?_ Kr Ki ?_ ?_ ?_
  · simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_fin, ZMod.card]
    omega
  · intro ⟨b₁, a⟩ ⟨b₂, c⟩
    cases b₁ <;> cases b₂
    · exact hX_quat a c
    · exact hY_quat a c
    · rcases hY_quat c a with ⟨h | h, h0⟩ | ⟨h0, h | h⟩ <;> simp [Kr, Ki, IsQuatUnit, h, h0]
    · rcases hX_quat c a with ⟨h | h, h0⟩ | ⟨h0, h | h⟩ <;> simp [Kr, Ki, IsQuatUnit, h, h0]
  · ext ⟨b₁, a⟩ ⟨b₂, c⟩
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    cases b₁ <;> cases b₂
    · have h := congrArg (fun M : Matrix _ _ ℤ => M a c) hXY_r
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h
      simp only [Kr, Ki, Matrix.of_apply, Prod.mk.injEq, true_and]
      linarith
    · have h := congrArg (fun M : Matrix _ _ ℤ => M a c) hXY_comm_re
      simp only [Matrix.sub_apply, Matrix.mul_apply] at h
      simp only [Kr, Ki, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Prod.mk.injEq, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero,
        mul_neg, Finset.sum_neg_distrib]
      linarith
    · have h := congrArg (fun M : Matrix _ _ ℤ => M c a) hXY_comm_re
      simp only [Matrix.sub_apply, Matrix.mul_apply] at h
      simp only [Kr, Ki, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Prod.mk.injEq, Bool.true_eq_false, false_and, ↓reduceIte, mul_zero,
        neg_mul, Finset.sum_neg_distrib]
      have ha : (∑ k, Yr k a * Xr c k) = ∑ k, Xr c k * Yr k a :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hb : (∑ k, Xr k a * Yr c k) = ∑ k, Yr c k * Xr k a :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hc : (∑ k, Yi k a * Xi c k) = ∑ k, Xi c k * Yi k a :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hd : (∑ k, Xi k a * Yi c k) = ∑ k, Yi c k * Xi k a :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      linarith
    · have h := congrArg (fun M : Matrix _ _ ℤ => M a c) hXY_l
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul] at h
      simp only [Kr, Ki, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        Prod.mk.injEq, true_and, neg_mul, mul_neg, neg_neg]
      linarith
  · ext ⟨b₁, a⟩ ⟨b₂, c⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b₁ <;> cases b₂
    · have h := congrArg (fun M : Matrix _ _ ℤ => M a c) hXY_skew_r
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
      simp only [Kr, Ki, Matrix.of_apply]; linarith
    · have h := congrArg (fun M : Matrix _ _ ℤ => M a c) hXY_comm_im
      simp only [Matrix.add_apply, Matrix.mul_apply] at h
      simp only [Kr, Ki, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        mul_neg, Finset.sum_neg_distrib]
      linarith
    · have h := congrArg (fun M : Matrix _ _ ℤ => M c a) hXY_comm_im
      simp only [Matrix.add_apply, Matrix.mul_apply] at h
      simp only [Kr, Ki, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        neg_mul, Finset.sum_neg_distrib]
      have ha : (∑ k, Yi k a * Xr c k) = ∑ k, Xr c k * Yi k a :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hb : (∑ k, Xi k a * Yr c k) = ∑ k, Yr c k * Xi k a :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hc : (∑ k, Yr k a * Xi c k) = ∑ k, Xi c k * Yr k a :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hd : (∑ k, Xr k a * Yi c k) = ∑ k, Yi c k * Xr k a :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      linarith
    · have h := congrArg (fun M : Matrix _ _ ℤ => M a c) hXY_skew_l
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
      simp only [Kr, Ki, Matrix.of_apply, Matrix.transpose_apply, Matrix.neg_apply,
        neg_mul, mul_neg, Finset.sum_neg_distrib]
      linarith

/- ## Section 5: Base-2048 Kronecker-substitution PAF verifier & order 2572 certificate -/

private def szAList : List ℤ :=
  [0, -1, -1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1,
   1, -1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1,
   1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1,
   -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1,
   -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1,
   -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1,
   -1]

private def szBList : List ℤ :=
  [0, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1,
   -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1,
   -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1, 1,
   1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1,
   1, -1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1,
   1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1]

private def szCList : List ℤ :=
  [1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, 1,
   -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1,
   1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, 1, 1,
   -1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1,
   1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, -1, 1,
   -1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1]

private def szDList : List ℤ :=
  [1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1,
   1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1,
   -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, 1,
   1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1,
   -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1,
   -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1]

private def encHorner (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + B * encHorner B l

private lemma encHorner_eq_sum (B : ℕ) (l : List ℕ) :
    encHorner B l = ∑ i : Fin l.length, l[i] * B ^ i.val := by
  induction l with
  | nil => simp [encHorner]
  | cons a l ih =>
    simp only [encHorner, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, ih, Finset.mul_sum, Fin.getElem_fin, List.getElem_cons_zero,
      List.getElem_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring

private lemma sum_digits_lt (B : ℕ) (_hB : 0 < B) :
    ∀ (N : ℕ) (c : Fin N → ℕ), (∀ i, c i < B) →
      (∑ i : Fin N, c i * B ^ i.val) < B ^ N := by
  intro N
  induction N with
  | zero => intro _ _; simp
  | succ m ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc]
    have hlo : (∑ i : Fin m, c i.castSucc * B ^ i.val) < B ^ m :=
      ih (fun i => c i.castSucc) (fun i => hc i.castSucc)
    have hhi : c (Fin.last m) + 1 ≤ B := hc (Fin.last m)
    calc (∑ i : Fin m, c i.castSucc * B ^ i.val) + c (Fin.last m) * B ^ m
        < B ^ m + c (Fin.last m) * B ^ m := by omega
      _ = (c (Fin.last m) + 1) * B ^ m := by ring
      _ ≤ B * B ^ m := Nat.mul_le_mul_right _ hhi
      _ = B ^ (m + 1) := by rw [pow_succ']

private lemma base_digit_extract {B N : ℕ} (hB : 0 < B) (c : Fin N → ℕ)
    (hc : ∀ i, c i < B) (d : Fin N) :
    ((∑ i : Fin N, c i * B ^ i.val) / B ^ d.val) % B = c d := by
  let lo : Finset (Fin N) := Finset.univ.filter (fun i => i.val < d.val)
  let hi : Finset (Fin N) := Finset.univ.filter (fun i => d.val < i.val)
  have hsplit : (∑ i : Fin N, c i * B ^ i.val) =
      (∑ i ∈ lo, c i * B ^ i.val) + c d * B ^ d.val + (∑ i ∈ hi, c i * B ^ i.val) := by
    have hu1 : Finset.univ = insert d (lo ∪ hi) := by
      ext i; simp only [lo, hi, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i.val d.val with h | h | h
      · right; left; exact h
      · left; exact Fin.ext h
      · right; right; exact h
    have hd_not : d ∉ lo ∪ hi := by simp [lo, hi]
    have hdisj : Disjoint lo hi := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    conv_lhs => rw [hu1, Finset.sum_insert hd_not, Finset.sum_union hdisj]
    ring
  have hlo_lt : (∑ i ∈ lo, c i * B ^ i.val) < B ^ d.val := by
    let c' : Fin d.val → ℕ := fun j => c ⟨j.val, lt_trans j.isLt d.isLt⟩
    have hbij : (∑ i ∈ lo, c i * B ^ i.val) = ∑ j : Fin d.val, c' j * B ^ j.val := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d.val → ℕ) h))
        (fun j _ => ⟨⟨j.val, lt_trans j.isLt d.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact sum_digits_lt B hB d.val c' (fun j => hc _)
  have hhi_dvd : B ^ (d.val + 1) ∣ ∑ i ∈ hi, c i * B ^ i.val := by
    refine Finset.dvd_sum fun i hi_mem => ?_
    have hlt : d.val + 1 ≤ i.val := (Finset.mem_filter.mp hi_mem).2
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow B hlt) _
  rcases hhi_dvd with ⟨Q, hQ⟩
  rw [hsplit, hQ]
  have hdiv : ((∑ i ∈ lo, c i * B ^ i.val) + c d * B ^ d.val + B ^ (d.val + 1) * Q) / B ^ d.val =
      c d + B * Q := by
    have hrew : (∑ i ∈ lo, c i * B ^ i.val) + c d * B ^ d.val + B ^ (d.val + 1) * Q =
        (∑ i ∈ lo, c i * B ^ i.val) + B ^ d.val * (c d + B * Q) := by
      rw [pow_succ]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (pow_pos hB d.val), Nat.div_eq_of_lt hlo_lt, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc d)]

private lemma nat_div_mod_extract {B m k x : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (((x / B ^ m) % B ^ (m - 1)) / B ^ (k - 1)) % B = (x / B ^ (m - 1 + k)) % B := by
  have h1 : B ^ (m - 1) = B ^ (k - 1) * B ^ (m - k) := by
    rw [← pow_add]; congr 1; omega
  have h2 : B ^ (m - k) = B * B ^ (m - k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : (x / B ^ m) % (B ^ (k - 1) * (B * B ^ (m - k - 1))) / B ^ (k - 1) % B =
      (x / B ^ m) / B ^ (k - 1) % B := by
    have hA : ∀ n a b : ℕ, (n % (a * b)) / a = (n / a) % b := fun n a b => by
      by_cases ha : a = 0
      · subst ha; simp
      · have := Nat.mod_mul_right_div_self n a b; simpa [mul_comm] using this
    rw [hA, Nat.mod_mul_right_mod]
  rw [h1, h2, h3, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; omega

private lemma kronecker_expand {m B : ℕ} (hm : 1 ≤ m)
    (p q : List ℕ) (hp : p.length = m) (hq : q.length = m)
    (hp1 : ∀ x ∈ p, x ≤ 1) (hq1 : ∀ x ∈ q, x ≤ 1) :
    ∃ c : Fin (3 * m - 1) → ℕ,
      (∀ d, c d ≤ m) ∧
      encHorner B p * (1 + B ^ m) * encHorner B q.reverse = ∑ d : Fin (3 * m - 1), c d * B ^ d.val ∧
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m),
        c ⟨m - 1 + k, by omega⟩ =
          ∑ j : Fin m, p[(j.val + k) % m]'(by rw [hp]; exact Nat.mod_lt _ (by omega)) *
            q[j.val]'(by rw [hq]; exact j.isLt) := by
  let N := 3 * m - 1
  let c : Fin N → ℕ := fun d =>
    ∑ j : Fin m,
      ((if h1 : d.val + j.val ≥ m - 1 ∧ d.val + j.val - (m - 1) < m then
        p[d.val + j.val - (m - 1)]'(by omega) * q[j.val]'(by omega) else 0) +
       (if h2 : d.val + j.val ≥ 2 * m - 1 ∧ d.val + j.val - (2 * m - 1) < m then
        p[d.val + j.val - (2 * m - 1)]'(by omega) * q[j.val]'(by omega) else 0))
  refine ⟨c, ?_, ?_, ?_⟩
  · intro d
    calc c d ≤ ∑ _j : Fin m, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hqle : q[j.val]'(by omega) ≤ 1 := hq1 _ (List.getElem_mem ..)
          split_ifs with h1 h2 h2
          · omega
          · have hple : p[d.val + j.val - (m - 1)]'(by omega) ≤ 1 := hp1 _ (List.getElem_mem ..)
            simpa using Nat.mul_le_mul hple hqle
          · have hple : p[d.val + j.val - (2 * m - 1)]'(by omega) ≤ 1 := hp1 _ (List.getElem_mem ..)
            simpa using Nat.mul_le_mul hple hqle
          · omega
      _ = m := by simp
  · rw [encHorner_eq_sum, encHorner_eq_sum]
    have hp_sum : (∑ i : Fin p.length, p[i] * B ^ i.val) =
        ∑ i : Fin m, p[i.val]'(by omega) * B ^ i.val := by
      subst hp; rfl
    have hq_sum : (∑ j : Fin q.reverse.length, q.reverse[j] * B ^ j.val) =
        ∑ j : Fin m, q[j.val]'(by omega) * B ^ (m - 1 - j.val) := by
      have hlen : q.reverse.length = m := by rw [List.length_reverse, hq]
      refine Finset.sum_bij (fun j _ => ⟨m - 1 - j.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega))
        (fun j _ => ⟨⟨m - 1 - j.val, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only; omega)⟩)
        ?_
      intro j _
      simp only [Fin.getElem_fin, List.getElem_reverse]
      congr 1
      · congr 1; omega
      · congr 1; omega
    rw [hp_sum, hq_sum]
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hlhs :
        (∑ i : Fin m, ∑ j : Fin m,
          p[i.val]'(by omega) * B ^ i.val * (1 + B ^ m) *
            (q[j.val]'(by omega) * B ^ (m - 1 - j.val))) =
        (∑ i : Fin m, ∑ j : Fin m,
          p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ (i.val + (m - 1 - j.val))) +
        (∑ i : Fin m, ∑ j : Fin m,
          p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ (i.val + m + (m - 1 - j.val))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [pow_add]; ring
    rw [hlhs]
    simp only [c, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∀ i : Fin m,
          p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ (i.val + (m - 1 - j.val)) =
          ∑ d : Fin N, if d.val = i.val + (m - 1 - j.val) then
            p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ d.val else 0 := by
        intro i
        rw [Finset.sum_eq_single ⟨i.val + (m - 1 - j.val), by dsimp [N]; omega⟩]
        · simp
        · intro d _ hd; rw [if_neg]; intro heq; exact hd (Fin.ext heq)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [Finset.sum_eq_single ⟨d.val + j.val - (m - 1), by omega⟩]
        · dsimp only; rw [if_pos (by omega)]
        · intro i _ hi; rw [if_neg]; intro heq; exact hi (Fin.ext (by dsimp only; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [zero_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; intro heq; exact hd ⟨by omega, by omega⟩
    · rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∀ i : Fin m,
          p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ (i.val + m + (m - 1 - j.val)) =
          ∑ d : Fin N, if d.val = i.val + m + (m - 1 - j.val) then
            p[i.val]'(by omega) * q[j.val]'(by omega) * B ^ d.val else 0 := by
        intro i
        rw [Finset.sum_eq_single ⟨i.val + m + (m - 1 - j.val), by dsimp [N]; omega⟩]
        · simp
        · intro d _ hd; rw [if_neg]; intro heq; exact hd (Fin.ext heq)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hd
      · rw [Finset.sum_eq_single ⟨d.val + j.val - (2 * m - 1), by omega⟩]
        · dsimp only; rw [if_pos (by omega)]
        · intro i _ hi; rw [if_neg]; intro heq; exact hi (Fin.ext (by dsimp only; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [zero_mul]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]; intro heq; exact hd ⟨by omega, by omega⟩
  · intro k hk1 hkm
    dsimp [c]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val + k < m
    · have hmod : (j.val + k) % m = j.val + k := Nat.mod_eq_of_lt hj
      have h1 : m - 1 + k + j.val ≥ m - 1 ∧ m - 1 + k + j.val - (m - 1) < m := by omega
      have h2 : ¬ (m - 1 + k + j.val ≥ 2 * m - 1 ∧ m - 1 + k + j.val - (2 * m - 1) < m) := by omega
      rw [dif_pos h1, dif_neg h2, add_zero]
      congr 2; omega
    · have hmod : (j.val + k) % m = j.val + k - m := by
        have : j.val + k = m + (j.val + k - m) := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h1 : ¬ (m - 1 + k + j.val ≥ m - 1 ∧ m - 1 + k + j.val - (m - 1) < m) := by omega
      have h2 : m - 1 + k + j.val ≥ 2 * m - 1 ∧ m - 1 + k + j.val - (2 * m - 1) < m := by omega
      rw [dif_neg h1, dif_pos h2, zero_add]
      congr 2; omega

private lemma kronecker_paf_of_nat_eq {m B : ℕ} (hm : 1 ≤ m) (hB : 8 * m < B)
    (lA lB lC lD : List ℤ)
    (hlenA : lA.length = m) (hlenB : lB.length = m)
    (hlenC : lC.length = m) (hlenD : lD.length = m)
    (hpmA : ∀ x ∈ lA, x = 0 ∨ x = 1 ∨ x = -1)
    (hpmB : ∀ x ∈ lB, x = 0 ∨ x = 1 ∨ x = -1)
    (hpmC : ∀ x ∈ lC, x = 0 ∨ x = 1 ∨ x = -1)
    (hpmD : ∀ x ∈ lD, x = 0 ∨ x = 1 ∨ x = -1)
    (hnat :
      let posOf (l : List ℤ) : List ℕ := l.map (fun x => if x = 1 then 1 else 0)
      let negOf (l : List ℤ) : List ℕ := l.map (fun x => if x = -1 then 1 else 0)
      let posPair (l : List ℤ) : ℕ :=
        encHorner B (posOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse +
        encHorner B (negOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse
      let negPair (l : List ℤ) : ℕ :=
        encHorner B (posOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse +
        encHorner B (negOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse
      ((posPair lA + posPair lB + posPair lC + posPair lD) / B ^ m) % B ^ (m - 1) =
      ((negPair lA + negPair lB + negPair lC + negPair lD) / B ^ m) % B ^ (m - 1)) :
    have : NeZero m := ⟨by omega⟩
    let toFn (l : List ℤ) (hl : l.length = m) : ZMod m → ℤ := fun x => l[x.val]'(by rw [hl]; exact x.val_lt)
    ∀ k : ZMod m, k ≠ 0 →
      (∑ x : ZMod m,
        (toFn lA hlenA x * toFn lA hlenA (x + k) +
         toFn lB hlenB x * toFn lB hlenB (x + k) +
         toFn lC hlenC x * toFn lC hlenC (x + k) +
         toFn lD hlenD x * toFn lD hlenD (x + k))) = 0 := by
  intro _ toFn
  have hB_pos : 0 < B := by omega
  let N := 3 * m - 1
  let posOf (l : List ℤ) : List ℕ := l.map (fun x => if x = 1 then 1 else 0)
  let negOf (l : List ℤ) : List ℕ := l.map (fun x => if x = -1 then 1 else 0)
  have hpair : ∀ (l : List ℤ) (hl : l.length = m) (hpm : ∀ x ∈ l, x = 0 ∨ x = 1 ∨ x = -1),
      ∃ cp cn : Fin N → ℕ,
        (∀ d, cp d ≤ 2 * m ∧ cn d ≤ 2 * m) ∧
        encHorner B (posOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse +
          encHorner B (negOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse =
          ∑ d : Fin N, cp d * B ^ d.val ∧
        encHorner B (posOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse +
          encHorner B (negOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse =
          ∑ d : Fin N, cn d * B ^ d.val ∧
        ∀ k : ZMod m, k ≠ 0 →
          ((cp ⟨m - 1 + k.val, by have := k.val_lt; dsimp [N]; omega⟩ : ℤ) -
           (cn ⟨m - 1 + k.val, by have := k.val_lt; dsimp [N]; omega⟩ : ℤ)) =
          ∑ x : ZMod m, toFn l hl x * toFn l hl (x + k) := by
    intro l hl hpm
    have hlp : (posOf l).length = m := by simp [posOf, hl]
    have hln : (negOf l).length = m := by simp [negOf, hl]
    have h1p : ∀ x ∈ posOf l, x ≤ 1 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; split_ifs <;> omega
    have h1n : ∀ x ∈ negOf l, x ≤ 1 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; split_ifs <;> omega
    obtain ⟨cpp, hcpp_le, hcpp_eq, hcpp_k⟩ := kronecker_expand (B := B) hm (posOf l) (posOf l) hlp hlp h1p h1p
    obtain ⟨cnn, hcnn_le, hcnn_eq, hcnn_k⟩ := kronecker_expand (B := B) hm (negOf l) (negOf l) hln hln h1n h1n
    obtain ⟨cpn, hcpn_le, hcpn_eq, hcpn_k⟩ := kronecker_expand (B := B) hm (posOf l) (negOf l) hlp hln h1p h1n
    obtain ⟨cnp, hcnp_le, hcnp_eq, hcnp_k⟩ := kronecker_expand (B := B) hm (negOf l) (posOf l) hln hlp h1n h1p
    refine ⟨fun d => cpp d + cnn d, fun d => cpn d + cnp d, ?_, ?_, ?_, ?_⟩
    · intro d; exact ⟨by have := hcpp_le d; have := hcnn_le d; dsimp only; omega,
        by have := hcpn_le d; have := hcnp_le d; dsimp only; omega⟩
    · rw [hcpp_eq, hcnn_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    · rw [hcpn_eq, hcnp_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    · intro k hk
      have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h => hk (by rw [← ZMod.natCast_zmod_val k, h]; simp))
      have hkm : k.val < m := k.val_lt
      dsimp only
      rw [hcpp_k k.val hk1 hkm, hcnn_k k.val hk1 hkm, hcpn_k k.val hk1 hkm, hcnp_k k.val hk1 hkm]
      push_cast
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_bij (fun j _ => (j.val : ZMod m))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by
          have := congrArg ZMod.val h
          rwa [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at this))
        (fun x _ => ⟨⟨x.val, x.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val x⟩)
        ?_
      intro j _
      have hjv : ((j.val : ZMod m)).val = j.val := ZMod.val_natCast_of_lt j.isLt
      have hjk : ((j.val : ZMod m) + k).val = (j.val + k.val) % m := by
        rw [ZMod.val_add, hjv]
      simp only [toFn, hjv, hjk, posOf, negOf, List.getElem_map]
      have h1 := hpm _ (List.getElem_mem (l := l) (n := j.val) (by omega))
      have h2 := hpm _ (List.getElem_mem (l := l) (n := (j.val + k.val) % m) (by rw [hl]; exact Nat.mod_lt _ (by omega)))
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp [h1, h2]
  obtain ⟨cpA, cnA, hleA, hpA, hnA, hkA⟩ := hpair lA hlenA hpmA
  obtain ⟨cpB, cnB, hleB, hpB, hnB, hkB⟩ := hpair lB hlenB hpmB
  obtain ⟨cpC, cnC, hleC, hpC, hnC, hkC⟩ := hpair lC hlenC hpmC
  obtain ⟨cpD, cnD, hleD, hpD, hnD, hkD⟩ := hpair lD hlenD hpmD
  let cpTot : Fin N → ℕ := fun d => cpA d + cpB d + cpC d + cpD d
  let cnTot : Fin N → ℕ := fun d => cnA d + cnB d + cnC d + cnD d
  have hcp_lt : ∀ d, cpTot d < B := fun d => by
    have := (hleA d).1; have := (hleB d).1; have := (hleC d).1; have := (hleD d).1
    dsimp only [cpTot]; omega
  have hcn_lt : ∀ d, cnTot d < B := fun d => by
    have := (hleA d).2; have := (hleB d).2; have := (hleC d).2; have := (hleD d).2
    dsimp only [cnTot]; omega
  have hpos_eq :
      (encHorner B (posOf lA) * (1 + B ^ m) * encHorner B (posOf lA).reverse +
        encHorner B (negOf lA) * (1 + B ^ m) * encHorner B (negOf lA).reverse) +
      (encHorner B (posOf lB) * (1 + B ^ m) * encHorner B (posOf lB).reverse +
        encHorner B (negOf lB) * (1 + B ^ m) * encHorner B (negOf lB).reverse) +
      (encHorner B (posOf lC) * (1 + B ^ m) * encHorner B (posOf lC).reverse +
        encHorner B (negOf lC) * (1 + B ^ m) * encHorner B (negOf lC).reverse) +
      (encHorner B (posOf lD) * (1 + B ^ m) * encHorner B (posOf lD).reverse +
        encHorner B (negOf lD) * (1 + B ^ m) * encHorner B (negOf lD).reverse) =
      ∑ d : Fin N, cpTot d * B ^ d.val := by
    rw [hpA, hpB, hpC, hpD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by dsimp [cpTot]; ring
  have hneg_eq :
      (encHorner B (posOf lA) * (1 + B ^ m) * encHorner B (negOf lA).reverse +
        encHorner B (negOf lA) * (1 + B ^ m) * encHorner B (posOf lA).reverse) +
      (encHorner B (posOf lB) * (1 + B ^ m) * encHorner B (negOf lB).reverse +
        encHorner B (negOf lB) * (1 + B ^ m) * encHorner B (posOf lB).reverse) +
      (encHorner B (posOf lC) * (1 + B ^ m) * encHorner B (negOf lC).reverse +
        encHorner B (negOf lC) * (1 + B ^ m) * encHorner B (posOf lC).reverse) +
      (encHorner B (posOf lD) * (1 + B ^ m) * encHorner B (negOf lD).reverse +
        encHorner B (negOf lD) * (1 + B ^ m) * encHorner B (posOf lD).reverse) =
      ∑ d : Fin N, cnTot d * B ^ d.val := by
    rw [hnA, hnB, hnC, hnD, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by dsimp [cnTot]; ring
  dsimp only at hnat
  rw [hpos_eq, hneg_eq] at hnat
  intro k hk
  have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero (fun h => hk (by rw [← ZMod.natCast_zmod_val k, h]; simp))
  have hkm : k.val < m := k.val_lt
  let dk : Fin N := ⟨m - 1 + k.val, by dsimp [N]; omega⟩
  have hdigit_eq : cpTot dk = cnTot dk := by
    rw [← base_digit_extract hB_pos cpTot hcp_lt dk,
        ← base_digit_extract hB_pos cnTot hcn_lt dk]
    dsimp [dk]
    rw [← nat_div_mod_extract hk1 hkm, ← nat_div_mod_extract hk1 hkm, hnat]
  simp only [Finset.sum_add_distrib, ← hkA k hk, ← hkB k hk, ← hkC k hk, ← hkD k hk]
  have hZ : (cpTot dk : ℤ) = (cnTot dk : ℤ) := by exact_mod_cast hdigit_eq
  dsimp [cpTot, cnTot, dk] at hZ
  push_cast at hZ
  linarith

set_option maxRecDepth 4096 in
private lemma szollosi_161_nat_eq :
    let B := 2048
    let m := 161
    let posOf (l : List ℤ) : List ℕ := l.map (fun x => if x = 1 then 1 else 0)
    let negOf (l : List ℤ) : List ℕ := l.map (fun x => if x = -1 then 1 else 0)
    let posPair (l : List ℤ) : ℕ :=
      encHorner B (posOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse +
      encHorner B (negOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse
    let negPair (l : List ℤ) : ℕ :=
      encHorner B (posOf l) * (1 + B ^ m) * encHorner B (negOf l).reverse +
      encHorner B (negOf l) * (1 + B ^ m) * encHorner B (posOf l).reverse
    ((posPair szAList + posPair szBList + posPair szCList + posPair szDList) / B ^ m) % B ^ (m - 1) =
    ((negPair szAList + negPair szBList + negPair szCList + negPair szDList) / B ^ m) % B ^ (m - 1) := by
  rfl

theorem sporadic_2572 : ∃ M, Hadamard.IsHadamard' (n := 4 * 643) M := by
  have hlenA : szAList.length = 161 := rfl
  have hlenB : szBList.length = 161 := rfl
  have hlenC : szCList.length = 161 := rfl
  have hlenD : szDList.length = 161 := rfl
  have hA_pm_b : szAList.all (fun x => decide (x = 0 ∨ x = 1 ∨ x = -1)) = true := by decide
  have hB_pm_b : szBList.all (fun x => decide (x = 0 ∨ x = 1 ∨ x = -1)) = true := by decide
  have hC_pm_b : szCList.all (fun x => decide (x = 0 ∨ x = 1 ∨ x = -1)) = true := by decide
  have hD_pm_b : szDList.all (fun x => decide (x = 0 ∨ x = 1 ∨ x = -1)) = true := by decide
  have hpmA : ∀ x ∈ szAList, x = 0 ∨ x = 1 ∨ x = -1 :=
    fun x hx => of_decide_eq_true (List.all_eq_true.mp hA_pm_b x hx)
  have hpmB : ∀ x ∈ szBList, x = 0 ∨ x = 1 ∨ x = -1 :=
    fun x hx => of_decide_eq_true (List.all_eq_true.mp hB_pm_b x hx)
  have hpmC : ∀ x ∈ szCList, x = 0 ∨ x = 1 ∨ x = -1 :=
    fun x hx => of_decide_eq_true (List.all_eq_true.mp hC_pm_b x hx)
  have hpmD : ∀ x ∈ szDList, x = 0 ∨ x = 1 ∨ x = -1 :=
    fun x hx => of_decide_eq_true (List.all_eq_true.mp hD_pm_b x hx)
  have hA_nz : szAList.tail.all (fun x => decide (x = 1 ∨ x = -1)) = true := by decide
  have hB_nz : szBList.tail.all (fun x => decide (x = 1 ∨ x = -1)) = true := by decide
  have hC_pm : szCList.all (fun x => decide (x = 1 ∨ x = -1)) = true := by decide
  have hD_pm : szDList.all (fun x => decide (x = 1 ∨ x = -1)) = true := by decide
  have hA_sym : szAList.tail.reverse = szAList.tail := by decide
  have hB_sym : szBList.tail.reverse = szBList.tail := by decide
  let a : ZMod 161 → ℤ := fun x => szAList[x.val]'(by rw [hlenA]; exact x.val_lt)
  let b : ZMod 161 → ℤ := fun x => szBList[x.val]'(by rw [hlenB]; exact x.val_lt)
  let c : ZMod 161 → ℤ := fun x => szCList[x.val]'(by rw [hlenC]; exact x.val_lt)
  let d : ZMod 161 → ℤ := fun x => szDList[x.val]'(by rw [hlenD]; exact x.val_lt)
  have htail_sym : ∀ (l : List ℤ) (hl : l.length = 161),
      l.tail.reverse = l.tail →
      ∀ x : ZMod 161, l[(-x).val]'(by rw [hl]; exact (-x).val_lt) = l[x.val]'(by rw [hl]; exact x.val_lt) := by
    intro l hl hrev x
    by_cases hx : x = 0
    · subst hx; simp
    · have hnv : (-x).val = 161 - x.val := by simp [ZMod.neg_val, hx]
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by rw [← ZMod.natCast_zmod_val x, h]; simp))
      have hx_lt : x.val < 161 := x.val_lt
      have h1 : l[x.val]'(by omega) = l.tail[x.val - 1]'(by simp [hl]; omega) := by
        cases l with
        | nil => simp at hl
        | cons hd tl =>
          obtain ⟨k, hk⟩ : ∃ k, x.val = k + 1 := ⟨x.val - 1, by omega⟩
          simp [hk]
      have h2 : l[(-x).val]'(by omega) = l.tail[160 - x.val]'(by simp [hl]; omega) := by
        cases l with
        | nil => simp at hl
        | cons hd tl =>
          obtain ⟨k, hk⟩ : ∃ k, (-x).val = k + 1 := ⟨160 - x.val, by omega⟩
          simp [hk, show 160 - x.val = k by omega]
      have h3 : l.tail.reverse[160 - x.val]'(by simp [hl]; omega) =
          l.tail[x.val - 1]'(by simp [hl]; omega) := by
        have hidx : l.tail.length - 1 - (160 - x.val) = x.val - 1 := by simp [hl]; omega
        simp only [List.getElem_reverse, hidx]
      have h4 : l.tail.reverse[160 - x.val]'(by simp [hl]; omega) =
          l.tail[160 - x.val]'(by simp [hl]; omega) := by
        simp only [hrev]
      rw [h1, h2, ← h4, h3]
  have htail_pm : ∀ (l : List ℤ) (hl : l.length = 161),
      l.tail.all (fun v => decide (v = 1 ∨ v = -1)) = true →
      ∀ x : ZMod 161, x ≠ 0 →
        l[x.val]'(by rw [hl]; exact x.val_lt) = 1 ∨ l[x.val]'(by rw [hl]; exact x.val_lt) = -1 := by
    intro l hl hall x hx
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx (by rw [← ZMod.natCast_zmod_val x, h]; simp))
    have hx_lt : x.val < 161 := x.val_lt
    have hmem : l[x.val]'(by omega) ∈ l.tail := by
      cases l with
      | nil => simp at hl
      | cons hd tl =>
        obtain ⟨k, hk⟩ : ∃ k, x.val = k + 1 := ⟨x.val - 1, by omega⟩
        simp only [List.tail_cons, hk, List.getElem_cons_succ]
        exact List.getElem_mem ..
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  have hlist_pm : ∀ (l : List ℤ) (hl : l.length = 161),
      l.all (fun v => decide (v = 1 ∨ v = -1)) = true →
      ∀ x : ZMod 161,
        l[x.val]'(by rw [hl]; exact x.val_lt) = 1 ∨ l[x.val]'(by rw [hl]; exact x.val_lt) = -1 := by
    intro l hl hall x
    exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.getElem_mem ..))
  have hpaf := kronecker_paf_of_nat_eq (m := 161) (B := 2048) (by norm_num) (by norm_num)
    szAList szBList szCList szDList hlenA hlenB hlenC hlenD hpmA hpmB hpmC hpmD szollosi_161_nat_eq
  obtain ⟨ι, hfin, hdec, Zr, Zi, hcard_ι, hZ_diag, hZ_off, hZrJ, hJZr, hZiJ, hJZi,
      hZZr, hZZi, hZtZr, hZtZi⟩ :=
    dephased_core_of_szollosi (m := 161) (by norm_num) a b c d
      rfl rfl (htail_pm szAList hlenA hA_nz) (htail_pm szBList hlenB hB_nz)
      (htail_sym szAList hlenA hA_sym) (htail_sym szBList hlenB hB_sym)
      (hlist_pm szCList hlenC hC_pm) (hlist_pm szDList hlenD hD_pm) hpaf
  -- Reindex (Zr, Zi) from ι (card 321) to ZMod 321
  have hcard_321 : Fintype.card ι = Fintype.card (ZMod 321) := by rw [hcard_ι, ZMod.card]
  let e : ZMod 321 ≃ ι := (Fintype.equivOfCardEq hcard_321).symm
  let Zr' : Matrix (ZMod 321) (ZMod 321) ℤ := Zr.submatrix e e
  let Zi' : Matrix (ZMod 321) (ZMod 321) ℤ := Zi.submatrix e e
  have hsub_J : Jmat2 (ZMod 321) = (Jmat2 ι).submatrix e e := rfl
  have hsub_1 : (1 : Matrix (ZMod 321) (ZMod 321) ℤ) = (1 : Matrix ι ι ℤ).submatrix e e := by
    ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  have hprime641 : Nat.Prime 641 := by norm_num
  obtain ⟨α, β, hα_sym, hβ_sym, hα_pm, hβ0, hβ_pm, hpaf641⟩ :=
    yamada_alpha_beta hprime641 (by norm_num)
  exact complex_yamada_kiyasu (q := 641) (n := 321) (by norm_num)
    α β hα_sym hβ_sym hα_pm hβ0 hβ_pm hpaf641 Zr' Zi'
    (fun i => hZ_diag (e i))
    (fun i j hij => hZ_off (e i) (e j) (fun h => hij (e.injective h)))
    (by rw [hsub_J, Matrix.submatrix_mul_equiv, hZrJ]; rfl)
    (by rw [hsub_J, Matrix.submatrix_mul_equiv, hJZr]; rfl)
    (by rw [hsub_J, Matrix.submatrix_mul_equiv, hZiJ]; rfl)
    (by rw [hsub_J, Matrix.submatrix_mul_equiv, hJZi]; rfl)
    (by
      rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      change (Zr * Zrᵀ + Zi * Ziᵀ).submatrix e e = _
      rw [hZZr, hsub_1, hsub_J]; rfl)
    (by
      rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hZZi])
    (by
      rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      change (Zrᵀ * Zr + Ziᵀ * Zi).submatrix e e = _
      rw [hZtZr, hsub_1, hsub_J]; rfl)
    (by
      rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hZtZi])

end Sporadic2572
end

/-- The remaining orders with k is prime. -/
def H1 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 23 → k ≠ 29 → ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    IsPrimePow k → k % 4 = 1 →
    (¬ ∃ a r : ℕ, IsPrimePow r ∧ (r % 4 = 3 ∨ (r % 4 = 1 ∧ 1 ≤ a)) ∧ k - 1 = 2 ^ a * (r + 1)) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    Nat.Prime k → ∃ M, Hadamard.IsHadamard' (n := 4 * k) M

/-- The remaining orders with k is a proper prime power. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → k ≠ 23 → k ≠ 29 → ¬ IsPrimePow (4 * k - 1) → ¬ IsPrimePow (2 * k - 1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q + 2) ∧ q % 4 = 1 ∧ 4 * k = (q + 1) ^ 2) →
    IsPrimePow k → k % 4 = 1 →
    (¬ ∃ a r : ℕ, IsPrimePow r ∧ (r % 4 = 3 ∨ (r % 4 = 1 ∧ 1 ≤ a)) ∧ k - 1 = 2 ^ a * (r + 1)) →
    (¬ ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1) →
    (¬ ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)) → k ≠ 643 →
    ¬ Nat.Prime k → ∃ M, Hadamard.IsHadamard' (n := 4 * k) M

private theorem tower_order (q : ℕ) (hq : IsPrimePow q) (hq3 : q % 4 = 3) (t : ℕ) :
    ∃ M, Hadamard.IsHadamard' (n := q ^ t * (q + 1)) M := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2div : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hF : ringChar (GaloisField p k) ≠ 2 := by rw [ringChar.eq _ p]; exact hp2
  have hcard : Fintype.card (GaloisField p k) = p ^ k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  exact OMA.Proof_Hadamard_SpenceTower.spence_tower_field hF hcard hq3 t

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1.H1 := by
  intro h1 h2 k hk h23 h29 h4 h2' htwin hpp hk1 hmiy
  by_cases ht : ∃ q t : ℕ, IsPrimePow q ∧ q % 4 = 3 ∧ 4 * k = q ^ t * (q + 1)
  · obtain ⟨q, t, hq, hq3, he⟩ := ht
    rw [he]; exact tower_order q hq hq3 t
  by_cases hs : ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧
      (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) ∧ k = q ^ 2 + q + 1
  · obtain ⟨q, hq, hqo, hc, rfl⟩ := hs
    exact SpenceH1.family_H1 q hq hqo hc
  by_cases hw : ∃ m : ℕ, ¬ 8 ∣ m ∧ 4 * k = 2 * (5 * 9 ^ m + 1)
  · obtain ⟨m, hm, he⟩ := hw
    rw [he]; exact SeberryWhitemanH2_1.family_H2_1 m hm
  by_cases h643 : k = 643
  · subst h643; exact Sporadic2572.sporadic_2572
  by_cases hp : Nat.Prime k
  · exact h1 k hk h23 h29 h4 h2' htwin hpp hk1 hmiy ht hs hw h643 hp
  · exact h2 k hk h23 h29 h4 h2' htwin hpp hk1 hmiy ht hs hw h643 hp

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1_H1_R1
