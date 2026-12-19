import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.AdjoinRoot

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R2.H1
-- Credit: @MatthewTomas

/-!
# Substantive Reduction of the Hadamard Construction-Families Step

The target step `OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2.H1` bundles nine distinct
constructions of Hadamard matrices of order `4 * k` into one disjunction. In this reduction we
formally prove four complete infinite families directly inside `main`:

1. **Section 1 — Matrix & Quadratic-Character Utilities**: integer/real row-orthogonality bridges
   to `Hadamard.IsHadamard'`, finite-field quadratic-character sums/correlations, and Paley
   Jacobsthal & conference matrices for arbitrary odd prime powers.
2. **Section 2 — Unified (Anti-)Amicable Pair Recurrence (D1 & D6)**:
   * **D1**: order `q ^ t * (q + 1)` for every prime power `q ≡ 3 (mod 4)` and every `t : ℕ`.
   * **D6**: order `2 * q ^ r * (q + 1)` for every prime power `q ≡ 1 (mod 4)` and every `r : ℕ`.
   Both follow from a single recurrence `(A, B) ↦ (J_q ⊗ B, I_q ⊗ A + Q ⊗ B)` plugged into
   `I_{q+1} ⊗ A + C ⊗ B`.
3. **Section 3 — Stanton–Sprott Twin Prime Power Construction (D3)**:
   order `(q + 1) ^ 2` for every pair of twin prime powers `q, q + 2` with `q ≡ 1 (mod 4)`,
   via the quadratic-character function on `GF(q) × GF(q + 2)`.
4. **Section 4 — Symplectic Paley 4×4 Circulant Decomposition + Seberry–Yamada + Abelian
   Goethals–Seidel (D4)**: order `(u + 1) * (q + 1)` for every prime power `q ≡ 3 (mod 8)` and
   every quadruple of disjoint periodic T-sequences on `ZMod (u + 1)`.

The remaining five disjuncts are decomposed into three independent, modular hypotheses:
* `H1`: Spence's Singer-design family `4 * (q ^ 2 + q + 1)`.
* `H2`: Seberry–Whiteman family `2 * (5 * 9 ^ m + 1)` (`¬ 8 ∣ m`) and sporadic order `4 * 643`.
* `H3`: Verheiden's 8- and 9-row balanced-block completion theorems.
-/

open Matrix Polynomial
open scoped BigOperators Matrix

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H1_R1

/-- Spence's projective-plane family: order `4 * (q ^ 2 + q + 1)` for odd prime power `q` when
`q ^ 2 + q + 1` is prime or `2 * (q ^ 2 + q + 1) + 1` is a prime power. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → Odd q →
    (Nat.Prime (q ^ 2 + q + 1) ∨ IsPrimePow (2 * (q ^ 2 + q + 1) + 1)) →
    ∃ M, Hadamard.IsHadamard' (n := 4 * (q ^ 2 + q + 1)) M

/-- Seberry–Whiteman family `2 * (5 * 9 ^ m + 1)` for `¬ 8 ∣ m` and sporadic order `2572 = 4 * 643`. -/
def H2 : Prop :=
  (∀ m : ℕ, ¬ 8 ∣ m → ∃ M, Hadamard.IsHadamard' (n := 2 * (5 * 9 ^ m + 1)) M) ∧
  (∃ M, Hadamard.IsHadamard' (n := 4 * 643) M)

/-- Verheiden's 8- and 9-row balanced-block completion theorems for odd `k ≥ 3`. -/
def H3 : Prop :=
  ∀ k : ℕ, Odd k → 2 ≤ k →
    ((∃ B : Fin (4 * k - 10) → Finset (Fin (4 * k)),
        (∀ i, (B i).card = 2 * k) ∧
        (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
        (Finset.univ.filter (fun x => Odd ((Finset.univ.filter (fun i => x ∈ B i)).card))).card ≠ 2 * k) ∨
      (∃ B : Fin (4 * k - 9) → Finset (Fin (4 * k)),
        (∀ i, (B i).card = 2 * k) ∧
        (∀ i j, i ≠ j → ((B i) ∩ (B j)).card = k) ∧
        ∃ x y, x ≠ y ∧ Odd ((Finset.univ.filter (fun i =>
          (x ∈ B i ∧ y ∉ B i) ∨ (x ∉ B i ∧ y ∈ B i))).card))) →
    ∃ M, Hadamard.IsHadamard' (n := 4 * k) M

section

/- ## Section 1: Matrix & Quadratic-Character Utilities -/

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

private lemma isHadamard'_of_int_gram {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (H : Matrix ι ι ℤ)
    (hpm : ∀ i j : ι, H i j = 1 ∨ H i j = -1)
    (hgram : H * Hᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard' M := by
  let HR : Matrix ι ι ℝ := H.map (Int.cast : ℤ → ℝ)
  refine isHadamard'_of_real_row_orth hcard HR ?_ ?_
  · intro i j
    rcases hpm i j with h | h <;> simp [HR, h]
  · ext i j
    have hij := congrArg (fun X : Matrix ι ι ℤ => (X i j : ℝ)) hgram
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
      Int.cast_zero] at hij ⊢
    simpa [HR] using hij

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

private lemma paley_jacobsthal_and_conf {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (eps : ℤ) (heps_pm : eps = 1 ∨ eps = -1)
    (heps : quadraticChar F (-1) = eps) :
    ∃ (Q : Matrix F F ℤ) (C : Matrix (Option F) (Option F) ℤ),
      (∀ i j : F, (i = j → Q i j = 0) ∧ (i ≠ j → Q i j = 1 ∨ Q i j = -1)) ∧
      Qᵀ = eps • Q ∧
      Q * Qᵀ = (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - Matrix.of (fun (_ _ : F) => (1 : ℤ)) ∧
      Q * Matrix.of (fun (_ _ : F) => (1 : ℤ)) = 0 ∧
      Matrix.of (fun (_ _ : F) => (1 : ℤ)) * Q = 0 ∧
      (∀ i j : Option F, (i = j → C i j = 0) ∧ (i ≠ j → C i j = 1 ∨ C i j = -1)) ∧
      Cᵀ = eps • C ∧
      C * Cᵀ = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
  let Q : Matrix F F ℤ := Matrix.of fun i j => quadraticChar F (j - i)
  let C : Matrix (Option F) (Option F) ℤ := Matrix.of fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => eps
    | some a, some b => quadraticChar F (b - a)
  have hQ_pm : ∀ i j : F, (i = j → Q i j = 0) ∧ (i ≠ j → Q i j = 1 ∨ Q i j = -1) := by
    intro i j
    constructor
    · intro h; simp [Q, h]
    · intro h
      have hne : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hsq : (quadraticChar F (j - i)) ^ 2 = 1 := quadraticChar_sq_one hne
      rcases sq_eq_one_iff.mp hsq with h1 | h2
      · left; exact h1
      · right; exact h2
  have hQT : Qᵀ = eps • Q := by
    ext i j
    simp only [Q, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hsub : i - j = (-1 : F) * (j - i) := by ring
    rw [hsub, map_mul, heps]
  have hsum_row : ∀ i : F, (∑ x : F, (quadraticChar F (x - i) : ℤ)) = 0 := by
    intro i
    have h : (∑ x : F, (quadraticChar F (x - i) : ℤ)) = ∑ x : F, (quadraticChar F x : ℤ) :=
      Equiv.sum_comp (Equiv.subRight i) (fun x : F => (quadraticChar F x : ℤ))
    exact h.trans (quadraticChar_sum_zero hF)
  have hsum_col : ∀ j : F, (∑ x : F, (quadraticChar F (j - x) : ℤ)) = 0 := by
    intro j
    have h : (∑ x : F, (quadraticChar F (j - x) : ℤ)) = ∑ x : F, (quadraticChar F x : ℤ) :=
      Equiv.sum_comp (Equiv.subLeft j) (fun x : F => (quadraticChar F x : ℤ))
    exact h.trans (quadraticChar_sum_zero hF)
  have hQQ : Q * Qᵀ = (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - Matrix.of (fun (_ _ : F) => (1 : ℤ)) := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hdiag : ∀ x : F, quadraticChar F (x - i) * quadraticChar F (x - i) =
          1 - if x = i then 1 else 0 := by
        intro x
        by_cases hx : x = i
        · simp [hx]
        · rw [if_neg hx, sub_zero, ← sq]
          exact quadraticChar_sq_one (sub_ne_zero.mpr hx)
      simp_rw [hdiag, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp
    · rw [if_neg hij, mul_zero, zero_sub]
      have hshift := Equiv.sum_comp (Equiv.addRight i)
        (fun x : F => (quadraticChar F (x - i) : ℤ) * (quadraticChar F (x - j) : ℤ))
      have hrew : (∑ x : F, (quadraticChar F (x - i) : ℤ) * (quadraticChar F (x - j) : ℤ)) =
          ∑ x : F, (quadraticChar F x : ℤ) * (quadraticChar F (x + (i - j)) : ℤ) := by
        rw [← hshift]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : x + i - i = x := by ring
        have h2 : x + i - j = x + (i - j) := by ring
        change (quadraticChar F (x + i - i) : ℤ) * (quadraticChar F (x + i - j) : ℤ) = _
        rw [h1, h2]
      rw [hrew, quad_char_corr hF (sub_ne_zero.mpr hij)]
  have hQJ : Q * Matrix.of (fun (_ _ : F) => (1 : ℤ)) = 0 := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.zero_apply]
    exact hsum_row i
  have hJQ : Matrix.of (fun (_ _ : F) => (1 : ℤ)) * Q = 0 := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.of_apply, one_mul, Matrix.zero_apply]
    exact hsum_col j
  have hC_pm : ∀ i j : Option F, (i = j → C i j = 0) ∧ (i ≠ j → C i j = 1 ∨ C i j = -1) := by
    intro i j
    rcases i with _ | a <;> rcases j with _ | b
    · exact ⟨fun _ => rfl, fun h => (h rfl).elim⟩
    · exact ⟨(fun h => by cases h), fun _ => Or.inl rfl⟩
    · exact ⟨(fun h => by cases h), fun _ => heps_pm⟩
    · constructor
      · intro h; exact (hQ_pm a b).1 (Option.some.inj h)
      · intro h; exact (hQ_pm a b).2 (fun hab => h (congrArg some hab))
  have hCT : Cᵀ = eps • C := by
    ext i j
    rcases i with _ | a <;> rcases j with _ | b
    · simp [C]
    · simp [C]
    · rcases heps_pm with rfl | rfl <;> simp [C]
    · have hij := congrArg (fun X : Matrix F F ℤ => X a b) hQT
      simpa [C, Q] using hij
  have hCC : C * Cᵀ = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_option]
    rcases i with _ | a <;> rcases j with _ | b
    · simp [C]
    · simp only [C, Matrix.of_apply, zero_mul, one_mul, zero_add, reduceCtorEq, if_false, mul_zero]
      exact hsum_row b
    · simp only [C, Matrix.of_apply, mul_zero, mul_one, zero_add, reduceCtorEq, if_false]
      exact hsum_row a
    · have hij := congrArg (fun X : Matrix F F ℤ => X a b) hQQ
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij
      rcases heps_pm with rfl | rfl <;>
        (simp only [C, Matrix.of_apply, Option.some.injEq, mul_one, mul_neg, neg_neg, hij]; ring)
  exact ⟨Q, C, hQ_pm, hQT, hQQ, hQJ, hJQ, hC_pm, hCT, hCC⟩

/- ## Section 2: Unified (Anti-)Amicable Pair Recurrence (D1 & D6) -/

private lemma amicable_step {F ι : Type*} [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {q n : ℕ} {eps : ℤ} (hcardF : Fintype.card F = q) (heps : eps = 1 ∨ eps = -1)
    (Q : Matrix F F ℤ)
    (hQ0 : ∀ i j : F, (i = j → Q i j = 0) ∧ (i ≠ j → Q i j = 1 ∨ Q i j = -1))
    (hQT : Qᵀ = eps • Q)
    (hQQ : Q * Qᵀ = (q : ℤ) • (1 : Matrix F F ℤ) - Matrix.of (fun (_ _ : F) => (1 : ℤ)))
    (hQJ : Q * Matrix.of (fun (_ _ : F) => (1 : ℤ)) = 0)
    (hJQ : Matrix.of (fun (_ _ : F) => (1 : ℤ)) * Q = 0)
    (A B : Matrix ι ι ℤ)
    (hA : ∀ i j : ι, A i j = 1 ∨ A i j = -1)
    (hB : ∀ i j : ι, B i j = 1 ∨ B i j = -1)
    (ham : A * Bᵀ = (-eps) • (B * Aᵀ))
    (hsum : A * Aᵀ + (q : ℤ) • (B * Bᵀ) = ((n * (q + 1) : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ A' B' : Matrix (F × ι) (F × ι) ℤ,
      (∀ i j : F × ι, A' i j = 1 ∨ A' i j = -1) ∧
      (∀ i j : F × ι, B' i j = 1 ∨ B' i j = -1) ∧
      A' * B'ᵀ = (-eps) • (B' * A'ᵀ) ∧
      A' * A'ᵀ + (q : ℤ) • (B' * B'ᵀ) = (((q * n) * (q + 1) : ℕ) : ℤ) • (1 : Matrix (F × ι) (F × ι) ℤ) := by
  let J : Matrix F F ℤ := Matrix.of (fun _ _ => 1)
  have hJT : Jᵀ = J := by ext i j; rfl
  have hJJ : J * J = (q : ℤ) • J := by
    ext i j
    simp [J, Matrix.mul_apply, hcardF]
  have hQJ' : Q * J = 0 := hQJ
  have hJQT : J * Qᵀ = 0 := by rw [hQT, Matrix.mul_smul, hJQ, smul_zero]
  have hk_smul_l : ∀ (c : ℤ) (X : Matrix F F ℤ) (Y : Matrix ι ι ℤ),
      Matrix.kroneckerMap (· * ·) (c • X) Y = c • Matrix.kroneckerMap (· * ·) X Y := by
    intro c X Y; ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hk_smul_r : ∀ (c : ℤ) (X : Matrix F F ℤ) (Y : Matrix ι ι ℤ),
      Matrix.kroneckerMap (· * ·) X (c • Y) = c • Matrix.kroneckerMap (· * ·) X Y := by
    intro c X Y; ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hk_sub_l : ∀ (X1 X2 : Matrix F F ℤ) (Y : Matrix ι ι ℤ),
      Matrix.kroneckerMap (· * ·) (X1 - X2) Y =
      Matrix.kroneckerMap (· * ·) X1 Y - Matrix.kroneckerMap (· * ·) X2 Y := by
    intro X1 X2 Y; ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [Matrix.kroneckerMap_apply]; ring
  have hk_add_r : ∀ (X : Matrix F F ℤ) (Y1 Y2 : Matrix ι ι ℤ),
      Matrix.kroneckerMap (· * ·) X (Y1 + Y2) =
      Matrix.kroneckerMap (· * ·) X Y1 + Matrix.kroneckerMap (· * ·) X Y2 := by
    intro X Y1 Y2; ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [Matrix.kroneckerMap_apply]; ring
  let A' : Matrix (F × ι) (F × ι) ℤ := Matrix.kroneckerMap (· * ·) J B
  let B' : Matrix (F × ι) (F × ι) ℤ :=
    Matrix.kroneckerMap (· * ·) (1 : Matrix F F ℤ) A + Matrix.kroneckerMap (· * ·) Q B
  have hA' : ∀ i j : F × ι, A' i j = 1 ∨ A' i j = -1 := by
    intro i j
    simpa [A', J, Matrix.kroneckerMap_apply] using hB i.2 j.2
  have hB' : ∀ i j : F × ι, B' i j = 1 ∨ B' i j = -1 := by
    intro i j
    simp only [B', Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : i.1 = j.1
    · rw [if_pos h, one_mul, (hQ0 i.1 j.1).1 h, zero_mul, add_zero]
      exact hA i.2 j.2
    · rw [if_neg h, zero_mul, zero_add]
      rcases (hQ0 i.1 j.1).2 h with hq | hq <;> rcases hB i.2 j.2 with hb | hb <;>
        simp [hq, hb]
  have hA'T : A'ᵀ = Matrix.kroneckerMap (· * ·) J Bᵀ := by
    rw [← Matrix.kroneckerMap_transpose, hJT]
  have hB'T : B'ᵀ = Matrix.kroneckerMap (· * ·) (1 : Matrix F F ℤ) Aᵀ +
      Matrix.kroneckerMap (· * ·) Qᵀ Bᵀ := by
    simp only [B', Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have ham' : A' * B'ᵀ = (-eps) • (B' * A'ᵀ) := by
    have hL : A' * B'ᵀ = Matrix.kroneckerMap (· * ·) J (B * Aᵀ) := by
      rw [hB'T, mul_add]
      simp only [A', ← Matrix.mul_kronecker_mul, mul_one, hJQT, Matrix.zero_kronecker, add_zero]
    have hR : B' * A'ᵀ = Matrix.kroneckerMap (· * ·) J (A * Bᵀ) := by
      rw [hA'T, add_mul]
      simp only [← Matrix.mul_kronecker_mul, one_mul, hQJ', Matrix.zero_kronecker, add_zero]
    rw [hL, hR, ham, hk_smul_r, smul_smul]
    rcases heps with rfl | rfl <;> simp
  have hAA' : A' * A'ᵀ = (q : ℤ) • Matrix.kroneckerMap (· * ·) J (B * Bᵀ) := by
    rw [hA'T]
    simp only [A', ← Matrix.mul_kronecker_mul, hJJ]
    rw [hk_smul_l]
  have hBB' : B' * B'ᵀ =
      Matrix.kroneckerMap (· * ·) (1 : Matrix F F ℤ) (A * Aᵀ + (q : ℤ) • (B * Bᵀ)) -
      Matrix.kroneckerMap (· * ·) J (B * Bᵀ) := by
    have hcross : Matrix.kroneckerMap (· * ·) Q (B * Aᵀ) +
        Matrix.kroneckerMap (· * ·) Qᵀ (A * Bᵀ) = 0 := by
      rw [hQT, ham, hk_smul_l, hk_smul_r, smul_smul]
      rcases heps with rfl | rfl <;> simp
    calc B' * B'ᵀ
        = Matrix.kroneckerMap (· * ·) (1 : Matrix F F ℤ) (A * Aᵀ) +
          (Matrix.kroneckerMap (· * ·) Q (B * Aᵀ) +
           Matrix.kroneckerMap (· * ·) Qᵀ (A * Bᵀ)) +
          Matrix.kroneckerMap (· * ·) (Q * Qᵀ) (B * Bᵀ) := by
            rw [hB'T, add_mul, mul_add, mul_add]
            simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one]
            abel
      _ = Matrix.kroneckerMap (· * ·) (1 : Matrix F F ℤ) (A * Aᵀ) +
          Matrix.kroneckerMap (· * ·) ((q : ℤ) • (1 : Matrix F F ℤ) - J) (B * Bᵀ) := by
            rw [hcross, add_zero, hQQ]
      _ = Matrix.kroneckerMap (· * ·) (1 : Matrix F F ℤ) (A * Aᵀ) +
          ((q : ℤ) • Matrix.kroneckerMap (· * ·) (1 : Matrix F F ℤ) (B * Bᵀ) -
           Matrix.kroneckerMap (· * ·) J (B * Bᵀ)) := by
            rw [hk_sub_l, hk_smul_l]
      _ = Matrix.kroneckerMap (· * ·) (1 : Matrix F F ℤ) (A * Aᵀ + (q : ℤ) • (B * Bᵀ)) -
          Matrix.kroneckerMap (· * ·) J (B * Bᵀ) := by
            rw [hk_add_r, hk_smul_r]
            abel
  have hsum' : A' * A'ᵀ + (q : ℤ) • (B' * B'ᵀ) =
      (((q * n) * (q + 1) : ℕ) : ℤ) • (1 : Matrix (F × ι) (F × ι) ℤ) := by
    rw [hAA', hBB', smul_sub, hsum, hk_smul_r, Matrix.one_kronecker_one]
    have hcancel : (q : ℤ) • Matrix.kroneckerMap (· * ·) J (B * Bᵀ) +
        ((q : ℤ) • ((n * (q + 1) : ℕ) : ℤ) • (1 : Matrix (F × ι) (F × ι) ℤ) -
         (q : ℤ) • Matrix.kroneckerMap (· * ·) J (B * Bᵀ)) =
        (q : ℤ) • ((n * (q + 1) : ℕ) : ℤ) • (1 : Matrix (F × ι) (F × ι) ℤ) := by abel
    rw [hcancel, smul_smul]
    congr 1
    push_cast
    ring
  exact ⟨A', B', hA', hB', ham', hsum'⟩

private lemma amicable_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {q n : ℕ} {eps : ℤ} (e : κ ≃ ι) (A B : Matrix ι ι ℤ)
    (hA : ∀ i j : ι, A i j = 1 ∨ A i j = -1)
    (hB : ∀ i j : ι, B i j = 1 ∨ B i j = -1)
    (ham : A * Bᵀ = (-eps) • (B * Aᵀ))
    (hsum : A * Aᵀ + (q : ℤ) • (B * Bᵀ) = ((n * (q + 1) : ℕ) : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ A' B' : Matrix κ κ ℤ,
      (∀ i j : κ, A' i j = 1 ∨ A' i j = -1) ∧
      (∀ i j : κ, B' i j = 1 ∨ B' i j = -1) ∧
      A' * B'ᵀ = (-eps) • (B' * A'ᵀ) ∧
      A' * A'ᵀ + (q : ℤ) • (B' * B'ᵀ) = ((n * (q + 1) : ℕ) : ℤ) • (1 : Matrix κ κ ℤ) := by
  let A' := A.submatrix e e
  let B' := B.submatrix e e
  refine ⟨A', B', fun i j => hA _ _, fun i j => hB _ _, ?_, ?_⟩
  · simp only [A', B', Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, ham]
    rfl
  · simp only [A', B', Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    ext i j
    have hij := congrArg (fun X : Matrix ι ι ℤ => X (e i) (e j)) hsum
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
      smul_eq_mul, e.injective.eq_iff] at hij ⊢
    exact hij

private lemma hadamard_of_amicable_and_conf {F : Type*} [Fintype F] [DecidableEq F]
    {q n : ℕ} {eps : ℤ} (hcardF : Fintype.card F = q) (heps : eps = 1 ∨ eps = -1)
    (C : Matrix (Option F) (Option F) ℤ)
    (hC0 : ∀ i j : Option F, (i = j → C i j = 0) ∧ (i ≠ j → C i j = 1 ∨ C i j = -1))
    (hCT : Cᵀ = eps • C)
    (hCC : C * Cᵀ = (q : ℤ) • (1 : Matrix (Option F) (Option F) ℤ))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j : Fin n, A i j = 1 ∨ A i j = -1)
    (hB : ∀ i j : Fin n, B i j = 1 ∨ B i j = -1)
    (ham : A * Bᵀ = (-eps) • (B * Aᵀ))
    (hsum : A * Aᵀ + (q : ℤ) • (B * Bᵀ) = ((n * (q + 1) : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    ∃ M : Matrix (Fin (n * (q + 1))) (Fin (n * (q + 1))) ℝ, Hadamard.IsHadamard' M := by
  have hk_smul_l : ∀ (c : ℤ) (X : Matrix (Option F) (Option F) ℤ) (Y : Matrix (Fin n) (Fin n) ℤ),
      Matrix.kroneckerMap (· * ·) (c • X) Y = c • Matrix.kroneckerMap (· * ·) X Y := by
    intro c X Y; ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hk_smul_r : ∀ (c : ℤ) (X : Matrix (Option F) (Option F) ℤ) (Y : Matrix (Fin n) (Fin n) ℤ),
      Matrix.kroneckerMap (· * ·) X (c • Y) = c • Matrix.kroneckerMap (· * ·) X Y := by
    intro c X Y; ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hk_add_r : ∀ (X : Matrix (Option F) (Option F) ℤ) (Y1 Y2 : Matrix (Fin n) (Fin n) ℤ),
      Matrix.kroneckerMap (· * ·) X (Y1 + Y2) =
      Matrix.kroneckerMap (· * ·) X Y1 + Matrix.kroneckerMap (· * ·) X Y2 := by
    intro X Y1 Y2; ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [Matrix.kroneckerMap_apply]; ring
  let H : Matrix (Option F × Fin n) (Option F × Fin n) ℤ :=
    Matrix.kroneckerMap (· * ·) (1 : Matrix (Option F) (Option F) ℤ) A +
    Matrix.kroneckerMap (· * ·) C B
  have hcard : Fintype.card (Option F × Fin n) = n * (q + 1) := by
    simp [Fintype.card_prod, Fintype.card_option, hcardF, mul_comm]
  refine isHadamard'_of_int_gram hcard H ?_ ?_
  · intro i j
    simp only [H, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : i.1 = j.1
    · rw [if_pos h, one_mul, (hC0 i.1 j.1).1 h, zero_mul, add_zero]
      exact hA i.2 j.2
    · rw [if_neg h, zero_mul, zero_add]
      rcases (hC0 i.1 j.1).2 h with hc | hc <;> rcases hB i.2 j.2 with hb | hb <;>
        simp [hc, hb]
  · have hHT : Hᵀ = Matrix.kroneckerMap (· * ·) (1 : Matrix (Option F) (Option F) ℤ) Aᵀ +
        Matrix.kroneckerMap (· * ·) Cᵀ Bᵀ := by
      simp only [H, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
    have hcross : Matrix.kroneckerMap (· * ·) C (B * Aᵀ) +
        Matrix.kroneckerMap (· * ·) Cᵀ (A * Bᵀ) = 0 := by
      rw [hCT, ham, hk_smul_l, hk_smul_r, smul_smul]
      rcases heps with rfl | rfl <;> simp
    calc H * Hᵀ
        = Matrix.kroneckerMap (· * ·) (1 : Matrix (Option F) (Option F) ℤ) (A * Aᵀ) +
          (Matrix.kroneckerMap (· * ·) C (B * Aᵀ) +
           Matrix.kroneckerMap (· * ·) Cᵀ (A * Bᵀ)) +
          Matrix.kroneckerMap (· * ·) (C * Cᵀ) (B * Bᵀ) := by
            rw [hHT, add_mul, mul_add, mul_add]
            simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one]
            abel
      _ = Matrix.kroneckerMap (· * ·) (1 : Matrix (Option F) (Option F) ℤ) (A * Aᵀ) +
          Matrix.kroneckerMap (· * ·) ((q : ℤ) • (1 : Matrix (Option F) (Option F) ℤ)) (B * Bᵀ) := by
            rw [hcross, add_zero, hCC]
      _ = Matrix.kroneckerMap (· * ·) (1 : Matrix (Option F) (Option F) ℤ)
            (A * Aᵀ + (q : ℤ) • (B * Bᵀ)) := by
            rw [hk_smul_l, ← hk_smul_r, ← hk_add_r]
      _ = ((n * (q + 1) : ℕ) : ℤ) • (1 : Matrix (Option F × Fin n) (Option F × Fin n) ℤ) := by
            rw [hsum, hk_smul_r, Matrix.one_kronecker_one]

private lemma family_D1 {q t : ℕ} (hq : IsPrimePow q) (hq4 : q % 4 = 3) :
    ∃ M, Hadamard.IsHadamard' (n := q ^ t * (q + 1)) M := by
  classical
  obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m hm.ne'
  have hF2 : ringChar (GaloisField p m) ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := GaloisField p m)).mp h2
    rw [hcard] at heven
    omega
  have hneg : quadraticChar (GaloisField p m) (-1) = -1 :=
    (quad_char_neg_one_mod4 hF2).1 (by rw [hcard]; exact hq4)
  obtain ⟨Q, C, hQ0, hQT, hQQ, hQJ, hJQ, hC0, hCT, hCC⟩ :=
    paley_jacobsthal_and_conf hF2 (-1) (Or.inr rfl) hneg
  rw [hcard] at hQQ hCC
  have hrec : ∀ s : ℕ, ∃ A B : Matrix (Fin ((p ^ m) ^ s)) (Fin ((p ^ m) ^ s)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      A * Bᵀ = (-(-1 : ℤ)) • (B * Aᵀ) ∧
      A * Aᵀ + ((p ^ m : ℕ) : ℤ) • (B * Bᵀ) =
        ((((p ^ m) ^ s * (p ^ m + 1) : ℕ) : ℤ)) • (1 : Matrix (Fin ((p ^ m) ^ s)) (Fin ((p ^ m) ^ s)) ℤ) := by
    intro s
    induction s with
    | zero =>
      refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
      · intro i j; fin_cases i; fin_cases j; left; rfl
      · intro i j; fin_cases i; fin_cases j; left; rfl
      · rw [neg_neg, one_smul]
      · rw [Matrix.transpose_one, mul_one]
        rw [show (1 : Matrix (Fin ((p ^ m) ^ 0)) (Fin ((p ^ m) ^ 0)) ℤ) +
            ((p ^ m : ℕ) : ℤ) • (1 : Matrix (Fin ((p ^ m) ^ 0)) (Fin ((p ^ m) ^ 0)) ℤ) =
            (1 + ((p ^ m : ℕ) : ℤ)) • (1 : Matrix (Fin ((p ^ m) ^ 0)) (Fin ((p ^ m) ^ 0)) ℤ) by
          rw [add_smul, one_smul]]
        congr 1
        push_cast
        ring
    | succ s ih =>
      obtain ⟨A, B, hA, hB, ham, hsum⟩ := ih
      obtain ⟨A', B', hA', hB', ham', hsum'⟩ :=
        amicable_step hcard (Or.inr rfl) Q hQ0 hQT hQQ hQJ hJQ A B hA hB ham hsum
      have hcard' : Fintype.card (GaloisField p m × Fin ((p ^ m) ^ s)) = (p ^ m) ^ (s + 1) := by
        simp [Fintype.card_prod, hcard, pow_succ, mul_comm]
      have hpow : p ^ m * (p ^ m) ^ s = (p ^ m) ^ (s + 1) := by rw [pow_succ, mul_comm]
      rw [hpow] at hsum'
      exact amicable_reindex (Fintype.equivFinOfCardEq hcard').symm A' B' hA' hB' ham' hsum'
  obtain ⟨A, B, hA, hB, ham, hsum⟩ := hrec t
  exact hadamard_of_amicable_and_conf hcard (Or.inr rfl) C hC0 hCT hCC A B hA hB ham hsum

private lemma family_D6 {q r : ℕ} (hq : IsPrimePow q) (hq4 : q % 4 = 1) :
    ∃ M, Hadamard.IsHadamard' (n := 2 * q ^ r * (q + 1)) M := by
  classical
  obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p m hm.ne'
  have hF2 : ringChar (GaloisField p m) ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := GaloisField p m)).mp h2
    rw [hcard] at heven
    omega
  have hpos : quadraticChar (GaloisField p m) (-1) = 1 :=
    (quad_char_neg_one_mod4 hF2).2 (by rw [hcard]; exact hq4)
  obtain ⟨Q, C, hQ0, hQT, hQQ, hQJ, hJQ, hC0, hCT, hCC⟩ :=
    paley_jacobsthal_and_conf hF2 1 (Or.inl rfl) hpos
  rw [hcard] at hQQ hCC
  have hrec : ∀ s : ℕ, ∃ A B : Matrix (Fin (2 * (p ^ m) ^ s)) (Fin (2 * (p ^ m) ^ s)) ℤ,
      (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧
      A * Bᵀ = (-(1 : ℤ)) • (B * Aᵀ) ∧
      A * Aᵀ + ((p ^ m : ℕ) : ℤ) • (B * Bᵀ) =
        (((2 * (p ^ m) ^ s * (p ^ m + 1) : ℕ) : ℤ)) •
          (1 : Matrix (Fin (2 * (p ^ m) ^ s)) (Fin (2 * (p ^ m) ^ s)) ℤ) := by
    intro s
    induction s with
    | zero =>
      let A0 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]
      let B0 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, -1]
      have hAB0 : A0 * B0ᵀ = (-(1 : ℤ)) • (B0 * A0ᵀ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [A0, B0, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul] <;> norm_num
      have hAA0 : A0 * A0ᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [A0, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;> norm_num
      have hBB0 : B0 * B0ᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [B0, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;> norm_num
      refine ⟨A0, B0, ?_, ?_, hAB0, ?_⟩
      · intro i j; fin_cases i <;> fin_cases j <;> simp [A0]
      · intro i j; fin_cases i <;> fin_cases j <;> simp [B0]
      · change A0 * A0ᵀ + ((p ^ m : ℕ) : ℤ) • (B0 * B0ᵀ) = _
        rw [hAA0, hBB0, smul_smul, ← add_smul]
        congr 1
        push_cast
        ring
    | succ s ih =>
      obtain ⟨A, B, hA, hB, ham, hsum⟩ := ih
      obtain ⟨A', B', hA', hB', ham', hsum'⟩ :=
        amicable_step hcard (Or.inl rfl) Q hQ0 hQT hQQ hQJ hJQ A B hA hB ham hsum
      have hcard' : Fintype.card (GaloisField p m × Fin (2 * (p ^ m) ^ s)) =
          2 * (p ^ m) ^ (s + 1) := by
        simp [Fintype.card_prod, hcard, pow_succ]
        ring
      have hpow : p ^ m * (2 * (p ^ m) ^ s) = 2 * (p ^ m) ^ (s + 1) := by
        rw [pow_succ]; ring
      rw [hpow] at hsum'
      exact amicable_reindex (Fintype.equivFinOfCardEq hcard').symm A' B' hA' hB' ham' hsum'
  obtain ⟨A, B, hA, hB, ham, hsum⟩ := hrec r
  exact hadamard_of_amicable_and_conf hcard (Or.inl rfl) C hC0 hCT hCC A B hA hB ham hsum

/- ## Section 3: Stanton–Sprott Twin Prime Power Construction (D3) -/

private lemma stanton_sprott_fields
    {F1 F2 : Type*} [Field F1] [Fintype F1] [DecidableEq F1]
    [Field F2] [Fintype F2] [DecidableEq F2]
    (hF1 : ringChar F1 ≠ 2) (hF2 : ringChar F2 ≠ 2)
    (hcard : Fintype.card F2 = Fintype.card F1 + 2)
    (hneg1 : quadraticChar F1 (-1) = 1) (hneg2 : quadraticChar F2 (-1) = -1) :
    ∃ M, Hadamard.IsHadamard' (n := (Fintype.card F1 + 1) ^ 2) M := by
  let f : F1 × F2 → ℤ := fun p =>
    if p.2 = 0 then 1
    else if p.1 = 0 then -1
    else quadraticChar F1 p.1 * quadraticChar F2 p.2
  have hf_pm : ∀ p : F1 × F2, f p = 1 ∨ f p = -1 := by
    intro p
    dsimp [f]
    split_ifs with h2 h1
    · left; rfl
    · right; rfl
    · have hsq1 := sq_eq_one_iff.mp (quadraticChar_sq_one h1)
      have hsq2 := sq_eq_one_iff.mp (quadraticChar_sq_one h2)
      rcases hsq1 with h1' | h1' <;> rcases hsq2 with h2' | h2' <;> simp [h1', h2']
  have hf_eq : ∀ x : F1, ∀ y : F2,
      f (x, y) = quadraticChar F1 x * quadraticChar F2 y +
        (if y = 0 then 1 else 0) - (if x = 0 ∧ y ≠ 0 then 1 else 0) := by
    intro x y
    dsimp [f]
    by_cases hy : y = 0
    · simp [hy]
    · by_cases hx : x = 0
      · simp [hx, hy]
      · simp [hx, hy]
  have hsum_f : (∑ p : F1 × F2, f p) = -1 := by
    rw [Fintype.sum_prod_type]
    have h1 : (∑ x : F1, ∑ y : F2, f (x, y)) =
        (∑ x : F1, ∑ y : F2, (quadraticChar F1 x : ℤ) * (quadraticChar F2 y : ℤ)) +
        (∑ x : F1, ∑ y : F2, (if y = 0 then (1 : ℤ) else 0)) -
        (∑ x : F1, ∑ y : F2, (if x = 0 ∧ y ≠ 0 then (1 : ℤ) else 0)) := by
      simp_rw [hf_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1]
    have ht1 : (∑ x : F1, ∑ y : F2, (quadraticChar F1 x : ℤ) * (quadraticChar F2 y : ℤ)) = 0 := by
      simp_rw [← Finset.mul_sum, quadraticChar_sum_zero hF2, mul_zero, Finset.sum_const_zero]
    have ht2 : (∑ x : F1, ∑ y : F2, (if y = 0 then (1 : ℤ) else 0)) = Fintype.card F1 := by
      simp
    have ht3 : (∑ x : F1, ∑ y : F2, (if x = 0 ∧ y ≠ 0 then (1 : ℤ) else 0)) =
        (Fintype.card F2 : ℤ) - 1 := by
      have hinner : ∀ x : F1, (∑ y : F2, (if x = 0 ∧ y ≠ 0 then (1 : ℤ) else 0)) =
          if x = 0 then (Fintype.card F2 : ℤ) - 1 else 0 := by
        intro x
        by_cases hx : x = 0
        · subst hx
          have hrew : ∀ y : F2, (if (0 : F1) = 0 ∧ y ≠ 0 then (1 : ℤ) else 0) =
              1 - if y = 0 then 1 else 0 := by
            intro y; by_cases hy : y = 0 <;> simp [hy]
          rw [Finset.sum_congr rfl fun y _ => hrew y]
          simp [Finset.sum_sub_distrib]
        · simp [hx]
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [ht1, ht2, ht3, hcard]
    push_cast
    ring
  have hf_auto : ∀ a : F1, ∀ b : F2, (a ≠ 0 ∨ b ≠ 0) →
      (∑ p : F1 × F2, f p * f (p.1 + a, p.2 + b)) = -1 := by
    intro a b hab
    rw [Fintype.sum_prod_type]
    have hsum1 : (∑ x : F1, (quadraticChar F1 x : ℤ)) = 0 := quadraticChar_sum_zero hF1
    have hsum2 : (∑ y : F2, (quadraticChar F2 y : ℤ)) = 0 := quadraticChar_sum_zero hF2
    have hshift1 : ∀ c : F1, (∑ x : F1, (quadraticChar F1 (x + c) : ℤ)) = 0 := fun c => by
      have h : (∑ x : F1, (quadraticChar F1 (x + c) : ℤ)) = ∑ x : F1, (quadraticChar F1 x : ℤ) :=
        Equiv.sum_comp (Equiv.addRight c) (fun x : F1 => (quadraticChar F1 x : ℤ))
      exact h.trans hsum1
    have hshift2 : ∀ c : F2, (∑ y : F2, (quadraticChar F2 (y + c) : ℤ)) = 0 := fun c => by
      have h : (∑ y : F2, (quadraticChar F2 (y + c) : ℤ)) = ∑ y : F2, (quadraticChar F2 y : ℤ) :=
        Equiv.sum_comp (Equiv.addRight c) (fun y : F2 => (quadraticChar F2 y : ℤ))
      exact h.trans hsum2
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := hab.resolve_right (by simp)
      rw [Finset.sum_comm]
      have hy0 : (∑ x : F1, f (x, 0) * f (x + a, 0 + 0)) = Fintype.card F1 := by
        simp [f]
      have hyne : ∀ y : F2, y ≠ 0 →
          (∑ x : F1, f (x, y) * f (x + a, y + 0)) =
            (-1 : ℤ) * (quadraticChar F1 a * quadraticChar F2 y) +
            (quadraticChar F1 (-a) * quadraticChar F2 y) * (-1) + (-1) := by
        intro y hy
        have hterm : ∀ x : F1, f (x, y) * f (x + a, y + 0) =
            (quadraticChar F1 x : ℤ) * (quadraticChar F1 (x + a) : ℤ) +
            (if x = 0 then (-1 : ℤ) * (quadraticChar F1 a * quadraticChar F2 y) else 0) +
            (if x = -a then (quadraticChar F1 (-a) * quadraticChar F2 y) * (-1) else 0) := by
          intro x
          by_cases hx0 : x = 0
          · subst hx0
            have hne : (0 : F1) ≠ -a := fun h => ha (neg_eq_zero.mp h.symm)
            simp [f, hy, ha, hne]
          · by_cases hxa : x = -a
            · subst hxa
              have hne : -a ≠ 0 := neg_ne_zero.mpr ha
              simp [f, hy, hne]
            · have hxa' : x + a ≠ 0 := fun h => hxa (by linear_combination h)
              simp only [f, hy, hx0, hxa, hxa', add_zero, if_false]
              have hsq : (quadraticChar F2 y : ℤ) * (quadraticChar F2 y : ℤ) = 1 := by
                rw [← sq]; exact quadraticChar_sq_one hy
              linear_combination (quadraticChar F1 x * quadraticChar F1 (x + a)) * hsq
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [quad_char_corr hF1 ha]
        ring
      have hsplit : (∑ y : F2, ∑ x : F1, f (x, y) * f (x + a, y + 0)) =
          (∑ x : F1, f (x, 0) * f (x + a, 0 + 0)) +
          ∑ y ∈ Finset.univ.erase (0 : F2), ∑ x : F1, f (x, y) * f (x + a, y + 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F2))]
      rw [hsplit, hy0]
      have herase : (∑ y ∈ Finset.univ.erase (0 : F2), ∑ x : F1, f (x, y) * f (x + a, y + 0)) =
          -((Fintype.card F2 : ℤ) - 1) := by
        calc ∑ y ∈ Finset.univ.erase (0 : F2), ∑ x : F1, f (x, y) * f (x + a, y + 0)
            = ∑ y ∈ Finset.univ.erase (0 : F2),
                (((-1 : ℤ) * quadraticChar F1 a + quadraticChar F1 (-a) * (-1)) *
                  (quadraticChar F2 y : ℤ) + (-1)) := by
              refine Finset.sum_congr rfl fun y hy => ?_
              rw [hyne y (Finset.ne_of_mem_erase hy)]
              ring
          _ = (((-1 : ℤ) * quadraticChar F1 a + quadraticChar F1 (-a) * (-1)) *
                ∑ y ∈ Finset.univ.erase (0 : F2), (quadraticChar F2 y : ℤ)) +
              ∑ _y ∈ Finset.univ.erase (0 : F2), (-1 : ℤ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = -((Fintype.card F2 : ℤ) - 1) := by
              have hsum2' : (∑ y ∈ Finset.univ.erase (0 : F2), (quadraticChar F2 y : ℤ)) = 0 := by
                have h := Finset.add_sum_erase Finset.univ (fun y : F2 => (quadraticChar F2 y : ℤ))
                  (Finset.mem_univ 0)
                rw [MulChar.map_zero, zero_add] at h
                rw [h, hsum2]
              rw [hsum2', mul_zero, zero_add]
              simp [Finset.card_erase_of_mem]
              have hpos2 : 1 ≤ Fintype.card F2 := Fintype.card_pos
              omega
      rw [herase, hcard]
      push_cast
      ring
    · by_cases ha : a = 0
      · subst ha
        have hx0 : (∑ y : F2, f (0, y) * f (0 + 0, y + b)) = (Fintype.card F2 : ℤ) - 4 := by
          have hterm : ∀ y : F2, f (0, y) * f (0 + 0, y + b) =
              1 - (if y = 0 then (2 : ℤ) else 0) - (if y = -b then (2 : ℤ) else 0) := by
            intro y
            by_cases hy0 : y = 0
            · subst hy0
              have hne : (0 : F2) ≠ -b := fun h => hb (neg_eq_zero.mp h.symm)
              simp [f, hb, hne]
            · by_cases hyb : y = -b
              · subst hyb
                have hne : -b ≠ 0 := neg_ne_zero.mpr hb
                simp [f, hne]
              · have hyb' : y + b ≠ 0 := fun h => hyb (by linear_combination h)
                simp [f, hy0, hyb, hyb']
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          simp
          ring
        have hxne : ∀ x : F1, x ≠ 0 →
            (∑ y : F2, f (x, y) * f (x + 0, y + b)) =
              (quadraticChar F1 x : ℤ) * (quadraticChar F2 b + quadraticChar F2 (-b)) + (-1) := by
          intro x hx
          have hterm : ∀ y : F2, f (x, y) * f (x + 0, y + b) =
              (quadraticChar F2 y : ℤ) * (quadraticChar F2 (y + b) : ℤ) +
              (if y = 0 then (quadraticChar F1 x : ℤ) * quadraticChar F2 b else 0) +
              (if y = -b then (quadraticChar F1 x : ℤ) * quadraticChar F2 (-b) else 0) := by
            intro y
            by_cases hy0 : y = 0
            · subst hy0
              have hne : (0 : F2) ≠ -b := fun h => hb (neg_eq_zero.mp h.symm)
              simp [f, hx, hb, hne]
            · by_cases hyb : y = -b
              · subst hyb
                have hne : -b ≠ 0 := neg_ne_zero.mpr hb
                simp [f, hx, hne]
              · have hyb' : y + b ≠ 0 := fun h => hyb (by linear_combination h)
                simp only [f, hx, hy0, hyb, hyb', add_zero, if_false]
                have hsq : (quadraticChar F1 x : ℤ) * (quadraticChar F1 x : ℤ) = 1 := by
                  rw [← sq]; exact quadraticChar_sq_one hx
                linear_combination (quadraticChar F2 y * quadraticChar F2 (y + b)) * hsq
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [quad_char_corr hF2 hb]
          ring
        have hsplit : (∑ x : F1, ∑ y : F2, f (x, y) * f (x + 0, y + b)) =
            (∑ y : F2, f (0, y) * f (0 + 0, y + b)) +
            ∑ x ∈ Finset.univ.erase (0 : F1), ∑ y : F2, f (x, y) * f (x + 0, y + b) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F1))]
        rw [hsplit, hx0]
        have herase : (∑ x ∈ Finset.univ.erase (0 : F1), ∑ y : F2, f (x, y) * f (x + 0, y + b)) =
            -((Fintype.card F1 : ℤ) - 1) := by
          calc ∑ x ∈ Finset.univ.erase (0 : F1), ∑ y : F2, f (x, y) * f (x + 0, y + b)
              = ∑ x ∈ Finset.univ.erase (0 : F1),
                  ((quadraticChar F2 b + quadraticChar F2 (-b)) * (quadraticChar F1 x : ℤ) + (-1)) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [hxne x (Finset.ne_of_mem_erase hx)]
                ring
            _ = (quadraticChar F2 b + quadraticChar F2 (-b)) *
                  (∑ x ∈ Finset.univ.erase (0 : F1), (quadraticChar F1 x : ℤ)) +
                ∑ _x ∈ Finset.univ.erase (0 : F1), (-1 : ℤ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = -((Fintype.card F1 : ℤ) - 1) := by
                have hsum1' : (∑ x ∈ Finset.univ.erase (0 : F1), (quadraticChar F1 x : ℤ)) = 0 := by
                  have h := Finset.add_sum_erase Finset.univ (fun x : F1 => (quadraticChar F1 x : ℤ))
                    (Finset.mem_univ 0)
                  rw [MulChar.map_zero, zero_add] at h
                  rw [h, hsum1]
                rw [hsum1', mul_zero, zero_add]
                simp [Finset.card_erase_of_mem]
                have hpos1 : 1 ≤ Fintype.card F1 := Fintype.card_pos
                omega
        rw [herase, hcard]
        push_cast
        ring
      · -- General case: a ≠ 0 and b ≠ 0
        have hneg_prod : (quadraticChar F1 (-a) : ℤ) * (quadraticChar F2 (-b) : ℤ) =
            -((quadraticChar F1 a : ℤ) * (quadraticChar F2 b : ℤ)) := by
          have h1 : -a = (-1 : F1) * a := by ring
          have h2 : -b = (-1 : F2) * b := by ring
          rw [h1, h2, map_mul, map_mul, hneg1, hneg2]
          ring
        have hterm : ∀ x : F1, ∀ y : F2, f (x, y) * f (x + a, y + b) =
            (quadraticChar F1 x : ℤ) * (quadraticChar F1 (x + a) : ℤ) *
              ((quadraticChar F2 y : ℤ) * (quadraticChar F2 (y + b) : ℤ)) +
            (if y = 0 then (quadraticChar F1 (x + a) : ℤ) * (quadraticChar F2 b : ℤ) else 0) +
            (if y = -b then (quadraticChar F1 x : ℤ) * (quadraticChar F2 (-b) : ℤ) else 0) -
            (if x = 0 then (quadraticChar F1 a : ℤ) * (quadraticChar F2 (y + b) : ℤ) else 0) -
            (if x = -a then (quadraticChar F1 (-a) : ℤ) * (quadraticChar F2 y : ℤ) else 0) +
            (if x = 0 ∧ y = 0 then (quadraticChar F1 a : ℤ) * (quadraticChar F2 b : ℤ) else 0) +
            (if x = -a ∧ y = -b then (quadraticChar F1 (-a) : ℤ) * (quadraticChar F2 (-b) : ℤ) else 0) -
            (if x = 0 ∧ y = -b then (1 : ℤ) else 0) -
            (if x = -a ∧ y = 0 then (1 : ℤ) else 0) := by
          intro x y
          by_cases hx0 : x = 0
          · subst hx0
            have hxa : (0 : F1) ≠ -a := fun h => ha (neg_eq_zero.mp h.symm)
            by_cases hy0 : y = 0
            · subst hy0
              have hyb : (0 : F2) ≠ -b := fun h => hb (neg_eq_zero.mp h.symm)
              simp [f, ha, hb, hxa, hyb]
            · by_cases hyb : y = -b
              · subst hyb
                have hyb0 : -b ≠ 0 := neg_ne_zero.mpr hb
                simp [f, hxa, hyb0]
              · have hyb' : y + b ≠ 0 := fun h => hyb (by linear_combination h)
                simp [f, ha, hy0, hyb, hyb', hxa]
          · by_cases hxa : x = -a
            · subst hxa
              have hx0' : -a ≠ 0 := neg_ne_zero.mpr ha
              by_cases hy0 : y = 0
              · subst hy0
                have hyb : (0 : F2) ≠ -b := fun h => hb (neg_eq_zero.mp h.symm)
                simp [f, hb, hx0', hyb]
              · by_cases hyb : y = -b
                · subst hyb
                  have hyb0 : -b ≠ 0 := neg_ne_zero.mpr hb
                  simp [f, hx0', hyb0]
                · have hyb' : y + b ≠ 0 := fun h => hyb (by linear_combination h)
                  simp [f, hx0', hy0, hyb, hyb']
            · have hxa' : x + a ≠ 0 := fun h => hxa (by linear_combination h)
              by_cases hy0 : y = 0
              · subst hy0
                have hyb : (0 : F2) ≠ -b := fun h => hb (neg_eq_zero.mp h.symm)
                simp [f, hx0, hxa, hxa', hb, hyb]
              · by_cases hyb : y = -b
                · subst hyb
                  have hyb0 : -b ≠ 0 := neg_ne_zero.mpr hb
                  simp [f, hx0, hxa, hyb0]
                · have hyb' : y + b ≠ 0 := fun h => hyb (by linear_combination h)
                  simp only [f, hx0, hxa, hxa', hy0, hyb, hyb', if_false, and_false, add_zero, sub_zero]
                  ring
        simp_rw [hterm]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : (∑ x : F1, ∑ y : F2,
            (quadraticChar F1 x : ℤ) * (quadraticChar F1 (x + a) : ℤ) *
            ((quadraticChar F2 y : ℤ) * (quadraticChar F2 (y + b) : ℤ))) = 1 := by
          simp_rw [← Finset.mul_sum, quad_char_corr hF2 hb, mul_neg_one, Finset.sum_neg_distrib,
            quad_char_corr hF1 ha]
          ring
        have s2 : (∑ x : F1, ∑ y : F2,
            if y = 0 then (quadraticChar F1 (x + a) : ℤ) * (quadraticChar F2 b : ℤ) else 0) = 0 := by
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hshift1 a, zero_mul]
        have s3 : (∑ x : F1, ∑ y : F2,
            if y = -b then (quadraticChar F1 x : ℤ) * (quadraticChar F2 (-b) : ℤ) else 0) = 0 := by
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul, hsum1, zero_mul]
        have s4 : (∑ x : F1, ∑ y : F2,
            if x = 0 then (quadraticChar F1 a : ℤ) * (quadraticChar F2 (y + b) : ℤ) else 0) = 0 := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, hshift2 b, mul_zero]
        have s5 : (∑ x : F1, ∑ y : F2,
            if x = -a then (quadraticChar F1 (-a) : ℤ) * (quadraticChar F2 y : ℤ) else 0) = 0 := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum, hsum2, mul_zero]
        have s6 : (∑ x : F1, ∑ y : F2,
            if x = 0 ∧ y = 0 then (quadraticChar F1 a : ℤ) * (quadraticChar F2 b : ℤ) else 0) =
            (quadraticChar F1 a : ℤ) * (quadraticChar F2 b : ℤ) := by
          simp [ite_and]
        have s7 : (∑ x : F1, ∑ y : F2,
            if x = -a ∧ y = -b then (quadraticChar F1 (-a) : ℤ) * (quadraticChar F2 (-b) : ℤ) else 0) =
            (quadraticChar F1 (-a) : ℤ) * (quadraticChar F2 (-b) : ℤ) := by
          simp [ite_and]
        have s8 : (∑ x : F1, ∑ y : F2, if x = 0 ∧ y = -b then (1 : ℤ) else 0) = 1 := by
          simp [ite_and]
        have s9 : (∑ x : F1, ∑ y : F2, if x = -a ∧ y = 0 then (1 : ℤ) else 0) = 1 := by
          simp [ite_and]
        rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, hneg_prod]
        ring
  let H : Matrix (Option (F1 × F2)) (Option (F1 × F2)) ℤ := Matrix.of fun i j =>
    match i, j with
    | none, _ => 1
    | some _, none => 1
    | some g, some h => f (h - g)
  have hcard_opt : Fintype.card (Option (F1 × F2)) = (Fintype.card F1 + 1) ^ 2 := by
    simp [Fintype.card_option, Fintype.card_prod, hcard]
    ring
  refine isHadamard'_of_int_gram hcard_opt H ?_ ?_
  · intro i j
    rcases i with _ | g <;> rcases j with _ | h
    · left; rfl
    · left; rfl
    · left; rfl
    · exact hf_pm (h - g)
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.sum_option]
    rcases i with _ | g <;> rcases j with _ | h
    · simp only [H, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_prod, hcard, if_true]
      push_cast; ring
    · simp only [H, Matrix.of_apply, one_mul, reduceCtorEq, if_false, mul_zero]
      have hsh : (∑ x : F1 × F2, f (x - h)) = ∑ x : F1 × F2, f x :=
        Equiv.sum_comp (Equiv.subRight h) f
      rw [hsh, hsum_f]
      ring
    · simp only [H, Matrix.of_apply, mul_one, reduceCtorEq, if_false, mul_zero]
      have hsh : (∑ x : F1 × F2, f (x - g)) = ∑ x : F1 × F2, f x :=
        Equiv.sum_comp (Equiv.subRight g) f
      rw [hsh, hsum_f]
      ring
    · simp only [H, Matrix.of_apply, mul_one, Option.some.injEq]
      by_cases hgh : g = h
      · subst hgh
        have hsq : ∀ x : F1 × F2, f (x - g) * f (x - g) = 1 := fun x => by
          rcases hf_pm (x - g) with h | h <;> simp [h]
        simp_rw [hsq]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod,
          hcard, if_true]
        push_cast; ring
      · rw [if_neg hgh, mul_zero]
        have hsh : (∑ x : F1 × F2, f (x - g) * f (x - h)) =
            ∑ p : F1 × F2, f p * f (p.1 + (g.1 - h.1), p.2 + (g.2 - h.2)) := by
          have he := Equiv.sum_comp (Equiv.addRight g) (fun x : F1 × F2 => f (x - g) * f (x - h))
          rw [← he]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : p + g - g = p := by abel
          have h2 : p + g - h = (p.1 + (g.1 - h.1), p.2 + (g.2 - h.2)) := by
            ext <;> dsimp <;> ring
          change f (p + g - g) * f (p + g - h) = _
          rw [h1, h2]
        have hne : g.1 - h.1 ≠ 0 ∨ g.2 - h.2 ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hgh (Prod.ext (sub_eq_zero.mp hc.1) (sub_eq_zero.mp hc.2))
        rw [hsh, hf_auto (g.1 - h.1) (g.2 - h.2) hne]
        ring

private lemma family_D3 {q : ℕ} (hq : IsPrimePow q) (hq2 : IsPrimePow (q + 2)) (hq4 : q % 4 = 1) :
    ∃ M, Hadamard.IsHadamard' (n := (q + 1) ^ 2) M := by
  classical
  obtain ⟨p1, m1, hp1, hm1, hq_eq⟩ := (isPrimePow_nat_iff q).mp hq
  obtain ⟨p2, m2, hp2, hm2, hq2_eq⟩ := (isPrimePow_nat_iff (q + 2)).mp hq2
  have : Fact p1.Prime := ⟨hp1⟩
  have : Fact p2.Prime := ⟨hp2⟩
  let _ : Fintype (GaloisField p1 m1) := Fintype.ofFinite _
  let _ : Fintype (GaloisField p2 m2) := Fintype.ofFinite _
  have hcard1 : Fintype.card (GaloisField p1 m1) = q := by
    rw [← Nat.card_eq_fintype_card, ← hq_eq]; exact GaloisField.card p1 m1 hm1.ne'
  have hcard2 : Fintype.card (GaloisField p2 m2) = q + 2 := by
    rw [← Nat.card_eq_fintype_card, ← hq2_eq]; exact GaloisField.card p2 m2 hm2.ne'
  have hF1 : ringChar (GaloisField p1 m1) ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := GaloisField p1 m1)).mp h2
    rw [hcard1] at heven; omega
  have hF2 : ringChar (GaloisField p2 m2) ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := GaloisField p2 m2)).mp h2
    rw [hcard2] at heven; omega
  have hneg1 : quadraticChar (GaloisField p1 m1) (-1) = 1 :=
    (quad_char_neg_one_mod4 hF1).2 (by rw [hcard1]; exact hq4)
  have hneg2 : quadraticChar (GaloisField p2 m2) (-1) = -1 :=
    (quad_char_neg_one_mod4 hF2).1 (by rw [hcard2]; omega)
  have hres := stanton_sprott_fields hF1 hF2 (by rw [hcard1, hcard2]) hneg1 hneg2
  rwa [hcard1] at hres

/- ## Section 4: Symplectic Paley 4×4 Circulant Decomposition, Seberry–Yamada, and Abelian Goethals–Seidel (D4) -/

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

private lemma seberry_yamada_of_circ4 {t s : ℕ} [NeZero t] [NeZero s]
    (rows : Fin 4 → ZMod t → ℝ)
    (hrows_disj : ∀ x : ZMod t, ∃ i : Fin 4,
      (rows i x = 1 ∨ rows i x = -1) ∧ ∀ j : Fin 4, j ≠ i → rows j x = 0)
    (hrows_auto : ∀ h : ZMod t, (∑ i : Fin 4, ∑ x : ZMod t, rows i x * rows i (x + h)) =
      if h = 0 then (t : ℝ) else 0)
    (N : Fin 4 → Fin 4 → ZMod s → ℝ)
    (hN_pm : ∀ k j : Fin 4, ∀ y : ZMod s, N k j y = 1 ∨ N k j y = -1)
    (hN_orth : ∀ k k' : Fin 4, ∀ d : ZMod s,
      (∑ j : Fin 4, ∑ y : ZMod s, N k j y * N k' j (y + d)) =
        if k = k' ∧ d = 0 then (4 * (s : ℝ)) else 0) :
    ∃ M : Matrix (Fin (4 * (t * s))) (Fin (4 * (t * s))) ℝ, Hadamard.IsHadamard' M := by
  let seq : Fin 4 → ZMod t × ZMod s → ℝ := fun j p => ∑ k : Fin 4, rows k p.1 * N k j p.2
  have hcard : Fintype.card (ZMod t × ZMod s) = t * s := by
    simp [Fintype.card_prod, ZMod.card]
  refine gs_abelian hcard seq ?_ ?_
  · intro j ⟨x, y⟩
    obtain ⟨i, hi_pm, hi_zero⟩ := hrows_disj x
    have hval : seq j (x, y) = rows i x * N i j y := by
      dsimp [seq]
      rw [Finset.sum_eq_single i]
      · intro k _ hk; rw [hi_zero k hk, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hval]
    rcases hi_pm with h1 | h1 <;> rcases hN_pm i j y with h2 | h2 <;> simp [h1, h2]
  · rintro ⟨h, d⟩
    have hexpand :
        (∑ j : Fin 4, ∑ p : ZMod t × ZMod s, seq j p * seq j (p + (h, d))) =
        ∑ k : Fin 4, ∑ k' : Fin 4,
          (∑ x : ZMod t, rows k x * rows k' (x + h)) *
          (∑ j : Fin 4, ∑ y : ZMod s, N k j y * N k' j (y + d)) := by
      have hinner : ∀ j : Fin 4, ∀ x : ZMod t, ∀ y : ZMod s,
          seq j (x, y) * seq j ((x, y) + (h, d)) =
          ∑ k : Fin 4, ∑ k' : Fin 4, (rows k x * rows k' (x + h)) * (N k j y * N k' j (y + d)) := by
        intro j x y
        dsimp [seq]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        ring
      simp_rw [Fintype.sum_prod_type, hinner]
      calc ∑ j : Fin 4, ∑ x : ZMod t, ∑ y : ZMod s, ∑ k : Fin 4, ∑ k' : Fin 4,
              (rows k x * rows k' (x + h)) * (N k j y * N k' j (y + d))
          = ∑ j : Fin 4, ∑ x : ZMod t, ∑ k : Fin 4, ∑ k' : Fin 4, ∑ y : ZMod s,
              (rows k x * rows k' (x + h)) * (N k j y * N k' j (y + d)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ j : Fin 4, ∑ k : Fin 4, ∑ k' : Fin 4, ∑ x : ZMod t, ∑ y : ZMod s,
              (rows k x * rows k' (x + h)) * (N k j y * N k' j (y + d)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : Fin 4, ∑ k' : Fin 4, ∑ j : Fin 4, ∑ x : ZMod t, ∑ y : ZMod s,
              (rows k x * rows k' (x + h)) * (N k j y * N k' j (y + d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : Fin 4, ∑ k' : Fin 4,
              (∑ x : ZMod t, rows k x * rows k' (x + h)) *
              (∑ j : Fin 4, ∑ y : ZMod s, N k j y * N k' j (y + d)) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_comm
    rw [hexpand]
    simp_rw [hN_orth]
    by_cases hd : d = 0
    · subst hd
      simp only [and_true, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.sum_mul, hrows_auto h]
      by_cases hh : h = 0
      · subst hh
        simp only [if_true, Prod.mk_eq_zero, and_self, Nat.cast_mul]
        ring
      · have hne : (h, (0 : ZMod s)) ≠ 0 := fun hp => hh (Prod.mk.inj hp).1
        simp [hh, hne]
    · have hne : (h, d) ≠ 0 := fun hp => hd (Prod.mk.inj hp).2
      simp [hd, hne]

private lemma paley_circ4_of_symplectic
    {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K]
    {q s : ℕ} [NeZero s] (hcardF : Fintype.card F = q) (hcardK : Fintype.card K = q ^ 2)
    (hF2 : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1)
    (hq_ge : 3 ≤ q) (hs : 4 * s = q + 1) (hs_odd : Odd s)
    (ι : F →+* K) (hι_inj : Function.Injective ι)
    (B : K → K → F) (Nrm : K → F)
    (hB_skew : ∀ u v : K, B v u = -B u v)
    (hB_sub_right : ∀ u v w : K, B u (v - w) = B u v - B u w)
    (hB_mul : ∀ z u v : K, B (z * u) (z * v) = Nrm z * B u v)
    (hNrm_mul : ∀ z w : K, Nrm (z * w) = Nrm z * Nrm w)
    (hNrm_ne_zero : ∀ z : K, z ≠ 0 → Nrm z ≠ 0)
    (hB_smul_right : ∀ (u v : K) (a : F), B u (ι a * v) = a * B u v)
    (hB_eq_zero : ∀ {u v : K}, u ≠ 0 → (B u v = 0 ↔ ∃ a : F, v = ι a * u)) :
    ∃ N : Fin 4 → Fin 4 → ZMod s → ℝ,
      (∀ k j : Fin 4, ∀ y : ZMod s, N k j y = 1 ∨ N k j y = -1) ∧
      (∀ k k' : Fin 4, ∀ d : ZMod s,
        (∑ j : Fin 4, ∑ y : ZMod s, N k j y * N k' j (y + d)) =
          if k = k' ∧ d = 0 then (4 * (s : ℝ)) else 0) := by
  classical
  have hB_self : ∀ u : K, B u u = 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu
      have h0 : B 0 (ι 0 * 0) = 0 * B 0 0 := hB_smul_right 0 0 0
      simpa using h0
    · exact (hB_eq_zero hu).mpr ⟨1, by simp⟩
  have hB_zero_right : ∀ u : K, B u 0 = 0 := by
    intro u
    have h0 : B u (ι 0 * 0) = 0 * B u 0 := hB_smul_right u 0 0
    simpa using h0
  have hB_zero_left : ∀ v : K, B 0 v = 0 := by
    intro v; rw [hB_skew, hB_zero_right, neg_zero]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let ζ : K := (g : K)
  have hcardKu : Fintype.card Kˣ = q ^ 2 - 1 := by
    rw [Fintype.card_units, hcardK]
  have hord_g : orderOf g = q ^ 2 - 1 := by
    rw [← hcardKu, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  let inc : Fˣ →* Kˣ := Units.map (ι : F →* K)
  have hinc_inj : Function.Injective inc := by
    intro a b hab
    have hval : ι (a : F) = ι (b : F) := congrArg (fun u : Kˣ => (u : K)) hab
    exact Units.ext (hι_inj hval)
  let H : Subgroup Kˣ := inc.range
  have hcard_H : Fintype.card H = q - 1 := by
    have h1 : Fintype.card Fˣ = Fintype.card (Set.range inc) :=
      Fintype.card_congr (Equiv.ofInjective inc hinc_inj)
    have h2 : Fintype.card H = Fintype.card (Set.range inc) :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
    rw [h2, ← h1, Fintype.card_units, hcardF]
  have hH_pow : ∀ u : Kˣ, u ∈ H → u ^ (q - 1) = 1 := by
    rintro u ⟨a, rfl⟩
    rw [← map_pow]
    have ha : a ^ (q - 1) = 1 := by
      have := pow_card_eq_one (x := a)
      rwa [Fintype.card_units, hcardF] at this
    rw [ha, map_one]
  have hg_mem_H_iff : ∀ m : ℤ, g ^ m ∈ H ↔ ((q + 1 : ℕ) : ℤ) ∣ m := by
    have hq1_pos : 0 < q - 1 := by omega
    have hcard_sub : (q ^ 2 - 1 : ℕ) = (q + 1) * (q - 1) := by
      zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]; ring
    have hmem_dvd : ∀ m : ℤ, g ^ m ∈ H → ((q + 1 : ℕ) : ℤ) ∣ m := by
      intro m hm
      have h1 : (g ^ m) ^ (q - 1 : ℕ) = 1 := hH_pow (g ^ m) hm
      rw [← zpow_natCast, ← _root_.zpow_mul] at h1
      have hdvd : (orderOf g : ℤ) ∣ m * ((q - 1 : ℕ) : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr h1
      rw [hord_g, hcard_sub, Nat.cast_mul] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      exact ⟨c, mul_right_cancel₀ (by positivity : ((q - 1 : ℕ) : ℤ) ≠ 0) (by linear_combination hc)⟩
    let S : Finset Kˣ := (Finset.range (q - 1)).image (fun t => g ^ (t * (q + 1)))
    have hS_card : S.card ≤ q - 1 := (Finset.card_image_le).trans (by simp)
    have hH_sub_S : (Finset.univ.filter (fun u : Kˣ => u ∈ H)) ⊆ S := by
      intro u hu
      have huH : u ∈ H := (Finset.mem_filter.mp hu).2
      have hu_mem := hg u
      rw [Subgroup.mem_zpowers_iff] at hu_mem
      obtain ⟨m, hm⟩ := hu_mem
      have hdvd : ((q + 1 : ℕ) : ℤ) ∣ m := hmem_dvd m (hm.symm ▸ huH)
      obtain ⟨k, rfl⟩ := hdvd
      let t : ℕ := (k % ((q - 1 : ℕ) : ℤ)).toNat
      have ht_lt : t < q - 1 := by
        have hnn : 0 ≤ k % ((q - 1 : ℕ) : ℤ) := Int.emod_nonneg k (by positivity)
        have hlt : k % ((q - 1 : ℕ) : ℤ) < ((q - 1 : ℕ) : ℤ) := Int.emod_lt_of_pos k (by positivity)
        omega
      refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_lt, ?_⟩
      rw [← hm]
      have hdiff : ((q ^ 2 - 1 : ℕ) : ℤ) ∣ ((t * (q + 1) : ℕ) : ℤ) - ((q + 1 : ℕ) : ℤ) * k := by
        have htk : (t : ℤ) = k % ((q - 1 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
        have hmod : ((q - 1 : ℕ) : ℤ) ∣ (t : ℤ) - k := by
          rw [htk]
          exact ⟨-(k / ((q - 1 : ℕ) : ℤ)), by
            have := Int.emod_add_mul_ediv k ((q - 1 : ℕ) : ℤ)
            linarith⟩
        obtain ⟨c, hc⟩ := hmod
        refine ⟨c, ?_⟩
        rw [hcard_sub]
        push_cast
        linear_combination ((q : ℤ) + 1) * hc
      have hpow_eq : g ^ ((t * (q + 1) : ℕ) : ℤ) = g ^ (((q + 1 : ℕ) : ℤ) * k) := by
        rw [← mul_inv_eq_one, ← _root_.zpow_sub]
        exact orderOf_dvd_iff_zpow_eq_one.mp (hord_g.symm ▸ hdiff)
      rw [zpow_natCast] at hpow_eq
      exact hpow_eq
    have hH_card_eq : (Finset.univ.filter (fun u : Kˣ => u ∈ H)).card = q - 1 := by
      rw [← Fintype.card_subtype (fun u : Kˣ => u ∈ H)]
      exact hcard_H
    have hEq : (Finset.univ.filter (fun u : Kˣ => u ∈ H)) = S :=
      Finset.eq_of_subset_of_card_le hH_sub_S (by omega)
    have hg_q1_in_S : g ^ (q + 1) ∈ S := by
      refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩
    have hg_q1_in_H : g ^ (q + 1) ∈ H := (Finset.mem_filter.mp (hEq.symm ▸ hg_q1_in_S)).2
    intro m
    constructor
    · exact hmem_dvd m
    · rintro ⟨k, rfl⟩
      rw [_root_.zpow_mul, zpow_natCast]
      exact H.zpow_mem hg_q1_in_H k
  obtain ⟨a0, ha0⟩ : ∃ a0 : Fˣ, inc a0 = g ^ (q + 1) := by
    have hmem : g ^ ((q + 1 : ℕ) : ℤ) ∈ H := (hg_mem_H_iff _).mpr dvd_rfl
    rw [zpow_natCast] at hmem
    exact hmem
  have hζ_q1 : ζ ^ (q + 1) = ι (a0 : F) := by
    have h := congrArg (fun u : Kˣ => (u : K)) ha0
    simpa [ζ, inc] using h.symm
  have hζ_8s : ζ ^ (8 * s) = ι ((a0 : F) ^ 2) := by
    have h8s : 8 * s = (q + 1) * 2 := by omega
    rw [h8s, pow_mul, hζ_q1, map_pow]
  have hB_pow_zero_iff : ∀ a b : ℕ,
      B (ζ ^ a) (ζ ^ b) = 0 ↔ ((4 * s : ℕ) : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
    intro a b
    have hζa : ζ ^ a ≠ 0 := by simp [ζ]
    rw [hB_eq_zero hζa]
    constructor
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, map_zero, zero_mul] at hc
        exact (by simp [ζ] : ζ ^ b ≠ 0) hc
      let cu : Fˣ := Units.mk0 c hc0
      have hu : g ^ ((b : ℤ) - (a : ℤ)) = inc cu := by
        apply Units.ext
        rw [_root_.zpow_sub, zpow_natCast, zpow_natCast]
        have hmul : (g ^ b : K) = (inc cu : K) * (g ^ a : K) := by
          simpa [ζ, inc, cu] using hc
        have hga : (g ^ a : K) ≠ 0 := by simp
        exact mul_right_cancel₀ hga (by
          rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
            Units.val_pow_eq_pow_val, mul_assoc, inv_mul_cancel₀ hga, mul_one, hmul])
      have hmem : g ^ ((b : ℤ) - (a : ℤ)) ∈ H := ⟨cu, hu.symm⟩
      rw [hs]
      exact (hg_mem_H_iff _).mp hmem
    · intro hdvd
      rw [hs] at hdvd
      obtain ⟨cu, hcu⟩ := (hg_mem_H_iff _).mpr hdvd
      refine ⟨(cu : F), ?_⟩
      have hu : (g ^ b : K) = (inc cu : K) * (g ^ a : K) := by
        have h := congrArg (fun u : Kˣ => (u : K)) hcu
        rw [_root_.zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h
        have hga : (g ^ a : K) ≠ 0 := by simp
        calc (g ^ b : K) = ((g ^ b : K) * ((g ^ a : K))⁻¹) * (g ^ a : K) := by
              rw [mul_assoc, inv_mul_cancel₀ hga, mul_one]
          _ = (inc cu : K) * (g ^ a : K) := by rw [h]
      simpa [ζ, inc] using hu
  have hcoset_inj : ∀ k1 k2 : Fin 4, ∀ y1 y2 : ZMod s,
      ((4 * s : ℕ) : ℤ) ∣ ((k1.val + 8 * y1.val : ℕ) : ℤ) - ((k2.val + 8 * y2.val : ℕ) : ℤ) →
      k1 = k2 ∧ y1 = y2 := by
    intro k1 k2 y1 y2 hdvd
    have h4 : (4 : ℤ) ∣ (k1.val : ℤ) - (k2.val : ℤ) := by
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨s * c - 2 * ((y1.val : ℤ) - (y2.val : ℤ)), ?_⟩
      push_cast at hc
      linarith
    have hk_eq : k1 = k2 := by
      apply Fin.ext
      have h1 := k1.isLt
      have h2 := k2.isLt
      obtain ⟨c, hc⟩ := h4
      omega
    subst hk_eq
    have h8 : ((4 * s : ℕ) : ℤ) ∣ 8 * ((y1.val : ℤ) - (y2.val : ℤ)) := by
      convert hdvd using 1
      push_cast
      ring
    have hs2 : (s : ℤ) ∣ 2 * ((y1.val : ℤ) - (y2.val : ℤ)) := by
      obtain ⟨c, hc⟩ := h8
      refine ⟨c, ?_⟩
      push_cast at hc
      linarith
    have hs_dvd : (s : ℤ) ∣ (y1.val : ℤ) - (y2.val : ℤ) := by
      have hcop : IsCoprime (s : ℤ) 2 := by
        obtain ⟨r, hr⟩ := hs_odd
        exact ⟨1, -r, by omega⟩
      exact hcop.dvd_of_dvd_mul_left hs2
    have hy_eq : y1 = y2 := by
      have h1 : y1.val < s := ZMod.val_lt y1
      have h2 : y2.val < s := ZMod.val_lt y2
      obtain ⟨c, hc⟩ := hs_dvd
      have hval_eq : y1.val = y2.val := by
        have hs_pos : 0 < s := NeZero.pos s
        have hc0 : c = 0 := by nlinarith
        subst hc0
        omega
      exact (ZMod.val_injective s) hval_eq
    exact ⟨rfl, hy_eq⟩
  let N : Fin 4 → Fin 4 → ZMod s → ℝ := fun k j y =>
    if k = j ∧ y = 0 then 1
    else ((quadraticChar F (B (ζ ^ k.val) (ζ ^ (j.val + 8 * y.val))) : ℤ) : ℝ)
  have hN_pm : ∀ k j : Fin 4, ∀ y : ZMod s, N k j y = 1 ∨ N k j y = -1 := by
    intro k j y
    dsimp [N]
    split_ifs with h
    · left; rfl
    · have hne : B (ζ ^ k.val) (ζ ^ (j.val + 8 * y.val)) ≠ 0 := by
        intro h0
        have hdvd := (hB_pow_zero_iff k.val (j.val + 8 * y.val)).mp h0
        have hrew : ((j.val + 8 * y.val : ℕ) : ℤ) - ((k.val + 8 * (0 : ZMod s).val : ℕ) : ℤ) =
            ((j.val + 8 * y.val : ℕ) : ℤ) - (k.val : ℤ) := by simp
        rw [← hrew] at hdvd
        obtain ⟨hjk, hy0⟩ := hcoset_inj j k y 0 hdvd
        exact h ⟨hjk.symm, hy0⟩
      rcases sq_eq_one_iff.mp (quadraticChar_sq_one hne) with h1 | h2
      · left; simp [h1]
      · right; simp [h2]
  have hχ_shift : ∀ (k j : Fin 4) (y d : ZMod s),
      quadraticChar F (B (ζ ^ k.val) (ζ ^ (j.val + 8 * y.val))) =
      quadraticChar F (B (ζ ^ (k.val + 8 * d.val)) (ζ ^ (j.val + 8 * (y + d).val))) := by
    intro k j y d
    have hstep1 : quadraticChar F (B (ζ ^ k.val) (ζ ^ (j.val + 8 * y.val))) =
        quadraticChar F (B (ζ ^ (k.val + 8 * d.val)) (ζ ^ (j.val + 8 * y.val + 8 * d.val))) := by
      have hm : B (ζ ^ (k.val + 8 * d.val)) (ζ ^ (j.val + 8 * y.val + 8 * d.val)) =
          Nrm (ζ ^ (8 * d.val)) * B (ζ ^ k.val) (ζ ^ (j.val + 8 * y.val)) := by
        have h1 : ζ ^ (k.val + 8 * d.val) = ζ ^ (8 * d.val) * ζ ^ k.val := by
          rw [← pow_add, add_comm]
        have h2 : ζ ^ (j.val + 8 * y.val + 8 * d.val) =
            ζ ^ (8 * d.val) * ζ ^ (j.val + 8 * y.val) := by
          rw [← pow_add, add_comm]
        rw [h1, h2, hB_mul]
      have hnrm : Nrm (ζ ^ (8 * d.val)) = (Nrm (ζ ^ (4 * d.val))) ^ 2 := by
        have h8 : 8 * d.val = 4 * d.val + 4 * d.val := by ring
        rw [h8, pow_add, hNrm_mul, sq]
      have hnrm_ne : Nrm (ζ ^ (4 * d.val)) ≠ 0 := hNrm_ne_zero _ (by simp [ζ])
      rw [hm, hnrm, map_mul, quadraticChar_sq_one' hnrm_ne, one_mul]
    rw [hstep1]
    have hdiv : y.val + d.val = (y + d).val + s * ((y.val + d.val) / s) := by
      rw [ZMod.val_add]
      exact (Nat.mod_add_div (y.val + d.val) s).symm
    let r : ℕ := (y.val + d.val) / s
    have hexp : j.val + 8 * y.val + 8 * d.val = j.val + 8 * (y + d).val + (8 * s) * r := by
      have : 8 * y.val + 8 * d.val = 8 * (y.val + d.val) := by ring
      rw [add_assoc, this, hdiv]
      ring
    have hpow_r : ζ ^ (j.val + 8 * y.val + 8 * d.val) =
        ι (((a0 : F) ^ r) ^ 2) * ζ ^ (j.val + 8 * (y + d).val) := by
      rw [hexp, pow_add, pow_mul, hζ_8s, ← map_pow, mul_comm]
      congr 2
      ring
    rw [hpow_r, hB_smul_right, map_mul, quadraticChar_sq_one' (pow_ne_zero r a0.ne_zero), one_mul]
  have hsum_char_zero : ∀ {u v : K}, B u v ≠ 0 →
      (∑ j : Fin 4, ∑ y : ZMod s,
        (quadraticChar F (B u (ζ ^ (j.val + 8 * y.val))) : ℤ) *
        (quadraticChar F (B v (ζ ^ (j.val + 8 * y.val))) : ℤ)) = 0 := by
    intro u v huv
    let Φ : (Fin 4 × ZMod s) × Fˣ → Kˣ := fun p =>
      g ^ (p.1.1.val + 8 * p.1.2.val) * inc p.2
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨⟨j1, y1⟩, a1⟩ ⟨⟨j2, y2⟩, a2⟩ hEq
      dsimp [Φ] at hEq
      have hdiv : g ^ (((j1.val + 8 * y1.val : ℕ) : ℤ) - ((j2.val + 8 * y2.val : ℕ) : ℤ)) =
          inc (a2 * a1⁻¹) := by
        rw [_root_.zpow_sub, zpow_natCast, zpow_natCast, map_mul, map_inv]
        calc g ^ (j1.val + 8 * y1.val) * (g ^ (j2.val + 8 * y2.val))⁻¹
            = (g ^ (j1.val + 8 * y1.val) * inc a1) * (inc a1)⁻¹ * (g ^ (j2.val + 8 * y2.val))⁻¹ := by
              group
          _ = (g ^ (j2.val + 8 * y2.val) * inc a2) * (inc a1)⁻¹ * (g ^ (j2.val + 8 * y2.val))⁻¹ := by
              rw [hEq]
          _ = (inc a2 * (inc a1)⁻¹) * (g ^ (j2.val + 8 * y2.val) * (g ^ (j2.val + 8 * y2.val))⁻¹) := by
              ac_rfl
          _ = inc a2 * (inc a1)⁻¹ := by
              rw [mul_inv_cancel, mul_one]
      have hdvd : ((4 * s : ℕ) : ℤ) ∣
          ((j1.val + 8 * y1.val : ℕ) : ℤ) - ((j2.val + 8 * y2.val : ℕ) : ℤ) := by
        rw [hs]
        exact (hg_mem_H_iff _).mp ⟨a2 * a1⁻¹, hdiv.symm⟩
      obtain ⟨hj, hy⟩ := hcoset_inj j1 j2 y1 y2 hdvd
      subst hj; subst hy
      have ha : inc a1 = inc a2 := mul_left_cancel hEq
      exact Prod.ext rfl (hinc_inj ha)
    have hcard_dom : Fintype.card ((Fin 4 × ZMod s) × Fˣ) = Fintype.card Kˣ := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_units,
        hcardF, hcardKu]
      have h1 : 4 * s = q + 1 := hs
      zify [show 1 ≤ q ^ 2 by nlinarith, show 1 ≤ q by omega]
      have h1z : (4 * s : ℤ) = (q : ℤ) + 1 := by exact_mod_cast h1
      nlinarith
    let eΦ : (Fin 4 × ZMod s) × Fˣ ≃ Kˣ :=
      Equiv.ofBijective Φ ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_dom⟩)
    let L : K → F × F := fun w => (B u w, B v w)
    have hL_inj : Function.Injective L := by
      intro w1 w2 hEq
      have h1 : B u (w1 - w2) = 0 := by
        rw [hB_sub_right]
        exact sub_eq_zero.mpr (congrArg Prod.fst hEq)
      have h2 : B v (w1 - w2) = 0 := by
        rw [hB_sub_right]
        exact sub_eq_zero.mpr (congrArg Prod.snd hEq)
      have hu0 : u ≠ 0 := by
        intro h0; subst h0; exact huv (hB_zero_left v)
      obtain ⟨a, ha⟩ := (hB_eq_zero hu0).mp h1
      rw [ha, hB_smul_right, hB_skew u v] at h2
      have ha0' : a = 0 := (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr huv)
      rw [ha0', map_zero, zero_mul] at ha
      exact sub_eq_zero.mp ha
    have hcard_L : Fintype.card K = Fintype.card (F × F) := by
      simp [hcardK, hcardF, sq]
    let eL : K ≃ F × F :=
      Equiv.ofBijective L ((Fintype.bijective_iff_injective_and_card L).mpr ⟨hL_inj, hcard_L⟩)
    have hsumK : (∑ w : K, (quadraticChar F (B u w) : ℤ) * (quadraticChar F (B v w) : ℤ)) = 0 := by
      have h1 := eL.sum_comp (fun p : F × F => (quadraticChar F p.1 : ℤ) * (quadraticChar F p.2 : ℤ))
      change (∑ w : K, (quadraticChar F (B u w) : ℤ) * (quadraticChar F (B v w) : ℤ)) = _ at h1
      rw [h1, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, quadraticChar_sum_zero hF2, mul_zero, Finset.sum_const_zero]
    have hsumKu : (∑ w : Kˣ, (quadraticChar F (B u (w : K)) : ℤ) *
        (quadraticChar F (B v (w : K)) : ℤ)) = 0 := by
      have hsplit : (∑ w : K, (quadraticChar F (B u w) : ℤ) * (quadraticChar F (B v w) : ℤ)) =
          (quadraticChar F (B u 0) : ℤ) * (quadraticChar F (B v 0) : ℤ) +
          ∑ w ∈ Finset.univ.erase (0 : K),
            (quadraticChar F (B u w) : ℤ) * (quadraticChar F (B v w) : ℤ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
      rw [hB_zero_right u, MulChar.map_zero, zero_mul, zero_add] at hsplit
      have hbi : (∑ w : Kˣ, (quadraticChar F (B u (w : K)) : ℤ) *
          (quadraticChar F (B v (w : K)) : ℤ)) =
          ∑ w ∈ Finset.univ.erase (0 : K),
            (quadraticChar F (B u w) : ℤ) * (quadraticChar F (B v w) : ℤ) := by
        refine Finset.sum_nbij (fun w : Kˣ => (w : K)) ?_ ?_ ?_ ?_
        · intro w _; exact Finset.mem_erase.mpr ⟨w.ne_zero, Finset.mem_univ _⟩
        · intro w1 _ w2 _ h; exact Units.ext h
        · intro w hw
          have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
          exact ⟨Units.mk0 w hw0, Finset.mem_univ _, rfl⟩
        · intro w _; rfl
      rw [hbi, ← hsplit, hsumK]
    have hfactor : (∑ w : Kˣ, (quadraticChar F (B u (w : K)) : ℤ) *
        (quadraticChar F (B v (w : K)) : ℤ)) =
        ((q - 1 : ℕ) : ℤ) * (∑ j : Fin 4, ∑ y : ZMod s,
          (quadraticChar F (B u (ζ ^ (j.val + 8 * y.val))) : ℤ) *
          (quadraticChar F (B v (ζ ^ (j.val + 8 * y.val))) : ℤ)) := by
      rw [← eΦ.sum_comp (fun w : Kˣ => (quadraticChar F (B u (w : K)) : ℤ) *
        (quadraticChar F (B v (w : K)) : ℤ))]
      rw [Fintype.sum_prod_type]
      have hconst : ∀ p : Fin 4 × ZMod s, ∀ a : Fˣ,
          (quadraticChar F (B u (eΦ (p, a) : K)) : ℤ) *
          (quadraticChar F (B v (eΦ (p, a) : K)) : ℤ) =
          (quadraticChar F (B u (ζ ^ (p.1.val + 8 * p.2.val))) : ℤ) *
          (quadraticChar F (B v (ζ ^ (p.1.val + 8 * p.2.val))) : ℤ) := by
        intro p a
        have hval : (eΦ (p, a) : K) = ι (a : F) * ζ ^ (p.1.val + 8 * p.2.val) := by
          change (g ^ (p.1.val + 8 * p.2.val) * inc a : K) = _
          simp [ζ, inc, mul_comm]
        rw [hval, hB_smul_right, hB_smul_right, map_mul, map_mul]
        have hsq : (quadraticChar F (a : F) : ℤ) * (quadraticChar F (a : F) : ℤ) = 1 := by
          rw [← sq]; exact quadraticChar_sq_one a.ne_zero
        linear_combination ((quadraticChar F (B u (ζ ^ (p.1.val + 8 * p.2.val))) : ℤ) *
          (quadraticChar F (B v (ζ ^ (p.1.val + 8 * p.2.val))) : ℤ)) * hsq
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_units, hcardF,
        nsmul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hfactor] at hsumKu
    have hq1_ne : ((q - 1 : ℕ) : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp hsumKu).resolve_left hq1_ne
  refine ⟨N, hN_pm, ?_⟩
  intro k k' d
  by_cases hdiag : k = k' ∧ d = 0
  · obtain ⟨rfl, rfl⟩ := hdiag
    rw [if_pos ⟨rfl, rfl⟩]
    have hsq : ∀ j : Fin 4, ∀ y : ZMod s, N k j y * N k j (y + 0) = 1 := by
      intro j y
      rw [add_zero]
      rcases hN_pm k j y with h1 | h1 <;> simp [h1]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ZMod.card, nsmul_eq_mul]
    ring
  · rw [if_neg hdiag]
    have hshift_sum : (∑ j : Fin 4, ∑ y : ZMod s, N k j y * N k' j (y + d)) =
        ∑ j : Fin 4, ∑ y' : ZMod s,
          (if k = j ∧ y' = d then (1 : ℝ)
            else ((quadraticChar F (B (ζ ^ (k.val + 8 * d.val)) (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ)) *
          (if k' = j ∧ y' = 0 then (1 : ℝ)
            else ((quadraticChar F (B (ζ ^ k'.val) (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have he := Equiv.sum_comp (Equiv.addRight d) (fun y' : ZMod s =>
        (if k = j ∧ y' = d then (1 : ℝ)
          else ((quadraticChar F (B (ζ ^ (k.val + 8 * d.val)) (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ)) *
        (if k' = j ∧ y' = 0 then (1 : ℝ)
          else ((quadraticChar F (B (ζ ^ k'.val) (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ)))
      rw [← he]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp [N]
      have hy_iff : y = 0 ↔ y + d = d := by
        constructor <;> intro h
        · simp [h]
        · calc y = (y + d) - d := by abel
            _ = d - d := by rw [h]
            _ = 0 := sub_self d
      simp only [hy_iff, hχ_shift k j y d]
      rfl
    rw [hshift_sum]
    let u : K := ζ ^ (k.val + 8 * d.val)
    let v : K := ζ ^ k'.val
    have huv : B u v ≠ 0 := by
      intro h0
      have hdvd := (hB_pow_zero_iff (k.val + 8 * d.val) k'.val).mp h0
      have hrew : ((k'.val + 8 * (0 : ZMod s).val : ℕ) : ℤ) - ((k.val + 8 * d.val : ℕ) : ℤ) =
          (k'.val : ℤ) - ((k.val + 8 * d.val : ℕ) : ℤ) := by simp
      rw [← hrew] at hdvd
      obtain ⟨hk_eq, hd_eq⟩ := hcoset_inj k' k 0 d hdvd
      exact hdiag ⟨hk_eq.symm, hd_eq.symm⟩
    have hpt : ∀ j : Fin 4, ∀ y' : ZMod s,
        (if k = j ∧ y' = d then (1 : ℝ)
          else ((quadraticChar F (B u (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ)) *
        (if k' = j ∧ y' = 0 then (1 : ℝ)
          else ((quadraticChar F (B v (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ)) =
        ((quadraticChar F (B u (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ) *
        ((quadraticChar F (B v (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ) +
        (if j = k ∧ y' = d then ((quadraticChar F (B v u) : ℤ) : ℝ) else 0) +
        (if j = k' ∧ y' = 0 then ((quadraticChar F (B u v) : ℤ) : ℝ) else 0) := by
      intro j y'
      by_cases h1 : j = k ∧ y' = d
      · obtain ⟨rfl, rfl⟩ := h1
        have h2 : ¬ (k' = j ∧ y' = 0) := fun ⟨hkk', hd0⟩ => hdiag ⟨hkk'.symm, hd0⟩
        have h2' : ¬ (j = k' ∧ y' = 0) := fun ⟨hkk', hd0⟩ => hdiag ⟨hkk', hd0⟩
        have hBuu : B u (ζ ^ (j.val + 8 * y'.val)) = 0 := hB_self u
        simp [h2, h2', hBuu, u]
      · by_cases h2 : j = k' ∧ y' = 0
        · obtain ⟨rfl, rfl⟩ := h2
          have h1' : ¬ (k = j ∧ (0 : ZMod s) = d) := fun ⟨hkk', hd0⟩ => h1 ⟨hkk'.symm, hd0⟩
          simp [h1, h1', v, hB_self]
        · have h1' : ¬ (k = j ∧ y' = d) := fun ⟨a, b⟩ => h1 ⟨a.symm, b⟩
          have h2' : ¬ (k' = j ∧ y' = 0) := fun ⟨a, b⟩ => h2 ⟨a.symm, b⟩
          simp [h1, h2, h1', h2']
    have hsum_eq : (∑ j : Fin 4, ∑ y' : ZMod s,
        (if k = j ∧ y' = d then (1 : ℝ)
          else ((quadraticChar F (B (ζ ^ (k.val + 8 * d.val)) (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ)) *
        (if k' = j ∧ y' = 0 then (1 : ℝ)
          else ((quadraticChar F (B (ζ ^ k'.val) (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ))) =
        ∑ j : Fin 4, ∑ y' : ZMod s,
          (((quadraticChar F (B u (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ) *
           ((quadraticChar F (B v (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ) +
           (if j = k ∧ y' = d then ((quadraticChar F (B v u) : ℤ) : ℝ) else 0) +
           (if j = k' ∧ y' = 0 then ((quadraticChar F (B u v) : ℤ) : ℝ) else 0)) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y' _ => hpt j y'
    rw [hsum_eq]
    simp only [Finset.sum_add_distrib]
    have hmain_zero : (∑ j : Fin 4, ∑ y' : ZMod s,
        ((quadraticChar F (B u (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ) *
        ((quadraticChar F (B v (ζ ^ (j.val + 8 * y'.val))) : ℤ) : ℝ)) = 0 := by
      have hz := congrArg (Int.cast : ℤ → ℝ) (hsum_char_zero huv)
      simpa using hz
    have ht1 : (∑ j : Fin 4, ∑ y' : ZMod s,
        if j = k ∧ y' = d then ((quadraticChar F (B v u) : ℤ) : ℝ) else 0) =
        ((quadraticChar F (B v u) : ℤ) : ℝ) := by
      simp [ite_and]
    have ht2 : (∑ j : Fin 4, ∑ y' : ZMod s,
        if j = k' ∧ y' = 0 then ((quadraticChar F (B u v) : ℤ) : ℝ) else 0) =
        ((quadraticChar F (B u v) : ℤ) : ℝ) := by
      simp [ite_and]
    rw [hmain_zero, ht1, ht2, zero_add]
    have hskew_χ : (quadraticChar F (B v u) : ℤ) = -(quadraticChar F (B u v) : ℤ) := by
      rw [hB_skew u v, neg_eq_neg_one_mul, map_mul, hneg]
      ring
    rw [hskew_χ]
    push_cast
    ring

private lemma paley_circ4 {q s : ℕ} [NeZero s] (hq : IsPrimePow q) (hq8 : q % 8 = 3)
    (hs : 4 * s = q + 1) :
    ∃ N : Fin 4 → Fin 4 → ZMod s → ℝ,
      (∀ k j : Fin 4, ∀ y : ZMod s, N k j y = 1 ∨ N k j y = -1) ∧
      (∀ k k' : Fin 4, ∀ d : ZMod s,
        (∑ j : Fin 4, ∑ y : ZMod s, N k j y * N k' j (y + d)) =
          if k = k' ∧ d = 0 then (4 * (s : ℝ)) else 0) := by
  classical
  obtain ⟨p, m, hp, hm, hq_eq⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  let _ : Fintype F := Fintype.ofFinite _
  have hcardF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, ← hq_eq]; exact GaloisField.card p m hm.ne'
  have hF2 : ringChar F ≠ 2 := by
    intro h2
    have heven := (FiniteField.even_card_iff_char_two (F := F)).mp h2
    rw [hcardF] at heven; omega
  have hneg : quadraticChar F (-1) = -1 :=
    (quad_char_neg_one_mod4 hF2).1 (by rw [hcardF]; omega)
  have hq_ge : 3 ≤ q := by
    have := hq.two_le; omega
  have hs_odd : Odd s := by
    refine ⟨(q - 3) / 8, ?_⟩
    omega
  let f : F[X] := X ^ 2 + 1
  have hf_deg : f.natDegree = 2 := by
    dsimp [f]; compute_degree!
  have hf_monic : f.Monic := by
    dsimp [f]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, show (X ^ 2 + 1 : F[X]).natDegree = 2 from hf_deg]
    simp [Polynomial.coeff_one]
  have hf_no_root : ∀ x : F, x ^ 2 + 1 ≠ 0 := by
    intro x hx
    have hsq : x ^ 2 = -1 := eq_neg_of_add_eq_zero_left hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hsq
      have h10 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      exact h10 hsq.symm
    have hq1 : quadraticChar F (-1) = 1 := by
      rw [← hsq]; exact quadraticChar_sq_one' hx0
    rw [hneg] at hq1
    norm_num at hq1
  have hf_irr : Irreducible f := by
    refine irreducible_iff.mpr ⟨?_, ?_⟩
    · intro hu
      have h0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact hf_monic.ne_zero hab
      have hb0 : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact hf_monic.ne_zero hab
      have hdeg : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hf_deg]
      by_cases ha_deg : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
        have hc0 : a.coeff 0 ≠ 0 := by
          intro hc; apply ha0
          rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, hc, map_zero]
        exact (IsUnit.mk0 (a.coeff 0) hc0).map Polynomial.C
      · by_cases hb_deg : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
          have hc0 : b.coeff 0 ≠ 0 := by
            intro hc; apply hb0
            rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, hc, map_zero]
          exact (IsUnit.mk0 (b.coeff 0) hc0).map Polynomial.C
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          have ha_eq : a = Polynomial.C (a.coeff 1) * X + Polynomial.C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
          have hlc : a.coeff 1 ≠ 0 := by
            rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
          let x : F := -(a.coeff 0) / (a.coeff 1)
          have hax : a.eval x = 0 := by
            rw [ha_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, x]
            rw [mul_div_cancel₀ _ hlc, neg_add_cancel]
          have hfx : f.eval x = 0 := by
            rw [hab, Polynomial.eval_mul, hax, zero_mul]
          have hfx' : x ^ 2 + 1 = 0 := by simpa [f] using hfx
          exact hf_no_root x hfx'
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  let pb : PowerBasis F K := AdjoinRoot.powerBasis hf_monic.ne_zero
  have hpb_dim : pb.dim = 2 := by
    change f.natDegree = 2; exact hf_deg
  let bEquiv : K ≃ₗ[F] (Fin 2 → F) :=
    pb.basis.equivFun.trans (LinearEquiv.funCongrLeft F F (finCongr hpb_dim.symm))
  have : Finite K := Finite.of_equiv (Fin 2 → F) bEquiv.symm.toEquiv
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [Fintype.card_congr bEquiv.toEquiv]
    simp [hcardF]
  let c0 : K →ₗ[F] F :=
    { toFun := fun u => bEquiv u 0
      map_add' := fun u v => by simp
      map_smul' := fun a u => by simp }
  let c1 : K →ₗ[F] F :=
    { toFun := fun u => bEquiv u 1
      map_add' := fun u v => by simp
      map_smul' := fun a u => by simp }
  let ι : F →+* K := algebraMap F K
  let rt : K := AdjoinRoot.root f
  have hrt_sq : rt ^ 2 = -1 := by
    have h0 : aeval rt f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h1 : rt ^ 2 + 1 = 0 := by simpa [f] using h0
    exact eq_neg_of_add_eq_zero_left h1
  have hpb_gen : pb.gen = rt := AdjoinRoot.powerBasis_gen hf_monic.ne_zero
  have hi0 : (⟨0, by rw [hpb_dim]; decide⟩ : Fin pb.dim) = Fin.cast hpb_dim.symm 0 := by
    ext; rfl
  have hi1 : (⟨1, by rw [hpb_dim]; decide⟩ : Fin pb.dim) = Fin.cast hpb_dim.symm 1 := by
    ext; rfl
  have hne01 : (⟨0, by rw [hpb_dim]; decide⟩ : Fin pb.dim) ≠ Fin.cast hpb_dim.symm 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hne10 : (⟨1, by rw [hpb_dim]; decide⟩ : Fin pb.dim) ≠ Fin.cast hpb_dim.symm 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  have hc_one : c0 1 = 1 ∧ c1 1 = 0 := by
    have hb0 : pb.basis ⟨0, by rw [hpb_dim]; decide⟩ = 1 := by simp [pb.basis_eq_pow]
    have hrepr : bEquiv 1 = Pi.single (0 : Fin 2) (1 : F) := by
      ext idx
      simp only [bEquiv, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
        Module.Basis.equivFun_apply]
      rw [← hb0, pb.basis.repr_self]
      fin_cases idx
      · simp [finCongr, hi0]
      · simp [finCongr, hne01]
    constructor <;> simp [c0, c1, hrepr]
  have hc_rt : c0 rt = 0 ∧ c1 rt = 1 := by
    have hb1 : pb.basis ⟨1, by rw [hpb_dim]; decide⟩ = rt := by simp [pb.basis_eq_pow, hpb_gen]
    have hrepr : bEquiv rt = Pi.single (1 : Fin 2) (1 : F) := by
      ext idx
      simp only [bEquiv, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
        Module.Basis.equivFun_apply]
      rw [← hb1, pb.basis.repr_self]
      fin_cases idx
      · simp [finCongr, hne10]
      · simp [finCongr, hi1]
    constructor <;> simp [c0, c1, hrepr]
  have hc_decomp : ∀ u : K, u = ι (c0 u) + ι (c1 u) * rt := by
    intro u
    have hsum := pb.basis.sum_repr u
    have h0 : pb.basis.repr u ⟨0, by rw [hpb_dim]; decide⟩ = c0 u := by
      simp [c0, bEquiv, finCongr, hi0]
    have h1 : pb.basis.repr u ⟨1, by rw [hpb_dim]; decide⟩ = c1 u := by
      simp [c1, bEquiv, finCongr, hi1]
    have hb0 : pb.basis ⟨0, by rw [hpb_dim]; decide⟩ = 1 := by simp [pb.basis_eq_pow]
    have hb1 : pb.basis ⟨1, by rw [hpb_dim]; decide⟩ = rt := by simp [pb.basis_eq_pow, hpb_gen]
    have hsum2 : (∑ i : Fin pb.dim, pb.basis.repr u i • pb.basis i) =
        pb.basis.repr u ⟨0, by rw [hpb_dim]; decide⟩ • pb.basis ⟨0, by rw [hpb_dim]; decide⟩ +
        pb.basis.repr u ⟨1, by rw [hpb_dim]; decide⟩ • pb.basis ⟨1, by rw [hpb_dim]; decide⟩ := by
      have he := (finCongr hpb_dim).symm.sum_comp (fun i : Fin pb.dim => pb.basis.repr u i • pb.basis i)
      rw [← he, Fin.sum_univ_two]
      simp [finCongr, ← hi0, ← hi1]
    rw [hsum2, h0, h1, hb0, hb1] at hsum
    simpa [Algebra.smul_def, ι] using hsum.symm
  have hc_of : ∀ a : F, c0 (ι a) = a ∧ c1 (ι a) = 0 := by
    intro a
    have hsm : ι a = a • (1 : K) := by rw [Algebra.smul_def, mul_one]
    rw [hsm, map_smul, map_smul, hc_one.1, hc_one.2]
    simp
  have hc_mul : ∀ z u : K,
      c0 (z * u) = c0 z * c0 u - c1 z * c1 u ∧
      c1 (z * u) = c0 z * c1 u + c1 z * c0 u := by
    intro z u
    let p0 : F := c0 z * c0 u - c1 z * c1 u
    let p1 : F := c0 z * c1 u + c1 z * c0 u
    have hzu : z * u = ι p0 + p1 • rt := by
      conv_lhs => rw [hc_decomp z, hc_decomp u]
      rw [Algebra.smul_def]
      change (ι (c0 z) + ι (c1 z) * rt) * (ι (c0 u) + ι (c1 u) * rt) = ι p0 + ι p1 * rt
      have hmul_rt : (ι (c1 z) * rt) * (ι (c1 u) * rt) = -(ι (c1 z) * ι (c1 u)) := by
        calc (ι (c1 z) * rt) * (ι (c1 u) * rt)
            = (ι (c1 z) * ι (c1 u)) * rt ^ 2 := by ring
          _ = -(ι (c1 z) * ι (c1 u)) := by rw [hrt_sq]; ring
      dsimp [p0, p1]
      simp only [map_sub, map_add, map_mul]
      linear_combination hmul_rt
    rw [hzu, map_add, map_add, map_smul, map_smul, (hc_of p0).1, (hc_of p0).2, hc_rt.1, hc_rt.2]
    simp [p0, p1]
  have hc_ext : ∀ u v : K, c0 u = c0 v → c1 u = c1 v → u = v := by
    intro u v h0 h1
    rw [hc_decomp u, hc_decomp v, h0, h1]
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have h0 := congrArg c0 hab
    rwa [(hc_of a).1, (hc_of b).1] at h0
  let B : K → K → F := fun u v => c0 u * c1 v - c1 u * c0 v
  let Nrm : K → F := fun z => c0 z ^ 2 + c1 z ^ 2
  have hB_skew : ∀ u v : K, B v u = -B u v := fun u v => by dsimp [B]; ring
  have hB_sub_right : ∀ u v w : K, B u (v - w) = B u v - B u w := by
    intro u v w; dsimp [B]; rw [map_sub, map_sub]; ring
  have hB_mul : ∀ z u v : K, B (z * u) (z * v) = Nrm z * B u v := by
    intro z u v
    dsimp [B, Nrm]
    rw [(hc_mul z u).1, (hc_mul z u).2, (hc_mul z v).1, (hc_mul z v).2]
    ring
  have hNrm_mul : ∀ z w : K, Nrm (z * w) = Nrm z * Nrm w := by
    intro z w
    dsimp [Nrm]
    rw [(hc_mul z w).1, (hc_mul z w).2]
    ring
  have hNrm_ne_zero : ∀ z : K, z ≠ 0 → Nrm z ≠ 0 := by
    intro z hz h0
    dsimp [Nrm] at h0
    by_cases h1 : c1 z = 0
    · rw [h1, zero_pow two_ne_zero, add_zero] at h0
      have h0' : c0 z = 0 := eq_zero_of_pow_eq_zero h0
      exact hz (hc_ext z 0 (by simp [h0']) (by simp [h1]))
    · have hroot : (c0 z / c1 z) ^ 2 + 1 = 0 := by
        rw [div_pow, div_add_one (pow_ne_zero 2 h1), div_eq_zero_iff]
        exact Or.inl h0
      exact hf_no_root (c0 z / c1 z) hroot
  have hB_smul_right : ∀ (u v : K) (a : F), B u (ι a * v) = a * B u v := by
    intro u v a
    have hsm : ι a * v = a • v := (Algebra.smul_def a v).symm
    dsimp [B]
    rw [hsm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hB_eq_zero : ∀ {u v : K}, u ≠ 0 → (B u v = 0 ↔ ∃ a : F, v = ι a * u) := by
    intro u v hu
    constructor
    · intro hB0
      dsimp [B] at hB0
      by_cases h0 : c0 u = 0
      · have h1 : c1 u ≠ 0 := fun h1 => hu (hc_ext u 0 (by simp [h0]) (by simp [h1]))
        refine ⟨c1 v / c1 u, hc_ext v _ ?_ ?_⟩
        · have hcv0 : c0 v = 0 := by
            rw [h0, zero_mul, zero_sub, neg_eq_zero] at hB0
            exact (mul_eq_zero.mp hB0).resolve_left h1
          rw [(hc_mul (ι _) u).1, (hc_of _).1, (hc_of _).2, h0, hcv0]
          ring
        · rw [(hc_mul (ι _) u).2, (hc_of _).1, (hc_of _).2, h0, zero_mul, add_zero,
            div_mul_cancel₀ _ h1]
      · refine ⟨c0 v / c0 u, hc_ext v _ ?_ ?_⟩
        · rw [(hc_mul (ι _) u).1, (hc_of _).1, (hc_of _).2, zero_mul, sub_zero,
            div_mul_cancel₀ _ h0]
        · rw [(hc_mul (ι _) u).2, (hc_of _).1, (hc_of _).2, zero_mul, add_zero]
          have hrel : c0 u * c1 v = c1 u * c0 v := sub_eq_zero.mp hB0
          apply mul_left_cancel₀ h0
          calc c0 u * c1 v = c1 u * c0 v := hrel
            _ = c0 u * (c0 v / c0 u * c1 u) := by rw [← mul_assoc, mul_div_cancel₀ _ h0, mul_comm]
    · rintro ⟨a, rfl⟩
      rw [hB_smul_right]
      dsimp [B]; ring
  exact paley_circ4_of_symplectic hcardF hcardK hF2 hneg hq_ge hs hs_odd ι hι_inj B Nrm
    hB_skew hB_sub_right hB_mul hNrm_mul hNrm_ne_zero hB_smul_right hB_eq_zero

private lemma family_D4 {q u : ℕ} (hq : IsPrimePow q) (hq8 : q % 8 = 3)
    (rows : Fin 4 → ZMod (u + 1) → ℝ)
    (hdisj : ∀ x : ZMod (u + 1), ∃ i : Fin 4,
      (rows i x = 1 ∨ rows i x = -1) ∧ ∀ j : Fin 4, j ≠ i → rows j x = 0)
    (hauto : ∀ h : ZMod (u + 1), (∑ i : Fin 4, ∑ x : ZMod (u + 1), rows i x * rows i (x + h)) =
      if h = 0 then ((u + 1 : ℕ) : ℝ) else 0) :
    ∃ M, Hadamard.IsHadamard' (n := (u + 1) * (q + 1)) M := by
  let s : ℕ := (q + 1) / 4
  have hs : 4 * s = q + 1 := by omega
  have : NeZero s := ⟨by omega⟩
  have : NeZero (u + 1) := ⟨Nat.succ_ne_zero u⟩
  obtain ⟨N, hN_pm, hN_orth⟩ := paley_circ4 hq hq8 hs
  have hres := seberry_yamada_of_circ4 rows hdisj hauto N hN_pm hN_orth
  have hord : 4 * ((u + 1) * s) = (u + 1) * (q + 1) := by
    rw [← hs]; ring
  rwa [hord] at hres

end

theorem main : H1 → H2 → H3 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2.H1 := by
  intro h1 h2 h3 k hk_odd hk2 h
  rcases h with (((hD1 | hD2 | hD3 | hD4) | hD5) | hD6 | hD7 | hD8 | hD9)
  · rcases hD1 with ⟨q, t, hq, hq4, hk4⟩
    rw [hk4]
    exact family_D1 hq hq4
  · rcases hD2 with ⟨q, hq, hq_odd, hk_eq, hcond⟩
    subst hk_eq
    exact h1 q hq hq_odd hcond
  · rcases hD3 with ⟨q, hq, hq2, hq4, hk4⟩
    rw [hk4]
    exact family_D3 hq hq2 hq4
  · rcases hD4 with ⟨q, u, hq, hq8, hk4, rows, hdisj, hauto⟩
    rw [hk4]
    exact family_D4 hq hq8 rows hdisj hauto
  · rcases hD5 with ⟨m, hm8, hk4⟩
    rw [hk4]
    exact h2.1 m hm8
  · rcases hD6 with ⟨q, r, hq, hq4, hk4⟩
    rw [hk4]
    exact family_D6 hq hq4
  · subst hD7
    exact h2.2
  · exact h3 k hk_odd hk2 (Or.inl hD8)
  · exact h3 k hk_odd hk2 (Or.inr hD9)

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R2_H1_R1
