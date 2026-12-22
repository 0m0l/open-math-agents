import OMAReductions.R_arxiv_2506_06463_R1

/-!
# Structural reduction of arxiv-2506.06463.R1.H2 (upper bound for exceptional matrices, n ≥ 3)

Credit: @para1lel

This reduction decomposes the upper bound of Anderson and O'Dorney's Conjecture 1.2 for `n ≥ 3`
into four strictly narrower, non-overlapping pieces, while proving the structural bridges
unconditionally:

1. **Eigenvalue max-norm (Gershgorin) bound and shift surjection** (`abs_int_root_le_dim_mul`,
   `card_intEigen_le_mul_singular`, `intEigen_bound_of_singular`):
   Every matrix in the `T`-box whose rational characteristic polynomial has a rational root
   possesses an integer eigenvalue `k` with `|k| ≤ n * T`, so `B = k I - A` is a singular
   integer matrix in the `(n + 1) * T`-box. Thus Katznelson's upper bound for singular matrices
   (`H1`, a known theorem containing no Galois theory) controls the entire rational-eigenvalue
   contribution at scale `T ^ (n ^ 2 - n + 1) * log T`.
2. **Gauss-lemma monic integer factorization** (`exists_monic_int_factor_of_reducible`):
   Every remaining reducible characteristic polynomial factors in `ℤ[X]` as a product of two
   monic integer polynomials of degree at least `2` (hence `4 ≤ n`, with one factor of degree
   at most `n / 2`). In particular this branch is empty for `n = 3`.
3. **Discriminant-Vandermonde theorem and alternating Galois group classification**
   (`discr_map_of_monic`, `discr_prod_X_sub_C`, `isSquare_discr_of_gal_le_alternating`):
   For a monic irreducible characteristic polynomial `p` of an integer matrix `A`, the polynomial
   discriminant `A.charpoly.discr` equals the square of the Vandermonde determinant of the roots
   of `p` in its splitting field. If the Galois group acts by even permutations, Galois
   invariance forces the Vandermonde determinant into `ℚ`, making `A.charpoly.discr` a square
   in `ℤ`. This eliminates Galois groups from the alternating-group branch (`H3`).
4. **Degree-3 group classification** (`isSquare_discr_of_deg_three_exceptional`):
   For `n = 3`, any irreducible exceptional cubic has Galois group of order dividing `6`,
   divisible by `3`, and not equal to `6`, hence of order `3`; every element has odd order and
   therefore even sign, forcing `IsSquare A.charpoly.discr`. Thus for `n = 3` both `H2` and `H4`
   are empty, and `H1` together with `H3` already settle the `3 × 3` upper bound.
-/

namespace OMA.R_arxiv_2506_06463_R1_H2_R1

open OMA.S_arxiv_2506_06463 OMA.R_arxiv_2506_06463_R1 Polynomial

/-- Katznelson's upper bound: the number of singular `n × n` integer matrices with entries in
`[-T, T]` is `O_n(T ^ (n ^ 2 - n) * log T)` for every `n ≥ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(B i j : ℝ)| ≤ T) ∧ B.det = 0} : ℝ) ≤
          C * (T ^ (n ^ 2 - n) * Real.log T)

/-- Higher-degree reducible integer factorizations: for `n ≥ 4`, the number of `n × n` integer
matrices in `[-T, T]` whose characteristic polynomial factors in `ℤ[X]` into monic factors of
degrees `d` and `n - d` with `2 ≤ d ≤ n / 2` is `O_n(scale n T)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
            2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g} : ℝ) ≤
          C * scale n T

/-- Alternating-group / square-discriminant branch: for `n ≥ 3`, the number of `n × n` integer
matrices in `[-T, T]` with irreducible rational characteristic polynomial and square integer
discriminant `A.charpoly.discr` is `O_n(scale n T)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
          IsSquare A.charpoly.discr} : ℝ) ≤
          C * scale n T

/-- Non-alternating proper transitive Galois groups: for `n ≥ 4`, the number of exceptional
`n × n` integer matrices in `[-T, T]` with irreducible rational characteristic polynomial and
non-square integer discriminant is `O_n(scale n T)`. -/
def H4 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧
          Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
          ¬ IsSquare A.charpoly.discr ∧
          Exceptional A} : ℝ) ≤
          C * scale n T

/-! ### Part 1: Rational-root integrality, Gershgorin bound, and shift surjection -/

/-- Any rational root of the characteristic polynomial of an integer matrix is an integer root
of its integer characteristic polynomial. -/
theorem exists_int_root_of_rat_root {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {r : ℚ}
    (hr : (A.map (fun x : ℤ => (x : ℚ))).charpoly.IsRoot r) :
    ∃ k : ℤ, A.charpoly.IsRoot k := by
  have hmap : (A.map (fun x : ℤ => (x : ℚ))).charpoly = A.charpoly.map (Int.castRingHom ℚ) :=
    Matrix.charpoly_map A (Int.castRingHom ℚ)
  have hr' : (A.charpoly.map (Int.castRingHom ℚ)).IsRoot r := hmap ▸ hr
  have haeval : aeval r A.charpoly = 0 := by
    rw [aeval_def, ← eval_map]
    exact hr'
  obtain ⟨k, hk⟩ := RingHom.mem_rangeS.mp
    (isInteger_of_is_root_of_monic (Matrix.charpoly_monic A) haeval)
  have hk' : (k : ℚ) = r := by simpa using hk
  have hzero := hr'.eq_zero
  rw [← hk', eval_intCast_map, Int.cast_id] at hzero
  exact ⟨k, by simpa [IsRoot.def] using hzero⟩

/-- Gershgorin max-norm eigenvalue bound: every integer eigenvalue `k` of an `n × n` integer
matrix with entries in `[-T, T]` satisfies `|k| ≤ n * T`. -/
theorem abs_int_root_le_dim_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (T : ℝ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ T) {k : ℤ} (hk : A.charpoly.IsRoot k) :
    |(k : ℝ)| ≤ (n : ℝ) * T := by
  have hdet : (Matrix.scalar (Fin n) k - A).det = 0 := (charpoly_isRoot_iff A k).mp hk
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hne_exists : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i1, hi1⟩ := hne_exists
  obtain ⟨i0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i => (v i).natAbs) ⟨i1, Finset.mem_univ i1⟩
  have hv0_pos : 0 < (v i0).natAbs :=
    lt_of_lt_of_le (Int.natAbs_pos.mpr hi1) (hmax i1 (Finset.mem_univ i1))
  have hv0_real_pos : (0 : ℝ) < |(v i0 : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hv0_pos
  have hrow : k * v i0 = ∑ j : Fin n, A i0 j * v j := by
    have h0 := congrFun hMv i0
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, Pi.zero_apply, sub_eq_zero] at h0
    simpa [Matrix.mulVec, dotProduct] using h0
  have hrowR : (k : ℝ) * (v i0 : ℝ) = ∑ j : Fin n, (A i0 j : ℝ) * (v j : ℝ) := by
    exact_mod_cast hrow
  have hbound : |(k : ℝ)| * |(v i0 : ℝ)| ≤ (n : ℝ) * T * |(v i0 : ℝ)| := by
    rw [← abs_mul, hrowR]
    calc |∑ j : Fin n, (A i0 j : ℝ) * (v j : ℝ)|
        ≤ ∑ j : Fin n, |(A i0 j : ℝ) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |(A i0 j : ℝ)| * |(v j : ℝ)| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _j : Fin n, T * |(v i0 : ℝ)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hle_v : |(v j : ℝ)| ≤ |(v i0 : ℝ)| := by
            rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
            exact_mod_cast hmax j (Finset.mem_univ j)
          exact mul_le_mul (hA i0 j) hle_v (abs_nonneg _)
            ((abs_nonneg _).trans (hA i0 j))
      _ = (n : ℝ) * T * |(v i0 : ℝ)| := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  exact le_of_mul_le_mul_right hbound hv0_real_pos

/-- Shift surjection: the matrices in the `T`-box with an integer eigenvalue are covered by
`(k, B) ↦ k I - B` for `k ∈ [-⌊n T⌋, ⌊n T⌋]` and singular `B` in the `(n + 1) T`-box. -/
theorem card_intEigen_le_mul_singular {n : ℕ} (T : ℝ) (hT : 0 ≤ T) :
    Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
        (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} ≤
      (2 * ⌊(n : ℝ) * T⌋₊ + 1) *
        Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(B i j : ℝ)| ≤ ((n : ℝ) + 1) * T) ∧ B.det = 0} := by
  have hfE : {A : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k}.Finite :=
    (finite_box n T).subset fun _ h => h.1
  have hfS : {B : Matrix (Fin n) (Fin n) ℤ |
      (∀ i j, |(B i j : ℝ)| ≤ ((n : ℝ) + 1) * T) ∧ B.det = 0}.Finite :=
    (finite_box n (((n : ℝ) + 1) * T)).subset fun _ h => h.1
  have hE : Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} = hfE.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfE]
    exact Nat.card_coe_set_eq _
  have hS : Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
      (∀ i j, |(B i j : ℝ)| ≤ ((n : ℝ) + 1) * T) ∧ B.det = 0} = hfS.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfS]
    exact Nat.card_coe_set_eq _
  rw [hE, hS]
  let N : ℕ := ⌊(n : ℝ) * T⌋₊
  let K : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let φ : ℤ × Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ :=
    fun x => Matrix.scalar (Fin n) x.1 - x.2
  have hsub : hfE.toFinset ⊆ (K ×ˢ hfS.toFinset).image φ := by
    intro A hA
    obtain ⟨hAbox, k, hk⟩ := hfE.mem_toFinset.mp hA
    have hk_abs : |(k : ℝ)| ≤ (n : ℝ) * T := abs_int_root_le_dim_mul A T hAbox hk
    have hk_natAbs : k.natAbs ≤ N := by
      apply Nat.le_floor
      have hcast : (k.natAbs : ℝ) = |(k : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      rw [hcast]
      exact hk_abs
    have hk_mem : k ∈ K := by
      rw [Finset.mem_Icc]
      exact int_bounds hk_natAbs
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.scalar (Fin n) k - A
    have hB_det : B.det = 0 := (charpoly_isRoot_iff A k).mp hk
    have hB_box : ∀ i j, |(B i j : ℝ)| ≤ ((n : ℝ) + 1) * T := by
      intro i j
      have hentry : B i j = (if i = j then k else 0) - A i j := by
        show (Matrix.scalar (Fin n) k - A) i j = _
        rw [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      rw [hentry, Int.cast_sub]
      have hdiag : |((if i = j then k else 0 : ℤ) : ℝ)| ≤ (n : ℝ) * T := by
        split_ifs
        · exact hk_abs
        · simp only [Int.cast_zero, abs_zero]
          positivity
      calc |((if i = j then k else 0 : ℤ) : ℝ) - (A i j : ℝ)|
          ≤ |((if i = j then k else 0 : ℤ) : ℝ)| + |(A i j : ℝ)| := abs_sub _ _
        _ ≤ (n : ℝ) * T + T := add_le_add hdiag (hAbox i j)
        _ = ((n : ℝ) + 1) * T := by ring
    have hB_mem : B ∈ hfS.toFinset := hfS.mem_toFinset.mpr ⟨hB_box, hB_det⟩
    refine Finset.mem_image.mpr ⟨(k, B), Finset.mem_product.mpr ⟨hk_mem, hB_mem⟩, ?_⟩
    show Matrix.scalar (Fin n) k - (Matrix.scalar (Fin n) k - A) = A
    abel
  have hK_card : K.card = 2 * N + 1 := by
    simp only [K, Int.card_Icc]
    omega
  calc hfE.toFinset.card
      ≤ ((K ×ˢ hfS.toFinset).image φ).card := Finset.card_le_card hsub
    _ ≤ (K ×ˢ hfS.toFinset).card := Finset.card_image_le
    _ = K.card * hfS.toFinset.card := Finset.card_product _ _
    _ = (2 * N + 1) * hfS.toFinset.card := by rw [hK_card]

/-- Katznelson's singular-matrix upper bound (`H1`) implies the `O_n(scale n T)` upper bound for
all matrices with an integer eigenvalue. -/
theorem intEigen_bound_of_H1 (h1 : H1) {n : ℕ} (hn : 3 ≤ n) :
    ∃ C T₀ : ℝ, 0 < C ∧ 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) ≤
          C * scale n T := by
  obtain ⟨C, T₀, hC, hT₀, hsing⟩ := h1 n hn
  let T₁ : ℝ := max T₀ ((n : ℝ) + 1)
  have hT₁_gt1 : 1 < T₁ := lt_of_lt_of_le hT₀ (le_max_left _ _)
  let C₁ : ℝ := 2 * C * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ (n ^ 2 - n)
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, T₁, hC₁_pos, hT₁_gt1, fun T hT => ?_⟩
  have hT_gt1 : 1 < T := lt_of_lt_of_le hT₁_gt1 hT
  have hT_nonneg : 0 ≤ T := by linarith
  have hT_ge_n1 : (n : ℝ) + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hR_ge_T₀ : T₀ ≤ ((n : ℝ) + 1) * T := by
    have hT_ge_T₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
    have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  have hshift :
      (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) ≤
        ((2 * (⌊(n : ℝ) * T⌋₊ : ℝ) + 1) *
          (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(B i j : ℝ)| ≤ ((n : ℝ) + 1) * T) ∧ B.det = 0} : ℝ)) := by
    exact_mod_cast card_intEigen_le_mul_singular (n := n) T hT_nonneg
  have hfl : (2 * (⌊(n : ℝ) * T⌋₊ : ℝ) + 1) ≤ (2 * (n : ℝ) + 1) * T := by
    have h1' : (⌊(n : ℝ) * T⌋₊ : ℝ) ≤ (n : ℝ) * T := Nat.floor_le (by positivity)
    linarith
  have hlog_le : Real.log (((n : ℝ) + 1) * T) ≤ 2 * Real.log T := by
    have hprod_le : ((n : ℝ) + 1) * T ≤ T ^ 2 := by nlinarith
    have hlog1 : Real.log (((n : ℝ) + 1) * T) ≤ Real.log (T ^ 2) :=
      Real.log_le_log (by positivity) hprod_le
    rw [Real.log_pow] at hlog1
    simpa using hlog1
  have hlog_nonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hsing_T := hsing (((n : ℝ) + 1) * T) hR_ge_T₀
  have hpow_eq :
      T * (T ^ (n ^ 2 - n)) = T ^ (n ^ 2 - n + 1) :=
    (pow_succ' T (n ^ 2 - n)).symm
  calc (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
          (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ)
      ≤ (2 * (⌊(n : ℝ) * T⌋₊ : ℝ) + 1) *
          (Nat.card {B : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(B i j : ℝ)| ≤ ((n : ℝ) + 1) * T) ∧ B.det = 0} : ℝ) := hshift
    _ ≤ ((2 * (n : ℝ) + 1) * T) *
          (C * ((((n : ℝ) + 1) * T) ^ (n ^ 2 - n) * Real.log (((n : ℝ) + 1) * T))) := by
        exact mul_le_mul hfl hsing_T (Nat.cast_nonneg _) (by positivity)
    _ ≤ ((2 * (n : ℝ) + 1) * T) *
          (C * ((((n : ℝ) + 1) * T) ^ (n ^ 2 - n) * (2 * Real.log T))) := by
        gcongr
    _ = C₁ * scale n T := by
        unfold scale C₁
        rw [mul_pow, ← hpow_eq]
        ring

/-! ### Part 2: Gauss-lemma monic integer factorization for reducible polynomials -/

/-- If the rational characteristic polynomial of an `n × n` integer matrix (`n ≥ 3`) is reducible
and has no rational root, then `4 ≤ n` and `A.charpoly` factors in `ℤ[X]` into two monic factors
of degrees `d` and `n - d` with `2 ≤ d` and `2 * d ≤ n`. -/
theorem exists_monic_int_factor_of_reducible {n : ℕ} (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hred : ¬ Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly)
    (hno : ∀ k : ℤ, ¬ A.charpoly.IsRoot k) :
    4 ≤ n ∧ ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
      2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g := by
  have hmonic : A.charpoly.Monic := Matrix.charpoly_monic A
  have hdeg : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmap : (A.map (fun x : ℤ => (x : ℚ))).charpoly = A.charpoly.map (Int.castRingHom ℚ) :=
    Matrix.charpoly_map A (Int.castRingHom ℚ)
  have hredZ : ¬ Irreducible A.charpoly := by
    rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive]
    rwa [← hmap]
  have hnotUnit : ¬ IsUnit A.charpoly := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hredZ
  push Not at hredZ
  obtain ⟨u0, v0, huv0, hu0_nu, hv0_nu⟩ := hredZ hnotUnit
  have hlc : u0.leadingCoeff * v0.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← huv0, hmonic.leadingCoeff]
  have hlc_cases : (u0.leadingCoeff = 1 ∧ v0.leadingCoeff = 1) ∨
      (u0.leadingCoeff = -1 ∧ v0.leadingCoeff = -1) := by
    have hu1 : u0.leadingCoeff = 1 ∨ u0.leadingCoeff = -1 :=
      Int.eq_one_or_neg_one_of_mul_eq_one hlc
    rcases hu1 with h1 | h1
    · left; refine ⟨h1, ?_⟩; rw [h1, one_mul] at hlc; exact hlc
    · right; refine ⟨h1, ?_⟩; rw [h1] at hlc; linarith
  obtain ⟨u, v, hu_m, hv_m, huv, hu_nu, hv_nu⟩ :
      ∃ u v : ℤ[X], u.Monic ∧ v.Monic ∧ A.charpoly = u * v ∧ ¬ IsUnit u ∧ ¬ IsUnit v := by
    rcases hlc_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u0, v0, h1, h2, huv0, hu0_nu, hv0_nu⟩
    · refine ⟨-u0, -v0, ?_, ?_, ?_, ?_, ?_⟩
      · show (-u0).leadingCoeff = 1; rw [leadingCoeff_neg, h1]; norm_num
      · show (-v0).leadingCoeff = 1; rw [leadingCoeff_neg, h2]; norm_num
      · rw [neg_mul_neg]; exact huv0
      · simpa using hu0_nu
      · simpa using hv0_nu
  have hdeg_ge2 : ∀ w : ℤ[X], w.Monic → ¬ IsUnit w → w ∣ A.charpoly → 2 ≤ w.natDegree := by
    intro w hwm hwnu hwdvd
    by_contra hlt
    have hle1 : w.natDegree ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hw1 : w = 1 := Polynomial.eq_one_of_monic_natDegree_zero hwm h0
      exact hwnu (hw1 ▸ isUnit_one)
    · have hw_eq : w = X + C (w.coeff 0) := by
        ext j
        cases j with
        | zero => simp
        | succ j =>
          cases j with
          | zero =>
            change w.coeff 1 = (X + C (w.coeff 0)).coeff 1
            have hw1 : w.coeff 1 = 1 := by rw [← h1, coeff_natDegree, hwm.leadingCoeff]
            rw [hw1, coeff_add, coeff_X_one, Polynomial.coeff_C_succ, add_zero]
          | succ k =>
            have hgt : w.natDegree < k + 2 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, coeff_add,
              coeff_X_of_ne_one (by omega : k + 2 ≠ 1), Polynomial.coeff_C_succ, add_zero]
      have hroot_w : w.IsRoot (-w.coeff 0) := by
        rw [IsRoot.def, hw_eq]
        simp
      obtain ⟨q, hq⟩ := hwdvd
      have hroot_A : A.charpoly.IsRoot (-w.coeff 0) := by
        rw [IsRoot.def, hq, eval_mul, hroot_w.eq_zero, zero_mul]
      exact hno (-w.coeff 0) hroot_A
  have hu2 : 2 ≤ u.natDegree := hdeg_ge2 u hu_m hu_nu ⟨v, huv⟩
  have hv2 : 2 ≤ v.natDegree := hdeg_ge2 v hv_m hv_nu ⟨u, by rw [mul_comm]; exact huv⟩
  have hsum : u.natDegree + v.natDegree = n := by
    rw [← hu_m.natDegree_mul hv_m, ← huv, hdeg]
  refine ⟨by omega, ?_⟩
  by_cases hle : 2 * u.natDegree ≤ n
  · exact ⟨u, v, hu_m, hv_m, hu2, hle, huv⟩
  · exact ⟨v, u, hv_m, hu_m, hv2, by omega, by rw [mul_comm]; exact huv⟩

/-! ### Part 3: Discriminant equals Vandermonde square and Galois-even implies square discriminant -/

/-- A ring homomorphism into a nontrivial commutative ring preserves the discriminant of a monic
polynomial. -/
theorem discr_map_of_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) :
    (f.map φ).discr = φ f.discr := by
  by_cases h0 : f.natDegree = 0
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf h0
    subst hf1
    rw [Polynomial.map_one, ← C_1, Polynomial.discr_C, ← C_1, Polynomial.discr_C, map_one]
  · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero h0
    have hdeg_pos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hpos
    have hfm : (f.map φ).Monic := hf.map φ
    have hdeg_eq : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
    have hdeg_pos' : 0 < (f.map φ).degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (hdeg_eq ▸ hpos)
    have hR := Polynomial.resultant_deriv hdeg_pos
    have hS := Polynomial.resultant_deriv hdeg_pos'
    rw [hf.leadingCoeff, mul_one] at hR
    rw [hfm.leadingCoeff, mul_one, hdeg_eq] at hS
    have hres_map :
        (f.map φ).resultant (f.map φ).derivative f.natDegree (f.natDegree - 1) =
          φ (f.resultant f.derivative f.natDegree (f.natDegree - 1)) := by
      rw [Polynomial.derivative_map, Polynomial.resultant_map_map]
    rw [hS, hR, map_mul, map_pow, map_neg, map_one] at hres_map
    have hsign_sq :
        ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
          ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) = 1 := by
      rw [← mul_pow]
      simp
    calc (f.map φ).discr
        = ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
            (((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) * (f.map φ).discr) := by
          rw [← mul_assoc, hsign_sq, one_mul]
      _ = ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
            (((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) * φ f.discr) := by
          rw [hres_map]
      _ = φ f.discr := by
          rw [← mul_assoc, hsign_sq, one_mul]

private lemma sum_fin_sub (n : ℕ) :
    ∑ i : Fin n, (n - 1 - i.1) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
    have hrew : (∑ i : Fin m, (m - (i.1 + 1))) = ∑ i : Fin m, (m - 1 - i.1) :=
      Finset.sum_congr rfl fun i _ => by omega
    rw [hrew, ih]
    have h2 : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by rw [Nat.add_sub_cancel]; ring⟩
    have h2' : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    have hmul : 2 * m + m * (m - 1) = (m + 1) * m := by
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega

/-- The number of strictly ordered pairs `(i, j)` in `Fin n` equals `n * (n - 1) / 2`. -/
private lemma sum_card_Ioi_fin (n : ℕ) :
    ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  have hcard : ∀ i : Fin n, (Finset.Ioi i).card = n - 1 - i.1 := by
    intro i
    have hbij : (Finset.Ioi i).card = (Finset.Ioo i.1 n).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ioi, Finset.mem_Ioo] at hj ⊢
        exact ⟨hj, j.2⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro m hm
        simp only [Finset.mem_Ioo] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_Ioi.mpr hm.1, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  simp_rw [hcard]
  exact sum_fin_sub n

/-- Product of all ordered root differences equals `(-1) ^ (n*(n-1)/2)` times the square of the
Vandermonde determinant. -/
private lemma prod_erase_sub_eq_sign_mul_vandermonde_sq {K : Type*} [CommRing K] {n : ℕ}
    (α : Fin n → K) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      (-1 : K) ^ (n * (n - 1) / 2) * (Matrix.vandermonde α).det ^ 2 := by
  have hsplit : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.erase i, (α i - α j)) =
        (∏ j ∈ Finset.Ioi i, (α i - α j)) * (∏ j ∈ Finset.Iio i, (α i - α j)) := by
    intro i
    have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]
      constructor
      · intro hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2
      exact lt_asymm hj1 hj2
    rw [hunion, Finset.prod_union hdisj]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  have hpart1 :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j)) =
        (-1 : K) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) := by
    have hneg : ∀ i : Fin n,
        (∏ j ∈ Finset.Ioi i, (α i - α j)) =
          (-1 : K) ^ (Finset.Ioi i).card * (∏ j ∈ Finset.Ioi i, (α j - α i)) := by
      intro i
      have hterm : ∀ j ∈ Finset.Ioi i, α i - α j = (-1 : K) * (α j - α i) := by
        intro j _; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    simp_rw [hneg]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]
  have hpart2 :
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (α i - α j)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (⟨x.2, x.1⟩ : (i : Fin n) × Fin n)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and]
        at hx ⊢
      exact hx
    · intro x _ y _ h
      cases x; cases y
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hy
      exact ⟨⟨y.2, y.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mpr hy⟩, rfl⟩
    · intro x _
      rfl
  rw [hpart1, hpart2, Matrix.det_vandermonde]
  ring

/-- The discriminant of a monic split polynomial `∏ i : Fin n, (X - C (α i))` over a field
equals the square of the Vandermonde determinant of its roots `α`. -/
theorem discr_prod_X_sub_C {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (α : Fin n → K) :
    (∏ i : Fin n, (X - C (α i))).discr = (Matrix.vandermonde α).det ^ 2 := by
  let P : K[X] := ∏ i : Fin n, (X - C (α i))
  have hmonic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hdeg_pos : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hres_deriv := Polynomial.resultant_deriv hdeg_pos
  rw [hmonic.leadingCoeff, mul_one, hdeg] at hres_deriv
  have hres_prod :
      P.resultant P.derivative n (n - 1) =
        ∏ i : Fin n, P.derivative.eval (α i) := by
    have hlc : ∏ i : Fin n, (X - C (α i)).leadingCoeff ≠ (0 : K) := by
      simp
    have hderiv_deg : P.derivative.natDegree ≤ n - 1 := by
      rw [← hdeg]
      exact Polynomial.natDegree_derivative_le P
    have h1 := Polynomial.resultant_prod_left (Finset.univ : Finset (Fin n))
      (fun i => X - C (α i)) P.derivative (n - 1) hlc hderiv_deg
    change P.resultant P.derivative P.natDegree (n - 1) = _ at h1
    rw [hdeg] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hdeg1 : (X - C (α i)).natDegree = 1 := Polynomial.natDegree_X_sub_C _
    rw [hdeg1]
    have hpow := Polynomial.resultant_X_sub_C_pow_left (α i) P.derivative 1 (n - 1) hderiv_deg
    rwa [pow_one, pow_one] at hpow
  have heval_deriv : ∀ i : Fin n,
      P.derivative.eval (α i) = ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    intro i
    have hd : P.derivative =
        ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (X - C (α j)) := by
      unfold P
      rw [Polynomial.derivative_prod_finset]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [hd, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single i]
    · rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun j _ => by simp
    · intro k _ hki
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩) (by simp)
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hprod_eval :
      (∏ i : Fin n, P.derivative.eval (α i)) =
        (-1 : K) ^ (n * (n - 1) / 2) * (Matrix.vandermonde α).det ^ 2 := by
    simp_rw [heval_deriv]
    exact prod_erase_sub_eq_sign_mul_vandermonde_sq α
  rw [hres_prod, hprod_eval] at hres_deriv
  have hsign_sq :
      ((-1 : K) ^ (n * (n - 1) / 2)) * ((-1 : K) ^ (n * (n - 1) / 2)) = 1 := by
    rw [← mul_pow]; simp
  calc P.discr
      = ((-1 : K) ^ (n * (n - 1) / 2)) *
          (((-1 : K) ^ (n * (n - 1) / 2)) * P.discr) := by
        rw [← mul_assoc, hsign_sq, one_mul]
    _ = ((-1 : K) ^ (n * (n - 1) / 2)) *
          (((-1 : K) ^ (n * (n - 1) / 2)) * (Matrix.vandermonde α).det ^ 2) := by
        rw [← hres_deriv]
    _ = (Matrix.vandermonde α).det ^ 2 := by
        rw [← mul_assoc, hsign_sq, one_mul]

/-- An integer that is a square in `ℚ` is already a square in `ℤ`. -/
theorem isSquare_int_of_rat_sq {d : ℤ} {q : ℚ} (hq : (d : ℚ) = q ^ 2) : IsSquare d := by
  have hmul : (d : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
    calc (d : ℚ) * (q.den : ℚ) ^ 2 = q ^ 2 * (q.den : ℚ) ^ 2 := by rw [hq]
      _ = (q * (q.den : ℚ)) ^ 2 := by ring
      _ = (q.num : ℚ) ^ 2 := by rw [Rat.mul_den_eq_num]
  have hint : d * (q.den : ℤ) ^ 2 = q.num ^ 2 := by exact_mod_cast hmul
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
    refine ⟨d.natAbs, ?_⟩
    have hna := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hna
    linarith
  have hcop : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) := (q.reduced.pow_left 2).pow_right 2
  have hden2_eq : q.den ^ 2 = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd (dvd_refl _)
  have hden1 : q.den = 1 := by nlinarith [q.pos]
  rw [hden1] at hint
  simp only [Nat.cast_one, one_pow, mul_one] at hint
  exact ⟨q.num, by rw [hint, sq]⟩

open Classical in
/-- Over any field `F` of characteristic zero, if a monic irreducible polynomial `p : F[X]` of
positive degree has Galois group acting by even permutations on its roots, then `p.discr` is a
square in `F`. -/
theorem isSquare_discr_of_gal_le_alternating {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (hn : 1 ≤ n) (p : F[X]) (hmonic : p.Monic) (hdeg : p.natDegree = n)
    (hirr : Irreducible p)
    [Fact ((p.map (algebraMap F p.SplittingField)).Splits)]
    (heven : ∀ σ : p.Gal,
      Equiv.Perm.sign (Polynomial.Gal.galActionHom p p.SplittingField σ) = 1) :
    IsSquare p.discr := by
  have hsep : p.Separable := hirr.separable
  have : IsGalois F p.SplittingField := IsGalois.of_separable_splitting_field hsep
  have hcard : Fintype.card (p.rootSet p.SplittingField) = n := by
    refine (Fintype.card_congr (Equiv.refl _)).trans ?_
    rw [Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits p), hdeg]
  let e : Fin n ≃ p.rootSet p.SplittingField := (Fintype.equivFinOfCardEq hcard).symm
  let α : Fin n → p.SplittingField := fun i => (e i : p.SplittingField)
  have hroots_eq : p.map (algebraMap F p.SplittingField) = ∏ i : Fin n, (X - C (α i)) := by
    have hsp : p.map (algebraMap F p.SplittingField) =
        ((p.map (algebraMap F p.SplittingField)).roots.map (fun r => X - C r)).prod :=
      (SplittingField.splits p).eq_prod_roots_of_monic
        (hmonic.map (algebraMap F p.SplittingField))
    have hnodup : (p.map (algebraMap F p.SplittingField)).roots.Nodup :=
      Polynomial.nodup_roots hsep.map
    have htoFinset : (p.map (algebraMap F p.SplittingField)).roots =
        (p.map (algebraMap F p.SplittingField)).roots.toFinset.val :=
      (Multiset.dedup_eq_self.mpr hnodup).symm.trans (Multiset.toFinset_val _).symm
    refine hsp.trans ?_
    rw [htoFinset]
    change (∏ r ∈ (p.map (algebraMap F p.SplittingField)).roots.toFinset, (X - C r)) =
      ∏ i : Fin n, (X - C (α i))
    refine (Finset.prod_bij (fun i _ => α i) ?_ ?_ ?_ ?_).symm
    · intro i _
      have hi : α i ∈ p.rootSet p.SplittingField := (e i).2
      simpa [Polynomial.rootSet, Polynomial.aroots] using hi
    · intro i _ j _ hij
      exact e.injective (Subtype.ext hij)
    · intro r hr
      have hr' : r ∈ p.rootSet p.SplittingField := by
        simpa [Polynomial.rootSet, Polynomial.aroots] using hr
      exact ⟨e.symm ⟨r, hr'⟩, Finset.mem_univ _, by simp [α]⟩
    · intro _ _; rfl
  let δ : p.SplittingField := (Matrix.vandermonde α).det
  have hdiscr_eq : algebraMap F p.SplittingField p.discr = δ ^ 2 := by
    have hd2 : (p.map (algebraMap F p.SplittingField)).discr =
        algebraMap F p.SplittingField p.discr :=
      discr_map_of_monic (algebraMap F p.SplittingField) hmonic
    rw [← hd2, hroots_eq]
    exact discr_prod_X_sub_C hn α
  have hfixed : ∀ ϕ : p.SplittingField ≃ₐ[F] p.SplittingField, ϕ δ = δ := by
    intro ϕ
    let σ : p.Gal := Polynomial.Gal.restrict p p.SplittingField ϕ
    let π : Equiv.Perm (Fin n) :=
      Equiv.permCongr e.symm (Polynomial.Gal.galActionHom p p.SplittingField σ)
    have hα_act : ∀ i : Fin n, ϕ (α i) = α (π i) := by
      intro i
      have hact := Polynomial.Gal.galActionHom_restrict p p.SplittingField ϕ (e i)
      simp only [α, π, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      exact hact.symm
    have hvand_map : (Matrix.vandermonde α).map ϕ.toRingHom =
        (Matrix.vandermonde α).submatrix π id := by
      ext i j
      simp only [Matrix.map_apply, Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq,
        map_pow]
      exact congrArg (· ^ (j : ℕ)) (hα_act i)
    have hdet_map : ϕ δ = (Equiv.Perm.sign π : p.SplittingField) * δ := by
      show ϕ.toRingHom (Matrix.vandermonde α).det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hvand_map, Matrix.det_permute]
    have hsign1 : Equiv.Perm.sign π = 1 := by
      rw [Equiv.Perm.sign_permCongr]
      exact heven σ
    rw [hdet_map, hsign1]
    simp
  have hbot : δ ∈ (⊥ : IntermediateField F p.SplittingField) :=
    (IsGalois.mem_bot_iff_fixed δ).mpr hfixed
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hbot
  refine ⟨q, ?_⟩
  apply (algebraMap F p.SplittingField).injective
  rw [hdiscr_eq, map_mul, hq, sq]

/-! ### Part 4: Degree-3 group classification -/

open Classical in
/-- Over any field of characteristic zero, an irreducible monic cubic whose Galois group is not
isomorphic to `S_3` has Galois group of order `3`, hence contained in `A_3`, so its discriminant
is a square. -/
theorem isSquare_discr_of_deg_three_field {F : Type*} [Field F] [CharZero F]
    (p : F[X]) (hmonic : p.Monic) (hdeg : p.natDegree = 3)
    (hirr : Irreducible p) (hA : ¬ Nonempty (p.Gal ≃* Equiv.Perm (Fin 3))) :
    IsSquare p.discr := by
  have : Fact ((p.map (algebraMap F p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have hdvd3 : 3 ∣ Nat.card p.Gal := by
    have h := Polynomial.Gal.prime_degree_dvd_card hirr (by rw [hdeg]; exact Nat.prime_three)
    rwa [hdeg] at h
  have hcard_roots : Fintype.card (p.rootSet p.SplittingField) = 3 := by
    refine (Fintype.card_congr (Equiv.refl _)).trans ?_
    rw [Polynomial.card_rootSet_eq_natDegree hirr.separable (SplittingField.splits p), hdeg]
  have hle6 : Nat.card p.Gal ≤ 6 := by
    have hinj := Polynomial.Gal.galActionHom_injective p p.SplittingField
    have h1 := Nat.card_le_card_of_injective _ hinj
    have hcard_nat : Nat.card (p.rootSet p.SplittingField) = 3 := by
      rw [Nat.card_eq_fintype_card, hcard_roots]
    rw [Nat.card_perm, hcard_nat] at h1
    simpa [Nat.factorial] using h1
  have hpos : 0 < Nat.card p.Gal := Nat.card_pos
  have hne6 : Nat.card p.Gal ≠ 6 := by
    intro h6
    let e : p.rootSet p.SplittingField ≃ Fin 3 := Fintype.equivFinOfCardEq hcard_roots
    have hcard_gal : Fintype.card p.Gal = 6 := by
      rw [← Nat.card_eq_fintype_card]
      exact h6
    have hcard_perm : Fintype.card (Equiv.Perm (p.rootSet p.SplittingField)) = 6 := by
      rw [Fintype.card_perm, hcard_roots]
      decide
    have hinj := Polynomial.Gal.galActionHom_injective p p.SplittingField
    have hbij : Function.Bijective (Polynomial.Gal.galActionHom p p.SplittingField) :=
      (Fintype.bijective_iff_injective_and_card (Polynomial.Gal.galActionHom p p.SplittingField)).mpr
        ⟨hinj, hcard_gal.trans hcard_perm.symm⟩
    let eq1 : p.Gal ≃* Equiv.Perm (p.rootSet p.SplittingField) := MulEquiv.ofBijective _ hbij
    let eq2 : Equiv.Perm (p.rootSet p.SplittingField) ≃* Equiv.Perm (Fin 3) :=
      { toEquiv := Equiv.permCongr e
        map_mul' := fun σ τ => by ext x; simp }
    exact hA ⟨eq1.trans eq2⟩
  have hcard3 : Nat.card p.Gal = 3 := by
    rcases hdvd3 with ⟨m, hm⟩
    omega
  refine isSquare_discr_of_gal_le_alternating (by decide : 1 ≤ 3) p hmonic hdeg hirr fun σ => ?_
  have hpow3 : σ ^ 3 = 1 := by
    have h := pow_card_eq_one' (x := σ)
    rwa [hcard3] at h
  have hsign3 : (Equiv.Perm.sign (Polynomial.Gal.galActionHom p p.SplittingField σ)) ^ 3 = 1 := by
    have h := congrArg (fun g => Equiv.Perm.sign (Polynomial.Gal.galActionHom p p.SplittingField g))
      hpow3
    simpa [map_pow, map_one] using h
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Polynomial.Gal.galActionHom p p.SplittingField σ))
    with h1 | hneg
  · exact h1
  · rw [hneg] at hsign3
    have hval := congrArg Units.val hsign3
    norm_num at hval

/-- For `n = 3`, any exceptional integer matrix with irreducible rational characteristic
polynomial has square integer discriminant. -/
theorem isSquare_discr_of_deg_three_exceptional (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hirr : Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly)
    (hA : Exceptional A) :
    IsSquare A.charpoly.discr := by
  let p : ℚ[X] := (A.map (fun x : ℤ => (x : ℚ))).charpoly
  have hmonic : p.Monic := Matrix.charpoly_monic _
  have hdeg : p.natDegree = 3 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨q, hq⟩ := isSquare_discr_of_deg_three_field p hmonic hdeg hirr hA
  have hmap : p = A.charpoly.map (Int.castRingHom ℚ) :=
    Matrix.charpoly_map A (Int.castRingHom ℚ)
  have hd : p.discr = (A.charpoly.discr : ℚ) := by
    rw [hmap]
    exact discr_map_of_monic (Int.castRingHom ℚ) (Matrix.charpoly_monic A)
  exact isSquare_int_of_rat_sq (by rw [← hd, hq, sq])

/-! ### Part 5: Finite-box union counting and main assembly -/

private lemma nat_card_subset_union_two {α : Type*} {U A B : Set α} (hU : U.Finite)
    (hAU : A ⊆ U) (hBU : B ⊆ U) {S : Set α} (hS : S ⊆ A ∪ B) :
    Nat.card S ≤ Nat.card A + Nat.card B := by
  have hA : A.Finite := hU.subset hAU
  have hB : B.Finite := hU.subset hBU
  have hAB : (A ∪ B).Finite := hA.union hB
  have hSf : S.Finite := hAB.subset hS
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact (Set.ncard_le_ncard hS hAB).trans (Set.ncard_union_le A B)

private lemma nat_card_subset_union_four {α : Type*} {U A B C D : Set α} (hU : U.Finite)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U) (hDU : D ⊆ U)
    {S : Set α} (hS : S ⊆ (A ∪ B) ∪ (C ∪ D)) :
    Nat.card S ≤ Nat.card A + Nat.card B + Nat.card C + Nat.card D := by
  have h1 := nat_card_subset_union_two hU (Set.union_subset hAU hBU) (Set.union_subset hCU hDU) hS
  have h2 := nat_card_subset_union_two hU hAU hBU (Set.Subset.rfl : A ∪ B ⊆ A ∪ B)
  have h3 := nat_card_subset_union_two hU hCU hDU (Set.Subset.rfl : C ∪ D ⊆ C ∪ D)
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_06463_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  obtain ⟨C₁, T₁, hC₁, hT₁, hB₁⟩ := intEigen_bound_of_H1 h1 hn
  obtain ⟨C₃, T₃, hC₃, hT₃, hB₃⟩ := h3 n hn
  by_cases hn3 : n = 3
  · subst hn3
    refine ⟨C₁ + C₃, max T₁ T₃, by positivity, lt_of_lt_of_le hT₁ (le_max_left _ _), fun T hT => ?_⟩
    have hS_sub :
        {A : Matrix (Fin 3) (Fin 3) ℤ | (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A} ⊆
          {A : Matrix (Fin 3) (Fin 3) ℤ |
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} ∪
          {A : Matrix (Fin 3) (Fin 3) ℤ |
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            IsSquare A.charpoly.discr} := by
      rintro A ⟨hAbox, hAexc⟩
      by_cases hirr : Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly
      · exact Or.inr ⟨hAbox, hirr, isSquare_discr_of_deg_three_exceptional A hirr hAexc⟩
      · left
        refine ⟨hAbox, ?_⟩
        by_contra hno
        push Not at hno
        have h4 := (exists_monic_int_factor_of_reducible (by decide : 3 ≤ 3) A hirr hno).1
        omega
    have hcard :
        exceptionalCount 3 T ≤
          Nat.card {A : Matrix (Fin 3) (Fin 3) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} +
          Nat.card {A : Matrix (Fin 3) (Fin 3) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            IsSquare A.charpoly.discr} :=
      nat_card_subset_union_two (finite_box 3 T) (fun _ h => h.1) (fun _ h => h.1) hS_sub
    have hcardR :
        (exceptionalCount 3 T : ℝ) ≤
          (Nat.card {A : Matrix (Fin 3) (Fin 3) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) +
          (Nat.card {A : Matrix (Fin 3) (Fin 3) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            IsSquare A.charpoly.discr} : ℝ) := by
      exact_mod_cast hcard
    have hb1 := hB₁ T (le_trans (le_max_left _ _) hT)
    have hb3 := hB₃ T (le_trans (le_max_right _ _) hT)
    linarith
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨C₂, T₂, hC₂, hT₂, hB₂⟩ := h2 n hn4
    obtain ⟨C₄, T₄, hC₄, hT₄, hB₄⟩ := h4 n hn4
    let T_max : ℝ := max (max T₁ T₂) (max T₃ T₄)
    have hT_gt1 : 1 < T_max :=
      lt_of_lt_of_le hT₁ (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨C₁ + C₂ + C₃ + C₄, T_max, by positivity, hT_gt1, fun T hT => ?_⟩
    have hS_sub :
        {A : Matrix (Fin n) (Fin n) ℤ | (∀ i j, |(A i j : ℝ)| ≤ T) ∧ Exceptional A} ⊆
          ({A : Matrix (Fin n) (Fin n) ℤ |
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} ∪
           {A : Matrix (Fin n) (Fin n) ℤ |
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
              2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g}) ∪
          ({A : Matrix (Fin n) (Fin n) ℤ |
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            IsSquare A.charpoly.discr} ∪
           {A : Matrix (Fin n) (Fin n) ℤ |
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            ¬ IsSquare A.charpoly.discr ∧
            Exceptional A}) := by
      rintro A ⟨hAbox, hAexc⟩
      by_cases hirr : Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly
      · right
        by_cases hsq : IsSquare A.charpoly.discr
        · exact Or.inl ⟨hAbox, hirr, hsq⟩
        · exact Or.inr ⟨hAbox, hirr, hsq, hAexc⟩
      · left
        by_cases hroot : ∃ k : ℤ, A.charpoly.IsRoot k
        · exact Or.inl ⟨hAbox, hroot⟩
        · push Not at hroot
          exact Or.inr ⟨hAbox, (exists_monic_int_factor_of_reducible hn A hirr hroot).2⟩
    have hcard :
        exceptionalCount n T ≤
          Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} +
          Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
              2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g} +
          Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            IsSquare A.charpoly.discr} +
          Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            ¬ IsSquare A.charpoly.discr ∧
            Exceptional A} :=
      nat_card_subset_union_four (finite_box n T)
        (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1) hS_sub
    have hcardR :
        (exceptionalCount n T : ℝ) ≤
          (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧ ∃ k : ℤ, A.charpoly.IsRoot k} : ℝ) +
          (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧
              2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ n ∧ A.charpoly = f * g} : ℝ) +
          (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            IsSquare A.charpoly.discr} : ℝ) +
          (Nat.card {A : Matrix (Fin n) (Fin n) ℤ //
            (∀ i j, |(A i j : ℝ)| ≤ T) ∧
            Irreducible (A.map (fun x : ℤ => (x : ℚ))).charpoly ∧
            ¬ IsSquare A.charpoly.discr ∧
            Exceptional A} : ℝ) := by
      exact_mod_cast hcard
    have hb1 := hB₁ T (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
    have hb2 := hB₂ T (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
    have hb3 := hB₃ T (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT)
    have hb4 := hB₄ T (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT)
    linarith

end OMA.R_arxiv_2506_06463_R1_H2_R1
