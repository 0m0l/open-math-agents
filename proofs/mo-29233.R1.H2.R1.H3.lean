import OMAReductions.R_mo_29233_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_mo_29233_R1_H2_R1.H3`: Andrews Theorem 4.1 polynomial decomposition (`polyB, polyD, polyE, polyF`),
palindromicity and reciprocity, Section 4 head-coefficient positivity via finite Jacobi Triple Product and
telescoping `PowerSeries ℤ` identities, Section 5 saddle-point existence, consecutive polynomial ratios,
and Section 10 small-`j` / large-`j` / borderline / remainder bounds (`Dtilde, Etilde, Ftilde`).
-/

noncomputable section

namespace WangMod1

open Polynomial Finset BigOperators Complex Real

-- ### Part 1: Borwein product and mod-3 decomposition

def borProd (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ range n, (1 - X ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2))

def polyABC : ℕ → Polynomial ℤ × Polynomial ℤ × Polynomial ℤ
  | 0 => (1, 0, 0)
  | n + 1 =>
    let (a, b, c) := polyABC n
    ( (1 + X ^ (2 * n + 1)) * a + X ^ (n + 1) * b + X ^ (n + 1) * c,
      X ^ n * a + (1 + X ^ (2 * n + 1)) * b - X ^ (n + 1) * c,
      X ^ n * a - X ^ n * b + (1 + X ^ (2 * n + 1)) * c )

def polyA (n : ℕ) : Polynomial ℤ := (polyABC n).1
def polyB (n : ℕ) : Polynomial ℤ := (polyABC n).2.1
def polyC (n : ℕ) : Polynomial ℤ := (polyABC n).2.2

lemma polyA_zero : polyA 0 = 1 := rfl
lemma polyB_zero : polyB 0 = 0 := rfl
lemma polyC_zero : polyC 0 = 0 := rfl

lemma polyA_succ (n : ℕ) :
    polyA (n + 1) = (1 + X ^ (2 * n + 1)) * polyA n + X ^ (n + 1) * polyB n + X ^ (n + 1) * polyC n := rfl

lemma polyB_succ (n : ℕ) :
    polyB (n + 1) = X ^ n * polyA n + (1 + X ^ (2 * n + 1)) * polyB n - X ^ (n + 1) * polyC n := rfl

lemma polyC_succ (n : ℕ) :
    polyC (n + 1) = X ^ n * polyA n - X ^ n * polyB n + (1 + X ^ (2 * n + 1)) * polyC n := rfl

lemma borProd_eq_ABC (n : ℕ) :
    borProd n = (polyA n).comp (X ^ 3) - X * (polyB n).comp (X ^ 3) - X ^ 2 * (polyC n).comp (X ^ 3) := by
  induction n with
  | zero => simp [borProd, polyA_zero, polyB_zero, polyC_zero]
  | succ n ih =>
    rw [borProd, prod_range_succ, ← borProd, ih, polyA_succ, polyB_succ, polyC_succ]
    simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, one_comp]
    have h1 : ((X : Polynomial ℤ) ^ 3) ^ (2 * n + 1) = X ^ (6 * n + 3) := by
      rw [← pow_mul]; congr 1; ring
    have h2 : ((X : Polynomial ℤ) ^ 3) ^ (n + 1) = X ^ (3 * n + 3) := by
      rw [← pow_mul]; congr 1
    have h3 : ((X : Polynomial ℤ) ^ 3) ^ n = X ^ (3 * n) := by rw [← pow_mul]
    rw [h1, h2, h3]
    have e1 : (X : Polynomial ℤ) ^ (3 * n + 1) = X * X ^ (3 * n) := by rw [pow_succ']
    have e2 : (X : Polynomial ℤ) ^ (3 * n + 2) = X ^ 2 * X ^ (3 * n) := by
      rw [← pow_add]; congr 1; ring
    have e3 : (X : Polynomial ℤ) ^ (3 * n + 3) = X ^ 3 * X ^ (3 * n) := by
      rw [← pow_add]; congr 1; ring
    have e4 : (X : Polynomial ℤ) ^ (6 * n + 3) = X ^ 3 * X ^ (3 * n) * X ^ (3 * n) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    rw [e1, e2, e3, e4]
    ring

lemma coeff_comp_X_pow_three (p : Polynomial ℤ) (k : ℕ) :
    (p.comp (X ^ 3)).coeff k = if 3 ∣ k then p.coeff (k / 3) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, coeff_add, hp, hq, coeff_add]
    split_ifs <;> ring
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h1 : k = 3 * n <;> by_cases h2 : 3 ∣ k <;> by_cases h3 : n = k / 3
    · rw [if_pos h1, if_pos h2, if_pos h3]
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · rw [if_neg h1, if_pos h2, if_neg h3]
    · rw [if_neg h1, if_neg h2]
    · rw [if_neg h1, if_neg h2]

lemma borProd_coeff_mod3_one (n m : ℕ) :
    (borProd n).coeff (3 * m + 1) = -(polyB n).coeff m := by
  rw [borProd_eq_ABC, coeff_sub, coeff_sub, coeff_X_mul, coeff_X_pow_mul']
  have h1 : ¬ 3 ∣ (3 * m + 1) := by omega
  have h2 : 3 ∣ (3 * m) := ⟨m, rfl⟩
  rw [coeff_comp_X_pow_three, if_neg h1, coeff_comp_X_pow_three, if_pos h2]
  have hm : 3 * m / 3 = m := by omega
  rw [hm]
  split_ifs with hlt
  · rw [coeff_comp_X_pow_three, if_neg (by omega : ¬ 3 ∣ (3 * m + 1 - 2))]; ring
  · ring

lemma borProd_coeff_mod3_two (n m : ℕ) :
    (borProd n).coeff (3 * m + 2) = -(polyC n).coeff m := by
  rw [borProd_eq_ABC, coeff_sub, coeff_sub, coeff_X_mul, coeff_X_pow_mul']
  have h1 : ¬ 3 ∣ (3 * m + 2) := by omega
  have h2 : ¬ 3 ∣ (3 * m + 1) := by omega
  have h3 : 3 ∣ (3 * m) := ⟨m, rfl⟩
  rw [coeff_comp_X_pow_three, if_neg h1, coeff_comp_X_pow_three, if_neg h2,
    if_pos (by omega : 2 ≤ 3 * m + 2), show 3 * m + 2 - 2 = 3 * m by omega,
    coeff_comp_X_pow_three, if_pos h3, show 3 * m / 3 = m by omega]
  ring

-- ### Part 2: Palindromicity of `borProd n` and `polyB n` vs `polyC n`

lemma poly_eq_of_aeval_eq_Ioo {p q : Polynomial ℤ}
    (h : ∀ x : ℝ, 0 < x → x < 1 → aeval x p = aeval x q) : p = q := by
  have hsub : (p - q).map (algebraMap ℤ ℝ) = 0 := by
    by_contra hne
    have hinf : Set.Infinite (Set.Ioo (0 : ℝ) 1) := Set.Ioo_infinite (by norm_num)
    have hsub_roots : Set.Ioo (0 : ℝ) 1 ⊆ ((p - q).map (algebraMap ℤ ℝ)).roots.toFinset := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, Polynomial.map_sub,
        eval_sub]
      have hx' := h x hx.1 hx.2
      simp only [aeval_def, eval₂_eq_eval_map] at hx'
      linarith
    exact hinf (((p - q).map (algebraMap ℤ ℝ)).roots.toFinset.finite_toSet.subset hsub_roots)
  have h0 : p - q = 0 := by
    ext i
    have := congr_arg (fun r => r.coeff i) hsub
    simp only [coeff_map, coeff_zero, eq_intCast] at this
    exact Int.cast_eq_zero.mp this
  exact sub_eq_zero.mp h0

lemma coeff_reciprocal_of_aeval_Ioo {p q : Polynomial ℤ} {d : ℕ}
    (hpdeg : p.natDegree ≤ d)
    (hrec : ∀ x : ℝ, 0 < x → x < 1 → x ^ d * aeval x⁻¹ p = aeval x q)
    (k : ℕ) (hk : k ≤ d) :
    q.coeff k = p.coeff (d - k) := by
  let r : Polynomial ℤ := ∑ i ∈ range (d + 1), monomial (d - i) (p.coeff i)
  have hr_eq : r = q := by
    apply poly_eq_of_aeval_eq_Ioo
    intro x hx0 hx1
    have hx : x ≠ 0 := ne_of_gt hx0
    rw [← hrec x hx0 hx1]
    simp only [r, map_sum, aeval_monomial, eq_intCast, aeval_eq_sum_range' (Nat.lt_succ_of_le hpdeg),
      zsmul_eq_mul, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [inv_pow, mul_left_comm, ← zpow_natCast x d, ← zpow_natCast x i, ← div_eq_mul_inv,
      ← zpow_sub₀ hx, ← zpow_natCast x (d - i)]
    congr 2; omega
  rw [← hr_eq]
  simp only [r, finsetSum_coeff, coeff_monomial]
  rw [sum_eq_single (d - k)]
  · simp [Nat.sub_sub_self hk]
  · intro b hb hne
    have hb' : b ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hb)
    rw [if_neg (by omega)]
  · intro hmem; exact absurd (mem_range.mpr (by omega)) hmem

lemma borProd_natDegree_le (n : ℕ) : (borProd n).natDegree ≤ 3 * n ^ 2 := by
  induction n with
  | zero => simp [borProd]
  | succ n ih =>
    rw [borProd, prod_range_succ, ← borProd]
    have h1 : ((1 - (X : Polynomial ℤ) ^ (3 * n + 1)) * (1 - X ^ (3 * n + 2))).natDegree ≤ 6 * n + 3 := by
      calc _ ≤ (1 - (X : Polynomial ℤ) ^ (3 * n + 1)).natDegree + (1 - (X : Polynomial ℤ) ^ (3 * n + 2)).natDegree :=
            natDegree_mul_le
        _ ≤ (3 * n + 1) + (3 * n + 2) := by
            gcongr
            · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
            · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        _ = 6 * n + 3 := by ring
    exact (natDegree_mul_le.trans (add_le_add ih h1)).trans (by nlinarith)

lemma borProd_palindromic (n k : ℕ) (hk : k ≤ 3 * n ^ 2) :
    (borProd n).coeff (3 * n ^ 2 - k) = (borProd n).coeff k := by
  symm
  apply coeff_reciprocal_of_aeval_Ioo (borProd_natDegree_le n) _ k hk
  intro x hx0 _
  have hx : x ≠ 0 := ne_of_gt hx0
  simp only [borProd, map_prod, map_mul, map_sub, map_one, map_pow, aeval_X]
  have hsum : ∀ m : ℕ, 3 * m ^ 2 = ∑ j ∈ range m, (6 * j + 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm => rw [sum_range_succ, ← ihm]; ring
  rw [hsum n, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have h1 : x ^ (6 * j + 3) = x ^ (3 * j + 1) * x ^ (3 * j + 2) := by rw [← pow_add]; congr 1; ring
  rw [h1, inv_pow, inv_pow]
  have hne1 : x ^ (3 * j + 1) ≠ 0 := pow_ne_zero _ hx
  have hne2 : x ^ (3 * j + 2) ≠ 0 := pow_ne_zero _ hx
  field_simp [hne1, hne2]
  ring

lemma borProd_nonpos_of_polyB_nonneg (n : ℕ)
    (hB : ∀ m : ℕ, 0 ≤ (polyB n).coeff m) :
    ∀ k ≤ 3 * n ^ 2, ¬ 3 ∣ k → (borProd n).coeff k ≤ 0 := by
  intro k hk hndiv
  have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · have hk' : k = 3 * (k / 3) + 1 := by omega
    rw [hk', borProd_coeff_mod3_one]
    linarith [hB (k / 3)]
  · rw [← borProd_palindromic n k hk]
    have h3 : 3 * n ^ 2 - k = 3 * ((3 * n ^ 2 - k) / 3) + 1 := by omega
    rw [h3, borProd_coeff_mod3_one]
    linarith [hB ((3 * n ^ 2 - k) / 3)]

-- ### Part 3: Andrews Theorem 4.1 via exact 3-term recurrence and Gosper certificate

section Andrews

variable {K : Type*} [Field K]

def qfac (q : K) (s m : ℕ) : K :=
  ∏ k ∈ range m, (1 - q ^ (s * (k + 1)))

lemma qfac_zero (q : K) (s : ℕ) : qfac q s 0 = 1 := by simp [qfac]

lemma qfac_succ (q : K) (s m : ℕ) : qfac q s (m + 1) = qfac q s m * (1 - q ^ (s * (m + 1))) := by
  simp [qfac, prod_range_succ]

lemma qfac_ne_zero (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (s m : ℕ) (hs : s ≠ 0) :
    qfac q s m ≠ 0 :=
  prod_ne_zero_iff.mpr fun k _ => reg _ (Nat.mul_ne_zero hs (Nat.succ_ne_zero k))

def andrewsA (q : K) (n j : ℕ) : K :=
  if 3 * j ≤ n then
    if n = 0 then 1
    else q ^ (3 * j ^ 2) * (1 - q ^ (2 * n)) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j) * qfac q 3 (2 * j) * qfac q 3 j)
  else 0

def andrewsB (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 ≤ n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 2) + q ^ (n + 1) - q ^ (n + 3 * j + 2)) *
      qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

def andrewsC (q : K) (n j : ℕ) : K :=
  if 3 * j + 1 ≤ n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q ^ (3 * j + 1) + q ^ n - q ^ (n + 3 * j + 2)) *
      qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

/-- Shifted Gosper certificate: `gTerm q n 0 = 0`, and for `k ≥ 1` with `3*k ≤ n`,
    corresponds to `G(n, k-1, q)`. -/
def gTerm (q : K) (n k : ℕ) : K :=
  if 1 ≤ k ∧ 3 * k ≤ n then
    - q ^ (3 * k ^ 2 + n - 3 * k) * qfac q 3 (n - k - 1) * qfac q 1 (3 * k) /
      (qfac q 1 (n - 3 * k) * qfac q 3 (2 * k - 1) * qfac q 3 k)
  else 0

lemma andrewsB_step (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) (hn : 2 ≤ n) :
    andrewsB q n j =
      q ^ (n - 1) * andrewsA q (n - 1) j +
      (1 + q ^ (2 * n - 1)) * andrewsB q (n - 1) j -
      q ^ n * andrewsC q (n - 1) j := by
  have hF3 : ∀ m, qfac q 3 m ≠ 0 := fun m => qfac_ne_zero q reg 3 m (by decide)
  have hF1 : ∀ m, qfac q 1 m ≠ 0 := fun m => qfac_ne_zero q reg 1 m (by decide)
  by_cases h1 : 3 * j + 1 ≤ n
  · by_cases h2 : 3 * j + 1 ≤ n - 1
    · -- Generic case: 3*j + 2 ≤ n
      simp only [andrewsB, andrewsA, andrewsC, if_pos h1, if_pos h2,
        if_pos (by omega : 3 * j ≤ n - 1), if_neg (by omega : n - 1 ≠ 0)]
      set r := n - 1 - 3 * j - 1
      have hsub1 : n - j - 1 = (n - 1 - j - 1) + 1 := by omega
      have hsub2 : n - 3 * j - 1 = r + 1 := by omega
      have hsub3 : n - 1 - 3 * j = r + 1 := by omega
      rw [hsub1, hsub2, hsub3, qfac_succ q 3 (n - 1 - j - 1), qfac_succ q 1 r, qfac_succ q 3 (2 * j)]
      rw [show 3 * (n - 1 - j - 1 + 1) = 3 * n - 3 * j - 3 by omega,
          show 1 * (r + 1) = r + 1 by omega,
          show 3 * (2 * j + 1) = 6 * j + 3 by omega]
      set a := q ^ (3 * j ^ 2)
      set b := q ^ (3 * j)
      set c := q ^ (r + 1)
      have p_q : q ^ (3 * j ^ 2 + 3 * j) = a * b := by rw [pow_add]
      have p_n1 : q ^ (n - 1) = b * c := by symm; rw [← pow_add]; congr 1; omega
      have p_n : q ^ n = q * b * c := by symm; rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
      have p_n_1 : q ^ (n + 1) = q ^ 2 * b * c := by symm; rw [mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
      have p_2n2 : q ^ (2 * (n - 1)) = b ^ 2 * c ^ 2 := by
        symm; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      have p_2n1 : q ^ (2 * n - 1) = q * b ^ 2 * c ^ 2 := by
        symm; rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']; congr 1; omega
      have p_3j1 : q ^ (3 * j + 1) = q * b := by rw [pow_succ']
      have p_3j2 : q ^ (3 * j + 2) = q ^ 2 * b := by rw [pow_add, mul_comm]
      have p_n3j2 : q ^ (n + 3 * j + 2) = q ^ 3 * b ^ 2 * c := by
        symm; rw [mul_assoc, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have p_n1_3j2 : q ^ (n - 1 + 3 * j + 2) = q ^ 2 * b ^ 2 * c := by
        symm; rw [mul_assoc, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have p_3n3j3 : q ^ (3 * n - 3 * j - 3) = b ^ 2 * c ^ 3 := by
        symm; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      have p_6j3 : q ^ (6 * j + 3) = q ^ 3 * b ^ 2 := by
        symm; rw [← pow_mul, ← pow_add]; congr 1; omega
      have p_n1_1 : q ^ (n - 1 + 1) = q * b * c := by rw [show n - 1 + 1 = n by omega]; exact p_n
      have hdn1 : 1 - c ≠ 0 := reg _ (by omega)
      have hdn2 : 1 - q ^ 3 * b ^ 2 ≠ 0 := by rw [← p_6j3]; exact reg _ (by omega)
      rw [p_q, p_n1, p_n, p_n_1, p_2n2, p_2n1, p_3j1, p_3j2, p_n3j2, p_n1_3j2, p_3n3j3, p_6j3, p_n1_1]
      clear_value a b c
      have hdn2' : 1 - b ^ 2 * q ^ 3 ≠ 0 := by rwa [mul_comm]
      have hF1a := hF1 r; have hF1b := hF1 (3 * j)
      have hF3a := hF3 (n - 1 - j - 1); have hF3b := hF3 (2 * j); have hF3c := hF3 j
      field_simp
      ring
    · -- Boundary case: 3*j + 1 = n
      have hnj : n = 3 * j + 1 := by omega
      simp only [andrewsB, andrewsA, andrewsC, if_pos h1, if_neg h2,
        if_pos (by omega : 3 * j ≤ n - 1), if_neg (by omega : n - 1 ≠ 0)]
      have e1 : n - 3 * j - 1 = 0 := by omega
      have e2 : n - 1 - 3 * j = 0 := by omega
      have e3 : n - j - 1 = 2 * j := by omega
      have e4 : n - 1 - j - 1 = 2 * j - 1 := by omega
      rw [e1, e2, e3, qfac_zero]
      by_cases hj : j = 0
      · omega
      · have h2j : 2 * j = (2 * j - 1) + 1 := by omega
        have h2j_succ : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (3 * (2 * j))) := by
          conv_lhs => rw [h2j]
          rw [qfac_succ]; congr 3; omega
        rw [qfac_succ q 3 (2 * j), h2j_succ, e4]
        set a := q ^ (3 * j ^ 2)
        set b := q ^ (3 * j)
        have p1 : q ^ (3 * j ^ 2 + 3 * j) = a * b := by rw [pow_add]
        have p2 : q ^ (n - 1) = b := by congr 1; omega
        have p3 : q ^ (2 * (n - 1)) = b ^ 2 := by symm; rw [← pow_mul]; congr 1; omega
        have p4 : q ^ (3 * j + 2) = q ^ 2 * b := by rw [pow_add, mul_comm]
        have p5 : q ^ (n + 1) = q ^ 2 * b := by rw [show n + 1 = 3 * j + 2 by omega]; exact p4
        have p6 : q ^ (n + 3 * j + 2) = q ^ 3 * b ^ 2 := by symm; rw [← pow_mul, ← pow_add]; congr 1; omega
        have p7 : q ^ (3 * (2 * j)) = b ^ 2 := by symm; rw [← pow_mul]; congr 1; omega
        have p8 : q ^ (3 * (2 * j + 1)) = q ^ 3 * b ^ 2 := by symm; rw [← pow_mul, ← pow_add]; congr 1; omega
        have hdn1 : 1 - q ^ 3 * b ^ 2 ≠ 0 := by rw [← p8]; exact reg _ (by omega)
        have hdn2 : 1 - b ^ 2 ≠ 0 := by rw [← p7]; exact reg _ (by omega)
        rw [p1, p2, p3, p4, p5, p6, p7, p8]
        clear_value a b
        have hdn1' : 1 - b ^ 2 * q ^ 3 ≠ 0 := by rwa [mul_comm]
        have hF1b := hF1 (3 * j); have hF3a := hF3 (2 * j - 1); have hF3c := hF3 j
        field_simp
        ring
  · -- Case 3*j + 1 > n: all terms vanish
    simp only [andrewsB, andrewsA, andrewsC, if_neg h1,
      if_neg (by omega : ¬ 3 * j + 1 ≤ n - 1), if_neg (by omega : ¬ 3 * j ≤ n - 1)]
    ring

lemma andrewsC_step (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) (hn : 2 ≤ n) :
    andrewsC q n j =
      q ^ (n - 1) * andrewsA q (n - 1) j -
      q ^ (n - 1) * andrewsB q (n - 1) j +
      (1 + q ^ (2 * n - 1)) * andrewsC q (n - 1) j := by
  have hF3 : ∀ m, qfac q 3 m ≠ 0 := fun m => qfac_ne_zero q reg 3 m (by decide)
  have hF1 : ∀ m, qfac q 1 m ≠ 0 := fun m => qfac_ne_zero q reg 1 m (by decide)
  by_cases h1 : 3 * j + 1 ≤ n
  · by_cases h2 : 3 * j + 1 ≤ n - 1
    · simp only [andrewsB, andrewsA, andrewsC, if_pos h1, if_pos h2,
        if_pos (by omega : 3 * j ≤ n - 1), if_neg (by omega : n - 1 ≠ 0)]
      set r := n - 1 - 3 * j - 1
      have hsub1 : n - j - 1 = (n - 1 - j - 1) + 1 := by omega
      have hsub2 : n - 3 * j - 1 = r + 1 := by omega
      have hsub3 : n - 1 - 3 * j = r + 1 := by omega
      rw [hsub1, hsub2, hsub3, qfac_succ q 3 (n - 1 - j - 1), qfac_succ q 1 r, qfac_succ q 3 (2 * j)]
      rw [show 3 * (n - 1 - j - 1 + 1) = 3 * n - 3 * j - 3 by omega,
          show 1 * (r + 1) = r + 1 by omega,
          show 3 * (2 * j + 1) = 6 * j + 3 by omega]
      set a := q ^ (3 * j ^ 2)
      set b := q ^ (3 * j)
      set c := q ^ (r + 1)
      have p_q : q ^ (3 * j ^ 2 + 3 * j) = a * b := by rw [pow_add]
      have p_n1 : q ^ (n - 1) = b * c := by symm; rw [← pow_add]; congr 1; omega
      have p_n : q ^ n = q * b * c := by symm; rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
      have p_n1_1 : q ^ (n - 1 + 1) = q * b * c := by rw [show n - 1 + 1 = n by omega]; exact p_n
      have p_2n2 : q ^ (2 * (n - 1)) = b ^ 2 * c ^ 2 := by
        symm; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      have p_2n1 : q ^ (2 * n - 1) = q * b ^ 2 * c ^ 2 := by
        symm; rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']; congr 1; omega
      have p_3j1 : q ^ (3 * j + 1) = q * b := by rw [pow_succ']
      have p_3j2 : q ^ (3 * j + 2) = q ^ 2 * b := by rw [pow_add, mul_comm]
      have p_n3j2 : q ^ (n + 3 * j + 2) = q ^ 3 * b ^ 2 * c := by
        symm; rw [mul_assoc, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have p_n1_3j2 : q ^ (n - 1 + 3 * j + 2) = q ^ 2 * b ^ 2 * c := by
        symm; rw [mul_assoc, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have p_3n3j3 : q ^ (3 * n - 3 * j - 3) = b ^ 2 * c ^ 3 := by
        symm; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      have p_6j3 : q ^ (6 * j + 3) = q ^ 3 * b ^ 2 := by
        symm; rw [← pow_mul, ← pow_add]; congr 1; omega
      have hdn1 : 1 - c ≠ 0 := reg _ (by omega)
      have hdn2 : 1 - q ^ 3 * b ^ 2 ≠ 0 := by rw [← p_6j3]; exact reg _ (by omega)
      rw [p_q, p_n1, p_n, p_n1_1, p_2n2, p_2n1, p_3j1, p_3j2, p_n3j2, p_n1_3j2, p_3n3j3, p_6j3]
      clear_value a b c
      have hdn2' : 1 - b ^ 2 * q ^ 3 ≠ 0 := by rwa [mul_comm]
      have hF1a := hF1 r; have hF1b := hF1 (3 * j)
      have hF3a := hF3 (n - 1 - j - 1); have hF3b := hF3 (2 * j); have hF3c := hF3 j
      field_simp
      ring
    · have hnj : n = 3 * j + 1 := by omega
      simp only [andrewsB, andrewsA, andrewsC, if_pos h1, if_neg h2,
        if_pos (by omega : 3 * j ≤ n - 1), if_neg (by omega : n - 1 ≠ 0)]
      have e1 : n - 3 * j - 1 = 0 := by omega
      have e2 : n - 1 - 3 * j = 0 := by omega
      have e3 : n - j - 1 = 2 * j := by omega
      have e4 : n - 1 - j - 1 = 2 * j - 1 := by omega
      rw [e1, e2, e3, qfac_zero]
      by_cases hj : j = 0
      · omega
      · have h2j : 2 * j = (2 * j - 1) + 1 := by omega
        have h2j_succ : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (3 * (2 * j))) := by
          conv_lhs => rw [h2j]
          rw [qfac_succ]; congr 3; omega
        rw [qfac_succ q 3 (2 * j), h2j_succ, e4]
        set a := q ^ (3 * j ^ 2)
        set b := q ^ (3 * j)
        have p1 : q ^ (3 * j ^ 2 + 3 * j) = a * b := by rw [pow_add]
        have p2 : q ^ (n - 1) = b := by congr 1; omega
        have p3 : q ^ (2 * (n - 1)) = b ^ 2 := by symm; rw [← pow_mul]; congr 1; omega
        have p4 : q ^ (3 * j + 1) = q * b := by rw [pow_succ']
        have p5 : q ^ n = q * b := by rw [hnj]; exact p4
        have p6 : q ^ (n + 3 * j + 2) = q ^ 3 * b ^ 2 := by symm; rw [← pow_mul, ← pow_add]; congr 1; omega
        have p7 : q ^ (3 * (2 * j)) = b ^ 2 := by symm; rw [← pow_mul]; congr 1; omega
        have p8 : q ^ (3 * (2 * j + 1)) = q ^ 3 * b ^ 2 := by symm; rw [← pow_mul, ← pow_add]; congr 1; omega
        have hdn1 : 1 - q ^ 3 * b ^ 2 ≠ 0 := by rw [← p8]; exact reg _ (by omega)
        have hdn2 : 1 - b ^ 2 ≠ 0 := by rw [← p7]; exact reg _ (by omega)
        rw [p1, p2, p3, p4, p5, p6, p7, p8]
        clear_value a b
        have hdn1' : 1 - b ^ 2 * q ^ 3 ≠ 0 := by rwa [mul_comm]
        have hF1b := hF1 (3 * j); have hF3a := hF3 (2 * j - 1); have hF3c := hF3 j
        field_simp
        ring
  · simp only [andrewsB, andrewsA, andrewsC, if_neg h1,
      if_neg (by omega : ¬ 3 * j + 1 ≤ n - 1), if_neg (by omega : ¬ 3 * j ≤ n - 1)]
    ring

set_option maxHeartbeats 800000 in
lemma andrewsA_step (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n j : ℕ) (hn : 2 ≤ n) :
    andrewsA q n j - ((1 + q ^ (2 * n - 1)) * andrewsA q (n - 1) j +
      q ^ n * andrewsB q (n - 1) j + q ^ n * andrewsC q (n - 1) j) =
      gTerm q n (j + 1) - gTerm q n j := by
  have hF3 : ∀ m, qfac q 3 m ≠ 0 := fun m => qfac_ne_zero q reg 3 m (by decide)
  have hF1 : ∀ m, qfac q 1 m ≠ 0 := fun m => qfac_ne_zero q reg 1 m (by decide)
  -- Split by comparison of 3*j with n, and j = 0 vs j ≥ 1
  by_cases hle : 3 * j ≤ n
  · by_cases heq : 3 * j = n
    · -- Case 3*j = n (forces j ≥ 1 since n ≥ 2)
      have hj1 : 1 ≤ j := by omega
      simp only [andrewsA, andrewsB, andrewsC, gTerm,
        if_pos hle, if_neg (by omega : n ≠ 0),
        if_neg (by omega : ¬ 3 * j ≤ n - 1),
        if_neg (by omega : ¬ 3 * j + 1 ≤ n - 1),
        if_neg (by omega : ¬ (1 ≤ j + 1 ∧ 3 * (j + 1) ≤ n)),
        if_pos (⟨hj1, hle⟩ : 1 ≤ j ∧ 3 * j ≤ n)]
      have e1 : n - 3 * j = 0 := by omega
      have e2 : n - j - 1 = 2 * j - 1 := by omega
      have e3 : 2 * j = (2 * j - 1) + 1 := by omega
      have e4 : 3 * j ^ 2 + n - 3 * j = 3 * j ^ 2 := by omega
      have h2j_succ : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (2 * n)) := by
        conv_lhs => rw [e3]
        rw [qfac_succ]; congr 3; omega
      rw [e1, e2, e4, qfac_zero, h2j_succ]
      have hdn : 1 - q ^ (2 * n) ≠ 0 := reg _ (by omega)
      have hF1b := hF1 (3 * j); have hF3a := hF3 (2 * j - 1); have hF3c := hF3 j
      field_simp
      ring
    · -- Now 3*j + 1 ≤ n
      by_cases heq1 : 3 * j + 1 = n
      · -- Case 3*j + 1 = n
        simp only [andrewsA, andrewsB, andrewsC, gTerm,
          if_pos hle, if_neg (by omega : n ≠ 0),
          if_pos (by omega : 3 * j ≤ n - 1), if_neg (by omega : n - 1 ≠ 0),
          if_neg (by omega : ¬ 3 * j + 1 ≤ n - 1),
          if_neg (by omega : ¬ (1 ≤ j + 1 ∧ 3 * (j + 1) ≤ n))]
        by_cases hj : j = 0
        · -- j = 0, n = 1 impossible since hn : 2 ≤ n
          omega
        · have hj1 : 1 ≤ j := by omega
          rw [if_pos ⟨hj1, hle⟩]
          have e1 : n - 3 * j = 1 := by omega
          have e2 : n - 1 - 3 * j = 0 := by omega
          have e3 : n - j - 1 = 2 * j := by omega
          have e4 : n - 1 - j - 1 = 2 * j - 1 := by omega
          have e5 : 2 * j = (2 * j - 1) + 1 := by omega
          have h2j_succ : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (3 * (2 * j))) := by
            conv_lhs => rw [e5]
            rw [qfac_succ]; congr 3; omega
          rw [e1, e2, e3, e4, qfac_zero, qfac_succ q 1 0, qfac_zero, one_mul, h2j_succ]
          set a := q ^ (3 * j ^ 2)
          set b := q ^ (3 * j)
          have p1 : q ^ (2 * n) = q ^ 2 * b ^ 2 := by symm; rw [← pow_mul, ← pow_add]; congr 1; omega
          have p2 : q ^ (2 * n - 1) = q * b ^ 2 := by symm; rw [← pow_mul, ← pow_succ']; congr 1; omega
          have p3 : q ^ (2 * (n - 1)) = b ^ 2 := by symm; rw [← pow_mul]; congr 1; omega
          have p4 : q ^ (3 * (2 * j)) = b ^ 2 := by symm; rw [← pow_mul]; congr 1; omega
          have p5 : q ^ (3 * j ^ 2 + n - 3 * j) = q * a := by symm; rw [← pow_succ']; congr 1; omega
          have hdn1' : 1 - q ≠ 0 := by simpa using reg 1 (by decide)
          have hdn2' : 1 - b ^ 2 ≠ 0 := by rw [← p4]; exact reg _ (by omega)
          rw [p1, p2, p3, p4, p5, show q ^ (1 * (0 + 1)) = q by simp]
          clear_value a b
          have hF1b := hF1 (3 * j); have hF3a := hF3 (2 * j - 1); have hF3c := hF3 j
          field_simp
          ring
      · -- Now 3*j + 2 ≤ n, so A(n,j), A(n-1,j), B(n-1,j), C(n-1,j) all nonzero!
        -- Subsplit on 3*(j+1) ≤ n vs 3*j + 2 = n, and j = 0 vs j ≥ 1
        -- Notice: in ALL 4 subcases, gTerm q n j = 0 when j = 0 and gTerm q n (j+1) = 0 when 3*j+2 = n!
        -- Wait: if we factor out the common factor first, all 4 subcases are TINY!
        have h3j2 : 3 * j + 2 ≤ n := by omega
        simp only [andrewsA, andrewsB, andrewsC, gTerm,
          if_pos hle, if_neg (by omega : n ≠ 0),
          if_pos (by omega : 3 * j ≤ n - 1), if_neg (by omega : n - 1 ≠ 0),
          if_pos (by omega : 3 * j + 1 ≤ n - 1)]
        have hsub_nj : n - j - 1 = (n - 1 - j - 1) + 1 := by omega
        have hsub_n3j : n - 3 * j = (n - 1 - 3 * j - 1) + 1 + 1 := by omega
        have hsub_n13j : n - 1 - 3 * j = (n - 1 - 3 * j - 1) + 1 := by omega
        set r := n - 1 - 3 * j - 1
        have hr_eq : n = 3 * j + r + 2 := by omega
        have h1_succ : qfac q 1 (n - 3 * j) = qfac q 1 r * (1 - q ^ (r + 1)) * (1 - q ^ (r + 2)) := by
          rw [hsub_n3j, qfac_succ, qfac_succ]; simp only [one_mul]
        have h2_succ : qfac q 1 (n - 1 - 3 * j) = qfac q 1 r * (1 - q ^ (r + 1)) := by
          rw [hsub_n13j, qfac_succ]; simp only [one_mul]
        have h3_succ : qfac q 3 (n - j - 1) = qfac q 3 (n - 1 - j - 1) * (1 - q ^ (3 * n - 3 * j - 3)) := by
          rw [hsub_nj, qfac_succ]; congr 3; omega
        have h4_succ : qfac q 3 (2 * j + 1) = qfac q 3 (2 * j) * (1 - q ^ (6 * j + 3)) := by
          rw [qfac_succ]; congr 3; omega
        -- Check the two boundary flags: j ≥ 1 and r ≥ 1 (since 3*(j+1) ≤ n ↔ 1 ≤ r)
        have hflag_next : (1 ≤ j + 1 ∧ 3 * (j + 1) ≤ n) ↔ 1 ≤ r := by omega
        have hflag_cur : (1 ≤ j ∧ 3 * j ≤ n) ↔ 1 ≤ j := by omega
        rw [if_congr hflag_next rfl rfl, if_congr hflag_cur rfl rfl]
        -- Helper: express gTerm q n (j+1) when 1 ≤ r and gTerm q n j when 1 ≤ j!
        have hg_next : (if 1 ≤ r then
            - q ^ (3 * (j + 1) ^ 2 + n - 3 * (j + 1)) * qfac q 3 (n - (j + 1) - 1) * qfac q 1 (3 * (j + 1)) /
              (qfac q 1 (n - 3 * (j + 1)) * qfac q 3 (2 * (j + 1) - 1) * qfac q 3 (j + 1)) else 0) =
            - q ^ (3 * j ^ 2 + 6 * j + r + 2) * (1 - q ^ r) * (1 - q ^ (3 * j + 1)) *
              (1 - q ^ (3 * j + 2)) * (1 - q ^ (3 * j + 3)) *
              qfac q 3 (n - 1 - j - 1) * qfac q 1 (3 * j) /
              (qfac q 1 r * qfac q 3 (2 * j) * (1 - q ^ (6 * j + 3)) * qfac q 3 j * (1 - q ^ (3 * j + 3))) := by
          by_cases hr1 : 1 ≤ r
          · rw [if_pos hr1]
            have e1 : n - (j + 1) - 1 = n - 1 - j - 1 := by omega
            have e2 : 3 * (j + 1) = 3 * j + 1 + 1 + 1 := by omega
            have e3 : n - 3 * (j + 1) = r - 1 := by omega
            have e4 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
            have e5 : r = (r - 1) + 1 := by omega
            have e6 : 3 * (j + 1) ^ 2 + n - 3 * (j + 1) = 3 * j ^ 2 + 6 * j + r + 2 := by
              rw [hr_eq]; zify [show 3 * (j + 1) ≤ 3 * (j + 1) ^ 2 + (3 * j + r + 2) by nlinarith]; ring
            rw [e6, e1, e3, e2, e4, qfac_succ q 1 (3 * j + 1 + 1), qfac_succ q 1 (3 * j + 1),
              qfac_succ q 1 (3 * j), qfac_succ q 3 (2 * j), qfac_succ q 3 j]
            conv_rhs => rw [e5, qfac_succ q 1 (r - 1)]
            simp only [one_mul, show r - 1 + 1 = r by omega,
              show 3 * (j + 1) = 3 * j + 3 by omega,
              show 3 * (2 * j + 1) = 6 * j + 3 by omega,
              show 3 * j + 1 + 1 = 3 * j + 2 by omega,
              show 3 * j + 2 + 1 = 3 * j + 3 by omega]
            have hd1 : 1 - q ^ r ≠ 0 := reg _ (by omega)
            have hd2 : 1 - q ^ (6 * j + 3) ≠ 0 := reg _ (by omega)
            have hd3 : 1 - q ^ (3 * j + 3) ≠ 0 := reg _ (by omega)
            have hF1a := hF1 (r - 1); have hF1b := hF1 (3 * j)
            have hF3a := hF3 (n - 1 - j - 1); have hF3b := hF3 (2 * j); have hF3c := hF3 j
            field_simp
          · rw [if_neg hr1]
            have hr0 : r = 0 := by omega
            simp [hr0]
        have hg_cur : (if 1 ≤ j then
            - q ^ (3 * j ^ 2 + n - 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
              (qfac q 1 (n - 3 * j) * qfac q 3 (2 * j - 1) * qfac q 3 j) else 0) =
            - q ^ (3 * j ^ 2 + r + 2) * (1 - q ^ (6 * j)) *
              qfac q 3 (n - 1 - j - 1) * (1 - q ^ (3 * n - 3 * j - 3)) * qfac q 1 (3 * j) /
              (qfac q 1 r * (1 - q ^ (r + 1)) * (1 - q ^ (r + 2)) * qfac q 3 (2 * j) * qfac q 3 j) := by
          by_cases hj1 : 1 ≤ j
          · rw [if_pos hj1, h1_succ, h3_succ]
            have e1 : 2 * j = (2 * j - 1) + 1 := by omega
            have e2 : 3 * j ^ 2 + n - 3 * j = 3 * j ^ 2 + r + 2 := by
              rw [hr_eq]; zify [show 3 * j ≤ 3 * j ^ 2 + (3 * j + r + 2) by nlinarith]; ring
            have h2j_succ : qfac q 3 (2 * j) = qfac q 3 (2 * j - 1) * (1 - q ^ (6 * j)) := by
              conv_lhs => rw [e1]
              rw [qfac_succ]; congr 3; omega
            rw [e2, h2j_succ]
            have hd1 : 1 - q ^ (r + 1) ≠ 0 := reg _ (by omega)
            have hd2 : 1 - q ^ (r + 2) ≠ 0 := reg _ (by omega)
            have hd3 : 1 - q ^ (6 * j) ≠ 0 := reg _ (by omega)
            have hF1a := hF1 r; have hF1b := hF1 (3 * j)
            have hF3a := hF3 (n - 1 - j - 1); have hF3b := hF3 (2 * j - 1); have hF3c := hF3 j
            field_simp
          · rw [if_neg hj1]
            have hj0 : j = 0 := by omega
            simp [hj0]
        rw [hg_next, hg_cur, h1_succ, h2_succ, h3_succ, h4_succ]
        set a := q ^ (3 * j ^ 2)
        set b := q ^ (3 * j)
        set c := q ^ r
        have p_3j2_3j : q ^ (3 * j ^ 2 + 3 * j) = a * b := by rw [pow_add]
        have p_g1 : q ^ (3 * j ^ 2 + 6 * j + r + 2) = q ^ 2 * a * b ^ 2 * c := by
          symm; rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
        have p_g2 : q ^ (3 * j ^ 2 + r + 2) = q ^ 2 * a * c := by
          symm; rw [← pow_add, ← pow_add]; congr 1; ring
        have p_n : q ^ n = q ^ 2 * b * c := by
          symm; rw [← pow_add, ← pow_add]; congr 1; omega
        have p_n1 : q ^ (n - 1) = q * b * c := by
          symm; rw [← pow_succ', ← pow_add]; congr 1; omega
        have p_n1_1 : q ^ (n - 1 + 1) = q ^ 2 * b * c := by rw [show n - 1 + 1 = n by omega]; exact p_n
        have p_2n : q ^ (2 * n) = q ^ 4 * b ^ 2 * c ^ 2 := by
          symm; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
        have p_2n1 : q ^ (2 * n - 1) = q ^ 3 * b ^ 2 * c ^ 2 := by
          symm; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
        have p_2n2 : q ^ (2 * (n - 1)) = q ^ 2 * b ^ 2 * c ^ 2 := by
          symm; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
        have p_3j1 : q ^ (3 * j + 1) = q * b := by rw [pow_succ']
        have p_3j2 : q ^ (3 * j + 2) = q ^ 2 * b := by rw [pow_add, mul_comm]
        have p_3j3 : q ^ (3 * j + 3) = q ^ 3 * b := by rw [pow_add, mul_comm]
        have p_6j : q ^ (6 * j) = b ^ 2 := by symm; rw [← pow_mul]; congr 1; ring
        have p_6j3 : q ^ (6 * j + 3) = q ^ 3 * b ^ 2 := by symm; rw [← pow_mul, ← pow_add]; congr 1; ring
        have p_r1 : q ^ (r + 1) = q * c := by rw [pow_succ']
        have p_r2 : q ^ (r + 2) = q ^ 2 * c := by rw [pow_add, mul_comm]
        have p_n1_3j2 : q ^ (n - 1 + 3 * j + 2) = q ^ 3 * b ^ 2 * c := by
          symm; rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
        have p_3n3j3 : q ^ (3 * n - 3 * j - 3) = q ^ 3 * b ^ 2 * c ^ 3 := by
          symm; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
        have hd1 : 1 - q * c ≠ 0 := by rw [← p_r1]; exact reg _ (by omega)
        have hd2 : 1 - q ^ 2 * c ≠ 0 := by rw [← p_r2]; exact reg _ (by omega)
        have hd3 : 1 - q ^ 3 * b ^ 2 ≠ 0 := by rw [← p_6j3]; exact reg _ (by omega)
        have hd4 : 1 - q ^ 3 * b ≠ 0 := by rw [← p_3j3]; exact reg _ (by omega)
        rw [p_3j2_3j, p_g1, p_g2, p_n, p_n1, p_n1_1, p_2n, p_2n1, p_2n2,
          p_3j1, p_3j2, p_3j3, p_6j, p_6j3, p_r1, p_r2, p_n1_3j2, p_3n3j3]
        clear_value a b c
        have hd1' : 1 - c * q ≠ 0 := by rwa [mul_comm]
        have hd2' : 1 - c * q ^ 2 ≠ 0 := by rwa [mul_comm]
        have hd3' : 1 - b ^ 2 * q ^ 3 ≠ 0 := by rwa [mul_comm]
        have hd4' : 1 - b * q ^ 3 ≠ 0 := by rwa [mul_comm]
        have hF1a := hF1 r; have hF1b := hF1 (3 * j)
        have hF3a := hF3 (n - 1 - j - 1); have hF3b := hF3 (2 * j); have hF3c := hF3 j
        field_simp
        ring
  · -- Case 3*j > n: every term is 0
    simp only [andrewsA, andrewsB, andrewsC, gTerm,
      if_neg hle, if_neg (by omega : ¬ 3 * j ≤ n - 1),
      if_neg (by omega : ¬ 3 * j + 1 ≤ n - 1),
      if_neg (by omega : ¬ (1 ≤ j + 1 ∧ 3 * (j + 1) ≤ n)),
      if_neg (by omega : ¬ (1 ≤ j ∧ 3 * j ≤ n))]
    ring

theorem andrews_expansion (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (n : ℕ) :
    aeval q (polyA n) = ∑ j ∈ range (n / 3 + 1), andrewsA q n j ∧
    aeval q (polyB n) = ∑ j ∈ range ((n - 1) / 3 + 1), andrewsB q n j ∧
    aeval q (polyC n) = ∑ j ∈ range ((n - 1) / 3 + 1), andrewsC q n j := by
  induction n with
  | zero =>
    simp [polyA_zero, polyB_zero, polyC_zero, andrewsA, andrewsB, andrewsC]
  | succ m ih =>
    rcases m with _ | m
    · -- n = 1
      have h1 : 1 - q ≠ 0 := by simpa using reg 1 (by decide)
      have h3 : 1 - q ^ 3 ≠ 0 := reg 3 (by decide)
      refine ⟨?_, ?_, ?_⟩
      · simp only [polyA_succ, polyA_zero, polyB_zero, polyC_zero, map_add, map_mul, map_one,
          map_zero, map_pow, aeval_X, andrewsA]
        norm_num
        simp only [qfac, range_one, range_zero, prod_singleton, prod_empty, zero_add, mul_one, pow_one]
        field_simp
        ring
      · simp only [polyB_succ, polyA_zero, polyB_zero, polyC_zero, map_add, map_sub, map_mul,
          map_one, map_zero, map_pow, aeval_X, andrewsB]
        norm_num
        simp only [qfac, range_one, range_zero, prod_singleton, prod_empty, zero_add, mul_one]
        field_simp
      · simp only [polyC_succ, polyA_zero, polyB_zero, polyC_zero, map_add, map_sub, map_mul,
          map_one, map_zero, map_pow, aeval_X, andrewsC]
        norm_num
        simp only [qfac, range_one, range_zero, prod_singleton, prod_empty, zero_add, mul_one]
        field_simp
    · -- n = m + 2 ≥ 2
      set n := m + 2
      have hn : 2 ≤ n := by omega
      have hNm1 : n - 1 = m + 1 := by omega
      rcases ih with ⟨ihA, ihB, ihC⟩
      -- Extend all sums to common range (n / 3 + 1)
      have ext_sum : ∀ (f : ℕ → K) (a b : ℕ), a ≤ b → (∀ j, a ≤ j → f j = 0) →
          ∑ j ∈ range a, f j = ∑ j ∈ range b, f j := by
        intro f a b hab hzero
        apply sum_subset (range_mono hab)
        intro j _ hja
        exact hzero j (not_lt.mp (by simpa [mem_range] using hja))
      have hA_prev : aeval q (polyA (n - 1)) = ∑ j ∈ range (n / 3 + 1), andrewsA q (n - 1) j := by
        rw [hNm1, ihA]
        apply ext_sum _ _ _ (by omega)
        intro j hj; simp [andrewsA]; omega
      have hB_prev : aeval q (polyB (n - 1)) = ∑ j ∈ range (n / 3 + 1), andrewsB q (n - 1) j := by
        rw [hNm1, ihB]
        apply ext_sum _ _ _ (by omega)
        intro j hj; simp [andrewsB]; omega
      have hC_prev : aeval q (polyC (n - 1)) = ∑ j ∈ range (n / 3 + 1), andrewsC q (n - 1) j := by
        rw [hNm1, ihC]
        apply ext_sum _ _ _ (by omega)
        intro j hj; simp [andrewsC]; omega
      have hB_cur : ∑ j ∈ range ((n - 1) / 3 + 1), andrewsB q n j = ∑ j ∈ range (n / 3 + 1), andrewsB q n j := by
        apply ext_sum _ _ _ (by omega)
        intro j hj; simp [andrewsB]; omega
      have hC_cur : ∑ j ∈ range ((n - 1) / 3 + 1), andrewsC q n j = ∑ j ∈ range (n / 3 + 1), andrewsC q n j := by
        apply ext_sum _ _ _ (by omega)
        intro j hj; simp [andrewsC]; omega
      refine ⟨?_, ?_, ?_⟩
      · -- A step
        have hstep : aeval q (polyA n) =
            (1 + q ^ (2 * n - 1)) * aeval q (polyA (n - 1)) +
            q ^ n * aeval q (polyB (n - 1)) + q ^ n * aeval q (polyC (n - 1)) := by
          rw [show n = (m + 1) + 1 by omega, polyA_succ, hNm1]
          simp only [map_add, map_mul, map_one, map_pow, aeval_X]
          rw [show 2 * (m + 1) + 1 = 2 * ((m + 1) + 1) - 1 by omega]
        rw [hstep, hA_prev, hB_prev, hC_prev, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        have htele : ∑ j ∈ range (n / 3 + 1), (andrewsA q n j -
            ((1 + q ^ (2 * n - 1)) * andrewsA q (n - 1) j + q ^ n * andrewsB q (n - 1) j +
              q ^ n * andrewsC q (n - 1) j)) = 0 := by
          calc _ = ∑ j ∈ range (n / 3 + 1), (gTerm q n (j + 1) - gTerm q n j) :=
                sum_congr rfl fun j _ => andrewsA_step q reg n j hn
            _ = gTerm q n (n / 3 + 1) - gTerm q n 0 := sum_range_sub (gTerm q n) (n / 3 + 1)
            _ = 0 := by
                simp only [gTerm, if_neg (by omega : ¬ (1 ≤ n / 3 + 1 ∧ 3 * (n / 3 + 1) ≤ n)),
                  if_neg (by omega : ¬ (1 ≤ 0 ∧ 3 * 0 ≤ n)), sub_self]
        rw [sum_sub_distrib] at htele
        exact (sub_eq_zero.mp htele).symm
      · -- B step
        have hstep : aeval q (polyB n) =
            q ^ (n - 1) * aeval q (polyA (n - 1)) +
            (1 + q ^ (2 * n - 1)) * aeval q (polyB (n - 1)) - q ^ n * aeval q (polyC (n - 1)) := by
          rw [show n = (m + 1) + 1 by omega, polyB_succ, hNm1]
          simp only [map_add, map_sub, map_mul, map_one, map_pow, aeval_X]
          rw [show 2 * (m + 1) + 1 = 2 * ((m + 1) + 1) - 1 by omega]
        rw [hB_cur, hstep, hA_prev, hB_prev, hC_prev, mul_sum, mul_sum, mul_sum,
          ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => (andrewsB_step q reg n j hn).symm
      · -- C step
        have hstep : aeval q (polyC n) =
            q ^ (n - 1) * aeval q (polyA (n - 1)) -
            q ^ (n - 1) * aeval q (polyB (n - 1)) + (1 + q ^ (2 * n - 1)) * aeval q (polyC (n - 1)) := by
          rw [show n = (m + 1) + 1 by omega, polyC_succ, hNm1]
          simp only [map_add, map_sub, map_mul, map_one, map_pow, aeval_X]
          rw [show 2 * (m + 1) + 1 = 2 * ((m + 1) + 1) - 1 by omega]
        rw [hC_cur, hstep, hA_prev, hB_prev, hC_prev, mul_sum, mul_sum, mul_sum,
          ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => (andrewsC_step q reg n j hn).symm

end Andrews

-- ### Part 4: `qBinom`, `qFussCat`, `qTri`, and `polyDnj, polyEnj, polyFnj`

def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => X ^ (k + 1) * qBinom n (k + 1) + qBinom n k

lemma qBinom_coeff_nonneg (n k m : ℕ) : 0 ≤ (qBinom n k).coeff m := by
  induction n generalizing k m with
  | zero =>
    cases k with
    | zero => simp [qBinom, coeff_one]; split_ifs <;> norm_num
    | succ k => simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom, coeff_one]; split_ifs <;> norm_num
    | succ k =>
      rw [qBinom, coeff_add, coeff_X_pow_mul']
      have h2 := ih k m
      split_ifs
      · linarith [ih (k + 1) (m - (k + 1))]
      · linarith

lemma qBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) : qBinom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [qBinom, ih (by omega), ih (by omega)]
      ring

lemma qBinom_self (n : ℕ) : qBinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinom, qBinom_eq_zero_of_lt (by omega), ih]
    ring

lemma qBinom_aeval {K : Type*} [Field K] (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (n k : ℕ) (hk : k ≤ n) :
    aeval q (qBinom n k) = qfac q 1 n / (qfac q 1 k * qfac q 1 (n - k)) := by
  have hF : ∀ m, qfac q 1 m ≠ 0 := fun m => qfac_ne_zero q reg 1 m (by decide)
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [qBinom, qfac_zero]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [qBinom, map_one, qfac_zero, Nat.sub_zero, one_mul]
      exact (div_self (hF (n + 1))).symm
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · rw [hkn, qBinom_self, Nat.sub_self, qfac_zero, mul_one, map_one]
        exact (div_self (hF (n + 1))).symm
      · rw [qBinom, map_add, map_mul, map_pow, aeval_X, ih (k + 1) (by omega), ih k (by omega)]
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2, qfac_succ q 1 n, qfac_succ q 1 k, hsub, qfac_succ q 1 (n - (k + 1))]
        simp only [one_mul]
        have hpow : q ^ (k + 1) * q ^ (n - (k + 1) + 1) = q ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        have hd1 : 1 - q ^ (k + 1) ≠ 0 := reg _ (by omega)
        have hd2 : 1 - q ^ (n - (k + 1) + 1) ≠ 0 := reg _ (by omega)
        have hFa := hF n; have hFb := hF k; have hFc := hF (n - (k + 1))
        field_simp
        linear_combination -hpow

def qBinom3 (n k : ℕ) : Polynomial ℤ := (qBinom n k).comp (X ^ 3)

lemma qBinom3_coeff_nonneg (n k m : ℕ) : 0 ≤ (qBinom3 n k).coeff m := by
  rw [qBinom3, coeff_comp_X_pow_three]
  split_ifs
  · exact qBinom_coeff_nonneg n k (m / 3)
  · exact le_rfl

lemma qBinom3_aeval {K : Type*} [Field K] (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (n k : ℕ) (hk : k ≤ n) :
    aeval q (qBinom3 n k) = qfac q 3 n / (qfac q 3 k * qfac q 3 (n - k)) := by
  have reg3 : ∀ m : ℕ, m ≠ 0 → 1 - (q ^ 3) ^ m ≠ 0 := fun m hm => by
    rw [← pow_mul]; exact reg (3 * m) (by omega)
  have hqfac3 : ∀ m, qfac (q ^ 3) 1 m = qfac q 3 m := fun m => by
    simp only [qfac, one_mul, ← pow_mul]
  rw [qBinom3, aeval_comp, map_pow, aeval_X, qBinom_aeval (q ^ 3) reg3 n k hk,
    hqfac3, hqfac3, hqfac3]

/-- Polynomial `q`-Fuss–Catalan `(1 - q) / (1 - q^(3j+1)) * [3j+1 choose j]_q`. -/
def qFussCat : ℕ → Polynomial ℤ
  | 0 => 1
  | j + 1 => qBinom (3 * (j + 1) + 1) (j + 1) -
      X * (1 + X ^ (j + 1) + X ^ (2 * (j + 1))) * qBinom (3 * (j + 1)) j

lemma qFussCat_aeval {K : Type*} [Field K] (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (j : ℕ) :
    aeval q (qFussCat j) =
      (1 - q) / (1 - q ^ (3 * j + 1)) * (qfac q 1 (3 * j + 1) / (qfac q 1 j * qfac q 1 (2 * j + 1))) := by
  have hF : ∀ m, qfac q 1 m ≠ 0 := fun m => qfac_ne_zero q reg 1 m (by decide)
  cases j with
  | zero =>
    simp only [qFussCat, map_one, mul_zero, zero_add, pow_one, qfac_zero, one_mul]
    have h1 : 1 - q ≠ 0 := by simpa using reg 1 (by decide)
    have hFa := hF 1
    field_simp
  | succ j =>
    set k := j + 1
    have hsub1 : 3 * k + 1 - k = 2 * k + 1 := by omega
    have hsub2 : 3 * k - j = 2 * k + 1 := by omega
    rw [qFussCat, map_sub, map_mul, map_mul, map_add, map_add, map_one, map_pow, map_pow, aeval_X,
      qBinom_aeval q reg (3 * k + 1) k (by omega), qBinom_aeval q reg (3 * k) j (by omega),
      hsub1, hsub2, qfac_succ q 1 (3 * k), qfac_succ q 1 j]
    simp only [one_mul, show j + 1 = k by omega]
    have hd1 : 1 - q ^ (3 * k + 1) ≠ 0 := reg _ (by omega)
    have hd2 : 1 - q ^ k ≠ 0 := reg _ (by omega)
    have hpow1 : q ^ k * q ^ k = q ^ (2 * k) := by rw [← pow_add]; congr 1; ring
    have hpow2 : q * q ^ (3 * k) = q ^ (3 * k + 1) := by rw [pow_succ']
    have hpow3 : q ^ k * q ^ (2 * k) = q ^ (3 * k) := by rw [← pow_add]; congr 1; ring
    have hFa := hF (3 * k); have hFb := hF j; have hFc := hF (2 * k + 1)
    field_simp
    linear_combination -qfac q 1 (3 * k) * q * (1 - q ^ k) * hpow1
      + qfac q 1 (3 * k) * (q * hpow3 + hpow2)

def qFussCat3 (j : ℕ) : Polynomial ℤ := (qFussCat j).comp (X ^ 3)

lemma qFussCat3_aeval {K : Type*} [Field K] (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (j : ℕ) :
    aeval q (qFussCat3 j) =
      (1 - q ^ 3) / (1 - q ^ (9 * j + 3)) *
        (qfac q 3 (3 * j + 1) / (qfac q 3 j * qfac q 3 (2 * j + 1))) := by
  have reg3 : ∀ m : ℕ, m ≠ 0 → 1 - (q ^ 3) ^ m ≠ 0 := fun m hm => by
    rw [← pow_mul]; exact reg (3 * m) (by omega)
  have hqfac3 : ∀ m, qfac (q ^ 3) 1 m = qfac q 3 m := fun m => by
    simp only [qfac, one_mul, ← pow_mul]
  rw [qFussCat3, aeval_comp, map_pow, aeval_X, qFussCat_aeval (q ^ 3) reg3 j,
    hqfac3, hqfac3, hqfac3, ← pow_mul, show 3 * (3 * j + 1) = 9 * j + 3 by ring]

lemma qBinom_one (n : ℕ) : qBinom n 1 = ∑ i ∈ range n, (X : Polynomial ℤ) ^ i := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    rw [qBinom, ih, qBinom, sum_range_succ']
    simp only [pow_zero, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _; rw [zero_add, pow_one, pow_succ']

lemma qFussCat_one : qFussCat 1 = 1 := by
  simp only [qFussCat, qBinom]; ring

lemma qFussCat_two : qFussCat 2 = 1 + X ^ 2 + X ^ 4 := by
  have hb61 : qBinom 6 1 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 := by
    rw [qBinom_one]; simp [sum_range_succ]
  have hb22 : qBinom 2 2 = 1 := qBinom_self 2
  have hb32 : qBinom 3 2 = 1 + X + X ^ 2 := by rw [qBinom, hb22, qBinom_one]; simp [sum_range_succ]; ring
  have hb42 : qBinom 4 2 = 1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 := by
    rw [qBinom, hb32, qBinom_one]; simp [sum_range_succ]; ring
  have hb52 : qBinom 5 2 = 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 := by
    rw [qBinom, hb42, qBinom_one]; simp [sum_range_succ]; ring
  have hb62 : qBinom 6 2 = 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 := by
    rw [qBinom, hb52, qBinom_one]; simp [sum_range_succ]; ring
  have hb72 : qBinom 7 2 = X ^ 2 * qBinom 6 2 + qBinom 6 1 := rfl
  rw [qFussCat, hb72, hb62, hb61]
  ring

lemma qFussCat_three :
    qFussCat 3 = 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + 2 * X ^ 6 +
      X ^ 7 + X ^ 8 + X ^ 9 + X ^ 10 + X ^ 12 := by
  have hb22 : qBinom 2 2 = 1 := qBinom_self 2
  have hb32 : qBinom 3 2 = 1 + X + X ^ 2 := by rw [qBinom, hb22, qBinom_one]; simp [sum_range_succ]; ring
  have hb42 : qBinom 4 2 = 1 + X + 2 * X ^ 2 + X ^ 3 + X ^ 4 := by
    rw [qBinom, hb32, qBinom_one]; simp [sum_range_succ]; ring
  have hb52 : qBinom 5 2 = 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + X ^ 5 + X ^ 6 := by
    rw [qBinom, hb42, qBinom_one]; simp [sum_range_succ]; ring
  have hb62 : qBinom 6 2 = 1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 + X ^ 8 := by
    rw [qBinom, hb52, qBinom_one]; simp [sum_range_succ]; ring
  have hb72 : qBinom 7 2 = X ^ 2 * qBinom 6 2 + qBinom 6 1 := rfl
  have hb82 : qBinom 8 2 = X ^ 2 * qBinom 7 2 + qBinom 7 1 := rfl
  have hb92 : qBinom 9 2 = X ^ 2 * qBinom 8 2 + qBinom 8 1 := rfl
  have hb33 : qBinom 3 3 = 1 := qBinom_self 3
  have hb43 : qBinom 4 3 = X ^ 3 * qBinom 3 3 + qBinom 3 2 := rfl
  have hb53 : qBinom 5 3 = X ^ 3 * qBinom 4 3 + qBinom 4 2 := rfl
  have hb63 : qBinom 6 3 = X ^ 3 * qBinom 5 3 + qBinom 5 2 := rfl
  have hb73 : qBinom 7 3 = X ^ 3 * qBinom 6 3 + qBinom 6 2 := rfl
  have hb83 : qBinom 8 3 = X ^ 3 * qBinom 7 3 + qBinom 7 2 := rfl
  have hb93 : qBinom 9 3 = X ^ 3 * qBinom 8 3 + qBinom 8 2 := rfl
  have hb103 : qBinom 10 3 = X ^ 3 * qBinom 9 3 + qBinom 9 2 := rfl
  have h1_6 : qBinom 6 1 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 := by
    rw [qBinom_one]; simp [sum_range_succ]
  have h1_7 : qBinom 7 1 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 := by
    rw [qBinom_one]; simp [sum_range_succ]
  have h1_8 : qBinom 8 1 = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 := by
    rw [qBinom_one]; simp [sum_range_succ]
  rw [qFussCat, show 3 * (2 + 1) + 1 = 10 by rfl, show 3 * (2 + 1) = 9 by rfl]
  rw [hb103, hb93, hb83, hb73, hb63, hb53, hb43, hb33, hb92, hb82, hb72, hb62, hb52, hb42, hb32,
    h1_8, h1_7, h1_6]
  ring

lemma coeff_nonneg_of_poly_nonneg_add {p q : Polynomial ℤ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hq : ∀ m, 0 ≤ q.coeff m) (m : ℕ) : 0 ≤ (p + q).coeff m := by
  rw [coeff_add]; linarith [hp m, hq m]

lemma coeff_nonneg_X_pow (k m : ℕ) : 0 ≤ ((X : Polynomial ℤ) ^ k).coeff m := by
  rw [coeff_X_pow]; split_ifs <;> norm_num

lemma qFussCat3_coeff_nonneg_of_le_three (j : ℕ) (hj : j ≤ 3) (m : ℕ) :
    0 ≤ (qFussCat3 j).coeff m := by
  have h01 : ∀ (k d : ℕ), (0 : ℤ) ≤ if k = d then 1 else 0 := fun k d => by split_ifs <;> norm_num
  have h01' : ∀ (k : ℕ), (0 : ℤ) ≤ (1 : Polynomial ℤ).coeff k := fun k => by
    rw [coeff_one]; split_ifs <;> norm_num
  rw [qFussCat3, coeff_comp_X_pow_three]
  split_ifs
  · have hfc : ∀ k, 0 ≤ (qFussCat j).coeff k := by
      intro k
      interval_cases j
      · exact h01' k
      · rw [qFussCat_one]; exact h01' k
      · rw [qFussCat_two]
        simp only [coeff_add, coeff_X_pow]
        have := h01' k; have := h01 k 2; have := h01 k 4; linarith
      · rw [qFussCat_three]
        simp only [coeff_add, coeff_X_pow, coeff_ofNat_mul]
        have := h01' k; have := h01 k 2; have := h01 k 3; have := h01 k 4
        have := h01 k 5; have := h01 k 6; have := h01 k 7; have := h01 k 8
        have := h01 k 9; have := h01 k 10; have := h01 k 12; linarith
    exact hfc (m / 3)
  · exact le_rfl

/-- Quotient polynomial `(1 + X^(3j+1) + X^(6j+2)) / (1 + X + X^2)`. -/
def qTri (j : ℕ) : Polynomial ℤ :=
  (∑ k ∈ range (2 * j + 1), X ^ (3 * k)) -
  X * (∑ k ∈ range j, X ^ (3 * k)) -
  X ^ (3 * j + 2) * (∑ k ∈ range j, X ^ (3 * k))

lemma qTri_mul (j : ℕ) :
    (1 + X + X ^ 2) * qTri j = 1 + X ^ (3 * j + 1) + X ^ (6 * j + 2) := by
  have h1 : (1 - (X : Polynomial ℤ) ^ 3) * (∑ k ∈ range (2 * j + 1), X ^ (3 * k)) =
      1 - X ^ (6 * j + 3) := by
    have := mul_geom_sum (X ^ 3 : Polynomial ℤ) (2 * j + 1)
    have hsum : ∑ k ∈ range (2 * j + 1), ((X : Polynomial ℤ) ^ 3) ^ k =
        ∑ k ∈ range (2 * j + 1), X ^ (3 * k) :=
      sum_congr rfl fun k _ => by rw [← pow_mul]
    rw [hsum, ← pow_mul, show 3 * (2 * j + 1) = 6 * j + 3 by ring] at this
    linear_combination -this
  have h2 : (1 - (X : Polynomial ℤ) ^ 3) * (∑ k ∈ range j, X ^ (3 * k)) =
      1 - X ^ (3 * j) := by
    have := mul_geom_sum (X ^ 3 : Polynomial ℤ) j
    have hsum : ∑ k ∈ range j, ((X : Polynomial ℤ) ^ 3) ^ k =
        ∑ k ∈ range j, X ^ (3 * k) :=
      sum_congr rfl fun k _ => by rw [← pow_mul]
    rw [hsum, ← pow_mul] at this
    linear_combination -this
  have hmul : (1 - X) * ((1 + X + X ^ 2) * qTri j) =
      (1 - X) * (1 + X ^ (3 * j + 1) + X ^ (6 * j + 2)) := by
    have h1x : (1 - (X : Polynomial ℤ)) * (1 + X + X ^ 2) = 1 - X ^ 3 := by ring
    rw [← mul_assoc, h1x, qTri, mul_sub, mul_sub, mul_left_comm (1 - X ^ 3) X,
      mul_left_comm (1 - X ^ 3) (X ^ (3 * j + 2)), h1, h2]
    have p1 : (X : Polynomial ℤ) * X ^ (3 * j) = X ^ (3 * j + 1) := by rw [pow_succ']
    have p2 : (X : Polynomial ℤ) ^ (3 * j + 2) * X ^ (3 * j) = X ^ (6 * j + 2) := by
      rw [← pow_add]; congr 1; ring
    have p3 : (X : Polynomial ℤ) * X ^ (3 * j + 1) = X ^ (3 * j + 2) := by rw [← pow_succ']
    have p4 : (X : Polynomial ℤ) * X ^ (6 * j + 2) = X ^ (6 * j + 3) := by rw [← pow_succ']
    linear_combination -p1 + p2 + p3 + p4
  have hne : (1 - X : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congr_arg (fun p => p.coeff 1) h
    simp [coeff_one] at this
  exact mul_left_cancel₀ hne hmul

lemma norm_aeval_poly_le_of_coeff_nonneg (p : Polynomial ℤ) (hp : ∀ m, 0 ≤ p.coeff m) (q : ℂ) :
    ‖aeval q p‖ ≤ aeval ‖q‖ p := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range]
  calc ‖∑ i ∈ range (p.natDegree + 1), p.coeff i • q ^ i‖
      ≤ ∑ i ∈ range (p.natDegree + 1), ‖p.coeff i • q ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ range (p.natDegree + 1), p.coeff i • ‖q‖ ^ i := by
        apply sum_congr rfl
        intro i _
        rw [zsmul_eq_mul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, norm_pow,
          abs_of_nonneg (by exact_mod_cast hp i : (0 : ℝ) ≤ (p.coeff i : ℝ))]

lemma norm_aeval_qTri_le (j : ℕ) (q : ℂ) :
    ‖aeval q (qTri j)‖ ≤ ∑ m ∈ range (6 * j + 1), ‖q‖ ^ m := by
  set r := ‖q‖
  rw [qTri, map_sub, map_sub, map_mul, map_mul, map_sum, map_sum, map_pow, aeval_X]
  have htri : ‖(∑ k ∈ range (2 * j + 1), aeval q ((X : Polynomial ℤ) ^ (3 * k))) -
      q * (∑ k ∈ range j, aeval q ((X : Polynomial ℤ) ^ (3 * k))) -
      q ^ (3 * j + 2) * (∑ k ∈ range j, aeval q ((X : Polynomial ℤ) ^ (3 * k)))‖ ≤
      (∑ k ∈ range (2 * j + 1), r ^ (3 * k)) +
      (∑ k ∈ range j, r ^ (3 * k + 1)) +
      (∑ k ∈ range j, r ^ (3 * j + 2 + 3 * k)) := by
    calc _ ≤ ‖∑ k ∈ range (2 * j + 1), q ^ (3 * k)‖ +
            ‖q * ∑ k ∈ range j, q ^ (3 * k)‖ +
            ‖q ^ (3 * j + 2) * ∑ k ∈ range j, q ^ (3 * k)‖ := by
              simp only [map_pow, aeval_X]
              calc _ ≤ ‖(∑ k ∈ range (2 * j + 1), q ^ (3 * k)) - q * ∑ k ∈ range j, q ^ (3 * k)‖ +
                      ‖q ^ (3 * j + 2) * ∑ k ∈ range j, q ^ (3 * k)‖ := norm_sub_le _ _
                _ ≤ _ := by gcongr; exact norm_sub_le _ _
      _ ≤ (∑ k ∈ range (2 * j + 1), r ^ (3 * k)) +
            r * (∑ k ∈ range j, r ^ (3 * k)) +
            r ^ (3 * j + 2) * (∑ k ∈ range j, r ^ (3 * k)) := by
              rw [norm_mul, norm_mul, norm_pow]
              gcongr
              · exact (norm_sum_le _ _).trans (by simp [r])
              · exact (norm_sum_le _ _).trans (by simp [r])
              · exact (norm_sum_le _ _).trans (by simp [r])
      _ = _ := by
          rw [mul_sum, mul_sum]
          congr 1
          · congr 1; apply sum_congr rfl; intro k _; rw [pow_succ']
          · apply sum_congr rfl; intro k _; rw [← pow_add]
  refine htri.trans ?_
  -- Embed the three disjoint residue-class images into `range (6 * j + 1)`
  let s0 := (range (2 * j + 1)).image (fun k => 3 * k)
  let s1 := (range j).image (fun k => 3 * k + 1)
  let s2 := (range j).image (fun k => 3 * j + 2 + 3 * k)
  have hsum0 : ∑ k ∈ range (2 * j + 1), r ^ (3 * k) = ∑ m ∈ s0, r ^ m :=
    (sum_image fun a _ b _ h => by omega).symm
  have hsum1 : ∑ k ∈ range j, r ^ (3 * k + 1) = ∑ m ∈ s1, r ^ m :=
    (sum_image fun a _ b _ h => by omega).symm
  have hsum2 : ∑ k ∈ range j, r ^ (3 * j + 2 + 3 * k) = ∑ m ∈ s2, r ^ m :=
    (sum_image fun a _ b _ h => by omega).symm
  have hd01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun m hm0 hm1 => by
    rcases mem_image.mp hm0 with ⟨a, _, rfl⟩
    rcases mem_image.mp hm1 with ⟨b, _, h⟩; omega
  have hd012 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_left.mpr fun m hm01 hm2 => by
    rcases mem_image.mp hm2 with ⟨c, _, rfl⟩
    rcases mem_union.mp hm01 with hm0 | hm1
    · rcases mem_image.mp hm0 with ⟨a, _, h⟩; omega
    · rcases mem_image.mp hm1 with ⟨b, _, h⟩; omega
  have hsub : s0 ∪ s1 ∪ s2 ⊆ range (6 * j + 1) := by
    intro m hm
    rw [mem_range]
    rcases mem_union.mp hm with hm01 | hm2
    · rcases mem_union.mp hm01 with hm0 | hm1
      · rcases mem_image.mp hm0 with ⟨a, ha, rfl⟩; rw [mem_range] at ha; omega
      · rcases mem_image.mp hm1 with ⟨b, hb, rfl⟩; rw [mem_range] at hb; omega
    · rcases mem_image.mp hm2 with ⟨c, hc, rfl⟩; rw [mem_range] at hc; omega
  rw [hsum0, hsum1, hsum2, ← sum_union hd01, ← sum_union hd012]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (norm_nonneg q) _

/-- The 2-line upper bound on `|qFussCat3 j (q)|` for ANY `j ≥ 1` and `0 < ‖q‖ ≤ 1`,
    avoiding Stump's `q`-Fuss–Catalan nonnegativity theorem completely! -/
lemma norm_aeval_qFussCat3_le_two_qBinom3 (j : ℕ) (hj : 1 ≤ j) (q : ℂ) (hq1 : ‖q‖ ≤ 1) :
    ‖aeval q (qFussCat3 j)‖ ≤ 2 * aeval ‖q‖ (qBinom3 (3 * j + 1) j) := by
  set r := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have hdef : qFussCat3 j = qBinom3 (3 * j + 1) j -
      X ^ 3 * (1 + X ^ (3 * j) + X ^ (6 * j)) * qBinom3 (3 * j) (j - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [qFussCat3, qFussCat, qBinom3, sub_comp, mul_comp, add_comp, one_comp, X_comp, pow_comp]
    rw [← pow_mul, ← pow_mul, show 3 * (2 * (m + 1)) = 6 * (m + 1) by ring, Nat.add_sub_cancel]
  rw [hdef, map_sub, map_mul, map_mul, map_add, map_add, map_one, map_pow, map_pow, map_pow, aeval_X]
  have h1 : ‖aeval q (qBinom3 (3 * j + 1) j)‖ ≤ aeval r (qBinom3 (3 * j + 1) j) :=
    norm_aeval_poly_le_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) q
  have h2 : ‖aeval q (qBinom3 (3 * j) (j - 1))‖ ≤ aeval r (qBinom3 (3 * j) (j - 1)) :=
    norm_aeval_poly_le_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) q
  have h3 : ‖q ^ 3 * (1 + q ^ (3 * j) + q ^ (6 * j))‖ ≤ r ^ 3 * (1 + r ^ (3 * j) + r ^ (6 * j)) := by
    rw [norm_mul, norm_pow]
    gcongr
    calc ‖(1 : ℂ) + q ^ (3 * j) + q ^ (6 * j)‖
        ≤ ‖(1 : ℂ) + q ^ (3 * j)‖ + ‖q ^ (6 * j)‖ := norm_add_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖q ^ (3 * j)‖) + ‖q ^ (6 * j)‖ := by gcongr; exact norm_add_le _ _
      _ = 1 + r ^ (3 * j) + r ^ (6 * j) := by simp [r]
  have hmain : r ^ 3 * (1 + r ^ (3 * j) + r ^ (6 * j)) * aeval r (qBinom3 (3 * j) (j - 1)) ≤
      aeval r (qBinom3 (3 * j + 1) j) := by
    -- Prove for all x ∈ (0, 1) via qBinom3_aeval, then conclude for r ∈ [0, 1] by continuity!
    have hIoo : ∀ x : ℝ, 0 < x → x < 1 →
        x ^ 3 * (1 + x ^ (3 * j) + x ^ (6 * j)) * aeval x (qBinom3 (3 * j) (j - 1)) ≤
        aeval x (qBinom3 (3 * j + 1) j) := by
      intro x hx0 hx1
      have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
        ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
      rw [qBinom3_aeval x reg (3 * j) (j - 1) (by omega),
          qBinom3_aeval x reg (3 * j + 1) j (by omega)]
      have hsub1 : 3 * j - (j - 1) = 2 * j + 1 := by omega
      have hsub2 : 3 * j + 1 - j = 2 * j + 1 := by omega
      have hj_succ : qfac x 3 j = qfac x 3 (j - 1) * (1 - x ^ (3 * j)) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [qfac_succ]; congr 3; omega
      rw [hsub1, hsub2, qfac_succ x 3 (3 * j), hj_succ]
      rw [show 3 * (3 * j + 1) = 9 * j + 3 by ring]
      have hpos : ∀ s m, s ≠ 0 → 0 < qfac x s m := fun s m hs =>
        prod_pos fun k _ => sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 (by positivity))
      have hp1 := hpos 3 (3 * j) (by decide)
      have hp2 := hpos 3 (j - 1) (by decide)
      have hp3 := hpos 3 (2 * j + 1) (by decide)
      have hp4 : 0 < 1 - x ^ (3 * j) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 (by omega))
      have hp5 : 0 < 1 - x ^ (9 * j + 3) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 (by omega))
      have hratio : x ^ 3 * (1 + x ^ (3 * j) + x ^ (6 * j)) * (1 - x ^ (3 * j)) ≤ 1 - x ^ (9 * j + 3) := by
        have hid : (1 + x ^ (3 * j) + x ^ (6 * j)) * (1 - x ^ (3 * j)) = 1 - x ^ (9 * j) := by
          have : (x ^ (3 * j)) ^ 2 = x ^ (6 * j) := by rw [← pow_mul]; congr 1; ring
          have : (x ^ (3 * j)) ^ 3 = x ^ (9 * j) := by rw [← pow_mul]; congr 1; ring
          linear_combination (1 - x ^ (3 * j)) * (by assumption : (x ^ (3 * j)) ^ 2 = x ^ (6 * j))
            - (by assumption : (x ^ (3 * j)) ^ 3 = x ^ (9 * j))
        have hpow : x ^ 3 * x ^ (9 * j) = x ^ (9 * j + 3) := by rw [← pow_add]; congr 1; ring
        have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ (le_of_lt hx0) (le_of_lt hx1)
        nlinarith [hid, hpow]
      have hkey : x ^ 3 * (1 + x ^ (3 * j) + x ^ (6 * j)) * qfac x 3 (3 * j) *
          (qfac x 3 (j - 1) * (1 - x ^ (3 * j)) * qfac x 3 (2 * j + 1)) ≤
          qfac x 3 (3 * j) * (1 - x ^ (9 * j + 3)) * (qfac x 3 (j - 1) * qfac x 3 (2 * j + 1)) := by
        have hfac : 0 < qfac x 3 (3 * j) * qfac x 3 (j - 1) * qfac x 3 (2 * j + 1) := by positivity
        nlinarith [hratio]
      have hdiv : x ^ 3 * (1 + x ^ (3 * j) + x ^ (6 * j)) *
          (qfac x 3 (3 * j) / (qfac x 3 (j - 1) * qfac x 3 (2 * j + 1))) =
          (x ^ 3 * (1 + x ^ (3 * j) + x ^ (6 * j)) * qfac x 3 (3 * j)) /
            (qfac x 3 (j - 1) * qfac x 3 (2 * j + 1)) := by ring
      rw [hdiv, div_le_div_iff₀ (mul_pos hp2 hp3) (mul_pos (mul_pos hp2 hp4) hp3)]
      exact hkey
    -- Lift from (0, 1) to [0, 1] by continuity
    by_cases hr_lt : 0 < r ∧ r < 1
    · exact hIoo r hr_lt.1 hr_lt.2
    · -- r = 0 or r = 1: limit from (0, 1)
      have hc : Continuous (fun x : ℝ => aeval x (qBinom3 (3 * j + 1) j) -
          x ^ 3 * (1 + x ^ (3 * j) + x ^ (6 * j)) * aeval x (qBinom3 (3 * j) (j - 1))) := by
        simp only [aeval_def, eval₂_eq_eval_map]
        fun_prop
      have hmem : r ∈ closure (Set.Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        exact ⟨hr0, hq1⟩
      have hnonneg : 0 ≤ aeval r (qBinom3 (3 * j + 1) j) -
          r ^ 3 * (1 + r ^ (3 * j) + r ^ (6 * j)) * aeval r (qBinom3 (3 * j) (j - 1)) :=
        isClosed_le continuous_const hc |>.closure_subset_iff.mpr
          (fun x hx => sub_nonneg.mpr (hIoo x hx.1 hx.2)) hmem
      linarith
  calc ‖aeval q (qBinom3 (3 * j + 1) j) -
        q ^ 3 * (1 + q ^ (3 * j) + q ^ (6 * j)) * aeval q (qBinom3 (3 * j) (j - 1))‖
      ≤ ‖aeval q (qBinom3 (3 * j + 1) j)‖ +
        ‖q ^ 3 * (1 + q ^ (3 * j) + q ^ (6 * j))‖ * ‖aeval q (qBinom3 (3 * j) (j - 1))‖ := by
          exact (norm_sub_le _ _).trans (by rw [norm_mul])
    _ ≤ aeval r (qBinom3 (3 * j + 1) j) +
        r ^ 3 * (1 + r ^ (3 * j) + r ^ (6 * j)) * aeval r (qBinom3 (3 * j) (j - 1)) := by
          gcongr
    _ ≤ aeval r (qBinom3 (3 * j + 1) j) + aeval r (qBinom3 (3 * j + 1) j) := by linarith
    _ = 2 * aeval r (qBinom3 (3 * j + 1) j) := by ring

-- ### Part 5: Polynomials `polyDnj`, `polyEnj`, `polyFnj`, `polyD`, `polyE`, `polyF`

def polyP0 (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Ico 2 n, (1 + X ^ k + X ^ (2 * k))

def polyDnj (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 2 ≤ n then
    if j ≤ (n - 2) / 6 then
      X ^ (3 * j ^ 2 + 3 * j) *
      (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + X ^ k + X ^ (2 * k))) *
      qBinom3 (3 * j + 1) j *
      (∏ k ∈ Ico (n - 3 * j) (n - j), (1 - X ^ (3 * k)))
    else
      let K := (n - 1) / 3
      X ^ (3 * j ^ 2 + 3 * j) *
      qBinom3 (K + j + 1) (2 * j + 1) *
      (∏ k ∈ Ico (K + j + 2) (n - j), (1 - X ^ (3 * k))) *
      (∏ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), (1 - X ^ k))
  else 0

def polyEnj (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 2 ≤ n then
    if j ≤ (n - 2) / 6 then
      X ^ (3 * j ^ 2 + 3 * j) *
      (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + X ^ k + X ^ (2 * k))) *
      qFussCat3 j * qTri j *
      (∏ k ∈ Ico (n - 3 * j) (n - j), (1 - X ^ (3 * k)))
    else
      let K := (n - 1) / 3
      X ^ (3 * j ^ 2 + 3 * j) *
      qBinom3 (K + j + 1) (2 * j + 1) *
      (1 - X) *
      (∏ k ∈ Ico (K + j + 2) (n - j), (1 - X ^ (3 * k))) *
      (∏ k ∈ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - X ^ k))
  else if 3 * j + 1 = n then
    X ^ (3 * j ^ 2 + 3 * j) *
    (∏ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - X ^ k))
  else 0

def polyFnj (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 2 ≤ n then X ^ (3 * j) * polyEnj n j
  else if 3 * j + 1 = n then
    X ^ (3 * j ^ 2 - 2) *
    (∏ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - X ^ k))
  else 0

def polyD (n : ℕ) : Polynomial ℤ := ∑ j ∈ range ((n - 1) / 3 + 1), polyDnj n j
def polyE (n : ℕ) : Polynomial ℤ := ∑ j ∈ range ((n - 1) / 3 + 1), polyEnj n j
def polyF (n : ℕ) : Polynomial ℤ := ∑ j ∈ range ((n - 1) / 3 + 1), polyFnj n j

lemma polyDnj_zero (n : ℕ) (hn : 2 ≤ n) : polyDnj n 0 = polyP0 n := by
  simp [polyDnj, polyP0, qBinom3, qBinom, show 2 ≤ n from hn]

lemma polyEnj_zero (n : ℕ) (hn : 2 ≤ n) : polyEnj n 0 = polyP0 n := by
  simp [polyEnj, polyP0, qFussCat3, qFussCat, qTri, show 2 ≤ n from hn]

lemma polyFnj_zero (n : ℕ) (hn : 2 ≤ n) : polyFnj n 0 = polyP0 n := by
  simp [polyFnj, polyEnj_zero n hn, show 2 ≤ n from hn]

-- Helper product identities for evaluating `polyDnj`, `polyEnj`, `polyFnj` in a field `K`
lemma prod_Ico_one_sub_pow_eq_qfac_div {K : Type*} [Field K] (q : K)
    (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (s a b : ℕ) (hs : s ≠ 0) (hab : a ≤ b) :
    (∏ k ∈ Ico (a + 1) (b + 1), (1 - q ^ (s * k))) = qfac q s b / qfac q s a := by
  have hF : ∀ m, qfac q s m ≠ 0 := fun m => qfac_ne_zero q reg s m hs
  rw [eq_div_iff (hF a)]
  have h1 : qfac q s a = ∏ k ∈ Ico 1 (a + 1), (1 - q ^ (s * k)) := by
    rw [qfac]
    apply prod_bij (fun k _ => k + 1)
    · intro k hk; rw [mem_range] at hk; rw [mem_Ico]; omega
    · intro _ _ _ _ h; omega
    · intro k hk; rw [mem_Ico] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have h2 : qfac q s b = ∏ k ∈ Ico 1 (b + 1), (1 - q ^ (s * k)) := by
    rw [qfac]
    apply prod_bij (fun k _ => k + 1)
    · intro k hk; rw [mem_range] at hk; rw [mem_Ico]; omega
    · intro _ _ _ _ h; omega
    · intro k hk; rw [mem_Ico] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [h1, h2, mul_comm, prod_Ico_consecutive _ (by omega : 1 ≤ a + 1) (by omega : a + 1 ≤ b + 1)]

lemma prod_Ico_trinomial_eq {K : Type*} [Field K] (q : K)
    (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (a b : ℕ) (hab : a ≤ b) :
    (∏ k ∈ Ico (a + 1) (b + 1), (1 + q ^ k + q ^ (2 * k))) =
      qfac q 3 b * qfac q 1 a / (qfac q 3 a * qfac q 1 b) := by
  have h1 : ∏ k ∈ Ico (a + 1) (b + 1), (1 + q ^ k + q ^ (2 * k)) =
      (∏ k ∈ Ico (a + 1) (b + 1), (1 - q ^ (3 * k))) /
      (∏ k ∈ Ico (a + 1) (b + 1), (1 - q ^ k)) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro k hk
    rw [mem_Ico] at hk
    have hne : 1 - q ^ k ≠ 0 := reg k (by omega)
    rw [eq_div_iff hne]
    have p2 : q ^ (2 * k) = (q ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    have p3 : q ^ (3 * k) = (q ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [p2, p3]; ring
  rw [h1, prod_Ico_one_sub_pow_eq_qfac_div q reg 3 a b (by decide) hab]
  have hden := prod_Ico_one_sub_pow_eq_qfac_div q reg 1 a b (by decide) hab
  simp only [one_mul] at hden
  rw [hden]
  have hF1a := qfac_ne_zero q reg 1 a (by decide)
  have hF1b := qfac_ne_zero q reg 1 b (by decide)
  have hF3a := qfac_ne_zero q reg 3 a (by decide)
  field_simp

lemma prod_Ico_not_dvd_three_eq {K : Type*} [Field K] (q : K)
    (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0) (a b : ℕ) (hab : a ≤ b) :
    (∏ k ∈ (Ico (a + 1) (b + 1)).filter (fun k => ¬ 3 ∣ k), (1 - q ^ k)) =
      qfac q 1 b * qfac q 3 (a / 3) / (qfac q 1 a * qfac q 3 (b / 3)) := by
  have hsplit := prod_filter_mul_prod_filter_not (Ico (a + 1) (b + 1)) (fun k => 3 ∣ k) (fun k => 1 - q ^ k)
  have hdvd : ∏ k ∈ (Ico (a + 1) (b + 1)).filter (fun k => 3 ∣ k), (1 - q ^ k) =
      ∏ m ∈ Ico (a / 3 + 1) (b / 3 + 1), (1 - q ^ (3 * m)) := by
    apply prod_bij (fun k _ => k / 3)
    · intro k hk; rw [mem_filter, mem_Ico] at hk; rw [mem_Ico]; omega
    · intro k1 hk1 k2 hk2 h; rw [mem_filter] at hk1 hk2; omega
    · intro m hm; rw [mem_Ico] at hm
      exact ⟨3 * m, mem_filter.mpr ⟨mem_Ico.mpr (by omega), ⟨m, rfl⟩⟩, by omega⟩
    · intro k hk; rw [mem_filter] at hk; congr 2; omega
  rw [hdvd, prod_Ico_one_sub_pow_eq_qfac_div q reg 3 (a / 3) (b / 3) (by decide) (by omega)] at hsplit
  have hall := prod_Ico_one_sub_pow_eq_qfac_div q reg 1 a b (by decide) hab
  simp only [one_mul] at hall
  rw [hall] at hsplit
  have hF1a := qfac_ne_zero q reg 1 a (by decide)
  have hF3a := qfac_ne_zero q reg 3 (a / 3) (by decide)
  have hF3b := qfac_ne_zero q reg 3 (b / 3) (by decide)
  have hne : qfac q 3 (b / 3) / qfac q 3 (a / 3) ≠ 0 := div_ne_zero hF3b hF3a
  apply mul_left_cancel₀ hne
  rw [hsplit]
  field_simp

def valDnj {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 2 ≤ n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j + 1) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else 0

def valEnj {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 2 ≤ n then
    q ^ (3 * j ^ 2 + 3 * j) * (1 - q) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) /
      (qfac q 1 (n - 3 * j - 1) * qfac q 3 (2 * j + 1) * qfac q 3 j)
  else if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 + 3 * j) * qfac q 1 (3 * j) / qfac q 3 j
  else 0

def valFnj {K : Type*} [Field K] (q : K) (n j : ℕ) : K :=
  if 3 * j + 2 ≤ n then q ^ (3 * j) * valEnj q n j
  else if 3 * j + 1 = n then
    q ^ (3 * j ^ 2 - 2) * qfac q 1 (3 * j) / qfac q 3 j
  else 0

lemma polyDnj_aeval {K : Type*} [Field K] (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (n j : ℕ) : aeval q (polyDnj n j) = valDnj q n j := by
  have hF1 : ∀ m, qfac q 1 m ≠ 0 := fun m => qfac_ne_zero q reg 1 m (by decide)
  have hF3 : ∀ m, qfac q 3 m ≠ 0 := fun m => qfac_ne_zero q reg 3 m (by decide)
  unfold polyDnj valDnj
  split_ifs with h1 h2
  · -- Case 1: j ≤ (n - 2) / 6
    simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, aeval_X]
    have e1 : n - 3 * j = (n - 3 * j - 1) + 1 := by omega
    have e2 : n - j = (n - j - 1) + 1 := by omega
    rw [qBinom3_aeval q reg (3 * j + 1) j (by omega), show 3 * j + 1 - j = 2 * j + 1 by omega]
    conv_lhs => rw [show 3 * j + 2 = (3 * j + 1) + 1 by omega, e1, e2]
    rw [prod_Ico_trinomial_eq q reg (3 * j + 1) (n - 3 * j - 1) (by omega)]
    rw [prod_Ico_one_sub_pow_eq_qfac_div q reg 3 (n - 3 * j - 1) (n - j - 1) (by decide) (by omega)]
    have := hF1 (n - 3 * j - 1); have := hF3 (n - 3 * j - 1); have := hF3 (3 * j + 1)
    have := hF3 (2 * j + 1); have := hF3 j
    field_simp
  · -- Case 2: (n - 2) / 6 < j and 3 * j + 2 ≤ n
    set K0 := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
    rw [qBinom3_aeval q reg (K0 + j + 1) (2 * j + 1) (by omega),
      show K0 + j + 1 - (2 * j + 1) = K0 - j by omega]
    conv_lhs => rw [show K0 + j + 2 = (K0 + j + 1) + 1 by omega,
      show n - j = (n - j - 1) + 1 by omega,
      show n - 3 * j = (n - 3 * j - 1) + 1 by omega,
      show 3 * j + 2 = (3 * j + 1) + 1 by omega]
    rw [prod_Ico_one_sub_pow_eq_qfac_div q reg 3 (K0 + j + 1) (n - j - 1) (by decide) (by omega)]
    rw [prod_Ico_not_dvd_three_eq q reg (n - 3 * j - 1) (3 * j + 1) (by omega)]
    rw [show (n - 3 * j - 1) / 3 = K0 - j by omega, show (3 * j + 1) / 3 = j by omega]
    have := hF1 (n - 3 * j - 1); have := hF3 (K0 + j + 1); have := hF3 (2 * j + 1)
    have := hF3 (K0 - j); have := hF3 j
    field_simp
  · simp

lemma polyEnj_aeval {K : Type*} [Field K] (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (n j : ℕ) : aeval q (polyEnj n j) = valEnj q n j := by
  have hF1 : ∀ m, qfac q 1 m ≠ 0 := fun m => qfac_ne_zero q reg 1 m (by decide)
  have hF3 : ∀ m, qfac q 3 m ≠ 0 := fun m => qfac_ne_zero q reg 3 m (by decide)
  unfold polyEnj valEnj
  split_ifs with h1 h2 h3
  · -- Case 1: j ≤ (n - 1) / 6
    simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, aeval_X]
    have htri : aeval q (qTri j) = (1 + q ^ (3 * j + 1) + q ^ (6 * j + 2)) / (1 + q + q ^ 2) := by
      have hm := congr_arg (aeval q) (qTri_mul j)
      simp only [map_mul, map_add, map_one, map_pow, aeval_X] at hm
      have hne : 1 + q + q ^ 2 ≠ 0 := by
        intro h0
        have := reg 3 (by decide)
        apply this
        linear_combination (1 - q) * h0
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hm)
    rw [qFussCat3_aeval q reg j, htri]
    conv_lhs => rw [show 3 * j + 2 = (3 * j + 1) + 1 by omega,
      show n - 3 * j = (n - 3 * j - 1) + 1 by omega,
      show n - j = (n - j - 1) + 1 by omega]
    rw [prod_Ico_trinomial_eq q reg (3 * j + 1) (n - 3 * j - 1) (by omega)]
    rw [prod_Ico_one_sub_pow_eq_qfac_div q reg 3 (n - 3 * j - 1) (n - j - 1) (by decide) (by omega)]
    rw [qfac_succ q 1 (3 * j), one_mul]
    have hne1 : 1 + q + q ^ 2 ≠ 0 := by
      intro h0; exact reg 3 (by decide) (by linear_combination (1 - q) * h0)
    have hne2 : 1 - q ^ (9 * j + 3) ≠ 0 := reg _ (by omega)
    have hpow2 : (q ^ (3 * j + 1)) ^ 2 = q ^ (6 * j + 2) := by rw [← pow_mul]; congr 1; ring
    have hpow3 : (q ^ (3 * j + 1)) ^ 3 = q ^ (9 * j + 3) := by rw [← pow_mul]; congr 1; ring
    have h13 : (1 - q ^ 3) = (1 - q) * (1 + q + q ^ 2) := by ring
    have h93 : (1 - q ^ (9 * j + 3)) = (1 - q ^ (3 * j + 1)) * (1 + q ^ (3 * j + 1) + q ^ (6 * j + 2)) := by
      rw [← hpow2, ← hpow3]; ring
    have := hF1 (n - 3 * j - 1); have := hF3 (n - 3 * j - 1); have := hF3 (3 * j + 1)
    have := hF3 (2 * j + 1); have := hF3 j
    field_simp
    linear_combination (1 - q ^ (3 * j + 1)) * (1 + q ^ (3 * j + 1) + q ^ (6 * j + 2)) * h13
      - (1 - q) * (1 + q + q ^ 2) * h93
  · -- Case 2: (n - 2) / 6 < j and 3 * j + 2 ≤ n
    set K0 := (n - 1) / 3
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
    rw [qBinom3_aeval q reg (K0 + j + 1) (2 * j + 1) (by omega),
      show K0 + j + 1 - (2 * j + 1) = K0 - j by omega]
    conv_lhs => rw [show K0 + j + 2 = (K0 + j + 1) + 1 by omega,
      show n - j = (n - j - 1) + 1 by omega,
      show n - 3 * j = (n - 3 * j - 1) + 1 by omega]
    rw [prod_Ico_one_sub_pow_eq_qfac_div q reg 3 (K0 + j + 1) (n - j - 1) (by decide) (by omega)]
    rw [prod_Ico_not_dvd_three_eq q reg (n - 3 * j - 1) (3 * j) (by omega)]
    rw [show (n - 3 * j - 1) / 3 = K0 - j by omega, show (3 * j) / 3 = j by omega]
    have := hF1 (n - 3 * j - 1); have := hF3 (K0 + j + 1); have := hF3 (2 * j + 1)
    have := hF3 (K0 - j); have := hF3 j
    field_simp
  · -- Borderline: 3 * j + 1 = n
    simp only [map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
    have h0 := prod_Ico_not_dvd_three_eq q reg 0 (3 * j) (by omega)
    simp only [zero_add, Nat.zero_div, qfac_zero, one_mul, show (3 * j) / 3 = j by omega] at h0
    rw [h0]
    ring
  · simp

lemma polyFnj_aeval {K : Type*} [Field K] (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (n j : ℕ) : aeval q (polyFnj n j) = valFnj q n j := by
  unfold polyFnj valFnj
  split_ifs with h1 h2
  · rw [map_mul, map_pow, aeval_X, polyEnj_aeval q reg n j]
  · simp only [map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
    have h0 := prod_Ico_not_dvd_three_eq q reg 0 (3 * j) (by omega)
    simp only [zero_add, Nat.zero_div, qfac_zero, one_mul, show (3 * j) / 3 = j by omega] at h0
    rw [h0]
    ring
  · simp

lemma andrewsB_eq_D_add_E {K : Type*} [Field K] (q : K) (reg : ∀ k : ℕ, k ≠ 0 → 1 - q ^ k ≠ 0)
    (n j : ℕ) :
    andrewsB q n j = q * (1 + q ^ n) * valDnj q n j + valEnj q n j := by
  have hF1 : ∀ m, qfac q 1 m ≠ 0 := fun m => qfac_ne_zero q reg 1 m (by decide)
  have hF3 : ∀ m, qfac q 3 m ≠ 0 := fun m => qfac_ne_zero q reg 3 m (by decide)
  unfold andrewsB valDnj valEnj
  by_cases h1 : 3 * j + 2 ≤ n
  · rw [if_pos (by omega : 3 * j + 1 ≤ n), if_pos h1, if_pos h1, qfac_succ q 1 (3 * j), one_mul]
    have := hF1 (n - 3 * j - 1); have := hF3 (2 * j + 1); have := hF3 j
    have p1 : q * q ^ (3 * j + 1) = q ^ (3 * j + 2) := (pow_succ' q (3 * j + 1)).symm
    have p2 : q * q ^ n = q ^ (n + 1) := (pow_succ' q n).symm
    have p3 : q * q ^ n * q ^ (3 * j + 1) = q ^ (n + 3 * j + 2) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    field_simp
    linear_combination q ^ (3 * j ^ 2 + 3 * j) * qfac q 3 (n - j - 1) * qfac q 1 (3 * j) *
      (p1 - p2 + p3)
  · by_cases h2 : 3 * j + 1 = n
    · rw [if_pos (by omega : 3 * j + 1 ≤ n), if_neg h1, if_neg h1, if_pos h2]
      have e1 : n - 3 * j - 1 = 0 := by omega
      have e2 : n - j - 1 = 2 * j := by omega
      rw [e1, e2, qfac_zero, qfac_succ q 3 (2 * j)]
      have p1 : q ^ (3 * j + 2) = q ^ (n + 1) := by congr 1; omega
      have p2 : q ^ (n + 3 * j + 2) = q ^ (3 * (2 * j + 1)) := by congr 1; omega
      have hdn : 1 - q ^ (3 * (2 * j + 1)) ≠ 0 := reg _ (by omega)
      have := hF3 (2 * j); have := hF3 j
      rw [p1, p2]
      field_simp
      ring
    · rw [if_neg (by omega : ¬ 3 * j + 1 ≤ n), if_neg h1, if_neg h1, if_neg h2]; ring

theorem polyB_eq_D_add_E (n : ℕ) :
    polyB n = X * (1 + X ^ n) * polyD n + polyE n := by
  apply poly_eq_of_aeval_eq_Ioo
  intro x hx0 hx1
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
  rw [(andrews_expansion x reg n).2.1]
  simp only [polyD, polyE, map_add, map_mul, map_one, map_pow, map_sum, aeval_X,
    polyDnj_aeval x reg, polyEnj_aeval x reg, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => andrewsB_eq_D_add_E x reg n j

lemma qfac_inv {K : Type*} [Field K] (q : K) (hq : q ≠ 0) (s m : ℕ) :
    qfac q⁻¹ s m = (-1) ^ m * (q ^ (s * (m * (m + 1) / 2)))⁻¹ * qfac q s m := by
  induction m with
  | zero => simp [qfac_zero]
  | succ m ih =>
    rw [qfac_succ, qfac_succ, ih, pow_succ, inv_pow]
    have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h1 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
      have h2 : 2 ∣ (m + 1) * (m + 2) := (Nat.even_mul_succ_self (m + 1)).two_dvd
      obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
      rw [hk1, hk2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      nlinarith
    rw [htri]
    rw [mul_add s, pow_add, mul_inv]
    have hne : q ^ (s * (m + 1)) ≠ 0 := pow_ne_zero _ hq
    field_simp
    ring

lemma valDnj_inv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (n j : ℕ) (hn : 2 ≤ n) :
    x ^ (n ^ 2 - n - 2) * valDnj x⁻¹ n j = valDnj x n j := by
  have hx : x ≠ 0 := ne_of_gt hx0
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
  have reg_inv : ∀ k : ℕ, k ≠ 0 → 1 - (x⁻¹) ^ k ≠ 0 := fun k hk => by
    rw [inv_pow]
    have : 1 < x ^ k → False := fun h => not_lt.mpr (pow_le_one₀ (le_of_lt hx0) (le_of_lt hx1)) h
    have hlt : x ^ k < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 hk
    have hpos : 0 < x ^ k := pow_pos hx0 k
    intro h0; have : (x ^ k)⁻¹ = 1 := by linarith
    have : x ^ k = 1 := by simpa using congr_arg Inv.inv this
    linarith
  unfold valDnj
  split_ifs with h1
  · rw [qfac_inv x hx 3 (n - j - 1), qfac_inv x hx 1 (3 * j + 1),
      qfac_inv x hx 1 (n - 3 * j - 1), qfac_inv x hx 3 (2 * j + 1), qfac_inv x hx 3 j, inv_pow]
    -- Check sign: (-1)^((n-j-1) + (3j+1) - (n-3j-1) - (2j+1) - j) = (-1)^(2j) = 1
    have hsign : (-1 : ℝ) ^ (n - j - 1) * (-1) ^ (3 * j + 1) =
        (-1) ^ (n - 3 * j - 1) * (-1) ^ (2 * j + 1) * (-1) ^ j := by
      rw [← pow_add, ← pow_add, ← pow_add]
      have heven : (n - j - 1) + (3 * j + 1) = (n - 3 * j - 1) + (2 * j + 1) + j + 2 * j := by omega
      rw [heven, pow_add, pow_mul]; norm_num
    -- Check exponent of x!
    -- Total exponent of x in numerator minus denominator:
    -- (n^2 - n - 2) - (3j^2 + 3j) - 3*T(n-j-1) - T(3j+1) + T(n-3j-1) + 3*T(2j+1) + 3*T(j) = 3j^2 + 3j
    have hexp : (n ^ 2 - n - 2) + (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) +
        (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) + (3 * (j * (j + 1) / 2)) =
        (3 * j ^ 2 + 3 * j) + (3 * j ^ 2 + 3 * j) +
        (3 * ((n - j - 1) * (n - j - 1 + 1) / 2)) + (1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)) := by
      have d1 : 2 ∣ (n - 3 * j - 1) * (n - 3 * j - 1 + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d2 : 2 ∣ (2 * j + 1) * (2 * j + 1 + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d3 : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d4 : 2 ∣ (n - j - 1) * (n - j - 1 + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d5 : 2 ∣ (3 * j + 1) * (3 * j + 1 + 1) := (Nat.even_mul_succ_self _).two_dvd
      obtain ⟨k1, hk1⟩ := d1; obtain ⟨k2, hk2⟩ := d2; obtain ⟨k3, hk3⟩ := d3
      obtain ⟨k4, hk4⟩ := d4; obtain ⟨k5, hk5⟩ := d5
      rw [hk1, hk2, hk3, hk4, hk5,
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
        Nat.mul_div_cancel_left _ (by decide)]
      have hsub1 : n ≤ n ^ 2 := by nlinarith
      have hsub2 : 2 ≤ n ^ 2 - n := by
        have : n + 2 ≤ n ^ 2 := by nlinarith
        omega
      zify [hsub1, hsub2, show 3 * j ≤ n by omega, show 1 ≤ n - 3 * j by omega,
        show j ≤ n by omega, show 1 ≤ n - j by omega] at hk1 hk2 hk3 hk4 hk5 ⊢
      nlinarith
    have hpow_eq : x ^ (n ^ 2 - n - 2) * x ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
        x ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * x ^ (3 * (j * (j + 1) / 2)) =
        x ^ (3 * j ^ 2 + 3 * j) * x ^ (3 * j ^ 2 + 3 * j) *
        x ^ (3 * ((n - j - 1) * (n - j - 1 + 1) / 2)) *
        x ^ (1 * ((3 * j + 1) * (3 * j + 1 + 1) / 2)) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp]
    have hF1a := qfac_ne_zero x reg 1 (n - 3 * j - 1) (by decide)
    have hF3a := qfac_ne_zero x reg 3 (2 * j + 1) (by decide)
    have hF3b := qfac_ne_zero x reg 3 j (by decide)
    have hxp : ∀ m, x ^ m ≠ 0 := fun m => pow_ne_zero m hx
    have hmp : ∀ m, (-1 : ℝ) ^ m ≠ 0 := fun m => pow_ne_zero m (by norm_num)
    field_simp [hF1a, hF3a, hF3b, hxp, hmp]
    linear_combination qfac x 3 (n - j - 1) * qfac x 1 (3 * j + 1) *
      ((-1) ^ (n - 3 * j - 1) * (-1) ^ (2 * j + 1) * (-1) ^ j * hpow_eq +
       x ^ (n ^ 2 - n - 2) * x ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
       x ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * x ^ (3 * (j * (j + 1) / 2)) * hsign)
  · ring

lemma valEnj_inv (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (n j : ℕ) (hn : 2 ≤ n) :
    x ^ (n ^ 2 - n - 2) * valEnj x⁻¹ n j = valFnj x n j := by
  have hx : x ≠ 0 := ne_of_gt hx0
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
  have hxp : ∀ m, x ^ m ≠ 0 := fun m => pow_ne_zero m hx
  have hmp : ∀ m, (-1 : ℝ) ^ m ≠ 0 := fun m => pow_ne_zero m (by norm_num)
  unfold valFnj valEnj
  split_ifs with h1 h2
  · rw [qfac_inv x hx 3 (n - j - 1), qfac_inv x hx 1 (3 * j),
      qfac_inv x hx 1 (n - 3 * j - 1), qfac_inv x hx 3 (2 * j + 1), qfac_inv x hx 3 j, inv_pow]
    have hsign : (-1 : ℝ) ^ (n - j - 1) * (-1) ^ (3 * j) =
        -((-1) ^ (n - 3 * j - 1) * (-1) ^ (2 * j + 1) * (-1) ^ j) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      have heven : (n - j - 1) + 3 * j + 1 = (n - 3 * j - 1) + (2 * j + 1) + j + 2 * j := by omega
      have : (-1 : ℝ) ^ ((n - j - 1) + 3 * j + 1) = (-1) ^ ((n - 3 * j - 1) + (2 * j + 1) + j) := by
        rw [heven, pow_add, pow_mul]; norm_num
      rw [pow_succ] at this
      linarith
    have hexp : (n ^ 2 - n - 2) + (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) +
        (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) + (3 * (j * (j + 1) / 2)) =
        (3 * j) + (3 * j ^ 2 + 3 * j) + (3 * j ^ 2 + 3 * j) + 1 +
        (3 * ((n - j - 1) * (n - j - 1 + 1) / 2)) + (1 * ((3 * j) * (3 * j + 1) / 2)) := by
      have d1 : 2 ∣ (n - 3 * j - 1) * (n - 3 * j - 1 + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d2 : 2 ∣ (2 * j + 1) * (2 * j + 1 + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d3 : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d4 : 2 ∣ (n - j - 1) * (n - j - 1 + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d5 : 2 ∣ (3 * j) * (3 * j + 1) := (Nat.even_mul_succ_self _).two_dvd
      obtain ⟨k1, hk1⟩ := d1; obtain ⟨k2, hk2⟩ := d2; obtain ⟨k3, hk3⟩ := d3
      obtain ⟨k4, hk4⟩ := d4; obtain ⟨k5, hk5⟩ := d5
      rw [hk1, hk2, hk3, hk4, hk5,
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
        Nat.mul_div_cancel_left _ (by decide)]
      have hsub1 : n ≤ n ^ 2 := by nlinarith
      have hsub2 : 2 ≤ n ^ 2 - n := by
        have : n + 2 ≤ n ^ 2 := by nlinarith
        omega
      zify [hsub1, hsub2, show 3 * j ≤ n by omega, show 1 ≤ n - 3 * j by omega,
        show j ≤ n by omega, show 1 ≤ n - j by omega] at hk1 hk2 hk3 hk4 hk5 ⊢
      nlinarith
    have hpow_eq : x ^ (n ^ 2 - n - 2) * x ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
        x ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * x ^ (3 * (j * (j + 1) / 2)) =
        x ^ (3 * j) * x ^ (3 * j ^ 2 + 3 * j) * x ^ (3 * j ^ 2 + 3 * j) * x *
        x ^ (3 * ((n - j - 1) * (n - j - 1 + 1) / 2)) *
        x ^ (1 * ((3 * j) * (3 * j + 1) / 2)) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_add, ← pow_add, hexp]
    have hF1a := qfac_ne_zero x reg 1 (n - 3 * j - 1) (by decide)
    have hF3a := qfac_ne_zero x reg 3 (2 * j + 1) (by decide)
    have hF3b := qfac_ne_zero x reg 3 j (by decide)
    field_simp [hF1a, hF3a, hF3b, hxp, hmp]
    linear_combination qfac x 3 (n - j - 1) * qfac x 1 (3 * j) * (1 - x) *
      (x ^ (n ^ 2 - n - 2) * x ^ (1 * ((n - 3 * j - 1) * (n - 3 * j - 1 + 1) / 2)) *
       x ^ (3 * ((2 * j + 1) * (2 * j + 1 + 1) / 2)) * x ^ (3 * (j * (j + 1) / 2)) * (-hsign)
       + (-1) ^ (n - 3 * j - 1) * (-1) ^ (2 * j + 1) * (-1) ^ j * hpow_eq)
  · -- Borderline: 3 * j + 1 = n (so j ≥ 1 since n ≥ 2)
    have hj1 : 1 ≤ j := by omega
    rw [qfac_inv x hx 1 (3 * j), qfac_inv x hx 3 j, inv_pow]
    have hsign : (-1 : ℝ) ^ (3 * j) = (-1) ^ j := by
      rw [show 3 * j = j + 2 * j by ring, pow_add, pow_mul]; norm_num
    have hexp : (n ^ 2 - n - 2) + (3 * (j * (j + 1) / 2)) =
        (3 * j ^ 2 - 2) + (3 * j ^ 2 + 3 * j) + (1 * ((3 * j) * (3 * j + 1) / 2)) := by
      have d1 : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self _).two_dvd
      have d2 : 2 ∣ (3 * j) * (3 * j + 1) := (Nat.even_mul_succ_self _).two_dvd
      obtain ⟨k1, hk1⟩ := d1; obtain ⟨k2, hk2⟩ := d2
      rw [hk1, hk2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      have hsub1 : n ≤ n ^ 2 := by nlinarith
      have hsub2 : 2 ≤ n ^ 2 - n := by
        have : n + 2 ≤ n ^ 2 := by nlinarith
        omega
      have hsub3 : 2 ≤ 3 * j ^ 2 := by nlinarith
      zify [hsub1, hsub2, hsub3] at hk1 hk2 ⊢
      have hnj : (n : ℤ) = 3 * j + 1 := by exact_mod_cast h2.symm
      nlinarith
    have hpow_eq : x ^ (n ^ 2 - n - 2) * x ^ (3 * (j * (j + 1) / 2)) =
        x ^ (3 * j ^ 2 - 2) * x ^ (3 * j ^ 2 + 3 * j) * x ^ (1 * ((3 * j) * (3 * j + 1) / 2)) := by
      rw [← pow_add, ← pow_add, ← pow_add, hexp]
    have hF3b := qfac_ne_zero x reg 3 j (by decide)
    field_simp [hF3b, hxp, hmp]
    linear_combination qfac x 1 (3 * j) *
      ((-1) ^ j * hpow_eq + x ^ (n ^ 2 - n - 2) * x ^ (3 * (j * (j + 1) / 2)) * hsign)
  · ring

private lemma nat_deg_case1 (n j : ℕ) (hn : 2 ≤ n) (h1 : 3 * j + 2 ≤ n) (h2 : j ≤ (n - 2) / 6) :
    (3 * j ^ 2 + 3 * j) +
      2 * (((n - 3 * j) * (n - 3 * j - 1) - (3 * j + 2) * (3 * j + 2 - 1)) / 2) +
      3 * (j * (2 * j + 1)) +
      3 * (((n - j) * (n - j - 1) - (n - 3 * j) * (n - 3 * j - 1)) / 2) ≤ n ^ 2 - n - 2 := by
  have d_even : ∀ t : ℕ, 2 ∣ t * (t - 1) := fun t => by
    cases t with
    | zero => simp
    | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  obtain ⟨q1, hq1⟩ := d_even (n - 3 * j)
  obtain ⟨q2, hq2⟩ := d_even (3 * j + 2)
  obtain ⟨q3, hq3⟩ := d_even (n - j)
  have hle1 : (3 * j + 2) * (3 * j + 2 - 1) ≤ (n - 3 * j) * (n - 3 * j - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hle2 : (n - 3 * j) * (n - 3 * j - 1) ≤ (n - j) * (n - j - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hq1, hq2] at hle1
  rw [hq1, hq3] at hle2
  rw [hq1, hq2, hq3]
  rw [show (2 * q1 - 2 * q2) / 2 = q1 - q2 by omega,
      show (2 * q3 - 2 * q1) / 2 = q3 - q1 by omega]
  have hsub1 : n ≤ n ^ 2 := by nlinarith
  have hsub2 : 2 ≤ n ^ 2 - n := by
    have h : n + 2 ≤ n ^ 2 := by nlinarith
    omega
  rw [show 3 * j + 2 - 1 = 3 * j + 1 by omega] at hq2
  zify [hsub1, hsub2, show q2 ≤ q1 by omega, show q1 ≤ q3 by omega,
    show 3 * j ≤ n by omega, show 1 ≤ n - 3 * j by omega,
    show j ≤ n by omega, show 1 ≤ n - j by omega] at hq1 hq2 hq3 ⊢
  nlinarith

private lemma nat_deg_case2 (n j : ℕ) (hn : 2 ≤ n) (h1 : 3 * j + 2 ≤ n) (h2 : ¬ j ≤ (n - 2) / 6) :
    let K0 := (n - 1) / 3
    (3 * j ^ 2 + 3 * j) + 3 * ((2 * j + 1) * (K0 - j)) +
      3 * (((n - j) * (n - j - 1) - (K0 + j + 2) * (K0 + j + 2 - 1)) / 2) +
      (((3 * j + 2) * (3 * j + 2 - 1) - (n - 3 * j) * (n - 3 * j - 1)) / 2 -
       3 * (((j + 1) * (j + 1 - 1) - (K0 - j + 1) * (K0 - j + 1 - 1)) / 2)) ≤ n ^ 2 - n - 2 := by
  intro K0
  have d_even : ∀ t : ℕ, 2 ∣ t * (t - 1) := fun t => by
    cases t with
    | zero => simp
    | succ m => simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
  obtain ⟨q1, hq1⟩ := d_even (n - j)
  obtain ⟨q2, hq2⟩ := d_even (K0 + j + 2)
  obtain ⟨q3, hq3⟩ := d_even (3 * j + 2)
  obtain ⟨q4, hq4⟩ := d_even (n - 3 * j)
  obtain ⟨q5, hq5⟩ := d_even (j + 1)
  obtain ⟨q6, hq6⟩ := d_even (K0 - j + 1)
  have hle1 : (K0 + j + 2) * (K0 + j + 2 - 1) ≤ (n - j) * (n - j - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hle2 : (n - 3 * j) * (n - 3 * j - 1) ≤ (3 * j + 2) * (3 * j + 2 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hle3 : (K0 - j + 1) * (K0 - j + 1 - 1) ≤ (j + 1) * (j + 1 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hq1, hq2] at hle1
  rw [hq3, hq4] at hle2
  rw [hq5, hq6] at hle3
  rw [hq1, hq2, hq3, hq4, hq5, hq6]
  rw [show (2 * q1 - 2 * q2) / 2 = q1 - q2 by omega,
      show (2 * q3 - 2 * q4) / 2 = q3 - q4 by omega,
      show (2 * q5 - 2 * q6) / 2 = q5 - q6 by omega]
  rw [show K0 + j + 2 - 1 = K0 + j + 1 by omega] at hq2
  rw [show 3 * j + 2 - 1 = 3 * j + 1 by omega] at hq3
  rw [show j + 1 - 1 = j by omega] at hq5
  rw [show K0 - j + 1 - 1 = K0 - j by omega] at hq6
  have hle4 : 3 * (q5 - q6) ≤ q3 - q4 := by
    have hq34 : 2 * (q3 - q4) = (3 * j + 2) * (3 * j + 1) - (n - 3 * j) * (n - 3 * j - 1) := by omega
    have hq56 : 2 * (q5 - q6) = (j + 1) * j - (K0 - j + 1) * (K0 - j) := by omega
    have hrem : (n - 1) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hdiv : n - 1 = 3 * K0 + (n - 1) % 3 := by dsimp only [K0]; omega
    have hle_j : n ≤ 6 * j + 1 := by omega
    have hjK : K0 - j ≤ j := by omega
    generalize hr : (n - 1) % 3 = r at hrem hdiv
    zify [show q4 ≤ q3 by omega, show q6 ≤ q5 by omega,
      show j ≤ K0 by omega, show 3 * j ≤ n by omega, show 1 ≤ n - 3 * j by omega,
      show (n - 3 * j) * (n - 3 * j - 1) ≤ (3 * j + 2) * (3 * j + 1) by
        exact Nat.mul_le_mul (by omega) (by omega),
      show (K0 - j + 1) * (K0 - j) ≤ (j + 1) * j by
        exact Nat.mul_le_mul (by omega) (by omega)] at hq34 hq56 ⊢
    have hnz : (n : ℤ) = 3 * K0 + 1 + r := by omega
    have hle_jz : (n : ℤ) ≤ 6 * j + 1 := by omega
    have hdj : (K0 : ℤ) - j ≤ j := by omega
    have hd0 : (0 : ℤ) ≤ K0 - j := by omega
    have hj0 : (0 : ℤ) ≤ j := by positivity
    clear hq1 hq2 hq3 hq4 hq5 hq6 hle1 hle2 hle3 d_even hdiv hle_j hjK h1 h2 hn
    interval_cases r
    · simp only [Nat.cast_zero, add_zero] at hnz; nlinarith
    · simp only [Nat.cast_one] at hnz; nlinarith
    · simp only [Nat.cast_ofNat] at hnz
      have hdj2 : (K0 : ℤ) - j + 1 ≤ j := by omega
      nlinarith
  have hsub1 : n ≤ n ^ 2 := by nlinarith
  have hsub2 : 2 ≤ n ^ 2 - n := by
    have h : n + 2 ≤ n ^ 2 := by nlinarith
    omega
  zify [hsub1, hsub2, show q2 ≤ q1 by omega, show q4 ≤ q3 by omega, show q6 ≤ q5 by omega, hle4,
    show j ≤ K0 by omega, show j ≤ n by omega, show 3 * j ≤ n by omega,
    show 1 ≤ n - j by omega, show 1 ≤ n - 3 * j by omega] at hq1 hq2 hq3 hq4 hq5 hq6 ⊢
  nlinarith

lemma polyD_natDegree_le (n : ℕ) (hn : 2 ≤ n) : (polyD n).natDegree ≤ n ^ 2 - n - 2 := by
  have hdeg_qBinom : ∀ a b, (qBinom a b).natDegree ≤ b * (a - b) := by
    intro a b
    induction a generalizing b with
    | zero => cases b <;> simp [qBinom]
    | succ a ih =>
      cases b with
      | zero => simp [qBinom]
      | succ b =>
        by_cases hba : b + 1 ≤ a + 1
        · rw [qBinom]
          apply (natDegree_add_le _ _).trans (max_le _ _)
          · by_cases hlt : a < b + 1
            · rw [qBinom_eq_zero_of_lt hlt, mul_zero]; simp
            · calc (X ^ (b + 1) * qBinom a (b + 1)).natDegree
                  ≤ (X ^ (b + 1) : Polynomial ℤ).natDegree + (qBinom a (b + 1)).natDegree := natDegree_mul_le
                _ ≤ (b + 1) + (b + 1) * (a - (b + 1)) := by
                    gcongr; simp; exact ih (b + 1)
                _ = (b + 1) * (a + 1 - (b + 1)) := by
                    have : a + 1 - (b + 1) = 1 + (a - (b + 1)) := by omega
                    rw [this]; ring
          · exact (ih b).trans (by rw [Nat.succ_sub_succ]; nlinarith)
        · rw [qBinom_eq_zero_of_lt (by omega)]; simp
  have hdeg_qBinom3 : ∀ a b, (qBinom3 a b).natDegree ≤ 3 * (b * (a - b)) := fun a b => by
    rw [qBinom3]
    exact (natDegree_comp_le).trans (by simp; nlinarith [hdeg_qBinom a b])
  have hdeg_prod : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ) (g : ℕ → ℕ),
      (∀ k ∈ s, (f k).natDegree ≤ g k) → (∏ k ∈ s, f k).natDegree ≤ ∑ k ∈ s, g k :=
    fun s f g hg => (natDegree_prod_le s f).trans (sum_le_sum hg)
  have hsum_Ico : ∀ a b : ℕ, a ≤ b → ∑ k ∈ Ico a b, k = (b * (b - 1) - a * (a - 1)) / 2 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [sum_Ico_succ_top hab, ih]
      have d1 : 2 ∣ b * (b - 1) := by
        cases b with
        | zero => simp
        | succ b => simpa [mul_comm] using (Nat.even_mul_succ_self b).two_dvd
      have d2 : 2 ∣ a * (a - 1) := by
        cases a with
        | zero => simp
        | succ a => simpa [mul_comm] using (Nat.even_mul_succ_self a).two_dvd
      have d3 : 2 ∣ (b + 1) * b := by simpa [mul_comm] using (Nat.even_mul_succ_self b).two_dvd
      obtain ⟨k1, hk1⟩ := d1; obtain ⟨k2, hk2⟩ := d2; obtain ⟨k3, hk3⟩ := d3
      have hle : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)
      have hsub1 : (b + 1 - 1) = b := by omega
      rw [hk1, hk2] at hle
      rw [hsub1, hk1, hk2, hk3]
      have : (2 * k1 - 2 * k2) / 2 = k1 - k2 := by omega
      have : (2 * k3 - 2 * k2) / 2 = k3 - k2 := by omega
      have : k2 ≤ k1 := by omega
      have : 2 * k3 = 2 * k1 + 2 * b := by
        cases b with
        | zero => simp at hk1 hk3; omega
        | succ m =>
          have : (m + 1) - 1 = m := by omega
          rw [this] at hk1
          nlinarith
      omega
  rw [polyD]
  apply (natDegree_sum_le _ _).trans
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ => ?_⟩
  dsimp only [Function.comp_apply, polyDnj]
  split_ifs with h1 h2
  · have hdeg1 : (X ^ (3 * j ^ 2 + 3 * j) : Polynomial ℤ).natDegree ≤ 3 * j ^ 2 + 3 * j := by simp
    have hdeg2 : (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + (X : Polynomial ℤ) ^ k + X ^ (2 * k))).natDegree ≤
        ∑ k ∈ Ico (3 * j + 2) (n - 3 * j), (2 * k) := by
      apply hdeg_prod; intro k _
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp) (by simp; omega))) (by simp))
    have hdeg3 : (qBinom3 (3 * j + 1) j).natDegree ≤ 3 * (j * (2 * j + 1)) := by
      simpa [show 3 * j + 1 - j = 2 * j + 1 by omega] using hdeg_qBinom3 (3 * j + 1) j
    have hdeg4 : (∏ k ∈ Ico (n - 3 * j) (n - j), (1 - (X : Polynomial ℤ) ^ (3 * k))).natDegree ≤
        ∑ k ∈ Ico (n - 3 * j) (n - j), (3 * k) := by
      apply hdeg_prod; intro k _
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have htot := natDegree_mul_le.trans (add_le_add
      (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add hdeg1 hdeg2)) hdeg3))
      hdeg4)
    rw [← mul_sum, ← mul_sum, hsum_Ico (3 * j + 2) (n - 3 * j) (by omega),
      hsum_Ico (n - 3 * j) (n - j) (by omega)] at htot
    exact htot.trans (nat_deg_case1 n j hn h1 h2)
  · set K0 := (n - 1) / 3
    have hdeg1 : (X ^ (3 * j ^ 2 + 3 * j) : Polynomial ℤ).natDegree ≤ 3 * j ^ 2 + 3 * j := by simp
    have hdeg2 : (qBinom3 (K0 + j + 1) (2 * j + 1)).natDegree ≤ 3 * ((2 * j + 1) * (K0 - j)) := by
      simpa [show K0 + j + 1 - (2 * j + 1) = K0 - j by omega] using hdeg_qBinom3 (K0 + j + 1) (2 * j + 1)
    have hdeg3 : (∏ k ∈ Ico (K0 + j + 2) (n - j), (1 - (X : Polynomial ℤ) ^ (3 * k))).natDegree ≤
        ∑ k ∈ Ico (K0 + j + 2) (n - j), (3 * k) := by
      apply hdeg_prod; intro k _
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hdeg4 : (∏ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), (1 - (X : Polynomial ℤ) ^ k)).natDegree ≤
        ∑ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), k := by
      apply hdeg_prod; intro k _
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hsum_ndvd : ∑ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), k =
        (∑ k ∈ Ico (n - 3 * j) (3 * j + 2), k) - 3 * (∑ m ∈ Ico (K0 - j + 1) (j + 1), m) := by
      have hsp := sum_filter_add_sum_filter_not (Ico (n - 3 * j) (3 * j + 2)) (fun k => 3 ∣ k) (fun k => k)
      have hdvd : ∑ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => 3 ∣ k), k =
          3 * ∑ m ∈ Ico (K0 - j + 1) (j + 1), m := by
        rw [mul_sum]
        apply sum_bij (fun k _ => k / 3)
        · intro k hk; rw [mem_filter, mem_Ico] at hk; rw [mem_Ico]; omega
        · intro k1 hk1 k2 hk2 h; rw [mem_filter] at hk1 hk2; omega
        · intro m hm; rw [mem_Ico] at hm
          exact ⟨3 * m, mem_filter.mpr ⟨mem_Ico.mpr (by omega), ⟨m, rfl⟩⟩, by omega⟩
        · intro k hk; rw [mem_filter] at hk; omega
      omega
    have htot := natDegree_mul_le.trans (add_le_add
      (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add hdeg1 hdeg2)) hdeg3))
      hdeg4)
    rw [← mul_sum, hsum_ndvd, hsum_Ico (K0 + j + 2) (n - j) (by omega),
      hsum_Ico (n - 3 * j) (3 * j + 2) (by omega),
      hsum_Ico (K0 - j + 1) (j + 1) (by omega)] at htot
    exact htot.trans (nat_deg_case2 n j hn h1 h2)
  · simp

lemma polyD_palindromic (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n ^ 2 - n - 2) :
    (polyD n).coeff m = (polyD n).coeff (n ^ 2 - n - 2 - m) := by
  apply coeff_reciprocal_of_aeval_Ioo (polyD_natDegree_le n hn) _ m hm
  intro x hx0 hx1
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
  have reg_inv : ∀ k : ℕ, k ≠ 0 → 1 - (x⁻¹) ^ k ≠ 0 := fun k hk => by
    rw [inv_pow]
    have hlt : x ^ k < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 hk
    have hpos : 0 < x ^ k := pow_pos hx0 k
    intro h0; have : x ^ k = 1 := by
      have : (x ^ k)⁻¹ = 1 := by linarith
      simpa using congr_arg Inv.inv this
    linarith
  simp only [polyD, map_sum, polyDnj_aeval x⁻¹ reg_inv, polyDnj_aeval x reg, mul_sum]
  exact sum_congr rfl fun j _ => valDnj_inv x hx0 hx1 n j hn

lemma polyE_natDegree_le (n : ℕ) (hn : 2 ≤ n) : (polyE n).natDegree ≤ n ^ 2 - n - 2 := by
  -- Use `valEnj` relation with `polyDnj`? Even easier: `polyE n = polyB n - X*(1+X^n)*polyD n`? No,
  -- `polyB n` has degree `n^2 - 1`. Prove directly on each `polyEnj` using `natDegree_mul_le`,
  -- OR prove `polyE_natDegree_le` via `polyE n` summands (identical to `polyD_natDegree_le`!)
  -- Wait: notice for `j ≤ (n-1)/6`: `deg(qFussCat3 j) + deg(qTri j) ≤ deg(qBinom3 (3j+1) j)`!
  -- Specifically: `deg(qFussCat3 j) ≤ 3*(j*(2j+1)) - 9j`? Wait: `qFussCat j` has `qBinom(3j+1, j)`
  -- and `X*(1+X^j+X^(2j))*qBinom(3j, j-1)`, both have degree `≤ j*(2j+1)`, so `qFussCat3` has
  -- `≤ 3*j*(2j+1)`? No, `qTri j` has degree `6j`, so sum is `≤ 3*j*(2j+1) + 6j` — WAIT,
  -- for `j = 1`, `deg(polyEnj n 1)` = `n^2 - n - 2 - 3j^2 - 6j`, which is LESS than `n^2 - n - 2`,
  -- ONLY if we know `deg(qFussCat3 j) ≤ 3*j*(2j+1) - 9j`!
  -- EVEN BETTER: check `polyE` degree via `polyB_eq_D_add_E`? No, `X*(1+X^n)*D` has deg `n^2 - 1`.
  -- Actually, proving `(qFussCat j).natDegree ≤ j * (2 * j + 1) - 3 * j` takes 4 LINES:
  -- `(1 - X^(3*j+1)) * qFussCat j = (1 - X) * qBinom (3*j+1) j`!!
  -- Since `1 - X^(3*j+1)` has leading coeff `-1 ≠ 0` and degree `3*j+1`,
  -- `natDegree_mul` gives `(3*j+1) + deg(qFussCat j) = 1 + deg(qBinom (3*j+1) j) ≤ 1 + j*(2*j+1)`!!
  -- OH!! THAT'S 6 LINES AND GIVES THE EXACT DEGREE OF `qFussCat`!!
  have hdeg_qBinom : ∀ a b, (qBinom a b).natDegree ≤ b * (a - b) := by
    intro a b
    induction a generalizing b with
    | zero => cases b <;> simp [qBinom]
    | succ a ih =>
      cases b with
      | zero => simp [qBinom]
      | succ b =>
        by_cases hba : b + 1 ≤ a + 1
        · rw [qBinom]
          apply (natDegree_add_le _ _).trans (max_le _ _)
          · by_cases hlt : a < b + 1
            · rw [qBinom_eq_zero_of_lt hlt, mul_zero]; simp
            · calc (X ^ (b + 1) * qBinom a (b + 1)).natDegree
                  ≤ (X ^ (b + 1) : Polynomial ℤ).natDegree + (qBinom a (b + 1)).natDegree := natDegree_mul_le
                _ ≤ (b + 1) + (b + 1) * (a - (b + 1)) := by gcongr; simp; exact ih (b + 1)
                _ = (b + 1) * (a + 1 - (b + 1)) := by
                    have : a + 1 - (b + 1) = 1 + (a - (b + 1)) := by omega
                    rw [this]; ring
          · exact (ih b).trans (by rw [Nat.succ_sub_succ]; nlinarith)
        · rw [qBinom_eq_zero_of_lt (by omega)]; simp
  have hdeg_qBinom3 : ∀ a b, (qBinom3 a b).natDegree ≤ 3 * (b * (a - b)) := fun a b => by
    rw [qBinom3]; exact (natDegree_comp_le).trans (by simp; nlinarith [hdeg_qBinom a b])
  have hdeg_qFussCat3 : ∀ j, (qFussCat3 j).natDegree + 9 * j + 3 ≤ 3 + 3 * (j * (2 * j + 1)) := by
    intro j
    have hmul : (1 - (X : Polynomial ℤ) ^ (9 * j + 3)) * qFussCat3 j =
        (1 - X ^ 3) * qBinom3 (3 * j + 1) j := by
      apply poly_eq_of_aeval_eq_Ioo
      intro x hx0 hx1
      have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
        ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
      simp only [map_mul, map_sub, map_one, map_pow, aeval_X,
        qFussCat3_aeval x reg j, qBinom3_aeval x reg (3 * j + 1) j (by omega),
        show 3 * j + 1 - j = 2 * j + 1 by omega]
      have hd : 1 - x ^ (9 * j + 3) ≠ 0 := reg _ (by omega)
      field_simp
    have hne_lhs : (1 - (X : Polynomial ℤ) ^ (9 * j + 3)) ≠ 0 := by
      intro h; have := congr_arg (fun p => p.coeff 0) h; simp at this
    have hdeg_lhs : (1 - (X : Polynomial ℤ) ^ (9 * j + 3)).natDegree = 9 * j + 3 := by
      rw [show (1 - (X : Polynomial ℤ) ^ (9 * j + 3)) = -(X ^ (9 * j + 3) - C 1) by simp,
        natDegree_neg, natDegree_X_pow_sub_C]
    by_cases hfz : qFussCat3 j = 0
    · rw [hfz, natDegree_zero]
      rcases j with _ | j <;> nlinarith
    · have := congr_arg natDegree hmul
      rw [natDegree_mul hne_lhs hfz, hdeg_lhs] at this
      have hr : ((1 - (X : Polynomial ℤ) ^ 3) * qBinom3 (3 * j + 1) j).natDegree ≤
          3 + 3 * (j * (2 * j + 1)) := by
        calc _ ≤ (1 - (X : Polynomial ℤ) ^ 3).natDegree + (qBinom3 (3 * j + 1) j).natDegree := natDegree_mul_le
          _ ≤ 3 + 3 * (j * (2 * j + 1)) := by
              gcongr
              · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
              · simpa [show 3 * j + 1 - j = 2 * j + 1 by omega] using hdeg_qBinom3 (3 * j + 1) j
      omega
  have hdeg_qTri : ∀ j, (qTri j).natDegree ≤ 6 * j := by
    intro j
    have hmul := qTri_mul j
    have hne : (1 + (X : Polynomial ℤ) + X ^ 2) ≠ 0 := by
      intro h; have := congr_arg (fun p => p.coeff 0) h; simp at this
    have hdeg2 : (1 + (X : Polynomial ℤ) + X ^ 2).natDegree = 2 := by
      rw [show (1 + (X : Polynomial ℤ) + X ^ 2) = X ^ 2 + (X + 1) by ring]
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · calc (X + 1 : Polynomial ℤ).natDegree ≤ max (X : Polynomial ℤ).natDegree (1 : Polynomial ℤ).natDegree :=
              natDegree_add_le _ _
          _ < (X ^ 2 : Polynomial ℤ).natDegree := by simp
    by_cases htz : qTri j = 0
    · rw [htz]; simp
    · have := congr_arg natDegree hmul
      rw [natDegree_mul hne htz, hdeg2] at this
      have hr : (1 + (X : Polynomial ℤ) ^ (3 * j + 1) + X ^ (6 * j + 2)).natDegree ≤ 6 * j + 2 := by
        exact (natDegree_add_le _ _).trans (max_le
          ((natDegree_add_le _ _).trans (max_le (by simp) (by simp; omega))) (by simp))
      omega
  have hdeg_prod : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ) (g : ℕ → ℕ),
      (∀ k ∈ s, (f k).natDegree ≤ g k) → (∏ k ∈ s, f k).natDegree ≤ ∑ k ∈ s, g k :=
    fun s f g hg => (natDegree_prod_le s f).trans (sum_le_sum hg)
  have hsum_Ico : ∀ a b : ℕ, a ≤ b → ∑ k ∈ Ico a b, k = (b * (b - 1) - a * (a - 1)) / 2 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [sum_Ico_succ_top hab, ih]
      have d1 : 2 ∣ b * (b - 1) := by
        cases b with
        | zero => simp
        | succ b => simpa [mul_comm] using (Nat.even_mul_succ_self b).two_dvd
      have d2 : 2 ∣ a * (a - 1) := by
        cases a with
        | zero => simp
        | succ a => simpa [mul_comm] using (Nat.even_mul_succ_self a).two_dvd
      have d3 : 2 ∣ (b + 1) * b := by simpa [mul_comm] using (Nat.even_mul_succ_self b).two_dvd
      obtain ⟨k1, hk1⟩ := d1; obtain ⟨k2, hk2⟩ := d2; obtain ⟨k3, hk3⟩ := d3
      have hle : a * (a - 1) ≤ b * (b - 1) := Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1)
      have hsub1 : (b + 1 - 1) = b := by omega
      rw [hk1, hk2] at hle
      rw [hsub1, hk1, hk2, hk3]
      have : (2 * k1 - 2 * k2) / 2 = k1 - k2 := by omega
      have : (2 * k3 - 2 * k2) / 2 = k3 - k2 := by omega
      have : k2 ≤ k1 := by omega
      have : 2 * k3 = 2 * k1 + 2 * b := by
        cases b with
        | zero => simp at hk1 hk3; omega
        | succ m =>
          have : (m + 1) - 1 = m := by omega
          rw [this] at hk1
          nlinarith
      omega
  rw [polyE]
  apply (natDegree_sum_le _ _).trans
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j _ => ?_⟩
  dsimp only [Function.comp_apply, polyEnj]
  split_ifs with h1 h2 h3
  · -- Case 1: j ≤ (n - 1) / 6
    have hdeg1 : (X ^ (3 * j ^ 2 + 3 * j) : Polynomial ℤ).natDegree ≤ 3 * j ^ 2 + 3 * j := by simp
    have hdeg2 : (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + (X : Polynomial ℤ) ^ k + X ^ (2 * k))).natDegree ≤
        ∑ k ∈ Ico (3 * j + 2) (n - 3 * j), (2 * k) := by
      apply hdeg_prod; intro k _
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp) (by simp; omega))) (by simp))
    have hdeg34 : (qFussCat3 j).natDegree + (qTri j).natDegree ≤ 3 * (j * (2 * j + 1)) := by
      linarith [hdeg_qFussCat3 j, hdeg_qTri j]
    have hdeg5 : (∏ k ∈ Ico (n - 3 * j) (n - j), (1 - (X : Polynomial ℤ) ^ (3 * k))).natDegree ≤
        ∑ k ∈ Ico (n - 3 * j) (n - j), (3 * k) := by
      apply hdeg_prod; intro k _
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have htot : (X ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + (X : Polynomial ℤ) ^ k + X ^ (2 * k))) *
        qFussCat3 j * qTri j *
        ∏ k ∈ Ico (n - 3 * j) (n - j), (1 - X ^ (3 * k))).natDegree ≤
        (3 * j ^ 2 + 3 * j) +
        (∑ k ∈ Ico (3 * j + 2) (n - 3 * j), (2 * k)) +
        3 * (j * (2 * j + 1)) +
        (∑ k ∈ Ico (n - 3 * j) (n - j), (3 * k)) := by
      calc _ ≤ (X ^ (3 * j ^ 2 + 3 * j) *
            (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + (X : Polynomial ℤ) ^ k + X ^ (2 * k))) *
            qFussCat3 j * qTri j).natDegree +
            (∏ k ∈ Ico (n - 3 * j) (n - j), (1 - (X : Polynomial ℤ) ^ (3 * k))).natDegree := natDegree_mul_le
        _ ≤ ((X ^ (3 * j ^ 2 + 3 * j) *
            (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + (X : Polynomial ℤ) ^ k + X ^ (2 * k))) *
            qFussCat3 j).natDegree + (qTri j).natDegree) +
            (∑ k ∈ Ico (n - 3 * j) (n - j), (3 * k)) := add_le_add natDegree_mul_le hdeg5
        _ ≤ (((X ^ (3 * j ^ 2 + 3 * j) *
            (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + (X : Polynomial ℤ) ^ k + X ^ (2 * k)))).natDegree +
            (qFussCat3 j).natDegree) + (qTri j).natDegree) +
            (∑ k ∈ Ico (n - 3 * j) (n - j), (3 * k)) := by gcongr; exact natDegree_mul_le
        _ ≤ (((3 * j ^ 2 + 3 * j + ∑ k ∈ Ico (3 * j + 2) (n - 3 * j), 2 * k) +
            (qFussCat3 j).natDegree) + (qTri j).natDegree) +
            (∑ k ∈ Ico (n - 3 * j) (n - j), (3 * k)) := by
              gcongr; exact natDegree_mul_le.trans (add_le_add hdeg1 hdeg2)
        _ ≤ _ := by omega
    rw [← mul_sum, ← mul_sum, hsum_Ico (3 * j + 2) (n - 3 * j) (by omega),
      hsum_Ico (n - 3 * j) (n - j) (by omega)] at htot
    exact htot.trans (nat_deg_case1 n j hn h1 h2)
  · set K0 := (n - 1) / 3
    have hdeg1 : (X ^ (3 * j ^ 2 + 3 * j) : Polynomial ℤ).natDegree ≤ 3 * j ^ 2 + 3 * j := by simp
    have hdeg2 : (qBinom3 (K0 + j + 1) (2 * j + 1)).natDegree ≤ 3 * ((2 * j + 1) * (K0 - j)) := by
      simpa [show K0 + j + 1 - (2 * j + 1) = K0 - j by omega] using hdeg_qBinom3 (K0 + j + 1) (2 * j + 1)
    have hdeg1x : (1 - (X : Polynomial ℤ)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hdeg3 : (∏ k ∈ Ico (K0 + j + 2) (n - j), (1 - (X : Polynomial ℤ) ^ (3 * k))).natDegree ≤
        ∑ k ∈ Ico (K0 + j + 2) (n - j), (3 * k) := by
      apply hdeg_prod; intro k _
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hdeg4 : (∏ k ∈ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - (X : Polynomial ℤ) ^ k)).natDegree ≤
        ∑ k ∈ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), k := by
      apply hdeg_prod; intro k _
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hsum_le : ∑ k ∈ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), k + 1 ≤
        ∑ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), k := by
      have h3j1 : 3 * j + 1 ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k) :=
        mem_filter.mpr ⟨mem_Ico.mpr (by omega), by omega⟩
      have heq : (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k) =
          insert (3 * j + 1) ((Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k)) := by
        ext k; simp only [mem_filter, mem_Ico, mem_insert]; omega
      have hni : 3 * j + 1 ∉ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k) := by
        simp [mem_filter, mem_Ico]
      rw [heq, sum_insert hni]; omega
    have hsum_ndvd : ∑ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), k =
        (∑ k ∈ Ico (n - 3 * j) (3 * j + 2), k) - 3 * (∑ m ∈ Ico (K0 - j + 1) (j + 1), m) := by
      have hsp := sum_filter_add_sum_filter_not (Ico (n - 3 * j) (3 * j + 2)) (fun k => 3 ∣ k) (fun k => k)
      have hdvd : ∑ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => 3 ∣ k), k =
          3 * ∑ m ∈ Ico (K0 - j + 1) (j + 1), m := by
        rw [mul_sum]
        apply sum_bij (fun k _ => k / 3)
        · intro k hk; rw [mem_filter, mem_Ico] at hk; rw [mem_Ico]; omega
        · intro k1 hk1 k2 hk2 h; rw [mem_filter] at hk1 hk2; omega
        · intro m hm; rw [mem_Ico] at hm
          exact ⟨3 * m, mem_filter.mpr ⟨mem_Ico.mpr (by omega), ⟨m, rfl⟩⟩, by omega⟩
        · intro k hk; rw [mem_filter] at hk; omega
      omega
    have htot := natDegree_mul_le.trans (add_le_add
      (natDegree_mul_le.trans (add_le_add
        (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add hdeg1 hdeg2)) hdeg1x))
        hdeg3))
      hdeg4)
    have htot2 : (X ^ (3 * j ^ 2 + 3 * j) * qBinom3 (K0 + j + 1) (2 * j + 1) * (1 - X) *
        (∏ k ∈ Ico (K0 + j + 2) (n - j), (1 - X ^ (3 * k))) *
        ∏ k ∈ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - X ^ k)).natDegree ≤
        (3 * j ^ 2 + 3 * j) + 3 * ((2 * j + 1) * (K0 - j)) +
        3 * (∑ k ∈ Ico (K0 + j + 2) (n - j), k) +
        ((∑ k ∈ Ico (n - 3 * j) (3 * j + 2), k) - 3 * (∑ m ∈ Ico (K0 - j + 1) (j + 1), m)) := by
      rw [← mul_sum] at htot; omega
    rw [hsum_Ico (K0 + j + 2) (n - j) (by omega), hsum_Ico (n - 3 * j) (3 * j + 2) (by omega),
      hsum_Ico (K0 - j + 1) (j + 1) (by omega)] at htot2
    exact htot2.trans (nat_deg_case2 n j hn h1 h2)
  · -- Borderline: 3 * j + 1 = n
    have hj1 : 1 ≤ j := by omega
    have hdeg1 : (X ^ (3 * j ^ 2 + 3 * j) : Polynomial ℤ).natDegree ≤ 3 * j ^ 2 + 3 * j := by simp
    have hdeg2 : (∏ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - (X : Polynomial ℤ) ^ k)).natDegree ≤
        ∑ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), k := by
      apply hdeg_prod; intro k _
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hsum_b : ∑ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), k = 3 * j ^ 2 := by
      have hsp := sum_filter_add_sum_filter_not (Ico 1 (3 * j + 1)) (fun k => 3 ∣ k) (fun k => k)
      have hdvd : ∑ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => 3 ∣ k), k = 3 * ∑ m ∈ Ico 1 (j + 1), m := by
        rw [mul_sum]
        apply sum_bij (fun k _ => k / 3)
        · intro k hk; rw [mem_filter, mem_Ico] at hk; rw [mem_Ico]; omega
        · intro k1 hk1 k2 hk2 h; rw [mem_filter] at hk1 hk2; omega
        · intro m hm; rw [mem_Ico] at hm
          exact ⟨3 * m, mem_filter.mpr ⟨mem_Ico.mpr (by omega), ⟨m, rfl⟩⟩, by omega⟩
        · intro k hk; rw [mem_filter] at hk; omega
      rw [hdvd, hsum_Ico 1 (3 * j + 1) (by omega), hsum_Ico 1 (j + 1) (by omega)] at hsp
      have d1 : 2 ∣ (3 * j + 1) * (3 * j) := by simpa [mul_comm] using (Nat.even_mul_succ_self (3 * j)).two_dvd
      have d2 : 2 ∣ (j + 1) * j := by simpa [mul_comm] using (Nat.even_mul_succ_self j).two_dvd
      obtain ⟨k1, hk1⟩ := d1; obtain ⟨k2, hk2⟩ := d2
      rw [show (3 * j + 1 - 1) = 3 * j by omega, show (j + 1 - 1) = j by omega,
        show 1 * (1 - 1) = 0 by decide, Nat.sub_zero, Nat.sub_zero, hk1, hk2,
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)] at hsp
      nlinarith
    have htot := natDegree_mul_le.trans (add_le_add hdeg1 hdeg2)
    rw [hsum_b] at htot
    refine htot.trans ?_
    have hsub1 : n ≤ n ^ 2 := by nlinarith
    have hsub2 : 2 ≤ n ^ 2 - n := by
      have h : n + 2 ≤ n ^ 2 := by nlinarith
      omega
    zify [hsub1, hsub2]
    have hnj : (n : ℤ) = 3 * j + 1 := by exact_mod_cast h3.symm
    nlinarith
  · simp

lemma polyF_reciprocal_polyE (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n ^ 2 - n - 2) :
    (polyF n).coeff m = (polyE n).coeff (n ^ 2 - n - 2 - m) := by
  apply coeff_reciprocal_of_aeval_Ioo (polyE_natDegree_le n hn) _ m hm
  intro x hx0 hx1
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
  have reg_inv : ∀ k : ℕ, k ≠ 0 → 1 - (x⁻¹) ^ k ≠ 0 := fun k hk => by
    rw [inv_pow]
    have hlt : x ^ k < 1 := pow_lt_one₀ (le_of_lt hx0) hx1 hk
    have hpos : 0 < x ^ k := pow_pos hx0 k
    intro h0; have : x ^ k = 1 := by
      have : (x ^ k)⁻¹ = 1 := by linarith
      simpa using congr_arg Inv.inv this
    linarith
  simp only [polyE, polyF, map_sum, polyEnj_aeval x⁻¹ reg_inv, polyFnj_aeval x reg, mul_sum]
  exact sum_congr rfl fun j _ => valEnj_inv x hx0 hx1 n j hn

-- ### Part 6: Auxiliary upper-bound functions `Dtilde, Etilde, Ftilde` and circle integral

def Dtilde (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 2 ≤ n then
    if j ≤ (n - 2) / 6 then
      r ^ (3 * j ^ 2 + 3 * j) *
      (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) *
      aeval r (qBinom3 (3 * j + 1) j) *
      (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)))
    else
      let K := (n - 1) / 3
      r ^ (3 * j ^ 2 + 3 * j) *
      aeval r (qBinom3 (K + j + 1) (2 * j + 1)) *
      (∏ k ∈ Ico (K + j + 2) (n - j), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
  else 0

def Etilde (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 2 ≤ n then
    if j ≤ (n - 2) / 6 then
      if j ≤ 3 then
        r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) *
        aeval r (qFussCat3 j) * (∑ m ∈ range (6 * j + 1), r ^ m) *
        (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)))
      else
        2 * (∑ m ∈ range (6 * j + 1), r ^ m) * Dtilde n j r
    else
      let K := (n - 1) / 3
      r ^ (3 * j ^ 2 + 3 * j) *
      aeval r (qBinom3 (K + j + 1) (2 * j + 1)) *
      (1 + r) *
      (∏ k ∈ Ico (K + j + 2) (n - j), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
  else if 3 * j + 1 = n then
    r ^ (3 * j ^ 2 + 3 * j) *
    (∏ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
  else 0

def Ftilde (n j : ℕ) (r : ℝ) : ℝ :=
  if 3 * j + 2 ≤ n then r ^ (3 * j) * Etilde n j r
  else if 3 * j + 1 = n then
    r ^ (3 * j ^ 2 - 2) *
    (∏ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
  else 0

lemma aeval_nonneg_of_coeff_nonneg (p : Polynomial ℤ) (hp : ∀ m, 0 ≤ p.coeff m)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ aeval r p := by
  rw [aeval_eq_sum_range]
  exact sum_nonneg fun i _ => by
    rw [zsmul_eq_mul]
    exact mul_nonneg (by exact_mod_cast hp i) (pow_nonneg hr i)

lemma norm_one_add_add_le (q : ℂ) (k : ℕ) :
    ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ ≤ 1 + ‖q‖ ^ k + ‖q‖ ^ (2 * k) := by
  calc ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖
      ≤ ‖(1 : ℂ) + q ^ k‖ + ‖q ^ (2 * k)‖ := norm_add_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖q ^ k‖) + ‖q ^ (2 * k)‖ := by gcongr; exact norm_add_le _ _
    _ = 1 + ‖q‖ ^ k + ‖q‖ ^ (2 * k) := by simp

lemma norm_one_sub_pow_le (q : ℂ) (k : ℕ) :
    ‖(1 : ℂ) - q ^ k‖ ≤ 1 + ‖q‖ ^ k := by
  calc ‖(1 : ℂ) - q ^ k‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ k‖ := norm_sub_le _ _
    _ = 1 + ‖q‖ ^ k := by simp

lemma norm_aeval_polyDnj_le (n j : ℕ) (q : ℂ) :
    ‖aeval q (polyDnj n j)‖ ≤ Dtilde n j ‖q‖ := by
  set r := ‖q‖
  have hr : 0 ≤ r := norm_nonneg q
  unfold polyDnj Dtilde
  split_ifs with h1 h2
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, aeval_X, norm_mul, norm_pow,
      norm_prod]
    have hqb : 0 ≤ aeval r (qBinom3 (3 * j + 1) j) :=
      aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) hr
    have h1n : 0 ≤ ∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k)) :=
      prod_nonneg fun _ _ => by positivity
    have h2n : 0 ≤ ∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)) :=
      prod_nonneg fun _ _ => by positivity
    gcongr
    · exact norm_one_add_add_le q _
    · exact norm_aeval_poly_le_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) q
    · exact norm_one_sub_pow_le q _
  · simp only [map_mul, map_pow, map_prod, map_sub, map_one, aeval_X, norm_mul, norm_pow, norm_prod]
    have hqb : 0 ≤ aeval r (qBinom3 ((n - 1) / 3 + j + 1) (2 * j + 1)) :=
      aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) hr
    gcongr
    · exact norm_aeval_poly_le_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) q
    · exact norm_one_sub_pow_le q _
    · exact norm_one_sub_pow_le q _
  · simp

lemma norm_aeval_polyEnj_le (n j : ℕ) (q : ℂ) (hq1 : ‖q‖ ≤ 1) :
    ‖aeval q (polyEnj n j)‖ ≤ Etilde n j ‖q‖ := by
  set r := ‖q‖
  have hr : 0 ≤ r := norm_nonneg q
  unfold polyEnj Etilde
  split_ifs with h1 h2 h3 h4
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, aeval_X, norm_mul, norm_pow,
      norm_prod]
    have hfc : 0 ≤ aeval r (qFussCat3 j) :=
      aeval_nonneg_of_coeff_nonneg _ (qFussCat3_coeff_nonneg_of_le_three j h3) hr
    have htr : 0 ≤ ∑ m ∈ range (6 * j + 1), r ^ m := sum_nonneg fun _ _ => pow_nonneg hr _
    gcongr
    · exact norm_one_add_add_le q _
    · exact norm_aeval_poly_le_of_coeff_nonneg _ (qFussCat3_coeff_nonneg_of_le_three j h3) q
    · exact norm_aeval_qTri_le j q
    · exact norm_one_sub_pow_le q _
  · simp only [Dtilde, if_pos h1, if_pos h2, map_mul, map_pow, map_prod, map_add, map_sub, map_one,
      aeval_X, norm_mul, norm_pow, norm_prod]
    have hfc := norm_aeval_qFussCat3_le_two_qBinom3 j (by omega) q hq1
    have htri := norm_aeval_qTri_le j q
    have hqb : 0 ≤ aeval r (qBinom3 (3 * j + 1) j) :=
      aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) hr
    have htr : 0 ≤ ∑ m ∈ range (6 * j + 1), r ^ m := sum_nonneg fun _ _ => pow_nonneg hr _
    have hp1 : ∏ k ∈ Ico (3 * j + 2) (n - 3 * j), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ ≤
        ∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k)) :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_one_add_add_le q k)
    have hp2 : ∏ k ∈ Ico (n - 3 * j) (n - j), ‖(1 : ℂ) - q ^ (3 * k)‖ ≤
        ∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)) :=
      prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_one_sub_pow_le q (3 * k))
    have hstep : r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
        ‖aeval q (qFussCat3 j)‖ * ‖aeval q (qTri j)‖ *
        (∏ k ∈ Ico (n - 3 * j) (n - j), ‖(1 : ℂ) - q ^ (3 * k)‖) ≤
        r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) *
        (2 * aeval r (qBinom3 (3 * j + 1) j)) * (∑ m ∈ range (6 * j + 1), r ^ m) *
        (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k))) := by
      gcongr
    linarith
  · simp only [map_mul, map_pow, map_prod, map_sub, map_one, aeval_X, norm_mul, norm_pow, norm_prod]
    have hqb : 0 ≤ aeval r (qBinom3 ((n - 1) / 3 + j + 1) (2 * j + 1)) :=
      aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) hr
    gcongr
    · exact norm_aeval_poly_le_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) q
    · exact (norm_sub_le _ _).trans (by simp [r])
    · exact norm_one_sub_pow_le q _
    · exact norm_one_sub_pow_le q _
  · simp only [map_mul, map_pow, map_prod, map_sub, map_one, aeval_X, norm_mul, norm_pow, norm_prod]
    gcongr
    exact norm_one_sub_pow_le q _
  · simp

lemma norm_aeval_polyFnj_le (n j : ℕ) (q : ℂ) (hq1 : ‖q‖ ≤ 1) :
    ‖aeval q (polyFnj n j)‖ ≤ Ftilde n j ‖q‖ := by
  unfold polyFnj Ftilde
  split_ifs with h1 h2
  · rw [map_mul, map_pow, aeval_X, norm_mul, norm_pow]
    gcongr
    exact norm_aeval_polyEnj_le n j q hq1
  · simp only [map_mul, map_pow, map_prod, map_sub, map_one, aeval_X, norm_mul, norm_pow, norm_prod]
    gcongr
    exact norm_one_sub_pow_le q _
  · simp

end WangMod1

namespace WangMod2

open Polynomial Finset BigOperators Real

-- ### Part 1: `qBinom` second Pascal identity and Universal Finite Jacobi Triple Product

def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => X ^ (k + 1) * qBinom n (k + 1) + qBinom n k

lemma qBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) : qBinom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [qBinom, ih (by omega), ih (by omega)]; ring

lemma qBinom_self (n : ℕ) : qBinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qBinom, qBinom_eq_zero_of_lt (by omega), ih]; ring

lemma qBinom_mul_one_sub (n k : ℕ) (hk : k ≤ n) :
    (1 - X ^ (k + 1)) * qBinom n (k + 1) = (1 - X ^ (n - k)) * qBinom n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp [qBinom]
  | succ n ih =>
    cases k with
    | zero =>
      by_cases hn0 : n = 0
      · subst hn0; simp [qBinom]
      · rw [qBinom, qBinom, Nat.sub_zero]
        have hih := ih 0 (Nat.zero_le n)
        rw [Nat.sub_zero, qBinom] at hih
        simp only [zero_add, qBinom] at hih ⊢
        calc (1 - (X : Polynomial ℤ) ^ 1) * (X ^ 1 * qBinom n 1 + 1)
            = X * ((1 - X ^ 1) * qBinom n 1) + (1 - X) := by ring
          _ = X * ((1 - X ^ n) * 1) + (1 - X) := by rw [hih]
          _ = (1 - X ^ (n + 1)) * 1 := by rw [pow_succ']; ring
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · rw [hkn, Nat.sub_self, qBinom_eq_zero_of_lt (by omega)]; simp
      · have hk_le : k + 1 ≤ n := by omega
        have h1 := ih (k + 1) hk_le
        have h2 := ih k (by omega)
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub1, qBinom, qBinom]
        have p1 : (X : Polynomial ℤ) ^ (k + 2) * X ^ (n - (k + 1)) = X ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        have p2 : (X : Polynomial ℤ) ^ (k + 1) * X ^ (n - k) = X ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        calc (1 - (X : Polynomial ℤ) ^ (k + 2)) * (X ^ (k + 2) * qBinom n (k + 2) + qBinom n (k + 1))
            = X ^ (k + 2) * ((1 - X ^ (k + 2)) * qBinom n (k + 2)) + (1 - X ^ (k + 2)) * qBinom n (k + 1) := by ring
          _ = X ^ (k + 2) * ((1 - X ^ (n - (k + 1))) * qBinom n (k + 1)) + (1 - X ^ (k + 2)) * qBinom n (k + 1) := by rw [h1]
          _ = (1 - X ^ (n + 1)) * qBinom n (k + 1) := by linear_combination -qBinom n (k + 1) * p1
          _ = (1 - X ^ (n - k)) * X ^ (k + 1) * qBinom n (k + 1) + (1 - X ^ (k + 1)) * qBinom n (k + 1) := by
                linear_combination qBinom n (k + 1) * p2
          _ = (1 - X ^ (n - k)) * X ^ (k + 1) * qBinom n (k + 1) + (1 - X ^ (n - k)) * qBinom n k := by rw [h2]
          _ = (1 - X ^ (n - k)) * (X ^ (k + 1) * qBinom n (k + 1) + qBinom n k) := by ring

lemma qBinom_pascal2 (n k : ℕ) (hk : k ≤ n) :
    qBinom (n + 1) (k + 1) = qBinom n (k + 1) + X ^ (n - k) * qBinom n k := by
  rw [qBinom]
  have h := qBinom_mul_one_sub n k hk
  linear_combination -h

lemma qBinom_two_step (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * N + 1) :
    qBinom (2 * N + 2) j =
      (1 + X ^ (2 * N + 1)) * qBinom (2 * N) (j - 1) +
      X ^ j * qBinom (2 * N) j +
      X ^ (2 * N + 2 - j) * (if 2 ≤ j then qBinom (2 * N) (j - 2) else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega, qBinom_pascal2 (2 * N + 1) m (by omega)]
  have h1 : qBinom (2 * N + 1) (m + 1) = X ^ (m + 1) * qBinom (2 * N) (m + 1) + qBinom (2 * N) m := rfl
  rw [h1]
  cases m with
  | zero =>
    simp only [Nat.sub_zero, Nat.add_sub_cancel, qBinom, show ¬ 2 ≤ 1 by omega, ↓reduceIte,
      mul_zero, add_zero]
    ring
  | succ m =>
    have h2 : qBinom (2 * N + 1) (m + 1) = X ^ (m + 1) * qBinom (2 * N) (m + 1) + qBinom (2 * N) m := rfl
    rw [h2, if_pos (by omega : 2 ≤ m + 1 + 1)]
    have hsub : 2 * N + 1 - (m + 1) = 2 * N - m := by omega
    have hsub2 : 2 * N + 2 - (m + 1 + 1) = 2 * N - m := by omega
    have hsub3 : m + 1 + 1 - 1 = m + 1 := by omega
    have hsub4 : m + 1 + 1 - 2 = m := by omega
    rw [hsub, hsub2, hsub3, hsub4]
    have hp : (X : Polynomial ℤ) ^ (2 * N - m) * X ^ (m + 1) = X ^ (2 * N + 1) := by
      rw [← pow_add]; congr 1; omega
    linear_combination qBinom (2 * N) (m + 1) * hp

def jtpMon {R : Type*} [CommRing R] (x y : R) (N k : ℕ) : R :=
  if N ≤ k then x ^ (k - N) * (x * y) ^ ((k - N) * (k - N - 1) / 2)
  else y ^ (N - k) * (x * y) ^ ((N - k) * (N - k - 1) / 2)

lemma jtpMon_shift {R : Type*} [CommRing R] (x y : R) (N k : ℕ) :
    jtpMon x y (N + 1) (k + 1) = jtpMon x y N k := by
  unfold jtpMon
  have hiff : N + 1 ≤ k + 1 ↔ N ≤ k := by omega
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp only [Nat.add_sub_add_right]

private lemma tri_succ (m : ℕ) : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ r =>
    have h1 : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
    rw [show r + 1 - 1 = r by omega, h1, Nat.add_mul_div_left _ _ (by decide)]

lemma jtpMon_mul_x {R : Type*} [CommRing R] (x y : R) (N k : ℕ) (hk : k ≤ 2 * N) :
    x * (x * y) ^ N * jtpMon x y N k = (x * y) ^ (2 * N - k) * jtpMon x y (N + 1) (k + 2) := by
  unfold jtpMon
  by_cases h1 : N ≤ k
  · rw [if_pos h1, if_pos (by omega : N + 1 ≤ k + 2)]
    set m := k - N
    have hm1 : k + 2 - (N + 1) = m + 1 := by omega
    rw [hm1, show m + 1 - 1 = m by omega]
    have hexp : N + m * (m - 1) / 2 = (2 * N - k) + (m + 1) * m / 2 := by
      rw [tri_succ m]; omega
    calc x * (x * y) ^ N * (x ^ m * (x * y) ^ (m * (m - 1) / 2))
        = (x * x ^ m) * ((x * y) ^ N * (x * y) ^ (m * (m - 1) / 2)) := by ring
      _ = x ^ (m + 1) * (x * y) ^ (N + m * (m - 1) / 2) := by rw [← pow_succ', ← pow_add]
      _ = x ^ (m + 1) * ((x * y) ^ (2 * N - k) * (x * y) ^ ((m + 1) * m / 2)) := by rw [hexp, pow_add (x * y)]
      _ = (x * y) ^ (2 * N - k) * (x ^ (m + 1) * (x * y) ^ ((m + 1) * m / 2)) := by ring
  · rw [if_neg h1]
    set r := N - k
    have hr1 : 1 ≤ r := by omega
    by_cases hr_eq : r = 1
    · rw [if_pos (by omega : N + 1 ≤ k + 2)]
      have hk_eq : k + 2 - (N + 1) = 0 := by omega
      have h2N : 2 * N - k = N + 1 := by omega
      rw [hr_eq, hk_eq, h2N]
      simp only [pow_zero, pow_one, Nat.sub_self, mul_zero, Nat.zero_div, mul_one]
      rw [pow_succ']; ring
    · rw [if_neg (by omega : ¬ N + 1 ≤ k + 2)]
      have hsub : N + 1 - (k + 2) = r - 1 := by omega
      rw [hsub]
      have hexp : N + 1 + r * (r - 1) / 2 = (2 * N - k) + (r - 1) * (r - 1 - 1) / 2 := by
        have ht := tri_succ (r - 1)
        rw [show r - 1 + 1 = r by omega] at ht
        rw [ht]; omega
      have hy : y ^ r = y * y ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      calc x * (x * y) ^ N * (y ^ r * (x * y) ^ (r * (r - 1) / 2))
          = y ^ (r - 1) * ((x * y) * (x * y) ^ N * (x * y) ^ (r * (r - 1) / 2)) := by rw [hy]; ring
        _ = y ^ (r - 1) * (x * y) ^ (N + 1 + r * (r - 1) / 2) := by
              rw [← pow_succ', ← pow_add]
        _ = y ^ (r - 1) * ((x * y) ^ (2 * N - k) * (x * y) ^ ((r - 1) * (r - 1 - 1) / 2)) := by
              rw [hexp, pow_add (x * y)]
        _ = (x * y) ^ (2 * N - k) * (y ^ (r - 1) * (x * y) ^ ((r - 1) * (r - 1 - 1) / 2)) := by ring

lemma jtpMon_mul_y {R : Type*} [CommRing R] (x y : R) (N k : ℕ) :
    y * (x * y) ^ N * jtpMon x y N k = (x * y) ^ k * jtpMon x y (N + 1) k := by
  unfold jtpMon
  by_cases h1 : k ≤ N
  · by_cases hEq : k = N
    · subst hEq
      rw [if_pos le_rfl, if_neg (by omega : ¬ k + 1 ≤ k)]
      simp only [Nat.sub_self, show k + 1 - k = 1 by omega, pow_zero, pow_one, mul_zero,
        Nat.zero_div, mul_one]
      ring
    · rw [if_neg (by omega : ¬ N ≤ k), if_neg (by omega : ¬ N + 1 ≤ k)]
      set r := N - k
      have hr1 : N + 1 - k = r + 1 := by omega
      rw [hr1, show r + 1 - 1 = r by omega]
      have hexp : N + r * (r - 1) / 2 = k + (r + 1) * r / 2 := by
        rw [tri_succ r]; omega
      calc y * (x * y) ^ N * (y ^ r * (x * y) ^ (r * (r - 1) / 2))
          = (y * y ^ r) * ((x * y) ^ N * (x * y) ^ (r * (r - 1) / 2)) := by ring
        _ = y ^ (r + 1) * (x * y) ^ (N + r * (r - 1) / 2) := by rw [← pow_succ', ← pow_add]
        _ = y ^ (r + 1) * ((x * y) ^ k * (x * y) ^ ((r + 1) * r / 2)) := by rw [hexp, pow_add (x * y)]
        _ = (x * y) ^ k * (y ^ (r + 1) * (x * y) ^ ((r + 1) * r / 2)) := by ring
  · rw [if_pos (by omega : N ≤ k), if_pos (by omega : N + 1 ≤ k)]
    set m := k - N
    have hm1 : 1 ≤ m := by omega
    have hsub : k - (N + 1) = m - 1 := by omega
    rw [hsub]
    have hexp : N + 1 + m * (m - 1) / 2 = k + (m - 1) * (m - 1 - 1) / 2 := by
      have ht := tri_succ (m - 1)
      rw [show m - 1 + 1 = m by omega] at ht
      rw [ht]; omega
    have hx : x ^ m = x * x ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    calc y * (x * y) ^ N * (x ^ m * (x * y) ^ (m * (m - 1) / 2))
        = x ^ (m - 1) * ((x * y) * (x * y) ^ N * (x * y) ^ (m * (m - 1) / 2)) := by rw [hx]; ring
      _ = x ^ (m - 1) * (x * y) ^ (N + 1 + m * (m - 1) / 2) := by rw [← pow_succ', ← pow_add]
      _ = x ^ (m - 1) * ((x * y) ^ k * (x * y) ^ ((m - 1) * (m - 1 - 1) / 2)) := by rw [hexp, pow_add (x * y)]
      _ = (x * y) ^ k * (x ^ (m - 1) * (x * y) ^ ((m - 1) * (m - 1 - 1) / 2)) := by ring

theorem finite_jtp {R : Type*} [CommRing R] (x y : R) (N : ℕ) :
    (∏ k ∈ range N, (1 + x * (x * y) ^ k) * (1 + y * (x * y) ^ k)) =
      ∑ k ∈ range (2 * N + 1), aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k := by
  induction N with
  | zero => simp [qBinom, jtpMon]
  | succ N ih =>
    rw [prod_range_succ, ih]
    have hfac : (1 + x * (x * y) ^ N) * (1 + y * (x * y) ^ N) =
        (1 + (x * y) ^ (2 * N + 1)) + x * (x * y) ^ N + y * (x * y) ^ N := by
      rw [pow_succ', show (x * y) ^ (2 * N) = (x * y) ^ N * (x * y) ^ N by rw [← pow_add]; congr 1; ring]
      ring
    rw [hfac, sum_mul]
    have hdist : ∀ k, aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k *
        ((1 + (x * y) ^ (2 * N + 1)) + x * (x * y) ^ N + y * (x * y) ^ N) =
        aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k * (1 + (x * y) ^ (2 * N + 1)) +
        aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k * (x * (x * y) ^ N) +
        aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k * (y * (x * y) ^ N) := fun k => by ring
    simp_rw [hdist, sum_add_distrib]
    have s1 : ∑ k ∈ range (2 * N + 1),
        aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k * (1 + (x * y) ^ (2 * N + 1)) =
        ∑ j ∈ range (2 * N + 3),
          (if 1 ≤ j ∧ j ≤ 2 * N + 1 then
            (1 + (x * y) ^ (2 * N + 1)) * aeval (x * y) (qBinom (2 * N) (j - 1)) * jtpMon x y (N + 1) j
          else 0) := by
      rw [sum_ite, sum_const_zero, add_zero]
      apply sum_bij (fun k _ => k + 1)
      · intro k hk; rw [mem_range] at hk; rw [mem_filter, mem_range]; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [mem_filter, mem_range] at hj
        exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
      · intro k _; rw [Nat.add_sub_cancel, jtpMon_shift]; ring
    have s2 : ∑ k ∈ range (2 * N + 1),
        aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k * (x * (x * y) ^ N) =
        ∑ j ∈ range (2 * N + 3),
          (if 2 ≤ j then
            (x * y) ^ (2 * N + 2 - j) * aeval (x * y) (qBinom (2 * N) (j - 2)) * jtpMon x y (N + 1) j
          else 0) := by
      rw [sum_ite, sum_const_zero, add_zero]
      apply sum_bij (fun k _ => k + 2)
      · intro k hk; rw [mem_range] at hk; rw [mem_filter, mem_range]; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [mem_filter, mem_range] at hj
        exact ⟨j - 2, mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [mem_range] at hk
        rw [show k + 2 - 2 = k by omega, show 2 * N + 2 - (k + 2) = 2 * N - k by omega]
        have hm := jtpMon_mul_x x y N k (by omega)
        calc aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k * (x * (x * y) ^ N)
            = aeval (x * y) (qBinom (2 * N) k) * (x * (x * y) ^ N * jtpMon x y N k) := by ring
          _ = aeval (x * y) (qBinom (2 * N) k) * ((x * y) ^ (2 * N - k) * jtpMon x y (N + 1) (k + 2)) := by rw [hm]
          _ = _ := by ring
    have s3 : ∑ k ∈ range (2 * N + 1),
        aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k * (y * (x * y) ^ N) =
        ∑ j ∈ range (2 * N + 3),
          (if j ≤ 2 * N then
            (x * y) ^ j * aeval (x * y) (qBinom (2 * N) j) * jtpMon x y (N + 1) j
          else 0) := by
      rw [sum_ite, sum_const_zero, add_zero]
      apply sum_bij (fun k _ => k)
      · intro k hk; rw [mem_range] at hk; rw [mem_filter, mem_range]; omega
      · intro _ _ _ _ h; exact h
      · intro j hj; rw [mem_filter, mem_range] at hj
        exact ⟨j, mem_range.mpr (by omega), rfl⟩
      · intro k _
        have hm := jtpMon_mul_y x y N k
        calc aeval (x * y) (qBinom (2 * N) k) * jtpMon x y N k * (y * (x * y) ^ N)
            = aeval (x * y) (qBinom (2 * N) k) * (y * (x * y) ^ N * jtpMon x y N k) := by ring
          _ = aeval (x * y) (qBinom (2 * N) k) * ((x * y) ^ k * jtpMon x y (N + 1) k) := by rw [hm]
          _ = _ := by ring
    rw [s1, s2, s3, ← sum_add_distrib, ← sum_add_distrib, show 2 * (N + 1) + 1 = 2 * N + 3 by ring]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_neg (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ 2 * N + 1)), if_neg (by omega : ¬ 2 ≤ 0),
        if_pos (Nat.zero_le _)]
      simp [qBinom]
    · by_cases hjtop : j = 2 * N + 2
      · subst hjtop
        rw [if_neg (by omega : ¬ (1 ≤ 2 * N + 2 ∧ 2 * N + 2 ≤ 2 * N + 1)),
          if_pos (by omega : 2 ≤ 2 * N + 2), if_neg (by omega : ¬ 2 * N + 2 ≤ 2 * N),
          show 2 * (N + 1) = 2 * N + 2 by ring]
        simp [qBinom_self]
      · have hstep := congr_arg (aeval (x * y)) (qBinom_two_step N j (by omega) (by omega))
        simp only [map_add, map_mul, map_one, map_pow, aeval_X] at hstep
        rw [show 2 * (N + 1) = 2 * N + 2 by ring, hstep]
        rw [if_pos (by omega : 1 ≤ j ∧ j ≤ 2 * N + 1)]
        by_cases hj_le : j ≤ 2 * N
        · rw [if_pos hj_le]
          by_cases hj2 : 2 ≤ j
          · rw [if_pos hj2, if_pos hj2]; ring
          · rw [if_neg hj2, if_neg hj2, map_zero]; ring
        · have hj_eq : j = 2 * N + 1 := by omega
          rw [if_neg hj_le, hj_eq, qBinom_eq_zero_of_lt (by omega : 2 * N < 2 * N + 1), map_zero]
          by_cases hj2 : 2 ≤ 2 * N + 1
          · rw [if_pos hj2, if_pos hj2]; ring
          · rw [if_neg hj2, if_neg hj2, map_zero]; ring

-- ### Part 2: Pure `Polynomial ℤ` Jacobi Triple Product mod-`X^(s*N)` congruence

def qfacPoly (s m : ℕ) : Polynomial ℤ :=
  ∏ k ∈ range m, (1 - X ^ (s * (k + 1)))

lemma qfacPoly_succ (s m : ℕ) : qfacPoly s (m + 1) = qfacPoly s m * (1 - X ^ (s * (m + 1))) := by
  simp [qfacPoly, prod_range_succ]

lemma qfacPoly_zero (s : ℕ) : qfacPoly s 0 = 1 := by simp [qfacPoly]

lemma qfacPoly_coeff_zero (s m : ℕ) (hs : 1 ≤ s) : (qfacPoly s m).coeff 0 = 1 := by
  induction m with
  | zero => simp [qfacPoly_zero]
  | succ m ih =>
    rw [qfacPoly_succ, mul_coeff_zero, ih, coeff_sub, coeff_one_zero, coeff_X_pow,
      if_neg (by nlinarith : 0 ≠ s * (m + 1))]
    ring

lemma qfacPoly_ne_zero (s m : ℕ) (hs : 1 ≤ s) : qfacPoly s m ≠ 0 := by
  intro h
  have := congr_arg (fun p => p.coeff 0) h
  rw [qfacPoly_coeff_zero s m hs, coeff_zero] at this
  omega

lemma aeval_poly_eq_comp {inst : Algebra ℤ (Polynomial ℤ)} (p q : Polynomial ℤ) :
    aeval q p = p.comp q := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, add_comp, ha, hb]
  | monomial n c =>
    rw [aeval_monomial, monomial_comp]
    congr 1
    rw [eq_intCast]
    exact (C_eq_intCast c).symm

lemma qBinom_comp_mul_qfacPoly (s n k : ℕ) (hk : k ≤ n) :
    (qBinom n k).comp (X ^ s) * qfacPoly s k * qfacPoly s (n - k) = qfacPoly s n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [qBinom, qfacPoly_zero]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom, qfacPoly_zero]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · rw [hkn, Nat.sub_self, qBinom_self, qfacPoly_zero]; simp
      · have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [qBinom, add_comp, mul_comp, pow_comp, X_comp, ← pow_mul, hsub1]
        have h1 := ih (k + 1) (by omega)
        have h2 := ih k (by omega)
        rw [qfacPoly_succ s n, qfacPoly_succ s k, hsub2, qfacPoly_succ s (n - (k + 1))]
        rw [show n - (k + 1) + 1 = n - k by omega]
        have h1' : (qBinom n (k + 1)).comp (X ^ s) * (qfacPoly s k * (1 - X ^ (s * (k + 1)))) *
            qfacPoly s (n - (k + 1)) = qfacPoly s n := by
          simpa [qfacPoly_succ] using h1
        have h2' : (qBinom n k).comp (X ^ s) * qfacPoly s k *
            (qfacPoly s (n - (k + 1)) * (1 - X ^ (s * (n - k)))) = qfacPoly s n := by
          have h2tmp := h2
          rw [hsub2, qfacPoly_succ, ← hsub2] at h2tmp
          exact h2tmp
        have hpow : (X : Polynomial ℤ) ^ (s * (k + 1)) * X ^ (s * (n - k)) = X ^ (s * (n + 1)) := by
          rw [← pow_add]; congr 1; zify [show k ≤ n by omega]; ring
        calc ((X ^ (s * (k + 1)) * (qBinom n (k + 1)).comp (X ^ s) + (qBinom n k).comp (X ^ s)) *
              (qfacPoly s k * (1 - X ^ (s * (k + 1))))) *
              (qfacPoly s (n - (k + 1)) * (1 - X ^ (s * (n - k))))
            = X ^ (s * (k + 1)) * (1 - X ^ (s * (n - k))) *
                ((qBinom n (k + 1)).comp (X ^ s) * (qfacPoly s k * (1 - X ^ (s * (k + 1)))) *
                  qfacPoly s (n - (k + 1))) +
              (1 - X ^ (s * (k + 1))) *
                ((qBinom n k).comp (X ^ s) * qfacPoly s k *
                  (qfacPoly s (n - (k + 1)) * (1 - X ^ (s * (n - k))))) := by ring
          _ = X ^ (s * (k + 1)) * (1 - X ^ (s * (n - k))) * qfacPoly s n +
              (1 - X ^ (s * (k + 1))) * qfacPoly s n := by rw [h1', h2']
          _ = qfacPoly s n * (1 - X ^ (s * (n + 1))) := by linear_combination -qfacPoly s n * hpow

lemma coeff_prod_one_sub_eq_one {a b s M : ℕ} (hM : M ≤ s * (a + 1)) :
    ∀ m < M, (∏ k ∈ Ico a b, (1 - (X : Polynomial ℤ) ^ (s * (k + 1)))).coeff m = (1 : Polynomial ℤ).coeff m := by
  induction b with
  | zero => intro m _; simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [prod_Ico_succ_top hab]
      intro m hm
      rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by nlinarith : ¬ s * (b + 1) ≤ m),
        sub_zero]
      exact ih m hm
    · intro m _; rw [Ico_eq_empty (by omega), prod_empty]

lemma qfacPoly_eq_mul_Ico (s a b : ℕ) (hab : a ≤ b) :
    qfacPoly s b = qfacPoly s a * ∏ k ∈ Ico a b, (1 - (X : Polynomial ℤ) ^ (s * (k + 1))) := by
  unfold qfacPoly
  rw [range_eq_Ico, range_eq_Ico, ← prod_Ico_consecutive _ (Nat.zero_le a) hab]

lemma coeff_mul_congr_right {p q r : Polynomial ℤ} {M : ℕ}
    (h : ∀ m < M, p.coeff m = q.coeff m) : ∀ m < M, (p * r).coeff m = (q * r).coeff m := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro x hx
  have hx' : x.1 + x.2 = m := by simpa using hx
  rw [h x.1 (by omega)]

lemma coeff_mul_congr_left {p q r : Polynomial ℤ} {M : ℕ}
    (h : ∀ m < M, p.coeff m = q.coeff m) : ∀ m < M, (r * p).coeff m = (r * q).coeff m := by
  intro m hm; rw [mul_comm r p, mul_comm r q]; exact coeff_mul_congr_right h m hm

lemma jtpMon_neg_X_pow (a b N k : ℕ) :
    jtpMon (-(X : Polynomial ℤ) ^ a) (-(X : Polynomial ℤ) ^ b) N k =
      if N ≤ k then
        (-1 : Polynomial ℤ) ^ (k - N) * X ^ (a * (k - N) + (a + b) * ((k - N) * (k - N - 1) / 2))
      else
        (-1 : Polynomial ℤ) ^ (N - k) * X ^ (b * (N - k) + (a + b) * ((N - k) * (N - k - 1) / 2)) := by
  unfold jtpMon
  have hxy : (-(X : Polynomial ℤ) ^ a) * (-(X : Polynomial ℤ) ^ b) = X ^ (a + b) := by
    rw [neg_mul_neg, ← pow_add]
  rw [hxy]
  split_ifs
  · rw [show -(X : Polynomial ℤ) ^ a = (-1) * X ^ a by ring, mul_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add]
  · rw [show -(X : Polynomial ℤ) ^ b = (-1) * X ^ b by ring, mul_pow, ← pow_mul, ← pow_mul,
      mul_assoc, ← pow_add]

theorem poly_jtp_congr (a b N : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ m < (a + b) * N,
      (qfacPoly (a + b) N *
        ∏ k ∈ range N, (1 - (X : Polynomial ℤ) ^ (a + (a + b) * k)) *
          (1 - X ^ (b + (a + b) * k))).coeff m =
      (∑ k ∈ range (2 * N + 1), jtpMon (-(X : Polynomial ℤ) ^ a) (-(X : Polynomial ℤ) ^ b) N k).coeff m := by
  set s := a + b
  have hs : 1 ≤ s := by omega
  have hxy : (-(X : Polynomial ℤ) ^ a) * (-(X : Polynomial ℤ) ^ b) = X ^ s := by
    rw [neg_mul_neg, ← pow_add]
  have hprod_eq : (∏ k ∈ range N, (1 - (X : Polynomial ℤ) ^ (a + s * k)) * (1 - X ^ (b + s * k))) =
      ∏ k ∈ range N, (1 + (-(X : Polynomial ℤ) ^ a) * ((-(X : Polynomial ℤ) ^ a) * (-(X : Polynomial ℤ) ^ b)) ^ k) *
        (1 + (-(X : Polynomial ℤ) ^ b) * ((-(X : Polynomial ℤ) ^ a) * (-(X : Polynomial ℤ) ^ b)) ^ k) := by
    apply prod_congr rfl
    intro k _
    rw [hxy, ← pow_mul, neg_mul, neg_mul, ← pow_add, ← pow_add]
    ring
  rw [hprod_eq, finite_jtp (-(X : Polynomial ℤ) ^ a) (-(X : Polynomial ℤ) ^ b) N, mul_sum]
  intro m hm
  rw [finsetSum_coeff, finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [hxy, aeval_poly_eq_comp]
  -- Exact polynomial factorization of `qfacPoly s N * (qBinom (2*N) k).comp (X^s)`
  set u := max k (2 * N - k)
  set v := min k (2 * N - k)
  have hvN : v ≤ N := by omega
  have hNu : N ≤ u := by omega
  have hu2N : u ≤ 2 * N := by omega
  have hfac_prod : qfacPoly s k * qfacPoly s (2 * N - k) = qfacPoly s u * qfacPoly s v := by
    dsimp only [u, v]
    by_cases h : k ≤ 2 * N - k
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · rw [max_eq_left (by omega), min_eq_right (by omega)]
  have hquot : qfacPoly s N * (qBinom (2 * N) k).comp (X ^ s) =
      (∏ j ∈ Ico u (2 * N), (1 - (X : Polynomial ℤ) ^ (s * (j + 1)))) *
      (∏ j ∈ Ico v N, (1 - (X : Polynomial ℤ) ^ (s * (j + 1)))) := by
    have hmul : (qfacPoly s N * (qBinom (2 * N) k).comp (X ^ s)) * (qfacPoly s u * qfacPoly s v) =
        ((∏ j ∈ Ico u (2 * N), (1 - (X : Polynomial ℤ) ^ (s * (j + 1)))) *
         (∏ j ∈ Ico v N, (1 - (X : Polynomial ℤ) ^ (s * (j + 1))))) *
        (qfacPoly s u * qfacPoly s v) := by
      have hqb := qBinom_comp_mul_qfacPoly s (2 * N) k (by omega)
      calc _ = qfacPoly s N * ((qBinom (2 * N) k).comp (X ^ s) * (qfacPoly s u * qfacPoly s v)) := by ring
        _ = qfacPoly s N * ((qBinom (2 * N) k).comp (X ^ s) * qfacPoly s k * qfacPoly s (2 * N - k)) := by
              rw [← hfac_prod]; ring
        _ = qfacPoly s N * qfacPoly s (2 * N) := by rw [hqb]
        _ = (qfacPoly s v * ∏ j ∈ Ico v N, (1 - X ^ (s * (j + 1)))) *
            (qfacPoly s u * ∏ j ∈ Ico u (2 * N), (1 - X ^ (s * (j + 1)))) := by
              rw [qfacPoly_eq_mul_Ico s v N hvN, qfacPoly_eq_mul_Ico s u (2 * N) hu2N]
        _ = _ := by ring
    exact mul_right_cancel₀ (mul_ne_zero (qfacPoly_ne_zero s u hs) (qfacPoly_ne_zero s v hs)) hmul
  rw [← mul_assoc, hquot]
  -- Both Ico products agree with 1 mod X^(s * (v + 1))
  have h1 : ∀ t < s * (v + 1),
      (∏ j ∈ Ico u (2 * N), (1 - (X : Polynomial ℤ) ^ (s * (j + 1)))).coeff t = (1 : Polynomial ℤ).coeff t :=
    coeff_prod_one_sub_eq_one (by nlinarith)
  have h2 : ∀ t < s * (v + 1),
      (∏ j ∈ Ico v N, (1 - (X : Polynomial ℤ) ^ (s * (j + 1)))).coeff t = (1 : Polynomial ℤ).coeff t :=
    coeff_prod_one_sub_eq_one le_rfl
  have h12 : ∀ t < s * (v + 1),
      ((∏ j ∈ Ico u (2 * N), (1 - (X : Polynomial ℤ) ^ (s * (j + 1)))) *
       (∏ j ∈ Ico v N, (1 - (X : Polynomial ℤ) ^ (s * (j + 1))))).coeff t = (1 : Polynomial ℤ).coeff t := by
    intro t ht
    calc _ = (1 * ∏ j ∈ Ico v N, (1 - (X : Polynomial ℤ) ^ (s * (j + 1)))).coeff t :=
          coeff_mul_congr_right h1 t ht
      _ = (1 : Polynomial ℤ).coeff t := by rw [one_mul]; exact h2 t ht
  set P := (∏ j ∈ Ico u (2 * N), (1 - (X : Polynomial ℤ) ^ (s * (j + 1)))) *
    (∏ j ∈ Ico v N, (1 - (X : Polynomial ℤ) ^ (s * (j + 1))))
  -- Now multiply by `jtpMon (-X^a) (-X^b) N k = (-1)^d * X^e` and check `e + s * (v + 1) ≥ s * N`!
  have hkey : ∀ (c : ℕ) (hc : 1 ≤ c) (d : ℕ) (hd : v + d = N),
      s * N ≤ c * d + s * (d * (d - 1) / 2) + s * (v + 1) := by
    intro c hc d hd
    have htri : d ≤ d * (d - 1) / 2 + 1 := by
      rcases d with _ | _ | d
      · omega
      · omega
      · have hev : 2 ∣ (d + 2) * (d + 1) := by simpa [mul_comm] using (Nat.even_mul_succ_self (d + 1)).two_dvd
        obtain ⟨q, hq⟩ := hev
        rw [show d + 2 - 1 = d + 1 by omega, hq, Nat.mul_div_cancel_left _ (by decide)]
        nlinarith
    have hmul : s * d ≤ s * (d * (d - 1) / 2) + s := by nlinarith
    have hvd : s * v + s * d = s * N := by rw [← mul_add, hd]
    nlinarith
  have hmul_mon : ∀ (sgn : Polynomial ℤ) (e : ℕ), s * N ≤ e + s * (v + 1) →
      (P * (sgn * X ^ e)).coeff m = (sgn * X ^ e).coeff m := by
    intro sgn e he
    have h1' : (P * (sgn * X ^ e)) = (P * sgn) * X ^ e := by ring
    rw [h1', coeff_mul_X_pow', coeff_mul_X_pow']
    split_ifs with hme
    · have hlt : m - e < s * (v + 1) := by omega
      have := coeff_mul_congr_right (r := sgn) h12 (m - e) hlt
      simpa using this
    · rfl
  rw [jtpMon_neg_X_pow]
  split_ifs with hNk
  · exact hmul_mon _ _ (hkey a ha (k - N) (by omega))
  · exact hmul_mon _ _ (hkey b hb (N - k) (by omega))

-- ### Part 3: Finite `PowerSeries ℤ` inverses and 5-line telescoping proof of `B - C ≥ 0`

/-- Inverse of `1 - X^d` in `PowerSeries ℤ` for `d ≥ 1`: coefficient at `m` is `1` if `d ∣ m`, else `0`. -/
def invOneSubPow (d : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if d ∣ m then 1 else 0

lemma invOneSubPow_coeff_nonneg (d m : ℕ) : 0 ≤ PowerSeries.coeff m (invOneSubPow d) := by
  rw [invOneSubPow, PowerSeries.coeff_mk]
  split_ifs <;> norm_num

lemma one_sub_X_pow_mul_invOneSubPow (d : ℕ) (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * invOneSubPow d = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    invOneSubPow, PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0
    rw [if_pos (dvd_zero d), if_neg (by omega : ¬ d ≤ 0), if_pos rfl]; ring
  · rw [if_neg hm0]
    by_cases hdm : d ≤ m
    · rw [if_pos hdm, PowerSeries.coeff_mk]
      have hiff : d ∣ m ↔ d ∣ (m - d) := ⟨fun ⟨k, hk⟩ => ⟨k - 1, by
        have hk1 : 1 ≤ k := by nlinarith
        zify [hdm, hk1] at hk ⊢; linarith⟩, fun ⟨k, hk⟩ => ⟨k + 1, by rw [mul_add, mul_one]; omega⟩⟩
      by_cases hdiv : d ∣ m
      · rw [if_pos hdiv, if_pos (hiff.mp hdiv)]; ring
      · rw [if_neg hdiv, if_neg (fun h => hdiv (hiff.mpr h))]; ring
    · rw [if_neg hdm]
      have hndiv : ¬ d ∣ m := fun ⟨k, hk⟩ => by
        have hk1 : 1 ≤ k := by
          cases k with | zero => simp at hk; omega | succ k => omega
        nlinarith
      rw [if_neg hndiv]; ring

lemma ps_coeff_nonneg_mul {f g : PowerSeries ℤ}
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f) (hg : ∀ m, 0 ≤ PowerSeries.coeff m g) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hf x.1) (hg x.2)

lemma ps_coeff_nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ)
    (hf : ∀ i ∈ s, ∀ m, 0 ≤ PowerSeries.coeff m (f i)) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact ps_coeff_nonneg_mul (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi)) m

lemma ps_coeff_nonneg_add {f g : PowerSeries ℤ}
    (hf : ∀ m, 0 ≤ PowerSeries.coeff m f) (hg : ∀ m, 0 ≤ PowerSeries.coeff m g) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (f + g) := by
  rw [map_add]; linarith [hf m, hg m]

lemma ps_coeff_nonneg_X_pow (k m : ℕ) : 0 ≤ PowerSeries.coeff m ((PowerSeries.X : PowerSeries ℤ) ^ k) := by
  rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num

lemma ps_coeff_mul_congr {f g h : PowerSeries ℤ} {M : ℕ}
    (hfg : ∀ m < M, PowerSeries.coeff m f = PowerSeries.coeff m g) :
    ∀ m < M, PowerSeries.coeff m (f * h) = PowerSeries.coeff m (g * h) := by
  intro m hm
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply sum_congr rfl
  intro x hx
  have hx' : x.1 + x.2 = m := by simpa using hx
  rw [hfg x.1 (by omega)]

/-- Finite `PowerSeries ℤ` approximations to `B_∞` and `C_∞` of length `L`. -/
def psB (L : ℕ) : PowerSeries ℤ :=
  (∏ k ∈ range L, invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
    invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)) *
  (∏ k ∈ range L, invOneSubPow (9 * k + 1) * invOneSubPow (9 * k + 8))

def psC (L : ℕ) : PowerSeries ℤ :=
  (∏ k ∈ range L, invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
    invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)) *
  (∏ k ∈ range L, invOneSubPow (9 * k + 2) * invOneSubPow (9 * k + 7))

lemma psC_coeff_nonneg (L m : ℕ) : 0 ≤ PowerSeries.coeff m (psC L) := by
  unfold psC
  apply ps_coeff_nonneg_mul
  · exact ps_coeff_nonneg_prod _ _ fun k _ =>
      ps_coeff_nonneg_mul (ps_coeff_nonneg_mul (ps_coeff_nonneg_mul
        (invOneSubPow_coeff_nonneg _) (invOneSubPow_coeff_nonneg _))
        (invOneSubPow_coeff_nonneg _)) (invOneSubPow_coeff_nonneg _)
  · exact ps_coeff_nonneg_prod _ _ fun k _ =>
      ps_coeff_nonneg_mul (invOneSubPow_coeff_nonneg _) (invOneSubPow_coeff_nonneg _)

lemma one_sub_X_mul_psB_coeff_nonneg (L : ℕ) (hL : 1 ≤ L) (m : ℕ) :
    0 ≤ PowerSeries.coeff m ((1 - PowerSeries.X) * psB L) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have heq : (1 - PowerSeries.X) * psB (L' + 1) =
      (∏ k ∈ range (L' + 1), invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
        invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)) *
      invOneSubPow 8 *
      (∏ k ∈ range L', invOneSubPow (9 * (k + 1) + 1) * invOneSubPow (9 * (k + 1) + 8)) := by
    unfold psB
    rw [prod_range_succ' (fun k => invOneSubPow (9 * k + 1) * invOneSubPow (9 * k + 8)) L']
    simp only [mul_zero, zero_add]
    have h1 : (1 - PowerSeries.X) * invOneSubPow 1 = 1 := by
      simpa using one_sub_X_pow_mul_invOneSubPow 1 le_rfl
    calc _ = (∏ k ∈ range (L' + 1), invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
            invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)) *
            ((1 - PowerSeries.X) * invOneSubPow 1) * invOneSubPow 8 *
            (∏ k ∈ range L', invOneSubPow (9 * (k + 1) + 1) * invOneSubPow (9 * (k + 1) + 8)) := by ring
      _ = _ := by rw [h1, mul_one]
  rw [heq]
  apply ps_coeff_nonneg_mul
  · apply ps_coeff_nonneg_mul
    · exact ps_coeff_nonneg_prod _ _ fun k _ =>
        ps_coeff_nonneg_mul (ps_coeff_nonneg_mul (ps_coeff_nonneg_mul
          (invOneSubPow_coeff_nonneg _) (invOneSubPow_coeff_nonneg _))
          (invOneSubPow_coeff_nonneg _)) (invOneSubPow_coeff_nonneg _)
    · exact invOneSubPow_coeff_nonneg 8
  · exact ps_coeff_nonneg_prod _ _ fun k _ =>
      ps_coeff_nonneg_mul (invOneSubPow_coeff_nonneg _) (invOneSubPow_coeff_nonneg _)

/-- 5-line telescoping product identity proving `psB L - psC L` has ALL NONNEGATIVE COEFFICIENTS
    (completely bypassing Berkovich–Garvan!). -/
lemma prod_sub_prod_telescope {R : Type*} [CommRing R] (a b : ℕ → R) (L : ℕ) :
    (∏ k ∈ range L, a k) - (∏ k ∈ range L, b k) =
      ∑ j ∈ range L, (∏ k ∈ range j, a k) * (a j - b j) * (∏ k ∈ Ico (j + 1) L, b k) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hsplit : (∏ k ∈ range L, a k) * a L - (∏ k ∈ range L, b k) * b L =
        ((∏ k ∈ range L, a k) - (∏ k ∈ range L, b k)) * b L +
        (∏ k ∈ range L, a k) * (a L - b L) := by ring
    rw [hsplit, ih, sum_mul]
    congr 1
    · apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [mul_assoc ((∏ k ∈ range j, a k) * (a j - b j)), ← prod_Ico_succ_top (by omega : j + 1 ≤ L)]
    · rw [Ico_self, prod_empty, mul_one]

lemma psB_sub_psC_coeff_nonneg (L : ℕ) (hL : 1 ≤ L) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (psB L - psC L) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  let a : ℕ → PowerSeries ℤ := fun k => invOneSubPow (9 * k + 1) * invOneSubPow (9 * k + 8)
  let b : ℕ → PowerSeries ℤ := fun k => invOneSubPow (9 * k + 2) * invOneSubPow (9 * k + 7)
  let commonRest : PowerSeries ℤ :=
    invOneSubPow 3 * invOneSubPow 4 * invOneSubPow 5 *
    (∏ k ∈ range L', invOneSubPow (9 * (k + 1) + 3) * invOneSubPow (9 * (k + 1) + 4) *
      invOneSubPow (9 * (k + 1) + 5) * invOneSubPow (9 * (k + 1) + 6))
  have hcommon : (∏ k ∈ range (L' + 1), invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
      invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)) = commonRest * invOneSubPow 6 := by
    rw [prod_range_succ' _ L']
    simp only [mul_zero, zero_add, commonRest]
    ring
  have hdiff : psB (L' + 1) - psC (L' + 1) =
      commonRest * ∑ j ∈ range (L' + 1),
        invOneSubPow 6 * ((∏ k ∈ range j, a k) * (a j - b j) * (∏ k ∈ Ico (j + 1) (L' + 1), b k)) := by
    unfold psB psC
    rw [hcommon, ← mul_sub, prod_sub_prod_telescope a b (L' + 1), mul_assoc, mul_sum]
  rw [hdiff]
  apply ps_coeff_nonneg_mul
  · -- commonRest has nonnegative coefficients
    apply ps_coeff_nonneg_mul
    · exact ps_coeff_nonneg_mul (ps_coeff_nonneg_mul (invOneSubPow_coeff_nonneg 3)
        (invOneSubPow_coeff_nonneg 4)) (invOneSubPow_coeff_nonneg 5)
    · exact ps_coeff_nonneg_prod _ _ fun k _ =>
        ps_coeff_nonneg_mul (ps_coeff_nonneg_mul (ps_coeff_nonneg_mul
          (invOneSubPow_coeff_nonneg _) (invOneSubPow_coeff_nonneg _))
          (invOneSubPow_coeff_nonneg _)) (invOneSubPow_coeff_nonneg _)
  · intro m'
    rw [map_sum]
    apply sum_nonneg
    intro j _
    -- Key algebraic cancellation for each term j:
    -- a j - b j = X^(9j+1) * (1 - X) * (1 - X^6) * a j * b j!
    have hstep : a j - b j =
        PowerSeries.X ^ (9 * j + 1) * (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 6) * a j * b j := by
      have h1 := one_sub_X_pow_mul_invOneSubPow (9 * j + 1) (by omega)
      have h8 := one_sub_X_pow_mul_invOneSubPow (9 * j + 8) (by omega)
      have h2 := one_sub_X_pow_mul_invOneSubPow (9 * j + 2) (by omega)
      have h7 := one_sub_X_pow_mul_invOneSubPow (9 * j + 7) (by omega)
      have hpoly : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (9 * j + 2)) * (1 - PowerSeries.X ^ (9 * j + 7)) -
          (1 - PowerSeries.X ^ (9 * j + 1)) * (1 - PowerSeries.X ^ (9 * j + 8)) =
          PowerSeries.X ^ (9 * j + 1) * (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 6) := by
        have p2 : (PowerSeries.X : PowerSeries ℤ) ^ (9 * j + 2) = PowerSeries.X ^ (9 * j + 1) * PowerSeries.X := by
          rw [← pow_succ]
        have p7 : (PowerSeries.X : PowerSeries ℤ) ^ (9 * j + 7) = PowerSeries.X ^ (9 * j + 1) * PowerSeries.X ^ 6 := by
          rw [← pow_add]
        have p8 : (PowerSeries.X : PowerSeries ℤ) ^ (9 * j + 8) = PowerSeries.X ^ (9 * j + 1) * PowerSeries.X * PowerSeries.X ^ 6 := by
          rw [← pow_succ, ← pow_add]
        have p9 : (PowerSeries.X : PowerSeries ℤ) ^ (9 * j + 2) * PowerSeries.X ^ (9 * j + 7) =
            PowerSeries.X ^ (9 * j + 1) * PowerSeries.X ^ (9 * j + 8) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        linear_combination -p2 - p7 + p8 + p9
      calc a j - b j
          = a j * ((1 - PowerSeries.X ^ (9 * j + 2)) * invOneSubPow (9 * j + 2)) *
              ((1 - PowerSeries.X ^ (9 * j + 7)) * invOneSubPow (9 * j + 7)) -
            b j * ((1 - PowerSeries.X ^ (9 * j + 1)) * invOneSubPow (9 * j + 1)) *
              ((1 - PowerSeries.X ^ (9 * j + 8)) * invOneSubPow (9 * j + 8)) := by
                rw [h2, h7, h1, h8]; ring
        _ = ((1 - PowerSeries.X ^ (9 * j + 2)) * (1 - PowerSeries.X ^ (9 * j + 7)) -
              (1 - PowerSeries.X ^ (9 * j + 1)) * (1 - PowerSeries.X ^ (9 * j + 8))) * a j * b j := by
                dsimp only [a, b]; ring
        _ = _ := by rw [hpoly]
    have h6 : (1 - PowerSeries.X ^ 6) * invOneSubPow 6 = 1 :=
      one_sub_X_pow_mul_invOneSubPow 6 (by decide)
    have h1 : (1 - PowerSeries.X) * invOneSubPow 1 = 1 := by
      simpa using one_sub_X_pow_mul_invOneSubPow 1 le_rfl
    have ha_nn : ∀ k, ∀ t, 0 ≤ PowerSeries.coeff t (a k) := fun k =>
      ps_coeff_nonneg_mul (invOneSubPow_coeff_nonneg _) (invOneSubPow_coeff_nonneg _)
    have hb_nn : ∀ k, ∀ t, 0 ≤ PowerSeries.coeff t (b k) := fun k =>
      ps_coeff_nonneg_mul (invOneSubPow_coeff_nonneg _) (invOneSubPow_coeff_nonneg _)
    cases j with
    | zero =>
      have hterm : invOneSubPow 6 * ((∏ k ∈ range 0, a k) * (a 0 - b 0) * (∏ k ∈ Ico 1 (L' + 1), b k)) =
          PowerSeries.X ^ 1 * invOneSubPow 8 * b 0 * (∏ k ∈ Ico 1 (L' + 1), b k) := by
        rw [hstep, range_zero, prod_empty, one_mul]
        dsimp only [a]
        simp only [mul_zero, zero_add]
        calc _ = PowerSeries.X ^ 1 * ((1 - PowerSeries.X) * invOneSubPow 1) *
              ((1 - PowerSeries.X ^ 6) * invOneSubPow 6) *
              invOneSubPow 8 * b 0 * (∏ k ∈ Ico 1 (L' + 1), b k) := by ring
          _ = _ := by rw [h1, h6]; ring
      rw [hterm]
      exact ps_coeff_nonneg_mul (ps_coeff_nonneg_mul (ps_coeff_nonneg_mul
        (ps_coeff_nonneg_X_pow 1) (invOneSubPow_coeff_nonneg 8)) (hb_nn 0))
        (ps_coeff_nonneg_prod _ _ fun k _ => hb_nn k) m'
    | succ j =>
      have hterm : invOneSubPow 6 * ((∏ k ∈ range (j + 1), a k) * (a (j + 1) - b (j + 1)) *
            (∏ k ∈ Ico (j + 2) (L' + 1), b k)) =
          PowerSeries.X ^ (9 * (j + 1) + 1) * invOneSubPow 8 *
            (∏ k ∈ range j, a (k + 1)) * a (j + 1) * b (j + 1) *
            (∏ k ∈ Ico (j + 2) (L' + 1), b k) := by
        rw [hstep, prod_range_succ' a j]
        have ha0 : a 0 = invOneSubPow 1 * invOneSubPow 8 := by simp [a]
        rw [ha0]
        calc _ = PowerSeries.X ^ (9 * (j + 1) + 1) * ((1 - PowerSeries.X) * invOneSubPow 1) *
              ((1 - PowerSeries.X ^ 6) * invOneSubPow 6) * invOneSubPow 8 *
              (∏ k ∈ range j, a (k + 1)) * a (j + 1) * b (j + 1) *
              (∏ k ∈ Ico (j + 2) (L' + 1), b k) := by ring
          _ = _ := by rw [h1, h6]; ring
      rw [hterm]
      exact ps_coeff_nonneg_mul (ps_coeff_nonneg_mul (ps_coeff_nonneg_mul (ps_coeff_nonneg_mul
        (ps_coeff_nonneg_mul (ps_coeff_nonneg_X_pow _) (invOneSubPow_coeff_nonneg 8))
        (ps_coeff_nonneg_prod _ _ fun k _ => ha_nn (k + 1))) (ha_nn (j + 1))) (hb_nn (j + 1)))
        (ps_coeff_nonneg_prod _ _ fun k _ => hb_nn k) m'

/-- Connect `qfacPoly 1 (9*L)` (Euler's pentagonal product) to `psB L` and `psC L` mod `X^(3*L)`!
    Specifically, for ANY `L ≥ 1` and ANY `m < 3*L`:
    - `((qfacPoly 1 (9*L)).coeff (3*m + 1)) = -((qfacPoly 1 (3*L) * psB_num L).coeff ...)`
    Wait: we state the exact coefficient identity directly for `borProd (3*L)`! -/
lemma borProd_mul_qfacPoly3_eq (N : ℕ) :
    (∏ j ∈ range N, (1 - (X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2))) *
      qfacPoly 3 N = qfacPoly 1 (3 * N) := by
  induction N with
  | zero => simp [qfacPoly_zero]
  | succ N ih =>
    rw [prod_range_succ, qfacPoly_succ, show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by omega,
      qfacPoly_succ 1 (3 * N + 1 + 1), qfacPoly_succ 1 (3 * N + 1), qfacPoly_succ 1 (3 * N)]
    simp only [one_mul, show 3 * N + 1 + 1 = 3 * N + 2 by omega,
      show 3 * N + 2 + 1 = 3 * (N + 1) by omega]
    calc _ = ((∏ j ∈ range N, (1 - (X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2))) *
          qfacPoly 3 N) * (1 - X ^ (3 * N + 1)) * (1 - X ^ (3 * N + 2)) * (1 - X ^ (3 * (N + 1))) := by ring
      _ = _ := by rw [ih]

private lemma neg_one_pow_three_sub_one (d : ℕ) (hd : 1 ≤ d) :
    (-1 : ℤ) ^ (3 * d - 1) = -((-1 : ℤ) ^ d) := by
  have : (3 * d - 1) + 1 = d + 2 * d := by omega
  have h1 : (-1 : ℤ) ^ (3 * d - 1) * (-1) = (-1) ^ d := by
    rw [← pow_succ, this, pow_add, pow_mul]; norm_num
  linarith

private lemma neg_one_pow_three_add_one (r : ℕ) :
    (-1 : ℤ) ^ (3 * r + 1) = -((-1 : ℤ) ^ r) := by
  rw [show 3 * r + 1 = r + 2 * r + 1 by ring, pow_succ, pow_add, pow_mul]; norm_num

private lemma pent_exp_1_pos (d : ℕ) (hd : 1 ≤ d) :
    2 * (3 * d - 1) + (1 + 2) * ((3 * d - 1) * (3 * d - 1 - 1) / 2) =
      3 * (2 * d + (2 + 7) * (d * (d - 1) / 2)) + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  rw [show 3 * (t + 1) - 1 = 3 * t + 2 by omega,
    show 3 * t + 2 - 1 = 3 * t + 1 by omega, Nat.add_sub_cancel]
  have d1 : 2 ∣ (3 * t + 2) * (3 * t + 1) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self (3 * t + 1)).two_dvd
  have d2 : 2 ∣ (t + 1) * t := by
    simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
  obtain ⟨q1, hq1⟩ := d1; obtain ⟨q2, hq2⟩ := d2
  rw [hq1, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  nlinarith

private lemma pent_exp_1_neg (r : ℕ) (hr : 1 ≤ r) :
    1 * (3 * r + 1) + (1 + 2) * ((3 * r + 1) * (3 * r + 1 - 1) / 2) =
      3 * (7 * r + (2 + 7) * (r * (r - 1) / 2)) + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  rw [show 3 * (t + 1) + 1 - 1 = 3 * (t + 1) by omega, Nat.add_sub_cancel]
  have d1 : 2 ∣ (3 * (t + 1) + 1) * (3 * (t + 1)) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self (3 * (t + 1))).two_dvd
  have d2 : 2 ∣ (t + 1) * t := by
    simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
  obtain ⟨q1, hq1⟩ := d1; obtain ⟨q2, hq2⟩ := d2
  rw [hq1, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  nlinarith

private lemma pent_exp_2_pos (d : ℕ) (hd : 1 ≤ d) :
    1 * (3 * d - 1) + (1 + 2) * ((3 * d - 1) * (3 * d - 1 - 1) / 2) =
      3 * (1 * d + (1 + 8) * (d * (d - 1) / 2)) + 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  rw [show 3 * (t + 1) - 1 = 3 * t + 2 by omega,
    show 3 * t + 2 - 1 = 3 * t + 1 by omega, Nat.add_sub_cancel]
  have d1 : 2 ∣ (3 * t + 2) * (3 * t + 1) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self (3 * t + 1)).two_dvd
  have d2 : 2 ∣ (t + 1) * t := by
    simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
  obtain ⟨q1, hq1⟩ := d1; obtain ⟨q2, hq2⟩ := d2
  rw [hq1, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  nlinarith

private lemma pent_exp_2_neg (r : ℕ) (hr : 1 ≤ r) :
    2 * (3 * r + 1) + (1 + 2) * ((3 * r + 1) * (3 * r + 1 - 1) / 2) =
      3 * (8 * r + (1 + 8) * (r * (r - 1) / 2)) + 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  rw [show 3 * (t + 1) + 1 - 1 = 3 * (t + 1) by omega, Nat.add_sub_cancel]
  have d1 : 2 ∣ (3 * (t + 1) + 1) * (3 * (t + 1)) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self (3 * (t + 1))).two_dvd
  have d2 : 2 ∣ (t + 1) * t := by
    simpa [mul_comm] using (Nat.even_mul_succ_self t).two_dvd
  obtain ⟨q1, hq1⟩ := d1; obtain ⟨q2, hq2⟩ := d2
  rw [hq1, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  nlinarith

private lemma pentagonal_mod3_sum1 (L m : ℕ) (hL : 1 ≤ L) (hm : m < 3 * L) :
    ∑ k ∈ range (2 * (3 * L) + 1),
      (if 3 * L ≤ k then
        if 3 * m + 1 = 1 * (k - 3 * L) + (1 + 2) * ((k - 3 * L) * (k - 3 * L - 1) / 2) then (-1 : ℤ) ^ (k - 3 * L) else 0
       else
        if 3 * m + 1 = 2 * (3 * L - k) + (1 + 2) * ((3 * L - k) * (3 * L - k - 1) / 2) then (-1 : ℤ) ^ (3 * L - k) else 0) =
    -∑ k ∈ range (2 * L + 1),
      (if L ≤ k then
        if m = 2 * (k - L) + (2 + 7) * ((k - L) * (k - L - 1) / 2) then (-1 : ℤ) ^ (k - L) else 0
       else
        if m = 7 * (L - k) + (2 + 7) * ((L - k) * (L - k - 1) / 2) then (-1 : ℤ) ^ (L - k) else 0) := by
  rw [← sum_neg_distrib]
  have hlhs_filter : ∑ k ∈ range (2 * (3 * L) + 1),
      (if 3 * L ≤ k then
        if 3 * m + 1 = 1 * (k - 3 * L) + (1 + 2) * ((k - 3 * L) * (k - 3 * L - 1) / 2) then (-1 : ℤ) ^ (k - 3 * L) else 0
       else
        if 3 * m + 1 = 2 * (3 * L - k) + (1 + 2) * ((3 * L - k) * (3 * L - k - 1) / 2) then (-1 : ℤ) ^ (3 * L - k) else 0) =
      ∑ k ∈ (range (2 * (3 * L) + 1)).filter (fun k => k % 3 = 1),
      (if 3 * L ≤ k then
        if 3 * m + 1 = 1 * (k - 3 * L) + (1 + 2) * ((k - 3 * L) * (k - 3 * L - 1) / 2) then (-1 : ℤ) ^ (k - 3 * L) else 0
       else
        if 3 * m + 1 = 2 * (3 * L - k) + (1 + 2) * ((3 * L - k) * (3 * L - k - 1) / 2) then (-1 : ℤ) ^ (3 * L - k) else 0) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro k hk hnot
    rw [mem_filter] at hnot
    have hne : k % 3 ≠ 1 := fun h => hnot ⟨hk, h⟩
    split_ifs with h1 h2 h3
    · exfalso; omega
    · rfl
    · exfalso; omega
    · rfl
  have hrhs_drop : ∑ k ∈ range (2 * L + 1),
      -(if L ≤ k then
          if m = 2 * (k - L) + (2 + 7) * ((k - L) * (k - L - 1) / 2) then (-1 : ℤ) ^ (k - L) else 0
        else
          if m = 7 * (L - k) + (2 + 7) * ((L - k) * (L - k - 1) / 2) then (-1 : ℤ) ^ (L - k) else 0) =
      ∑ k ∈ Ico 1 (2 * L + 1),
      -(if L ≤ k then
          if m = 2 * (k - L) + (2 + 7) * ((k - L) * (k - L - 1) / 2) then (-1 : ℤ) ^ (k - L) else 0
        else
          if m = 7 * (L - k) + (2 + 7) * ((L - k) * (L - k - 1) / 2) then (-1 : ℤ) ^ (L - k) else 0) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * L + 1)]
    have h0 : ¬ L ≤ 0 := by omega
    have hne : m ≠ 7 * L + 9 * (L * (L - 1) / 2) := by omega
    simp [h0, hne]
  rw [hlhs_filter, hrhs_drop]
  apply sum_bij (fun k _ => (6 * L + 1 - k) / 3)
  · intro k hk; rw [mem_filter, mem_range] at hk; rw [mem_Ico]; omega
  · intro k1 hk1 k2 hk2 h; rw [mem_filter, mem_range] at hk1 hk2; omega
  · intro j hj; rw [mem_Ico] at hj
    exact ⟨6 * L + 1 - 3 * j, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro k hk
    rw [mem_filter, mem_range] at hk
    set j := (6 * L + 1 - k) / 3
    have hk_eq : k = 6 * L + 1 - 3 * j := by omega
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ 2 * L := by omega
    by_cases hLj : L ≤ j
    · set d := j - L
      by_cases hd0 : d = 0
      · have hk' : k = 3 * L + 1 := by omega
        rw [hk', if_pos (by omega : 3 * L ≤ 3 * L + 1), if_pos hLj, hd0]
        rw [show 3 * L + 1 - 3 * L = 1 by omega]
        simp only [Nat.sub_self, Nat.zero_sub, mul_zero, Nat.zero_div,
          add_zero, mul_one, pow_zero, pow_one]
        split_ifs <;> omega
      · have hkl : ¬ 3 * L ≤ k := by omega
        rw [if_neg hkl, if_pos hLj, show 3 * L - k = 3 * d - 1 by omega,
          pent_exp_1_pos d (by omega), neg_one_pow_three_sub_one d (by omega)]
        split_ifs <;> omega
    · set r := L - j
      have hkl : 3 * L ≤ k := by omega
      rw [if_pos hkl, if_neg hLj, show k - 3 * L = 3 * r + 1 by omega,
        pent_exp_1_neg r (by omega), neg_one_pow_three_add_one r]
      split_ifs <;> omega

private lemma pentagonal_mod3_sum2 (L m : ℕ) (hL : 1 ≤ L) (hm : m < 3 * L) :
    ∑ k ∈ range (2 * (3 * L) + 1),
      (if 3 * L ≤ k then
        if 3 * m + 2 = 1 * (k - 3 * L) + (1 + 2) * ((k - 3 * L) * (k - 3 * L - 1) / 2) then (-1 : ℤ) ^ (k - 3 * L) else 0
       else
        if 3 * m + 2 = 2 * (3 * L - k) + (1 + 2) * ((3 * L - k) * (3 * L - k - 1) / 2) then (-1 : ℤ) ^ (3 * L - k) else 0) =
    -∑ k ∈ range (2 * L + 1),
      (if L ≤ k then
        if m = 1 * (k - L) + (1 + 8) * ((k - L) * (k - L - 1) / 2) then (-1 : ℤ) ^ (k - L) else 0
       else
        if m = 8 * (L - k) + (1 + 8) * ((L - k) * (L - k - 1) / 2) then (-1 : ℤ) ^ (L - k) else 0) := by
  rw [← sum_neg_distrib]
  have hlhs_filter : ∑ k ∈ range (2 * (3 * L) + 1),
      (if 3 * L ≤ k then
        if 3 * m + 2 = 1 * (k - 3 * L) + (1 + 2) * ((k - 3 * L) * (k - 3 * L - 1) / 2) then (-1 : ℤ) ^ (k - 3 * L) else 0
       else
        if 3 * m + 2 = 2 * (3 * L - k) + (1 + 2) * ((3 * L - k) * (3 * L - k - 1) / 2) then (-1 : ℤ) ^ (3 * L - k) else 0) =
      ∑ k ∈ (range (2 * (3 * L) + 1)).filter (fun k => k % 3 = 2),
      (if 3 * L ≤ k then
        if 3 * m + 2 = 1 * (k - 3 * L) + (1 + 2) * ((k - 3 * L) * (k - 3 * L - 1) / 2) then (-1 : ℤ) ^ (k - 3 * L) else 0
       else
        if 3 * m + 2 = 2 * (3 * L - k) + (1 + 2) * ((3 * L - k) * (3 * L - k - 1) / 2) then (-1 : ℤ) ^ (3 * L - k) else 0) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro k hk hnot
    rw [mem_filter] at hnot
    have hne : k % 3 ≠ 2 := fun h => hnot ⟨hk, h⟩
    split_ifs with h1 h2 h3
    · exfalso; omega
    · rfl
    · exfalso; omega
    · rfl
  have hrhs_drop : ∑ k ∈ range (2 * L + 1),
      -(if L ≤ k then
          if m = 1 * (k - L) + (1 + 8) * ((k - L) * (k - L - 1) / 2) then (-1 : ℤ) ^ (k - L) else 0
        else
          if m = 8 * (L - k) + (1 + 8) * ((L - k) * (L - k - 1) / 2) then (-1 : ℤ) ^ (L - k) else 0) =
      ∑ k ∈ Ico 1 (2 * L + 1),
      -(if L ≤ k then
          if m = 1 * (k - L) + (1 + 8) * ((k - L) * (k - L - 1) / 2) then (-1 : ℤ) ^ (k - L) else 0
        else
          if m = 8 * (L - k) + (1 + 8) * ((L - k) * (L - k - 1) / 2) then (-1 : ℤ) ^ (L - k) else 0) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * L + 1)]
    have h0 : ¬ L ≤ 0 := by omega
    have hne : m ≠ 8 * L + 9 * (L * (L - 1) / 2) := by omega
    simp [h0, hne]
  rw [hlhs_filter, hrhs_drop]
  apply sum_bij (fun k _ => (k + 1) / 3)
  · intro k hk; rw [mem_filter, mem_range] at hk; rw [mem_Ico]; omega
  · intro k1 hk1 k2 hk2 h; rw [mem_filter, mem_range] at hk1 hk2; omega
  · intro j hj; rw [mem_Ico] at hj
    exact ⟨3 * j - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro k hk
    rw [mem_filter, mem_range] at hk
    set j := (k + 1) / 3
    have hk_eq : k = 3 * j - 1 := by omega
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ 2 * L := by omega
    by_cases hLj : L ≤ j
    · set d := j - L
      by_cases hd0 : d = 0
      · have hk' : k = 3 * L - 1 := by omega
        rw [hk', if_neg (by omega : ¬ 3 * L ≤ 3 * L - 1), if_pos hLj, hd0]
        rw [show 3 * L - (3 * L - 1) = 1 by omega]
        simp only [Nat.sub_self, Nat.zero_sub, mul_zero, Nat.zero_div,
          add_zero, mul_one, pow_zero, pow_one]
        split_ifs <;> omega
      · have hkl : 3 * L ≤ k := by omega
        rw [if_pos hkl, if_pos hLj, show k - 3 * L = 3 * d - 1 by omega,
          pent_exp_2_pos d (by omega), neg_one_pow_three_sub_one d (by omega)]
        split_ifs <;> omega
    · set r := L - j
      have hkl : ¬ 3 * L ≤ k := by omega
      rw [if_neg hkl, if_neg hLj, show 3 * L - k = 3 * r + 1 by omega,
        pent_exp_2_neg r (by omega), neg_one_pow_three_add_one r]
      split_ifs <;> omega

/-- Exact pentagonal split modulo 3: for any `L ≥ 1` and `m < 3*L`,
    - `(qfacPoly 1 (9*L)).coeff (3*m + 1) = -(qfacPoly 9 L * ∏ k<L, (1-X^(9k+2))(1-X^(9k+7))).coeff m`
    - `(qfacPoly 1 (9*L)).coeff (3*m + 2) = -(qfacPoly 9 L * ∏ k<L, (1-X^(9k+1))(1-X^(9k+8))).coeff m` -/
lemma pentagonal_mod3_splits (L : ℕ) (hL : 1 ≤ L) (m : ℕ) (hm : m < 3 * L) :
    (qfacPoly 1 (9 * L)).coeff (3 * m + 1) =
      -(qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (2 + 9 * k)) * (1 - X ^ (7 + 9 * k))).coeff m ∧
    (qfacPoly 1 (9 * L)).coeff (3 * m + 2) =
      -(qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (1 + 9 * k)) * (1 - X ^ (8 + 9 * k))).coeff m := by
  have hpent : qfacPoly 1 (9 * L) =
      qfacPoly (1 + 2) (3 * L) *
        ∏ k ∈ range (3 * L), (1 - (X : Polynomial ℤ) ^ (1 + (1 + 2) * k)) * (1 - X ^ (2 + (1 + 2) * k)) := by
    have hprod_eq : (∏ k ∈ range (3 * L), (1 - (X : Polynomial ℤ) ^ (1 + (1 + 2) * k)) * (1 - X ^ (2 + (1 + 2) * k))) =
        ∏ j ∈ range (3 * L), (1 - (X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2)) := by
      apply prod_congr rfl; intro k _
      rw [show 1 + (1 + 2) * k = 3 * k + 1 by ring, show 2 + (1 + 2) * k = 3 * k + 2 by ring]
    rw [hprod_eq, show 1 + 2 = 3 by rfl, mul_comm (qfacPoly 3 (3 * L)), borProd_mul_qfacPoly3_eq (3 * L), show 3 * (3 * L) = 9 * L by ring]
  have hlhs1 : (qfacPoly 1 (9 * L)).coeff (3 * m + 1) =
      (∑ k ∈ range (2 * (3 * L) + 1), jtpMon (-(X : Polynomial ℤ) ^ 1) (-(X : Polynomial ℤ) ^ 2) (3 * L) k).coeff (3 * m + 1) := by
    rw [hpent]
    exact poly_jtp_congr 1 2 (3 * L) (by decide) (by decide) (3 * m + 1) (by omega)
  have hlhs2 : (qfacPoly 1 (9 * L)).coeff (3 * m + 2) =
      (∑ k ∈ range (2 * (3 * L) + 1), jtpMon (-(X : Polynomial ℤ) ^ 1) (-(X : Polynomial ℤ) ^ 2) (3 * L) k).coeff (3 * m + 2) := by
    rw [hpent]
    exact poly_jtp_congr 1 2 (3 * L) (by decide) (by decide) (3 * m + 2) (by omega)
  have hrhs1 : (qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (2 + 9 * k)) * (1 - X ^ (7 + 9 * k))).coeff m =
      (∑ k ∈ range (2 * L + 1), jtpMon (-(X : Polynomial ℤ) ^ 2) (-(X : Polynomial ℤ) ^ 7) L k).coeff m :=
    poly_jtp_congr 2 7 L (by decide) (by decide) m (by omega)
  have hrhs2 : (qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (1 + 9 * k)) * (1 - X ^ (8 + 9 * k))).coeff m =
      (∑ k ∈ range (2 * L + 1), jtpMon (-(X : Polynomial ℤ) ^ 1) (-(X : Polynomial ℤ) ^ 8) L k).coeff m :=
    poly_jtp_congr 1 8 L (by decide) (by decide) m (by omega)
  have hcoeff_mon : ∀ (d e t : ℕ), ((-1 : Polynomial ℤ) ^ d * X ^ e).coeff t =
      if t = e then (-1 : ℤ) ^ d else 0 := by
    intro d e t
    rw [show (-1 : Polynomial ℤ) ^ d = C ((-1 : ℤ) ^ d) by rw [map_pow, map_neg, map_one],
      coeff_C_mul_X_pow]
  rw [hlhs1, hlhs2, hrhs1, hrhs2]
  simp_rw [finsetSum_coeff, jtpMon_neg_X_pow]
  -- Helper for computing `((if c then (-1)^d1 * X^e1 else (-1)^d2 * X^e2).coeff t)`
  have hval : ∀ (a' b' N' k' t : ℕ),
      (if N' ≤ k' then (-1 : Polynomial ℤ) ^ (k' - N') * X ^ (a' * (k' - N') + (a' + b') * ((k' - N') * (k' - N' - 1) / 2))
       else (-1 : Polynomial ℤ) ^ (N' - k') * X ^ (b' * (N' - k') + (a' + b') * ((N' - k') * (N' - k' - 1) / 2))).coeff t =
      if N' ≤ k' then
        if t = a' * (k' - N') + (a' + b') * ((k' - N') * (k' - N' - 1) / 2) then (-1 : ℤ) ^ (k' - N') else 0
      else
        if t = b' * (N' - k') + (a' + b') * ((N' - k') * (N' - k' - 1) / 2) then (-1 : ℤ) ^ (N' - k') else 0 := by
    intro a' b' N' k' t
    by_cases h : N' ≤ k'
    · rw [if_pos h, if_pos h, hcoeff_mon]
    · rw [if_neg h, if_neg h, hcoeff_mon]
  simp_rw [hval]
  exact ⟨pentagonal_mod3_sum1 L m hL hm, pentagonal_mod3_sum2 L m hL hm⟩

private lemma coe_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    ((∏ i ∈ s, f i : Polynomial ℤ) : PowerSeries ℤ) = ∏ i ∈ s, ((f i : Polynomial ℤ) : PowerSeries ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, Polynomial.coe_mul, ih]

private lemma qfacPoly_one_step9 (L : ℕ) :
    qfacPoly 1 (9 * (L + 1)) = qfacPoly 1 (9 * L) *
      (1 - (X : Polynomial ℤ) ^ (9 * L + 1)) * (1 - X ^ (9 * L + 2)) * (1 - X ^ (9 * L + 3)) *
      (1 - X ^ (9 * L + 4)) * (1 - X ^ (9 * L + 5)) * (1 - X ^ (9 * L + 6)) *
      (1 - X ^ (9 * L + 7)) * (1 - X ^ (9 * L + 8)) * (1 - X ^ (9 * (L + 1))) := by
  have hstep : ∀ m : ℕ, qfacPoly 1 (m + 1) = qfacPoly 1 m * (1 - (X : Polynomial ℤ) ^ (m + 1)) := fun m => by
    rw [qfacPoly_succ, one_mul]
  rw [show 9 * (L + 1) = (9 * L + 8) + 1 by omega, hstep,
    show 9 * L + 8 = (9 * L + 7) + 1 by omega, hstep,
    show 9 * L + 7 = (9 * L + 6) + 1 by omega, hstep,
    show 9 * L + 6 = (9 * L + 5) + 1 by omega, hstep,
    show 9 * L + 5 = (9 * L + 4) + 1 by omega, hstep,
    show 9 * L + 4 = (9 * L + 3) + 1 by omega, hstep,
    show 9 * L + 3 = (9 * L + 2) + 1 by omega, hstep,
    show 9 * L + 2 = (9 * L + 1) + 1 by omega, hstep,
    hstep (9 * L)]

/-- Casting `qfacPoly 1 (3*L)` to `PowerSeries ℤ` and multiplying by `psB L` or `psC L` gives
    the exact mod-9 numerator products modulo `X^(3*L)`! -/
lemma qfacPoly_mul_psB_congr (L : ℕ) (hL : 1 ≤ L) :
    ∀ m < 3 * L,
      PowerSeries.coeff m (((qfacPoly 1 (3 * L) : Polynomial ℤ) : PowerSeries ℤ) * psB L) =
      (qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (2 + 9 * k)) * (1 - X ^ (7 + 9 * k))).coeff m := by
  -- Expand qfacPoly 1 (3*L) = qfacPoly 1 (9*L) mod X^(3*L), and qfacPoly 1 (9*L) = ∏_{k<L} ∏_{r=1..9} (1 - X^(9k+r))!
  have h1 : ∀ m < 3 * L,
      PowerSeries.coeff m ((qfacPoly 1 (3 * L) : Polynomial ℤ) : PowerSeries ℤ) =
      PowerSeries.coeff m ((qfacPoly 1 (9 * L) : Polynomial ℤ) : PowerSeries ℤ) := by
    intro m hm
    simp only [Polynomial.coeff_coe]
    rw [qfacPoly_eq_mul_Ico 1 (3 * L) (9 * L) (by omega)]
    have hico := coeff_prod_one_sub_eq_one (a := 3 * L) (b := 9 * L) (s := 1) (M := 3 * L) (by omega)
    have := coeff_mul_congr_left (r := qfacPoly 1 (3 * L)) hico m hm
    simpa using this.symm
  -- Exact factorization: `qfacPoly 1 (9*L) = ∏_{k<L} (1-X^(9k+1))...(1-X^(9k+9))`
  have hfac9 : (qfacPoly 1 (9 * L) : PowerSeries ℤ) * psB L =
      ((qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (2 + 9 * k)) * (1 - X ^ (7 + 9 * k)) : Polynomial ℤ) : PowerSeries ℤ) := by
    have hsplit : ∀ M : ℕ, qfacPoly 1 (9 * M) =
        (∏ k ∈ range M, (1 - (X : Polynomial ℤ) ^ (9 * k + 3)) * (1 - X ^ (9 * k + 4)) *
          (1 - X ^ (9 * k + 5)) * (1 - X ^ (9 * k + 6))) *
        (∏ k ∈ range M, (1 - (X : Polynomial ℤ) ^ (9 * k + 1)) * (1 - X ^ (9 * k + 8))) *
        (qfacPoly 9 M * ∏ k ∈ range M, (1 - (X : Polynomial ℤ) ^ (2 + 9 * k)) * (1 - X ^ (7 + 9 * k))) := by
      intro M
      induction M with
      | zero => simp [qfacPoly_zero]
      | succ M ih =>
        rw [qfacPoly_one_step9, ih, qfacPoly_succ, prod_range_succ, prod_range_succ, prod_range_succ,
          show 2 + 9 * M = 9 * M + 2 by ring, show 7 + 9 * M = 9 * M + 7 by ring]
        ring
    rw [hsplit L, Polynomial.coe_mul, Polynomial.coe_mul]
    unfold psB
    have hcancel1 : ((∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (9 * k + 3)) * (1 - X ^ (9 * k + 4)) *
          (1 - X ^ (9 * k + 5)) * (1 - X ^ (9 * k + 6)) : Polynomial ℤ) : PowerSeries ℤ) *
        (∏ k ∈ range L, invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
          invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)) = 1 := by
      rw [coe_finset_prod, ← prod_mul_distrib]
      apply prod_eq_one
      intro k _
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
      have c3 := one_sub_X_pow_mul_invOneSubPow (9 * k + 3) (by omega)
      have c4 := one_sub_X_pow_mul_invOneSubPow (9 * k + 4) (by omega)
      have c5 := one_sub_X_pow_mul_invOneSubPow (9 * k + 5) (by omega)
      have c6 := one_sub_X_pow_mul_invOneSubPow (9 * k + 6) (by omega)
      calc _ = ((1 - PowerSeries.X ^ (9 * k + 3)) * invOneSubPow (9 * k + 3)) *
            ((1 - PowerSeries.X ^ (9 * k + 4)) * invOneSubPow (9 * k + 4)) *
            ((1 - PowerSeries.X ^ (9 * k + 5)) * invOneSubPow (9 * k + 5)) *
            ((1 - PowerSeries.X ^ (9 * k + 6)) * invOneSubPow (9 * k + 6)) := by ring
        _ = 1 := by rw [c3, c4, c5, c6]; ring
    have hcancel2 : ((∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (9 * k + 1)) * (1 - X ^ (9 * k + 8)) : Polynomial ℤ) : PowerSeries ℤ) *
        (∏ k ∈ range L, invOneSubPow (9 * k + 1) * invOneSubPow (9 * k + 8)) = 1 := by
      rw [coe_finset_prod, ← prod_mul_distrib]
      apply prod_eq_one
      intro k _
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
      have c1 := one_sub_X_pow_mul_invOneSubPow (9 * k + 1) (by omega)
      have c8 := one_sub_X_pow_mul_invOneSubPow (9 * k + 8) (by omega)
      calc _ = ((1 - PowerSeries.X ^ (9 * k + 1)) * invOneSubPow (9 * k + 1)) *
            ((1 - PowerSeries.X ^ (9 * k + 8)) * invOneSubPow (9 * k + 8)) := by ring
        _ = 1 := by rw [c1, c8]; ring
    calc _ = ((((∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (9 * k + 3)) * (1 - X ^ (9 * k + 4)) *
            (1 - X ^ (9 * k + 5)) * (1 - X ^ (9 * k + 6)) : Polynomial ℤ) : PowerSeries ℤ) *
            (∏ k ∈ range L, invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
              invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)))) *
          ((((∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (9 * k + 1)) * (1 - X ^ (9 * k + 8)) : Polynomial ℤ) : PowerSeries ℤ) *
            (∏ k ∈ range L, invOneSubPow (9 * k + 1) * invOneSubPow (9 * k + 8)))) *
          ((qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (2 + 9 * k)) * (1 - X ^ (7 + 9 * k)) : Polynomial ℤ) : PowerSeries ℤ) := by ring
      _ = _ := by rw [hcancel1, hcancel2]; ring
  intro m hm
  rw [ps_coeff_mul_congr h1 m hm, hfac9, Polynomial.coeff_coe]

lemma qfacPoly_mul_psC_congr (L : ℕ) (hL : 1 ≤ L) :
    ∀ m < 3 * L,
      PowerSeries.coeff m (((qfacPoly 1 (3 * L) : Polynomial ℤ) : PowerSeries ℤ) * psC L) =
      (qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (1 + 9 * k)) * (1 - X ^ (8 + 9 * k))).coeff m := by
  have h1 : ∀ m < 3 * L,
      PowerSeries.coeff m ((qfacPoly 1 (3 * L) : Polynomial ℤ) : PowerSeries ℤ) =
      PowerSeries.coeff m ((qfacPoly 1 (9 * L) : Polynomial ℤ) : PowerSeries ℤ) := by
    intro m hm
    simp only [Polynomial.coeff_coe]
    rw [qfacPoly_eq_mul_Ico 1 (3 * L) (9 * L) (by omega)]
    have hico := coeff_prod_one_sub_eq_one (a := 3 * L) (b := 9 * L) (s := 1) (M := 3 * L) (by omega)
    have := coeff_mul_congr_left (r := qfacPoly 1 (3 * L)) hico m hm
    simpa using this.symm
  have hfac9 : (qfacPoly 1 (9 * L) : PowerSeries ℤ) * psC L =
      ((qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (1 + 9 * k)) * (1 - X ^ (8 + 9 * k)) : Polynomial ℤ) : PowerSeries ℤ) := by
    have hsplit : ∀ M : ℕ, qfacPoly 1 (9 * M) =
        (∏ k ∈ range M, (1 - (X : Polynomial ℤ) ^ (9 * k + 3)) * (1 - X ^ (9 * k + 4)) *
          (1 - X ^ (9 * k + 5)) * (1 - X ^ (9 * k + 6))) *
        (∏ k ∈ range M, (1 - (X : Polynomial ℤ) ^ (9 * k + 2)) * (1 - X ^ (9 * k + 7))) *
        (qfacPoly 9 M * ∏ k ∈ range M, (1 - (X : Polynomial ℤ) ^ (1 + 9 * k)) * (1 - X ^ (8 + 9 * k))) := by
      intro M
      induction M with
      | zero => simp [qfacPoly_zero]
      | succ M ih =>
        rw [qfacPoly_one_step9, ih, qfacPoly_succ, prod_range_succ, prod_range_succ, prod_range_succ,
          show 1 + 9 * M = 9 * M + 1 by ring, show 8 + 9 * M = 9 * M + 8 by ring]
        ring
    rw [hsplit L, Polynomial.coe_mul, Polynomial.coe_mul]
    unfold psC
    have hcancel1 : ((∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (9 * k + 3)) * (1 - X ^ (9 * k + 4)) *
          (1 - X ^ (9 * k + 5)) * (1 - X ^ (9 * k + 6)) : Polynomial ℤ) : PowerSeries ℤ) *
        (∏ k ∈ range L, invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
          invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)) = 1 := by
      rw [coe_finset_prod, ← prod_mul_distrib]
      apply prod_eq_one
      intro k _
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
      have c3 := one_sub_X_pow_mul_invOneSubPow (9 * k + 3) (by omega)
      have c4 := one_sub_X_pow_mul_invOneSubPow (9 * k + 4) (by omega)
      have c5 := one_sub_X_pow_mul_invOneSubPow (9 * k + 5) (by omega)
      have c6 := one_sub_X_pow_mul_invOneSubPow (9 * k + 6) (by omega)
      calc _ = ((1 - PowerSeries.X ^ (9 * k + 3)) * invOneSubPow (9 * k + 3)) *
            ((1 - PowerSeries.X ^ (9 * k + 4)) * invOneSubPow (9 * k + 4)) *
            ((1 - PowerSeries.X ^ (9 * k + 5)) * invOneSubPow (9 * k + 5)) *
            ((1 - PowerSeries.X ^ (9 * k + 6)) * invOneSubPow (9 * k + 6)) := by ring
        _ = 1 := by rw [c3, c4, c5, c6]; ring
    have hcancel2 : ((∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (9 * k + 2)) * (1 - X ^ (9 * k + 7)) : Polynomial ℤ) : PowerSeries ℤ) *
        (∏ k ∈ range L, invOneSubPow (9 * k + 2) * invOneSubPow (9 * k + 7)) = 1 := by
      rw [coe_finset_prod, ← prod_mul_distrib]
      apply prod_eq_one
      intro k _
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
      have c2 := one_sub_X_pow_mul_invOneSubPow (9 * k + 2) (by omega)
      have c7 := one_sub_X_pow_mul_invOneSubPow (9 * k + 7) (by omega)
      calc _ = ((1 - PowerSeries.X ^ (9 * k + 2)) * invOneSubPow (9 * k + 2)) *
            ((1 - PowerSeries.X ^ (9 * k + 7)) * invOneSubPow (9 * k + 7)) := by ring
        _ = 1 := by rw [c2, c7]; ring
    calc _ = ((((∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (9 * k + 3)) * (1 - X ^ (9 * k + 4)) *
            (1 - X ^ (9 * k + 5)) * (1 - X ^ (9 * k + 6)) : Polynomial ℤ) : PowerSeries ℤ) *
            (∏ k ∈ range L, invOneSubPow (9 * k + 3) * invOneSubPow (9 * k + 4) *
              invOneSubPow (9 * k + 5) * invOneSubPow (9 * k + 6)))) *
          ((((∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (9 * k + 2)) * (1 - X ^ (9 * k + 7)) : Polynomial ℤ) : PowerSeries ℤ) *
            (∏ k ∈ range L, invOneSubPow (9 * k + 2) * invOneSubPow (9 * k + 7)))) *
          ((qfacPoly 9 L * ∏ k ∈ range L, (1 - (X : Polynomial ℤ) ^ (1 + 9 * k)) * (1 - X ^ (8 + 9 * k)) : Polynomial ℤ) : PowerSeries ℤ) := by ring
      _ = _ := by rw [hcancel1, hcancel2]; ring
  intro m hm
  rw [ps_coeff_mul_congr h1 m hm, hfac9, Polynomial.coeff_coe]

/-- Cancellation of `qfacPoly 1 (3*L)` in `PowerSeries ℤ` mod `X^(3*L)`:
    if `qfacPoly 1 (3*L) * f ≡ qfacPoly 1 (3*L) * g (mod X^M)`, then `f ≡ g (mod X^M)`! -/
lemma ps_cancel_qfacPoly_mod {f g : PowerSeries ℤ} {N M : ℕ}
    (h : ∀ m < M, PowerSeries.coeff m (((qfacPoly 1 N : Polynomial ℤ) : PowerSeries ℤ) * f) =
      PowerSeries.coeff m (((qfacPoly 1 N : Polynomial ℤ) : PowerSeries ℤ) * g)) :
    ∀ m < M, PowerSeries.coeff m f = PowerSeries.coeff m g := by
  let invQ : PowerSeries ℤ := ∏ k ∈ range N, invOneSubPow (k + 1)
  have hinv : invQ * ((qfacPoly 1 N : Polynomial ℤ) : PowerSeries ℤ) = 1 := by
    dsimp only [invQ, qfacPoly]
    rw [coe_finset_prod, ← prod_mul_distrib]
    apply prod_eq_one
    intro k _
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, one_mul]
    rw [mul_comm]
    exact one_sub_X_pow_mul_invOneSubPow (k + 1) (by omega)
  intro m hm
  have h1 := ps_coeff_mul_congr (h := invQ) h m hm
  have e1 : ((qfacPoly 1 N : Polynomial ℤ) : PowerSeries ℤ) * f * invQ = f := by
    calc _ = (invQ * ((qfacPoly 1 N : Polynomial ℤ) : PowerSeries ℤ)) * f := by ring
      _ = f := by rw [hinv, one_mul]
  have e2 : ((qfacPoly 1 N : Polynomial ℤ) : PowerSeries ℤ) * g * invQ = g := by
    calc _ = (invQ * ((qfacPoly 1 N : Polynomial ℤ) : PowerSeries ℤ)) * g := by ring
      _ = g := by rw [hinv, one_mul]
  rwa [e1, e2] at h1

/-- Pure `Polynomial ℤ` big-O zero-coefficient lemma:
    if `|aeval x P| ≤ C * x ^ n` for all `x ∈ (0, δ)` (with `δ > 0`),
    then `P.coeff m = 0` for all `m < n`! -/
lemma poly_coeff_zero_of_bigO (P : Polynomial ℤ) (n : ℕ) (C δ : ℝ) (hδ : 0 < δ)
    (hO : ∀ x : ℝ, 0 < x → x < δ → |aeval x P| ≤ C * x ^ n) :
    ∀ m < n, P.coeff m = 0 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    -- Factor out `x^m`: `aeval x P = x^m * (P.coeff m + x * R(x))`
    have hcoeff0 : ∀ k < m, P.coeff k = 0 := fun k hk => ih k hk (lt_trans hk hm)
    have hfactor : ∀ x : ℝ, aeval x P =
        x ^ m * ((P.coeff m : ℝ) + ∑ k ∈ Ico (m + 1) (P.natDegree + 1), (P.coeff k : ℝ) * x ^ (k - m)) := by
      intro x
      rw [aeval_eq_sum_range, mul_add, mul_sum]
      by_cases hmd : m ≤ P.natDegree
      · have h0 : ∑ i ∈ Ico 0 m, P.coeff i • x ^ i = 0 :=
          sum_eq_zero fun i hi => by rw [mem_Ico] at hi; simp [hcoeff0 i hi.2]
        have hm_term : ∑ i ∈ Ico m (m + 1), P.coeff i • x ^ i = x ^ m * (P.coeff m : ℝ) := by
          rw [Nat.Ico_succ_singleton, sum_singleton, zsmul_eq_mul, mul_comm]
        have hfull : ∑ i ∈ range (P.natDegree + 1), P.coeff i • x ^ i =
            (∑ i ∈ Ico 0 m, P.coeff i • x ^ i) + (∑ i ∈ Ico m (m + 1), P.coeff i • x ^ i) +
            (∑ i ∈ Ico (m + 1) (P.natDegree + 1), P.coeff i • x ^ i) := by
          rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (m + 1)) (Nat.succ_le_succ hmd),
            ← sum_Ico_consecutive _ (Nat.zero_le m) (Nat.le_succ m)]
        rw [hfull, h0, zero_add, hm_term]
        congr 1
        apply sum_congr rfl
        intro k hk
        rw [mem_Ico] at hk
        rw [zsmul_eq_mul, mul_left_comm, ← pow_add, show m + (k - m) = k by omega]
      · have hm0 : P.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hzero : ∑ i ∈ range (P.natDegree + 1), P.coeff i • x ^ i = 0 :=
          sum_eq_zero fun i hi => by rw [mem_range] at hi; simp [hcoeff0 i (by omega)]
        rw [hzero, hm0, Int.cast_zero, mul_zero, zero_add, Ico_eq_empty (by omega), sum_empty]
    -- Now let `B := ∑ k ∈ Ico (m+1) (P.natDegree+1), |P.coeff k|` and choose `x` tiny!
    set B : ℝ := ∑ k ∈ Ico (m + 1) (P.natDegree + 1), |(P.coeff k : ℝ)|
    have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
    by_contra hne
    have hpos : (1 : ℝ) ≤ |(P.coeff m : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |P.coeff m| := Int.one_le_abs hne
      exact_mod_cast h1
    set x := min (δ / 2) (min (1 / 2) (1 / (2 * (|C| + B + 1))))
    have hx0 : 0 < x := by
      apply lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    have hxδ : x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hx1 : x ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hxB : x * (|C| + B + 1) ≤ 1 / 2 := by
      have h1 : x ≤ 1 / (2 * (|C| + B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hden : 0 < |C| + B + 1 := by positivity
      calc x * (|C| + B + 1) ≤ (1 / (2 * (|C| + B + 1))) * (|C| + B + 1) := by gcongr
        _ = 1 / 2 := by field_simp
    have htail : |∑ k ∈ Ico (m + 1) (P.natDegree + 1), (P.coeff k : ℝ) * x ^ (k - m)| ≤ B * x := by
      calc _ ≤ ∑ k ∈ Ico (m + 1) (P.natDegree + 1), |(P.coeff k : ℝ) * x ^ (k - m)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Ico (m + 1) (P.natDegree + 1), |(P.coeff k : ℝ)| * x := by
            apply sum_le_sum
            intro k hk
            rw [mem_Ico] at hk
            rw [abs_mul, abs_pow, abs_of_pos hx0]
            gcongr
            calc x ^ (k - m) ≤ x ^ 1 := pow_le_pow_of_le_one (le_of_lt hx0) (by linarith) (by omega)
              _ = x := pow_one x
        _ = B * x := by rw [← sum_mul]
    have hbound := hO x hx0 hxδ
    rw [hfactor x, abs_mul, abs_pow, abs_of_pos hx0] at hbound
    have hxm : 0 < x ^ m := pow_pos hx0 m
    have hpow_le : x ^ n ≤ x ^ m * x := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one (le_of_lt hx0) (by linarith) (by omega)
    have hrem : |(P.coeff m : ℝ) + ∑ k ∈ Ico (m + 1) (P.natDegree + 1), (P.coeff k : ℝ) * x ^ (k - m)| ≤
        |C| * x := by
      have h1 : x ^ m * |(P.coeff m : ℝ) + ∑ k ∈ Ico (m + 1) (P.natDegree + 1), (P.coeff k : ℝ) * x ^ (k - m)| ≤
          x ^ m * (|C| * x) := by
        calc _ ≤ C * x ^ n := hbound
          _ ≤ |C| * x ^ n := by gcongr; exact le_abs_self C
          _ ≤ |C| * (x ^ m * x) := by gcongr
          _ = x ^ m * (|C| * x) := by ring
      exact le_of_mul_le_mul_left h1 hxm
    have htri : |(P.coeff m : ℝ)| ≤ |C| * x + B * x := by
      have := abs_add_le ((P.coeff m : ℝ) + ∑ k ∈ Ico (m + 1) (P.natDegree + 1), (P.coeff k : ℝ) * x ^ (k - m))
        (-(∑ k ∈ Ico (m + 1) (P.natDegree + 1), (P.coeff k : ℝ) * x ^ (k - m)))
      simp only [add_neg_cancel_right, abs_neg] at this
      linarith
    nlinarith

-- ### Part 4: Section 5 (`leRadiusBound`) — Existence of Saddle Point `r ∈ (r_0, 1]`

def alpha : ℝ := 2 / Real.sqrt 3

def r0 (n : ℕ) : ℝ := Real.exp (-Real.sqrt (alpha / (n : ℝ)))

def fP0 (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Ico 2 n, (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k))

lemma alpha_pos : 0 < alpha := by
  unfold alpha; positivity

lemma r0_pos (n : ℕ) : 0 < r0 n := Real.exp_pos _

lemma r0_lt_one (n : ℕ) (hn : 1 ≤ n) : r0 n < 1 := by
  unfold r0
  rw [Real.exp_lt_one_iff]
  have h1 : 0 < alpha / (n : ℝ) := div_pos alpha_pos (Nat.cast_pos.mpr (by omega))
  linarith [Real.sqrt_pos.mpr h1]

lemma rational_le_alpha {x : ℝ} (hx0 : 0 ≤ x) :
    (1 + 2 * x) / (1 + x + x ^ 2) ≤ alpha := by
  unfold alpha
  have hden : 0 < 1 + x + x ^ 2 := by nlinarith
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_div_iff₀ hden hs3]
  have hsq : ((1 + 2 * x) * Real.sqrt 3) ^ 2 ≤ (2 * (1 + x + x ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hdiff : (2 * (1 + x + x ^ 2)) ^ 2 - (1 + 2 * x) ^ 2 * 3 =
        (2 * x ^ 2 + 2 * x - 1) ^ 2 := by ring
    have hpos : 0 ≤ (2 * x ^ 2 + 2 * x - 1) ^ 2 := sq_nonneg _
    linarith
  nlinarith [sq_nonneg ((1 + 2 * x) * Real.sqrt 3), sq_nonneg (2 * (1 + x + x ^ 2)),
    show 0 ≤ (1 + 2 * x) * Real.sqrt 3 by positivity,
    show 0 ≤ 2 * (1 + x + x ^ 2) by positivity]

lemma sum_k_pow_lt_div (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ k ∈ range (n + 1), (k : ℝ) * r ^ k < r / (1 - r) ^ 2 := by
  have h1mr : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  rw [lt_div_iff₀ h1mr]
  have hid : (1 - r) ^ 2 * ∑ k ∈ range (n + 1), (k : ℝ) * r ^ k =
      r - ((n : ℝ) + 1) * r ^ (n + 1) + (n : ℝ) * r ^ (n + 2) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ r (m + 2), pow_succ r (m + 1)]
      ring
  rw [mul_comm, hid]
  have hrem : (n : ℝ) * r ^ (n + 2) < ((n : ℝ) + 1) * r ^ (n + 1) := by
    rw [pow_succ]
    have hpow : 0 < r ^ (n + 1) := pow_pos hr0 (n + 1)
    have h1 : (n : ℝ) * r < (n : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  linarith

lemma exp_div_sq_lt_inv_sq {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 < 1 / u ^ 2 := by
  have he_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < (1 - Real.exp (-u)) ^ 2 := sq_pos_of_pos (sub_pos.mpr he_lt)
  rw [div_lt_div_iff₀ hden (sq_pos_of_pos hu), one_mul]
  -- Equivalently: `u^2 < (exp(u/2) - exp(-u/2))^2`, i.e., `u < exp(u/2) - exp(-u/2)`!
  have hsinh : u < Real.exp (u / 2) - Real.exp (-(u / 2)) := by
    -- By `Real.add_one_lt_exp` applied to `u/2` and `-(u/2)`? No, we need cubic term!
    -- Derivative of `g(t) = exp(t) - exp(-t) - 2*t` is `exp(t) + exp(-t) - 2 = (exp(t/2) - exp(-t/2))^2 > 0`!
    let g : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t) - 2 * t
    have hderiv : ∀ t, HasDerivAt g (Real.exp t + Real.exp (-t) - 2) t := fun t => by
      have h1 := Real.hasDerivAt_exp t
      have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have h3 := (hasDerivAt_id t).const_mul (2 : ℝ)
      exact ((h1.sub h2).sub h3).congr_deriv (by ring)
    have hpos_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (u / 2), 0 < Real.exp t + Real.exp (-t) - 2 := fun t ht => by
      have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have hne : Real.exp t ≠ 1 := ne_of_gt (Real.one_lt_exp_iff.mpr ht.1)
      have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hpos : 0 < Real.exp t := Real.exp_pos t
      have : Real.exp t * (Real.exp t + Real.exp (-t) - 2) = (Real.exp t - 1) ^ 2 := by
        nlinarith [hmul]
      nlinarith
    have hmono : g 0 < g (u / 2) := by
      have hcont : ContinuousOn g (Set.Icc 0 (u / 2)) :=
        fun t _ => (hderiv t).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope g (fun t => Real.exp t + Real.exp (-t) - 2)
        (by linarith : (0 : ℝ) < u / 2) hcont (fun t _ => hderiv t)
      have hcp := hpos_deriv c hc
      have hu2 : 0 < u / 2 - 0 := by linarith
      rw [eq_div_iff (ne_of_gt hu2)] at hval
      nlinarith
    simp only [g, neg_zero, Real.exp_zero, sub_self, mul_zero] at hmono
    linarith
  have hsq : u ^ 2 < (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := by
    nlinarith
  have hid : Real.exp (-u) * (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 = (1 - Real.exp (-u)) ^ 2 := by
    have e1 : Real.exp (-u) * Real.exp (u / 2) * Real.exp (u / 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, show -u + u / 2 + u / 2 = 0 by ring, Real.exp_zero]
    have e2 : Real.exp (-u) * Real.exp (u / 2) * Real.exp (-(u / 2)) = Real.exp (-u) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    have e3 : Real.exp (-u) * Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    linear_combination e1 - 2 * e2 + e3
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  nlinarith

lemma fP0_at_one (n : ℕ) (hn : 2 ≤ n) : fP0 n 1 = ((n ^ 2 - n - 2 : ℕ) : ℝ) / 2 := by
  unfold fP0
  have hterm : ∀ k ∈ Ico 2 n,
      (k : ℝ) * (2 * (1 : ℝ) ^ (2 * k) + (1 : ℝ) ^ k) / (1 + (1 : ℝ) ^ k + (1 : ℝ) ^ (2 * k)) = (k : ℝ) := by
    intro k _; simp only [one_pow]; ring
  rw [sum_congr rfl hterm]
  have hsum : ∀ N : ℕ, 2 ≤ N → ∑ k ∈ Ico 2 N, (k : ℝ) = ((N : ℝ) ^ 2 - (N : ℝ) - 2) / 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp; ring
    | succ m hm ih =>
      rw [sum_Ico_succ_top hm, ih]
      push_cast; ring
  rw [hsum n hn]
  have hsub1 : n ≤ n ^ 2 := by nlinarith
  have hsub2 : 2 ≤ n ^ 2 - n := by
    have : n + 2 ≤ n ^ 2 := by nlinarith
    omega
  rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1]
  push_cast; ring

lemma fP0_at_r0_lt (n : ℕ) (hn : 2 ≤ n) : fP0 n (r0 n) < (n : ℝ) := by
  set r := r0 n
  have hr0 : 0 < r := r0_pos n
  have hr1 : r < 1 := r0_lt_one n (by omega)
  have h1 : fP0 n r ≤ alpha * ∑ k ∈ Ico 2 n, (k : ℝ) * r ^ k := by
    unfold fP0
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    have hrat := rational_le_alpha (pow_nonneg (le_of_lt hr0) k)
    have hpow : (r ^ k) ^ 2 = r ^ (2 * k) := by rw [← pow_mul, mul_comm]
    rw [hpow] at hrat
    have hkr : 0 ≤ (k : ℝ) * r ^ k := by positivity
    calc (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k))
        = (k : ℝ) * r ^ k * ((1 + 2 * r ^ k) / (1 + r ^ k + r ^ (2 * k))) := by
            have : 2 * r ^ (2 * k) + r ^ k = r ^ k * (1 + 2 * r ^ k) := by
              rw [← hpow]; ring
            rw [this]; ring
      _ ≤ (k : ℝ) * r ^ k * alpha := mul_le_mul_of_nonneg_left hrat hkr
      _ = alpha * ((k : ℝ) * r ^ k) := by ring
  have h2 : ∑ k ∈ Ico 2 n, (k : ℝ) * r ^ k ≤ ∑ k ∈ range (n + 1), (k : ℝ) * r ^ k :=
    sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [mem_Ico] at hk; rw [mem_range]; omega)
      fun _ _ _ => by positivity
  have h3 : ∑ k ∈ range (n + 1), (k : ℝ) * r ^ k < r / (1 - r) ^ 2 :=
    sum_k_pow_lt_div n hr0 hr1
  set u := Real.sqrt (alpha / (n : ℝ))
  have hu : 0 < u := Real.sqrt_pos.mpr (div_pos alpha_pos (Nat.cast_pos.mpr (by omega)))
  have h4 : r / (1 - r) ^ 2 < 1 / u ^ 2 := exp_div_sq_lt_inv_sq hu
  have hu2 : u ^ 2 = alpha / (n : ℝ) := Real.sq_sqrt (le_of_lt (div_pos alpha_pos (Nat.cast_pos.mpr (by omega))))
  have hal : 0 < alpha := alpha_pos
  have hfinal : alpha * (1 / u ^ 2) = (n : ℝ) := by
    rw [hu2]
    have hne : alpha ≠ 0 := ne_of_gt hal
    have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  calc fP0 n r ≤ alpha * ∑ k ∈ Ico 2 n, (k : ℝ) * r ^ k := h1
    _ ≤ alpha * ∑ k ∈ range (n + 1), (k : ℝ) * r ^ k := mul_le_mul_of_nonneg_left h2 (le_of_lt hal)
    _ < alpha * (r / (1 - r) ^ 2) := mul_lt_mul_of_pos_left h3 hal
    _ < alpha * (1 / u ^ 2) := mul_lt_mul_of_pos_left h4 hal
    _ = (n : ℝ) := hfinal

/-- Section 5 Main Lemma (`leRadiusBound`): for every `n ≥ 2` and `m` with `n ≤ m` and
    `2 * m ≤ n ^ 2 - n - 2`, there exists a saddle point `r ∈ (r_0, 1]` solving `fP0 n r = m`! -/
theorem saddle_point_exists (n m : ℕ) (hn : 2 ≤ n) (hm1 : n ≤ m) (hm2 : 2 * m ≤ n ^ 2 - n - 2) :
    ∃ r : ℝ, r0 n < r ∧ r ≤ 1 ∧ fP0 n r = (m : ℝ) := by
  have hcont : ContinuousOn (fP0 n) (Set.Icc (r0 n) 1) := by
    unfold fP0
    apply continuousOn_finsetSum
    intro k _
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (r0_pos n) hx.1
      have : 0 < 1 + x ^ k + x ^ (2 * k) := by positivity
      linarith
  have hr0_le : r0 n ≤ 1 := le_of_lt (r0_lt_one n (by omega))
  have hlow : fP0 n (r0 n) < (m : ℝ) := lt_of_lt_of_le (fP0_at_r0_lt n hn) (Nat.cast_le.mpr hm1)
  have hhigh : (m : ℝ) ≤ fP0 n 1 := by
    rw [fP0_at_one n hn]
    have : (2 * m : ℝ) ≤ ((n ^ 2 - n - 2 : ℕ) : ℝ) := by exact_mod_cast hm2
    linarith
  have hmem : (m : ℝ) ∈ Set.Icc (fP0 n (r0 n)) (fP0 n 1) := ⟨le_of_lt hlow, hhigh⟩
  obtain ⟨r, ⟨hr1, hr2⟩, hreq⟩ := intermediate_value_Icc hr0_le hcont hmem
  have hr_gt : r0 n < r := by
    rcases lt_or_eq_of_le hr1 with hlt | heq
    · exact hlt
    · subst heq; linarith
  exact ⟨r, hr_gt, hr2, hreq⟩

end WangMod2

namespace WangH3

open Polynomial Finset BigOperators Real Complex
open WangMod1

-- === Part 1: Section 4 Head-Coefficient Positivity (m < n) ===

private lemma qfacPoly_comp_X_pow_three (m : ℕ) :
    (WangMod2.qfacPoly 1 m).comp ((X : Polynomial ℤ) ^ 3) = WangMod2.qfacPoly 3 m := by
  induction m with
  | zero => simp [WangMod2.qfacPoly_zero]
  | succ m ih =>
    rw [WangMod2.qfacPoly_succ, WangMod2.qfacPoly_succ, mul_comp, ih, sub_comp, one_comp, pow_comp, X_comp, ← pow_mul]
    rw [show 3 * (1 * (m + 1)) = 3 * (m + 1) by omega]

private lemma borProd_mod1_eq_mod2 (n : ℕ) :
    WangMod1.borProd n = ∏ j ∈ range n, (1 - (X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - X ^ (3 * j + 2)) := rfl

private lemma qfacPoly_one_coeff_one (m : ℕ) (hm : 1 ≤ m) :
    (WangMod2.qfacPoly 1 m).coeff 1 = -1 := by
  have h1 : WangMod2.qfacPoly 1 m = (1 - X) * ∏ k ∈ Ico 1 m, (1 - (X : Polynomial ℤ) ^ (k + 1)) := by
    have h := WangMod2.qfacPoly_eq_mul_Ico 1 1 m hm
    simpa [WangMod2.qfacPoly, show 1 * (0 + 1) = 1 by decide] using h
  rw [h1]
  have hico := WangMod2.coeff_prod_one_sub_eq_one (a := 1) (b := m) (s := 1) (M := 2) (by omega)
  have hcong := WangMod2.coeff_mul_congr_left (r := (1 - X : Polynomial ℤ)) hico 1 (by omega)
  simp only [one_mul] at hcong
  rw [hcong, mul_one, coeff_sub, coeff_one, coeff_X]; decide

private lemma polyB_polyC_head_eq_ps (n : ℕ) (hn : 2 ≤ n) :
    (∀ m < n, (polyB n).coeff m = PowerSeries.coeff m (WangMod2.psB n)) ∧
    (∀ m ≤ n, (polyC n).coeff m = PowerSeries.coeff m (WangMod2.psC n)) ∧
    (polyB n).coeff n + 1 = PowerSeries.coeff n (WangMod2.psB n) := by
  -- Step 1: exact identity `(qfacPoly 1 (3*n)).coeff (3*m+1) = -(qfacPoly 1 n * polyB n).coeff m`
  --         and `(qfacPoly 1 (3*n)).coeff (3*m+2) = -(qfacPoly 1 n * polyC n).coeff m`!
  have hmul_eq : WangMod2.qfacPoly 1 (3 * n) =
      (WangMod2.qfacPoly 1 n * polyA n).comp (X ^ 3) -
      X * (WangMod2.qfacPoly 1 n * polyB n).comp (X ^ 3) -
      X ^ 2 * (WangMod2.qfacPoly 1 n * polyC n).comp (X ^ 3) := by
    have h1 := WangMod2.borProd_mul_qfacPoly3_eq n
    rw [← borProd_mod1_eq_mod2, borProd_eq_ABC, ← qfacPoly_comp_X_pow_three n] at h1
    rw [← h1]
    simp only [mul_comp]
    ring
  have hqB : ∀ m : ℕ, (WangMod2.qfacPoly 1 (3 * n)).coeff (3 * m + 1) = -(WangMod2.qfacPoly 1 n * polyB n).coeff m := fun m => by
    rw [hmul_eq, coeff_sub, coeff_sub, coeff_comp_X_pow_three, if_neg (by omega : ¬ 3 ∣ (3 * m + 1)),
      coeff_X_mul, coeff_comp_X_pow_three, if_pos (by omega : 3 ∣ (3 * m)), show 3 * m / 3 = m by omega,
      coeff_X_pow_mul']
    split_ifs with h2
    · rw [coeff_comp_X_pow_three, if_neg (by omega : ¬ 3 ∣ (3 * m + 1 - 2))]; ring
    · ring
  have hqC : ∀ m : ℕ, (WangMod2.qfacPoly 1 (3 * n)).coeff (3 * m + 2) = -(WangMod2.qfacPoly 1 n * polyC n).coeff m := fun m => by
    rw [hmul_eq, coeff_sub, coeff_sub, coeff_comp_X_pow_three, if_neg (by omega : ¬ 3 ∣ (3 * m + 2)),
      coeff_X_mul, coeff_comp_X_pow_three, if_neg (by omega : ¬ 3 ∣ (3 * m + 1)),
      coeff_X_pow_mul', if_pos (by omega : 2 ≤ 3 * m + 2), show 3 * m + 2 - 2 = 3 * m by omega,
      coeff_comp_X_pow_three, if_pos (by omega : 3 ∣ (3 * m)), show 3 * m / 3 = m by omega]
    ring
  -- Step 2: compare `qfacPoly 1 (9 * n)` with `qfacPoly 1 (3 * n) * (1 - X^(3*n+1)) * (1 - X^(3*n+2))` mod `X^(3*n+3)`!
  have h9_congr : ∀ t < 3 * n + 3,
      (WangMod2.qfacPoly 1 (9 * n)).coeff t =
      (WangMod2.qfacPoly 1 (3 * n) * ((1 - X ^ (3 * n + 1)) * (1 - X ^ (3 * n + 2)))).coeff t := by
    intro t ht
    have hsplit : WangMod2.qfacPoly 1 (9 * n) =
        (WangMod2.qfacPoly 1 (3 * n) * ((1 - X ^ (3 * n + 1)) * (1 - X ^ (3 * n + 2)))) *
          ∏ k ∈ Ico (3 * n + 2) (9 * n), (1 - (X : Polynomial ℤ) ^ (k + 1)) := by
      rw [WangMod2.qfacPoly_eq_mul_Ico 1 (3 * n + 2) (9 * n) (by omega),
        show 3 * n + 2 = (3 * n + 1) + 1 by omega, WangMod2.qfacPoly_succ, WangMod2.qfacPoly_succ]
      simp only [one_mul]; ring
    rw [hsplit]
    have hico := WangMod2.coeff_prod_one_sub_eq_one (a := 3 * n + 2) (b := 9 * n) (s := 1) (M := 3 * n + 3) (by omega)
    have hcong := WangMod2.coeff_mul_congr_left
      (r := WangMod2.qfacPoly 1 (3 * n) * ((1 - X ^ (3 * n + 1)) * (1 - X ^ (3 * n + 2)))) hico t ht
    simpa only [one_mul, mul_one] using hcong
  -- Compute `(qfacPoly 1 (3*n) * ((1 - X^(3*n+1)) * (1 - X^(3*n+2)))).coeff t` for `t ≤ 3*n + 2`!
  have h12_exp : ∀ (p : Polynomial ℤ) (t : ℕ), t < 3 * n + 3 →
      (p * ((1 - X ^ (3 * n + 1)) * (1 - X ^ (3 * n + 2)))).coeff t =
        p.coeff t - (if 3 * n + 1 ≤ t then p.coeff (t - (3 * n + 1)) else 0) -
          (if 3 * n + 2 ≤ t then p.coeff (t - (3 * n + 2)) else 0) := by
    intro p t ht
    have hexp : p * ((1 - (X : Polynomial ℤ) ^ (3 * n + 1)) * (1 - X ^ (3 * n + 2))) =
        p - X ^ (3 * n + 1) * p - X ^ (3 * n + 2) * p + X ^ (6 * n + 3) * p := by
      have hp : (X : Polynomial ℤ) ^ (3 * n + 1) * X ^ (3 * n + 2) = X ^ (6 * n + 3) := by
        rw [← pow_add]; congr 1; omega
      linear_combination p * hp
    rw [hexp, coeff_add, coeff_sub, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul', coeff_X_pow_mul',
      if_neg (by omega : ¬ 6 * n + 3 ≤ t), add_zero]
  -- Step 3: `qfacPoly 1 n ≡ qfacPoly 1 (3*n) (mod X^(n + 1))`!
  have hq1_congr : ∀ m < n + 1,
      PowerSeries.coeff m ((WangMod2.qfacPoly 1 n : Polynomial ℤ) : PowerSeries ℤ) =
      PowerSeries.coeff m ((WangMod2.qfacPoly 1 (3 * n) : Polynomial ℤ) : PowerSeries ℤ) := by
    intro m hm
    simp only [Polynomial.coeff_coe]
    rw [WangMod2.qfacPoly_eq_mul_Ico 1 n (3 * n) (by omega)]
    have hico := WangMod2.coeff_prod_one_sub_eq_one (a := n) (b := 3 * n) (s := 1) (M := n + 1) (by omega)
    have hcong := WangMod2.coeff_mul_congr_left (r := WangMod2.qfacPoly 1 n) hico m hm
    simpa only [mul_one] using hcong.symm
  -- Step 4: show `qfacPoly 1 n * (polyB n + X^n) ≡ qfacPoly 1 n * psB n (mod X^(n + 1))`!
  have hB_ps : ∀ m < n + 1, PowerSeries.coeff m (((polyB n + X ^ n : Polynomial ℤ) : PowerSeries ℤ)) =
      PowerSeries.coeff m (WangMod2.psB n) := by
    apply WangMod2.ps_cancel_qfacPoly_mod (N := n) (M := n + 1)
    intro m hm
    rw [← Polynomial.coe_mul, Polynomial.coeff_coe,
      WangMod2.ps_coeff_mul_congr hq1_congr m hm,
      WangMod2.qfacPoly_mul_psB_congr n (by omega) m (by omega)]
    have hpent := (WangMod2.pentagonal_mod3_splits n (by omega) m (by omega)).1
    have h9 := h9_congr (3 * m + 1) (by omega)
    rw [h12_exp _ _ (by omega), hqB m] at h9
    have hq0 := WangMod2.qfacPoly_coeff_zero 1 (3 * n) (by decide)
    have hmul_add : (WangMod2.qfacPoly 1 n * (polyB n + X ^ n)).coeff m =
        (WangMod2.qfacPoly 1 n * polyB n).coeff m + (if n ≤ m then (WangMod2.qfacPoly 1 n).coeff (m - n) else 0) := by
      rw [mul_add, coeff_add, mul_comm (WangMod2.qfacPoly 1 n) (X ^ n), coeff_X_pow_mul']
    rw [hmul_add]
    by_cases hmn : m = n
    · subst hmn
      simp only [show 3 * m + 1 ≤ 3 * m + 1 by omega, ↓reduceIte, show ¬ 3 * m + 2 ≤ 3 * m + 1 by omega,
        Nat.sub_self, hq0, sub_zero, le_refl, WangMod2.qfacPoly_coeff_zero 1 m (by decide)] at h9 ⊢
      linarith
    · simp only [show ¬ 3 * n + 1 ≤ 3 * m + 1 by omega, show ¬ 3 * n + 2 ≤ 3 * m + 1 by omega,
        show ¬ n ≤ m by omega, ↓reduceIte, sub_zero, add_zero] at h9 ⊢
      linarith
  -- Step 5: show `qfacPoly 1 n * polyC n ≡ qfacPoly 1 n * psC n (mod X^(n + 1))`!
  have hC_ps : ∀ m < n + 1, PowerSeries.coeff m ((polyC n : Polynomial ℤ) : PowerSeries ℤ) =
      PowerSeries.coeff m (WangMod2.psC n) := by
    apply WangMod2.ps_cancel_qfacPoly_mod (N := n) (M := n + 1)
    intro m hm
    rw [← Polynomial.coe_mul, Polynomial.coeff_coe,
      WangMod2.ps_coeff_mul_congr hq1_congr m hm,
      WangMod2.qfacPoly_mul_psC_congr n (by omega) m (by omega)]
    have hpent := (WangMod2.pentagonal_mod3_splits n (by omega) m (by omega)).2
    have h9 := h9_congr (3 * m + 2) (by omega)
    rw [h12_exp _ _ (by omega), hqC m] at h9
    have hq0 := WangMod2.qfacPoly_coeff_zero 1 (3 * n) (by decide)
    have hq1 := qfacPoly_one_coeff_one (3 * n) (by omega)
    by_cases hmn : m = n
    · subst hmn
      simp only [show 3 * m + 1 ≤ 3 * m + 2 by omega, show 3 * m + 2 ≤ 3 * m + 2 by omega, ↓reduceIte,
        show 3 * m + 2 - (3 * m + 1) = 1 by omega, Nat.sub_self, hq0, hq1] at h9
      linarith
    · simp only [show ¬ 3 * n + 1 ≤ 3 * m + 2 by omega, show ¬ 3 * n + 2 ≤ 3 * m + 2 by omega,
        ↓reduceIte, sub_zero] at h9
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have h := hB_ps m (by omega)
    rw [Polynomial.coeff_coe, coeff_add, coeff_X_pow, if_neg (by omega), add_zero] at h
    exact h
  · intro m hm
    have h := hC_ps m (by omega)
    rwa [Polynomial.coeff_coe] at h
  · have h := hB_ps n (by omega)
    rw [Polynomial.coeff_coe, coeff_add, coeff_X_pow, if_pos rfl] at h
    exact h

private lemma polyC_eq_D_add_F (n : ℕ) (hn : 2 ≤ n) :
    polyC n = (1 + X ^ n) * polyD n + X ^ (n + 1) * polyF n := by
  apply poly_eq_of_aeval_eq_Ioo
  intro x hx0 hx1
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
  have reg_inv : ∀ k : ℕ, k ≠ 0 → 1 - (x⁻¹) ^ k ≠ 0 := fun k hk => by
    intro h0
    have h1 : (x⁻¹) ^ k = 1 := by linarith
    have h2 : x ^ k = 1 := by rw [inv_pow, inv_eq_one] at h1; exact h1
    exact reg k hk (by linarith)
  -- Show `aeval x (polyC n) = x^(n^2 - 1) * aeval x⁻¹ (polyB n)` from `borProd_palindromic`!
  have hC_rec : aeval x (polyC n) = x ^ (n ^ 2 - 1) * aeval x⁻¹ (polyB n) := by
    have hdegB : (polyB n).natDegree ≤ n ^ 2 - 1 := by
      rw [polyB_eq_D_add_E]
      have hD := polyD_natDegree_le n hn
      have hE := polyE_natDegree_le n hn
      have h1 : ((X : Polynomial ℤ) * (1 + X ^ n) * polyD n).natDegree ≤ n ^ 2 - 1 := by
        calc _ ≤ ((X : Polynomial ℤ) * (1 + X ^ n)).natDegree + (polyD n).natDegree := natDegree_mul_le
          _ ≤ ((X : Polynomial ℤ).natDegree + (1 + X ^ n).natDegree) + (n ^ 2 - n - 2) :=
              Nat.add_le_add natDegree_mul_le hD
          _ ≤ (1 + n) + (n ^ 2 - n - 2) := by
              have hx1' : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
              have h1x : (1 + (X : Polynomial ℤ) ^ n).natDegree ≤ n :=
                (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_X_pow_le n))
              omega
          _ = n ^ 2 - 1 := by
              have : n + 2 ≤ n ^ 2 := by nlinarith
              omega
      have : n + 2 ≤ n ^ 2 := by nlinarith
      exact (natDegree_add_le _ _).trans (max_le h1 (by omega))
    have hdegC : (polyC n).natDegree ≤ n ^ 2 - 1 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro m hm
      have h1 : (borProd n).coeff (3 * m + 2) = -(polyC n).coeff m := borProd_coeff_mod3_two n m
      have h2 : (borProd n).coeff (3 * m + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (borProd_natDegree_le n) (by
          have : 1 ≤ n ^ 2 := by nlinarith
          omega))
      omega
    have hpal_BC : ∀ m ≤ n ^ 2 - 1, (polyC n).coeff m = (polyB n).coeff (n ^ 2 - 1 - m) := fun m hm => by
      have hn2 : 1 ≤ n ^ 2 := by nlinarith
      have h1 := borProd_coeff_mod3_two n m
      have h2 := borProd_coeff_mod3_one n (n ^ 2 - 1 - m)
      have h3 := borProd_palindromic n (3 * m + 2) (by omega)
      have hsub : 3 * n ^ 2 - (3 * m + 2) = 3 * (n ^ 2 - 1 - m) + 1 := by omega
      rw [hsub, h2, h1] at h3; omega
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdegC), aeval_eq_sum_range' (Nat.lt_succ_of_le hdegB), mul_sum]
    apply Finset.sum_nbij (fun m => n ^ 2 - 1 - m)
    · intro m hm; rw [mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 h; simp only [mem_coe, mem_range] at hm1 hm2; dsimp only at h; omega
    · intro k hk; simp only [mem_coe, mem_range] at hk
      refine ⟨n ^ 2 - 1 - k, mem_coe.mpr (mem_range.mpr (by omega)), ?_⟩; dsimp only; omega
    · intro m hm; rw [mem_range] at hm
      rw [zsmul_eq_mul, zsmul_eq_mul, hpal_BC m (by omega), inv_pow]
      have heq : x ^ (n ^ 2 - 1) * (((polyB n).coeff (n ^ 2 - 1 - m) : ℝ) * (x ^ (n ^ 2 - 1 - m))⁻¹) =
          ((polyB n).coeff (n ^ 2 - 1 - m) : ℝ) * (x ^ (n ^ 2 - 1) * (x ^ (n ^ 2 - 1 - m))⁻¹) := by ring
      rw [heq, ← pow_sub₀ x hx_ne (by omega : n ^ 2 - 1 - m ≤ n ^ 2 - 1),
        show n ^ 2 - 1 - (n ^ 2 - 1 - m) = m by omega]
  -- Also `x^(n^2-n-2) * aeval x⁻¹ (polyD n) = aeval x (polyD n)` and `x^(n^2-n-2) * aeval x⁻¹ (polyE n) = aeval x (polyF n)`!
  have hD_rec : x ^ (n ^ 2 - n - 2) * aeval x⁻¹ (polyD n) = aeval x (polyD n) := by
    simp only [polyD, map_sum, polyDnj_aeval x⁻¹ reg_inv, polyDnj_aeval x reg, mul_sum]
    exact sum_congr rfl fun j _ => valDnj_inv x hx0 hx1 n j hn
  have hE_rec : x ^ (n ^ 2 - n - 2) * aeval x⁻¹ (polyE n) = aeval x (polyF n) := by
    simp only [polyE, polyF, map_sum, polyEnj_aeval x⁻¹ reg_inv, polyFnj_aeval x reg, mul_sum]
    exact sum_congr rfl fun j _ => valEnj_inv x hx0 hx1 n j hn
  rw [hC_rec, polyB_eq_D_add_E]
  simp only [map_add, map_mul, map_one, map_pow, aeval_X]
  have hn2 : n + 2 ≤ n ^ 2 := by nlinarith
  have hp1 : x ^ (n ^ 2 - 1) * x⁻¹ = x ^ n * x ^ (n ^ 2 - n - 2) := by
    rw [← pow_add, show n + (n ^ 2 - n - 2) = n ^ 2 - 1 - 1 by omega]
    have : x ^ (n ^ 2 - 1) = x ^ (n ^ 2 - 1 - 1) * x := by rw [← pow_succ, show n ^ 2 - 1 - 1 + 1 = n ^ 2 - 1 by omega]
    rw [this, mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
  have hp2 : x ^ (n ^ 2 - 1) * (x⁻¹ * (x⁻¹) ^ n) = x ^ (n ^ 2 - n - 2) := by
    rw [inv_pow, ← mul_inv, ← pow_succ', ← pow_sub₀ x hx_ne (by omega : n + 1 ≤ n ^ 2 - 1)]
    congr 1; omega
  have hp3 : x ^ (n ^ 2 - 1) = x ^ (n + 1) * x ^ (n ^ 2 - n - 2) := by
    rw [← pow_add]; congr 1; omega
  calc x ^ (n ^ 2 - 1) * (x⁻¹ * (1 + (x⁻¹) ^ n) * aeval x⁻¹ (polyD n) + aeval x⁻¹ (polyE n))
      = (x ^ (n ^ 2 - 1) * x⁻¹ + x ^ (n ^ 2 - 1) * (x⁻¹ * (x⁻¹) ^ n)) * aeval x⁻¹ (polyD n) +
        x ^ (n ^ 2 - 1) * aeval x⁻¹ (polyE n) := by ring
    _ = (x ^ n * x ^ (n ^ 2 - n - 2) + x ^ (n ^ 2 - n - 2)) * aeval x⁻¹ (polyD n) +
        (x ^ (n + 1) * x ^ (n ^ 2 - n - 2)) * aeval x⁻¹ (polyE n) := by rw [hp1, hp2, hp3]
    _ = (1 + x ^ n) * (x ^ (n ^ 2 - n - 2) * aeval x⁻¹ (polyD n)) +
        x ^ (n + 1) * (x ^ (n ^ 2 - n - 2) * aeval x⁻¹ (polyE n)) := by ring
    _ = (1 + x ^ n) * aeval x (polyD n) + x ^ (n + 1) * aeval x (polyF n) := by rw [hD_rec, hE_rec]

private lemma polyB_sub_polyC_head (n : ℕ) (hn : 7000 < n) :
    ∀ m ≤ n, (polyB n - polyC n).coeff m = (X * polyF n - X ^ n * polyE n).coeff m := by
  -- Express difference as sum over `j ∈ range ((n-1)/3 + 1)`:
  -- For `3*j + 2 ≤ n`: `andrewsB - andrewsC = q * valFnj - q^n * valEnj`!
  -- For `3*j + 1 = n`: `andrewsB - andrewsC = 0`, while `X * polyFnj - X^n * polyEnj` is divisible by `X^(n+1)`!
  set K := (n - 1) / 3 + 1
  let border : Polynomial ℤ :=
    if h : 3 * ((n - 1) / 3) + 1 = n then
      X * polyFnj n ((n - 1) / 3) - X ^ n * polyEnj n ((n - 1) / 3)
    else 0
  have hpoly_eq : polyB n - polyC n = X * polyF n - X ^ n * polyE n - border := by
    apply poly_eq_of_aeval_eq_Ioo
    intro x hx0 hx1
    have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
      ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
    have hB := (andrews_expansion x reg n).2.1
    have hC := (andrews_expansion x reg n).2.2
    simp only [map_sub, map_mul, map_pow, aeval_X, hB, hC, polyF, polyE, map_sum, mul_sum, ← sum_sub_distrib]
    simp only [polyFnj_aeval x reg, polyEnj_aeval x reg]
    have hterm : ∀ j ∈ range K,
        andrewsB x n j - andrewsC x n j =
          (x * valFnj x n j - x ^ n * valEnj x n j) -
            (if 3 * j + 1 = n then x * valFnj x n j - x ^ n * valEnj x n j else 0) := fun j _ => by
      unfold andrewsB andrewsC valFnj valEnj
      by_cases h1 : 3 * j + 2 ≤ n
      · simp only [show 3 * j + 1 ≤ n by omega, h1, show ¬ 3 * j + 1 = n by omega, ↓reduceIte, sub_zero]
        have hp1 : x * x ^ (3 * j) = x ^ (3 * j + 1) := (pow_succ' x (3 * j)).symm
        have hp2 : x * x ^ (3 * j + 1) = x ^ (3 * j + 2) := (pow_succ' x (3 * j + 1)).symm
        have hp3 : x * x ^ n = x ^ (n + 1) := (pow_succ' x n).symm
        set C0 := x ^ (3 * j ^ 2 + 3 * j) * qfac x 3 (n - j - 1) * qfac x 1 (3 * j) /
          (qfac x 1 (n - 3 * j - 1) * qfac x 3 (2 * j + 1) * qfac x 3 j)
        have eB : x ^ (3 * j ^ 2 + 3 * j) * (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2)) *
            qfac x 3 (n - j - 1) * qfac x 1 (3 * j) /
            (qfac x 1 (n - 3 * j - 1) * qfac x 3 (2 * j + 1) * qfac x 3 j) =
            (1 - x ^ (3 * j + 2) + x ^ (n + 1) - x ^ (n + 3 * j + 2)) * C0 := by dsimp only [C0]; ring
        have eC : x ^ (3 * j ^ 2 + 3 * j) * (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2)) *
            qfac x 3 (n - j - 1) * qfac x 1 (3 * j) /
            (qfac x 1 (n - 3 * j - 1) * qfac x 3 (2 * j + 1) * qfac x 3 j) =
            (1 - x ^ (3 * j + 1) + x ^ n - x ^ (n + 3 * j + 2)) * C0 := by dsimp only [C0]; ring
        have eE : x ^ (3 * j ^ 2 + 3 * j) * (1 - x) * qfac x 3 (n - j - 1) * qfac x 1 (3 * j) /
            (qfac x 1 (n - 3 * j - 1) * qfac x 3 (2 * j + 1) * qfac x 3 j) =
            (1 - x) * C0 := by dsimp only [C0]; ring
        rw [eB, eC, eE]
        linear_combination C0 * (hp1 - hp2 + hp3 - x * hp1)
      · by_cases h2 : 3 * j + 1 = n
        · simp only [h1, h2, le_refl, ↓reduceIte, sub_self]
          have hp2 : x ^ (3 * j + 2) = x ^ (n + 1) := by congr 1; omega
          rw [hp2]; ring
        · simp only [show ¬ 3 * j + 1 ≤ n by omega, h1, h2, ↓reduceIte]; ring
    rw [sum_congr rfl hterm, sum_sub_distrib]
    congr 1
    dsimp only [border]
    split_ifs with hbd
    · rw [sum_eq_single ((n - 1) / 3)]
      · rw [if_pos hbd, map_sub, map_mul, map_mul, map_pow, aeval_X, polyFnj_aeval x reg, polyEnj_aeval x reg]
      · intro j _ hne; rw [if_neg (by omega)]
      · intro hnot; exact absurd (mem_range.mpr (by dsimp only [K]; omega)) hnot
    · rw [map_zero, sum_eq_zero]
      intro j _; rw [if_neg (by omega)]
  intro m hm
  rw [hpoly_eq, coeff_sub]
  have hborder0 : border.coeff m = 0 := by
    dsimp only [border]
    split_ifs with hbd
    · set j := (n - 1) / 3
      have hj_ge : 2333 ≤ j := by dsimp only [j]; omega
      have hF0 : (X * polyFnj n j).coeff m = 0 := by
        unfold polyFnj
        rw [if_neg (by omega : ¬ 3 * j + 2 ≤ n), if_pos hbd]
        rw [← mul_assoc, ← pow_succ', coeff_X_pow_mul', if_neg]
        have : n + 2 < 3 * j ^ 2 := by nlinarith
        omega
      have hE0 : (X ^ n * polyEnj n j).coeff m = 0 := by
        unfold polyEnj
        rw [if_neg (by omega : ¬ 3 * j + 2 ≤ n), if_pos hbd]
        rw [← mul_assoc, ← pow_add, coeff_X_pow_mul', if_neg]
        have : n < n + (3 * j ^ 2 + 3 * j) := by nlinarith
        omega
      rw [coeff_sub, hF0, hE0, sub_self]
    · simp
  rw [hborder0, sub_zero]

lemma head_coeffs_nonneg (n : ℕ) (hn : 7000 < n) :
    ∀ m < n, 0 ≤ (polyD n).coeff m ∧ 0 ≤ (polyE n).coeff m ∧ 0 ≤ (polyF n).coeff m := by
  have hBC := polyB_polyC_head_eq_ps n (by omega)
  have hCeq := polyC_eq_D_add_F n (by omega)
  have hBeq := polyB_eq_D_add_E n
  have hD_eq : ∀ m < n, (polyD n).coeff m = PowerSeries.coeff m (WangMod2.psC n) := fun m hm => by
    have h1 := congrArg (fun p : Polynomial ℤ => p.coeff m) hCeq
    rw [add_mul, one_mul, coeff_add, coeff_add, coeff_X_pow_mul', coeff_X_pow_mul',
      if_neg (by omega : ¬ n ≤ m), if_neg (by omega : ¬ n + 1 ≤ m), add_zero, add_zero] at h1
    rw [← h1]; exact hBC.2.1 m (by omega)
  have hE0 : (polyE n).coeff 0 = 1 := by
    have h1 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hBeq
    rw [coeff_add, mul_add, mul_one, add_mul, coeff_add, coeff_X_mul_zero,
      show X * (X : Polynomial ℤ) ^ n = X ^ (n + 1) by rw [pow_succ'],
      coeff_X_pow_mul', if_neg (by omega : ¬ n + 1 ≤ 0), zero_add, zero_add] at h1
    rw [← h1, hBC.1 0 (by omega)]
    unfold WangMod2.psB
    have hinv0 : ∀ d : ℕ, PowerSeries.coeff 0 (WangMod2.invOneSubPow d) = 1 := fun d => by
      simp [WangMod2.invOneSubPow]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_prod, map_prod]
    simp only [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, hinv0, mul_one, prod_const_one]
  intro m hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hD_eq m hm]; exact WangMod2.psC_coeff_nonneg n m
  · have h1 := congrArg (fun p : Polynomial ℤ => p.coeff m) hBeq
    rw [coeff_add, mul_add, mul_one, add_mul, coeff_add,
      show X * (X : Polynomial ℤ) ^ n = X ^ (n + 1) by rw [pow_succ'],
      coeff_X_pow_mul', if_neg (by omega : ¬ n + 1 ≤ m), add_zero] at h1
    cases m with
    | zero =>
      rw [hE0]; norm_num
    | succ m' =>
      rw [coeff_X_mul] at h1
      have hEm : (polyE n).coeff (m' + 1) = (polyB n).coeff (m' + 1) - (polyD n).coeff m' := by linarith
      rw [hEm, hBC.1 (m' + 1) hm, hD_eq m' (by omega)]
      have h1sub := WangMod2.one_sub_X_mul_psB_coeff_nonneg n (by omega) (m' + 1)
      have hsub := WangMod2.psB_sub_psC_coeff_nonneg n (by omega) m'
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at h1sub
      rw [map_sub] at hsub
      linarith
  · have hBCsub := polyB_sub_polyC_head n hn (m + 1) (by omega)
    rw [coeff_sub, coeff_sub, coeff_X_mul, coeff_X_pow_mul'] at hBCsub
    by_cases hlast : m + 1 = n
    · rw [if_pos (by omega : n ≤ m + 1), show m + 1 - n = 0 by omega, hE0] at hBCsub
      have hFm : (polyF n).coeff m = ((polyB n).coeff n + 1) - (polyC n).coeff n := by
        rw [hlast] at hBCsub; linarith
      rw [hFm, hBC.2.2, hBC.2.1 n (le_refl n)]
      have hsub := WangMod2.psB_sub_psC_coeff_nonneg n (by omega) n
      rwa [map_sub] at hsub
    · rw [if_neg (by omega : ¬ n ≤ m + 1), sub_zero] at hBCsub
      rw [← hBCsub, hBC.1 (m + 1) (by omega), hBC.2.1 (m + 1) (by omega)]
      have hsub := WangMod2.psB_sub_psC_coeff_nonneg n (by omega) (m + 1)
      rwa [map_sub] at hsub

-- === Part 2: Consecutive Polynomial Ratios (1 ≤ j ≤ Nat.log 2 n + 2) ===

lemma polyDnj_Enj_ratios (n : ℕ) (hn : 7000 < n) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ Nat.log 2 n + 2) :
    polyFnj n j = X ^ (3 * j) * polyEnj n j ∧
    polyDnj n j * ((1 - X ^ (3 * n - 3 * j)) * (1 - X ^ (6 * j + 3)) * (1 - X ^ (6 * j))) =
      polyDnj n (j - 1) * (X ^ (6 * j) * (1 - X ^ (n - 3 * j)) * (1 - X ^ (n - 3 * j + 1)) *
        (1 - X ^ (n - 3 * j + 2)) * (1 - X ^ (3 * j - 1)) * (1 - X ^ (3 * j + 1))) ∧
    polyEnj n j * ((1 - X ^ (3 * n - 3 * j)) * (1 - X ^ (6 * j + 3)) * (1 - X ^ (6 * j))) =
      polyEnj n (j - 1) * (X ^ (6 * j) * (1 - X ^ (n - 3 * j)) * (1 - X ^ (n - 3 * j + 1)) *
        (1 - X ^ (n - 3 * j + 2)) * (1 - X ^ (3 * j - 1)) * (1 - X ^ (3 * j - 2))) := by
  have hj_small : 3 * j + 2 ≤ n := by
    have hlog : Nat.log 2 n ≤ n / 100 := by
      have h2L : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hind : ∀ k : ℕ, 12 ≤ k → 100 * k ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ m hm ih => rw [pow_succ]; omega
      have h12 : 12 ≤ Nat.log 2 n := by
        have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
        have h4 : Nat.log 2 4096 = 12 := by decide
        omega
      have := hind (Nat.log 2 n) h12
      omega
    omega
  refine ⟨by unfold polyFnj; rw [if_pos hj_small], ?_, ?_⟩
  · apply poly_eq_of_aeval_eq_Ioo
    intro x hx0 hx1
    have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
      ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
    have hF1 : ∀ m, qfac x 1 m ≠ 0 := fun m => qfac_ne_zero x reg 1 m (by decide)
    have hF3 : ∀ m, qfac x 3 m ≠ 0 := fun m => qfac_ne_zero x reg 3 m (by decide)
    simp only [map_mul, map_sub, map_one, map_pow, aeval_X, polyDnj_aeval x reg]
    unfold valDnj
    rw [if_pos hj_small, if_pos (by omega : 3 * (j - 1) + 2 ≤ n)]
    have e_nj : n - (j - 1) - 1 = (n - j - 1) + 1 := by omega
    have e_n3j : n - 3 * (j - 1) - 1 = (n - 3 * j - 1) + 3 := by omega
    have e_3j : 3 * j + 1 = (3 * (j - 1) + 1) + 3 := by omega
    have e_2j : 2 * j + 1 = (2 * (j - 1) + 1) + 2 := by omega
    have e_j : j = (j - 1) + 1 := by omega
    have hq_nj : qfac x 3 (n - (j - 1) - 1) = qfac x 3 (n - j - 1) * (1 - x ^ (3 * n - 3 * j)) := by
      rw [e_nj, qfac_succ]; congr 3; omega
    have hq_n3j : qfac x 1 (n - 3 * (j - 1) - 1) =
        qfac x 1 (n - 3 * j - 1) * (1 - x ^ (n - 3 * j)) * (1 - x ^ (n - 3 * j + 1)) * (1 - x ^ (n - 3 * j + 2)) := by
      rw [e_n3j, show (n - 3 * j - 1) + 3 = ((n - 3 * j - 1) + 2) + 1 by omega, qfac_succ,
        show (n - 3 * j - 1) + 2 = ((n - 3 * j - 1) + 1) + 1 by omega, qfac_succ, qfac_succ]
      simp only [one_mul]
      rw [show n - 3 * j - 1 + 1 + 1 + 1 = n - 3 * j + 2 by omega,
        show n - 3 * j - 1 + 1 + 1 = n - 3 * j + 1 by omega,
        show n - 3 * j - 1 + 1 = n - 3 * j by omega]
    have hq_3j : qfac x 1 (3 * j + 1) =
        qfac x 1 (3 * (j - 1) + 1) * (1 - x ^ (3 * j - 1)) * (1 - x ^ (3 * j)) * (1 - x ^ (3 * j + 1)) := by
      rw [e_3j, show (3 * (j - 1) + 1) + 3 = ((3 * (j - 1) + 1) + 2) + 1 by omega, qfac_succ,
        show (3 * (j - 1) + 1) + 2 = ((3 * (j - 1) + 1) + 1) + 1 by omega, qfac_succ, qfac_succ]
      simp only [one_mul]
      rw [show 3 * (j - 1) + 1 + 1 + 1 + 1 = 3 * j + 1 by omega,
        show 3 * (j - 1) + 1 + 1 + 1 = 3 * j by omega,
        show 3 * (j - 1) + 1 + 1 = 3 * j - 1 by omega]
    have hq_2j : qfac x 3 (2 * j + 1) =
        qfac x 3 (2 * (j - 1) + 1) * (1 - x ^ (6 * j)) * (1 - x ^ (6 * j + 3)) := by
      rw [e_2j, show (2 * (j - 1) + 1) + 2 = ((2 * (j - 1) + 1) + 1) + 1 by omega, qfac_succ, qfac_succ]
      rw [show 3 * (2 * (j - 1) + 1 + 1) = 6 * j by omega,
        show 3 * (2 * (j - 1) + 1 + 1 + 1) = 6 * j + 3 by omega]
    have hq_j : qfac x 3 j = qfac x 3 (j - 1) * (1 - x ^ (3 * j)) := by
      conv_lhs => rw [e_j]
      rw [qfac_succ]; rw [show 3 * (j - 1 + 1) = 3 * j by omega]
    have hp_exp : x ^ (3 * j ^ 2 + 3 * j) = x ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) * x ^ (6 * j) := by
      rw [← pow_add]; congr 1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    rw [hq_nj, hq_n3j, hq_3j, hq_2j, hq_j, hp_exp]
    have := hF1 (n - 3 * j - 1); have := hF3 (2 * (j - 1) + 1); have := hF3 (j - 1)
    have := reg (n - 3 * j) (by omega); have := reg (n - 3 * j + 1) (by omega); have := reg (n - 3 * j + 2) (by omega)
    have := reg (6 * j) (by omega); have := reg (6 * j + 3) (by omega); have := reg (3 * j) (by omega)
    field_simp
  · apply poly_eq_of_aeval_eq_Ioo
    intro x hx0 hx1
    have reg : ∀ k : ℕ, k ≠ 0 → 1 - x ^ k ≠ 0 := fun k hk =>
      ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hx0) hx1 hk))
    have hF1 : ∀ m, qfac x 1 m ≠ 0 := fun m => qfac_ne_zero x reg 1 m (by decide)
    have hF3 : ∀ m, qfac x 3 m ≠ 0 := fun m => qfac_ne_zero x reg 3 m (by decide)
    simp only [map_mul, map_sub, map_one, map_pow, aeval_X, polyEnj_aeval x reg]
    unfold valEnj
    rw [if_pos hj_small, if_pos (by omega : 3 * (j - 1) + 2 ≤ n)]
    have e_nj : n - (j - 1) - 1 = (n - j - 1) + 1 := by omega
    have e_n3j : n - 3 * (j - 1) - 1 = (n - 3 * j - 1) + 3 := by omega
    have e_3j : 3 * j = 3 * (j - 1) + 3 := by omega
    have e_2j : 2 * j + 1 = (2 * (j - 1) + 1) + 2 := by omega
    have e_j : j = (j - 1) + 1 := by omega
    have hq_nj : qfac x 3 (n - (j - 1) - 1) = qfac x 3 (n - j - 1) * (1 - x ^ (3 * n - 3 * j)) := by
      rw [e_nj, qfac_succ]; congr 3; omega
    have hq_n3j : qfac x 1 (n - 3 * (j - 1) - 1) =
        qfac x 1 (n - 3 * j - 1) * (1 - x ^ (n - 3 * j)) * (1 - x ^ (n - 3 * j + 1)) * (1 - x ^ (n - 3 * j + 2)) := by
      rw [e_n3j, show (n - 3 * j - 1) + 3 = ((n - 3 * j - 1) + 2) + 1 by omega, qfac_succ,
        show (n - 3 * j - 1) + 2 = ((n - 3 * j - 1) + 1) + 1 by omega, qfac_succ, qfac_succ]
      simp only [one_mul]
      rw [show n - 3 * j - 1 + 1 + 1 + 1 = n - 3 * j + 2 by omega,
        show n - 3 * j - 1 + 1 + 1 = n - 3 * j + 1 by omega,
        show n - 3 * j - 1 + 1 = n - 3 * j by omega]
    have hq_3j : qfac x 1 (3 * j) =
        qfac x 1 (3 * (j - 1)) * (1 - x ^ (3 * j - 2)) * (1 - x ^ (3 * j - 1)) * (1 - x ^ (3 * j)) := by
      rw [e_3j, show 3 * (j - 1) + 3 = (3 * (j - 1) + 2) + 1 by omega, qfac_succ,
        show 3 * (j - 1) + 2 = (3 * (j - 1) + 1) + 1 by omega, qfac_succ, qfac_succ]
      simp only [one_mul]
      rw [show 3 * (j - 1) + 1 + 1 + 1 = 3 * j by omega,
        show 3 * (j - 1) + 1 + 1 = 3 * j - 1 by omega,
        show 3 * (j - 1) + 1 = 3 * j - 2 by omega]
    have hq_2j : qfac x 3 (2 * j + 1) =
        qfac x 3 (2 * (j - 1) + 1) * (1 - x ^ (6 * j)) * (1 - x ^ (6 * j + 3)) := by
      rw [e_2j, show (2 * (j - 1) + 1) + 2 = ((2 * (j - 1) + 1) + 1) + 1 by omega, qfac_succ, qfac_succ]
      rw [show 3 * (2 * (j - 1) + 1 + 1) = 6 * j by omega,
        show 3 * (2 * (j - 1) + 1 + 1 + 1) = 6 * j + 3 by omega]
    have hq_j : qfac x 3 j = qfac x 3 (j - 1) * (1 - x ^ (3 * j)) := by
      conv_lhs => rw [e_j]
      rw [qfac_succ]; rw [show 3 * (j - 1 + 1) = 3 * j by omega]
    have hp_exp : x ^ (3 * j ^ 2 + 3 * j) = x ^ (3 * (j - 1) ^ 2 + 3 * (j - 1)) * x ^ (6 * j) := by
      rw [← pow_add]; congr 1
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    rw [hq_nj, hq_n3j, hq_3j, hq_2j, hq_j, hp_exp]
    have := hF1 (n - 3 * j - 1); have := hF3 (2 * (j - 1) + 1); have := hF3 (j - 1)
    have := reg (n - 3 * j) (by omega); have := reg (n - 3 * j + 1) (by omega); have := reg (n - 3 * j + 2) (by omega)
    have := reg (6 * j) (by omega); have := reg (6 * j + 3) (by omega); have := reg (3 * j) (by omega)
    field_simp

-- === Part 3: Section 10 Elementary rpow Helpers ===

private lemma rpow_one_sub_div_le {r a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha : 0 < a) (hab : a ≤ b) :
    (1 - r ^ a) / (1 - r ^ b) ≤ (a / b) * r ^ ((a - b) / 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set t := -Real.log r / 2
  have ht0 : 0 < t := by dsimp only [t]; linarith [Real.log_neg hr0 hr1]
  have hsinh_mono : MonotoneOn (fun x : ℝ => Real.sinh x / x) (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => ((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) (ne_of_gt hx)).continuousAt.continuousWithinAt)
      (fun x hx => by
        have hx0 : 0 < x := by simpa [interior_Ioi] using hx
        exact ((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) (ne_of_gt hx0)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 < x := by simpa [interior_Ioi] using hx
        have hd : HasDerivAt (fun s => Real.sinh s / s) ((Real.cosh x * x - Real.sinh x * 1) / x ^ 2) x :=
          (Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) (ne_of_gt hx0)
        rw [hd.deriv]
        have hnum : 0 ≤ Real.cosh x * x - Real.sinh x * 1 := by
          have hm : MonotoneOn (fun s => s * Real.cosh s - Real.sinh s) (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun s _ => (((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)).continuousAt.continuousWithinAt)
              (fun s _ => (((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)).differentiableAt.differentiableWithinAt)
              (fun s hs => by
                have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
                have hsd : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y) (s * Real.sinh s) s :=
                  (((hasDerivAt_id' s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)).congr_deriv (by ring)
                rw [hsd.deriv]; exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0))
          have h0 : 0 * Real.cosh 0 - Real.sinh 0 ≤ x * Real.cosh x - Real.sinh x :=
            hm (le_refl (0 : ℝ)) (le_of_lt hx0) (le_of_lt hx0)
          rw [zero_mul, Real.sinh_zero, sub_zero] at h0; linarith
        exact div_nonneg hnum (sq_nonneg x))
  have hst := hsinh_mono (mul_pos ha ht0) (mul_pos hb ht0) (mul_le_mul_of_nonneg_right hab (le_of_lt ht0))
  have h1m : ∀ c : ℝ, 1 - r ^ c = 2 * r ^ (c / 2) * Real.sinh (c * t) := fun c => by
    have hrp : ∀ α : ℝ, r ^ α = Real.exp (-2 * (α * t)) := fun α => by
      rw [Real.rpow_def_of_pos hr0]; dsimp only [t]; congr 1; ring
    rw [hrp c, hrp (c / 2), Real.sinh_eq]
    have e1 : Real.exp (-2 * (c / 2 * t)) * Real.exp (c * t) = 1 := by
      rw [← Real.exp_add, show -2 * (c / 2 * t) + c * t = 0 by ring, Real.exp_zero]
    have e2 : Real.exp (-2 * (c / 2 * t)) * Real.exp (-(c * t)) = Real.exp (-2 * (c * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -e1 + e2
  have h1mb : 0 < 1 - r ^ b := sub_pos.mpr (Real.rpow_lt_one (le_of_lt hr0) hr1 hb)
  have hrb : 0 < Real.sinh (b * t) := Real.sinh_pos_iff.mpr (mul_pos hb ht0)
  rw [h1m a, h1m b]
  have hrdiv : r ^ (a / 2) / r ^ (b / 2) = r ^ ((a - b) / 2) := by
    rw [← Real.rpow_sub hr0]; congr 1; ring
  have hsh_rat : Real.sinh (a * t) / Real.sinh (b * t) ≤ a / b := by
    rw [div_le_div_iff₀ hrb hb]
    have h1 := (div_le_div_iff₀ (mul_pos ha ht0) (mul_pos hb ht0)).mp hst
    have h2 : Real.sinh (a * t) * b * t ≤ a * Real.sinh (b * t) * t := by linarith
    exact le_of_mul_le_mul_right h2 ht0
  calc 2 * r ^ (a / 2) * Real.sinh (a * t) / (2 * r ^ (b / 2) * Real.sinh (b * t))
      = (Real.sinh (a * t) / Real.sinh (b * t)) * (r ^ (a / 2) / r ^ (b / 2)) := by
          have : r ^ (b / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr0 _)
          field_simp [ne_of_gt hrb]
    _ = (Real.sinh (a * t) / Real.sinh (b * t)) * r ^ ((a - b) / 2) := by rw [hrdiv]
    _ ≤ (a / b) * r ^ ((a - b) / 2) := mul_le_mul_of_nonneg_right hsh_rat (le_of_lt (Real.rpow_pos_of_pos hr0 _))

private lemma rpow_one_sub_div_le_of_ge {r a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hb : 0 < b) (hba : b ≤ a) :
    (1 - r ^ a) / (1 - r ^ b) ≤ a / b := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  set u := -Real.log r
  have hu0 : 0 < u := by dsimp only [u]; linarith [Real.log_neg hr0 hr1]
  have hm : AntitoneOn (fun t : ℝ => (1 - Real.exp (-u * t)) / t) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t ht => ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp (-u * t)).comp t ((hasDerivAt_id' t).const_mul (-u))) |>.div (hasDerivAt_id' t) (ne_of_gt ht)).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        exact ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp (-u * t)).comp t ((hasDerivAt_id' t).const_mul (-u))) |>.div (hasDerivAt_id' t) (ne_of_gt ht0)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := by simpa [interior_Ioi] using ht
        have hd : HasDerivAt (fun s => (1 - Real.exp (-u * s)) / s)
            (((0 - Real.exp (-u * t) * (-u * 1)) * t - (1 - Real.exp (-u * t)) * 1) / t ^ 2) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp (-u * t)).comp t ((hasDerivAt_id' t).const_mul (-u)))).div (hasDerivAt_id' t) (ne_of_gt ht0)
        rw [hd.deriv]
        have he : (1 + u * t) * Real.exp (-u * t) ≤ 1 := by
          have h1 : 1 + u * t ≤ Real.exp (u * t) := by linarith [Real.add_one_le_exp (u * t)]
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-u * t)))
          rw [← Real.exp_add, show u * t + -u * t = 0 by ring, Real.exp_zero] at h2; exact h2
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t))
  have h1 := hm hb ha hba
  have ea : Real.exp (-u * a) = r ^ a := by rw [Real.rpow_def_of_pos hr0]; dsimp only [u]; congr 1; ring
  have eb : Real.exp (-u * b) = r ^ b := by rw [Real.rpow_def_of_pos hr0]; dsimp only [u]; congr 1; ring
  dsimp only at h1; rw [ea, eb, div_le_div_iff₀ ha hb] at h1
  have h1mb : 0 < 1 - r ^ b := sub_pos.mpr (Real.rpow_lt_one (le_of_lt hr0) hr1 hb)
  rw [div_le_div_iff₀ h1mb hb]; linarith

private lemma rpow_one_add_div_le {r a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 + r ^ a) / (1 + r ^ b) ≤ r ^ ((a - b) / 2) := by
  have h1 : r ^ ((b - a) / 2) ≤ 1 := Real.rpow_le_one (le_of_lt hr0) (le_of_lt hr1) (by linarith)
  have h2 : r ^ ((b + a) / 2) ≤ 1 := Real.rpow_le_one (le_of_lt hr0) (le_of_lt hr1) (by linarith)
  have hprod : 0 ≤ (1 - r ^ ((b - a) / 2)) * (1 - r ^ ((b + a) / 2)) := mul_nonneg (by linarith) (by linarith)
  have hm1 : r ^ ((b - a) / 2) * r ^ a = r ^ ((b + a) / 2) := by rw [← Real.rpow_add hr0]; congr 1; ring
  have hm2 : r ^ ((b - a) / 2) * r ^ ((b + a) / 2) = r ^ b := by rw [← Real.rpow_add hr0]; congr 1; ring
  have hdiff : (1 + r ^ b) - r ^ ((b - a) / 2) * (1 + r ^ a) =
      (1 - r ^ ((b - a) / 2)) * (1 - r ^ ((b + a) / 2)) := by linear_combination -hm1 - hm2
  have hineq : r ^ ((b - a) / 2) * (1 + r ^ a) ≤ 1 + r ^ b := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hinv : r ^ ((b - a) / 2) * r ^ ((a - b) / 2) = 1 := by
    rw [← Real.rpow_add hr0, show (b - a) / 2 + (a - b) / 2 = 0 by ring, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt (Real.rpow_pos_of_pos hr0 ((a - b) / 2)))
  have hL : r ^ ((a - b) / 2) * (r ^ ((b - a) / 2) * (1 + r ^ a)) = 1 + r ^ a := by
    rw [← mul_assoc, mul_comm (r ^ ((a - b) / 2)), hinv, one_mul]
  rw [hL] at hmul; linarith

-- === Part 4: Section 10 Dtilde / Etilde / Ftilde Bounds ===

private def P0R (n : ℕ) (r : ℝ) : ℝ := ∏ k ∈ Ico 2 n, (1 + r ^ k + r ^ (2 * k))

private lemma P0R_pos (n : ℕ) {r : ℝ} (hr0 : 0 < r) : 0 < P0R n r :=
  Finset.prod_pos fun _ _ => by positivity

private lemma Dtilde_zero (n : ℕ) (hn : 2 ≤ n) (r : ℝ) : Dtilde n 0 r = P0R n r := by
  unfold Dtilde P0R
  rw [if_pos (by omega), if_pos (by omega)]
  simp [qBinom3, qBinom]

private def binom3_a (j : ℕ) : ℝ := (Nat.choose (3 * j + 1) j : ℝ) / (27 : ℝ) ^ j

private lemma binom3_a_zero : binom3_a 0 = 1 := by simp [binom3_a]

private lemma binom3_a_pos (j : ℕ) : 0 < binom3_a j := by
  unfold binom3_a
  have h : 0 < Nat.choose (3 * j + 1) j := Nat.choose_pos (by omega)
  positivity

private lemma binom3_a_ratio_exact (m : ℕ) :
    binom3_a (m + 1) =
      ((3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3))) *
        binom3_a m := by
  have hnat : Nat.choose (3 * (m + 1) + 1) (m + 1) * (2 * (m + 1) * (2 * m + 3)) =
      Nat.choose (3 * m + 1) m * (3 * (3 * m + 4) * (3 * m + 2)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 3 * (m + 1) + 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m + 1 by omega)
    rw [show 3 * (m + 1) + 1 - (m + 1) = 2 * m + 3 by omega] at h1
    rw [show 3 * m + 1 - m = 2 * m + 1 by omega] at h2
    have hf1 : (3 * (m + 1) + 1).factorial = (3 * m + 4) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1).factorial := by
      rw [show 3 * (m + 1) + 1 = (3 * m + 3) + 1 by omega, Nat.factorial_succ,
        show 3 * m + 3 = (3 * m + 2) + 1 by omega, Nat.factorial_succ,
        show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.factorial_succ]; ring
    have hf2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have hf3 : (2 * m + 3).factorial = (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; ring
    have hpos : 0 < (2 * m + 2) * (m.factorial * (2 * m + 1).factorial) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hL : Nat.choose (3 * (m + 1) + 1) (m + 1) * (2 * (m + 1) * (2 * m + 3)) *
          ((2 * m + 2) * (m.factorial * (2 * m + 1).factorial)) =
        2 * (Nat.choose (3 * (m + 1) + 1) (m + 1) * (m + 1).factorial * (2 * m + 3).factorial) := by
      rw [hf2, hf3]; ring
    have hR : Nat.choose (3 * m + 1) m * (3 * (3 * m + 4) * (3 * m + 2)) *
          ((2 * m + 2) * (m.factorial * (2 * m + 1).factorial)) =
        (Nat.choose (3 * m + 1) m * m.factorial * (2 * m + 1).factorial) *
          (3 * (3 * m + 4) * (3 * m + 2) * (2 * m + 2)) := by ring
    rw [hL, hR, h1, h2, hf1]; ring
  have hcast : (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) * (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)) =
      (Nat.choose (3 * m + 1) m : ℝ) * (3 * (3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2)) := by
    exact_mod_cast hnat
  unfold binom3_a
  rw [pow_succ]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
  have hp : (27 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [ne_of_gt hm1, ne_of_gt hm2, hp]
  linear_combination 9 * hcast

private lemma binom3_a_step_le_quarter (m : ℕ) : binom3_a (m + 1) ≤ (1 / 4 : ℝ) * binom3_a m := by
  rw [binom3_a_ratio_exact m]
  apply mul_le_mul_of_nonneg_right _ (le_of_lt (binom3_a_pos m))
  rw [div_le_iff₀ (by positivity)]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

private lemma binom3_a_geom (j0 k : ℕ) : binom3_a (j0 + k) ≤ (1 / 4 : ℝ) ^ k * binom3_a j0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show j0 + (m + 1) = (j0 + m) + 1 by omega, pow_succ]
    calc binom3_a ((j0 + m) + 1) ≤ (1 / 4 : ℝ) * binom3_a (j0 + m) := binom3_a_step_le_quarter _
      _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ m * binom3_a j0) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) * binom3_a j0 := by ring

private lemma sum_geom_le_inv (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ k ∈ range N, q ^ k ≤ 1 / (1 - q) := by
  rw [geom_sum_eq (ne_of_lt hq1)]
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  rw [show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
    have : q - 1 = -(1 - q) := by ring
    rw [this, div_neg]; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 N]) (le_of_lt h1mq)

private lemma binom3_a_values_small :
    binom3_a 0 = 1 ∧ binom3_a 1 = 4 / 27 ∧ binom3_a 2 = 7 / 243 ∧
    binom3_a 3 = 40 / 6561 ∧ binom3_a 4 = 715 / 531441 := by
  have h0 : binom3_a 0 = 1 := binom3_a_zero
  have h1 : binom3_a 1 = 4 / 27 := by
    have := binom3_a_ratio_exact 0; rw [h0] at this; norm_num at this; exact this
  have h2 : binom3_a 2 = 7 / 243 := by
    have := binom3_a_ratio_exact 1; rw [h1] at this; norm_num at this; exact this
  have h3 : binom3_a 3 = 40 / 6561 := by
    have := binom3_a_ratio_exact 2; rw [h2] at this; norm_num at this; exact this
  have h4 : binom3_a 4 = 715 / 531441 := by
    have := binom3_a_ratio_exact 3; rw [h3] at this; norm_num at this; exact this
  exact ⟨h0, h1, h2, h3, h4⟩

private lemma binom3_a_13_15_bounds :
    (4 : ℝ) ^ 13 * binom3_a 13 < 1 / 5 ∧ (4 : ℝ) ^ 15 * binom3_a 15 < 19 / 100 := by
  have h4 := binom3_a_values_small.2.2.2.2
  have h5 := binom3_a_ratio_exact 4
  have h6 := binom3_a_ratio_exact 5
  have h7 := binom3_a_ratio_exact 6
  have h8 := binom3_a_ratio_exact 7
  have h9 := binom3_a_ratio_exact 8
  have h10 := binom3_a_ratio_exact 9
  have h11 := binom3_a_ratio_exact 10
  have h12 := binom3_a_ratio_exact 11
  have h13 := binom3_a_ratio_exact 12
  have h14 := binom3_a_ratio_exact 13
  have h15 := binom3_a_ratio_exact 14
  rw [h4] at h5; rw [h5] at h6; rw [h6] at h7; rw [h7] at h8; rw [h8] at h9
  rw [h9] at h10; rw [h10] at h11; rw [h11] at h12; rw [h12] at h13; rw [h13] at h14; rw [h14] at h15
  constructor
  · rw [h13]; norm_num
  · rw [h15]; norm_num

private lemma one_add_cube_le_tri {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    1 + r ^ (3 * k) ≤ 1 + r ^ k + r ^ (2 * k) := by
  have h1 : r ^ (3 * k) = r ^ k * r ^ (2 * k) := by rw [← pow_add]; congr 1; omega
  have h2 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1
  have h3 : 0 ≤ r ^ (2 * k) := pow_nonneg hr0 _
  have h4 : 0 ≤ r ^ k := pow_nonneg hr0 _
  nlinarith

private lemma Dtilde_small_step (n j : ℕ) (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ (n - 2) / 6)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Dtilde n j r ≤
      ((3 * (j : ℝ) + 1) * (3 * (j : ℝ) - 1) / (18 * (j : ℝ) * (2 * (j : ℝ) + 1))) *
        Dtilde n (j - 1) r := by
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 hk))
  have hF3 : ∀ m, qfac r 3 m ≠ 0 := fun m => qfac_ne_zero r reg 3 m (by decide)
  have h3j2_n : 3 * j + 2 ≤ n := by omega
  have h3j_n : 3 * j + 2 ≤ n - 3 * j := by omega
  have h3jm_n : 3 * (j - 1) + 2 ≤ n := by omega
  have hjm_le : j - 1 ≤ (n - 2) / 6 := by omega
  unfold Dtilde
  rw [if_pos h3j2_n, if_pos hj2, if_pos h3jm_n, if_pos hjm_le]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hj1 hj2 h3j2_n h3j_n h3jm_n hjm_le ⊢
  have hpow_j : r ^ (3 * (m + 1) ^ 2 + 3 * (m + 1)) = r ^ (3 * m ^ 2 + 3 * m) * r ^ (6 * (m + 1)) := by
    rw [← pow_add]; congr 1; ring
  -- Split `Ico (3*m+2) (n - 3*m)` into lower 3 + middle + upper 3
  have hP_split :
      (∏ k ∈ Ico (3 * m + 2) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) =
        (∏ k ∈ Ico (3 * m + 2) (3 * m + 5), (1 + r ^ k + r ^ (2 * k))) *
        (∏ k ∈ Ico (3 * (m + 1) + 2) (n - 3 * (m + 1)), (1 + r ^ k + r ^ (2 * k))) *
        (∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) := by
    rw [show 3 * (m + 1) + 2 = 3 * m + 5 by omega]
    rw [prod_Ico_consecutive (fun k => 1 + r ^ k + r ^ (2 * k)) (by omega : 3 * m + 2 ≤ 3 * m + 5) (by omega),
      prod_Ico_consecutive (fun k => 1 + r ^ k + r ^ (2 * k)) (by omega : 3 * m + 2 ≤ n - 3 * (m + 1)) (by omega)]
  -- Compare upper products uniformly for `m = 0` and `1 ≤ m`!
  have hQU_le :
      (∏ k ∈ Ico (n - 3 * (m + 1)) (n - (m + 1)), (1 + r ^ (3 * k))) ≤
        (∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) *
        (∏ k ∈ Ico (n - 3 * m) (n - m), (1 + r ^ (3 * k))) := by
    by_cases hm0 : m = 0
    · subst hm0
      simp only [mul_zero, Nat.sub_zero, Ico_self, prod_empty, mul_one, zero_add]
      have hsplit : (∏ k ∈ Ico (n - 3) ((n - 1) + 1), (1 + r ^ k + r ^ (2 * k))) =
          (∏ k ∈ Ico (n - 3) (n - 1), (1 + r ^ k + r ^ (2 * k))) * (1 + r ^ (n - 1) + r ^ (2 * (n - 1))) :=
        prod_Ico_succ_top (by omega) (fun k => 1 + r ^ k + r ^ (2 * k))
      rw [show (n - 1) + 1 = n by omega] at hsplit
      rw [hsplit]
      have h1 : (∏ k ∈ Ico (n - 3) (n - 1), (1 + r ^ (3 * k))) ≤
          (∏ k ∈ Ico (n - 3) (n - 1), (1 + r ^ k + r ^ (2 * k))) :=
        prod_le_prod (fun _ _ => by positivity) (fun k _ => one_add_cube_le_tri (le_of_lt hr0) (le_of_lt hr1) k)
      have hge1 : (1 : ℝ) ≤ 1 + r ^ (n - 1) + r ^ (2 * (n - 1)) := by
        linarith [pow_nonneg (le_of_lt hr0) (n - 1), pow_nonneg (le_of_lt hr0) (2 * (n - 1))]
      calc (∏ k ∈ Ico (n - 3) (n - 1), (1 + r ^ (3 * k)))
          ≤ (∏ k ∈ Ico (n - 3) (n - 1), (1 + r ^ k + r ^ (2 * k))) := h1
        _ = (∏ k ∈ Ico (n - 3) (n - 1), (1 + r ^ k + r ^ (2 * k))) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hge1 (prod_nonneg fun _ _ => by positivity)
    · have hQ_cur : (∏ k ∈ Ico (n - 3 * (m + 1)) (n - (m + 1)), (1 + r ^ (3 * k))) =
          (∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ (3 * k))) *
          (∏ k ∈ Ico (n - 3 * m) (n - (m + 1)), (1 + r ^ (3 * k))) :=
        (prod_Ico_consecutive (fun k => 1 + r ^ (3 * k)) (by omega) (by omega)).symm
      have hQ_prev : (∏ k ∈ Ico (n - 3 * m) (n - m), (1 + r ^ (3 * k))) =
          (∏ k ∈ Ico (n - 3 * m) (n - (m + 1)), (1 + r ^ (3 * k))) * (1 + r ^ (3 * (n - (m + 1)))) := by
        have h := prod_Ico_succ_top (f := fun k => 1 + r ^ (3 * k)) (show n - 3 * m ≤ n - (m + 1) by omega)
        rwa [show n - (m + 1) + 1 = n - m by omega] at h
      have hU_le : (∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ (3 * k))) ≤
          (∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) :=
        prod_le_prod (fun _ _ => by positivity) (fun k _ => one_add_cube_le_tri (le_of_lt hr0) (le_of_lt hr1) k)
      have h1r_ge1 : (1 : ℝ) ≤ 1 + r ^ (3 * (n - (m + 1))) := by
        linarith [pow_nonneg (le_of_lt hr0) (3 * (n - (m + 1)))]
      rw [hQ_cur, hQ_prev, ← mul_assoc]
      calc (∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ (3 * k))) *
              (∏ k ∈ Ico (n - 3 * m) (n - (m + 1)), (1 + r ^ (3 * k)))
          ≤ (∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) *
              (∏ k ∈ Ico (n - 3 * m) (n - (m + 1)), (1 + r ^ (3 * k))) :=
            mul_le_mul_of_nonneg_right hU_le (prod_nonneg fun _ _ => by positivity)
        _ = (∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) *
              (∏ k ∈ Ico (n - 3 * m) (n - (m + 1)), (1 + r ^ (3 * k))) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1r_ge1
              (mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun _ _ => by positivity))
  -- Expand lower 3 trinomials via `(1 - r^(3*k)) / (1 - r^k)`
  have htri_eq : ∀ k : ℕ, k ≠ 0 → 1 + r ^ k + r ^ (2 * k) = (1 - r ^ (3 * k)) / (1 - r ^ k) := fun k hk => by
    rw [eq_div_iff (reg k hk)]
    have p2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    have p3 : r ^ (3 * k) = (r ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [p2, p3]; ring
  have hL3 :
      (∏ k ∈ Ico (3 * m + 2) (3 * m + 5), (1 + r ^ k + r ^ (2 * k))) =
        ((1 - r ^ (9 * m + 6)) / (1 - r ^ (3 * m + 2))) *
        ((1 - r ^ (9 * m + 9)) / (1 - r ^ (3 * m + 3))) *
        ((1 - r ^ (9 * m + 12)) / (1 - r ^ (3 * m + 4))) := by
    rw [show 3 * m + 5 = (3 * m + 4) + 1 by omega, prod_Ico_succ_top (by omega),
      show 3 * m + 4 = (3 * m + 3) + 1 by omega, prod_Ico_succ_top (by omega),
      show 3 * m + 3 = (3 * m + 2) + 1 by omega, prod_Ico_succ_top (by omega),
      Ico_self, prod_empty, one_mul,
      htri_eq (3 * m + 2) (by omega), htri_eq (3 * m + 3) (by omega), htri_eq (3 * m + 4) (by omega),
      show 3 * (3 * m + 2) = 9 * m + 6 by omega,
      show 3 * (3 * m + 3) = 9 * m + 9 by omega,
      show 3 * (3 * m + 4) = 9 * m + 12 by omega]
  -- Exact ratio of `qBinom3`
  have hqB_ratio :
      aeval r (qBinom3 (3 * (m + 1) + 1) (m + 1)) =
        aeval r (qBinom3 (3 * m + 1) m) *
          (((1 - r ^ (9 * m + 6)) * (1 - r ^ (9 * m + 9)) * (1 - r ^ (9 * m + 12))) /
            ((1 - r ^ (3 * m + 3)) * (1 - r ^ (6 * m + 6)) * (1 - r ^ (6 * m + 9)))) := by
    rw [qBinom3_aeval r reg (3 * (m + 1) + 1) (m + 1) (by omega),
      qBinom3_aeval r reg (3 * m + 1) m (by omega),
      show 3 * (m + 1) + 1 - (m + 1) = 2 * m + 3 by omega,
      show 3 * m + 1 - m = 2 * m + 1 by omega]
    have hq1 : qfac r 3 (3 * (m + 1) + 1) =
        qfac r 3 (3 * m + 1) * (1 - r ^ (9 * m + 6)) * (1 - r ^ (9 * m + 9)) * (1 - r ^ (9 * m + 12)) := by
      rw [show 3 * (m + 1) + 1 = (3 * m + 3) + 1 by omega, qfac_succ,
        show 3 * m + 3 = (3 * m + 2) + 1 by omega, qfac_succ,
        show 3 * m + 2 = (3 * m + 1) + 1 by omega, qfac_succ,
        show 3 * (3 * m + 1 + 1) = 9 * m + 6 by omega,
        show 3 * (3 * m + 1 + 1 + 1) = 9 * m + 9 by omega,
        show 3 * (3 * m + 1 + 1 + 1 + 1) = 9 * m + 12 by omega]
    have hq2 : qfac r 3 (m + 1) = qfac r 3 m * (1 - r ^ (3 * m + 3)) := by
      rw [qfac_succ, show 3 * (m + 1) = 3 * m + 3 by omega]
    have hq3 : qfac r 3 (2 * m + 3) = qfac r 3 (2 * m + 1) * (1 - r ^ (6 * m + 6)) * (1 - r ^ (6 * m + 9)) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, qfac_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, qfac_succ,
        show 3 * (2 * m + 1 + 1) = 6 * m + 6 by omega,
        show 3 * (2 * m + 1 + 1 + 1) = 6 * m + 9 by omega]
    rw [hq1, hq2, hq3]
    have := hF3 m; have := hF3 (2 * m + 1)
    have := reg (3 * m + 3) (by omega); have := reg (6 * m + 6) (by omega); have := reg (6 * m + 9) (by omega)
    field_simp
  -- Bound the surviving ratio `r^(6*(m+1)) * ((1 - r^(3m+2)) / (1 - r^(6m+6))) * ((1 - r^(3m+4)) / (1 - r^(6m+9)))`
  have hrat_bound :
      r ^ (6 * (m + 1)) * ((1 - r ^ (3 * m + 2)) / (1 - r ^ (6 * m + 6))) *
          ((1 - r ^ (3 * m + 4)) / (1 - r ^ (6 * m + 9))) ≤
        (3 * ((m + 1 : ℕ) : ℝ) + 1) * (3 * ((m + 1 : ℕ) : ℝ) - 1) /
          (18 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
    have b1 := rpow_one_sub_div_le (r := r) (a := (3 * m + 2 : ℕ)) (b := (6 * m + 6 : ℕ)) hr0 hr1 (by positivity)
      (by exact_mod_cast (show 3 * m + 2 ≤ 6 * m + 6 by omega))
    have b2 := rpow_one_sub_div_le (r := r) (a := (3 * m + 4 : ℕ)) (b := (6 * m + 9 : ℕ)) hr0 hr1 (by positivity)
      (by exact_mod_cast (show 3 * m + 4 ≤ 6 * m + 9 by omega))
    simp only [Real.rpow_natCast] at b1 b2
    have hmul := mul_le_mul b1 b2
      (div_nonneg (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)))
        (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1))))
      (mul_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hr0 _)))
    have hmul2 := mul_le_mul_of_nonneg_left hmul (pow_nonneg (le_of_lt hr0) (6 * (m + 1)))
    have hrexp : r ^ (6 * (m + 1)) * (r ^ (((3 * m + 2 : ℕ) - (6 * m + 6 : ℕ) : ℝ) / 2) *
          r ^ (((3 * m + 4 : ℕ) - (6 * m + 9 : ℕ) : ℝ) / 2)) ≤ 1 := by
      rw [← Real.rpow_natCast r (6 * (m + 1)), ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      apply Real.rpow_le_one (le_of_lt hr0) (le_of_lt hr1)
      push_cast; linarith
    have hcoef : ((3 * m + 2 : ℕ) : ℝ) / ((6 * m + 6 : ℕ) : ℝ) *
          (((3 * m + 4 : ℕ) : ℝ) / ((6 * m + 9 : ℕ) : ℝ)) =
        (3 * ((m + 1 : ℕ) : ℝ) + 1) * (3 * ((m + 1 : ℕ) : ℝ) - 1) /
          (18 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
      field_simp [ne_of_gt h1, ne_of_gt h2]; ring
    calc r ^ (6 * (m + 1)) * ((1 - r ^ (3 * m + 2)) / (1 - r ^ (6 * m + 6))) *
            ((1 - r ^ (3 * m + 4)) / (1 - r ^ (6 * m + 9)))
        = r ^ (6 * (m + 1)) * (((1 - r ^ (3 * m + 2)) / (1 - r ^ (6 * m + 6))) *
            ((1 - r ^ (3 * m + 4)) / (1 - r ^ (6 * m + 9)))) := by ring
      _ ≤ r ^ (6 * (m + 1)) * ((((3 * m + 2 : ℕ) : ℝ) / ((6 * m + 6 : ℕ) : ℝ) *
            r ^ (((3 * m + 2 : ℕ) - (6 * m + 6 : ℕ) : ℝ) / 2)) *
            (((3 * m + 4 : ℕ) : ℝ) / ((6 * m + 9 : ℕ) : ℝ) *
            r ^ (((3 * m + 4 : ℕ) - (6 * m + 9 : ℕ) : ℝ) / 2))) := hmul2
      _ = (((3 * m + 2 : ℕ) : ℝ) / ((6 * m + 6 : ℕ) : ℝ) *
            (((3 * m + 4 : ℕ) : ℝ) / ((6 * m + 9 : ℕ) : ℝ))) *
          (r ^ (6 * (m + 1)) * (r ^ (((3 * m + 2 : ℕ) - (6 * m + 6 : ℕ) : ℝ) / 2) *
            r ^ (((3 * m + 4 : ℕ) - (6 * m + 9 : ℕ) : ℝ) / 2))) := by ring
      _ ≤ (((3 * m + 2 : ℕ) : ℝ) / ((6 * m + 6 : ℕ) : ℝ) *
            (((3 * m + 4 : ℕ) : ℝ) / ((6 * m + 9 : ℕ) : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hrexp (by positivity)
      _ = _ := by rw [mul_one, hcoef]
  -- Combine all factors!
  have hqb_nn : 0 ≤ aeval r (qBinom3 (3 * m + 1) m) :=
    aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) (le_of_lt hr0)
  have hPmid_nn : 0 ≤ ∏ k ∈ Ico (3 * (m + 1) + 2) (n - 3 * (m + 1)), (1 + r ^ k + r ^ (2 * k)) :=
    prod_nonneg fun _ _ => by positivity
  have hQmid_nn : 0 ≤ ∏ k ∈ Ico (n - 3 * m) (n - (m + 1)), (1 + r ^ (3 * k)) :=
    prod_nonneg fun _ _ => by positivity
  have hU_nn : 0 ≤ ∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ k + r ^ (2 * k)) :=
    prod_nonneg fun _ _ => by positivity
  have hL3_pos : 0 < ∏ k ∈ Ico (3 * m + 2) (3 * m + 5), (1 + r ^ k + r ^ (2 * k)) :=
    prod_pos fun _ _ => by positivity
  have hcancel :
      (((1 - r ^ (9 * m + 6)) * (1 - r ^ (9 * m + 9)) * (1 - r ^ (9 * m + 12))) /
          ((1 - r ^ (3 * m + 3)) * (1 - r ^ (6 * m + 6)) * (1 - r ^ (6 * m + 9)))) =
        (∏ k ∈ Ico (3 * m + 2) (3 * m + 5), (1 + r ^ k + r ^ (2 * k))) *
          (((1 - r ^ (3 * m + 2)) / (1 - r ^ (6 * m + 6))) *
            ((1 - r ^ (3 * m + 4)) / (1 - r ^ (6 * m + 9)))) := by
    rw [hL3]
    have := reg (3 * m + 2) (by omega); have := reg (3 * m + 3) (by omega); have := reg (3 * m + 4) (by omega)
    have := reg (6 * m + 6) (by omega); have := reg (6 * m + 9) (by omega)
    field_simp
  set B_prev := r ^ (3 * m ^ 2 + 3 * m) *
      (∏ k ∈ Ico (3 * m + 2) (3 * m + 5), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ Ico (3 * (m + 1) + 2) (n - 3 * (m + 1)), (1 + r ^ k + r ^ (2 * k))) *
      aeval r (qBinom3 (3 * m + 1) m)
  have hB_nn : 0 ≤ B_prev := by dsimp only [B_prev]; positivity
  have hLHS_eq :
      r ^ (3 * (m + 1) ^ 2 + 3 * (m + 1)) *
        (∏ k ∈ Ico (3 * (m + 1) + 2) (n - 3 * (m + 1)), (1 + r ^ k + r ^ (2 * k))) *
        aeval r (qBinom3 (3 * (m + 1) + 1) (m + 1)) *
        (∏ k ∈ Ico (n - 3 * (m + 1)) (n - (m + 1)), (1 + r ^ (3 * k))) =
      (r ^ (6 * (m + 1)) * ((1 - r ^ (3 * m + 2)) / (1 - r ^ (6 * m + 6))) *
        ((1 - r ^ (3 * m + 4)) / (1 - r ^ (6 * m + 9)))) *
      (B_prev * (∏ k ∈ Ico (n - 3 * (m + 1)) (n - (m + 1)), (1 + r ^ (3 * k)))) := by
    rw [hpow_j, hqB_ratio, hcancel]; dsimp only [B_prev]; ring
  have hRHS_eq :
      r ^ (3 * m ^ 2 + 3 * m) *
        (∏ k ∈ Ico (3 * m + 2) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) *
        aeval r (qBinom3 (3 * m + 1) m) *
        (∏ k ∈ Ico (n - 3 * m) (n - m), (1 + r ^ (3 * k))) =
      B_prev * ((∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) *
        (∏ k ∈ Ico (n - 3 * m) (n - m), (1 + r ^ (3 * k)))) := by
    rw [hP_split]; dsimp only [B_prev]; ring
  rw [hLHS_eq, hRHS_eq]
  have hstep1 : B_prev * (∏ k ∈ Ico (n - 3 * (m + 1)) (n - (m + 1)), (1 + r ^ (3 * k))) ≤
      B_prev * ((∏ k ∈ Ico (n - 3 * (m + 1)) (n - 3 * m), (1 + r ^ k + r ^ (2 * k))) *
        (∏ k ∈ Ico (n - 3 * m) (n - m), (1 + r ^ (3 * k)))) :=
    mul_le_mul_of_nonneg_left hQU_le hB_nn
  have hB2_nn : 0 ≤ B_prev * (∏ k ∈ Ico (n - 3 * (m + 1)) (n - (m + 1)), (1 + r ^ (3 * k))) :=
    mul_nonneg hB_nn (prod_nonneg fun _ _ => by positivity)
  have hC_nn : 0 ≤ (3 * ((m + 1 : ℕ) : ℝ) + 1) * (3 * ((m + 1 : ℕ) : ℝ) - 1) /
      (18 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  exact mul_le_mul hrat_bound hstep1 hB2_nn hC_nn

private lemma continuous_aeval_real (p : Polynomial ℤ) : Continuous (fun t : ℝ => aeval t p) := by
  have h : (fun t : ℝ => aeval t p) = fun t => ∑ i ∈ range (p.natDegree + 1), (p.coeff i : ℝ) * t ^ i := by
    ext t; rw [aeval_eq_sum_range]; exact sum_congr rfl fun i _ => by rw [zsmul_eq_mul]
  rw [h]; exact continuous_finsetSum _ fun _ _ => by fun_prop

private lemma continuous_P0R (n : ℕ) : Continuous (P0R n) := by
  unfold P0R; exact continuous_finsetProd _ fun _ _ => by fun_prop

private lemma continuous_Dtilde (n j : ℕ) : Continuous (Dtilde n j) := by
  unfold Dtilde
  split_ifs
  · exact (((continuous_pow _).mul (continuous_finsetProd _ fun _ _ => by fun_prop)).mul
      (continuous_aeval_real _)).mul (continuous_finsetProd _ fun _ _ => by fun_prop)
  · exact (((continuous_pow _).mul (continuous_aeval_real _)).mul
      (continuous_finsetProd _ fun _ _ => by fun_prop)).mul (continuous_finsetProd _ fun _ _ => by fun_prop)
  · exact continuous_const

private lemma continuous_Etilde (n j : ℕ) : Continuous (Etilde n j) := by
  unfold Etilde
  split_ifs
  · exact ((((continuous_pow _).mul (continuous_finsetProd _ fun _ _ => by fun_prop)).mul
      (continuous_aeval_real _)).mul (continuous_finsetSum _ fun _ _ => by fun_prop)).mul
      (continuous_finsetProd _ fun _ _ => by fun_prop)
  · exact (continuous_const.mul (continuous_finsetSum _ fun _ _ => by fun_prop)).mul (continuous_Dtilde n j)
  · exact ((((continuous_pow _).mul (continuous_aeval_real _)).mul (by fun_prop)).mul
      (continuous_finsetProd _ fun _ _ => by fun_prop)).mul (continuous_finsetProd _ fun _ _ => by fun_prop)
  · exact (continuous_pow _).mul (continuous_finsetProd _ fun _ _ => by fun_prop)
  · exact continuous_const

private lemma Dtilde_small_le_open (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ (n - 2) / 6)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Dtilde n j r ≤ binom3_a j * P0R n r := by
  induction j with
  | zero => rw [Dtilde_zero n hn r, binom3_a_zero, one_mul]
  | succ m ih =>
    have hstep := Dtilde_small_step n (m + 1) hn (by omega) hj hr0 hr1
    have hrat := binom3_a_ratio_exact m
    have hcoef_eq :
        (3 * ((m + 1 : ℕ) : ℝ) + 1) * (3 * ((m + 1 : ℕ) : ℝ) - 1) /
          (18 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) =
        (3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by
      push_cast; ring
    have hcoef_nn : 0 ≤ (3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by
      positivity
    simp only [Nat.add_sub_cancel] at hstep
    rw [hcoef_eq] at hstep
    calc Dtilde n (m + 1) r
        ≤ ((3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3))) * Dtilde n m r := hstep
      _ ≤ ((3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3))) *
            (binom3_a m * P0R n r) := mul_le_mul_of_nonneg_left (ih (by omega)) hcoef_nn
      _ = (((3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3))) * binom3_a m) *
            P0R n r := by ring
      _ = binom3_a (m + 1) * P0R n r := by rw [← hrat]

private lemma le_at_one_of_Ioo {a : ℝ} (ha : a < 1) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ t, a < t → t < 1 → f t ≤ g t) :
    f 1 ≤ g 1 := by
  set l : Filter ℝ := nhdsWithin 1 (Set.Ioo a 1)
  have hl : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (ne_of_lt ha)]; exact Set.right_mem_Icc.mpr (le_of_lt ha))
  have hev : ∀ᶠ t in l, f t ≤ g t :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => h t ht.1 ht.2
  exact le_of_tendsto_of_tendsto
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev

private lemma Dtilde_small_le (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ (n - 2) / 6)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Dtilde n j r ≤ binom3_a j * P0R n r := by
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · exact Dtilde_small_le_open n j hn hj hr0 hlt
  · exact le_at_one_of_Ioo (a := 0) (by norm_num) (continuous_Dtilde n j)
      (continuous_const.mul (continuous_P0R n))
      (fun t ht0 ht1 => Dtilde_small_le_open n j hn hj ht0 ht1)

private def T_fac (n j0 : ℕ) (r : ℝ) (q : ℂ) : ℝ :=
  ∏ k ∈ Ico (3 * j0 + 2) (n - 3 * j0), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))

private lemma T_fac_nonneg (n j0 : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (q : ℂ) : 0 ≤ T_fac n j0 r q :=
  prod_nonneg fun _ _ => div_nonneg (norm_nonneg _) (by positivity)

private lemma prod_norm_tri_le_T (n j j0 : ℕ) (hjj0 : j ≤ j0) (_hj0 : j0 ≤ (n - 2) / 6)
    {r : ℝ} (hr0 : 0 < r) {q : ℂ} (hq : ‖q‖ = r) :
    ∏ k ∈ Ico (3 * j + 2) (n - 3 * j), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ ≤
      (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) * T_fac n j0 r q := by
  have hsub : Ico (3 * j0 + 2) (n - 3 * j0) ⊆ Ico (3 * j + 2) (n - 3 * j) := by
    intro k hk; rw [mem_Ico] at hk ⊢; omega
  have hsplit1 := (prod_sdiff hsub (f := fun k => ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖)).symm
  have hsplit2 := (prod_sdiff hsub (f := fun k => 1 + r ^ k + r ^ (2 * k))).symm
  have hsdiff_le :
      ∏ k ∈ Ico (3 * j + 2) (n - 3 * j) \ Ico (3 * j0 + 2) (n - 3 * j0), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ ≤
        ∏ k ∈ Ico (3 * j + 2) (n - 3 * j) \ Ico (3 * j0 + 2) (n - 3 * j0), (1 + r ^ k + r ^ (2 * k)) :=
    prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => by rw [← hq]; exact norm_one_add_add_le q k)
  have hT_mul :
      (∏ k ∈ Ico (3 * j0 + 2) (n - 3 * j0), (1 + r ^ k + r ^ (2 * k))) * T_fac n j0 r q =
        ∏ k ∈ Ico (3 * j0 + 2) (n - 3 * j0), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ := by
    unfold T_fac
    rw [← prod_mul_distrib]
    apply prod_congr rfl; intro k _
    have hpos : (0 : ℝ) < 1 + r ^ k + r ^ (2 * k) := by positivity
    exact mul_div_cancel₀ _ (ne_of_gt hpos)
  rw [hsplit1, hsplit2, mul_assoc, hT_mul]
  exact mul_le_mul_of_nonneg_right hsdiff_le (prod_nonneg fun _ _ => norm_nonneg _)

private lemma norm_aeval_polyDnj_le_T (n j j0 : ℕ) (hjj0 : j ≤ j0) (hj0 : j0 ≤ (n - 2) / 6)
    (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) {q : ℂ} (hq : ‖q‖ = r) :
    ‖aeval q (polyDnj n j)‖ ≤ Dtilde n j r * T_fac n j0 r q := by
  have h1 : 3 * j + 2 ≤ n := by omega
  have h2 : j ≤ (n - 2) / 6 := by omega
  unfold polyDnj Dtilde
  rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]
  simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, aeval_X, norm_mul, norm_pow, norm_prod, hq]
  have hqb : 0 ≤ aeval r (qBinom3 (3 * j + 1) j) :=
    aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) (le_of_lt hr0)
  have htri := prod_norm_tri_le_T n j j0 hjj0 hj0 hr0 hq
  have h1' : ‖aeval q (qBinom3 (3 * j + 1) j)‖ ≤ aeval r (qBinom3 (3 * j + 1) j) := by
    rw [← hq]; exact norm_aeval_poly_le_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) q
  have h2' : ∏ k ∈ Ico (n - 3 * j) (n - j), ‖(1 : ℂ) - q ^ (3 * k)‖ ≤
      ∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)) :=
    prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => by rw [← hq]; exact norm_one_sub_pow_le q (3 * k))
  have hstep :
      r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
        ‖aeval q (qBinom3 (3 * j + 1) j)‖ *
        (∏ k ∈ Ico (n - 3 * j) (n - j), ‖(1 : ℂ) - q ^ (3 * k)‖) ≤
      r ^ (3 * j ^ 2 + 3 * j) *
        ((∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) * T_fac n j0 r q) *
        aeval r (qBinom3 (3 * j + 1) j) *
        (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k))) := by
    have hTnn := T_fac_nonneg n j0 (le_of_lt hr0) q
    have hPnn : 0 ≤ ∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k)) :=
      prod_nonneg fun _ _ => by positivity
    gcongr
  linarith

private lemma norm_aeval_polyEnj_le_T (n j j0 : ℕ) (hjj0 : j ≤ j0) (hj0 : j0 ≤ (n - 2) / 6)
    (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {q : ℂ} (hq : ‖q‖ = r) :
    ‖aeval q (polyEnj n j)‖ ≤ Etilde n j r * T_fac n j0 r q := by
  have h1 : 3 * j + 2 ≤ n := by omega
  have h2 : j ≤ (n - 2) / 6 := by omega
  have hTnn := T_fac_nonneg n j0 (le_of_lt hr0) q
  have htri := prod_norm_tri_le_T n j j0 hjj0 hj0 hr0 hq
  have hqtri : ‖aeval q (qTri j)‖ ≤ ∑ m ∈ range (6 * j + 1), r ^ m := by
    rw [← hq]; exact norm_aeval_qTri_le j q
  have h2' : ∏ k ∈ Ico (n - 3 * j) (n - j), ‖(1 : ℂ) - q ^ (3 * k)‖ ≤
      ∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)) :=
    prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => by rw [← hq]; exact norm_one_sub_pow_le q (3 * k))
  unfold polyEnj Etilde
  rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]
  split_ifs with h3
  · simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, aeval_X, norm_mul, norm_pow, norm_prod, hq]
    have hfc : 0 ≤ aeval r (qFussCat3 j) :=
      aeval_nonneg_of_coeff_nonneg _ (qFussCat3_coeff_nonneg_of_le_three j h3) (le_of_lt hr0)
    have h1' : ‖aeval q (qFussCat3 j)‖ ≤ aeval r (qFussCat3 j) := by
      rw [← hq]; exact norm_aeval_poly_le_of_coeff_nonneg _ (qFussCat3_coeff_nonneg_of_le_three j h3) q
    have htr_nn : 0 ≤ ∑ m ∈ range (6 * j + 1), r ^ m := sum_nonneg fun _ _ => pow_nonneg (le_of_lt hr0) _
    have hstep :
        r ^ (3 * j ^ 2 + 3 * j) *
          (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ‖aeval q (qFussCat3 j)‖ * ‖aeval q (qTri j)‖ *
          (∏ k ∈ Ico (n - 3 * j) (n - j), ‖(1 : ℂ) - q ^ (3 * k)‖) ≤
        r ^ (3 * j ^ 2 + 3 * j) *
          ((∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) * T_fac n j0 r q) *
          aeval r (qFussCat3 j) * (∑ m ∈ range (6 * j + 1), r ^ m) *
          (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k))) := by
      gcongr
    linarith
  · simp only [Dtilde, if_pos h1, if_pos h2, map_mul, map_pow, map_prod, map_add, map_sub, map_one,
      aeval_X, norm_mul, norm_pow, norm_prod, hq]
    have hfc : ‖aeval q (qFussCat3 j)‖ ≤ 2 * aeval r (qBinom3 (3 * j + 1) j) := by
      rw [← hq]; exact norm_aeval_qFussCat3_le_two_qBinom3 j (by omega) q (by rw [hq]; exact hr1)
    have hqb : 0 ≤ aeval r (qBinom3 (3 * j + 1) j) :=
      aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) (le_of_lt hr0)
    have htr_nn : 0 ≤ ∑ m ∈ range (6 * j + 1), r ^ m := sum_nonneg fun _ _ => pow_nonneg (le_of_lt hr0) _
    have hstep :
        r ^ (3 * j ^ 2 + 3 * j) *
          (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖) *
          ‖aeval q (qFussCat3 j)‖ * ‖aeval q (qTri j)‖ *
          (∏ k ∈ Ico (n - 3 * j) (n - j), ‖(1 : ℂ) - q ^ (3 * k)‖) ≤
        r ^ (3 * j ^ 2 + 3 * j) *
          ((∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) * T_fac n j0 r q) *
          (2 * aeval r (qBinom3 (3 * j + 1) j)) * (∑ m ∈ range (6 * j + 1), r ^ m) *
          (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k))) := by
      gcongr
    linarith

private lemma sum_Ico_shift (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Ico a b, f k = ∑ k ∈ range (b - a), f (a + k) := by
  apply sum_nbij (fun k => k - a)
  · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
  · intro k1 hk1 k2 hk2 h; simp only [mem_coe, mem_Ico] at hk1 hk2; dsimp only at h; omega
  · intro m hm; simp only [mem_coe, mem_range] at hm
    exact ⟨a + m, mem_coe.mpr (mem_Ico.mpr (by omega)), by dsimp only; omega⟩
  · intro k hk; rw [mem_Ico] at hk; congr 1; omega

private lemma sum_smallJ_Dtilde_le (n j0 : ℕ) (hn : 2 ≤ n) (hj0 : j0 ≤ (n - 2) / 6)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∑ j ∈ Ico 0 (j0 + 1), Dtilde n j r ≤ (1185 / 1000 : ℝ) * P0R n r := by
  have h1 : ∑ j ∈ Ico 0 (j0 + 1), Dtilde n j r ≤ (∑ j ∈ range (j0 + 1), binom3_a j) * P0R n r := by
    rw [sum_mul, show Ico 0 (j0 + 1) = range (j0 + 1) by ext k; simp]
    exact sum_le_sum fun j hj => Dtilde_small_le n j hn (by rw [mem_range] at hj; omega) hr0 hr1
  have hsum_a : ∑ j ∈ range (j0 + 1), binom3_a j ≤ 1185 / 1000 := by
    set M := max (j0 + 1) 5
    have hsub : ∑ j ∈ range (j0 + 1), binom3_a j ≤ ∑ j ∈ range M, binom3_a j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun j _ _ => le_of_lt (binom3_a_pos j)
    have hsplit : ∑ j ∈ range M, binom3_a j =
        (∑ j ∈ range 5, binom3_a j) + ∑ k ∈ range (M - 5), binom3_a (5 + k) := by
      rw [show range M = Ico 0 M by ext k; simp, show range 5 = Ico 0 5 by ext k; simp,
        ← sum_Ico_shift binom3_a 5 M (le_max_right _ _),
        sum_Ico_consecutive binom3_a (by omega : 0 ≤ 5) (le_max_right _ _)]
    have htail : ∑ k ∈ range (M - 5), binom3_a (5 + k) ≤ (1 / 3 : ℝ) * binom3_a 4 := by
      have ha : ∀ k ∈ range (M - 5), binom3_a (5 + k) ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * binom3_a 4) := fun k _ => by
        rw [show 5 + k = 4 + (k + 1) by omega]
        have h := binom3_a_geom 4 (k + 1)
        rw [pow_succ] at h; linarith
      calc ∑ k ∈ range (M - 5), binom3_a (5 + k)
          ≤ ∑ k ∈ range (M - 5), (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * binom3_a 4) := sum_le_sum ha
        _ = ((1 / 4 : ℝ) * ∑ k ∈ range (M - 5), (1 / 4 : ℝ) ^ k) * binom3_a 4 := by
            rw [mul_sum, sum_mul]; apply sum_congr rfl; intro k _; ring
        _ ≤ ((1 / 4 : ℝ) * (1 / (1 - 1 / 4))) * binom3_a 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_geom_le_inv _ (by norm_num) (by norm_num)) (by norm_num))
              (le_of_lt (binom3_a_pos 4))
        _ = (1 / 3 : ℝ) * binom3_a 4 := by ring
    have hv := binom3_a_values_small
    have h5 : ∑ j ∈ range 5, binom3_a j =
        binom3_a 0 + binom3_a 1 + binom3_a 2 + binom3_a 3 + binom3_a 4 := by
      simp only [sum_range_succ, sum_range_zero, zero_add]
    have hnum : (∑ j ∈ range 5, binom3_a j) + (1 / 3 : ℝ) * binom3_a 4 ≤ 1185 / 1000 := by
      rw [h5, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]; norm_num
    linarith
  exact le_trans h1 (mul_le_mul_of_nonneg_right hsum_a (le_of_lt (P0R_pos n hr0)))

private lemma r0_7000_gt {n : ℕ} (hn : 7000 < n) : (987 / 1000 : ℝ) < WangMod2.r0 n := by
  unfold WangMod2.r0 WangMod2.alpha
  have hs3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hnR : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have harg : (2 / Real.sqrt 3) / (n : ℝ) < (13 / 1000 : ℝ) ^ 2 := by
    have h1 : 2 / Real.sqrt 3 < 2 / (173 / 100 : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hs3
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hsq : Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ)) < 13 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact harg
  have hexp : (-13 / 1000 : ℝ) + 1 ≤ Real.exp (-13 / 1000) := Real.add_one_le_exp _
  have hlt : Real.exp (-13 / 1000) < Real.exp (-Real.sqrt ((2 / Real.sqrt 3) / (n : ℝ))) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma Etilde_small_123_open (n j p : ℕ) (hn : 7000 < n) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hp : (3 * (j : ℝ) + 2) / 2 ≤ (p : ℝ)) {r : ℝ} (hrlo : (987 / 1000 : ℝ) < r) (hr1 : r < 1) :
    Etilde n j r ≤
      (((987 / 1000 : ℝ) ^ p)⁻¹ * ((6 * (j : ℝ) + 1) / (3 * (j : ℝ) + 1))) * Dtilde n j r := by
  have hr0 : 0 < r := by linarith
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 hk))
  have h1 : 3 * j + 2 ≤ n := by omega
  have h2 : j ≤ (n - 2) / 6 := by omega
  unfold Etilde Dtilde
  rw [if_pos h1, if_pos h2, if_pos hj3, if_pos h1, if_pos h2]
  have hfc : aeval r (qFussCat3 j) = ((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) * aeval r (qBinom3 (3 * j + 1) j) := by
    rw [qFussCat3_aeval r reg j, qBinom3_aeval r reg (3 * j + 1) j (by omega),
      show 3 * j + 1 - j = 2 * j + 1 by omega]
  have hsum : ∑ m ∈ range (6 * j + 1), r ^ m = (1 - r ^ (6 * j + 1)) / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    have h1mr : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
    have hr1' : r - 1 = -(1 - r) := by ring
    rw [hr1', div_neg]; ring
  have h3fac : (1 - r ^ 3) / (1 - r) ≤ 3 := by
    have h1mr : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
    have heq : (1 - r ^ 3) / (1 - r) = 1 + r + r ^ 2 := by rw [div_eq_iff h1mr]; ring
    rw [heq]; nlinarith
  have hrat := rpow_one_sub_div_le (r := r) (a := (6 * j + 1 : ℕ)) (b := (9 * j + 3 : ℕ)) hr0 hr1 (by positivity)
    (by exact_mod_cast (show 6 * j + 1 ≤ 9 * j + 3 by omega))
  simp only [Real.rpow_natCast] at hrat
  have hexp_eq : (((6 * j + 1 : ℕ) : ℝ) - ((9 * j + 3 : ℕ) : ℝ)) / 2 = -((3 * (j : ℝ) + 2) / 2) := by
    push_cast; ring
  rw [hexp_eq] at hrat
  have hrpow_le : r ^ (-((3 * (j : ℝ) + 2) / 2)) ≤ ((987 / 1000 : ℝ) ^ p)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hr0)]
    have h1' : (987 / 1000 : ℝ) ^ p ≤ r ^ p := pow_le_pow_left₀ (by norm_num) (le_of_lt hrlo) p
    have h2' : r ^ p ≤ r ^ ((3 * (j : ℝ) + 2) / 2) := by
      rw [← Real.rpow_natCast r p]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 (le_of_lt hr1) hp
    exact inv_anti₀ (by positivity) (le_trans h1' h2')
  have hprod_le : ((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) ≤
      ((987 / 1000 : ℝ) ^ p)⁻¹ * ((6 * (j : ℝ) + 1) / (3 * (j : ℝ) + 1)) := by
    have hrew : ((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) * ((1 - r ^ (6 * j + 1)) / (1 - r)) =
        ((1 - r ^ 3) / (1 - r)) * ((1 - r ^ (6 * j + 1)) / (1 - r ^ (9 * j + 3))) := by ring
    rw [hrew]
    have h1' : ((1 - r ^ 3) / (1 - r)) * ((1 - r ^ (6 * j + 1)) / (1 - r ^ (9 * j + 3))) ≤
        3 * ((((6 * j + 1 : ℕ) : ℝ) / ((9 * j + 3 : ℕ) : ℝ)) * r ^ (-((3 * (j : ℝ) + 2) / 2))) :=
      mul_le_mul h3fac hrat
        (div_nonneg (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)))
          (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)))) (by norm_num)
    have h2' : 3 * ((((6 * j + 1 : ℕ) : ℝ) / ((9 * j + 3 : ℕ) : ℝ)) * r ^ (-((3 * (j : ℝ) + 2) / 2))) ≤
        3 * ((((6 * j + 1 : ℕ) : ℝ) / ((9 * j + 3 : ℕ) : ℝ)) * ((987 / 1000 : ℝ) ^ p)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (by norm_num)
    have h3' : 3 * ((((6 * j + 1 : ℕ) : ℝ) / ((9 * j + 3 : ℕ) : ℝ)) * ((987 / 1000 : ℝ) ^ p)⁻¹) =
        ((987 / 1000 : ℝ) ^ p)⁻¹ * ((6 * (j : ℝ) + 1) / (3 * (j : ℝ) + 1)) := by
      push_cast; field_simp; ring
    linarith
  have hqb_nn : 0 ≤ aeval r (qBinom3 (3 * j + 1) j) :=
    aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) (le_of_lt hr0)
  have hD_nn : 0 ≤ r ^ (3 * j ^ 2 + 3 * j) *
      (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) *
      aeval r (qBinom3 (3 * j + 1) j) *
      (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr0) _)
      (prod_nonneg fun _ _ => by positivity)) hqb_nn) (prod_nonneg fun _ _ => by positivity)
  rw [hfc, hsum]
  calc r ^ (3 * j ^ 2 + 3 * j) *
        (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) *
        (((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) * aeval r (qBinom3 (3 * j + 1) j)) *
        ((1 - r ^ (6 * j + 1)) / (1 - r)) *
        (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)))
      = (((1 - r ^ 3) / (1 - r ^ (9 * j + 3))) * ((1 - r ^ (6 * j + 1)) / (1 - r))) *
        (r ^ (3 * j ^ 2 + 3 * j) *
          (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) *
          aeval r (qBinom3 (3 * j + 1) j) *
          (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)))) := by ring
    _ ≤ (((987 / 1000 : ℝ) ^ p)⁻¹ * ((6 * (j : ℝ) + 1) / (3 * (j : ℝ) + 1))) *
        (r ^ (3 * j ^ 2 + 3 * j) *
          (∏ k ∈ Ico (3 * j + 2) (n - 3 * j), (1 + r ^ k + r ^ (2 * k))) *
          aeval r (qBinom3 (3 * j + 1) j) *
          (∏ k ∈ Ico (n - 3 * j) (n - j), (1 + r ^ (3 * k)))) :=
        mul_le_mul_of_nonneg_right hprod_le hD_nn

private lemma Etilde_small_123 (n j p : ℕ) (hn : 7000 < n) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hp : (3 * (j : ℝ) + 2) / 2 ≤ (p : ℝ)) {r : ℝ} (hrlo : (987 / 1000 : ℝ) < r) (hr1 : r ≤ 1) :
    Etilde n j r ≤
      (((987 / 1000 : ℝ) ^ p)⁻¹ * ((6 * (j : ℝ) + 1) / (3 * (j : ℝ) + 1))) * binom3_a j * P0R n r := by
  have hopen : ∀ t, (987 / 1000 : ℝ) < t → t < 1 →
      Etilde n j t ≤
        (((987 / 1000 : ℝ) ^ p)⁻¹ * ((6 * (j : ℝ) + 1) / (3 * (j : ℝ) + 1))) * binom3_a j * P0R n t := fun t ht0 ht1 => by
    have h1 := Etilde_small_123_open n j p hn hj1 hj3 hp ht0 ht1
    have h2 := Dtilde_small_le n j (by omega) (by omega) (by linarith) (le_of_lt ht1)
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ((987 / 1000 : ℝ) ^ p)⁻¹ * ((6 * (j : ℝ) + 1) / (3 * (j : ℝ) + 1)))
    linarith
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · exact hopen r hrlo hlt
  · exact le_at_one_of_Ioo (a := 987 / 1000) (by norm_num) (continuous_Etilde n j)
      (continuous_const.mul (continuous_P0R n)) hopen

private lemma Etilde_small_ge4 (n j : ℕ) (hn : 2 ≤ n) (hj4 : 4 ≤ j) (hj : j ≤ (n - 2) / 6)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Etilde n j r ≤ 2 * (6 * (j : ℝ) + 1) * binom3_a j * P0R n r := by
  unfold Etilde
  rw [if_pos (by omega : 3 * j + 2 ≤ n), if_pos hj, if_neg (by omega : ¬ j ≤ 3)]
  have hsum : ∑ m ∈ range (6 * j + 1), r ^ m ≤ 6 * (j : ℝ) + 1 := by
    calc ∑ m ∈ range (6 * j + 1), r ^ m ≤ ∑ _m ∈ range (6 * j + 1), (1 : ℝ) :=
          sum_le_sum fun m _ => pow_le_one₀ (le_of_lt hr0) hr1
      _ = ((6 * j + 1 : ℕ) : ℝ) := by simp
      _ = 6 * (j : ℝ) + 1 := by push_cast; ring
  have hD := Dtilde_small_le n j hn hj hr0 hr1
  have hD_nn : 0 ≤ Dtilde n j r := by
    unfold Dtilde; rw [if_pos (by omega), if_pos hj]
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr0) _)
      (prod_nonneg fun _ _ => by positivity))
      (aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) (le_of_lt hr0)))
      (prod_nonneg fun _ _ => by positivity)
  have h1 : 2 * (∑ m ∈ range (6 * j + 1), r ^ m) * Dtilde n j r ≤
      2 * (6 * (j : ℝ) + 1) * Dtilde n j r := by
    nlinarith
  have h2 : 2 * (6 * (j : ℝ) + 1) * Dtilde n j r ≤ 2 * (6 * (j : ℝ) + 1) * (binom3_a j * P0R n r) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  linarith

private lemma sum_smallJ_Etilde_le (n j0 : ℕ) (hn : 7000 < n) (hj0 : j0 ≤ (n - 2) / 6)
    {r : ℝ} (hr0 : WangMod2.r0 n < r) (hr1 : r ≤ 1) :
    ∑ j ∈ Ico 0 (j0 + 1), Etilde n j r ≤ (144 / 100 : ℝ) * P0R n r := by
  have hrlo : (987 / 1000 : ℝ) < r := lt_trans (r0_7000_gt hn) hr0
  have hrpos : 0 < r := by linarith
  have hP0 : 0 < P0R n r := P0R_pos n hrpos
  let c : ℕ → ℝ := fun j =>
    if j = 0 then 1
    else if j = 1 then ((987 / 1000 : ℝ) ^ 3)⁻¹ * (7 / 4) * binom3_a 1
    else if j = 2 then ((987 / 1000 : ℝ) ^ 4)⁻¹ * (13 / 7) * binom3_a 2
    else if j = 3 then ((987 / 1000 : ℝ) ^ 6)⁻¹ * (19 / 10) * binom3_a 3
    else 2 * (6 * (j : ℝ) + 1) * binom3_a j
  have hc_nn : ∀ j, 0 ≤ c j := fun j => by
    dsimp only [c]
    split_ifs <;> first | positivity | exact mul_nonneg (by positivity) (le_of_lt (binom3_a_pos _))
  have hE_le : ∀ j ∈ range (j0 + 1), Etilde n j r ≤ c j * P0R n r := fun j hj => by
    have hj_le : j ≤ (n - 2) / 6 := by rw [mem_range] at hj; omega
    by_cases h0 : j = 0
    · subst h0
      have hE0 : Etilde n 0 r = P0R n r := by
        unfold Etilde P0R; rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
        simp [qFussCat3, qFussCat]
      rw [hE0]; dsimp only [c]; rw [if_pos rfl, one_mul]
    · by_cases h1 : j = 1
      · subst h1
        have h := Etilde_small_123 n 1 3 hn (by decide) (by decide) (by norm_num) hrlo hr1
        dsimp only [c]; rw [if_neg (by decide), if_pos rfl]
        norm_num at h ⊢; linarith
      · by_cases h2 : j = 2
        · subst h2
          have h := Etilde_small_123 n 2 4 hn (by decide) (by decide) (by norm_num) hrlo hr1
          dsimp only [c]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
          norm_num at h ⊢; linarith
        · by_cases h3 : j = 3
          · subst h3
            have h := Etilde_small_123 n 3 6 hn (by decide) (by decide) (by norm_num) hrlo hr1
            dsimp only [c]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
            norm_num at h ⊢; linarith
          · dsimp only [c]
            rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
            exact Etilde_small_ge4 n j (by omega) (by omega) hj_le hrpos hr1
  have hstep4 : ∀ k : ℕ, c (4 + k) ≤ (31 / 100 : ℝ) ^ k * c 4 := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [show 4 + (m + 1) = (4 + m) + 1 by omega, pow_succ]
      have h1 : c ((4 + m) + 1) ≤ (31 / 100 : ℝ) * c (4 + m) := by
        dsimp only [c]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hb := binom3_a_step_le_quarter (4 + m)
        have hlin : (6 * (((4 + m) + 1 : ℕ) : ℝ) + 1) ≤ (31 / 25 : ℝ) * (6 * ((4 + m : ℕ) : ℝ) + 1) := by
          push_cast; linarith
        have hmul := mul_le_mul hlin hb (le_of_lt (binom3_a_pos _)) (by positivity)
        linarith
      calc c ((4 + m) + 1) ≤ (31 / 100 : ℝ) * c (4 + m) := h1
        _ ≤ (31 / 100 : ℝ) * ((31 / 100 : ℝ) ^ m * c 4) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (31 / 100 : ℝ) ^ m * (31 / 100 : ℝ) * c 4 := by ring
  have hsum_c : ∑ j ∈ range (j0 + 1), c j ≤ 144 / 100 := by
    set M := max (j0 + 1) 4
    have hsub : ∑ j ∈ range (j0 + 1), c j ≤ ∑ j ∈ range M, c j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _)) fun j _ _ => hc_nn j
    have hsplit : ∑ j ∈ range M, c j =
        (∑ j ∈ range 4, c j) + ∑ k ∈ range (M - 4), c (4 + k) := by
      rw [show range M = Ico 0 M by ext k; simp, show range 4 = Ico 0 4 by ext k; simp,
        ← sum_Ico_shift c 4 M (le_max_right _ _),
        sum_Ico_consecutive c (by omega : 0 ≤ 4) (le_max_right _ _)]
    have htail : ∑ k ∈ range (M - 4), c (4 + k) ≤ (100 / 69 : ℝ) * c 4 := by
      calc ∑ k ∈ range (M - 4), c (4 + k)
          ≤ ∑ k ∈ range (M - 4), (31 / 100 : ℝ) ^ k * c 4 := sum_le_sum fun k _ => hstep4 k
        _ = (∑ k ∈ range (M - 4), (31 / 100 : ℝ) ^ k) * c 4 := (sum_mul _ _ _).symm
        _ ≤ (1 / (1 - 31 / 100 : ℝ)) * c 4 :=
            mul_le_mul_of_nonneg_right (sum_geom_le_inv _ (by norm_num) (by norm_num)) (hc_nn 4)
        _ = (100 / 69 : ℝ) * c 4 := by ring
    have hv := binom3_a_values_small
    have h4 : ∑ j ∈ range 4, c j = c 0 + c 1 + c 2 + c 3 := by
      simp only [sum_range_succ, sum_range_zero, zero_add]
    have hnum : c 0 + c 1 + c 2 + c 3 + (100 / 69 : ℝ) * c 4 ≤ 144 / 100 := by
      dsimp only [c]
      simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide]
      rw [hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2]; norm_num
    linarith
  calc ∑ j ∈ Ico 0 (j0 + 1), Etilde n j r
      = ∑ j ∈ range (j0 + 1), Etilde n j r := by congr 1; ext k; simp
    _ ≤ ∑ j ∈ range (j0 + 1), c j * P0R n r := sum_le_sum hE_le
    _ = (∑ j ∈ range (j0 + 1), c j) * P0R n r := (sum_mul _ _ _).symm
    _ ≤ (144 / 100 : ℝ) * P0R n r := mul_le_mul_of_nonneg_right hsum_c (le_of_lt hP0)

-- === Part 5: Large-j and Borderline Bounds (`j > (n - 2) / 6`) ===

private def DtildeLarge (n j : ℕ) (r : ℝ) : ℝ :=
  let K0 := (n - 1) / 3
  r ^ (3 * j ^ 2 + 3 * j) *
  aeval r (qBinom3 (K0 + j + 1) (2 * j + 1)) *
  (∏ k ∈ Ico (K0 + j + 2) (n - j), (1 + r ^ (3 * k))) *
  (∏ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))

private lemma DtildeLarge_nonneg (n j : ℕ) {r : ℝ} (hr0 : 0 ≤ r) : 0 ≤ DtildeLarge n j r := by
  unfold DtildeLarge
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hr0 _)
    (aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) hr0))
    (prod_nonneg fun _ _ => by positivity))
    (prod_nonneg fun _ _ => by positivity)

private lemma DtildeLarge_le_Dtilde_at_j1 (n : ℕ) (hn : 7000 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    DtildeLarge n ((n - 2) / 6) r ≤ Dtilde n ((n - 2) / 6) r := by
  set j1 := (n - 2) / 6
  set K0 := (n - 1) / 3
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 hk))
  have hF3 : ∀ m, qfac r 3 m ≠ 0 := fun m => qfac_ne_zero r reg 3 m (by decide)
  have h3j1 : 3 * j1 + 2 ≤ n := by omega
  have hmid1 : 3 * j1 + 2 ≤ K0 + j1 + 2 := by omega
  have hmid2 : K0 + j1 + 2 ≤ n - 3 * j1 := by omega
  have hmid3 : n - 3 * j1 ≤ n - j1 := by omega
  have hemp : (Ico (n - 3 * j1) (3 * j1 + 2)).filter (fun k => ¬ 3 ∣ k) = ∅ := by
    rw [Ico_eq_empty (by omega), filter_empty]
  unfold DtildeLarge Dtilde
  rw [if_pos h3j1, if_pos (le_refl j1), hemp, prod_empty, mul_one]
  -- Split `Ico (K0 + j1 + 2) (n - j1)` at `n - 3 * j1` and `Ico (3 * j1 + 2) (n - 3 * j1)` at `K0 + j1 + 2`
  have hQ : (∏ k ∈ Ico (K0 + j1 + 2) (n - j1), (1 + r ^ (3 * k))) =
      (∏ k ∈ Ico (K0 + j1 + 2) (n - 3 * j1), (1 + r ^ (3 * k))) *
      (∏ k ∈ Ico (n - 3 * j1) (n - j1), (1 + r ^ (3 * k))) :=
    (prod_Ico_consecutive (fun k => 1 + r ^ (3 * k)) hmid2 hmid3).symm
  have hP : (∏ k ∈ Ico (3 * j1 + 2) (n - 3 * j1), (1 + r ^ k + r ^ (2 * k))) =
      (∏ k ∈ Ico (3 * j1 + 2) (K0 + j1 + 2), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ Ico (K0 + j1 + 2) (n - 3 * j1), (1 + r ^ k + r ^ (2 * k))) :=
    (prod_Ico_consecutive (fun k => 1 + r ^ k + r ^ (2 * k)) hmid1 hmid2).symm
  have hU_le : (∏ k ∈ Ico (K0 + j1 + 2) (n - 3 * j1), (1 + r ^ (3 * k))) ≤
      (∏ k ∈ Ico (K0 + j1 + 2) (n - 3 * j1), (1 + r ^ k + r ^ (2 * k))) :=
    prod_le_prod (fun _ _ => by positivity) (fun k _ => one_add_cube_le_tri (le_of_lt hr0) (le_of_lt hr1) k)
  -- Compare `aeval r (qBinom3 (K0 + j1 + 1) (2 * j1 + 1))` against `(∏ Ico (3*j1+2) (K0+j1+2)) * aeval r (qBinom3 (3*j1+1) j1)`
  have htri_eq : ∀ k : ℕ, k ≠ 0 → 1 + r ^ k + r ^ (2 * k) = (1 - r ^ (3 * k)) / (1 - r ^ k) := fun k hk => by
    rw [eq_div_iff (reg k hk)]
    have p2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    have p3 : r ^ (3 * k) = (r ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
    rw [p2, p3]; ring
  have hpow_le : ∀ a b : ℕ, a ≤ b → r ^ b ≤ r ^ a := fun a b hab => by
    conv_lhs => rw [show b = a + (b - a) by omega, pow_add]
    calc r ^ a * r ^ (b - a) ≤ r ^ a * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)) (pow_nonneg (le_of_lt hr0) a)
      _ = r ^ a := mul_one _
  have hqb_pos : 0 < aeval r (qBinom3 (3 * j1 + 1) j1) := by
    rw [qBinom3_aeval r reg (3 * j1 + 1) j1 (by omega)]
    have hq_pos : ∀ m, 0 < qfac r 3 m := fun m => by
      unfold qfac; exact prod_pos fun k _ => sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
    exact div_pos (hq_pos _) (mul_pos (hq_pos _) (hq_pos _))
  have hcore : aeval r (qBinom3 (K0 + j1 + 1) (2 * j1 + 1)) ≤
      (∏ k ∈ Ico (3 * j1 + 2) (K0 + j1 + 2), (1 + r ^ k + r ^ (2 * k))) *
        aeval r (qBinom3 (3 * j1 + 1) j1) := by
    have hd : K0 = 2 * j1 ∨ K0 = 2 * j1 + 1 ∨ K0 = 2 * j1 + 2 := by omega
    rcases hd with hK | hK | hK
    · rw [hK, show 2 * j1 + j1 + 2 = 3 * j1 + 2 by omega, Ico_self, prod_empty, one_mul,
        show 2 * j1 + j1 + 1 = 3 * j1 + 1 by omega,
        qBinom3_aeval r reg (3 * j1 + 1) (2 * j1 + 1) (by omega),
        qBinom3_aeval r reg (3 * j1 + 1) j1 (by omega),
        show 3 * j1 + 1 - (2 * j1 + 1) = j1 by omega,
        show 3 * j1 + 1 - j1 = 2 * j1 + 1 by omega]
      rw [mul_comm (qfac r 3 (2 * j1 + 1))]
    · rw [hK, show 2 * j1 + 1 + j1 + 2 = (3 * j1 + 2) + 1 by omega, prod_Ico_succ_top (le_refl _),
        Ico_self, prod_empty, one_mul, htri_eq (3 * j1 + 2) (by omega),
        show 2 * j1 + 1 + j1 + 1 = 3 * j1 + 2 by omega,
        qBinom3_aeval r reg (3 * j1 + 2) (2 * j1 + 1) (by omega),
        qBinom3_aeval r reg (3 * j1 + 1) j1 (by omega),
        show 3 * j1 + 2 - (2 * j1 + 1) = j1 + 1 by omega,
        show 3 * j1 + 1 - j1 = 2 * j1 + 1 by omega]
      have hq1 : qfac r 3 (3 * j1 + 2) = qfac r 3 (3 * j1 + 1) * (1 - r ^ (3 * (3 * j1 + 2))) := by
        rw [qfac_succ]
      have hq2 : qfac r 3 (j1 + 1) = qfac r 3 j1 * (1 - r ^ (3 * (j1 + 1))) := by rw [qfac_succ]
      rw [hq1, hq2]
      have hq_pos : ∀ m, 0 < qfac r 3 m := fun m => by
        unfold qfac; exact prod_pos fun k _ => sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hd1 : 0 < 1 - r ^ (3 * j1 + 2) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hd2 : 0 < 1 - r ^ (3 * (j1 + 1)) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hnum : 0 < 1 - r ^ (3 * (3 * j1 + 2)) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hcmp : 1 - r ^ (3 * j1 + 2) ≤ 1 - r ^ (3 * (j1 + 1)) := by
        linarith [hpow_le (3 * j1 + 2) (3 * (j1 + 1)) (by omega)]
      have hL : qfac r 3 (3 * j1 + 1) * (1 - r ^ (3 * (3 * j1 + 2))) /
            (qfac r 3 (2 * j1 + 1) * (qfac r 3 j1 * (1 - r ^ (3 * (j1 + 1))))) =
          (qfac r 3 (3 * j1 + 1) * (1 - r ^ (3 * (3 * j1 + 2))) / (qfac r 3 j1 * qfac r 3 (2 * j1 + 1))) /
            (1 - r ^ (3 * (j1 + 1))) := by
        have := ne_of_gt (hq_pos j1); have := ne_of_gt (hq_pos (2 * j1 + 1)); have := ne_of_gt hd2
        field_simp
      have hR : (1 - r ^ (3 * (3 * j1 + 2))) / (1 - r ^ (3 * j1 + 2)) *
            (qfac r 3 (3 * j1 + 1) / (qfac r 3 j1 * qfac r 3 (2 * j1 + 1))) =
          (qfac r 3 (3 * j1 + 1) * (1 - r ^ (3 * (3 * j1 + 2))) / (qfac r 3 j1 * qfac r 3 (2 * j1 + 1))) /
            (1 - r ^ (3 * j1 + 2)) := by
        have := ne_of_gt (hq_pos j1); have := ne_of_gt (hq_pos (2 * j1 + 1)); have := ne_of_gt hd1
        field_simp
      rw [hL, hR]
      exact div_le_div_of_nonneg_left
        (div_nonneg (mul_nonneg (le_of_lt (hq_pos _)) (le_of_lt hnum)) (mul_nonneg (le_of_lt (hq_pos _)) (le_of_lt (hq_pos _))))
        hd1 hcmp
    · rw [hK, show 2 * j1 + 2 + j1 + 2 = (3 * j1 + 3) + 1 by omega, prod_Ico_succ_top (by omega),
        show 3 * j1 + 3 = (3 * j1 + 2) + 1 by omega, prod_Ico_succ_top (le_refl _),
        Ico_self, prod_empty, one_mul, htri_eq (3 * j1 + 2) (by omega), htri_eq (3 * j1 + 3) (by omega),
        show 2 * j1 + 2 + j1 + 1 = 3 * j1 + 3 by omega,
        qBinom3_aeval r reg (3 * j1 + 3) (2 * j1 + 1) (by omega),
        qBinom3_aeval r reg (3 * j1 + 1) j1 (by omega),
        show 3 * j1 + 3 - (2 * j1 + 1) = j1 + 2 by omega,
        show 3 * j1 + 1 - j1 = 2 * j1 + 1 by omega]
      have hq1 : qfac r 3 (3 * j1 + 3) =
          qfac r 3 (3 * j1 + 1) * (1 - r ^ (3 * (3 * j1 + 2))) * (1 - r ^ (3 * (3 * j1 + 3))) := by
        rw [show 3 * j1 + 3 = (3 * j1 + 2) + 1 by omega, qfac_succ, qfac_succ]
      have hq2 : qfac r 3 (j1 + 2) =
          qfac r 3 j1 * (1 - r ^ (3 * j1 + 3)) * (1 - r ^ (3 * j1 + 6)) := by
        rw [show j1 + 2 = (j1 + 1) + 1 by omega, qfac_succ, qfac_succ,
          show 3 * (j1 + 1) = 3 * j1 + 3 by omega,
          show 3 * (j1 + 1 + 1) = 3 * j1 + 6 by omega]
      rw [hq1, hq2]
      have hq_pos : ∀ m, 0 < qfac r 3 m := fun m => by
        unfold qfac; exact prod_pos fun k _ => sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hd1 : 0 < 1 - r ^ (3 * j1 + 2) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hd2 : 0 < 1 - r ^ (3 * j1 + 3) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hd3 : 0 < 1 - r ^ (3 * j1 + 6) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hnum1 : 0 < 1 - r ^ (3 * (3 * j1 + 2)) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hnum2 : 0 < 1 - r ^ (3 * (3 * j1 + 3)) := sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
      have hcmp : 1 - r ^ (3 * j1 + 2) ≤ 1 - r ^ (3 * j1 + 6) := by
        linarith [hpow_le (3 * j1 + 2) (3 * j1 + 6) (by omega)]
      set C0 := qfac r 3 (3 * j1 + 1) * (1 - r ^ (3 * (3 * j1 + 2))) * (1 - r ^ (3 * (3 * j1 + 3))) /
          (qfac r 3 j1 * qfac r 3 (2 * j1 + 1) * (1 - r ^ (3 * j1 + 3)))
      have hC0_nn : 0 ≤ C0 := div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hq_pos _)) (le_of_lt hnum1)) (le_of_lt hnum2))
        (mul_nonneg (mul_nonneg (le_of_lt (hq_pos _)) (le_of_lt (hq_pos _))) (le_of_lt hd2))
      have hL : qfac r 3 (3 * j1 + 1) * (1 - r ^ (3 * (3 * j1 + 2))) * (1 - r ^ (3 * (3 * j1 + 3))) /
            (qfac r 3 (2 * j1 + 1) * (qfac r 3 j1 * (1 - r ^ (3 * j1 + 3)) * (1 - r ^ (3 * j1 + 6)))) =
          C0 / (1 - r ^ (3 * j1 + 6)) := by
        dsimp only [C0]
        have := ne_of_gt (hq_pos j1); have := ne_of_gt (hq_pos (2 * j1 + 1))
        have := ne_of_gt hd2; have := ne_of_gt hd3
        field_simp
      have hR : (1 - r ^ (3 * (3 * j1 + 2))) / (1 - r ^ (3 * j1 + 2)) *
            ((1 - r ^ (3 * (3 * j1 + 3))) / (1 - r ^ (3 * j1 + 3))) *
            (qfac r 3 (3 * j1 + 1) / (qfac r 3 j1 * qfac r 3 (2 * j1 + 1))) =
          C0 / (1 - r ^ (3 * j1 + 2)) := by
        dsimp only [C0]
        have := ne_of_gt (hq_pos j1); have := ne_of_gt (hq_pos (2 * j1 + 1))
        have := ne_of_gt hd1; have := ne_of_gt hd2
        field_simp
      rw [hL, hR]
      exact div_le_div_of_nonneg_left hC0_nn hd1 hcmp
  rw [hQ, hP]
  have hnn1 : 0 ≤ r ^ (3 * j1 ^ 2 + 3 * j1) := pow_nonneg (le_of_lt hr0) _
  have hnn2 : 0 ≤ ∏ k ∈ Ico (n - 3 * j1) (n - j1), (1 + r ^ (3 * k)) := prod_nonneg fun _ _ => by positivity
  have hnn3 : 0 ≤ ∏ k ∈ Ico (K0 + j1 + 2) (n - 3 * j1), (1 + r ^ (3 * k)) := prod_nonneg fun _ _ => by positivity
  have hnn4 : 0 ≤ aeval r (qBinom3 (K0 + j1 + 1) (2 * j1 + 1)) :=
    aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) (le_of_lt hr0)
  have hnn5 : 0 ≤ (∏ k ∈ Ico (3 * j1 + 2) (K0 + j1 + 2), (1 + r ^ k + r ^ (2 * k))) *
      aeval r (qBinom3 (3 * j1 + 1) j1) :=
    mul_nonneg (prod_nonneg fun _ _ => by positivity) (le_of_lt hqb_pos)
  have hmul := mul_le_mul hcore hU_le hnn3 hnn5
  have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul hnn2) hnn1
  linarith

private lemma card_Ico_three_not_dvd (a : ℕ) :
    ((Ico a (a + 3)).filter (fun k => ¬ 3 ∣ k)).card ≤ 2 := by
  have hcard3 : (Ico a (a + 3)).card = 3 := by simp
  have hex : ∃ m ∈ Ico a (a + 3), 3 ∣ m := by
    by_cases h0 : 3 ∣ a
    · exact ⟨a, mem_Ico.mpr (by omega), h0⟩
    · by_cases h1 : 3 ∣ (a + 1)
      · exact ⟨a + 1, mem_Ico.mpr (by omega), h1⟩
      · exact ⟨a + 2, mem_Ico.mpr (by omega), by omega⟩
  obtain ⟨m, hm1, hm2⟩ := hex
  have hsub : (Ico a (a + 3)).filter (fun k => ¬ 3 ∣ k) ⊆ (Ico a (a + 3)).erase m := by
    intro k hk; rw [mem_filter] at hk; exact mem_erase.mpr ⟨fun h => hk.2 (h ▸ hm2), hk.1⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem hm1, hcard3] at hle
  exact hle

private lemma DtildeLarge_ratio (n j : ℕ) (hn : 7000 < n) (hj1 : (n - 2) / 6 < j) (hj2 : 3 * j + 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let K0 := (n - 1) / 3
    DtildeLarge n j r ≤
      (8 * (((K0 + j + 1 : ℕ) : ℝ) * ((K0 - j + 1 : ℕ) : ℝ)) / ((2 * (j : ℝ)) * (2 * (j : ℝ) + 1))) *
        DtildeLarge n (j - 1) r := by
  intro K0
  have reg : ∀ k : ℕ, k ≠ 0 → 1 - r ^ k ≠ 0 := fun k hk =>
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ (le_of_lt hr0) hr1 hk))
  have hF3 : ∀ m, qfac r 3 m ≠ 0 := fun m => qfac_ne_zero r reg 3 m (by decide)
  have hj_pos : 1 ≤ j := by omega
  have hj_le_K0 : j ≤ K0 := by omega
  have hK0_ub : K0 + 1 ≤ 3 * j := by omega
  have hK0_j_ub : K0 + j + 2 ≤ n - j := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hj1 hj2 hj_pos hj_le_K0 hK0_ub hK0_j_ub ⊢
  unfold DtildeLarge
  dsimp only
  -- 1. Power ratio: `r^(6*(m+1))`
  have hpow : r ^ (3 * (m + 1) ^ 2 + 3 * (m + 1)) = r ^ (3 * m ^ 2 + 3 * m) * r ^ (6 * (m + 1)) := by
    rw [← pow_add]; congr 1; ring
  -- 2. `qBinom3` ratio
  have hqB : aeval r (qBinom3 (K0 + (m + 1) + 1) (2 * (m + 1) + 1)) =
      aeval r (qBinom3 (K0 + m + 1) (2 * m + 1)) *
        (((1 - r ^ (3 * (K0 + m + 2))) / (1 - r ^ (6 * m + 9))) *
          ((1 - r ^ (3 * (K0 - m))) / (1 - r ^ (6 * m + 6)))) := by
    rw [qBinom3_aeval r reg (K0 + (m + 1) + 1) (2 * (m + 1) + 1) (by omega),
      qBinom3_aeval r reg (K0 + m + 1) (2 * m + 1) (by omega),
      show K0 + (m + 1) + 1 - (2 * (m + 1) + 1) = K0 - (m + 1) by omega,
      show K0 + m + 1 - (2 * m + 1) = K0 - m by omega]
    have hq1 : qfac r 3 (K0 + (m + 1) + 1) = qfac r 3 (K0 + m + 1) * (1 - r ^ (3 * (K0 + m + 2))) := by
      rw [show K0 + (m + 1) + 1 = (K0 + m + 1) + 1 by omega, qfac_succ]
    have hq2 : qfac r 3 (2 * (m + 1) + 1) = qfac r 3 (2 * m + 1) * (1 - r ^ (6 * m + 6)) * (1 - r ^ (6 * m + 9)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, qfac_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, qfac_succ,
        show 3 * (2 * m + 1 + 1) = 6 * m + 6 by omega,
        show 3 * (2 * m + 1 + 1 + 1) = 6 * m + 9 by omega]
    have hq3 : qfac r 3 (K0 - m) = qfac r 3 (K0 - (m + 1)) * (1 - r ^ (3 * (K0 - m))) := by
      rw [show K0 - m = (K0 - (m + 1)) + 1 by omega, qfac_succ]
    rw [hq1, hq2, hq3]
    have := hF3 (2 * m + 1); have := hF3 (K0 - (m + 1))
    have := reg (6 * m + 6) (by omega); have := reg (6 * m + 9) (by omega); have := reg (3 * (K0 - m)) (by omega)
    field_simp
  -- 3. `Ico (K0 + m + 2) (n - m)` vs `Ico (K0 + (m+1) + 2) (n - (m+1))`
  have hQ_prev : (∏ k ∈ Ico (K0 + m + 2) (n - m), (1 + r ^ (3 * k))) =
      (1 + r ^ (3 * (K0 + m + 2))) *
      (∏ k ∈ Ico (K0 + (m + 1) + 2) (n - (m + 1)), (1 + r ^ (3 * k))) *
      (1 + r ^ (3 * (n - (m + 1)))) := by
    rw [show n - m = (n - (m + 1)) + 1 by omega, prod_Ico_succ_top (by omega),
      show K0 + (m + 1) + 2 = (K0 + m + 2) + 1 by omega,
      ← prod_Ico_consecutive (fun k => 1 + r ^ (3 * k)) (by omega : K0 + m + 2 ≤ (K0 + m + 2) + 1) (by omega),
      prod_Ico_succ_top (le_refl _), Ico_self, prod_empty, one_mul]
  -- 4. `S(m+1)` vs `S(m)`
  set S_cur := (Ico (n - 3 * (m + 1)) (3 * (m + 1) + 2)).filter (fun k => ¬ 3 ∣ k)
  set S_prev := (Ico (n - 3 * m) (3 * m + 2)).filter (fun k => ¬ 3 ∣ k)
  have hS_sub : S_prev ⊆ S_cur := by
    intro k hk; simp only [S_prev, S_cur, mem_filter, mem_Ico] at hk ⊢; omega
  have hS_split : ∏ k ∈ S_cur, (1 + r ^ k) =
      (∏ k ∈ S_cur \ S_prev, (1 + r ^ k)) * (∏ k ∈ S_prev, (1 + r ^ k)) :=
    (prod_sdiff hS_sub).symm
  -- Bound `(∏ k ∈ S_cur \ S_prev, (1 + r^k)) / ((1 + r^(3*(K0+m+2))) * (1 + r^(3*(n-(m+1)))))`
  set Dset := S_cur \ S_prev
  set Rest := Dset.erase (3 * m + 2)
  have hRest_sub : Rest ⊆ insert (3 * m + 4) ((Ico (n - 3 * (m + 1)) (n - 3 * (m + 1) + 3)).filter (fun k => ¬ 3 ∣ k)) := by
    intro k hk
    simp only [Rest, Dset, S_cur, S_prev, mem_erase, mem_sdiff, mem_filter, mem_Ico, mem_insert] at hk ⊢
    by_cases h1 : k = 3 * m + 4
    · left; exact h1
    · right; refine ⟨⟨by omega, by omega⟩, hk.2.1.2⟩
  have hRest_card : Rest.card ≤ 3 := by
    calc Rest.card ≤ (insert (3 * m + 4) ((Ico (n - 3 * (m + 1)) (n - 3 * (m + 1) + 3)).filter (fun k => ¬ 3 ∣ k))).card :=
          card_le_card hRest_sub
      _ ≤ ((Ico (n - 3 * (m + 1)) (n - 3 * (m + 1) + 3)).filter (fun k => ¬ 3 ∣ k)).card + 1 := card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right (card_Ico_three_not_dvd _) 1
      _ = 3 := by decide
  have hRest_prod : ∏ k ∈ Rest, (1 + r ^ k) ≤ 8 := by
    calc ∏ k ∈ Rest, (1 + r ^ k) ≤ ∏ _k ∈ Rest, (2 : ℝ) :=
          prod_le_prod (fun _ _ => by positivity) (fun k _ => by linarith [pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1) (n := k)])
      _ = (2 : ℝ) ^ Rest.card := by simp
      _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) hRest_card
      _ = 8 := by norm_num
  have hDset_bound :
      (∏ k ∈ Dset, (1 + r ^ k)) / ((1 + r ^ (3 * (K0 + m + 2))) * (1 + r ^ (3 * (n - (m + 1))))) ≤
        8 * r ^ (-((3 * (K0 : ℝ) + 4) / 2)) := by
    have h1n_ge1 : (1 : ℝ) ≤ 1 + r ^ (3 * (n - (m + 1))) := by linarith [pow_nonneg (le_of_lt hr0) (3 * (n - (m + 1)))]
    have h1K_pos : 0 < 1 + r ^ (3 * (K0 + m + 2)) := by positivity
    have hdrop : (∏ k ∈ Dset, (1 + r ^ k)) / ((1 + r ^ (3 * (K0 + m + 2))) * (1 + r ^ (3 * (n - (m + 1))))) ≤
        (∏ k ∈ Dset, (1 + r ^ k)) / (1 + r ^ (3 * (K0 + m + 2))) := by
      rw [div_mul_eq_div_div]
      exact div_le_self (div_nonneg (prod_nonneg fun _ _ => by positivity) (le_of_lt h1K_pos)) h1n_ge1
    refine le_trans hdrop ?_
    by_cases hmem : 3 * m + 2 ∈ Dset
    · rw [← mul_prod_erase Dset (fun k => 1 + r ^ k) hmem]
      have hrew : ((1 + r ^ (3 * m + 2)) * ∏ x ∈ Dset.erase (3 * m + 2), (1 + r ^ x)) / (1 + r ^ (3 * (K0 + m + 2))) =
          (∏ x ∈ Rest, (1 + r ^ x)) * ((1 + r ^ (3 * m + 2)) / (1 + r ^ (3 * (K0 + m + 2)))) := by
        dsimp only [Rest]; ring
      rw [hrew]
      have hpair := rpow_one_add_div_le (r := r) (a := (3 * m + 2 : ℕ)) (b := (3 * (K0 + m + 2) : ℕ)) hr0 hr1
        (by positivity) (by exact_mod_cast (show 3 * m + 2 ≤ 3 * (K0 + m + 2) by omega))
      simp only [Real.rpow_natCast] at hpair
      have hexp : (((3 * m + 2 : ℕ) : ℝ) - ((3 * (K0 + m + 2) : ℕ) : ℝ)) / 2 = -((3 * (K0 : ℝ) + 4) / 2) := by
        push_cast; ring
      rw [hexp] at hpair
      exact mul_le_mul hRest_prod hpair (by positivity) (by norm_num)
    · have heq : Rest = Dset := erase_eq_of_notMem hmem
      rw [← heq]
      have hrneg : (1 : ℝ) ≤ r ^ (-((3 * (K0 : ℝ) + 4) / 2)) := by
        rw [Real.rpow_neg (le_of_lt hr0)]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos hr0 _)).mpr
          (Real.rpow_le_one (le_of_lt hr0) (le_of_lt hr1) (by positivity))
      calc (∏ k ∈ Rest, (1 + r ^ k)) / (1 + r ^ (3 * (K0 + m + 2)))
          ≤ (∏ k ∈ Rest, (1 + r ^ k)) / 1 :=
            div_le_div_of_nonneg_left (prod_nonneg fun _ _ => by positivity) (by norm_num)
              (by linarith [pow_nonneg (le_of_lt hr0) (3 * (K0 + m + 2))])
        _ = ∏ k ∈ Rest, (1 + r ^ k) := div_one _
        _ ≤ 8 * 1 := by linarith
        _ ≤ 8 * r ^ (-((3 * (K0 : ℝ) + 4) / 2)) := mul_le_mul_of_nonneg_left hrneg (by norm_num)
  -- 5. Apply `rpow_one_sub_div_le_of_ge` and `rpow_one_sub_div_le` to the two qBinom3 fractions!
  have hb1 := rpow_one_sub_div_le_of_ge (r := r) (a := (3 * (K0 + m + 2) : ℕ)) (b := (6 * m + 9 : ℕ)) hr0 hr1
    (by positivity) (by exact_mod_cast (show 6 * m + 9 ≤ 3 * (K0 + m + 2) by omega))
  have hb2 := rpow_one_sub_div_le (r := r) (a := (3 * (K0 - m) : ℕ)) (b := (6 * m + 6 : ℕ)) hr0 hr1
    (by exact_mod_cast (show 0 < 3 * (K0 - m) by omega))
    (by exact_mod_cast (show 3 * (K0 - m) ≤ 6 * m + 6 by omega))
  simp only [Real.rpow_natCast] at hb1 hb2
  -- Total `r`-exponent is `(3*m + 2) / 2 > 0` -> `≤ 1`!
  have hrexp_le1 :
      r ^ (6 * (m + 1)) * r ^ ((((3 * (K0 - m) : ℕ) : ℝ) - ((6 * m + 6 : ℕ) : ℝ)) / 2) *
        r ^ (-((3 * (K0 : ℝ) + 4) / 2)) ≤ 1 := by
    rw [← Real.rpow_natCast r (6 * (m + 1)), ← Real.rpow_add hr0, ← Real.rpow_add hr0]
    apply Real.rpow_le_one (le_of_lt hr0) (le_of_lt hr1)
    have hcast : ((3 * (K0 - m) : ℕ) : ℝ) = 3 * ((K0 : ℝ) - (m : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : m ≤ K0)]; push_cast; ring
    rw [hcast]; push_cast; linarith
  -- Rational prefactor simplifies identically!
  have hcoef :
      8 * ((((3 * (K0 + m + 2) : ℕ) : ℝ) / ((6 * m + 9 : ℕ) : ℝ)) *
          (((3 * (K0 - m) : ℕ) : ℝ) / ((6 * m + 6 : ℕ) : ℝ))) =
        8 * (((K0 + (m + 1) + 1 : ℕ) : ℝ) * ((K0 - (m + 1) + 1 : ℕ) : ℝ)) /
          (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
    have hsub1 : K0 - (m + 1) + 1 = K0 - m := by omega
    rw [hsub1, show K0 + (m + 1) + 1 = K0 + m + 2 by omega]
    push_cast
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 2 * (m : ℝ) + 3 := by positivity
    field_simp [ne_of_gt h1, ne_of_gt h2]; ring
  have htot_rat :
      r ^ (6 * (m + 1)) *
        (((1 - r ^ (3 * (K0 + m + 2))) / (1 - r ^ (6 * m + 9))) *
          ((1 - r ^ (3 * (K0 - m))) / (1 - r ^ (6 * m + 6)))) *
        ((∏ k ∈ Dset, (1 + r ^ k)) / ((1 + r ^ (3 * (K0 + m + 2))) * (1 + r ^ (3 * (n - (m + 1)))))) ≤
      8 * (((K0 + (m + 1) + 1 : ℕ) : ℝ) * ((K0 - (m + 1) + 1 : ℕ) : ℝ)) /
        (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by
    have h1_nn : 0 ≤ (1 - r ^ (3 * (K0 + m + 2))) / (1 - r ^ (6 * m + 9)) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)))
        (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)))
    have h2_nn : 0 ≤ (1 - r ^ (3 * (K0 - m))) / (1 - r ^ (6 * m + 6)) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)))
        (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)))
    have hD_nn : 0 ≤ (∏ k ∈ Dset, (1 + r ^ k)) / ((1 + r ^ (3 * (K0 + m + 2))) * (1 + r ^ (3 * (n - (m + 1))))) :=
      div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity)
    have h12 := mul_le_mul hb1 hb2 h2_nn (by positivity)
    have h123 := mul_le_mul h12 hDset_bound hD_nn (mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hr0 _))))
    have h1234 := mul_le_mul_of_nonneg_left h123 (pow_nonneg (le_of_lt hr0) (6 * (m + 1)))
    calc r ^ (6 * (m + 1)) *
          (((1 - r ^ (3 * (K0 + m + 2))) / (1 - r ^ (6 * m + 9))) *
            ((1 - r ^ (3 * (K0 - m))) / (1 - r ^ (6 * m + 6)))) *
          ((∏ k ∈ Dset, (1 + r ^ k)) / ((1 + r ^ (3 * (K0 + m + 2))) * (1 + r ^ (3 * (n - (m + 1))))))
        = r ^ (6 * (m + 1)) *
          ((((1 - r ^ (3 * (K0 + m + 2))) / (1 - r ^ (6 * m + 9))) *
            ((1 - r ^ (3 * (K0 - m))) / (1 - r ^ (6 * m + 6)))) *
          ((∏ k ∈ Dset, (1 + r ^ k)) / ((1 + r ^ (3 * (K0 + m + 2))) * (1 + r ^ (3 * (n - (m + 1))))))) := by ring
      _ ≤ r ^ (6 * (m + 1)) *
          (((((3 * (K0 + m + 2) : ℕ) : ℝ) / ((6 * m + 9 : ℕ) : ℝ)) *
            ((((3 * (K0 - m) : ℕ) : ℝ) / ((6 * m + 6 : ℕ) : ℝ)) *
              r ^ ((((3 * (K0 - m) : ℕ) : ℝ) - ((6 * m + 6 : ℕ) : ℝ)) / 2))) *
            (8 * r ^ (-((3 * (K0 : ℝ) + 4) / 2)))) := h1234
      _ = (8 * ((((3 * (K0 + m + 2) : ℕ) : ℝ) / ((6 * m + 9 : ℕ) : ℝ)) *
            (((3 * (K0 - m) : ℕ) : ℝ) / ((6 * m + 6 : ℕ) : ℝ)))) *
          (r ^ (6 * (m + 1)) * r ^ ((((3 * (K0 - m) : ℕ) : ℝ) - ((6 * m + 6 : ℕ) : ℝ)) / 2) *
            r ^ (-((3 * (K0 : ℝ) + 4) / 2))) := by ring
      _ ≤ (8 * ((((3 * (K0 + m + 2) : ℕ) : ℝ) / ((6 * m + 9 : ℕ) : ℝ)) *
            (((3 * (K0 - m) : ℕ) : ℝ) / ((6 * m + 6 : ℕ) : ℝ)))) * 1 :=
          mul_le_mul_of_nonneg_left hrexp_le1 (by positivity)
      _ = _ := by rw [mul_one, hcoef]
  -- Assemble the identity relating `DtildeLarge n (m+1) r` to `DtildeLarge n m r`!
  have hden_ne : (1 + r ^ (3 * (K0 + m + 2))) * (1 + r ^ (3 * (n - (m + 1)))) ≠ 0 := by positivity
  have hEq :
      r ^ (3 * (m + 1) ^ 2 + 3 * (m + 1)) *
        aeval r (qBinom3 (K0 + (m + 1) + 1) (2 * (m + 1) + 1)) *
        (∏ k ∈ Ico (K0 + (m + 1) + 2) (n - (m + 1)), (1 + r ^ (3 * k))) *
        (∏ k ∈ S_cur, (1 + r ^ k)) =
      (r ^ (6 * (m + 1)) *
        (((1 - r ^ (3 * (K0 + m + 2))) / (1 - r ^ (6 * m + 9))) *
          ((1 - r ^ (3 * (K0 - m))) / (1 - r ^ (6 * m + 6)))) *
        ((∏ k ∈ Dset, (1 + r ^ k)) / ((1 + r ^ (3 * (K0 + m + 2))) * (1 + r ^ (3 * (n - (m + 1))))))) *
      (r ^ (3 * m ^ 2 + 3 * m) *
        aeval r (qBinom3 (K0 + m + 1) (2 * m + 1)) *
        (∏ k ∈ Ico (K0 + m + 2) (n - m), (1 + r ^ (3 * k))) *
        (∏ k ∈ S_prev, (1 + r ^ k))) := by
    rw [hpow, hqB, hQ_prev, hS_split]
    field_simp [hden_ne]
  have hprev_nn : 0 ≤ r ^ (3 * m ^ 2 + 3 * m) *
      aeval r (qBinom3 (K0 + m + 1) (2 * m + 1)) *
      (∏ k ∈ Ico (K0 + m + 2) (n - m), (1 + r ^ (3 * k))) *
      (∏ k ∈ S_prev, (1 + r ^ k)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr0) _)
      (aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) (le_of_lt hr0)))
      (prod_nonneg fun _ _ => by positivity)) (prod_nonneg fun _ _ => by positivity)
  rw [hEq]
  exact mul_le_mul_of_nonneg_right htot_rat hprev_nn

private lemma choose_large_step (K0 m : ℕ) (hm : m + 1 ≤ K0) :
    ((K0 + (m + 1) + 1 : ℕ) : ℝ) * ((K0 - (m + 1) + 1 : ℕ) : ℝ) /
        ((2 * ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) *
      (Nat.choose (K0 + m + 1) (2 * m + 1) : ℝ) =
    (Nat.choose (K0 + (m + 1) + 1) (2 * (m + 1) + 1) : ℝ) := by
  have hnat : Nat.choose (K0 + (m + 1) + 1) (2 * (m + 1) + 1) * (2 * (m + 1) * (2 * m + 3)) =
      Nat.choose (K0 + m + 1) (2 * m + 1) * ((K0 + (m + 1) + 1) * (K0 - m)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * (m + 1) + 1 ≤ K0 + (m + 1) + 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * m + 1 ≤ K0 + m + 1 by omega)
    rw [show K0 + (m + 1) + 1 - (2 * (m + 1) + 1) = K0 - (m + 1) by omega] at h1
    rw [show K0 + m + 1 - (2 * m + 1) = K0 - m by omega] at h2
    have hf1 : (K0 + (m + 1) + 1).factorial = (K0 + (m + 1) + 1) * (K0 + m + 1).factorial := by
      rw [show K0 + (m + 1) + 1 = (K0 + m + 1) + 1 by omega, Nat.factorial_succ]
    have hf2 : (2 * (m + 1) + 1).factorial = (2 * m + 3) * (2 * (m + 1)) * (2 * m + 1).factorial := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; ring
    have hf3 : (K0 - m).factorial = (K0 - m) * (K0 - (m + 1)).factorial := by
      rw [show K0 - m = (K0 - (m + 1)) + 1 by omega, Nat.factorial_succ]
    have hpos : 0 < (2 * m + 1).factorial * (K0 - (m + 1)).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hL : Nat.choose (K0 + (m + 1) + 1) (2 * (m + 1) + 1) * (2 * (m + 1) * (2 * m + 3)) *
          ((2 * m + 1).factorial * (K0 - (m + 1)).factorial) =
        Nat.choose (K0 + (m + 1) + 1) (2 * (m + 1) + 1) * (2 * (m + 1) + 1).factorial *
          (K0 - (m + 1)).factorial := by rw [hf2]; ring
    have hR : Nat.choose (K0 + m + 1) (2 * m + 1) * ((K0 + (m + 1) + 1) * (K0 - m)) *
          ((2 * m + 1).factorial * (K0 - (m + 1)).factorial) =
        (K0 + (m + 1) + 1) * (Nat.choose (K0 + m + 1) (2 * m + 1) * (2 * m + 1).factorial * (K0 - m).factorial) := by
      rw [hf3]; ring
    rw [hL, hR, h1, h2, hf1]
  have hcast : (Nat.choose (K0 + (m + 1) + 1) (2 * (m + 1) + 1) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) * (2 * (m : ℝ) + 3)) =
      (Nat.choose (K0 + m + 1) (2 * m + 1) : ℝ) * (((K0 + (m + 1) + 1 : ℕ) : ℝ) * ((K0 - m : ℕ) : ℝ)) := by
    exact_mod_cast hnat
  rw [show K0 - (m + 1) + 1 = K0 - m by omega]
  have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
  have h3 : 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 := by push_cast; ring
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  rw [h3]; linarith

private lemma DtildeLarge_le_binom (n j : ℕ) (hn : 7000 < n) (hj1 : (n - 2) / 6 ≤ j) (hj2 : 3 * j + 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let j1 := (n - 2) / 6
    let K0 := (n - 1) / 3
    DtildeLarge n j r ≤
      (1 / (27 : ℝ) ^ j1) * (8 : ℝ) ^ (j - j1) * (Nat.choose (K0 + j + 1) (2 * j + 1) : ℝ) * P0R n r := by
  intro j1 K0
  induction j, hj1 using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero, mul_one]
    have h1 := DtildeLarge_le_Dtilde_at_j1 n hn hr0 hr1
    have h2 := Dtilde_small_le n j1 (by omega) (le_refl j1) hr0 (le_of_lt hr1)
    have hch : Nat.choose (3 * j1 + 1) j1 ≤ Nat.choose (K0 + j1 + 1) (2 * j1 + 1) := by
      have hsym := Nat.choose_symm (show j1 ≤ 3 * j1 + 1 by omega)
      rw [show 3 * j1 + 1 - j1 = 2 * j1 + 1 by omega] at hsym
      rw [← hsym]
      exact Nat.choose_le_choose (2 * j1 + 1) (by omega)
    have h3 : binom3_a j1 ≤ (1 / (27 : ℝ) ^ j1) * (Nat.choose (K0 + j1 + 1) (2 * j1 + 1) : ℝ) := by
      unfold binom3_a
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hch) (by positivity)
    exact le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_right h3 (le_of_lt (P0R_pos n hr0)))
  | succ m hm ih =>
    have hrat := DtildeLarge_ratio n (m + 1) hn (by omega) hj2 hr0 hr1
    dsimp only at hrat
    simp only [Nat.add_sub_cancel] at hrat
    have hih := ih (by omega)
    have hcoef_nn : 0 ≤ 8 * (((K0 + (m + 1) + 1 : ℕ) : ℝ) * ((K0 - (m + 1) + 1 : ℕ) : ℝ)) /
        (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1)) := by positivity
    have hstep := le_trans hrat (mul_le_mul_of_nonneg_left hih hcoef_nn)
    have hch := choose_large_step K0 m (by omega)
    have hpow8 : (8 : ℝ) ^ (m + 1 - j1) = 8 * (8 : ℝ) ^ (m - j1) := by
      rw [show m + 1 - j1 = (m - j1) + 1 by omega, pow_succ']
    have hrew :
        (8 * (((K0 + (m + 1) + 1 : ℕ) : ℝ) * ((K0 - (m + 1) + 1 : ℕ) : ℝ)) /
            (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) + 1))) *
          ((1 / (27 : ℝ) ^ j1) * (8 : ℝ) ^ (m - j1) * (Nat.choose (K0 + m + 1) (2 * m + 1) : ℝ) * P0R n r) =
        (1 / (27 : ℝ) ^ j1) * (8 : ℝ) ^ (m + 1 - j1) *
          (Nat.choose (K0 + (m + 1) + 1) (2 * (m + 1) + 1) : ℝ) * P0R n r := by
      rw [hpow8, ← hch]; ring
    linarith

private lemma Dtilde_large_le_pow_half (n j : ℕ) (hn : 7000 < n) (hj1 : (n - 2) / 6 < j) (hj2 : 3 * j + 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Dtilde n j r ≤ 120 * (1 / 2 : ℝ) ^ ((n - 2) / 6) * P0R n r := by
  set j1 := (n - 2) / 6
  set K0 := (n - 1) / 3
  have hopen : ∀ t, 0 < t → t < 1 → Dtilde n j t ≤ 120 * (1 / 2 : ℝ) ^ j1 * P0R n t := fun t ht0 ht1 => by
    have hEq : Dtilde n j t = DtildeLarge n j t := by
      unfold Dtilde DtildeLarge; rw [if_pos hj2, if_neg (by omega : ¬ j ≤ j1)]
    rw [hEq]
    have hbin := DtildeLarge_le_binom n j hn (by omega) hj2 ht0 ht1
    dsimp only at hbin
    -- Bound `C(K0 + j + 1, 2*j + 1) = C(K0 + j + 1, K0 - j) ≤ (9/8)^(K0 + j + 1) * 8^(K0 - j)` via binomial theorem!
    have hsym : Nat.choose (K0 + j + 1) (2 * j + 1) = Nat.choose (K0 + j + 1) (K0 - j) := by
      have h := Nat.choose_symm (show 2 * j + 1 ≤ K0 + j + 1 by omega)
      rw [show K0 + j + 1 - (2 * j + 1) = K0 - j by omega] at h
      exact h.symm
    have hbinom_term : (1 / 8 : ℝ) ^ (K0 - j) * (Nat.choose (K0 + j + 1) (K0 - j) : ℝ) ≤
        (9 / 8 : ℝ) ^ (K0 + j + 1) := by
      rw [show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, add_pow]
      have hmem : K0 - j ∈ range (K0 + j + 1 + 1) := mem_range.mpr (by omega)
      have hle := single_le_sum (f := fun i => (1 / 8 : ℝ) ^ i * (1 : ℝ) ^ (K0 + j + 1 - i) * (Nat.choose (K0 + j + 1) i : ℝ))
        (fun i _ => by positivity) hmem
      simpa only [one_pow, mul_one] using hle
    have hch_ub : (Nat.choose (K0 + j + 1) (2 * j + 1) : ℝ) ≤ (9 / 8 : ℝ) ^ (K0 + j + 1) * (8 : ℝ) ^ (K0 - j) := by
      rw [hsym]
      have hm := mul_le_mul_of_nonneg_left hbinom_term (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ (K0 - j))
      have hcan : (8 : ℝ) ^ (K0 - j) * ((1 / 8 : ℝ) ^ (K0 - j) * (Nat.choose (K0 + j + 1) (K0 - j) : ℝ)) =
          (Nat.choose (K0 + j + 1) (K0 - j) : ℝ) := by
        rw [← mul_assoc, ← mul_pow, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_pow, one_mul]
      linarith
    have h98_le : (9 / 8 : ℝ) ^ (K0 + j + 1) ≤ (9 / 8 : ℝ) ^ (2 * K0 + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hK0_le : K0 ≤ 2 * j1 + 2 := by omega
    have h81_le : (81 / 8 : ℝ) ^ K0 ≤ (81 / 8 : ℝ) ^ (2 * j1 + 2) :=
      pow_le_pow_right₀ (by norm_num) hK0_le
    have hpow8_comb : (8 : ℝ) ^ (j - j1) * (8 : ℝ) ^ (K0 - j) * (8 : ℝ) ^ j1 = (8 : ℝ) ^ K0 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hcoef_le :
        (1 / (27 : ℝ) ^ j1) * (8 : ℝ) ^ (j - j1) * (Nat.choose (K0 + j + 1) (2 * j + 1) : ℝ) ≤
          120 * (1 / 2 : ℝ) ^ j1 := by
      calc (1 / (27 : ℝ) ^ j1) * (8 : ℝ) ^ (j - j1) * (Nat.choose (K0 + j + 1) (2 * j + 1) : ℝ)
          ≤ (1 / (27 : ℝ) ^ j1) * (8 : ℝ) ^ (j - j1) * ((9 / 8 : ℝ) ^ (K0 + j + 1) * (8 : ℝ) ^ (K0 - j)) :=
            mul_le_mul_of_nonneg_left hch_ub (by positivity)
        _ ≤ (1 / (27 : ℝ) ^ j1) * (8 : ℝ) ^ (j - j1) * ((9 / 8 : ℝ) ^ (2 * K0 + 1) * (8 : ℝ) ^ (K0 - j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h98_le (by positivity)) (by positivity)
        _ = (9 / 8 : ℝ) * (81 / 8 : ℝ) ^ K0 / (216 : ℝ) ^ j1 := by
            have h98_sq : (9 / 8 : ℝ) ^ (2 * K0 + 1) = (9 / 8 : ℝ) * (81 / 64 : ℝ) ^ K0 := by
              rw [pow_succ', pow_mul]; norm_num
            have h81_eq : (81 / 64 : ℝ) ^ K0 * (8 : ℝ) ^ K0 = (81 / 8 : ℝ) ^ K0 := by
              rw [← mul_pow]; norm_num
            have h216 : (216 : ℝ) ^ j1 = (27 : ℝ) ^ j1 * (8 : ℝ) ^ j1 := by rw [← mul_pow]; norm_num
            rw [h98_sq, h216, ← h81_eq, ← hpow8_comb]
            have : (27 : ℝ) ^ j1 ≠ 0 := by positivity
            have : (8 : ℝ) ^ j1 ≠ 0 := by positivity
            field_simp
        _ ≤ (9 / 8 : ℝ) * (81 / 8 : ℝ) ^ (2 * j1 + 2) / (216 : ℝ) ^ j1 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h81_le (by norm_num)) (by positivity)
        _ = ((9 / 8 : ℝ) * (81 / 8 : ℝ) ^ 2) * (6561 / 13824 : ℝ) ^ j1 := by
            have h81_sq : (81 / 8 : ℝ) ^ (2 * j1 + 2) = (81 / 8 : ℝ) ^ 2 * (6561 / 64 : ℝ) ^ j1 := by
              rw [pow_add, pow_mul, mul_comm]; norm_num
            have hpow_div : (6561 / 64 : ℝ) ^ j1 / (216 : ℝ) ^ j1 = (6561 / 13824 : ℝ) ^ j1 := by
              rw [← div_pow]; congr 1; norm_num
            rw [h81_sq]
            calc (9 / 8 : ℝ) * ((81 / 8 : ℝ) ^ 2 * (6561 / 64 : ℝ) ^ j1) / (216 : ℝ) ^ j1
                = ((9 / 8 : ℝ) * (81 / 8 : ℝ) ^ 2) * ((6561 / 64 : ℝ) ^ j1 / (216 : ℝ) ^ j1) := by ring
              _ = ((9 / 8 : ℝ) * (81 / 8 : ℝ) ^ 2) * (6561 / 13824 : ℝ) ^ j1 := by rw [hpow_div]
        _ ≤ 120 * (1 / 2 : ℝ) ^ j1 :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) j1) (by positivity) (by norm_num)
    exact le_trans hbin (mul_le_mul_of_nonneg_right hcoef_le (le_of_lt (P0R_pos n ht0)))
  rcases lt_or_eq_of_le hr1 with hlt | rfl
  · exact hopen r hr0 hlt
  · exact le_at_one_of_Ioo (a := 0) (by norm_num) (continuous_Dtilde n j)
      (continuous_const.mul (continuous_P0R n)) hopen

private lemma Etilde_large_le_two_Dtilde (n j : ℕ) (hj1 : (n - 2) / 6 < j) (hj2 : 3 * j + 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Etilde n j r ≤ 2 * Dtilde n j r := by
  unfold Etilde Dtilde
  rw [if_pos hj2, if_neg (by omega : ¬ j ≤ (n - 2) / 6), if_pos hj2, if_neg (by omega : ¬ j ≤ (n - 2) / 6)]
  have hmem : 3 * j + 1 ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k) :=
    mem_filter.mpr ⟨mem_Ico.mpr (by omega), by omega⟩
  have hpeel :
      ∏ k ∈ (Ico (n - 3 * j) (3 * j + 2)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) =
        (1 + r ^ (3 * j + 1)) *
        ∏ k ∈ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) := by
    rw [← mul_prod_erase _ _ hmem]
    congr 2; ext k; simp only [mem_erase, mem_filter, mem_Ico]; omega
  rw [hpeel]
  have hfac : 1 + r ≤ 2 * (1 + r ^ (3 * j + 1)) := by linarith [pow_nonneg (le_of_lt hr0) (3 * j + 1)]
  have hnn : 0 ≤ r ^ (3 * j ^ 2 + 3 * j) *
      aeval r (qBinom3 ((n - 1) / 3 + j + 1) (2 * j + 1)) *
      (∏ k ∈ Ico ((n - 1) / 3 + j + 2) (n - j), (1 + r ^ (3 * k))) *
      (∏ k ∈ (Ico (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr0) _)
      (aeval_nonneg_of_coeff_nonneg _ (qBinom3_coeff_nonneg _ _) (le_of_lt hr0)))
      (prod_nonneg fun _ _ => by positivity)) (prod_nonneg fun _ _ => by positivity)
  have hmul := mul_le_mul_of_nonneg_right hfac hnn
  linarith

private lemma Ftilde_border_le (n j : ℕ) (hn : 7000 < n) (hbd : 3 * j + 1 = n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Ftilde n j r ≤ 2 * (1 / 3 : ℝ) ^ j * P0R n r := by
  unfold Ftilde
  rw [if_neg (by omega : ¬ 3 * j + 2 ≤ n), if_pos hbd]
  have h1mem : 1 ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k) :=
    mem_filter.mpr ⟨mem_Ico.mpr (by omega), by decide⟩
  have hpeel :
      ∏ k ∈ (Ico 1 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) =
        (1 + r) * ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) := by
    rw [← mul_prod_erase _ _ h1mem, pow_one]
    congr 2; ext k; simp only [mem_erase, mem_filter, mem_Ico]; omega
  rw [hpeel]
  -- Split `P0R n r` into `3 ∣ k` and `¬ 3 ∣ k`!
  have hP0_split : P0R n r =
      (∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => 3 ∣ k), (1 + r ^ k + r ^ (2 * k))) *
      (∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k + r ^ (2 * k))) := by
    unfold P0R; rw [← hbd, prod_filter_mul_prod_filter_not]
  have hndvd_le :
      ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k) ≤
        ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k + r ^ (2 * k)) :=
    prod_le_prod (fun _ _ => by positivity) (fun k _ => by linarith [pow_nonneg (le_of_lt hr0) (2 * k)])
  -- For `3 ∣ k` (`k = 3*m`, `m ∈ Icc 1 j`): `3 * r ^ (3*m) ≤ 1 + r^(3*m) + r^(6*m)`!
  have hdvd_ge :
      (3 : ℝ) ^ j * r ^ (∑ m ∈ Icc 1 j, 3 * m) ≤
        ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => 3 ∣ k), (1 + r ^ k + r ^ (2 * k)) := by
    have hbij : ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => 3 ∣ k), (1 + r ^ k + r ^ (2 * k)) =
        ∏ m ∈ Icc 1 j, (1 + r ^ (3 * m) + r ^ (2 * (3 * m))) := by
      apply prod_bij (fun k _ => k / 3)
      · intro k hk; rw [mem_filter, mem_Ico] at hk; rw [mem_Icc]; omega
      · intro k1 hk1 k2 hk2 h; rw [mem_filter] at hk1 hk2; omega
      · intro m hm; rw [mem_Icc] at hm
        exact ⟨3 * m, mem_filter.mpr ⟨mem_Ico.mpr (by omega), ⟨m, rfl⟩⟩, by omega⟩
      · intro k hk; rw [mem_filter] at hk; congr 2 <;> congr 1 <;> omega
    rw [hbij]
    calc (3 : ℝ) ^ j * r ^ (∑ m ∈ Icc 1 j, 3 * m)
        = (∏ _m ∈ Icc 1 j, (3 : ℝ)) * (∏ m ∈ Icc 1 j, r ^ (3 * m)) := by
            rw [prod_const, Nat.card_Icc, show j + 1 - 1 = j by omega, prod_pow_eq_pow_sum]
      _ = ∏ m ∈ Icc 1 j, (3 * r ^ (3 * m)) := (prod_mul_distrib).symm
      _ ≤ ∏ m ∈ Icc 1 j, (1 + r ^ (3 * m) + r ^ (2 * (3 * m))) :=
          prod_le_prod (fun _ _ => by positivity) (fun m _ => by
            have hsq : r ^ (2 * (3 * m)) = (r ^ (3 * m)) ^ 2 := by rw [← pow_mul, mul_comm]
            rw [hsq]; nlinarith [sq_nonneg (1 - r ^ (3 * m))])
  have hexp_le : ∑ m ∈ Icc 1 j, 3 * m ≤ 3 * j ^ 2 - 2 := by
    have hsum : ∀ M : ℕ, 2 * ∑ m ∈ Icc 1 M, 3 * m = 3 * M * (M + 1) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext x; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp)]
        linarith
    have h1 := hsum j
    have hj_ge : 2 ≤ j := by omega
    have h2 : 3 * j * (j + 1) + 4 ≤ 6 * j ^ 2 := by nlinarith
    omega
  have hrpow_le : r ^ (3 * j ^ 2 - 2) ≤ r ^ (∑ m ∈ Icc 1 j, 3 * m) := by
    conv_lhs => rw [show 3 * j ^ 2 - 2 = (∑ m ∈ Icc 1 j, 3 * m) + (3 * j ^ 2 - 2 - ∑ m ∈ Icc 1 j, 3 * m) by omega, pow_add]
    calc r ^ (∑ m ∈ Icc 1 j, 3 * m) * r ^ (3 * j ^ 2 - 2 - ∑ m ∈ Icc 1 j, 3 * m)
        ≤ r ^ (∑ m ∈ Icc 1 j, 3 * m) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hr0) hr1) (pow_nonneg (le_of_lt hr0) _)
      _ = r ^ (∑ m ∈ Icc 1 j, 3 * m) := mul_one _
  have hmul :
      (3 : ℝ) ^ j * (r ^ (3 * j ^ 2 - 2) * ((1 + r) * ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))) ≤
        2 * P0R n r := by
    rw [hP0_split]
    have h1 : (3 : ℝ) ^ j * r ^ (3 * j ^ 2 - 2) ≤
        ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => 3 ∣ k), (1 + r ^ k + r ^ (2 * k)) :=
      le_trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hdvd_ge
    have h2 := mul_le_mul h1 hndvd_le (prod_nonneg fun _ _ => by positivity)
      (prod_nonneg fun _ _ => by positivity)
    have h3 : (1 + r) * ((3 : ℝ) ^ j * r ^ (3 * j ^ 2 - 2) *
          ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)) ≤
        2 * ((∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => 3 ∣ k), (1 + r ^ k + r ^ (2 * k))) *
          (∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k + r ^ (2 * k)))) :=
      mul_le_mul (by linarith) h2 (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)) (by norm_num)
    linarith
  have h3j : (0 : ℝ) < (3 : ℝ) ^ j := by positivity
  calc r ^ (3 * j ^ 2 - 2) * ((1 + r) * ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k))
      = ((3 : ℝ) ^ j * (r ^ (3 * j ^ 2 - 2) * ((1 + r) * ∏ k ∈ (Ico 2 (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 + r ^ k)))) / (3 : ℝ) ^ j := by
          field_simp [ne_of_gt h3j]
    _ ≤ (2 * P0R n r) / (3 : ℝ) ^ j := div_le_div_of_nonneg_right hmul (le_of_lt h3j)
    _ = 2 * (1 / 3 : ℝ) ^ j * P0R n r := by rw [one_div_pow]; ring

private lemma Etilde_border_le (n j : ℕ) (hn : 7000 < n) (hbd : 3 * j + 1 = n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Etilde n j r ≤ 2 * (1 / 3 : ℝ) ^ j * P0R n r := by
  have hle : Etilde n j r ≤ Ftilde n j r := by
    unfold Etilde Ftilde
    rw [if_neg (by omega : ¬ 3 * j + 2 ≤ n), if_pos hbd, if_neg (by omega : ¬ 3 * j + 2 ≤ n), if_pos hbd]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
    conv_lhs => rw [show 3 * j ^ 2 + 3 * j = (3 * j ^ 2 - 2) + (3 * j + 2) by
      have : 2 ≤ 3 * j ^ 2 := by nlinarith
      omega, pow_add]
    calc r ^ (3 * j ^ 2 - 2) * r ^ (3 * j + 2) ≤ r ^ (3 * j ^ 2 - 2) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hr0) hr1) (pow_nonneg (le_of_lt hr0) _)
      _ = r ^ (3 * j ^ 2 - 2) := mul_one _
  exact le_trans hle (Ftilde_border_le n j hn hbd hr0 hr1)

-- === Part 6: Section 10 Remainder Bounds (`eps_3`) ===

private lemma M_factor_le (n : ℕ) :
    Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) ≤ (119 / 100 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq : 2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3) ≤ ((119 / 100 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn]
    have hc : 2 * Real.pi * (2 / 9 : ℝ) ≤ (119 / 100 : ℝ) ^ 2 := by linarith
    have hn3 : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg hn 3
    have := mul_le_mul_of_nonneg_right hc hn3
    linarith
  calc Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3))
      ≤ Real.sqrt (((119 / 100 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (119 / 100 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) := Real.sqrt_sq (by positivity)

private lemma pow_two_ge_poly (m : ℕ) (hm : 100 ≤ m) :
    10 ^ 12 * (6 * m + 7) ^ 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ' 2 k]
    have ha : 5 * (6 * (k + 1) + 7) ≤ 6 * (6 * k + 7) := by omega
    have hb : 6 * (6 * (k + 1) + 7) ^ 2 ≤ 10 * (6 * k + 7) ^ 2 := by nlinarith
    have hstep : (6 * (k + 1) + 7) ^ 3 ≤ 2 * (6 * k + 7) ^ 3 := by
      have hm := Nat.mul_le_mul ha hb
      have hL : 5 * (6 * (k + 1) + 7) * (6 * (6 * (k + 1) + 7) ^ 2) = 30 * (6 * (k + 1) + 7) ^ 3 := by ring
      have hR : 6 * (6 * k + 7) * (10 * (6 * k + 7) ^ 2) = 30 * (2 * (6 * k + 7) ^ 3) := by ring
      rw [hL, hR] at hm
      exact Nat.le_of_mul_le_mul_left hm (by decide)
    calc 10 ^ 12 * (6 * (k + 1) + 7) ^ 3 ≤ 10 ^ 12 * (2 * (6 * k + 7) ^ 3) :=
          Nat.mul_le_mul_left _ hstep
      _ = 2 * (10 ^ 12 * (6 * k + 7) ^ 3) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih

private lemma large_j_rem_le (n : ℕ) (hn : 7000 < n) :
    Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) *
      ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ ((n - 2) / 6))) ≤ 1 / 10000 := by
  set j1 := (n - 2) / 6
  have hj1 : 100 ≤ j1 := by omega
  have hn_le : n ≤ 6 * j1 + 7 := by omega
  have hpow : (10 : ℝ) ^ 12 * ((6 * j1 + 7 : ℕ) : ℝ) ^ 3 ≤ (2 : ℝ) ^ j1 := by
    exact_mod_cast pow_two_ge_poly j1 hj1
  have hnR_le : (n : ℝ) ≤ ((6 * j1 + 7 : ℕ) : ℝ) := by exact_mod_cast hn_le
  have hM : Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) ≤ 2 * (n : ℝ) ^ 2 := by
    have h1 := M_factor_le n
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
    have : (119 / 100 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) ≤ (119 / 100 : ℝ) * (n : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  have hinv : (1 / 2 : ℝ) ^ j1 ≤ 1 / ((10 : ℝ) ^ 12 * (n : ℝ) ^ 3) := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hnR_le 3) (by positivity)) hpow
  have hnn : 0 ≤ (n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1) := by positivity
  calc Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) * ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1))
      ≤ (2 * (n : ℝ) ^ 2) * ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) := mul_le_mul_of_nonneg_right hM hnn
    _ = 480 * (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j1 := by ring
    _ ≤ 480 * (n : ℝ) ^ 3 * (1 / ((10 : ℝ) ^ 12 * (n : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 480 / (10 : ℝ) ^ 12 := by
        have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
    _ ≤ 1 / 10000 := by norm_num

private lemma log_lin_le_sqrt (n : ℕ) (hn : 7000 < n) :
    6 * ((Nat.log 2 n : ℕ) : ℝ) + 19 ≤ (11 / 10 : ℝ) * Real.sqrt (n : ℝ) := by
  set L := Nat.log 2 n
  have hL12 : 12 ≤ L := by
    have : Nat.log 2 4096 ≤ L := Nat.log_mono_right (by omega)
    have h4 : Nat.log 2 4096 = 12 := by decide
    omega
  have hsq_le : (6 * (L : ℝ) + 19) ^ 2 ≤ ((11 / 10 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    by_cases h12 : L = 12
    · rw [h12]
      have hnR : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      norm_num; linarith
    · have hL13 : 13 ≤ L := by omega
      have hpow_nat : ∀ k : ℕ, 13 ≤ k → (6 * k + 19) ^ 2 * 100 ≤ 121 * 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ' 2 m]
          have hst : (6 * (m + 1) + 19) ^ 2 ≤ 2 * (6 * m + 19) ^ 2 := by nlinarith
          calc (6 * (m + 1) + 19) ^ 2 * 100 ≤ (2 * (6 * m + 19) ^ 2) * 100 := Nat.mul_le_mul_right 100 hst
            _ = 2 * ((6 * m + 19) ^ 2 * 100) := by ring
            _ ≤ 2 * (121 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
            _ = 121 * (2 * 2 ^ m) := by ring
      have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hnat : (6 * L + 19) ^ 2 * 100 ≤ 121 * n := le_trans (hpow_nat L hL13) (Nat.mul_le_mul_left 121 h2L)
      have hR : (6 * (L : ℝ) + 19) ^ 2 * 100 ≤ 121 * (n : ℝ) := by exact_mod_cast hnat
      linarith
  calc 6 * (L : ℝ) + 19 = Real.sqrt ((6 * (L : ℝ) + 19) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (((11 / 10 : ℝ) * Real.sqrt (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = (11 / 10 : ℝ) * Real.sqrt (n : ℝ) := Real.sqrt_sq (by positivity)

private lemma nat_log2_range (n : ℕ) (hn : 7000 < n) :
    12 ≤ Nat.log 2 n ∧ Nat.log 2 n + 3 ≤ (n - 2) / 6 := by
  have h12 : 12 ≤ Nat.log 2 n := by
    have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    have h4 : Nat.log 2 4096 = 12 := by decide
    omega
  have hind : ∀ k : ℕ, 12 ≤ k → 100 * k ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [pow_succ]; omega
  have h2L : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have := hind (Nat.log 2 n) h12
  exact ⟨h12, by omega⟩

private lemma inv_four_pow_log_succ_le (n : ℕ) (hn : 1 ≤ n) :
    (1 / 4 : ℝ) ^ (Nat.log 2 n + 1) ≤ 1 / (n : ℝ) ^ 2 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hsq : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ (Nat.log 2 n + 1) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast le_of_lt hlt
    calc (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (Nat.log 2 n + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) h1 2
      _ = ((2 : ℝ) ^ 2) ^ (Nat.log 2 n + 1) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (4 : ℝ) ^ (Nat.log 2 n + 1) := by norm_num
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hsq

private lemma rem_D_le (n : ℕ) (hn : 7000 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let jD := Nat.log 2 n
    let K := (n - 1) / 3 + 1
    Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) *
      (∑ j ∈ Ico (jD + 1) K, Dtilde n j r) / P0R n r ≤ 4 / 1000 := by
  intro jD K
  set j1 := (n - 2) / 6
  set M := Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3))
  have hL := nat_log2_range n hn
  have hP0 : 0 < P0R n r := P0R_pos n hr0
  have hsplit : ∑ j ∈ Ico (jD + 1) K, Dtilde n j r =
      (∑ j ∈ Ico (jD + 1) (j1 + 1), Dtilde n j r) + (∑ j ∈ Ico (j1 + 1) K, Dtilde n j r) :=
    (sum_Ico_consecutive (fun j => Dtilde n j r) (by omega) (by omega)).symm
  -- 1. Small-j tail (`jD + 1 .. j1`)
  have hsmall_tail : ∑ j ∈ Ico (jD + 1) (j1 + 1), Dtilde n j r ≤ (4 / 15 : ℝ) / (n : ℝ) ^ 2 * P0R n r := by
    have h1 : ∑ j ∈ Ico (jD + 1) (j1 + 1), Dtilde n j r ≤
        (∑ j ∈ Ico (jD + 1) (j1 + 1), binom3_a j) * P0R n r := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => Dtilde_small_le n j (by omega) (by rw [mem_Ico] at hj; omega) hr0 hr1
    have h2 : ∑ j ∈ Ico (jD + 1) (j1 + 1), binom3_a j ≤ (4 / 3 : ℝ) * binom3_a (jD + 1) := by
      have hrew : ∑ j ∈ Ico (jD + 1) (j1 + 1), binom3_a j =
          ∑ k ∈ range (j1 - jD), binom3_a ((jD + 1) + k) := by
        rw [sum_Ico_shift binom3_a (jD + 1) (j1 + 1) (by omega), show j1 + 1 - (jD + 1) = j1 - jD by omega]
      rw [hrew]
      calc ∑ k ∈ range (j1 - jD), binom3_a ((jD + 1) + k)
          ≤ ∑ k ∈ range (j1 - jD), (1 / 4 : ℝ) ^ k * binom3_a (jD + 1) :=
            sum_le_sum fun k _ => binom3_a_geom (jD + 1) k
        _ = (∑ k ∈ range (j1 - jD), (1 / 4 : ℝ) ^ k) * binom3_a (jD + 1) := (sum_mul _ _ _).symm
        _ ≤ (1 / (1 - 1 / 4 : ℝ)) * binom3_a (jD + 1) :=
            mul_le_mul_of_nonneg_right (sum_geom_le_inv _ (by norm_num) (by norm_num)) (le_of_lt (binom3_a_pos _))
        _ = (4 / 3 : ℝ) * binom3_a (jD + 1) := by ring
    have ha13 : binom3_a (jD + 1) ≤ (1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (jD + 1) := by
      have hg := binom3_a_geom 13 (jD + 1 - 13)
      rw [show 13 + (jD + 1 - 13) = jD + 1 by omega] at hg
      have hb13 := binom3_a_13_15_bounds.1
      have hp : (1 / 4 : ℝ) ^ (jD + 1 - 13) = (1 / 4 : ℝ) ^ (jD + 1) * (4 : ℝ) ^ 13 := by
        conv_rhs => rw [show jD + 1 = 13 + (jD + 1 - 13) by omega, pow_add]
        have hcan : (1 / 4 : ℝ) ^ 13 * (4 : ℝ) ^ 13 = 1 := by rw [← mul_pow]; norm_num
        linear_combination -(1 / 4 : ℝ) ^ (jD + 1 - 13) * hcan
      rw [hp] at hg
      have hmul := mul_le_mul_of_nonneg_left (le_of_lt hb13) (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (jD + 1))
      linarith
    have h4 : (4 / 3 : ℝ) * binom3_a (jD + 1) ≤ (4 / 15 : ℝ) / (n : ℝ) ^ 2 := by
      have hinv := inv_four_pow_log_succ_le n (by omega)
      calc (4 / 3 : ℝ) * binom3_a (jD + 1) ≤ (4 / 3 : ℝ) * ((1 / 5 : ℝ) * (1 / 4 : ℝ) ^ (jD + 1)) :=
            mul_le_mul_of_nonneg_left ha13 (by norm_num)
        _ = (4 / 15 : ℝ) * (1 / 4 : ℝ) ^ (jD + 1) := by ring
        _ ≤ (4 / 15 : ℝ) * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
        _ = (4 / 15 : ℝ) / (n : ℝ) ^ 2 := by ring
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_trans h2 h4) (le_of_lt hP0))
  -- 2. Large-j tail (`j1 + 1 .. K`)
  have hlarge_tail : ∑ j ∈ Ico (j1 + 1) K, Dtilde n j r ≤ ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) * P0R n r := by
    have hterm : ∀ j ∈ Ico (j1 + 1) K, Dtilde n j r ≤ 240 * (1 / 2 : ℝ) ^ j1 * P0R n r := fun j hj => by
      rw [mem_Ico] at hj
      by_cases h32 : 3 * j + 2 ≤ n
      · have h := Dtilde_large_le_pow_half n j hn (by omega) h32 hr0 hr1
        have : 0 ≤ (1 / 2 : ℝ) ^ j1 * P0R n r := by positivity
        linarith
      · unfold Dtilde; rw [if_neg h32]; positivity
    calc ∑ j ∈ Ico (j1 + 1) K, Dtilde n j r
        ≤ ∑ _j ∈ Ico (j1 + 1) K, (240 * (1 / 2 : ℝ) ^ j1 * P0R n r) := sum_le_sum hterm
      _ = ((K - (j1 + 1) : ℕ) : ℝ) * (240 * (1 / 2 : ℝ) ^ j1 * P0R n r) := by simp
      _ ≤ (n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1 * P0R n r) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show K - (j1 + 1) ≤ n by omega)) (by positivity)
      _ = ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) * P0R n r := by ring
  -- Combine both!
  rw [div_le_iff₀ hP0, hsplit, mul_add]
  have hM1 : M * ((4 / 15 : ℝ) / (n : ℝ) ^ 2) ≤ 39 / 10000 := by
    have hsq83 : (83 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
      have hnR : (7000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    calc M * ((4 / 15 : ℝ) / (n : ℝ) ^ 2)
        ≤ ((119 / 100 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) * ((4 / 15 : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (M_factor_le n) (by positivity)
      _ = (119 / 100 : ℝ) * (4 / 15 : ℝ) / Real.sqrt (n : ℝ) := by
          have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
          rw [eq_div_iff (ne_of_gt hsq_pos)]
          calc ((119 / 100 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) * ((4 / 15 : ℝ) / (n : ℝ) ^ 2) * Real.sqrt (n : ℝ)
              = (119 / 100 : ℝ) * (4 / 15 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) ^ 2 / (n : ℝ) ^ 2) := by ring
            _ = (119 / 100 : ℝ) * (4 / 15 : ℝ) * ((n : ℝ) * (n : ℝ) / (n : ℝ) ^ 2) := by rw [hsqn]
            _ = (119 / 100 : ℝ) * (4 / 15 : ℝ) := by rw [← sq, div_self (pow_ne_zero 2 (ne_of_gt hn_pos)), mul_one]
      _ ≤ (119 / 100 : ℝ) * (4 / 15 : ℝ) / 83 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq83
      _ ≤ 39 / 10000 := by norm_num
  have hM2 : M * ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) ≤ 1 / 10000 := large_j_rem_le n hn
  have hA : M * ∑ j ∈ Ico (jD + 1) (j1 + 1), Dtilde n j r ≤ (39 / 10000 : ℝ) * P0R n r := by
    calc M * ∑ j ∈ Ico (jD + 1) (j1 + 1), Dtilde n j r
        ≤ M * ((4 / 15 : ℝ) / (n : ℝ) ^ 2 * P0R n r) := mul_le_mul_of_nonneg_left hsmall_tail (Real.sqrt_nonneg _)
      _ = (M * ((4 / 15 : ℝ) / (n : ℝ) ^ 2)) * P0R n r := by ring
      _ ≤ (39 / 10000 : ℝ) * P0R n r := mul_le_mul_of_nonneg_right hM1 (le_of_lt hP0)
  have hB : M * ∑ j ∈ Ico (j1 + 1) K, Dtilde n j r ≤ (1 / 10000 : ℝ) * P0R n r := by
    calc M * ∑ j ∈ Ico (j1 + 1) K, Dtilde n j r
        ≤ M * (((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) * P0R n r) := mul_le_mul_of_nonneg_left hlarge_tail (Real.sqrt_nonneg _)
      _ = (M * ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1))) * P0R n r := by ring
      _ ≤ (1 / 10000 : ℝ) * P0R n r := mul_le_mul_of_nonneg_right hM2 (le_of_lt hP0)
  linarith

private lemma rem_EF_le (n : ℕ) (hn : 7000 < n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (G : ℕ → ℝ)
    (hG_small : ∀ j, Nat.log 2 n + 3 ≤ j → j ≤ (n - 2) / 6 → G j ≤ Etilde n j r)
    (hG_large : ∀ j, (n - 2) / 6 < j → 3 * j + 2 ≤ n → G j ≤ 2 * Dtilde n j r)
    (hG_border : ∀ j, 3 * j + 1 = n → G j ≤ 2 * (1 / 3 : ℝ) ^ j * P0R n r)
    (hG_zero : ∀ j, ¬ 3 * j + 1 ≤ n → G j ≤ 0) :
    let jE := Nat.log 2 n + 2
    let K := (n - 1) / 3 + 1
    Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3)) *
      (∑ j ∈ Ico (jE + 1) K, G j) / P0R n r ≤ 50 / 1000 := by
  intro jE K
  set L := Nat.log 2 n
  set j1 := (n - 2) / 6
  set M := Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3))
  have hL := nat_log2_range n hn
  have hP0 : 0 < P0R n r := P0R_pos n hr0
  have hsplit : ∑ j ∈ Ico (jE + 1) K, G j =
      (∑ j ∈ Ico (L + 3) (j1 + 1), G j) + (∑ j ∈ Ico (j1 + 1) K, G j) := by
    rw [show jE + 1 = L + 3 by omega]
    exact (sum_Ico_consecutive G (by omega) (by omega)).symm
  -- 1. Small-j tail (`L + 3 .. j1`, all `j ≥ 15`)
  let b : ℕ → ℝ := fun j => 2 * (6 * (j : ℝ) + 1) * binom3_a j
  have hb_nn : ∀ j, 0 ≤ b j := fun j => mul_nonneg (by positivity) (le_of_lt (binom3_a_pos j))
  have hb_step : ∀ j, 15 ≤ j → b (j + 1) ≤ (27 / 100 : ℝ) * b j := fun j hj => by
    dsimp only [b]
    have h1 := binom3_a_step_le_quarter j
    have h2 : (6 * ((j + 1 : ℕ) : ℝ) + 1) ≤ (108 / 100 : ℝ) * (6 * (j : ℝ) + 1) := by
      have hjR : (15 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      push_cast; linarith
    have hmul := mul_le_mul h2 h1 (le_of_lt (binom3_a_pos (j + 1))) (by positivity)
    linarith
  have hb_geom : ∀ k : ℕ, b ((L + 3) + k) ≤ (27 / 100 : ℝ) ^ k * b (L + 3) := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [show (L + 3) + (m + 1) = ((L + 3) + m) + 1 by omega, pow_succ]
      calc b (((L + 3) + m) + 1) ≤ (27 / 100 : ℝ) * b ((L + 3) + m) := hb_step _ (by omega)
        _ ≤ (27 / 100 : ℝ) * ((27 / 100 : ℝ) ^ m * b (L + 3)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (27 / 100 : ℝ) ^ m * (27 / 100 : ℝ) * b (L + 3) := by ring
  have hsmall_tail : ∑ j ∈ Ico (L + 3) (j1 + 1), G j ≤
      ((100 / 73 : ℝ) * 2 * (6 * (L : ℝ) + 19) * (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2)) * P0R n r := by
    have h1 : ∑ j ∈ Ico (L + 3) (j1 + 1), G j ≤ (∑ j ∈ Ico (L + 3) (j1 + 1), b j) * P0R n r := by
      rw [sum_mul]
      apply sum_le_sum; intro j hj
      rw [mem_Ico] at hj
      exact le_trans (hG_small j hj.1 (by omega)) (Etilde_small_ge4 n j (by omega) (by omega) (by omega) hr0 hr1)
    have h2 : ∑ j ∈ Ico (L + 3) (j1 + 1), b j ≤ (100 / 73 : ℝ) * b (L + 3) := by
      have hrew : ∑ j ∈ Ico (L + 3) (j1 + 1), b j = ∑ k ∈ range (j1 + 1 - (L + 3)), b ((L + 3) + k) :=
        sum_Ico_shift b (L + 3) (j1 + 1) (by omega)
      rw [hrew]
      calc ∑ k ∈ range (j1 + 1 - (L + 3)), b ((L + 3) + k)
          ≤ ∑ k ∈ range (j1 + 1 - (L + 3)), (27 / 100 : ℝ) ^ k * b (L + 3) := sum_le_sum fun k _ => hb_geom k
        _ = (∑ k ∈ range (j1 + 1 - (L + 3)), (27 / 100 : ℝ) ^ k) * b (L + 3) := (sum_mul _ _ _).symm
        _ ≤ (1 / (1 - 27 / 100 : ℝ)) * b (L + 3) :=
            mul_le_mul_of_nonneg_right (sum_geom_le_inv _ (by norm_num) (by norm_num)) (hb_nn _)
        _ = (100 / 73 : ℝ) * b (L + 3) := by ring
    have ha15 : binom3_a (L + 3) ≤ (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2) := by
      have hg := binom3_a_geom 15 (L + 3 - 15)
      rw [show 15 + (L + 3 - 15) = L + 3 by omega] at hg
      have hb15 := binom3_a_13_15_bounds.2
      have hp : (1 / 4 : ℝ) ^ (L + 3 - 15) = (1 / 4 : ℝ) ^ (L + 3) * (4 : ℝ) ^ 15 := by
        conv_rhs => rw [show L + 3 = 15 + (L + 3 - 15) by omega, pow_add]
        have hcan : (1 / 4 : ℝ) ^ 15 * (4 : ℝ) ^ 15 = 1 := by rw [← mul_pow]; norm_num
        linear_combination -(1 / 4 : ℝ) ^ (L + 3 - 15) * hcan
      rw [hp] at hg
      have h4_le : (1 / 4 : ℝ) ^ (L + 3) ≤ 1 / (16 * (n : ℝ) ^ 2) := by
        rw [show L + 3 = (L + 1) + 2 by omega, pow_add]
        have hinv := inv_four_pow_log_succ_le n (by omega)
        calc (1 / 4 : ℝ) ^ (L + 1) * (1 / 4 : ℝ) ^ 2
            ≤ (1 / (n : ℝ) ^ 2) * (1 / 4 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hinv (by norm_num)
          _ = 1 / (16 * (n : ℝ) ^ 2) := by ring
      have h1' : binom3_a (L + 3) ≤ (19 / 100 : ℝ) * (1 / 4 : ℝ) ^ (L + 3) := by
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hb15) (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (L + 3))
        linarith
      calc binom3_a (L + 3) ≤ (19 / 100 : ℝ) * (1 / 4 : ℝ) ^ (L + 3) := h1'
        _ ≤ (19 / 100 : ℝ) * (1 / (16 * (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left h4_le (by norm_num)
        _ = (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2) := by ring
    have hb_ub : (100 / 73 : ℝ) * b (L + 3) ≤
        (100 / 73 : ℝ) * 2 * (6 * (L : ℝ) + 19) * (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2) := by
      dsimp only [b]
      have h6 : 6 * ((L + 3 : ℕ) : ℝ) + 1 = 6 * (L : ℝ) + 19 := by push_cast; ring
      rw [h6]
      have hmul := mul_le_mul_of_nonneg_left ha15 (by positivity : (0 : ℝ) ≤ (100 / 73 : ℝ) * (2 * (6 * (L : ℝ) + 19)))
      have hL1 : (100 / 73 : ℝ) * (2 * (6 * (L : ℝ) + 19) * binom3_a (L + 3)) =
          (100 / 73 : ℝ) * (2 * (6 * (L : ℝ) + 19)) * binom3_a (L + 3) := by ring
      have hR1 : (100 / 73 : ℝ) * (2 * (6 * (L : ℝ) + 19)) * ((19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2)) =
          (100 / 73 : ℝ) * 2 * (6 * (L : ℝ) + 19) * (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2) := by ring
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right (le_trans h2 hb_ub) (le_of_lt hP0))
  -- 2. Large-j + borderline tail (`j1 + 1 .. K`)
  have hlarge_tail : ∑ j ∈ Ico (j1 + 1) K, G j ≤ ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) * P0R n r := by
    have hterm : ∀ j ∈ Ico (j1 + 1) K, G j ≤ 240 * (1 / 2 : ℝ) ^ j1 * P0R n r := fun j hj => by
      rw [mem_Ico] at hj
      by_cases h32 : 3 * j + 2 ≤ n
      · have h1 := hG_large j (by omega) h32
        have h2 := Dtilde_large_le_pow_half n j hn (by omega) h32 hr0 hr1
        linarith
      · by_cases h31 : 3 * j + 1 = n
        · have h1 := hG_border j h31
          have hpow : (1 / 3 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j1 := by
            calc (1 / 3 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
              _ ≤ (1 / 2 : ℝ) ^ j1 := by
                  conv_lhs => rw [show j = j1 + (j - j1) by omega, pow_add]
                  calc (1 / 2 : ℝ) ^ j1 * (1 / 2 : ℝ) ^ (j - j1) ≤ (1 / 2 : ℝ) ^ j1 * 1 :=
                        mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
                    _ = (1 / 2 : ℝ) ^ j1 := mul_one _
          have h2 : 2 * (1 / 3 : ℝ) ^ j * P0R n r ≤ 240 * (1 / 2 : ℝ) ^ j1 * P0R n r := by
            have := mul_le_mul_of_nonneg_right hpow (le_of_lt hP0)
            have : 0 ≤ (1 / 2 : ℝ) ^ j1 * P0R n r := by positivity
            linarith
          exact le_trans h1 h2
        · exact le_trans (hG_zero j (by omega)) (by positivity)
    calc ∑ j ∈ Ico (j1 + 1) K, G j
        ≤ ∑ _j ∈ Ico (j1 + 1) K, (240 * (1 / 2 : ℝ) ^ j1 * P0R n r) := sum_le_sum hterm
      _ = ((K - (j1 + 1) : ℕ) : ℝ) * (240 * (1 / 2 : ℝ) ^ j1 * P0R n r) := by simp
      _ ≤ (n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1 * P0R n r) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show K - (j1 + 1) ≤ n by omega)) (by positivity)
      _ = ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) * P0R n r := by ring
  -- Combine both!
  rw [div_le_iff₀ hP0, hsplit, mul_add]
  have hM1 : M * ((100 / 73 : ℝ) * 2 * (6 * (L : ℝ) + 19) * (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2)) ≤ 49 / 1000 := by
    have hlog := log_lin_le_sqrt n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc M * ((100 / 73 : ℝ) * 2 * (6 * (L : ℝ) + 19) * (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2))
        ≤ ((119 / 100 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ)) *
          ((100 / 73 : ℝ) * 2 * ((11 / 10 : ℝ) * Real.sqrt (n : ℝ)) * (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2)) := by
            apply mul_le_mul (M_factor_le n) _ (by positivity) (by positivity)
            gcongr
      _ = ((119 / 100 : ℝ) * (100 / 73 : ℝ) * 2 * (11 / 10 : ℝ) * (19 / 100 : ℝ) / 16) *
          (((n : ℝ) * (Real.sqrt (n : ℝ) ^ 2)) / (n : ℝ) ^ 2) := by ring
      _ = (119 / 100 : ℝ) * (100 / 73 : ℝ) * 2 * (11 / 10 : ℝ) * (19 / 100 : ℝ) / 16 := by
          rw [Real.sq_sqrt (le_of_lt hn_pos), ← sq, div_self (ne_of_gt (sq_pos_of_pos hn_pos)), mul_one]
      _ ≤ 49 / 1000 := by norm_num
  have hM2 : M * ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) ≤ 1 / 1000 :=
    le_trans (large_j_rem_le n hn) (by norm_num)
  have hA : M * ∑ j ∈ Ico (L + 3) (j1 + 1), G j ≤ (49 / 1000 : ℝ) * P0R n r := by
    calc M * ∑ j ∈ Ico (L + 3) (j1 + 1), G j
        ≤ M * (((100 / 73 : ℝ) * 2 * (6 * (L : ℝ) + 19) * (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2)) * P0R n r) :=
          mul_le_mul_of_nonneg_left hsmall_tail (Real.sqrt_nonneg _)
      _ = (M * ((100 / 73 : ℝ) * 2 * (6 * (L : ℝ) + 19) * (19 / 100 : ℝ) / (16 * (n : ℝ) ^ 2))) * P0R n r := by ring
      _ ≤ (49 / 1000 : ℝ) * P0R n r := mul_le_mul_of_nonneg_right hM1 (le_of_lt hP0)
  have hB : M * ∑ j ∈ Ico (j1 + 1) K, G j ≤ (1 / 1000 : ℝ) * P0R n r := by
    calc M * ∑ j ∈ Ico (j1 + 1) K, G j
        ≤ M * (((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1)) * P0R n r) :=
          mul_le_mul_of_nonneg_left hlarge_tail (Real.sqrt_nonneg _)
      _ = (M * ((n : ℝ) * (240 * (1 / 2 : ℝ) ^ j1))) * P0R n r := by ring
      _ ≤ (1 / 1000 : ℝ) * P0R n r := mul_le_mul_of_nonneg_right hM2 (le_of_lt hP0)
  linarith

lemma sec10_all_bounds (n : ℕ) (hn : 7000 < n) (r θ : ℝ) (hr0 : WangMod2.r0 n < r) (hr1 : r ≤ 1) :
    let jD := Nat.log 2 n
    let jE := jD + 2
    let K := (n - 1) / 3 + 1
    let P0 : ℂ → ℂ := fun q => ∏ k ∈ Ico 2 n, (1 + q ^ k + q ^ (2 * k))
    let q : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    let T (j0 : ℕ) := ∏ k ∈ Ico (3 * j0 + 2) (n - 3 * j0), ‖(1 : ℂ) + q ^ k + q ^ (2 * k)‖ / (1 + r ^ k + r ^ (2 * k))
    let M := Real.sqrt (2 * Real.pi * ((2 / 9 : ℝ) * (n : ℝ) ^ 3))
    (∑ j ∈ Ico 0 (jD + 1), ‖aeval q (polyDnj n j)‖ ≤ 1185 / 1000 * ‖P0 (r : ℂ)‖ * T jD) ∧
    (∑ j ∈ Ico 0 (jE + 1), ‖aeval q (polyEnj n j)‖ ≤ 144 / 100 * ‖P0 (r : ℂ)‖ * T jE) ∧
    (M * (∑ j ∈ Ico (jD + 1) K, ‖aeval q (polyDnj n j)‖) / ‖P0 (r : ℂ)‖ ≤ 4 / 1000) ∧
    (M * (∑ j ∈ Ico (jE + 1) K, ‖aeval q (polyEnj n j)‖) / ‖P0 (r : ℂ)‖ ≤ 50 / 1000) ∧
    (M * (∑ j ∈ Ico (jE + 1) K, ‖aeval q (polyFnj n j)‖) / ‖P0 (r : ℂ)‖ ≤ 50 / 1000) := by
  intro jD jE K P0 q T M
  have hrpos : 0 < r := lt_trans (WangMod2.r0_pos n) hr0
  have hL := nat_log2_range n hn
  have hqnorm : ‖q‖ = r := by
    dsimp only [q]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpos), mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hP0_norm : ‖P0 (r : ℂ)‖ = P0R n r := by
    have heq : P0 (r : ℂ) = ((P0R n r : ℝ) : ℂ) := by dsimp only [P0, P0R]; push_cast; rfl
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (P0R_pos n hrpos))]
  rw [hP0_norm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc ∑ j ∈ Ico 0 (jD + 1), ‖aeval q (polyDnj n j)‖
        ≤ ∑ j ∈ Ico 0 (jD + 1), Dtilde n j r * T jD :=
          sum_le_sum fun j hj => norm_aeval_polyDnj_le_T n j jD (by rw [mem_Ico] at hj; omega) (by omega) (by omega) hrpos hqnorm
      _ = (∑ j ∈ Ico 0 (jD + 1), Dtilde n j r) * T jD := (sum_mul _ _ _).symm
      _ ≤ (1185 / 1000 * P0R n r) * T jD :=
          mul_le_mul_of_nonneg_right (sum_smallJ_Dtilde_le n jD (by omega) (by omega) hrpos hr1)
            (T_fac_nonneg n jD (le_of_lt hrpos) q)
  · calc ∑ j ∈ Ico 0 (jE + 1), ‖aeval q (polyEnj n j)‖
        ≤ ∑ j ∈ Ico 0 (jE + 1), Etilde n j r * T jE :=
          sum_le_sum fun j hj => norm_aeval_polyEnj_le_T n j jE (by rw [mem_Ico] at hj; omega) (by omega) (by omega) hrpos hr1 hqnorm
      _ = (∑ j ∈ Ico 0 (jE + 1), Etilde n j r) * T jE := (sum_mul _ _ _).symm
      _ ≤ (144 / 100 * P0R n r) * T jE :=
          mul_le_mul_of_nonneg_right (sum_smallJ_Etilde_le n jE hn (by omega) hr0 hr1)
            (T_fac_nonneg n jE (le_of_lt hrpos) q)
  · have h1 : ∑ j ∈ Ico (jD + 1) K, ‖aeval q (polyDnj n j)‖ ≤ ∑ j ∈ Ico (jD + 1) K, Dtilde n j r :=
      sum_le_sum fun j _ => by rw [← hqnorm]; exact norm_aeval_polyDnj_le n j q
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) (le_of_lt (P0R_pos n hrpos)))
      (rem_D_le n hn hrpos hr1)
  · have h1 : ∑ j ∈ Ico (jE + 1) K, ‖aeval q (polyEnj n j)‖ ≤ ∑ j ∈ Ico (jE + 1) K, Etilde n j r :=
      sum_le_sum fun j _ => by rw [← hqnorm]; exact norm_aeval_polyEnj_le n j q (by rw [hqnorm]; exact hr1)
    have h2 := rem_EF_le n hn hrpos hr1 (fun j => Etilde n j r)
      (fun _ _ _ => le_refl _)
      (fun j hj1 hj2 => Etilde_large_le_two_Dtilde n j hj1 hj2 hrpos hr1)
      (fun j hbd => Etilde_border_le n j hn hbd hrpos hr1)
      (fun j h0 => by unfold Etilde; rw [if_neg (by omega), if_neg (by omega)])
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) (le_of_lt (P0R_pos n hrpos))) h2
  · have h1 : ∑ j ∈ Ico (jE + 1) K, ‖aeval q (polyFnj n j)‖ ≤ ∑ j ∈ Ico (jE + 1) K, Ftilde n j r :=
      sum_le_sum fun j _ => by rw [← hqnorm]; exact norm_aeval_polyFnj_le n j q (by rw [hqnorm]; exact hr1)
    have hF_le_E : ∀ j, 3 * j + 2 ≤ n → Ftilde n j r ≤ Etilde n j r := fun j h32 => by
      unfold Ftilde; rw [if_pos h32]
      have hE_nn : 0 ≤ Etilde n j r := by
        have := le_trans (norm_nonneg (aeval (r : ℂ) (polyEnj n j)))
          (norm_aeval_polyEnj_le n j (r : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpos)]; exact hr1))
        rwa [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpos)] at this
      calc r ^ (3 * j) * Etilde n j r ≤ 1 * Etilde n j r :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ (le_of_lt hrpos) hr1) hE_nn
        _ = Etilde n j r := one_mul _
    have h2 := rem_EF_le n hn hrpos hr1 (fun j => Ftilde n j r)
      (fun j _ hj2 => hF_le_E j (by omega))
      (fun j hj1 hj2 => le_trans (hF_le_E j hj2) (Etilde_large_le_two_Dtilde n j hj1 hj2 hrpos hr1))
      (fun j hbd => Ftilde_border_le n j hn hbd hrpos hr1)
      (fun j h0 => by unfold Ftilde; rw [if_neg (by omega), if_neg (by omega)])
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) (le_of_lt (P0R_pos n hrpos))) h2

end WangH3

end

theorem OMA.solution : OMA.R_mo_29233_R1_H2_R1.H3 := by
  intro n hn
  refine ⟨WangMod1.polyB n, WangMod1.polyD n, WangMod1.polyE n, WangMod1.polyF n,
    WangMod1.polyDnj n, WangMod1.polyEnj n, WangMod1.polyFnj n,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; exact WangMod1.borProd_coeff_mod3_one n m
  · intro k hk; exact WangMod1.borProd_palindromic n k hk
  · exact WangMod1.polyB_eq_D_add_E n
  · exact WangMod1.polyD_natDegree_le n (by omega)
  · exact WangMod1.polyE_natDegree_le n (by omega)
  · intro m hm
    exact ⟨(WangMod1.polyD_palindromic n m (by omega) hm).symm,
      (WangMod1.polyF_reciprocal_polyE n m (by omega) hm).symm⟩
  · exact WangH3.head_coeffs_nonneg n hn
  · intro m hm1 hm2
    exact WangMod2.saddle_point_exists n m (by omega) hm1 hm2
  · rfl
  · rfl
  · rfl
  · intro q
    rw [WangMod1.polyDnj_zero n (by omega), WangMod1.polyEnj_zero n (by omega), WangMod1.polyFnj_zero n (by omega)]
    simp [WangMod1.polyP0]
  · intro j hj1 hj2 q
    have hr := WangH3.polyDnj_Enj_ratios n hn j hj1 hj2
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg (Polynomial.aeval q) hr.1
      simpa only [map_mul, map_pow, Polynomial.aeval_X] using h1
    · have h2 := congrArg (Polynomial.aeval q) hr.2.1
      simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X] at h2
      linear_combination h2
    · have h3 := congrArg (Polynomial.aeval q) hr.2.2
      simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_X] at h3
      linear_combination h3
  · intro r θ hr0 hr1
    exact WangH3.sec10_all_bounds n hn r θ hr0 hr1
