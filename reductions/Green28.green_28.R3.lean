import FormalConjectures.GreensOpenProblems.«28»
import Mathlib

-- Reduction Green28.green_28.R3 of Green's Open Problem 28
-- Credit: @AdamOl135
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Green's Problem 28: elimination through degree 6, two-internal-zero bound, and degree-7 sparse core

This reduction improves on `R2` and `R2.H2.R1` by proving directly:
1. Transport from finite-support integer PMFs to normalized monic nonnegative polynomials and
   the palindromic-prefix case (reused from `reductions/Green28.green_28.R2.lean`).
2. Degrees `<= 4` (reused from `R2`), degree `5` (reused from `proofs/Green28.green_28.R2.H1.lean`),
   and a new elementary proof of **degree `6`** (`deg6_binary`) using only corner-fraction
   constraints, degree-6 saturation, and convolutions up to degree 5.
3. The totally real algebraic case (reused from `reductions/Green28.green_28.R2.H2.R1.lean`).
4. For every non-binary factor of degree `>= 5`, non-reflected support and at least two internal
   zeros (`P.support.card + 1 <= P.natDegree`), eliminating both reflected-support and
   single-internal-gap factors across all degrees.
5. Complete classification of degree `7` down to the 2-parameter even-interior family supported
   on `{0, 2, 4, 7}` up to reversal (`H1`), leaving degree `>= 8` with all structural obstructions
   attached (`H2`).
-/


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green28.green_28.R2.lean (via LTS Wiki)
open scoped Polynomial
open Polynomial

namespace GreenFactorBounds

theorem coeff_product_lower (P Q : ℝ[X]) (hP : ∀ i, 0 ≤ P.coeff i)
    (hQ : ∀ j, 0 ≤ Q.coeff j) (i j : ℕ) :
    P.coeff i * Q.coeff j ≤ (P*Q).coeff (i+j) := by
  rw [Polynomial.coeff_mul]
  have hmem : (i,j) ∈ Finset.HasAntidiagonal.antidiagonal (i+j) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => P.coeff ij.1 * Q.coeff ij.2)
    (fun ij _ => mul_nonneg (hP _) (hQ _)) hmem

theorem coeff_product_two_lower (P Q : ℝ[X]) (hP : ∀ i, 0 ≤ P.coeff i)
    (hQ : ∀ j, 0 ≤ Q.coeff j) {n : ℕ} (u v : ℕ × ℕ)
    (hu : u.1+u.2 = n) (hv : v.1+v.2 = n) (distinct : u ≠ v) :
    P.coeff u.1 * Q.coeff u.2 + P.coeff v.1 * Q.coeff v.2 ≤ (P*Q).coeff n := by
  classical
  have hsub : ({u,v} : Finset (ℕ×ℕ)) ⊆ Finset.HasAntidiagonal.antidiagonal n := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hu
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hv
  let val (ij : ℕ×ℕ) := P.coeff ij.1 * Q.coeff ij.2
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := val)
    (fun ij _ _ => mul_nonneg (hP _) (hQ _))
  rw [Finset.sum_pair distinct] at h
  rwa [Polynomial.coeff_mul]

theorem factor_coeff_upper (P Q : ℝ[X]) (hP : ∀ i, 0 ≤ P.coeff i)
    (hQ : ∀ j, 0 ≤ Q.coeff j) (monicQ : Q.Monic)
    (hk : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1) (i : ℕ) :
    P.coeff i ≤ 1 := by
  have first := coeff_product_lower P Q hP hQ i Q.natDegree
  rw [monicQ.coeff_natDegree, mul_one] at first
  rcases hk (i+Q.natDegree) with he | he <;> linarith

theorem constant_one (P Q : ℝ[X])
    (monicP : P.Monic) (monicQ : Q.Monic)
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ j, 0 ≤ Q.coeff j)
    (hk : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1)
    (posProd : 0 < (P*Q).coeff 0) : P.coeff 0 = 1 ∧ Q.coeff 0 = 1 := by
  have first := factor_coeff_upper P Q hP hQ monicQ hk 0
  have second := factor_coeff_upper Q P hQ hP monicP (by simpa only [mul_comm Q P] using hk) 0
  have hprod : P.coeff 0 * Q.coeff 0 = 1 := by
    have hon : (P*Q).coeff 0 = 1 := (hk 0).resolve_left (ne_of_gt posProd)
    simpa [Polynomial.coeff_mul] using hon
  have left := mul_le_of_le_one_right (hP 0) second
  have right := mul_le_of_le_one_left (hQ 0) first
  exact ⟨by linarith,by linarith⟩

theorem degree_or_constant (P Q : ℝ[X]) (monicP : P.Monic) (monicQ : Q.Monic)
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ j, 0 ≤ Q.coeff j)
    (hk : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1)
    (h0P : P.coeff 0 = 1) (h0Q : Q.coeff 0 = 1) :
    P = 1 ∨ Q = 1 ∨ P.natDegree ≠ Q.natDegree := by
  by_cases he : P.natDegree = Q.natDegree
  · let d := P.natDegree
    by_cases hz : d = 0
    · left
      exact Polynomial.eq_one_of_monic_natDegree_zero monicP hz
    · exfalso
      have hne : (0,d) ≠ (d,0) := fun h => hz (congrArg Prod.snd h)
      have cross := coeff_product_two_lower P Q hP hQ (0,d) (d,0)
        (Nat.zero_add d) (Nat.add_zero d) hne
      change P.coeff 0 * Q.coeff P.natDegree + P.coeff P.natDegree * Q.coeff 0 ≤ _ at cross
      have qtop : Q.coeff P.natDegree = 1 := he.symm ▸ monicQ.coeff_natDegree
      rw [qtop, monicP.coeff_natDegree, h0P, h0Q] at cross
      rcases hk d with eq | eq <;> linarith
  · exact Or.inr (Or.inr he)

theorem degree_le_one_binary (P : ℝ[X]) (monic : P.Monic)
    (h0 : P.coeff 0 = 1) (hs : P.natDegree ≤ 1) :
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
  intro i
  by_cases high : P.natDegree < i
  · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt high)
  · have either : i = 0 ∨ i = P.natDegree := by omega
    rcases either with rfl | rfl
    · exact Or.inr h0
    · exact Or.inr monic.coeff_natDegree

theorem degree_two_binary (P Q : ℝ[X]) (monic : P.Monic)
    (hP : ∀ i, 0 ≤ P.coeff i) (hQ : ∀ j, 0 ≤ Q.coeff j)
    (h0 : P.coeff 0 = 1) (h0Q : Q.coeff 0 = 1) (hdeg : P.natDegree = 2)
    (hk : ∀ k, (P*Q).coeff k = 0 ∨ (P*Q).coeff k = 1) :
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
  have two : P.coeff 2 = 1 := hdeg ▸ monic.coeff_natDegree
  have oneConv : (P*Q).coeff 1 = P.coeff 1 + Q.coeff 1 := by
    rw [Polynomial.coeff_mul]
    have hset : Finset.HasAntidiagonal.antidiagonal 1 = {(0,1),(1,0)} := by decide
    rw [hset, Finset.sum_pair (by decide), h0, h0Q, one_mul, mul_one, add_comm]
  have cap := coeff_product_two_lower P Q hP hQ (n := 2) (2,0) (1,1) (by decide) (by decide) (by decide)
  change P.coeff 2 * Q.coeff 0 + P.coeff 1 * Q.coeff 1 ≤ (P*Q).coeff 2 at cap
  rw [two,h0Q,mul_one] at cap
  have zeroProd : P.coeff 1 * Q.coeff 1 = 0 := by
    have hbound : (P*Q).coeff 2 ≤ 1 := by rcases hk 2 with v | v <;> linarith
    exact le_antisymm (by linarith) (mul_nonneg (hP 1) (hQ 1))
  have one : P.coeff 1 = 0 ∨ P.coeff 1 = 1 := by
    rcases mul_eq_zero.mp zeroProd with hp | hq
    · exact Or.inl hp
    · simpa only [oneConv, hq, add_zero] using hk 1
  intro i
  by_cases hi : 2 < i
  · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [hdeg]))
  · have vals : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases vals with rfl | rfl | rfl
    · exact Or.inr h0
    · exact one
    · exact Or.inr two

end GreenFactorBounds

namespace Green28PalindromicFactors

private theorem summand_le_coeff {P Q : ℝ[X]} {i j : ℕ}
    (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k) :
    P.coeff i * Q.coeff j ≤ (P * Q).coeff (i + j) := by
  rw [Polynomial.coeff_mul]
  have hij : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun z : ℕ × ℕ => P.coeff z.1 * Q.coeff z.2)
    (fun z _ => mul_nonneg (hP z.1) (hQ z.2)) hij

/-- A summand already equal to 1 exhausts the coefficient budget. -/
private theorem zero_of_saturated_coeff {P Q : ℝ[X]} {i j s t k : ℕ}
    (hP : ∀ l, 0 ≤ P.coeff l) (hQ : ∀ l, 0 ≤ Q.coeff l)
    (hle : (P * Q).coeff k ≤ 1) (hij : i + j = k) (hst : s + t = k)
    (hne : (i, j) ≠ (s, t)) (hone : P.coeff s * Q.coeff t = 1) :
    P.coeff i * Q.coeff j = 0 := by
  let A := Finset.HasAntidiagonal.antidiagonal k
  let f := fun z : ℕ × ℕ => P.coeff z.1 * Q.coeff z.2
  have hOne : (s, t) ∈ A := Finset.HasAntidiagonal.mem_antidiagonal.mpr hst
  have hTerm : (i, j) ∈ A.erase (s, t) :=
    Finset.mem_erase.mpr ⟨hne, Finset.HasAntidiagonal.mem_antidiagonal.mpr hij⟩
  have hrest : (∑ z ∈ A.erase (s, t), f z) + 1 ≤ 1 := by
    have he := Finset.sum_erase_add A f hOne
    change (∑ z ∈ A.erase (s, t), f z) + P.coeff s * Q.coeff t = ∑ z ∈ A, f z at he
    rw [hone, ← Polynomial.coeff_mul] at he
    rwa [he]
  have hsmall : f (i, j) ≤ ∑ z ∈ A.erase (s, t), f z :=
    Finset.single_le_sum (fun z _ => mul_nonneg (hP z.1) (hQ z.2)) hTerm
  change P.coeff i * Q.coeff j ≤ _ at hsmall
  exact le_antisymm (by linarith) (mul_nonneg (hP i) (hQ j))

private theorem coeff_end_sum {P Q : ℝ[X]} {k : ℕ}
    (hk : 0 < k) (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1) :
    (P * Q).coeff k = P.coeff k + Q.coeff k +
      ∑ z ∈ ((Finset.HasAntidiagonal.antidiagonal k).erase (k, 0)).erase (0, k),
        P.coeff z.1 * Q.coeff z.2 := by
  let A := Finset.HasAntidiagonal.antidiagonal k
  let f := fun z : ℕ × ℕ => P.coeff z.1 * Q.coeff z.2
  have hK : (k, 0) ∈ A := Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero k)
  have hZero : (0, k) ∈ A.erase (k, 0) := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add k)⟩
    intro h
    exact hk.ne' (congrArg Prod.fst h).symm
  have hA := Finset.sum_erase_add A f hK
  have hB := Finset.sum_erase_add (A.erase (k, 0)) f hZero
  rw [Polynomial.coeff_mul]
  change (∑ z ∈ A, f z) = P.coeff k + Q.coeff k + ∑ z ∈ (A.erase (k, 0)).erase (0, k), f z
  rw [← hA, ← hB]
  simp only [f, hP0, hQ0, mul_one, one_mul]
  linarith

private theorem interior_lt {k i j : ℕ}
    (h : (i, j) ∈ ((Finset.HasAntidiagonal.antidiagonal k).erase (k, 0)).erase (0, k)) :
    i < k ∧ j < k := by
  obtain ⟨h0, h'⟩ := Finset.mem_erase.mp h
  obtain ⟨hk, hsum⟩ := Finset.mem_erase.mp h'
  have hij : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
  constructor
  · by_contra! hge
    have hi : i = k := by omega
    have hj : j = 0 := by omega
    exact hk (by rw [hi, hj])
  · by_contra! hge
    have hi : i = 0 := by omega
    have hj : j = k := by omega
    exact h0 (by rw [hi, hj])

/-- A finite sum of 0–1 summands is zero or at least one. -/
private theorem zero_or_one_le_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ S, f i = 0 ∨ f i = 1) :
    (∑ i ∈ S, f i) = 0 ∨ 1 ≤ ∑ i ∈ S, f i := by
  classical
  by_cases hOne : ∃ i ∈ S, f i = 1
  · obtain ⟨i, hi, hf⟩ := hOne
    right
    rw [← hf]
    apply Finset.single_le_sum (f := f) _ hi
    intro j hj
    rcases h j hj with h0 | h1
    · rw [h0]
    · rw [h1]
      exact zero_le_one
  · left
    exact Finset.sum_eq_zero fun j hj => (h j hj).resolve_right fun hj' => hOne ⟨j, hj, hj'⟩

private theorem product_binary {x y : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) : x * y = 0 ∨ x * y = 1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

/-- Equal total mass, zero crossed products, and nonnegative entries
identify the two edge coefficients individually. -/
private theorem resolve_edges {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsame : a + b = c + d) (had : a * d = 0) (hcb : c * b = 0)
    (hbin : a + b = 0 ∨ a + b = 1) :
    (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) ∧ c = a ∧ d = b := by
  by_cases ha0 : a = 0
  · have hc0 : c = 0 := by
      by_cases hb0 : b = 0
      · linarith
      · exact (mul_eq_zero.mp hcb).resolve_right hb0
    exact ⟨Or.inl ha0, by simpa only [ha0, zero_add] using hbin, hc0.trans ha0.symm, by linarith⟩
  · have hd0 : d = 0 := (mul_eq_zero.mp had).resolve_left ha0
    have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hcPos : 0 < c := by linarith
    have hb0 : b = 0 := (mul_eq_zero.mp hcb).resolve_left hcPos.ne'
    exact ⟨by simpa only [hb0, add_zero] using hbin, Or.inl hb0, by linarith, hd0.trans hb0.symm⟩

/-- Once the constant term of the first polynomial is one, a first factor
with 0–1 coefficients determines 0–1 coefficients of the other factor by
induction on the degree of each coefficient. -/
theorem second_binary_of_first {P Q : ℝ[X]} (hP0 : P.coeff 0 = 1) (hQ : ∀ k, 0 ≤ Q.coeff k)
    (hPbin : ∀ k, P.coeff k = 0 ∨ P.coeff k = 1)
    (hProd : ∀ k, (P * Q).coeff k = 0 ∨ (P * Q).coeff k = 1) :
    ∀ k, Q.coeff k = 0 ∨ Q.coeff k = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      let A := Finset.HasAntidiagonal.antidiagonal k
      let f := fun z : ℕ × ℕ => P.coeff z.1 * Q.coeff z.2
      have h0 : (0, k) ∈ A := Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add k)
      have hRec : (∑ z ∈ A.erase (0, k), f z) + Q.coeff k = (P * Q).coeff k := by
        have hEq := Finset.sum_erase_add A f h0
        rw [Polynomial.coeff_mul]
        simpa only [f, hP0, one_mul] using hEq
      have hRest := zero_or_one_le_sum (A.erase (0, k)) f (by
        rintro ⟨i, j⟩ hz
        change (i, j) ∈ (Finset.HasAntidiagonal.antidiagonal k).erase (0, k) at hz
        obtain ⟨hne, hsum⟩ := Finset.mem_erase.mp hz
        have hij : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
        have hj : j < k := by
          by_contra! hge
          have hi0 : i = 0 := by omega
          have hjk : j = k := by omega
          exact hne (by rw [hi0, hjk])
        exact product_binary (hPbin i) (ih j hj))
      rcases hRest with hZero | hOne
      · have hqEq : Q.coeff k = (P * Q).coeff k := by linarith
        rw [hqEq]
        exact hProd k
      · left
        have hle : (P * Q).coeff k ≤ 1 := by rcases hProd k with h | h <;> linarith
        linarith [hQ k]

/-- Agreement of the product with its reverse up to the smaller degree
forces the smaller factor to be symmetric and both factors to be binary. -/
theorem smaller_factor_of_reciprocal_prefix {P Q : ℝ[X]}
    (hPm : P.Monic) (hQm : Q.Monic) (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k)
    (hEnds : ∀ k ≤ P.natDegree, (P * Q).reverse.coeff k = (P * Q).coeff k)
    (hBin : ∀ k, (P * Q).coeff k = 0 ∨ (P * Q).coeff k = 1)
    (hDegrees : P.natDegree ≤ Q.natDegree) :
    ((∀ k, P.coeff k = 0 ∨ P.coeff k = 1) ∧ P.reverse = P) ∧
      (∀ k, Q.coeff k = 0 ∨ Q.coeff k = 1) := by
  have hle (k : ℕ) : (P * Q).coeff k ≤ 1 := by
    rcases hBin k with hk | hk <;> linarith
  have hpq : P.coeff 0 * Q.coeff 0 = 1 := by
    rw [← Polynomial.mul_coeff_zero, ← hEnds 0 (Nat.zero_le _), Polynomial.coeff_zero_reverse,
      (hPm.mul hQm).leadingCoeff]
  have hLp : P.coeff 0 ≤ 1 := by
    have ht := summand_le_coeff (i := 0) (j := Q.natDegree) hP hQ
    simpa only [hQm.coeff_natDegree, mul_one] using ht.trans (hle _)
  have hLq : Q.coeff 0 ≤ 1 := by
    have ht := summand_le_coeff (i := P.natDegree) (j := 0) hP hQ
    simpa only [hPm.coeff_natDegree, one_mul] using ht.trans (hle _)
  have hP0 : P.coeff 0 = 1 := le_antisymm hLp (by
    calc
      1 = P.coeff 0 * Q.coeff 0 := hpq.symm
      _ ≤ P.coeff 0 * 1 := mul_le_mul_of_nonneg_left hLq (hP 0)
      _ = P.coeff 0 := mul_one _)
  have hQ0 : Q.coeff 0 = 1 := by simpa only [hP0, one_mul] using hpq
  have hPr0 : P.reverse.coeff 0 = 1 := by rw [Polynomial.coeff_zero_reverse, hPm.leadingCoeff]
  have hQr0 : Q.reverse.coeff 0 = 1 := by rw [Polynomial.coeff_zero_reverse, hQm.leadingCoeff]
  have hEdges (k : ℕ) : k ≤ P.natDegree →
      (P.coeff k = 0 ∨ P.coeff k = 1) ∧ (Q.coeff k = 0 ∨ Q.coeff k = 1) ∧
        P.reverse.coeff k = P.coeff k ∧ Q.reverse.coeff k = Q.coeff k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        by_cases hk0 : k = 0
        · subst k
          exact ⟨Or.inr hP0, Or.inr hQ0, hPr0.trans hP0.symm, hQr0.trans hQ0.symm⟩
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        let S := ((Finset.HasAntidiagonal.antidiagonal k).erase (k, 0)).erase (0, k)
        let f := fun z : ℕ × ℕ => P.coeff z.1 * Q.coeff z.2
        let g := fun z : ℕ × ℕ => P.reverse.coeff z.1 * Q.reverse.coeff z.2
        have hRestEq : ∑ z ∈ S, f z = ∑ z ∈ S, g z := by
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨hi, hj⟩ := interior_lt hz
          dsimp [f, g]
          rw [(ih _ hi (hi.le.trans hk)).2.2.1, (ih _ hj (hj.le.trans hk)).2.2.2]
        have hLow : (P * Q).coeff k = P.coeff k + Q.coeff k + ∑ z ∈ S, f z :=
          coeff_end_sum hkpos hP0 hQ0
        have hHigh : (P * Q).coeff k = P.reverse.coeff k + Q.reverse.coeff k + ∑ z ∈ S, g z := by
          rw [← hEnds k hk, Polynomial.reverse_mul_of_domain]
          exact coeff_end_sum hkpos hPr0 hQr0
        have hTotal : P.coeff k + Q.coeff k = P.reverse.coeff k + Q.reverse.coeff k := by
          linarith [hLow, hHigh, hRestEq]
        have hRest := zero_or_one_le_sum S f (by
          intro z hz
          obtain ⟨hi, hj⟩ := interior_lt hz
          exact product_binary (ih _ hi (hi.le.trans hk)).1 (ih _ hj (hj.le.trans hk)).2.1)
        have hBinSum : P.coeff k + Q.coeff k = 0 ∨ P.coeff k + Q.coeff k = 1 := by
          rcases hRest with hZero | hOne
          · have he : P.coeff k + Q.coeff k = (P * Q).coeff k := by linarith
            rw [he]
            exact hBin k
          · left
            linarith [hLow, hle k, hP k, hQ k]
        have hCross1 : P.coeff k * Q.reverse.coeff k = 0 := by
          rw [Polynomial.coeff_reverse, Polynomial.revAt_le (hk.trans hDegrees)]
          exact zero_of_saturated_coeff hP hQ (hle Q.natDegree)
            (Nat.add_sub_of_le (hk.trans hDegrees)) (Nat.zero_add Q.natDegree)
            (fun h => hk0 (congrArg Prod.fst h)) (by rw [hP0, hQm.coeff_natDegree, one_mul])
        have hCross2 : P.reverse.coeff k * Q.coeff k = 0 := by
          rw [Polynomial.coeff_reverse, Polynomial.revAt_le hk]
          exact zero_of_saturated_coeff hP hQ (hle P.natDegree)
            (Nat.sub_add_cancel hk) (Nat.add_zero P.natDegree)
            (fun h => hk0 (congrArg Prod.snd h)) (by rw [hPm.coeff_natDegree, hQ0, one_mul])
        exact resolve_edges (hP k) (hQ k) (by rw [Polynomial.coeff_reverse]; exact hP _)
          (by rw [Polynomial.coeff_reverse]; exact hQ _) hTotal hCross1 hCross2 hBinSum
  have hPbin (k : ℕ) : P.coeff k = 0 ∨ P.coeff k = 1 := by
    by_cases hk : k ≤ P.natDegree
    · exact (hEdges k hk).1
    · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hk))
  have hPpal : P.reverse = P := by
    ext k
    by_cases hk : k ≤ P.natDegree
    · exact (hEdges k hk).2.2.1
    · rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt (lt_of_not_ge hk)]
  exact ⟨⟨hPbin, hPpal⟩, second_binary_of_first hP0 hQ hPbin hBin⟩

/-- A product whose two coefficient prefixes agree through the smaller
factor degree already has 0–1 factors. -/
theorem factors_binary_of_reciprocal_prefix {P Q : ℝ[X]}
    (hPm : P.Monic) (hQm : Q.Monic) (hP : ∀ k, 0 ≤ P.coeff k) (hQ : ∀ k, 0 ≤ Q.coeff k)
    (hEnds : ∀ k ≤ min P.natDegree Q.natDegree, (P * Q).reverse.coeff k = (P * Q).coeff k)
    (hBin : ∀ k, (P * Q).coeff k = 0 ∨ (P * Q).coeff k = 1) :
    (∀ k, P.coeff k = 0 ∨ P.coeff k = 1) ∧ (∀ k, Q.coeff k = 0 ∨ Q.coeff k = 1) := by
  rcases le_total P.natDegree Q.natDegree with h | h
  · have hPrefix k (hk : k ≤ P.natDegree) := hEnds k (le_min hk (hk.trans h))
    have hResult := smaller_factor_of_reciprocal_prefix hPm hQm hP hQ hPrefix hBin h
    exact ⟨hResult.1.1, hResult.2⟩
  · have hPrefix k (hk : k ≤ Q.natDegree) : (Q * P).reverse.coeff k = (Q * P).coeff k := by
      rw [mul_comm Q P]
      exact hEnds k (le_min (hk.trans h) hk)
    have hBin' (k : ℕ) : (Q * P).coeff k = 0 ∨ (Q * P).coeff k = 1 := by
      rw [mul_comm Q P]
      exact hBin k
    have hResult := smaller_factor_of_reciprocal_prefix hQm hPm hQ hP hPrefix hBin' h
    exact ⟨hResult.2, hResult.1.1⟩

end Green28PalindromicFactors

namespace OMA.Green28Transport

open Finset Polynomial
open scoped BigOperators Polynomial ENNReal

private noncomputable def points (p : PMF ℤ) (h : p.support.Finite) : Finset ℤ :=
  h.toFinset

@[simp]
theorem mem_points (p : PMF ℤ) (h : p.support.Finite) (x : ℤ) :
    x ∈ points p h ↔ x ∈ p.support := h.mem_toFinset

private theorem points_nonempty (p : PMF ℤ) (h : p.support.Finite) : (points p h).Nonempty := by
  obtain ⟨x,hx⟩ := p.support_nonempty
  exact ⟨x,(mem_points p h x).mpr hx⟩

private noncomputable def lower (p : PMF ℤ) (h : p.support.Finite) : ℤ :=
  (points p h).min' (points_nonempty p h)

private noncomputable def upper (p : PMF ℤ) (h : p.support.Finite) : ℤ :=
  (points p h).max' (points_nonempty p h)

theorem lower_mem (p : PMF ℤ) (h : p.support.Finite) : lower p h ∈ p.support :=
  (mem_points _ _ _).mp (Finset.min'_mem _ _)

theorem upper_mem (p : PMF ℤ) (h : p.support.Finite) : upper p h ∈ p.support :=
  (mem_points _ _ _).mp (Finset.max'_mem _ _)

theorem lower_le (p : PMF ℤ) (h : p.support.Finite) {x : ℤ} (hx : x ∈ p.support) :
    lower p h ≤ x :=
  Finset.min'_le _ _ ((mem_points p h x).mpr hx)

theorem le_upper (p : PMF ℤ) (h : p.support.Finite) {x : ℤ} (hx : x ∈ p.support) :
    x ≤ upper p h :=
  Finset.le_max' _ _ ((mem_points p h x).mpr hx)

theorem toReal_ne_zero_iff (p : PMF ℤ) (z : ℤ) : (p z).toReal ≠ 0 ↔ z ∈ p.support := by
  rw [ENNReal.toReal_ne_zero, p.mem_support_iff]
  exact and_iff_left (p.apply_ne_top z)

theorem indepSum_mem_support (p q : PMF ℤ) (z : ℤ) :
    z ∈ (Green28.indepSum p q).support ↔ ∃ x ∈ p.support, ∃ y ∈ q.support, x+y=z := by
  change z ∈ (p.bind (fun x => q.bind (fun y => PMF.pure (x+y)))).support ↔ _
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, eq_comm]

theorem finite_indepSum (p q : PMF ℤ) (hp : p.support.Finite) (hq : q.support.Finite) :
    (Green28.indepSum p q).support.Finite := by
  classical
  let W := ((points p hp) ×ˢ (points q hq)).image (fun a : ℤ × ℤ => a.1+a.2)
  apply W.finite_toSet.subset
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := (indepSum_mem_support p q z).mp hz
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨(mem_points _ _ _).mpr hx,
    (mem_points _ _ _).mpr hy⟩,rfl⟩

theorem lower_indepSum (p q : PMF ℤ) (hp : p.support.Finite) (hq : q.support.Finite)
    (hs : (Green28.indepSum p q).support.Finite) :
    lower (Green28.indepSum p q) hs = lower p hp + lower q hq := by
  apply le_antisymm
  · apply lower_le
    exact (indepSum_mem_support p q _).mpr ⟨_,lower_mem p hp,_,lower_mem q hq,rfl⟩
  · obtain ⟨x,hx,y,hy,he⟩ :=
      (indepSum_mem_support p q _).mp (lower_mem (Green28.indepSum p q) hs)
    rw [← he]
    exact add_le_add (lower_le p hp hx) (lower_le q hq hy)

theorem upper_indepSum (p q : PMF ℤ) (hp : p.support.Finite) (hq : q.support.Finite)
    (hs : (Green28.indepSum p q).support.Finite) :
    upper (Green28.indepSum p q) hs = upper p hp + upper q hq := by
  apply le_antisymm
  · obtain ⟨x,hx,y,hy,he⟩ :=
      (indepSum_mem_support p q _).mp (upper_mem (Green28.indepSum p q) hs)
    rw [← he]
    exact add_le_add (le_upper p hp hx) (le_upper q hq hy)
  · apply le_upper
    exact (indepSum_mem_support p q _).mpr ⟨_,upper_mem p hp,_,upper_mem q hq,rfl⟩

/-- Raw generating polynomial translated so that its least exponent is zero. -/
private noncomputable def raw (p : PMF ℤ) (h : p.support.Finite) : ℝ[X] :=
  ∑ z ∈ points p h, monomial (z-lower p h).toNat ((p z).toReal)

theorem raw_coeff (p : PMF ℤ) (h : p.support.Finite) (i : ℕ) :
    (raw p h).coeff i = (p (lower p h + i)).toReal := by
  classical
  rw [raw, finsetSum_coeff]
  have hcoeff (z : ℤ) (hz : z ∈ points p h) :
      (monomial (z-lower p h).toNat (p z).toReal : ℝ[X]).coeff i =
        if z = lower p h + i then (p z).toReal else 0 := by
    rw [coeff_monomial]
    have hh := lower_le p h ((mem_points _ _ _).mp hz)
    have he : (z-lower p h).toNat = i ↔ z = lower p h + i := by omega
    simp only [he]
  rw [sum_congr rfl hcoeff, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · have hz : p (lower p h+i) = 0 :=
      (p.apply_eq_zero_iff _).mpr (fun hm => hi ((mem_points _ _ _).mpr hm))
    rw [hz, ENNReal.toReal_zero]

theorem raw_coeff_zero_pos (p : PMF ℤ) (h : p.support.Finite) : 0 < (raw p h).coeff 0 := by
  rw [raw_coeff]
  simp only [Nat.cast_zero, add_zero]
  exact lt_of_le_of_ne ENNReal.toReal_nonneg
    (((toReal_ne_zero_iff p (lower p h)).mpr (lower_mem p h)).symm)

theorem raw_ne_zero (p : PMF ℤ) (h : p.support.Finite) : raw p h ≠ 0 := by
  intro he
  have ht := raw_coeff_zero_pos p h
  rw [he, coeff_zero] at ht
  exact (lt_irrefl _ ht)

theorem raw_natDegree (p : PMF ℤ) (h : p.support.Finite) :
    (raw p h).natDegree = (upper p h-lower p h).toNat := by
  have hlu : lower p h ≤ upper p h := lower_le p h (upper_mem p h)
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [raw_coeff]
    have hZ : p (lower p h+i) = 0 := (p.apply_eq_zero_iff _).mpr (fun hm => by
      have hh := le_upper p h hm
      omega)
    rw [hZ, ENNReal.toReal_zero]
  · apply le_natDegree_of_ne_zero
    rw [raw_coeff, show lower p h + ((upper p h-lower p h).toNat : ℤ) = upper p h by omega]
    exact (toReal_ne_zero_iff p _).mpr (upper_mem p h)

theorem raw_leadingCoeff (p : PMF ℤ) (h : p.support.Finite) :
    (raw p h).leadingCoeff = (p (upper p h)).toReal := by
  have hlu : lower p h ≤ upper p h := lower_le p h (upper_mem p h)
  rw [leadingCoeff, raw_natDegree, raw_coeff]
  congr 2
  omega

/-- Divide the translated generating polynomial by the largest-exponent mass. -/
private noncomputable def normalized (p : PMF ℤ) (h : p.support.Finite) : ℝ[X] :=
  raw p h * C ((p (upper p h)).toReal)⁻¹

theorem normalized_coeff (p : PMF ℤ) (h : p.support.Finite) (i : ℕ) :
    (normalized p h).coeff i = (p (lower p h + i)).toReal * ((p (upper p h)).toReal)⁻¹ := by
  rw [normalized, coeff_mul_C, raw_coeff]

theorem normalized_monic (p : PMF ℤ) (h : p.support.Finite) : (normalized p h).Monic := by
  unfold normalized
  rw [← raw_leadingCoeff p h]
  exact monic_mul_leadingCoeff_inv (raw_ne_zero p h)

theorem normalized_nonneg (p : PMF ℤ) (h : p.support.Finite) (i : ℕ) :
    0 ≤ (normalized p h).coeff i := by
  rw [normalized_coeff]
  exact mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)

theorem normalized_coeff_ne_zero_iff (p : PMF ℤ) (h : p.support.Finite) (i : ℕ) :
    (normalized p h).coeff i ≠ 0 ↔ lower p h + i ∈ p.support := by
  rw [normalized_coeff, mul_ne_zero_iff, toReal_ne_zero_iff]
  exact and_iff_left (inv_ne_zero ((toReal_ne_zero_iff p _).mpr (upper_mem p h)))

end OMA.Green28Transport

namespace OMA.Green28Transport

open Finset Polynomial
open scoped Polynomial BigOperators ENNReal

/-- A binary polynomial has every nonzero coefficient equal to one. -/
private def Binary (P : ℝ[X]) : Prop := ∀ i : ℕ, P.coeff i ≠ 0 → P.coeff i = 1

private theorem mass_eq_of_uniform {p : PMF ℤ} (h : Green28.IsUniformOnSupport p)
    {x y : ℤ} (hx : x ∈ p.support) (hy : y ∈ p.support) : p x = p y := by
  obtain ⟨S,hS,rfl⟩ := h
  exact (PMF.uniformOfFinset_apply_of_mem hS ((PMF.mem_support_uniformOfFinset_iff _ _).mp hx)).trans
    (PMF.uniformOfFinset_apply_of_mem hS ((PMF.mem_support_uniformOfFinset_iff _ _).mp hy)).symm

private theorem uniform_of_constant_mass (p : PMF ℤ) (h : p.support.Finite)
    (c : ℝ≥0∞) (hc : ∀ x ∈ p.support, p x = c) : Green28.IsUniformOnSupport p := by
  classical
  let S := points p h
  have hS : S.Nonempty := by
    obtain ⟨a,ha⟩ := p.support_nonempty
    exact ⟨a,(mem_points p h a).mpr ha⟩
  have hm (x : ℤ) (hx : x ∉ S) : p x = 0 :=
    (p.apply_eq_zero_iff x).mpr (fun hx' => hx ((mem_points p h x).mpr hx'))
  have hsum : c * (S.card : ℝ≥0∞) = 1 := by
    calc
      _ = ∑ x ∈ S, c := by simp [mul_comm]
      _ = ∑ x ∈ S, p x := sum_congr rfl fun x hx => (hc x ((mem_points p h x).mp hx)).symm
      _ = ∑' x, p x := (tsum_eq_sum (s := S) hm).symm
      _ = 1 := p.tsum_coe
  have hc' : c = (S.card : ℝ≥0∞)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left hsum
  refine ⟨S,hS,PMF.ext fun x => ?_⟩
  by_cases hx : x ∈ S
  · rw [PMF.uniformOfFinset_apply_of_mem hS hx, hc x ((mem_points p h x).mp hx), hc']
  · rw [PMF.uniformOfFinset_apply_of_notMem hS hx, hm x hx]

theorem uniform_iff_normalized_binary (p : PMF ℤ) (h : p.support.Finite) :
    Green28.IsUniformOnSupport p ↔ Binary (normalized p h) := by
  constructor
  · intro hp i hi
    have hm := (normalized_coeff_ne_zero_iff p h i).mp hi
    rw [normalized_coeff, mass_eq_of_uniform hp hm (upper_mem p h),
      mul_inv_cancel₀ ((toReal_ne_zero_iff p _).mpr (upper_mem p h))]
  · intro hb
    refine uniform_of_constant_mass p h (p (upper p h)) (fun x hx => ?_)
    have hl := lower_le p h hx
    let i := (x-lower p h).toNat
    have hx' : x = lower p h + i := by dsimp only [i]; omega
    have hi : (normalized p h).coeff i = 1 :=
      hb i ((normalized_coeff_ne_zero_iff p h i).mpr (by rw [← hx']; exact hx))
    rw [normalized_coeff, ← hx'] at hi
    have hc : (p (upper p h)).toReal ≠ 0 :=
      (toReal_ne_zero_iff p _).mpr (upper_mem p h)
    apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (p.apply_ne_top _)).mp
    calc
      _ = ((p x).toReal * ((p (upper p h)).toReal)⁻¹) * (p (upper p h)).toReal := by
        rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
      _ = _ := by rw [hi,one_mul]

theorem convolution_mass_finite (p q : PMF ℤ) (hp : p.support.Finite) (hq : q.support.Finite)
    (z : ℤ) :
    Green28.indepSum p q z =
      ∑ x ∈ points p hp, ∑ y ∈ points q hq, if x+y=z then p x * q y else 0 := by
  classical
  change (p.bind (fun x => q.bind (fun y => PMF.pure (x+y)))) z = _
  rw [PMF.bind_apply, tsum_eq_sum (s := points p hp)]
  · apply sum_congr rfl
    intro x _
    rw [PMF.bind_apply, tsum_eq_sum (s := points q hq)]
    · rw [mul_sum]
      apply sum_congr rfl
      intro y _
      by_cases he : x+y=z
      · simp [he]
      · simp [he,Ne.symm he]
    · intro y hy
      rw [(q.apply_eq_zero_iff y).mpr (fun h => hy ((mem_points q hq y).mpr h)),zero_mul]
  · intro x hx
    rw [(p.apply_eq_zero_iff x).mpr (fun h => hx ((mem_points p hp x).mpr h)),zero_mul]

theorem convolution_real_mass (p q : PMF ℤ) (hp : p.support.Finite) (hq : q.support.Finite)
    (z : ℤ) :
    (Green28.indepSum p q z).toReal =
      ∑ x ∈ points p hp, ∑ y ∈ points q hq, if x+y=z then (p x).toReal * (q y).toReal else 0 := by
  classical
  have ht (x y : ℤ) : (if x+y=z then p x * q y else 0) ≠ ⊤ := by
    split_ifs
    · exact ENNReal.mul_ne_top (p.apply_ne_top x) (q.apply_ne_top y)
    · exact ENNReal.zero_ne_top
  rw [convolution_mass_finite p q hp hq z, ENNReal.toReal_sum
    (fun x _ => ENNReal.sum_ne_top.mpr (fun y _ => ht x y))]
  apply sum_congr rfl
  intro x _
  rw [ENNReal.toReal_sum (fun y _ => ht x y)]
  apply sum_congr rfl
  intro y _
  split_ifs
  · exact ENNReal.toReal_mul
  · exact ENNReal.toReal_zero

/-- The generating polynomial is multiplicative under discrete convolution. -/
theorem raw_indepSum (p q : PMF ℤ) (hp : p.support.Finite) (hq : q.support.Finite)
    (hs : (Green28.indepSum p q).support.Finite) :
    raw (Green28.indepSum p q) hs = raw p hp * raw q hq := by
  classical
  ext i
  rw [raw_coeff, lower_indepSum p q hp hq hs, convolution_real_mass p q hp hq]
  unfold raw
  rw [sum_mul]
  simp only [mul_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [monomial_mul_monomial, coeff_monomial]
  have hx' := lower_le p hp ((mem_points p hp x).mp hx)
  have hy' := lower_le q hq ((mem_points q hq y).mp hy)
  have he : ((x-lower p hp).toNat + (y-lower q hq).toNat : ℕ) = i ↔
      x+y = lower p hp + lower q hq + i := by omega
  simp only [he]

private theorem normalized_eq_leading (p : PMF ℤ) (h : p.support.Finite) :
    normalized p h = raw p h * C ((raw p h).leadingCoeff)⁻¹ := by
  rw [normalized, raw_leadingCoeff]

theorem normalized_indepSum (p q : PMF ℤ) (hp : p.support.Finite) (hq : q.support.Finite)
    (hs : (Green28.indepSum p q).support.Finite) :
    normalized (Green28.indepSum p q) hs = normalized p hp * normalized q hq := by
  simp only [normalized_eq_leading, raw_indepSum p q hp hq hs,
    leadingCoeff_mul, mul_inv_rev, map_mul]
  ring

/-- The support-uniformity problem transfers to the first factor of a
binary polynomial through the normalized probability generating polynomials. -/
theorem first_factor_transport
    (hFactor : ∀ P Q : ℝ[X], P.Monic → Q.Monic →
      (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) → Binary (P*Q) → Binary P) :
    ∀ p q : PMF ℤ, p.support.Finite → q.support.Finite →
      Green28.IsUniformOnSupport (Green28.indepSum p q) → Green28.IsUniformOnSupport p := by
  intro p q hp hq hU
  let hs := finite_indepSum p q hp hq
  have hb := (uniform_iff_normalized_binary (Green28.indepSum p q) hs).mp hU
  rw [normalized_indepSum p q hp hq hs] at hb
  exact (uniform_iff_normalized_binary p hp).mpr
    (hFactor (normalized p hp) (normalized q hq) (normalized_monic p hp) (normalized_monic q hq)
      (normalized_nonneg p hp) (normalized_nonneg q hq) hb)

theorem normalized_coeff_zero_pos (p : PMF ℤ) (h : p.support.Finite) :
    0 < (normalized p h).coeff 0 := by
  rw [normalized, coeff_mul_C]
  refine mul_pos (raw_coeff_zero_pos p h) (inv_pos.mpr ?_)
  exact lt_of_le_of_ne ENNReal.toReal_nonneg
    (((toReal_ne_zero_iff p (upper p h)).mpr (upper_mem p h)).symm)

theorem normalized_product_coeff_zero_pos (p q : PMF ℤ)
    (hp : p.support.Finite) (hq : q.support.Finite) :
    0 < (normalized p hp * normalized q hq).coeff 0 := by
  rw [mul_coeff_zero]
  exact mul_pos (normalized_coeff_zero_pos p hp) (normalized_coeff_zero_pos q hq)

/-- The exact Green28 conclusion from the corresponding binary-factor theorem,
with positive constant coefficient on the product. -/
theorem both_factors_transport
    (hFactor : ∀ P Q : ℝ[X], P.Monic → Q.Monic →
      (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
        0 < (P*Q).coeff 0 → Binary (P*Q) → Binary P ∧ Binary Q) :
    ∀ p q : PMF ℤ, p.support.Finite ∧ q.support.Finite ∧
      Green28.IsUniformOnSupport (Green28.indepSum p q) →
      Green28.IsUniformOnSupport p ∧ Green28.IsUniformOnSupport q := by
  rintro p q ⟨hp,hq,hU⟩
  let hs := finite_indepSum p q hp hq
  have hb := (uniform_iff_normalized_binary (Green28.indepSum p q) hs).mp hU
  rw [normalized_indepSum p q hp hq hs] at hb
  obtain ⟨hP,hQ⟩ := hFactor (normalized p hp) (normalized q hq) (normalized_monic p hp)
    (normalized_monic q hq) (normalized_nonneg p hp) (normalized_nonneg q hq)
    (normalized_product_coeff_zero_pos p q hp hq) hb
  exact ⟨(uniform_iff_normalized_binary p hp).mpr hP, (uniform_iff_normalized_binary q hq).mpr hQ⟩

end OMA.Green28Transport

namespace GreenSmallDegree

open GreenFactorBounds

private theorem convolution_one (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P*Q).coeff 1 = P.coeff 1 + Q.coeff 1 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 1 = {(0,1),(1,0)} := by decide
  rw [hset, Finset.sum_pair (by decide), p0, q0, one_mul, mul_one, add_comm]

private theorem convolution_two (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P*Q).coeff 2 = P.coeff 2 + P.coeff 1 * Q.coeff 1 + Q.coeff 2 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 2 = {(0,2),(1,1),(2,0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem convolution_three (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P*Q).coeff 3 =
      P.coeff 3 + P.coeff 2 * Q.coeff 1 + P.coeff 1 * Q.coeff 2 + Q.coeff 3 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 3 = {(0,3),(1,2),(2,1),(3,0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem r1_positive {x : ℝ} (h : x = 0 ∨ x = 1) (hx : 0 < x) : x = 1 :=
  h.resolve_left hx.ne'

private theorem rf_forbid {x : ℝ} (h : x = 0 ∨ x = 1) (h0 : 0 < x) (h1 : x < 1) : False :=
  h1.ne (r1_positive h h0)

private theorem saturated {P Q : ℝ[X]} (monic : P.Monic) (q0 : Q.coeff 0 = 1)
    (pnon : ∀ i, 0 ≤ P.coeff i) (qnon : ∀ i, 0 ≤ Q.coeff i)
    (bin : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1)
    (i j : ℕ) (hs : i+j = P.natDegree) (hj : 0 < j) : P.coeff i * Q.coeff j = 0 := by
  have hl := coeff_product_two_lower P Q pnon qnon
    (P.natDegree,0) (i,j) (Nat.add_zero _) hs (fun h => (Nat.ne_of_gt hj) (congrArg Prod.snd h).symm)
  change P.coeff P.natDegree * Q.coeff 0 + P.coeff i * Q.coeff j ≤ _ at hl
  rw [monic.coeff_natDegree, q0, one_mul] at hl
  have hu : (P*Q).coeff P.natDegree ≤ 1 := by rcases bin _ with he | he <;> linarith
  exact le_antisymm (by linarith) (mul_nonneg (pnon i) (qnon j))

private theorem first_binary {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (hid : P.natDegree = 3 ∨ P.natDegree = 4)
    (hb : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) :
    P.coeff 1 = 0 ∨ P.coeff 1 = 1 := by
  by_cases aa : P.coeff 1 = 0
  · exact Or.inl aa
  by_cases ab : P.coeff 1 = 1
  · exact Or.inr ab
  exfalso
  have apos : 0 < P.coeff 1 := lt_of_le_of_ne (hp 1) (Ne.symm aa)
  have alt : P.coeff 1 < 1 := lt_of_le_of_ne (factor_coeff_upper P Q hp hq mq hb 1) ab
  have r1 : P.coeff 1 + Q.coeff 1 = 1 := by
    have he := convolution_one P Q p0 q0
    exact he.symm.trans (r1_positive (hb 1) (by rw [he]; linarith [hq 1]))
  have qpos : 0 < Q.coeff 1 := by linarith
  have qlt : Q.coeff 1 < 1 := by linarith
  have pp : 0 < P.coeff 1 * Q.coeff 1 := mul_pos apos qpos
  have pt : P.coeff 1 * Q.coeff 1 < 1 :=
    (mul_le_of_le_one_right apos.le qlt.le).trans_lt alt
  rcases hid with d3 | d4
  · have m21 := saturated mp q0 hp hq hb 2 1 (by rw [d3]) (by decide)
    have m12 := saturated mp q0 hp hq hb 1 2 (by rw [d3]) (by decide)
    have zP := (mul_eq_zero.mp m21).resolve_right qpos.ne'
    have zQ := (mul_eq_zero.mp m12).resolve_left apos.ne'
    have r2 := convolution_two P Q p0 q0
    rw [zP,zQ,zero_add,add_zero] at r2
    exact rf_forbid (hb 2) (r2.symm ▸ pp) (r2.symm ▸ pt)
  · have m31 := saturated mp q0 hp hq hb 3 1 (by rw [d4]) (by decide)
    have m13 := saturated mp q0 hp hq hb 1 3 (by rw [d4]) (by decide)
    have m22 := saturated mp q0 hp hq hb 2 2 (by rw [d4]) (by decide)
    have zP := (mul_eq_zero.mp m31).resolve_right qpos.ne'
    have zQ := (mul_eq_zero.mp m13).resolve_left apos.ne'
    have r2 := convolution_two P Q p0 q0
    have r2one : (P*Q).coeff 2 = 1 := r1_positive (hb 2) (by rw [r2]; linarith [hp 2,hq 2])
    have r3 := convolution_three P Q p0 q0
    rw [zP,zQ,zero_add,add_zero] at r3
    rcases mul_eq_zero.mp m22 with z | z
    · rw [z,zero_mul,zero_add] at r3
      have q2p : 0 < Q.coeff 2 := by rw [z,zero_add] at r2; linarith
      have q2t : Q.coeff 2 ≤ 1 := by rw [z,zero_add] at r2; linarith
      have lt := (mul_le_of_le_one_right apos.le q2t).trans_lt alt
      exact rf_forbid (hb 3) (r3.symm ▸ mul_pos apos q2p) (r3.symm ▸ lt)
    · rw [z,mul_zero,add_zero] at r3
      have p2p : 0 < P.coeff 2 := by rw [z,add_zero] at r2; linarith
      have p2t : P.coeff 2 < 1 := by rw [z,add_zero] at r2; linarith
      have lt := (mul_le_of_le_one_right p2p.le qlt.le).trans_lt p2t
      exact rf_forbid (hb 3) (r3.symm ▸ mul_pos p2p qpos) (r3.symm ▸ lt)

private theorem middle_binary {P Q : ℝ[X]} (monic : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (hd : P.natDegree = 4)
    (hb : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1)
    (first : P.coeff 1 = 0 ∨ P.coeff 1 = 1) : P.coeff 2 = 0 ∨ P.coeff 2 = 1 := by
  have original : P.coeff 1 * Q.coeff 1 = 0 := by
    rcases first with he | he
    · rw [he,zero_mul]
    · rw [he,one_mul]
      have hx := convolution_one P Q p0 q0
      have upper : (P*Q).coeff 1 ≤ 1 := by rcases hb 1 with hz | hz <;> linarith
      linarith [hq 1]
  have hsat := saturated monic q0 hp hq hb 2 2 (by rw [hd]) (by decide)
  rcases mul_eq_zero.mp hsat with hP | hQ
  · exact Or.inl hP
  · simpa only [convolution_two P Q p0 q0, original,hQ,add_zero] using hb 2

private theorem reverseFacts (P : ℝ[X]) (monic : P.Monic)
    (nonnegative : ∀ i, 0 ≤ P.coeff i) (h0 : P.coeff 0 = 1) :
    P.reverse.Monic ∧ (∀ i, 0 ≤ P.reverse.coeff i) ∧
      P.reverse.coeff 0 = 1 ∧ P.reverse.natDegree = P.natDegree := by
  have ht : P.natTrailingDegree = 0 :=
    (Polynomial.natTrailingDegree_eq_zero).mpr (Or.inr (by rw [h0]; exact (one_ne_zero : (1:ℝ) ≠ 0)))
  have hc : P.trailingCoeff = 1 := by rw [Polynomial.trailingCoeff, ht,h0]
  refine ⟨by change _ = 1; rw [Polynomial.reverse_leadingCoeff,hc],
    fun i => by rw [Polynomial.coeff_reverse]; exact nonnegative _, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_reverse,monic.leadingCoeff]
  · rw [Polynomial.reverse_natDegree,ht,Nat.sub_zero]

theorem degree_three_or_four_binary {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (hid : P.natDegree = 3 ∨ P.natDegree = 4)
    (hb : ∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) :
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
  have first := first_binary mp mq hp hq p0 q0 hid hb
  obtain ⟨mpr,hpr,p0r,pdeg⟩ := reverseFacts P mp hp p0
  obtain ⟨mqr,hqr,q0r,_⟩ := reverseFacts Q mq hq q0
  have hbr (i : ℕ) : (P.reverse*Q.reverse).coeff i = 0 ∨ (P.reverse*Q.reverse).coeff i = 1 := by
    rw [← Polynomial.reverse_mul_of_domain, Polynomial.coeff_reverse]
    exact hb _
  have last := first_binary mpr mqr hpr hqr p0r q0r (by rwa [pdeg]) hbr
  have degPos : 1 ≤ P.natDegree := by omega
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le degPos] at last
  intro i
  by_cases hi : P.natDegree < i
  · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  rcases hid with d3 | d4
  · have values : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = P.natDegree := by omega
    rcases values with rfl | rfl | rfl | rfl
    · exact Or.inr p0
    · exact first
    · simpa only [d3] using last
    · exact Or.inr mp.coeff_natDegree
  · have values : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = P.natDegree := by omega
    rcases values with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr p0
    · exact first
    · exact middle_binary mp hp hq p0 q0 d4 hb first
    · simpa only [d4] using last
    · exact Or.inr mp.coeff_natDegree

end GreenSmallDegree

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green28.green_28.R2.H1.lean (via LTS Wiki)
open scoped Polynomial
open Polynomial

namespace OMA.Green28Deg5

private theorem conv_one (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 1 = P.coeff 1 + Q.coeff 1 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hset, Finset.sum_pair (by decide), p0, q0, one_mul, mul_one, add_comm]

private theorem conv_two (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 2 = P.coeff 2 + P.coeff 1 * Q.coeff 1 + Q.coeff 2 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem conv_three (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 3 =
      P.coeff 3 + P.coeff 2 * Q.coeff 1 + P.coeff 1 * Q.coeff 2 + Q.coeff 3 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by
    decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem conv_four (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 4 =
      P.coeff 4 + P.coeff 3 * Q.coeff 1 + P.coeff 2 * Q.coeff 2 +
        P.coeff 1 * Q.coeff 3 + Q.coeff 4 := by
  rw [Polynomial.coeff_mul]
  have hset :
      Finset.HasAntidiagonal.antidiagonal 4 =
        {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem r1_pos {x : ℝ} (h : x = 0 ∨ x = 1) (hx : 0 < x) : x = 1 :=
  h.resolve_left hx.ne'

private theorem rf_forbid {x : ℝ} (h : x = 0 ∨ x = 1) (h0 : 0 < x) (h1 : x < 1) : False :=
  h1.ne (r1_pos h h0)

private theorem eq_one_sub_of_pos {x b : ℝ} (h : x + b = 0 ∨ x + b = 1)
    (hx : 0 ≤ x) (hb : 0 < b) : x = 1 - b := by
  rcases h with h0 | h1 <;> linarith

private theorem absurd_of_gt_one {x b : ℝ} (h : x + b = 0 ∨ x + b = 1)
    (hx : 0 ≤ x) (hb : 1 < b) : False := by
  rcases h with h0 | h1 <;> linarith

private theorem saturated_deg5 {P Q : ℝ[X]} (mp : P.Monic) (q0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (d5 : P.natDegree = 5) (i j : ℕ) (hs : i + j = 5) (hj : 0 < j) :
    P.coeff i * Q.coeff j = 0 := by
  have hl := GreenFactorBounds.coeff_product_two_lower P Q hp hq (P.natDegree, 0) (i, j)
    (Nat.add_zero _) (by rw [d5, hs]) (fun h => (Nat.ne_of_gt hj) (congrArg Prod.snd h).symm)
  change P.coeff P.natDegree * Q.coeff 0 + P.coeff i * Q.coeff j ≤ _ at hl
  rw [mp.coeff_natDegree, q0, one_mul] at hl
  have hu : (P * Q).coeff P.natDegree ≤ 1 := by rcases hb _ with h0 | h1 <;> linarith
  exact le_antisymm (by linarith) (mul_nonneg (hp i) (hq j))

private theorem reverseFacts (P : ℝ[X]) (mp : P.Monic) (hp : ∀ i, 0 ≤ P.coeff i)
    (p0 : P.coeff 0 = 1) :
    P.reverse.Monic ∧ (∀ i, 0 ≤ P.reverse.coeff i) ∧
      P.reverse.coeff 0 = 1 ∧ P.reverse.natDegree = P.natDegree := by
  have ht : P.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [p0]; exact one_ne_zero))
  have hc : P.trailingCoeff = 1 := by rw [Polynomial.trailingCoeff, ht, p0]
  refine ⟨by change _ = 1; rw [Polynomial.reverse_leadingCoeff, hc],
    fun i => by rw [Polynomial.coeff_reverse]; exact hp _, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_reverse, mp.leadingCoeff]
  · rw [Polynomial.reverse_natDegree, ht, Nat.sub_zero]

private theorem reverse_mul_binary {P Q : ℝ[X]}
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    ∀ i, (P.reverse * Q.reverse).coeff i = 0 ∨ (P.reverse * Q.reverse).coeff i = 1 := by
  intro i
  rw [← Polynomial.reverse_mul_of_domain, Polynomial.coeff_reverse]
  exact hb _

private theorem first_binary_deg5 {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d5 : P.natDegree = 5)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    P.coeff 1 = 0 ∨ P.coeff 1 = 1 := by
  by_cases ha0 : P.coeff 1 = 0
  · exact Or.inl ha0
  by_cases ha1 : P.coeff 1 = 1
  · exact Or.inr ha1
  exfalso
  have hp1_pos : 0 < P.coeff 1 := lt_of_le_of_ne (hp 1) (Ne.symm ha0)
  have hp1_lt : P.coeff 1 < 1 :=
    lt_of_le_of_ne (GreenFactorBounds.factor_coeff_upper P Q hp hq mq hb 1) ha1
  have hr1 : P.coeff 1 + Q.coeff 1 = 1 := by
    have h1 := conv_one P Q p0 q0
    exact h1.symm.trans (r1_pos (hb 1) (by rw [h1]; linarith [hq 1]))
  have hq1_pos : 0 < Q.coeff 1 := by linarith
  have hq1_lt : Q.coeff 1 < 1 := by linarith
  have hpp : 0 < P.coeff 1 * Q.coeff 1 := mul_pos hp1_pos hq1_pos
  have hpt : P.coeff 1 * Q.coeff 1 < 1 :=
    (mul_le_of_le_one_right hp1_pos.le hq1_lt.le).trans_lt hp1_lt
  have m41 := saturated_deg5 mp q0 hp hq hb d5 4 1 (by decide) (by decide)
  have m14 := saturated_deg5 mp q0 hp hq hb d5 1 4 (by decide) (by decide)
  have m32 := saturated_deg5 mp q0 hp hq hb d5 3 2 (by decide) (by decide)
  have m23 := saturated_deg5 mp q0 hp hq hb d5 2 3 (by decide) (by decide)
  have hp4 : P.coeff 4 = 0 := (mul_eq_zero.mp m41).resolve_right hq1_pos.ne'
  have hq4 : Q.coeff 4 = 0 := (mul_eq_zero.mp m14).resolve_left hp1_pos.ne'
  have h2sum : P.coeff 2 + Q.coeff 2 = 1 - P.coeff 1 * Q.coeff 1 := by
    have h2 := conv_two P Q p0 q0
    have h2one : (P * Q).coeff 2 = 1 :=
      r1_pos (hb 2) (by rw [h2]; linarith [hp 2, hq 2])
    linarith
  have h3eq := conv_three P Q p0 q0
  have h4eq := conv_four P Q p0 q0
  rw [hp4, hq4, zero_add, add_zero] at h4eq
  rcases mul_eq_zero.mp m32 with hp3 | hq2 <;> rcases mul_eq_zero.mp m23 with hp2 | hq3
  · have hq2_pos : 0 < Q.coeff 2 := by rw [hp2, zero_add] at h2sum; linarith
    have hq2_lt : Q.coeff 2 < 1 := by rw [hp2, zero_add] at h2sum; linarith
    rw [hp3, hp2, zero_mul, zero_mul, zero_add, zero_add] at h4eq
    have hbSwap : ∀ i, (Q * P).coeff i = 0 ∨ (Q * P).coeff i = 1 := fun i => by
      simpa only [mul_comm Q P] using hb i
    have hq3_le : Q.coeff 3 ≤ 1 := GreenFactorBounds.factor_coeff_upper Q P hq hp mp hbSwap 3
    have h4lt : P.coeff 1 * Q.coeff 3 < 1 :=
      (mul_le_of_le_one_right hp1_pos.le hq3_le).trans_lt hp1_lt
    have hp1q3 : P.coeff 1 * Q.coeff 3 = 0 := by
      rw [← h4eq]
      exact (hb 4).resolve_right (by rw [h4eq]; exact h4lt.ne)
    have hq3 : Q.coeff 3 = 0 := (mul_eq_zero.mp hp1q3).resolve_left hp1_pos.ne'
    rw [hp3, hp2, hq3, zero_mul, zero_add, zero_add, add_zero] at h3eq
    have hlt := (mul_le_of_le_one_left hq2_pos.le hp1_lt.le).trans_lt hq2_lt
    exact rf_forbid (hb 3) (h3eq.symm ▸ mul_pos hp1_pos hq2_pos) (h3eq.symm ▸ hlt)
  · rw [hp3, hq3, zero_mul, mul_zero, zero_add, add_zero] at h4eq
    have hp2_lt : P.coeff 2 < 1 := by linarith [hq 2]
    have hq2_lt : Q.coeff 2 < 1 := by linarith [hp 2]
    have h4lt : P.coeff 2 * Q.coeff 2 < 1 :=
      (mul_le_of_le_one_right (hp 2) hq2_lt.le).trans_lt hp2_lt
    have hp2q2 : P.coeff 2 * Q.coeff 2 = 0 := by
      rw [← h4eq]
      exact (hb 4).resolve_right (by rw [h4eq]; exact h4lt.ne)
    rcases mul_eq_zero.mp hp2q2 with hp2 | hq2
    · have hq2_pos : 0 < Q.coeff 2 := by rw [hp2, zero_add] at h2sum; linarith
      rw [hp3, hp2, hq3, zero_mul, zero_add, zero_add, add_zero] at h3eq
      have hlt := (mul_le_of_le_one_left hq2_pos.le hp1_lt.le).trans_lt hq2_lt
      exact rf_forbid (hb 3) (h3eq.symm ▸ mul_pos hp1_pos hq2_pos) (h3eq.symm ▸ hlt)
    · have hp2_pos : 0 < P.coeff 2 := by rw [hq2, add_zero] at h2sum; linarith
      rw [hp3, hq2, hq3, mul_zero, zero_add, add_zero, add_zero] at h3eq
      have hlt := (mul_le_of_le_one_right hp2_pos.le hq1_lt.le).trans_lt hp2_lt
      exact rf_forbid (hb 3) (h3eq.symm ▸ mul_pos hp2_pos hq1_pos) (h3eq.symm ▸ hlt)
  · rw [hp2, hq2, zero_add] at h2sum
    linarith
  · have hp2_pos : 0 < P.coeff 2 := by rw [hq2, add_zero] at h2sum; linarith
    have hp2_lt : P.coeff 2 < 1 := by rw [hq2, add_zero] at h2sum; linarith
    rw [hq2, hq3, mul_zero, mul_zero, add_zero, add_zero] at h4eq
    have hp3_le : P.coeff 3 ≤ 1 := GreenFactorBounds.factor_coeff_upper P Q hp hq mq hb 3
    have h4lt : P.coeff 3 * Q.coeff 1 < 1 :=
      (mul_le_of_le_one_left hq1_pos.le hp3_le).trans_lt hq1_lt
    have hp3q1 : P.coeff 3 * Q.coeff 1 = 0 := by
      rw [← h4eq]
      exact (hb 4).resolve_right (by rw [h4eq]; exact h4lt.ne)
    have hp3 : P.coeff 3 = 0 := (mul_eq_zero.mp hp3q1).resolve_right hq1_pos.ne'
    rw [hp3, hq2, hq3, mul_zero, zero_add, add_zero, add_zero] at h3eq
    have hlt := (mul_le_of_le_one_right hp2_pos.le hq1_lt.le).trans_lt hp2_lt
    exact rf_forbid (hb 3) (h3eq.symm ▸ mul_pos hp2_pos hq1_pos) (h3eq.symm ▸ hlt)

private theorem coeff_mul_trinomial (a : ℝ) (j : ℕ) (Q : ℝ[X]) (k : ℕ) :
    ((1 + C a * X ^ j + X ^ 5) * Q).coeff k =
      Q.coeff k + (if j ≤ k then a * Q.coeff (k - j) else 0) +
        (if 5 ≤ k then Q.coeff (k - 5) else 0) := by
  rw [add_mul, add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  split_ifs <;> ring

private theorem no_fwd_gt_two_fifths {a : ℝ} (ha : 2 / 5 < a) (ha1 : a < 1)
    {Q : ℝ[X]} (hq : ∀ i, 0 ≤ Q.coeff i) (q0 : Q.coeff 0 = 1)
    (hb : ∀ k, ((1 + C a * X ^ 2 + X ^ 5) * Q).coeff k = 0 ∨
      ((1 + C a * X ^ 2 + X ^ 5) * Q).coeff k = 1) : False := by
  let q : ℕ → ℝ := Q.coeff
  have hq0 : q 0 = 1 := q0
  have step (k : ℕ) (hk : 5 ≤ k) :
      q k + (a * q (k - 2) + q (k - 5)) = 0 ∨ q k + (a * q (k - 2) + q (k - 5)) = 1 := by
    have hk2 : 2 ≤ k := by omega
    have h := hb k
    rw [coeff_mul_trinomial, if_pos hk2, if_pos hk, add_assoc] at h
    exact h
  have ha0 : 0 < a := by linarith
  have hk5 : q 5 + (a * q 3 + q 0) = 0 ∨ q 5 + (a * q 3 + q 0) = 1 := step 5 (by decide)
  rw [hq0] at hk5
  have hq5 : q 5 = 0 := by rcases hk5 with h | h <;> nlinarith [hq 5, hq 3]
  have haq3 : a * q 3 = 0 := by rcases hk5 with h | h <;> nlinarith [hq 5, hq 3]
  have hq3 : q 3 = 0 := (mul_eq_zero.mp haq3).resolve_left ha0.ne'
  have hk2 : q 2 + a * q 0 = 0 ∨ q 2 + a * q 0 = 1 := by
    simpa only [q, coeff_mul_trinomial, if_pos (by decide : 2 ≤ 2),
      if_neg (by decide : ¬ (5 ≤ 2)), add_zero] using hb 2
  rw [hq0, mul_one] at hk2
  have hq2 : q 2 = 1 - a := eq_one_sub_of_pos hk2 (hq 2) ha0
  have hk1 : q 1 = 0 ∨ q 1 = 1 := by
    simpa only [q, coeff_mul_trinomial, if_neg (by decide : ¬ (2 ≤ 1)),
      if_neg (by decide : ¬ (5 ≤ 1)), add_zero] using hb 1
  have hk3 : a * q 1 = 0 ∨ a * q 1 = 1 := by
    have h3 := hb 3
    rw [coeff_mul_trinomial, if_pos (by decide : 2 ≤ 3), if_neg (by decide : ¬ (5 ≤ 3))] at h3
    simpa only [q, hq3, zero_add, add_zero] using h3
  have hq1 : q 1 = 0 := by
    rcases hk1 with h | h
    · exact h
    · exfalso
      rw [h, mul_one] at hk3
      rcases hk3 with h0 | h1 <;> linarith
  have hk4 : q 4 + a * (1 - a) = 0 ∨ q 4 + a * (1 - a) = 1 := by
    have h4 := hb 4
    rw [coeff_mul_trinomial, if_pos (by decide : 2 ≤ 4), if_neg (by decide : ¬ (5 ≤ 4))] at h4
    simpa only [q, hq2, add_zero] using h4
  have hq4 : q 4 = 1 - a + a ^ 2 := by
    have h := eq_one_sub_of_pos hk4 (hq 4) (mul_pos ha0 (by linarith))
    linarith
  have hq7 : q 7 = a := by
    have h7 := step 7 (by decide)
    rw [hq5, hq2, mul_zero, zero_add] at h7
    have h := eq_one_sub_of_pos h7 (hq 7) (by linarith)
    linarith
  by_cases ha_half : 1 / 2 < a
  · have h9 := step 9 (by decide)
    rw [hq7, hq4] at h9
    have hb9 : 1 < a * a + (1 - a + a ^ 2) := by nlinarith
    exact absurd_of_gt_one h9 (hq 9) hb9
  · obtain ⟨u, v, hu, hv, hu_eq, hv_eq⟩ :
        ∃ u v : ℝ, 0 < u ∧ 0 ≤ v ∧ u = a - 2 / 5 ∧ v = 1 / 2 - a :=
      ⟨a - 2 / 5, 1 / 2 - a, by linarith, by linarith, rfl, rfl⟩
    have hb6 : 0 < a * q 4 + q 1 := by
      have hid : a * q 4 + q 1 =
          304 * v ^ 3 + 980 * u * v ^ 2 + 1050 * u ^ 2 * v + 375 * u ^ 3 := by
        rw [hq4, hq1, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq6 : q 6 = 1 - a + a ^ 2 - a ^ 3 := by
      have h := eq_one_sub_of_pos (step 6 (by decide)) (hq 6) hb6
      rw [h, hq4, hq1]; ring
    have hb8 : 0 < a * q 6 + q 3 := by
      have hid : a * q 6 + q 3 =
          2784 * v ^ 4 + 11560 * u * v ^ 3 + 17900 * u ^ 2 * v ^ 2 +
            12250 * u ^ 3 * v + 3125 * u ^ 4 := by
        rw [hq6, hq3, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq8 : q 8 = 1 - a + a ^ 2 - a ^ 3 + a ^ 4 := by
      have h := eq_one_sub_of_pos (step 8 (by decide)) (hq 8) hb8
      rw [h, hq6, hq3]; ring
    have hb9 : 0 < a * q 7 + q 4 := by
      have hid : a * q 7 + q 4 = 92 * v ^ 2 + 190 * u * v + 100 * u ^ 2 := by
        rw [hq7, hq4, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq9 : q 9 = a - 2 * a ^ 2 := by
      have h := eq_one_sub_of_pos (step 9 (by decide)) (hq 9) hb9
      rw [h, hq7, hq4]; ring
    have hb10 : 0 < a * q 8 + q 5 := by
      have hid : a * q 8 + q 5 =
          28864 * v ^ 5 + 149840 * u * v ^ 4 + 310600 * u ^ 2 * v ^ 3 +
            321500 * u ^ 3 * v ^ 2 + 166250 * u ^ 4 * v + 34375 * u ^ 5 := by
        rw [hq8, hq5, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq10 : q 10 = 1 - a + a ^ 2 - a ^ 3 + a ^ 4 - a ^ 5 := by
      have h := eq_one_sub_of_pos (step 10 (by decide)) (hq 10) hb10
      rw [h, hq8, hq5]; ring
    have hb11 : 0 < a * q 9 + q 6 := by
      have hid : a * q 9 + q 6 =
          728 * v ^ 3 + 2100 * u * v ^ 2 + 2000 * u ^ 2 * v + 625 * u ^ 3 := by
        rw [hq9, hq6, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq11 : q 11 = a - 2 * a ^ 2 + 3 * a ^ 3 := by
      have h := eq_one_sub_of_pos (step 11 (by decide)) (hq 11) hb11
      rw [h, hq9, hq6]; ring
    have hb12 : 0 < a * q 10 + q 7 := by
      have hid : a * q 10 + q 7 =
          684544 * v ^ 6 + 4256320 * u * v ^ 5 + 11008400 * u ^ 2 * v ^ 4 +
            15161000 * u ^ 3 * v ^ 3 + 11727500 * u ^ 4 * v ^ 2 +
            4831250 * u ^ 5 * v + 828125 * u ^ 6 := by
        rw [hq10, hq7, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq12 : q 12 = 1 - 2 * a + a ^ 2 - a ^ 3 + a ^ 4 - a ^ 5 + a ^ 6 := by
      have h := eq_one_sub_of_pos (step 12 (by decide)) (hq 12) hb12
      rw [h, hq10, hq7]; ring
    have hb13 : 0 < a * q 11 + q 8 := by
      have hid : a * q 11 + q 8 =
          8304 * v ^ 4 + 33400 * u * v ^ 3 + 50600 * u ^ 2 * v ^ 2 +
            34250 * u ^ 3 * v + 8750 * u ^ 4 := by
        rw [hq11, hq8, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq13 : q 13 = a - 2 * a ^ 2 + 3 * a ^ 3 - 4 * a ^ 4 := by
      have h := eq_one_sub_of_pos (step 13 (by decide)) (hq 13) hb13
      rw [h, hq11, hq8]; ring
    have hb14 : 0 < a * q 12 + q 9 := by
      have hid : a * q 12 + q 9 =
          2061824 * v ^ 7 + 13552000 * u * v ^ 6 + 37684800 * u ^ 2 * v ^ 5 +
            57314000 * u ^ 3 * v ^ 4 + 51285000 * u ^ 4 * v ^ 3 +
            26837500 * u ^ 5 * v ^ 2 + 7531250 * u ^ 6 * v + 859375 * u ^ 7 := by
        rw [hq12, hq9, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq14 : q 14 = 1 - 2 * a + 4 * a ^ 2 - a ^ 3 + a ^ 4 - a ^ 5 + a ^ 6 - a ^ 7 := by
      have h := eq_one_sub_of_pos (step 14 (by decide)) (hq 14) hb14
      rw [h, hq12, hq9]; ring
    have hb15 : 0 < a * q 13 + q 10 := by
      have hid : a * q 13 + q 10 =
          77920 * v ^ 5 + 385040 * u * v ^ 4 + 760000 * u ^ 2 * v ^ 3 +
            748500 * u ^ 3 * v ^ 2 + 367500 * u ^ 4 * v + 71875 * u ^ 5 := by
        rw [hq13, hq10, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq15 : q 15 = a - 2 * a ^ 2 + 3 * a ^ 3 - 4 * a ^ 4 + 5 * a ^ 5 := by
      have h := eq_one_sub_of_pos (step 15 (by decide)) (hq 15) hb15
      rw [h, hq13, hq10]; ring
    have hb17 : 0 < a * q 15 + q 12 := by
      have hid : a * q 15 + q 12 =
          403776 * v ^ 6 + 2313920 * u * v ^ 5 + 5526400 * u ^ 2 * v ^ 4 +
            7045000 * u ^ 3 * v ^ 3 + 5060000 * u ^ 4 * v ^ 2 +
            1943750 * u ^ 5 * v + 312500 * u ^ 6 := by
        rw [hq15, hq12, hu_eq, hv_eq]; ring
      rw [hid]; positivity
    have hq17 :
        q 17 = 2 * a - 2 * a ^ 2 + 3 * a ^ 3 - 4 * a ^ 4 + 5 * a ^ 5 - 6 * a ^ 6 := by
      have h := eq_one_sub_of_pos (step 17 (by decide)) (hq 17) hb17
      rw [h, hq15, hq12]; ring
    have h19 := step 19 (by decide)
    have hpos19 :
        0 < -2 + 6 * a - 3 * a ^ 2 + 4 * a ^ 3 - 5 * a ^ 4 + 6 * a ^ 5 - 7 * a ^ 6 := by
      have hid19 :
          -2 + 6 * a - 3 * a ^ 2 + 4 * a ^ 3 - 5 * a ^ 4 + 6 * a ^ 5 - 7 * a ^ 6 =
            80768 * v ^ 6 + 942400 * u * v ^ 5 + 3482000 * u ^ 2 * v ^ 4 +
              6116000 * u ^ 3 * v ^ 3 + 5667500 * u ^ 4 * v ^ 2 +
              2687500 * u ^ 5 * v + 515625 * u ^ 6 := by
        rw [hu_eq, hv_eq]; ring
      rw [hid19]; positivity
    have hdiff19 :
        a * q 17 + q 14 - 1 =
          a * (-2 + 6 * a - 3 * a ^ 2 + 4 * a ^ 3 - 5 * a ^ 4 + 6 * a ^ 5 - 7 * a ^ 6) := by
      rw [hq17, hq14]; ring
    have hgt19 : 1 < a * q 17 + q 14 := by
      have hm := mul_pos ha0 hpos19
      linarith only [hdiff19, hm]
    exact absurd_of_gt_one h19 (hq 19) hgt19

private theorem no_rev_le_two_fifths {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 2 / 5)
    {R : ℝ[X]} (hr : ∀ i, 0 ≤ R.coeff i) (r0 : R.coeff 0 = 1)
    (hb : ∀ k, ((1 + C a * X ^ 3 + X ^ 5) * R).coeff k = 0 ∨
      ((1 + C a * X ^ 3 + X ^ 5) * R).coeff k = 1) : False := by
  let r : ℕ → ℝ := R.coeff
  have hr0 : r 0 = 1 := r0
  have step (k : ℕ) (hk : 5 ≤ k) :
      r k + (a * r (k - 3) + r (k - 5)) = 0 ∨ r k + (a * r (k - 3) + r (k - 5)) = 1 := by
    have hk3 : 3 ≤ k := by omega
    have h := hb k
    rw [coeff_mul_trinomial, if_pos hk3, if_pos hk, add_assoc] at h
    exact h
  have ha1 : a < 1 := by linarith
  have hk5 : r 5 + (a * r 2 + r 0) = 0 ∨ r 5 + (a * r 2 + r 0) = 1 := step 5 (by decide)
  rw [hr0] at hk5
  have hr5 : r 5 = 0 := by rcases hk5 with h | h <;> nlinarith [hr 5, hr 2]
  have har2 : a * r 2 = 0 := by rcases hk5 with h | h <;> nlinarith [hr 5, hr 2]
  have hr2 : r 2 = 0 := (mul_eq_zero.mp har2).resolve_left ha0.ne'
  have hk3 : r 3 + a * r 0 = 0 ∨ r 3 + a * r 0 = 1 := by
    simpa only [r, coeff_mul_trinomial, if_pos (by decide : 3 ≤ 3),
      if_neg (by decide : ¬ (5 ≤ 3)), add_zero] using hb 3
  rw [hr0, mul_one] at hk3
  have hr3 : r 3 = 1 - a := eq_one_sub_of_pos hk3 (hr 3) ha0
  have hk1 : r 1 = 0 ∨ r 1 = 1 := by
    simpa only [r, coeff_mul_trinomial, if_neg (by decide : ¬ (3 ≤ 1)),
      if_neg (by decide : ¬ (5 ≤ 1)), add_zero] using hb 1
  have hb6 : 0 < a * (1 - a) := mul_pos ha0 (by linarith)
  have hr1 : r 1 = 0 := by
    rcases hk1 with h | h
    · exact h
    · exfalso
      have h6 := step 6 (by decide)
      rw [hr3, h] at h6
      exact absurd_of_gt_one h6 (hr 6) (by linarith)
  have hr6 : r 6 = 1 - a + a ^ 2 := by
    have h := eq_one_sub_of_pos (step 6 (by decide)) (hr 6) (by rw [hr3, hr1, add_zero]; exact hb6)
    rw [hr3, hr1] at h
    linarith
  have hk4 : r 4 = 0 ∨ r 4 = 1 := by
    have h4 := hb 4
    rw [coeff_mul_trinomial, if_pos (by decide : 3 ≤ 4), if_neg (by decide : ¬ (5 ≤ 4))] at h4
    simpa only [r, hr1, mul_zero, add_zero] using h4
  have hb9 : 0 < a * (1 - a + a ^ 2) := by
    have hp : 0 < 1 - a + a ^ 2 := by nlinarith
    exact mul_pos ha0 hp
  have hr4 : r 4 = 0 := by
    rcases hk4 with h | h
    · exact h
    · exfalso
      have h9 := step 9 (by decide)
      rw [hr6, h] at h9
      exact absurd_of_gt_one h9 (hr 9) (by linarith)
  have hr9 : r 9 = 1 - a + a ^ 2 - a ^ 3 := by
    have h := eq_one_sub_of_pos (step 9 (by decide)) (hr 9) (by rw [hr6, hr4, add_zero]; exact hb9)
    rw [hr6, hr4] at h
    linarith
  have hr8 : r 8 = a := by
    have h8 := step 8 (by decide)
    rw [hr5, hr3, mul_zero, zero_add] at h8
    have h := eq_one_sub_of_pos h8 (hr 8) (by linarith)
    linarith
  have hb11 : 0 < a * r 8 + r 6 := by
    rw [hr8, hr6]
    nlinarith
  have hr11 : r 11 = a - 2 * a ^ 2 := by
    have h := eq_one_sub_of_pos (step 11 (by decide)) (hr 11) hb11
    rw [hr8, hr6] at h
    linarith
  have hk7 : r 7 = 0 ∨ r 7 = 1 := by
    have h7 := step 7 (by decide)
    simpa only [hr4, hr2, mul_zero, add_zero] using h7
  have hb12 : 0 < a * (1 - a + a ^ 2 - a ^ 3) := by
    have hid : 1 - a + a ^ 2 - a ^ 3 = (1 - a) * (1 + a ^ 2) := by ring
    rw [hid]
    exact mul_pos ha0 (mul_pos (by linarith) (by positivity))
  have hr7 : r 7 = 0 := by
    rcases hk7 with h | h
    · exact h
    · exfalso
      have h12 := step 12 (by decide)
      rw [hr9, h] at h12
      exact absurd_of_gt_one h12 (hr 12) (by linarith)
  have hr12 : r 12 = 1 - a + a ^ 2 - a ^ 3 + a ^ 4 := by
    have h :=
      eq_one_sub_of_pos (step 12 (by decide)) (hr 12) (by rw [hr9, hr7, add_zero]; exact hb12)
    rw [hr9, hr7] at h
    linarith
  have hk10 : r 10 = 0 ∨ r 10 = 1 := by
    have h10 := step 10 (by decide)
    simpa only [hr7, hr5, mul_zero, add_zero] using h10
  have hb15 : 0 < a * (1 - a + a ^ 2 - a ^ 3 + a ^ 4) := by
    have hid : 1 - a + a ^ 2 - a ^ 3 + a ^ 4 = (1 - a) + a ^ 2 * (1 - a) + a ^ 4 := by ring
    rw [hid]
    exact mul_pos ha0 (by nlinarith)
  have hr10 : r 10 = 0 := by
    rcases hk10 with h | h
    · exact h
    · exfalso
      have h15 := step 15 (by decide)
      rw [hr12, h] at h15
      exact absurd_of_gt_one h15 (hr 15) (by linarith)
  have hr15 : r 15 = 1 - a + a ^ 2 - a ^ 3 + a ^ 4 - a ^ 5 := by
    have h :=
      eq_one_sub_of_pos (step 15 (by decide)) (hr 15) (by rw [hr12, hr10, add_zero]; exact hb15)
    rw [hr12, hr10] at h
    linarith
  obtain ⟨u, v, hu, hv, hu_eq, hv_eq⟩ :
      ∃ u v : ℝ, 0 < u ∧ 0 ≤ v ∧ u = a ∧ v = 2 / 5 - a :=
    ⟨a, 2 / 5 - a, ha0, by linarith only [ha], rfl, rfl⟩
  have hr13 : r 13 = 1 - a := by
    have hb13 : 0 < a * r 10 + r 8 := by rw [hr10, hr8]; linarith only [ha0]
    have h := eq_one_sub_of_pos (step 13 (by decide)) (hr 13) hb13
    rw [h, hr10, hr8]; ring
  have hb14 : 0 < a * r 11 + r 9 := by
    have hid : 8 * (a * r 11 + r 9) =
        125 * v ^ 3 + 325 * u * v ^ 2 + 315 * u ^ 2 * v + 91 * u ^ 3 := by
      rw [hr11, hr9, hu_eq, hv_eq]; ring
    linarith only [show 0 < 8 * (a * r 11 + r 9) by rw [hid]; positivity]
  have hr14 : r 14 = a - 2 * a ^ 2 + 3 * a ^ 3 := by
    have h := eq_one_sub_of_pos (step 14 (by decide)) (hr 14) hb14
    rw [h, hr11, hr9]; ring
  have hb16 : 0 < a * r 13 + r 11 := by
    rw [hr13, hr11]
    have hid : a * (1 - a) + (a - 2 * a ^ 2) = a * (2 - 3 * a) := by ring
    rw [hid]
    exact mul_pos ha0 (by linarith only [ha])
  have hr16 : r 16 = 1 - 2 * a + 3 * a ^ 2 := by
    have h := eq_one_sub_of_pos (step 16 (by decide)) (hr 16) hb16
    rw [h, hr13, hr11]; ring
  have hb17 : 0 < a * r 14 + r 12 := by
    have hid : 16 * (a * r 14 + r 12) =
        625 * v ^ 4 + 2250 * u * v ^ 3 + 3200 * u ^ 2 * v ^ 2 +
          2030 * u ^ 3 * v + 519 * u ^ 4 := by
      rw [hr14, hr12, hu_eq, hv_eq]; ring
    linarith only [show 0 < 16 * (a * r 14 + r 12) by rw [hid]; positivity]
  have hr17 : r 17 = a - 2 * a ^ 2 + 3 * a ^ 3 - 4 * a ^ 4 := by
    have h := eq_one_sub_of_pos (step 17 (by decide)) (hr 17) hb17
    rw [h, hr14, hr12]; ring
  have hb18 : 0 < a * r 15 + r 13 := by
    have hid : 64 * (a * r 15 + r 13) =
        15625 * v ^ 6 + 93750 * u * v ^ 5 + 231875 * u ^ 2 * v ^ 4 +
          303500 * u ^ 3 * v ^ 3 + 221975 * u ^ 4 * v ^ 2 +
          86110 * u ^ 5 * v + 13821 * u ^ 6 := by
      rw [hr15, hr13, hu_eq, hv_eq]; ring
    linarith only [show 0 < 64 * (a * r 15 + r 13) by rw [hid]; positivity]
  have hr18 : r 18 = a ^ 2 - a ^ 3 + a ^ 4 - a ^ 5 + a ^ 6 := by
    have h := eq_one_sub_of_pos (step 18 (by decide)) (hr 18) hb18
    rw [h, hr15, hr13]; ring
  have hb19 : 0 < a * r 16 + r 14 := by
    have hpos : 0 < 2 - 4 * a + 6 * a ^ 2 := by
      have hid : 2 * (2 - 4 * a + 6 * a ^ 2) = 25 * v ^ 2 + 30 * u * v + 17 * u ^ 2 := by
        rw [hu_eq, hv_eq]; ring
      linarith only [show 0 < 2 * (2 - 4 * a + 6 * a ^ 2) by rw [hid]; positivity]
    have hid' : a * r 16 + r 14 = a * (2 - 4 * a + 6 * a ^ 2) := by
      rw [hr16, hr14]; ring
    rw [hid']
    exact mul_pos ha0 hpos
  have hr19 : r 19 = 1 - 2 * a + 4 * a ^ 2 - 6 * a ^ 3 := by
    have h := eq_one_sub_of_pos (step 19 (by decide)) (hr 19) hb19
    rw [h, hr16, hr14]; ring
  have hb20 : 0 < a * r 17 + r 15 := by
    have hid : 32 * (a * r 17 + r 15) =
        3125 * v ^ 5 + 14375 * u * v ^ 4 + 27250 * u ^ 2 * v ^ 3 +
          26150 * u ^ 3 * v ^ 2 + 12745 * u ^ 4 * v + 2435 * u ^ 5 := by
      rw [hr17, hr15, hu_eq, hv_eq]; ring
    linarith only [show 0 < 32 * (a * r 17 + r 15) by rw [hid]; positivity]
  have hr20 : r 20 = a - 2 * a ^ 2 + 3 * a ^ 3 - 4 * a ^ 4 + 5 * a ^ 5 := by
    have h := eq_one_sub_of_pos (step 20 (by decide)) (hr 20) hb20
    rw [h, hr17, hr15]; ring
  have hb22 : 0 < a * r 19 + r 17 := by
    have hpos : 0 < 2 - 4 * a + 7 * a ^ 2 - 10 * a ^ 3 := by
      have hid : 4 * (2 - 4 * a + 7 * a ^ 2 - 10 * a ^ 3) =
          125 * v ^ 3 + 275 * u * v ^ 2 + 245 * u ^ 2 * v + 55 * u ^ 3 := by
        rw [hu_eq, hv_eq]; ring
      linarith only [show 0 < 4 * (2 - 4 * a + 7 * a ^ 2 - 10 * a ^ 3) by rw [hid]; positivity]
    have hid' : a * r 19 + r 17 = a * (2 - 4 * a + 7 * a ^ 2 - 10 * a ^ 3) := by
      rw [hr19, hr17]; ring
    rw [hid']
    exact mul_pos ha0 hpos
  have hr22 : r 22 = 1 - 2 * a + 4 * a ^ 2 - 7 * a ^ 3 + 10 * a ^ 4 := by
    have h := eq_one_sub_of_pos (step 22 (by decide)) (hr 22) hb22
    rw [h, hr19, hr17]; ring
  have hb23 : 0 < a * r 20 + r 18 := by
    have hpos : 0 < 2 - 3 * a + 4 * a ^ 2 - 5 * a ^ 3 + 6 * a ^ 4 := by
      have hid : 8 * (2 - 3 * a + 4 * a ^ 2 - 5 * a ^ 3 + 6 * a ^ 4) =
          625 * v ^ 4 + 2125 * u * v ^ 3 + 2825 * u ^ 2 * v ^ 2 +
            1675 * u ^ 3 * v + 398 * u ^ 4 := by
        rw [hu_eq, hv_eq]; ring
      linarith only [show 0 < 8 * (2 - 3 * a + 4 * a ^ 2 - 5 * a ^ 3 + 6 * a ^ 4) by
        rw [hid]; positivity]
    have hid' : a * r 20 + r 18 =
        a ^ 2 * (2 - 3 * a + 4 * a ^ 2 - 5 * a ^ 3 + 6 * a ^ 4) := by
      rw [hr20, hr18]; ring
    rw [hid']
    exact mul_pos (sq_pos_of_pos ha0) hpos
  have hr23 : r 23 = 1 - 2 * a ^ 2 + 3 * a ^ 3 - 4 * a ^ 4 + 5 * a ^ 5 - 6 * a ^ 6 := by
    have h := eq_one_sub_of_pos (step 23 (by decide)) (hr 23) hb23
    rw [h, hr20, hr18]; ring
  have hb25 : 0 < a * r 22 + r 20 := by
    have hpos : 0 < 2 - 4 * a + 7 * a ^ 2 - 11 * a ^ 3 + 15 * a ^ 4 := by
      have hid : 8 * (2 - 4 * a + 7 * a ^ 2 - 11 * a ^ 3 + 15 * a ^ 4) =
          625 * v ^ 4 + 2000 * u * v ^ 3 + 2600 * u ^ 2 * v ^ 2 +
            1480 * u ^ 3 * v + 375 * u ^ 4 := by
        rw [hu_eq, hv_eq]; ring
      linarith only [show 0 < 8 * (2 - 4 * a + 7 * a ^ 2 - 11 * a ^ 3 + 15 * a ^ 4) by
        rw [hid]; positivity]
    have hid' : a * r 22 + r 20 =
        a * (2 - 4 * a + 7 * a ^ 2 - 11 * a ^ 3 + 15 * a ^ 4) := by
      rw [hr22, hr20]; ring
    rw [hid']
    exact mul_pos ha0 hpos
  have hr25 : r 25 = 1 - 2 * a + 4 * a ^ 2 - 7 * a ^ 3 + 11 * a ^ 4 - 15 * a ^ 5 := by
    have h := eq_one_sub_of_pos (step 25 (by decide)) (hr 25) hb25
    rw [h, hr22, hr20]; ring
  have h28 := step 28 (by decide)
  have hpos28 : 0 < 1 - 4 * a + 7 * a ^ 2 - 11 * a ^ 3 + 16 * a ^ 4 - 21 * a ^ 5 := by
    have hid28 : 32 * (1 - 4 * a + 7 * a ^ 2 - 11 * a ^ 3 + 16 * a ^ 4 - 21 * a ^ 5) =
        3125 * v ^ 5 + 10625 * u * v ^ 4 + 14750 * u ^ 2 * v ^ 3 +
          9550 * u ^ 3 * v ^ 2 + 3005 * u ^ 4 * v + 33 * u ^ 5 := by
      rw [hu_eq, hv_eq]; ring
    linarith only [show 0 < 32 * (1 - 4 * a + 7 * a ^ 2 - 11 * a ^ 3 + 16 * a ^ 4 - 21 * a ^ 5) by
      rw [hid28]; positivity]
  have hdiff28 : a * r 25 + r 23 - 1 =
      a * (1 - 4 * a + 7 * a ^ 2 - 11 * a ^ 3 + 16 * a ^ 4 - 21 * a ^ 5) := by
    rw [hr25, hr23]; ring
  have hgt28 : 1 < a * r 25 + r 23 := by
    have hm := mul_pos ha0 hpos28
    linarith only [hdiff28, hm]
  exact absurd_of_gt_one h28 (hr 28) hgt28

private theorem second_binary_deg5 {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d5 : P.natDegree = 5)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (first : P.coeff 1 = 0 ∨ P.coeff 1 = 1)
    (fourth : P.coeff 4 = 0 ∨ P.coeff 4 = 1) :
    P.coeff 2 = 0 ∨ P.coeff 2 = 1 := by
  by_cases ha0 : P.coeff 2 = 0
  · exact Or.inl ha0
  by_cases ha1 : P.coeff 2 = 1
  · exact Or.inr ha1
  exfalso
  set a : ℝ := P.coeff 2
  have ha_pos : 0 < a := lt_of_le_of_ne (hp 2) (Ne.symm ha0)
  have ha_lt : a < 1 :=
    lt_of_le_of_ne (GreenFactorBounds.factor_coeff_upper P Q hp hq mq hb 2) ha1
  have hp1q1 : P.coeff 1 * Q.coeff 1 = 0 := by
    rcases first with h1 | h1
    · rw [h1, zero_mul]
    · rw [h1, one_mul]
      have hc1 := conv_one P Q p0 q0
      have hu1 : (P * Q).coeff 1 ≤ 1 := by rcases hb 1 with h | h <;> linarith
      linarith [hq 1]
  have hq2 : Q.coeff 2 = 1 - a := by
    have hc2 := conv_two P Q p0 q0
    rw [hp1q1, add_zero] at hc2
    have hc2b := hb 2
    rw [hc2, add_comm a (Q.coeff 2)] at hc2b
    have h := eq_one_sub_of_pos hc2b (hq 2) ha_pos
    linarith
  have hq2_pos : 0 < Q.coeff 2 := by rw [hq2]; linarith
  have m32 := saturated_deg5 mp q0 hp hq hb d5 3 2 (by decide) (by decide)
  have m23 := saturated_deg5 mp q0 hp hq hb d5 2 3 (by decide) (by decide)
  have hp3 : P.coeff 3 = 0 := (mul_eq_zero.mp m32).resolve_right hq2_pos.ne'
  have hq3 : Q.coeff 3 = 0 := (mul_eq_zero.mp m23).resolve_left ha_pos.ne'
  have h4eq := conv_four P Q p0 q0
  rw [hp3, hq3, zero_mul, mul_zero, add_zero, add_zero] at h4eq
  have haq2_pos : 0 < a * Q.coeff 2 := mul_pos ha_pos hq2_pos
  have hp4 : P.coeff 4 = 0 := by
    rcases fourth with h | h
    · exact h
    · exfalso
      have hb4 := hb 4
      rw [h4eq, h] at hb4
      rcases hb4 with z | z <;> linarith [hq 4]
  have hq4_pos : 0 < Q.coeff 4 := by
    have hb4 := hb 4
    rw [h4eq, hp4, zero_add] at hb4
    have haq2_lt : a * Q.coeff 2 < 1 := by
      have hq2_lt : Q.coeff 2 < 1 := by rw [hq2]; linarith
      exact (mul_le_of_le_one_right ha_pos.le hq2_lt.le).trans_lt ha_lt
    have h4val : a * Q.coeff 2 + Q.coeff 4 = 1 := by
      rcases hb4 with z | z <;> linarith [hq 4]
    linarith
  have m14 := saturated_deg5 mp q0 hp hq hb d5 1 4 (by decide) (by decide)
  have hp1 : P.coeff 1 = 0 := (mul_eq_zero.mp m14).resolve_right hq4_pos.ne'
  have hP_eq : P = 1 + C a * X ^ 2 + X ^ 5 := by
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rcases Nat.lt_trichotomy k 5 with hk | rfl | hk
    · have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · simp [p0]
      · simp [hp1]
      · simp [a]
      · simp [hp3]
      · simp [hp4]
    · have htop : P.coeff 5 = 1 := by simpa only [d5] using mp.coeff_natDegree
      simp [htop]
    · have hzero : P.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k)
      have hn0 : k ≠ 0 := by omega
      have hn2 : k ≠ 2 := by omega
      have hn5 : k ≠ 5 := by omega
      simp [hzero, hn0, hn2, hn5]
  by_cases ha_le : a ≤ 2 / 5
  · obtain ⟨mqr, hqr, q0r, _⟩ := reverseFacts Q mq hq q0
    have hP_rev : P.reverse = 1 + C a * X ^ 3 + X ^ 5 := by
      have hdeg := (reverseFacts P mp hp p0).2.2.2
      ext k
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rcases Nat.lt_trichotomy k 5 with hk | rfl | hk
      · rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d5]; omega), d5]
        have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · have htop : P.coeff 5 = 1 := by simpa only [d5] using mp.coeff_natDegree
          simp [htop]
        · simp [hp4]
        · simp [hp3]
        · simp [a]
        · simp [hp1]
      · rw [Polynomial.coeff_reverse, Polynomial.revAt_le (d5 ▸ le_rfl)]
        simp [d5, p0]
      · have hzero : P.reverse.coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.reverse.natDegree < k)
        have hn0 : k ≠ 0 := by omega
        have hn3 : k ≠ 3 := by omega
        have hn5 : k ≠ 5 := by omega
        simp [hzero, hn0, hn3, hn5]
    have hbrev := reverse_mul_binary hb
    rw [hP_rev] at hbrev
    exact no_rev_le_two_fifths ha_pos ha_le hqr q0r hbrev
  · have ha_gt : 2 / 5 < a := lt_of_not_ge ha_le
    have hbfwd := hb
    rw [hP_eq] at hbfwd
    exact no_fwd_gt_two_fifths ha_gt ha_lt hq q0 hbfwd

theorem deg5_binary {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d5 : P.natDegree = 5)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
  have first := first_binary_deg5 mp mq hp hq p0 q0 d5 hb
  obtain ⟨mpr, hpr, p0r, pdeg⟩ := reverseFacts P mp hp p0
  obtain ⟨mqr, hqr, q0r, _⟩ := reverseFacts Q mq hq q0
  have d5r : P.reverse.natDegree = 5 := pdeg.trans d5
  have hbr := reverse_mul_binary hb
  have fourth_rev := first_binary_deg5 mpr mqr hpr hqr p0r q0r d5r hbr
  have fourth : P.coeff 4 = 0 ∨ P.coeff 4 = 1 := by
    rwa [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d5]; omega), d5] at fourth_rev
  have first_rev : P.reverse.coeff 1 = 0 ∨ P.reverse.coeff 1 = 1 := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d5]; omega), d5]
    exact fourth
  have fourth_rev' : P.reverse.coeff 4 = 0 ∨ P.reverse.coeff 4 = 1 := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d5]; omega), d5]
    exact first
  have second := second_binary_deg5 mp mq hp hq p0 q0 d5 hb first fourth
  have third_rev := second_binary_deg5 mpr mqr hpr hqr p0r q0r d5r hbr first_rev fourth_rev'
  have third : P.coeff 3 = 0 ∨ P.coeff 3 = 1 := by
    rwa [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d5]; omega), d5] at third_rev
  intro i
  by_cases hi : P.natDegree < i
  · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  · have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = P.natDegree := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr p0
    · exact first
    · exact second
    · exact third
    · exact fourth
    · exact Or.inr mp.coeff_natDegree

end OMA.Green28Deg5

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Green28.green_28.R2.H2.R1.lean (via LTS Wiki)
open Polynomial Finset

namespace OMA.Green28TotallyReal

-- ## Elementary bounds

/-- One term of a product coefficient is at most the coefficient (nonnegative coefficients). -/
lemma mul_coeff_le {P Q : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (i j : ℕ) :
    P.coeff i * Q.coeff j ≤ (P * Q).coeff (i + j) := by
  rw [coeff_mul]
  have hmem : (i, j) ∈ antidiagonal (i + j) := mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
    (fun x _ => mul_nonneg (hp _) (hq _)) hmem

/-- Every coefficient of `P` is at most `1`. -/
lemma coeff_le_one {P Q : ℝ[X]} (hQ : Q.Monic) (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (i : ℕ) :
    P.coeff i ≤ 1 := by
  have h := mul_coeff_le hp hq i Q.natDegree
  rw [hQ.coeff_natDegree, mul_one] at h
  rcases hR (i + Q.natDegree) with h0 | h1 <;> linarith

/-- The coefficient of `P * Q` at `t ≥ 1`: the two end terms plus the inner terms. -/
lemma coeff_split (P Q : ℝ[X]) {t : ℕ} (ht : t ≠ 0) :
    (P * Q).coeff t = P.coeff 0 * Q.coeff t + P.coeff t * Q.coeff 0 +
      ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 := by
  have ha : ((0 : ℕ), t) ∈ antidiagonal t := mem_antidiagonal.mpr (zero_add t)
  have hb : (t, (0 : ℕ)) ∈ (antidiagonal t).erase (0, t) := by
    refine Finset.mem_erase.mpr ⟨?_, mem_antidiagonal.mpr (add_zero t)⟩
    intro h
    exact ht (congrArg Prod.fst h)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb]
  ring

/-- A finite sum of natural-number values is a natural number. -/
lemma sum_nat {s : Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℝ} (h : ∀ x ∈ s, ∃ m : ℕ, f x = m) :
    ∃ m : ℕ, ∑ x ∈ s, f x = m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m1, hm1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨m2, hm2⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact ⟨m1 + m2, by rw [Finset.sum_insert ha, hm1, hm2]; push_cast; ring⟩

-- ## The trace inequality

/-- In a number field all of whose complex embeddings are real, an algebraic integer `g` has
`trace (g ^ 2 - g) ≥ 0`, and the trace vanishes only when every conjugate of `g` is `0` or `1`.
With `w = 2 g - 1`, a nonzero algebraic integer, the norm of `w` is a nonzero integer, so the
squares of the conjugates of `w` have product at least `1`, and `log x ≤ x - 1` gives
`∑ (σ(w) ^ 2 - 1) ≥ 0`. -/
lemma trace_sq_sub_self {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (hTR : ∀ (σ : K →ₐ[ℚ] ℂ) (y : K), (σ y).im = 0) (g : K) (hg : IsIntegral ℤ g) :
    0 ≤ Algebra.trace ℚ K (g ^ 2 - g) ∧
      (Algebra.trace ℚ K (g ^ 2 - g) = 0 → ∀ σ : K →ₐ[ℚ] ℂ, σ g = 0 ∨ σ g = 1) := by
  classical
  have : CharZero K := algebraRat.charZero K
  have h2 : IsIntegral ℤ (2 : K) := by
    have := isIntegral_algebraMap (R := ℤ) (A := K) (x := 2)
    simpa using this
  set w : K := 2 * g - 1 with hw
  have hwint : IsIntegral ℤ w := (h2.mul hg).sub isIntegral_one
  have hw0 : w ≠ 0 := by
    intro h0
    have hg2 : g = algebraMap ℚ K (1 / 2) := by
      have h1 : 2 * g = 1 := by
        have := h0
        rw [hw] at this
        linear_combination this
      rw [map_div₀, map_one, map_ofNat, eq_div_iff (two_ne_zero)]
      linear_combination h1
    rw [hg2] at hg
    have hq : IsIntegral ℤ (1 / 2 : ℚ) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hg
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    have hz' : (2 * z : ℚ) = 1 := by
      have : ((z : ℤ) : ℚ) = 1 / 2 := hz
      rw [this]
      norm_num
    have hz2 : 2 * z = 1 := by exact_mod_cast hz'
    omega
  have hnint : IsIntegral ℤ (Algebra.norm ℚ w) := Algebra.isIntegral_norm ℚ hwint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnint
  have hz' : ((z : ℤ) : ℚ) = Algebra.norm ℚ w := hz
  have hn0 : Algebra.norm ℚ w ≠ 0 := Algebra.norm_ne_zero_iff.mpr hw0
  have hz0 : z ≠ 0 := by
    intro h
    apply hn0
    rw [← hz', h]
    simp
  have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have h1 : 1 ≤ z ^ 2 := by
      have := Int.one_le_abs hz0
      nlinarith [sq_abs z, abs_nonneg z]
    exact_mod_cast h1
  -- the real conjugates of `w`
  let x : (K →ₐ[ℚ] ℂ) → ℝ := fun σ => (σ w).re
  have hx : ∀ σ : K →ₐ[ℚ] ℂ, σ w = ((x σ : ℝ) : ℂ) := by
    intro σ
    apply Complex.ext
    · simp [x]
    · simp [hTR σ w]
  have hxne : ∀ σ : K →ₐ[ℚ] ℂ, x σ ≠ 0 := by
    intro σ h0
    have h1 : σ w = 0 := by rw [hx σ, h0]; simp
    exact hw0 ((map_eq_zero σ).mp h1)
  have hprod : ∏ σ : K →ₐ[ℚ] ℂ, x σ = (z : ℝ) := by
    have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ w
    rw [← hz'] at h1
    have h2 : ∏ σ : K →ₐ[ℚ] ℂ, σ w = ((∏ σ : K →ₐ[ℚ] ℂ, x σ : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl (fun σ _ => hx σ)
    rw [h2] at h1
    have h3 : (algebraMap ℚ ℂ) ((z : ℤ) : ℚ) = (((z : ℤ) : ℝ) : ℂ) := by simp
    rw [h3] at h1
    exact (Complex.ofReal_injective h1).symm
  have hprod2 : ∏ σ : K →ₐ[ℚ] ℂ, (x σ) ^ 2 = (z : ℝ) ^ 2 := by
    rw [Finset.prod_pow, hprod]
  have hpos : ∀ σ : K →ₐ[ℚ] ℂ, 0 < (x σ) ^ 2 := fun σ => by positivity [hxne σ]
  have hlog : 0 ≤ ∑ σ : K →ₐ[ℚ] ℂ, Real.log ((x σ) ^ 2) := by
    rw [← Real.log_prod (fun σ _ => (hpos σ).ne'), hprod2]
    exact Real.log_nonneg hz1
  have hterm : ∀ σ : K →ₐ[ℚ] ℂ, Real.log ((x σ) ^ 2) ≤ (x σ) ^ 2 - 1 :=
    fun σ => Real.log_le_sub_one_of_pos (hpos σ)
  have hsum : 0 ≤ ∑ σ : K →ₐ[ℚ] ℂ, ((x σ) ^ 2 - 1) :=
    le_trans hlog (Finset.sum_le_sum (fun σ _ => hterm σ))
  -- the trace in terms of the conjugates
  have hgw : g ^ 2 - g = (w ^ 2 - 1) / 4 := by
    rw [hw]
    field_simp
    ring
  have hσ : ∀ σ : K →ₐ[ℚ] ℂ, σ (g ^ 2 - g) = (((x σ) ^ 2 - 1) / 4 : ℝ) := by
    intro σ
    rw [hgw, map_div₀, map_sub, map_pow, map_one, map_ofNat, hx σ]
    push_cast
    ring
  have htr : ((Algebra.trace ℚ K (g ^ 2 - g) : ℚ) : ℝ) =
      (∑ σ : K →ₐ[ℚ] ℂ, ((x σ) ^ 2 - 1)) / 4 := by
    have h1 := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := g ^ 2 - g)
    have h2 : ∑ σ : K →ₐ[ℚ] ℂ, σ (g ^ 2 - g) =
        (((∑ σ : K →ₐ[ℚ] ℂ, ((x σ) ^ 2 - 1)) / 4 : ℝ) : ℂ) := by
      rw [Finset.sum_div, Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun σ _ => hσ σ)
    rw [h2] at h1
    have h3 : (algebraMap ℚ ℂ) (Algebra.trace ℚ K (g ^ 2 - g)) =
        (((Algebra.trace ℚ K (g ^ 2 - g) : ℚ) : ℝ) : ℂ) := by simp
    rw [h3] at h1
    exact Complex.ofReal_injective h1
  constructor
  · have h : (0 : ℝ) ≤ ((Algebra.trace ℚ K (g ^ 2 - g) : ℚ) : ℝ) := by
      rw [htr]
      positivity
    exact_mod_cast h
  · intro h0 σ
    have hs0 : ∑ σ : K →ₐ[ℚ] ℂ, ((x σ) ^ 2 - 1) = 0 := by
      have : ((Algebra.trace ℚ K (g ^ 2 - g) : ℚ) : ℝ) = 0 := by rw [h0]; simp
      rw [htr] at this
      linarith
    have hone : (x σ) ^ 2 = 1 := by
      by_contra hne
      have hlt : ∑ τ : K →ₐ[ℚ] ℂ, Real.log ((x τ) ^ 2) < ∑ τ : K →ₐ[ℚ] ℂ, ((x τ) ^ 2 - 1) :=
        Finset.sum_lt_sum (fun τ _ => hterm τ)
          ⟨σ, Finset.mem_univ σ, Real.log_lt_sub_one_of_pos (hpos σ) hne⟩
      linarith
    have hxσ : x σ = 1 ∨ x σ = -1 := by
      have hmul : (x σ - 1) * (x σ + 1) = 0 := by linear_combination hone
      rcases mul_eq_zero.mp hmul with h | h
      · left; linarith
      · right; linarith
    have hwσ : σ w = 2 * σ g - 1 := by
      rw [hw, map_sub, map_mul, map_one, map_ofNat]
    rcases hxσ with h1 | h1
    · right
      have : (2 : ℂ) * σ g - 1 = 1 := by rw [← hwσ, hx σ, h1]; simp
      linear_combination this / 2
    · left
      have : (2 : ℂ) * σ g - 1 = -1 := by rw [← hwσ, hx σ, h1]; simp
      linear_combination this / 2

-- ## The flip `P * Q.mirror`

/-- The coefficients of `P * Q.mirror` and of `P * Q` have the same sum (evaluate at `1`). -/
lemma sum_coeff_flip (P Q : ℝ[X]) :
    ∑ s ∈ range (P.natDegree + Q.natDegree + 1), (P * Q.mirror).coeff s =
      ∑ s ∈ range (P.natDegree + Q.natDegree + 1), (P * Q).coeff s := by
  have h1 : (P * Q.mirror).natDegree < P.natDegree + Q.natDegree + 1 := by
    have := natDegree_mul_le (p := P) (q := Q.mirror)
    rw [mirror_natDegree] at this
    omega
  have h2 : (P * Q).natDegree < P.natDegree + Q.natDegree + 1 := by
    have := natDegree_mul_le (p := P) (q := Q)
    omega
  have e1 := eval_eq_sum_range' h1 (1 : ℝ)
  have e2 := eval_eq_sum_range' h2 (1 : ℝ)
  simp only [one_pow, mul_one] at e1 e2
  rw [← e1, ← e2, eval_mul, eval_mul, mirror_eval_one]

/-- The coefficients of `P * Q.mirror` and of `P * Q` have the same sum of squares: both are the
middle coefficient of `(P * Q) * (P * Q).mirror = (P * Q.mirror) * (P * Q.mirror).mirror`. -/
lemma sum_sq_coeff_flip (P Q : ℝ[X]) :
    ∑ s ∈ range (P.natDegree + Q.natDegree + 1), (P * Q.mirror).coeff s ^ 2 =
      ∑ s ∈ range (P.natDegree + Q.natDegree + 1), (P * Q).coeff s ^ 2 := by
  by_cases hP0 : P = 0
  · simp [hP0]
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hQm0 : Q.mirror ≠ 0 := fun h => hQ0 (mirror_eq_zero.mp h)
  have h1 : (P * Q.mirror).natDegree < P.natDegree + Q.natDegree + 1 := by
    have := natDegree_mul_le (p := P) (q := Q.mirror)
    rw [mirror_natDegree] at this
    omega
  have h2 : (P * Q).natDegree < P.natDegree + Q.natDegree + 1 := by
    have := natDegree_mul_le (p := P) (q := Q)
    omega
  have hmm : (P * Q.mirror) * (P * Q.mirror).mirror = (P * Q) * (P * Q).mirror := by
    rw [mirror_mul_of_domain, mirror_mul_of_domain, mirror_mirror]
    ring
  have hd : (P * Q.mirror).natDegree + (P * Q.mirror).natTrailingDegree =
      (P * Q).natDegree + (P * Q).natTrailingDegree := by
    rw [natDegree_mul hP0 hQm0, natDegree_mul hP0 hQ0, natTrailingDegree_mul hP0 hQm0,
      natTrailingDegree_mul hP0 hQ0, mirror_natDegree, mirror_natTrailingDegree]
  have c1 := coeff_mul_mirror (P * Q.mirror)
  have c2 := coeff_mul_mirror (P * Q)
  rw [hmm, hd, c2] at c1
  rw [sum_over_range' _ (fun n => by simp) _ h1, sum_over_range' _ (fun n => by simp) _ h2] at c1
  exact c1.symm

-- ## Integrality

/-- A monic real factor of a `0, 1` polynomial has algebraic integer coefficients. -/
lemma coeff_isIntegral {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (n : ℕ) :
    IsIntegral ℤ (P.coeff n) := by
  have hl : P * Q ∈ lifts (Int.castRingHom ℝ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rcases hR k with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  obtain ⟨Rz, hmap, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hl (hP.mul hQ)
  have hdvd : P ∣ map (algebraMap ℤ ℝ) Rz := by
    rw [show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl, hmap]
    exact dvd_mul_right P Q
  have hmem := integralClosure.mem_lifts_of_monic_of_dvd_map ℝ hmon hP hdvd
  rw [lifts_iff_coeff_lifts] at hmem
  obtain ⟨y, hy⟩ := hmem n
  rw [← hy]
  exact y.2

-- ## No common support forces `0, 1` coefficients

/-- If `P_t Q_t = 0` for every `t ≥ 1`, then `P` is a `0, 1` polynomial: at the first index `t`
where `P` or `Q` leaves `{0, 1}`, the coefficient of `P * Q` is `P_t + Q_t` plus a natural number,
so `P_t + Q_t = 1` with both positive. -/
lemma zero_one_of_disjoint {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hd : ∀ t, t ≠ 0 → P.coeff t * Q.coeff t = 0) : ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by
    rw [mul_comm]
    exact hR
  have hP1 := coeff_le_one hQ hp hq hR
  have hQ1 := coeff_le_one hP hq hp hRQ
  by_contra hcon
  have hex : ∃ t, ¬ ((P.coeff t = 0 ∨ P.coeff t = 1) ∧ (Q.coeff t = 0 ∨ Q.coeff t = 1)) := by
    by_contra hall
    push Not at hall
    exact hcon fun n => (hall n).1
  classical
  set t := Nat.find hex with ht_def
  have ht : ¬ ((P.coeff t = 0 ∨ P.coeff t = 1) ∧ (Q.coeff t = 0 ∨ Q.coeff t = 1)) :=
    Nat.find_spec hex
  have hbelow : ∀ i < t, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1) := by
    intro i hi
    exact not_not.mp (Nat.find_min hex hi)
  have ht0 : t ≠ 0 := by
    intro h0
    apply ht
    rw [h0, hp0, hq0]
    exact ⟨Or.inr rfl, Or.inr rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ,
      ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 = s := by
    apply sum_nat
    intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx2 := Finset.mem_erase.mp hx1.2
    have hx3 := mem_antidiagonal.mp hx2.2
    have hne1 : x.1 ≠ 0 := by
      intro h0
      apply hx2.1
      exact Prod.ext h0 (by show x.2 = t; omega)
    have hne2 : x.2 ≠ 0 := by
      intro h0
      apply hx1.1
      exact Prod.ext (by show x.1 = t; omega) h0
    have hlt1 : x.1 < t := by omega
    have hlt2 : x.2 < t := by omega
    rcases (hbelow x.1 hlt1).1 with h1 | h1 <;> rcases (hbelow x.2 hlt2).2 with h2 | h2
    exacts [⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩,
      ⟨1, by simp [h1, h2]⟩]
  have hrt := hR t
  rw [coeff_split P Q ht0, hs, hp0, hq0] at hrt
  have hpt := hp t
  have hqt := hq t
  have hpt1 := hP1 t
  have hqt1 := hQ1 t
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hsum_pos : 0 < P.coeff t + Q.coeff t := by
    by_contra hle
    push Not at hle
    have hpz : P.coeff t = 0 := by linarith
    have hqz : Q.coeff t = 0 := by linarith
    exact ht ⟨Or.inl hpz, Or.inl hqz⟩
  have hsum1 : P.coeff t + Q.coeff t = 1 := by
    rcases hrt with h | h
    · linarith
    · rcases Nat.eq_zero_or_pos s with h0 | hpos
      · rw [h0, Nat.cast_zero] at h
        linarith
      · have : (1 : ℝ) ≤ s := by exact_mod_cast hpos
        linarith
  have hpt_pos : 0 < P.coeff t := by
    by_contra hle
    push Not at hle
    have hpz : P.coeff t = 0 := le_antisymm hle hpt
    have hq1' : Q.coeff t = 1 := by linarith
    exact ht ⟨Or.inl hpz, Or.inr hq1'⟩
  have hqt_pos : 0 < Q.coeff t := by
    by_contra hle
    push Not at hle
    have hqz : Q.coeff t = 0 := le_antisymm hle hqt
    have hp1' : P.coeff t = 1 := by linarith
    exact ht ⟨Or.inr hp1', Or.inl hqz⟩
  exact (mul_pos hpt_pos hqt_pos).ne' (hd t ht0)

-- ## The totally real case

/-- **Flips over totally real fields.** Let `P`, `Q` be monic real polynomials, `P` with constant
term `1`, whose product is a `0, 1` polynomial. If every coefficient of `P` is a totally real
algebraic number (every complex root of its minimal polynomial over `ℚ` is real), then the flip
`P * Q.mirror` is again a `0, 1` polynomial. No sign condition on the coefficients is needed. -/
theorem flip_zero_one_of_totally_real {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp0 : P.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hTR : ∀ n, ∀ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 → z.im = 0) :
    ∀ s, (P * Q.mirror).coeff s = 0 ∨ (P * Q.mirror).coeff s = 1 := by
  classical
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by
    rw [mul_comm]
    exact hR
  have hPint : ∀ n, IsIntegral ℤ (P.coeff n) := fun n => coeff_isIntegral hP hQ hR n
  have hQint : ∀ n, IsIntegral ℤ (Q.coeff n) := fun n => coeff_isIntegral hQ hP hRQ n
  -- the coefficient field `K`
  let K : IntermediateField ℚ ℝ :=
    IntermediateField.adjoin ℚ ((P.support.image P.coeff : Finset ℝ) : Set ℝ)
  have hPK : ∀ n, P.coeff n ∈ K := by
    intro n
    by_cases hn : n ∈ P.support
    · apply IntermediateField.subset_adjoin
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn)
    · rw [notMem_support_iff.mp hn]
      exact zero_mem K
  have hRK : ∀ n, (P * Q).coeff n ∈ K := by
    intro n
    rcases hR n with h | h
    · rw [h]
      exact zero_mem K
    · rw [h]
      exact one_mem K
  have hQK : ∀ n, Q.coeff n ∈ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ t ih =>
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · rw [h0]
        have h00 : (P * Q).coeff 0 = Q.coeff 0 := by rw [mul_coeff_zero, hp0, one_mul]
        rw [← h00]
        exact hRK 0
      · have hs := coeff_split P Q
          (Nat.pos_iff_ne_zero.mp hpos)
        rw [hp0, one_mul] at hs
        have hQt : Q.coeff t = (P * Q).coeff t - P.coeff t * Q.coeff 0 -
            ∑ x ∈ ((antidiagonal t).erase (0, t)).erase (t, 0), P.coeff x.1 * Q.coeff x.2 := by
          linarith
        rw [hQt]
        refine sub_mem (sub_mem (hRK t) (mul_mem (hPK t) (ih 0 hpos))) (sum_mem ?_)
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        have hx2 := Finset.mem_erase.mp hx1.2
        have hx3 := mem_antidiagonal.mp hx2.2
        have hne1 : x.1 ≠ 0 := by
          intro h0
          apply hx2.1
          exact Prod.ext h0 (by show x.2 = t; omega)
        have hlt2 : x.2 < t := by omega
        exact mul_mem (hPK x.1) (ih x.2 hlt2)
  have hSint : ∀ x ∈ ((P.support.image P.coeff : Finset ℝ) : Set ℝ), IsIntegral ℚ x := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (hPint n).tower_top
  have hfd : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hSint
  -- every embedding of `K` is real
  have hKTR : ∀ (σ : K →ₐ[ℚ] ℂ) (y : K), (σ y).im = 0 := by
    intro σ y
    obtain ⟨y, hy⟩ := y
    refine IntermediateField.adjoin_induction ℚ
      (p := fun x hx => (σ ⟨x, hx⟩).im = 0) ?_ ?_ ?_ ?_ ?_ hy
    · intro x hx
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      apply hTR n
      have h0 : aeval (⟨P.coeff n, IntermediateField.subset_adjoin ℚ _ hx⟩ : K)
          (minpoly ℚ (P.coeff n)) = 0 := by
        apply (algebraMap K ℝ).injective
        rw [map_zero, ← aeval_algebraMap_apply]
        exact minpoly.aeval ℚ (P.coeff n)
      rw [aeval_algHom_apply, h0, map_zero]
    · intro q
      have : (⟨algebraMap ℚ ℝ q, IntermediateField.algebraMap_mem _ q⟩ : K) = algebraMap ℚ K q := rfl
      rw [this, AlgHom.commutes]
      simp
    · intro x y hx hy ihx ihy
      have : (⟨x + y, add_mem hx hy⟩ : K) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, Complex.add_im, ihx, ihy, add_zero]
    · intro x hx ih
      have : (⟨x⁻¹, inv_mem hx⟩ : K) = (⟨x, hx⟩ : K)⁻¹ := rfl
      rw [this, map_inv₀, Complex.inv_im, ih]
      simp
    · intro x y hx hy ihx ihy
      have : (⟨x * y, mul_mem hx hy⟩ : K) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul, Complex.mul_im, ihx, ihy]
      simp
  -- the flip and its coefficients as elements of `K`
  have hFK : ∀ s, (P * Q.mirror).coeff s ∈ K := by
    intro s
    rw [coeff_mul]
    refine sum_mem (fun x _ => mul_mem (hPK x.1) ?_)
    rw [coeff_mirror]
    exact hQK _
  have hFint : ∀ s, IsIntegral ℤ ((P * Q.mirror).coeff s) := by
    intro s
    rw [coeff_mul]
    refine IsIntegral.sum _ (fun x _ => (hPint x.1).mul ?_)
    rw [coeff_mirror]
    exact hQint _
  let g : ℕ → K := fun s => ⟨(P * Q.mirror).coeff s, hFK s⟩
  have hgint : ∀ s, IsIntegral ℤ (g s) := by
    intro s
    apply (isIntegral_algebraMap_iff (algebraMap K ℝ).injective).mp
    exact hFint s
  have hsumR : ∑ s ∈ range (P.natDegree + Q.natDegree + 1),
      ((P * Q.mirror).coeff s ^ 2 - (P * Q.mirror).coeff s) = 0 := by
    rw [Finset.sum_sub_distrib, sum_sq_coeff_flip, sum_coeff_flip, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro s _
    rcases hR s with h | h <;> rw [h] <;> norm_num
  have hsumK : ∑ s ∈ range (P.natDegree + Q.natDegree + 1), ((g s) ^ 2 - g s) = 0 := by
    apply (algebraMap K ℝ).injective
    rw [map_sum, map_zero, ← hsumR]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_sub, map_pow]
    rfl
  have htrace : ∑ s ∈ range (P.natDegree + Q.natDegree + 1),
      Algebra.trace ℚ K ((g s) ^ 2 - g s) = 0 := by
    rw [← map_sum, hsumK, map_zero]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ => (trace_sq_sub_self hKTR (g s) (hgint s)).1)).mp htrace
  intro s
  by_cases hs : s ∈ range (P.natDegree + Q.natDegree + 1)
  · have hgs := (trace_sq_sub_self hKTR (g s) (hgint s)).2 (hzero s hs)
    have hσ := hgs ((IsScalarTower.toAlgHom ℚ ℝ ℂ).comp K.val)
    rcases hσ with h | h
    · left
      have h' : (((P * Q.mirror).coeff s : ℝ) : ℂ) = 0 := h
      exact_mod_cast h'
    · right
      have h' : (((P * Q.mirror).coeff s : ℝ) : ℂ) = 1 := h
      exact_mod_cast h'
  · left
    apply coeff_eq_zero_of_natDegree_lt
    have hdeg := natDegree_mul_le (p := P) (q := Q.mirror)
    rw [mirror_natDegree] at hdeg
    rw [Finset.mem_range] at hs
    omega

/-- **The totally real case of the unfair 0-1 polynomial problem.** Let `P`, `Q` be normalized
monic real polynomials with nonnegative coefficients whose product is a `0, 1` polynomial. If
every coefficient of `P` is a totally real algebraic number (every complex root of its minimal
polynomial over `ℚ` is real), then `P` is a `0, 1` polynomial. -/
theorem zero_one_of_totally_real {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hTR : ∀ n, ∀ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 → z.im = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hFn : (P * Q.mirror).coeff Q.natDegree ≤ 1 := by
    rcases flip_zero_one_of_totally_real hP hQ hp0 hR hTR Q.natDegree with h | h <;> linarith
  -- the coefficient of the flip at exponent `deg Q` is `1 + ∑ P_t Q_t`
  have hntd : Q.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hq0]; exact one_ne_zero))
  have hQm : ∀ j ≤ Q.natDegree, Q.mirror.coeff j = Q.coeff (Q.natDegree - j) := by
    intro j hj
    rw [coeff_mirror, hntd, add_zero, revAt_le hj]
  have hqm : ∀ j, 0 ≤ Q.mirror.coeff j := by
    intro j
    rw [coeff_mirror]
    exact hq _
  have hd : ∀ t, t ≠ 0 → P.coeff t * Q.coeff t = 0 := by
    intro t ht
    by_cases htn : t ≤ Q.natDegree
    · have hmem1 : ((0 : ℕ), Q.natDegree) ∈ antidiagonal Q.natDegree :=
        mem_antidiagonal.mpr (zero_add _)
      have hmem2 : (t, Q.natDegree - t) ∈ antidiagonal Q.natDegree :=
        mem_antidiagonal.mpr (by omega)
      have hne : ((0 : ℕ), Q.natDegree) ≠ (t, Q.natDegree - t) := by
        intro h
        exact ht (congrArg Prod.fst h).symm
      have hsub : ({((0 : ℕ), Q.natDegree), (t, Q.natDegree - t)} : Finset (ℕ × ℕ)) ⊆
          antidiagonal Q.natDegree := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hmem1
        · exact hmem2
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.mirror.coeff x.2)
        (fun x _ _ => mul_nonneg (hp _) (hqm _))
      rw [Finset.sum_pair hne, ← coeff_mul] at hle
      simp only at hle
      rw [hQm _ le_rfl, hQm _ (Nat.sub_le _ _), Nat.sub_self, hp0, hq0,
        Nat.sub_sub_self htn] at hle
      have hnn := mul_nonneg (hp t) (hq t)
      linarith
    · rw [coeff_eq_zero_of_natDegree_lt (p := Q) (by omega), mul_zero]
  exact zero_one_of_disjoint hP hQ hp hq hp0 hq0 hR hd


end OMA.Green28TotallyReal

namespace OMA.Green28R3Structural

open Polynomial Finset
open scoped Polynomial

private theorem conv_one (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 1 = P.coeff 1 + Q.coeff 1 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [hset, Finset.sum_pair (by decide), p0, q0, one_mul, mul_one, add_comm]

private theorem conv_two (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 2 = P.coeff 2 + P.coeff 1 * Q.coeff 1 + Q.coeff 2 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem conv_three (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 3 =
      P.coeff 3 + P.coeff 2 * Q.coeff 1 + P.coeff 1 * Q.coeff 2 + Q.coeff 3 := by
  rw [Polynomial.coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem conv_four (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 4 =
      P.coeff 4 + P.coeff 3 * Q.coeff 1 + P.coeff 2 * Q.coeff 2 +
        P.coeff 1 * Q.coeff 3 + Q.coeff 4 := by
  rw [Polynomial.coeff_mul]
  have hset :
      Finset.HasAntidiagonal.antidiagonal 4 =
        {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem conv_five (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 5 =
      P.coeff 5 + P.coeff 4 * Q.coeff 1 + P.coeff 3 * Q.coeff 2 +
        P.coeff 2 * Q.coeff 3 + P.coeff 1 * Q.coeff 4 + Q.coeff 5 := by
  rw [Polynomial.coeff_mul]
  have hset :
      Finset.HasAntidiagonal.antidiagonal 5 =
        {(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem conv_six (P Q : ℝ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) :
    (P * Q).coeff 6 =
      P.coeff 6 + P.coeff 5 * Q.coeff 1 + P.coeff 4 * Q.coeff 2 +
        P.coeff 3 * Q.coeff 3 + P.coeff 2 * Q.coeff 4 + P.coeff 1 * Q.coeff 5 + Q.coeff 6 := by
  rw [Polynomial.coeff_mul]
  have hset :
      Finset.HasAntidiagonal.antidiagonal 6 =
        {(0, 6), (1, 5), (2, 4), (3, 3), (4, 2), (5, 1), (6, 0)} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), p0, q0, one_mul, mul_one]
  ring

private theorem bin_le_one {x : ℝ} (h : x = 0 ∨ x = 1) : x ≤ 1 := by
  rcases h with rfl | rfl <;> linarith

private theorem bin_eq_one_of_pos {x : ℝ} (h : x = 0 ∨ x = 1) (hx : 0 < x) : x = 1 :=
  h.resolve_left hx.ne'

private theorem bin_not_frac {x : ℝ} (h : x = 0 ∨ x = 1) (h0 : 0 < x) (h1 : x < 1) : False :=
  h1.ne (bin_eq_one_of_pos h h0)

private theorem bin_of_not_frac {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hf : ¬ (0 < x ∧ x < 1)) : x = 0 ∨ x = 1 := by
  by_cases hz : x = 0
  · exact Or.inl hz
  · right
    by_contra hne
    exact hf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 hne⟩

private theorem saturated_at {P Q : ℝ[X]} (mp : P.Monic) (q0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    {i j : ℕ} (hs : i + j = P.natDegree) (hj : 0 < j) :
    P.coeff i * Q.coeff j = 0 := by
  have hl := GreenFactorBounds.coeff_product_two_lower P Q hp hq
    (P.natDegree, 0) (i, j) (Nat.add_zero _) hs (fun h => hj.ne' (congrArg Prod.snd h).symm)
  change P.coeff P.natDegree * Q.coeff 0 + P.coeff i * Q.coeff j ≤ _ at hl
  rw [mp.coeff_natDegree, q0, one_mul] at hl
  have hu := bin_le_one (hb P.natDegree)
  exact le_antisymm (by linarith) (mul_nonneg (hp i) (hq j))

private theorem unit_clash {P Q : ℝ[X]} (q0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    {i j : ℕ} (hj : 0 < j) (hunit : P.coeff (i + j) = 1)
    (hi : 0 < P.coeff i) (hj' : 0 < Q.coeff j) : False := by
  have hl := GreenFactorBounds.coeff_product_two_lower P Q hp hq
    (i + j, 0) (i, j) (Nat.add_zero _) rfl (fun h => hj.ne' (congrArg Prod.snd h).symm)
  change P.coeff (i + j) * Q.coeff 0 + P.coeff i * Q.coeff j ≤ _ at hl
  rw [hunit, q0, one_mul] at hl
  have hu := bin_le_one (hb (i + j))
  linarith [mul_pos hi hj']

theorem reverse_facts (P : ℝ[X]) (mp : P.Monic) (hp : ∀ i, 0 ≤ P.coeff i) (p0 : P.coeff 0 = 1) :
    P.reverse.Monic ∧ (∀ i, 0 ≤ P.reverse.coeff i) ∧
      P.reverse.coeff 0 = 1 ∧ P.reverse.natDegree = P.natDegree := by
  have ht : P.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [p0]; exact one_ne_zero))
  have hc : P.trailingCoeff = 1 := by rw [Polynomial.trailingCoeff, ht, p0]
  refine ⟨by change _ = 1; rw [Polynomial.reverse_leadingCoeff, hc],
    fun i => by rw [Polynomial.coeff_reverse]; exact hp _, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_reverse, mp.leadingCoeff]
  · rw [Polynomial.reverse_natDegree, ht, Nat.sub_zero]

theorem reverse_mul_binary {P Q : ℝ[X]}
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    ∀ i, (P.reverse * Q.reverse).coeff i = 0 ∨ (P.reverse * Q.reverse).coeff i = 1 := by
  intro i
  rw [← Polynomial.reverse_mul_of_domain, Polynomial.coeff_reverse]
  exact hb _

theorem binary_reverse_iff (P : ℝ[X]) :
    (∀ i, P.reverse.coeff i = 0 ∨ P.reverse.coeff i = 1) ↔
      (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) := by
  constructor
  · intro h i
    simpa only [Polynomial.coeff_reverse, Polynomial.revAt_invol] using
      h (Polynomial.revAt P.natDegree i)
  · intro h i
    simpa only [Polynomial.coeff_reverse] using h (Polynomial.revAt P.natDegree i)

private theorem first_fractional_partner {P Q : ℝ[X]}
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    {n : ℕ} (hn : 0 < n) (hfp : 0 < P.coeff n ∧ P.coeff n < 1)
    (hearly : ∀ j < n, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1)) :
    (0 < Q.coeff n ∧ Q.coeff n < 1) ∧ P.coeff n + Q.coeff n = 1 := by
  let A := Finset.HasAntidiagonal.antidiagonal n
  let f := fun z : ℕ × ℕ => P.coeff z.1 * Q.coeff z.2
  have hN : (n, 0) ∈ A := Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero n)
  have hZ : (0, n) ∈ A.erase (n, 0) :=
    Finset.mem_erase.mpr ⟨fun h => hn.ne' (congrArg Prod.fst h).symm,
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add n)⟩
  have hsplit : (P * Q).coeff n =
      P.coeff n + Q.coeff n + ∑ z ∈ (A.erase (n, 0)).erase (0, n), f z := by
    rw [Polynomial.coeff_mul]
    have hA := Finset.sum_erase_add A f hN
    have hB := Finset.sum_erase_add (A.erase (n, 0)) f hZ
    change (∑ z ∈ A, f z) = P.coeff n + Q.coeff n + ∑ z ∈ (A.erase (n, 0)).erase (0, n), f z
    rw [← hA, ← hB]
    simp only [f, p0, q0, mul_one, one_mul]
    ring
  have hrest : ∑ z ∈ (A.erase (n, 0)).erase (0, n), f z = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hz
    obtain ⟨h0, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hN', hsum⟩ := Finset.mem_erase.mp hz'
    have hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hsum
    have hi : i < n := by
      by_contra hge
      exact hN' (Prod.ext (by omega) (by omega))
    have hj : j < n := by
      by_contra hge
      exact h0 (Prod.ext (by omega) (by omega))
    dsimp [f]
    rcases (hearly i hi).1 with hip | hip
    · rw [hip, zero_mul]
    rcases (hearly j hj).2 with hjq | hjq
    · rw [hjq, mul_zero]
    exfalso
    have htwo := GreenFactorBounds.coeff_product_two_lower P Q hp hq
      (n, 0) (i, j) (Nat.add_zero n) hij (Ne.symm hN')
    change P.coeff n * Q.coeff 0 + P.coeff i * Q.coeff j ≤ _ at htwo
    rw [q0, mul_one, hip, hjq, mul_one] at htwo
    linarith [bin_le_one (hb n), hfp.1]
  rw [hrest, add_zero] at hsplit
  have hpos : 0 < (P * Q).coeff n := by linarith [hq n, hfp.1]
  have hone := bin_eq_one_of_pos (hb n) hpos
  refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- If `P` is not binary, there is a minimal positive index `m` where either `P` or `Q` is
fractional; at `m`, both are fractional with sum `1`, and both vanish at `P.natDegree - m`. -/
theorem first_fraction {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hbad : ¬ (∀ i, P.coeff i = 0 ∨ P.coeff i = 1)) :
    ∃ m : ℕ, 0 < m ∧ m < P.natDegree ∧ 2 * m ≠ P.natDegree ∧
      (0 < P.coeff m ∧ P.coeff m < 1) ∧
      (0 < Q.coeff m ∧ Q.coeff m < 1) ∧
      P.coeff m + Q.coeff m = 1 ∧
      P.coeff (P.natDegree - m) = 0 ∧
      Q.coeff (P.natDegree - m) = 0 ∧
      (∀ j < m, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1)) := by
  classical
  have hPle : ∀ i, P.coeff i ≤ 1 := GreenFactorBounds.factor_coeff_upper P Q hp hq mq hb
  have hQle : ∀ i, Q.coeff i ≤ 1 :=
    GreenFactorBounds.factor_coeff_upper Q P hq hp mp (by simpa only [mul_comm Q P] using hb)
  have hex : ∃ n, (0 < P.coeff n ∧ P.coeff n < 1) ∨ (0 < Q.coeff n ∧ Q.coeff n < 1) := by
    by_contra hno
    apply hbad
    intro i
    exact bin_of_not_frac (hp i) (hPle i) (fun h => hno ⟨i, Or.inl h⟩)
  let m := Nat.find hex
  have hspec : (0 < P.coeff m ∧ P.coeff m < 1) ∨ (0 < Q.coeff m ∧ Q.coeff m < 1) :=
    Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rcases hspec with h | h
    · rw [hm0, p0] at h; linarith
    · rw [hm0, q0] at h; linarith
  have hearly : ∀ j < m, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1) := by
    intro j hj
    have hmin := Nat.find_min hex hj
    exact ⟨bin_of_not_frac (hp j) (hPle j) (fun h => hmin (Or.inl h)),
      bin_of_not_frac (hq j) (hQle j) (fun h => hmin (Or.inr h))⟩
  have hboth : (0 < P.coeff m ∧ P.coeff m < 1) ∧ (0 < Q.coeff m ∧ Q.coeff m < 1) ∧
      P.coeff m + Q.coeff m = 1 := by
    rcases hspec with hfp | hfq
    · obtain ⟨hfq, hsum⟩ := first_fractional_partner hp hq p0 q0 hb hm_pos hfp hearly
      exact ⟨hfp, hfq, hsum⟩
    · have hb' : ∀ i, (Q * P).coeff i = 0 ∨ (Q * P).coeff i = 1 := by
        simpa only [mul_comm Q P] using hb
      obtain ⟨hfp, hsum⟩ := first_fractional_partner hq hp q0 p0 hb' hm_pos hfq
        (fun j hj => (hearly j hj).symm)
      exact ⟨hfp, hfq, by linarith⟩
  have hm_le : m ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hboth.1.1.ne'
  have hm_lt : m < P.natDegree := by
    refine lt_of_le_of_ne hm_le (fun he => ?_)
    have htop := mp.coeff_natDegree
    rw [← he] at htop
    linarith [hboth.1.2]
  have hgapP : P.coeff (P.natDegree - m) = 0 := by
    have hsat := saturated_at mp q0 hp hq hb (Nat.sub_add_cancel hm_le) hm_pos
    exact (mul_eq_zero.mp hsat).resolve_right hboth.2.1.1.ne'
  have hgapQ : Q.coeff (P.natDegree - m) = 0 := by
    have hsat := saturated_at mp q0 hp hq hb (Nat.add_sub_of_le hm_le) (by omega)
    exact (mul_eq_zero.mp hsat).resolve_left hboth.1.1.ne'
  have hmid : 2 * m ≠ P.natDegree := by
    intro h2
    have hsub : P.natDegree - m = m := by omega
    rw [hsub] at hgapP
    linarith [hboth.1.1]
  exact ⟨m, hm_pos, hm_lt, hmid, hboth.1, hboth.2.1, hboth.2.2, hgapP, hgapQ, hearly⟩

/-- Combining `first_fraction` on `(P, Q)` and `(P.reverse, Q.reverse)` gives the corner
fractional indices `m` and `P.natDegree - k` and their reflected zero gaps. -/
theorem corner_constraints {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hbad : ¬ (∀ i, P.coeff i = 0 ∨ P.coeff i = 1)) :
    ∃ m k : ℕ, 0 < m ∧ m < P.natDegree ∧ 2 * m ≠ P.natDegree ∧
      0 < k ∧ k < P.natDegree ∧ 2 * k ≠ P.natDegree ∧
      m ≠ k ∧ m + k ≤ P.natDegree ∧
      (0 < P.coeff m ∧ P.coeff m < 1) ∧
      (0 < Q.coeff m ∧ Q.coeff m < 1) ∧
      P.coeff m + Q.coeff m = 1 ∧
      P.coeff (P.natDegree - m) = 0 ∧
      Q.coeff (P.natDegree - m) = 0 ∧
      (0 < P.coeff (P.natDegree - k) ∧ P.coeff (P.natDegree - k) < 1) ∧
      P.coeff k = 0 ∧
      (∀ j < m, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1)) ∧
      (∀ i, P.natDegree - k < i → i ≤ P.natDegree → P.coeff i = 0 ∨ P.coeff i = 1) := by
  obtain ⟨m, hm0, hmd, h2m, hPm, hQm, hsum, hgapP, hgapQ, hearly⟩ :=
    first_fraction mp mq hp hq p0 q0 hb hbad
  obtain ⟨mpr, hpr, p0r, pdeg⟩ := reverse_facts P mp hp p0
  obtain ⟨mqr, hqr, q0r, _⟩ := reverse_facts Q mq hq q0
  have hbadr : ¬ (∀ i, P.reverse.coeff i = 0 ∨ P.reverse.coeff i = 1) :=
    fun h => hbad ((binary_reverse_iff P).mp h)
  obtain ⟨k, hk0, hkd, h2k, hPk_rev, _, _, hgapP_rev, _, hearly_rev⟩ :=
    first_fraction mpr mqr hpr hqr p0r q0r (reverse_mul_binary hb) hbadr
  rw [pdeg] at hkd h2k hgapP_rev
  have hPk : 0 < P.coeff (P.natDegree - k) ∧ P.coeff (P.natDegree - k) < 1 := by
    simpa only [Polynomial.coeff_reverse, Polynomial.revAt_le hkd.le] using hPk_rev
  have hzero_k : P.coeff k = 0 := by
    have hsub : P.natDegree - (P.natDegree - k) = k := by omega
    simpa only [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), hsub] using hgapP_rev
  have hmk : m ≠ k := by
    intro he
    rw [he, hzero_k] at hPm
    linarith
  have hsum_le : m + k ≤ P.natDegree := by
    by_contra hgt
    have hlt : P.natDegree - k < m := by omega
    rcases (hearly (P.natDegree - k) hlt).1 with h0 | h1 <;> linarith [hPk.1, hPk.2]
  have hlate : ∀ i, P.natDegree - k < i → i ≤ P.natDegree → P.coeff i = 0 ∨ P.coeff i = 1 := by
    intro i hi1 hi2
    have hj : P.natDegree - i < k := by omega
    have hrev := (hearly_rev (P.natDegree - i) hj).1
    have hsub : P.natDegree - (P.natDegree - i) = i := by omega
    simpa only [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), hsub] using hrev
  exact ⟨m, k, hm0, hmd, h2m, hk0, hkd, h2k, hmk, hsum_le, hPm, hQm, hsum, hgapP, hgapQ,
    hPk, hzero_k, hearly, hlate⟩

private theorem single_gap_bound {P Q : ℝ[X]} (q0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    {m g : ℕ} (hm0 : 0 < m) (hmg : m + g = P.natDegree)
    (hQm : 0 < Q.coeff m)
    (hlate : ∀ i, m < i → i ≤ P.natDegree → P.coeff i = 0 ∨ P.coeff i = 1)
    (honly : ∀ i, 0 < i → i < P.natDegree → i ≠ g → 0 < P.coeff i) : g ≤ 2 := by
  by_contra hgt
  have hclash : ∀ t : ℕ, 0 < t → t < g → t + m ≠ g → False := by
    intro t ht0 htg hne
    have hpt : 0 < P.coeff t := honly t ht0 (by omega) (by omega)
    have hpm_pos : 0 < P.coeff (t + m) := honly (t + m) (by omega) (by omega) hne
    have hunit : P.coeff (t + m) = 1 := (hlate (t + m) (by omega) (by omega)).resolve_left hpm_pos.ne'
    exact unit_clash q0 hp hq hb hm0 hunit hpt hQm
  by_cases h1 : 1 + m = g
  · exact hclash 2 (by omega) (by omega) (by omega)
  · exact hclash 1 (by omega) (by omega) h1

/-- Any non-binary factor of degree at least `5` has at least two internal zeros and fails
reflected support; hence `P.support.card + 1 ≤ P.natDegree`. -/
theorem two_internal_zeros {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (hd5 : 5 ≤ P.natDegree)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hbad : ¬ (∀ i, P.coeff i = 0 ∨ P.coeff i = 1)) :
    P.support.card + 1 ≤ P.natDegree ∧
      ∃ i, 0 < P.coeff i ∧ P.coeff (P.natDegree - i) = 0 := by
  obtain ⟨m, k, hm0, hmd, _, hk0, hkd, _, hmk, hsum_le, hPm, hQm, _, hgapP, _, _,
    hzero_k, _, hlate⟩ := corner_constraints mp mq hp hq p0 q0 hb hbad
  have hrefl : ∃ i, 0 < P.coeff i ∧ P.coeff (P.natDegree - i) = 0 := ⟨m, hPm.1, hgapP⟩
  have htwo : ∃ z₁ z₂ : ℕ, 0 < z₁ ∧ z₁ < P.natDegree ∧ 0 < z₂ ∧ z₂ < P.natDegree ∧
      z₁ ≠ z₂ ∧ P.coeff z₁ = 0 ∧ P.coeff z₂ = 0 := by
    by_cases hlt : m + k < P.natDegree
    · exact ⟨k, P.natDegree - m, hk0, hkd, by omega, by omega, by omega, hzero_k, hgapP⟩
    · have heq : m + k = P.natDegree := by omega
      by_contra hno
      have honly : ∀ i, 0 < i → i < P.natDegree → i ≠ k → 0 < P.coeff i := by
        intro i hi0 hid hne
        by_contra hle0
        have hz : P.coeff i = 0 := le_antisymm (le_of_not_gt hle0) (hp i)
        exact hno ⟨i, k, hi0, hid, hk0, hkd, hne, hz, hzero_k⟩
      have hk2 : k ≤ 2 := single_gap_bound q0 hp hq hb hm0 heq hQm.1
        (by intro i hi1 hi2; exact hlate i (by omega) hi2) honly
      obtain ⟨mpr, hpr, p0r, pdeg⟩ := reverse_facts P mp hp p0
      obtain ⟨mqr, hqr, q0r, _⟩ := reverse_facts Q mq hq q0
      have hbadr : ¬ (∀ i, P.reverse.coeff i = 0 ∨ P.reverse.coeff i = 1) :=
        fun h => hbad ((binary_reverse_iff P).mp h)
      obtain ⟨kr, mr, hkr0, hkrd, _, hmr0, hmrd, _, _, hsumr, _, hQkr, _, hgapPr, _, _,
        hzero_mr, _, hlater⟩ :=
        corner_constraints mpr mqr hpr hqr p0r q0r (reverse_mul_binary hb) hbadr
      rw [pdeg] at hkrd hmrd hsumr hgapPr hlater
      have honlyr : ∀ i, 0 < i → i < P.natDegree → i ≠ m → 0 < P.reverse.coeff i := by
        intro i hi0 hid hne
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le hid.le]
        exact honly (P.natDegree - i) (by omega) (by omega) (by omega)
      have hm_eq_mr : mr = m := by
        by_contra hne
        have hpos := honlyr mr hmr0 hmrd hne
        linarith [hzero_mr]
      have hkr_eq_k : P.natDegree - kr = m := by
        by_contra hne
        have hpos := honlyr (P.natDegree - kr) (by omega) (by omega) hne
        linarith [hgapPr]
      have hkm_rev : kr + m = P.reverse.natDegree := by rw [pdeg]; omega
      have hm2 : m ≤ 2 := single_gap_bound q0r hpr hqr (reverse_mul_binary hb) hkr0 hkm_rev hQkr.1
        (by intro i hi1 hi2; rw [pdeg] at hi2; exact hlater i (by omega) hi2)
        (by intro i hi0 hid hne; rw [pdeg] at hid; exact honlyr i hi0 hid hne)
      omega
  obtain ⟨z₁, z₂, _, hz₁d, _, hz₂d, hne, hz₁, hz₂⟩ := htwo
  have hsub : P.support ⊆ ((Finset.range (P.natDegree + 1)).erase z₁).erase z₂ := by
    intro i hi
    have hnz : P.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
    have hle : i ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hnz
    refine Finset.mem_erase.mpr ⟨fun h => hnz (h ▸ hz₂),
      Finset.mem_erase.mpr ⟨fun h => hnz (h ▸ hz₁), Finset.mem_range.mpr (by omega)⟩⟩
  have hcard : P.support.card ≤ (((Finset.range (P.natDegree + 1)).erase z₁).erase z₂).card :=
    Finset.card_le_card hsub
  have hz₁mem : z₁ ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (by omega)
  have hz₂mem : z₂ ∈ (Finset.range (P.natDegree + 1)).erase z₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.card_erase_of_mem hz₂mem, Finset.card_erase_of_mem hz₁mem, Finset.card_range] at hcard
  exact ⟨by omega, hrefl⟩

/-- Elementary degree-six elimination: every normalized nonnegative pair with `deg P = 6`
and binary product has binary `P`. -/
private theorem deg6_binary_ordered {P Q : ℝ[X]} (mp : P.Monic) (_mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d6 : P.natDegree = 6)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    {m k : ℕ} (hm0 : 0 < m) (hmd : m < 6) (h2m : 2 * m ≠ 6)
    (hk0 : 0 < k) (hkd : k < 6) (h2k : 2 * k ≠ 6)
    (hmk : m < k) (hsum_le : m + k ≤ 6)
    (hPm : 0 < P.coeff m ∧ P.coeff m < 1)
    (hQm : 0 < Q.coeff m ∧ Q.coeff m < 1)
    (hsum : P.coeff m + Q.coeff m = 1)
    (hgapP : P.coeff (6 - m) = 0)
    (hgapQ : Q.coeff (6 - m) = 0)
    (hPk : 0 < P.coeff (6 - k) ∧ P.coeff (6 - k) < 1)
    (hzero_k : P.coeff k = 0)
    (hearly : ∀ j < m, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1))
    (hlate : ∀ i, 6 - k < i → i ≤ 6 → P.coeff i = 0 ∨ P.coeff i = 1) : False := by
  have hQle : ∀ i, Q.coeff i ≤ 1 :=
    GreenFactorBounds.factor_coeff_upper Q P hq hp mp (by simpa only [mul_comm Q P] using hb)
  have hsat : ∀ i j, i + j = 6 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d6.symm) hj
  have hcases : (m = 1 ∧ k = 2) ∨ (m = 1 ∧ k = 4) ∨ (m = 1 ∧ k = 5) ∨ (m = 2 ∧ k = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case (m, k) = (1, 2)
    have hc2 := conv_two P Q p0 q0
    rw [hzero_k, zero_add] at hc2
    have hpq1 : 0 < P.coeff 1 * Q.coeff 1 := mul_pos hPm.1 hQm.1
    have hpq1_lt : P.coeff 1 * Q.coeff 1 < 1 :=
      (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
    have h2one := bin_eq_one_of_pos (hb 2) (by linarith [hq 2])
    have hq2_pos : 0 < Q.coeff 2 := by linarith
    have h42 := hsat 4 2 (by decide) (by decide)
    linarith [mul_pos hPk.1 hq2_pos]
  · -- Case (m, k) = (1, 4)
    have hq4 : Q.coeff 4 = 0 := (mul_eq_zero.mp (hsat 2 4 (by decide) (by decide))).resolve_left hPk.1.ne'
    have hp3 : P.coeff 3 = 0 := by
      rcases hlate 3 (by decide) (by decide) with h | h
      · exact h
      · exfalso
        have hc3 := conv_three P Q p0 q0
        rw [h] at hc3
        linarith [bin_le_one (hb 3), mul_pos hPk.1 hQm.1, mul_nonneg (hp 1) (hq 2), hq 3]
    have hq3 : Q.coeff 3 = 0 := by
      have hc5 := conv_five P Q p0 q0
      rw [hgapP, hzero_k, hp3, hq4, hgapQ] at hc5
      simp only [zero_mul, mul_zero, zero_add, add_zero] at hc5
      have hlt : P.coeff 2 * Q.coeff 3 < 1 :=
        (mul_le_of_le_one_right hPk.1.le (hQle 3)).trans_lt hPk.2
      have h0 : (P * Q).coeff 5 = 0 := (hb 5).resolve_right (by linarith)
      exact (mul_eq_zero.mp (by linarith)).resolve_left hPk.1.ne'
    have hq2 : Q.coeff 2 = 0 := by
      have hc4 := conv_four P Q p0 q0
      rw [hzero_k, hp3, hq3, hq4] at hc4
      simp only [zero_mul, mul_zero, zero_add, add_zero] at hc4
      have hlt : P.coeff 2 * Q.coeff 2 < 1 :=
        (mul_le_of_le_one_right hPk.1.le (hQle 2)).trans_lt hPk.2
      have h0 : (P * Q).coeff 4 = 0 := (hb 4).resolve_right (by linarith)
      exact (mul_eq_zero.mp (by linarith)).resolve_left hPk.1.ne'
    have hc3 := conv_three P Q p0 q0
    rw [hp3, hq2, hq3] at hc3
    simp only [mul_zero, zero_add, add_zero] at hc3
    have hpos : 0 < P.coeff 2 * Q.coeff 1 := mul_pos hPk.1 hQm.1
    have hlt : P.coeff 2 * Q.coeff 1 < 1 :=
      (mul_le_of_le_one_right hPk.1.le hQm.2.le).trans_lt hPk.2
    exact bin_not_frac (hb 3) (by linarith) (by linarith)
  · -- Case (m, k) = (1, 5)
    have hpq1 : 0 < P.coeff 1 * Q.coeff 1 := mul_pos hPm.1 hQm.1
    have hpq1_lt : P.coeff 1 * Q.coeff 1 < 1 :=
      (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
    have hp2 : P.coeff 2 = 0 := by
      rcases hlate 2 (by decide) (by decide) with h | h
      · exact h
      · exfalso
        have hc2 := conv_two P Q p0 q0
        rw [h] at hc2
        linarith [bin_le_one (hb 2), hq 2]
    have hq2_pos : 0 < Q.coeff 2 := by
      have hc2 := conv_two P Q p0 q0
      rw [hp2, zero_add] at hc2
      have h2one := bin_eq_one_of_pos (hb 2) (by linarith [hq 2])
      linarith
    have hp4 : P.coeff 4 = 0 := (mul_eq_zero.mp (hsat 4 2 (by decide) (by decide))).resolve_right hq2_pos.ne'
    have hp1q2_pos : 0 < P.coeff 1 * Q.coeff 2 := mul_pos hPm.1 hq2_pos
    have hp1q2_lt : P.coeff 1 * Q.coeff 2 < 1 :=
      (mul_le_of_le_one_right hPm.1.le (hQle 2)).trans_lt hPm.2
    have hp3 : P.coeff 3 = 0 := by
      rcases hlate 3 (by decide) (by decide) with h | h
      · exact h
      · exfalso
        have hc3 := conv_three P Q p0 q0
        rw [h, hp2, zero_mul, add_zero] at hc3
        linarith [bin_le_one (hb 3), hq 3]
    have hq3_pos : 0 < Q.coeff 3 := by
      have hc3 := conv_three P Q p0 q0
      rw [hp3, hp2] at hc3
      simp only [zero_mul, zero_add, add_zero] at hc3
      have h3one := bin_eq_one_of_pos (hb 3) (by linarith [hq 3])
      linarith
    have hp1q3_pos : 0 < P.coeff 1 * Q.coeff 3 := mul_pos hPm.1 hq3_pos
    have hp1q3_lt : P.coeff 1 * Q.coeff 3 < 1 :=
      (mul_le_of_le_one_right hPm.1.le (hQle 3)).trans_lt hPm.2
    have hq4_pos : 0 < Q.coeff 4 := by
      have hc4 := conv_four P Q p0 q0
      rw [hp4, hp3, hp2, zero_mul, zero_mul, zero_add, zero_add, zero_add] at hc4
      have h4one := bin_eq_one_of_pos (hb 4) (by linarith [hq 4])
      linarith
    have hc5 := conv_five P Q p0 q0
    rw [hgapP, hp4, hp3, hp2, hgapQ] at hc5
    simp only [zero_mul, zero_add, add_zero] at hc5
    have hpos : 0 < P.coeff 1 * Q.coeff 4 := mul_pos hPm.1 hq4_pos
    have hlt : P.coeff 1 * Q.coeff 4 < 1 :=
      (mul_le_of_le_one_right hPm.1.le (hQle 4)).trans_lt hPm.2
    exact bin_not_frac (hb 5) (by linarith) (by linarith)
  · -- Case (m, k) = (2, 4)
    have hpq2 : 0 < P.coeff 2 * Q.coeff 2 := mul_pos hPm.1 hQm.1
    have hpq2_lt : P.coeff 2 * Q.coeff 2 < 1 :=
      (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
    have hp5 : P.coeff 5 = 0 := by
      rcases hlate 5 (by decide) (by decide) with h | h
      · exact h
      · exfalso
        have hq1 : Q.coeff 1 = 0 := by
          have h51 := hsat 5 1 (by decide) (by decide)
          rw [h, one_mul] at h51; exact h51
        have hc5 := conv_five P Q p0 q0
        rw [h, hgapP, hq1] at hc5
        simp only [mul_zero, add_zero] at hc5
        have hle5 := bin_le_one (hb 5)
        have hp3 : P.coeff 3 = 0 := by
          have h0 : P.coeff 3 * Q.coeff 2 = 0 :=
            le_antisymm (by linarith [mul_nonneg (hp 2) (hq 3), mul_nonneg (hp 1) (hq 4), hq 5])
              (mul_nonneg (hp 3) (hq 2))
          exact (mul_eq_zero.mp h0).resolve_right hQm.1.ne'
        have hq3 : Q.coeff 3 = 0 := by
          have h0 : P.coeff 2 * Q.coeff 3 = 0 :=
            le_antisymm (by linarith [mul_nonneg (hp 3) (hq 2), mul_nonneg (hp 1) (hq 4), hq 5])
              (mul_nonneg (hp 2) (hq 3))
          exact (mul_eq_zero.mp h0).resolve_left hPm.1.ne'
        have hc4 := conv_four P Q p0 q0
        rw [hgapP, hp3, hq3, hgapQ] at hc4
        simp only [zero_mul, mul_zero, zero_add, add_zero] at hc4
        exact bin_not_frac (hb 4) (by linarith) (by linarith)
    have hp1 : P.coeff 1 = 0 := by
      rcases (hearly 1 (by decide)).1 with h | h
      · exact h
      · exfalso
        have hq1 : Q.coeff 1 = 0 := by
          have hc1 := conv_one P Q p0 q0
          rw [h] at hc1
          linarith [bin_le_one (hb 1), hq 1]
        have hc3 := conv_three P Q p0 q0
        rw [h, hq1, mul_zero, add_zero, one_mul] at hc3
        have hp3 : P.coeff 3 = 0 := by
          rcases hlate 3 (by decide) (by decide) with h3 | h3
          · exact h3
          · exfalso; rw [h3] at hc3; linarith [bin_le_one (hb 3), hQm.1, hq 3]
        rw [hp3, zero_add] at hc3
        have h3one := bin_eq_one_of_pos (hb 3) (by linarith [hQm.1, hq 3])
        have hq3 : Q.coeff 3 = P.coeff 2 := by linarith
        have hc4 := conv_four P Q p0 q0
        rw [hgapP, hp3, h, hq3, hgapQ] at hc4
        simp only [zero_mul, one_mul, zero_add, add_zero] at hc4
        have h4eq : (P * Q).coeff 4 = 1 - (1 - P.coeff 2) ^ 2 := by rw [hc4]; nlinarith
        have hpos4 : 0 < (P * Q).coeff 4 := by rw [hc4]; linarith [hpq2, hPm.1]
        have hlt4 : (P * Q).coeff 4 < 1 := by
          rw [h4eq]
          have hsq : 0 < (1 - P.coeff 2) ^ 2 := sq_pos_of_pos (by linarith [hPm.2])
          linarith
        exact bin_not_frac (hb 4) hpos4 hlt4
    have hp3 : P.coeff 3 = 0 := by
      rcases hlate 3 (by decide) (by decide) with h | h
      · exact h
      · exfalso
        have hq3 : Q.coeff 3 = 0 := by
          have h33 := hsat 3 3 (by decide) (by decide)
          rw [h, one_mul] at h33; exact h33
        have hc4 := conv_four P Q p0 q0
        rw [hgapP, h, hp1, hgapQ, one_mul, zero_mul, zero_add, add_zero, add_zero] at hc4
        rcases (hearly 1 (by decide)).2 with hq1 | hq1
        · rw [hq1, zero_add] at hc4
          exact bin_not_frac (hb 4) (by linarith) (by linarith)
        · rw [hq1] at hc4
          linarith [bin_le_one (hb 4)]
    have hc4 := conv_four P Q p0 q0
    rw [hgapP, hp3, hp1, hgapQ] at hc4
    simp only [zero_mul, zero_add, add_zero] at hc4
    exact bin_not_frac (hb 4) (by linarith) (by linarith)

theorem deg6_binary {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d6 : P.natDegree = 6)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1 := by
  by_contra hbad
  obtain ⟨m, k, hm0, hmd, h2m, hk0, hkd, h2k, hmk, hsum_le, hPm, hQm, hsum, hgapP, hgapQ,
    hPk, hzero_k, hearly, hlate⟩ := corner_constraints mp mq hp hq p0 q0 hb hbad
  rw [d6] at hmd h2m hkd h2k hsum_le hgapP hgapQ hPk hlate
  by_cases hord : m < k
  · exact deg6_binary_ordered mp mq hp hq p0 q0 d6 hb hm0 hmd h2m hk0 hkd h2k hord hsum_le
      hPm hQm hsum hgapP hgapQ hPk hzero_k hearly hlate
  · obtain ⟨mpr, hpr, p0r, pdeg⟩ := reverse_facts P mp hp p0
    obtain ⟨mqr, hqr, q0r, _⟩ := reverse_facts Q mq hq q0
    have d6r : P.reverse.natDegree = 6 := pdeg.trans d6
    have hbadr : ¬ (∀ i, P.reverse.coeff i = 0 ∨ P.reverse.coeff i = 1) :=
      fun h => hbad ((binary_reverse_iff P).mp h)
    obtain ⟨mr, kr, hmr0, hmrd, h2mr, hkr0, hkrd, h2kr, hmkr, hsumr, hPmr, hQmr, hsum_r,
      hgapPr, hgapQr, hPkr, hzero_kr, hearlyr, hlater⟩ :=
      corner_constraints mpr mqr hpr hqr p0r q0r (reverse_mul_binary hb) hbadr
    rw [d6r] at hmrd h2mr hkrd h2kr hsumr hgapPr hgapQr hPkr hlater
    have hmr_eq : mr = k := by
      have h1 : mr ≤ k := by
        by_contra hgt
        have hlt : k < mr := by omega
        have hbin := (hearlyr k hlt).1
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d6]; omega), d6] at hbin
        rcases hbin with h0 | h1 <;> linarith [hPk.1, hPk.2]
      have h2 : k ≤ mr := by
        by_contra hgt
        have hlt : 6 - k < 6 - mr := by omega
        have hbin := hlate (6 - mr) hlt (by omega)
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d6]; omega), d6] at hPmr
        rcases hbin with h0 | h1 <;> linarith [hPmr.1, hPmr.2]
      omega
    have hkr_eq : kr = m := by
      have h1 : kr ≤ m := by
        by_contra hgt
        have hlt : 6 - kr < 6 - m := by omega
        have hbin := hlater (6 - m) hlt (by omega)
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d6]; omega), d6] at hbin
        have hsub : 6 - (6 - m) = m := by omega
        rw [hsub] at hbin
        rcases hbin with h0 | h1 <;> linarith [hPm.1, hPm.2]
      have h2 : m ≤ kr := by
        by_contra hgt
        have hlt : kr < m := by omega
        have hbin := (hearly kr hlt).1
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d6]; omega), d6] at hPkr
        have hsub : 6 - (6 - kr) = kr := by omega
        rw [hsub] at hPkr
        rcases hbin with h0 | h1 <;> linarith [hPkr.1, hPkr.2]
      omega
    have hordr : mr < kr := by omega
    exact deg6_binary_ordered mpr mqr hpr hqr p0r q0r d6r (reverse_mul_binary hb)
      hmr0 hmrd h2mr hkr0 hkrd h2kr hordr hsumr hPmr hQmr hsum_r hgapPr hgapQr
      hPkr hzero_kr hearlyr hlater

private theorem deg7_case_13 {P Q : ℝ[X]} (mp : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hQle : ∀ i, Q.coeff i ≤ 1)
    (hPm : 0 < P.coeff 1 ∧ P.coeff 1 < 1) (hQm : 0 < Q.coeff 1 ∧ Q.coeff 1 < 1)
    (hsum : P.coeff 1 + Q.coeff 1 = 1)
    (hPk : 0 < P.coeff 4 ∧ P.coeff 4 < 1) (hzero_k : P.coeff 3 = 0) : False := by
  have hsat : ∀ i j, i + j = 7 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d7.symm) hj
  have hq3 : Q.coeff 3 = 0 := (mul_eq_zero.mp (hsat 4 3 (by decide) (by decide))).resolve_left hPk.1.ne'
  have hpq1 : 0 < P.coeff 1 * Q.coeff 1 := mul_pos hPm.1 hQm.1
  have hpq1_lt : P.coeff 1 * Q.coeff 1 < 1 :=
    (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
  have hc2 := conv_two P Q p0 q0
  have h2one := bin_eq_one_of_pos (hb 2) (by linarith [hp 2, hq 2])
  by_cases hp2z : P.coeff 2 = 0
  · have hq2_pos : 0 < Q.coeff 2 := by linarith
    have hc3 := conv_three P Q p0 q0
    rw [hzero_k, hp2z, hq3] at hc3
    simp only [zero_mul, zero_add, add_zero] at hc3
    have hlt : P.coeff 1 * Q.coeff 2 < 1 :=
      (mul_le_of_le_one_right hPm.1.le (hQle 2)).trans_lt hPm.2
    exact bin_not_frac (hb 3) (by linarith [mul_pos hPm.1 hq2_pos]) (by linarith)
  · have hp2_pos : 0 < P.coeff 2 := lt_of_le_of_ne (hp 2) (Ne.symm hp2z)
    have hc3 := conv_three P Q p0 q0
    rw [hzero_k, hq3, zero_add, add_zero] at hc3
    have hq2_eq : Q.coeff 2 = 1 - P.coeff 2 - P.coeff 1 * Q.coeff 1 := by linarith
    have hq1_eq : Q.coeff 1 = 1 - P.coeff 1 := by linarith
    have hpos3 : 0 < (P * Q).coeff 3 := by
      linarith [mul_pos hp2_pos hQm.1, mul_nonneg (hp 1) (hq 2)]
    have hlt3 : (P * Q).coeff 3 < 1 := by
      set a := P.coeff 1
      set b := P.coeff 2
      have h3eq : (P * Q).coeff 3 = a + b * (1 - 2 * a) - a ^ 2 + a ^ 3 := by
        rw [hc3, hq2_eq, hq1_eq]; ring
      have hb_le : b ≤ 1 - a + a ^ 2 := by
        have hq2nn := hq 2
        rw [hq2_eq, hq1_eq] at hq2nn
        nlinarith
      rw [h3eq]
      by_cases ha : a ≤ 1 / 2
      · have h1 : b * (1 - 2 * a) ≤ (1 - a + a ^ 2) * (1 - 2 * a) :=
          mul_le_mul_of_nonneg_right hb_le (by linarith)
        have hgap : 0 < a * (1 - a) * (2 - a) :=
          mul_pos (mul_pos hPm.1 (by linarith [hPm.2])) (by linarith [hPm.2])
        nlinarith
      · have hneg : b * (1 - 2 * a) < 0 := mul_neg_of_pos_of_neg hp2_pos (by linarith)
        have hgap : 0 < (1 - a) * (1 + a ^ 2) := by
          have h1 : 0 < 1 - a := by linarith [hPm.2]
          have h2 : 0 < 1 + a ^ 2 := by positivity
          exact mul_pos h1 h2
        nlinarith
    exact bin_not_frac (hb 3) hpos3 hlt3

private theorem deg7_case_14 {P Q : ℝ[X]} (mp : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hQle : ∀ i, Q.coeff i ≤ 1)
    (hPm : 0 < P.coeff 1 ∧ P.coeff 1 < 1) (hQm : 0 < Q.coeff 1 ∧ Q.coeff 1 < 1)
    (hsum : P.coeff 1 + Q.coeff 1 = 1)
    (hgapP : P.coeff 6 = 0) (hgapQ : Q.coeff 6 = 0)
    (hPk : 0 < P.coeff 3 ∧ P.coeff 3 < 1) (hzero_k : P.coeff 4 = 0)
    (hlate : ∀ i, 3 < i → i ≤ 7 → P.coeff i = 0 ∨ P.coeff i = 1) : False := by
  have hsat : ∀ i j, i + j = 7 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d7.symm) hj
  have hq4 : Q.coeff 4 = 0 := (mul_eq_zero.mp (hsat 3 4 (by decide) (by decide))).resolve_left hPk.1.ne'
  have hpq1 : 0 < P.coeff 1 * Q.coeff 1 := mul_pos hPm.1 hQm.1
  have hpq1_lt : P.coeff 1 * Q.coeff 1 < 1 :=
    (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
  have hc2 := conv_two P Q p0 q0
  have h2one := bin_eq_one_of_pos (hb 2) (by linarith [hp 2, hq 2])
  by_cases hp2z : P.coeff 2 = 0
  · have hq2_eq : Q.coeff 2 = 1 - P.coeff 1 * Q.coeff 1 := by linarith
    have hq2_pos : 0 < Q.coeff 2 := by linarith
    have hc3 := conv_three P Q p0 q0
    rw [hp2z, zero_mul, add_zero] at hc3
    have h3one := bin_eq_one_of_pos (hb 3) (by linarith [hPk.1, mul_nonneg (hp 1) (hq 2), hq 3])
    have hq3_eq : Q.coeff 3 = 1 - P.coeff 3 - P.coeff 1 * Q.coeff 2 := by linarith
    have hc4 := conv_four P Q p0 q0
    rw [hzero_k, hp2z, hq4, zero_mul, zero_add, add_zero, add_zero] at hc4
    have hpos4 : 0 < (P * Q).coeff 4 := by
      linarith [mul_pos hPk.1 hQm.1, mul_nonneg (hp 1) (hq 3)]
    have hlt4 : (P * Q).coeff 4 < 1 := by
      set a := P.coeff 1
      set b := P.coeff 3
      set q2 := Q.coeff 2
      have hq1_eq : Q.coeff 1 = 1 - a := by linarith
      have h4eq : (P * Q).coeff 4 = a + b * (1 - 2 * a) - a ^ 2 * q2 := by
        rw [hc4, hq3_eq, hq1_eq]; ring
      have hb_le : b ≤ 1 - a * q2 := by
        have hq3nn := hq 3
        rw [hq3_eq] at hq3nn
        linarith
      rw [h4eq]
      by_cases ha : a ≤ 1 / 2
      · have h1 : b * (1 - 2 * a) ≤ (1 - a * q2) * (1 - 2 * a) :=
          mul_le_mul_of_nonneg_right hb_le (by linarith)
        have hgap : 0 < a * q2 * (1 - a) :=
          mul_pos (mul_pos hPm.1 hq2_pos) (by linarith [hPm.2])
        nlinarith [hPm.1]
      · have hneg : b * (1 - 2 * a) < 0 := mul_neg_of_pos_of_neg hPk.1 (by linarith)
        have hsq : 0 < a ^ 2 * q2 := mul_pos (sq_pos_of_pos hPm.1) hq2_pos
        linarith [hPm.2]
    exact bin_not_frac (hb 4) hpos4 hlt4
  · have hp2_pos : 0 < P.coeff 2 := lt_of_le_of_ne (hp 2) (Ne.symm hp2z)
    have hq5 : Q.coeff 5 = 0 := (mul_eq_zero.mp (hsat 2 5 (by decide) (by decide))).resolve_left hp2_pos.ne'
    have hq2_and_q3 : Q.coeff 2 = 0 ∧ Q.coeff 3 = 0 := by
      rcases hlate 5 (by decide) (by decide) with hp5 | hp5
      · have hq3 : Q.coeff 3 = 0 := by
          have hc6 := conv_six P Q p0 q0
          rw [hgapP, hp5, hzero_k, hq4, hq5, hgapQ] at hc6
          simp only [zero_mul, mul_zero, zero_add, add_zero] at hc6
          have hlt : P.coeff 3 * Q.coeff 3 < 1 :=
            (mul_le_of_le_one_right hPk.1.le (hQle 3)).trans_lt hPk.2
          have h0 : (P * Q).coeff 6 = 0 := (hb 6).resolve_right (by linarith)
          exact (mul_eq_zero.mp (by linarith)).resolve_left hPk.1.ne'
        have hq2 : Q.coeff 2 = 0 := by
          have hc5 := conv_five P Q p0 q0
          rw [hp5, hzero_k, hq3, hq4, hq5] at hc5
          simp only [zero_mul, mul_zero, zero_add, add_zero] at hc5
          have hlt : P.coeff 3 * Q.coeff 2 < 1 :=
            (mul_le_of_le_one_right hPk.1.le (hQle 2)).trans_lt hPk.2
          have h0 : (P * Q).coeff 5 = 0 := (hb 5).resolve_right (by linarith)
          exact (mul_eq_zero.mp (by linarith)).resolve_left hPk.1.ne'
        exact ⟨hq2, hq3⟩
      · have hq2 : Q.coeff 2 = 0 := by
          have h52 := hsat 5 2 (by decide) (by decide)
          rw [hp5, one_mul] at h52; exact h52
        have hq3 : Q.coeff 3 = 0 := by
          have hc5 := conv_five P Q p0 q0
          rw [hp5, hzero_k, hq2, hq4, hq5] at hc5
          simp only [zero_mul, mul_zero, add_zero] at hc5
          have h0 : P.coeff 2 * Q.coeff 3 = 0 :=
            le_antisymm (by linarith [bin_le_one (hb 5)]) (mul_nonneg hp2_pos.le (hq 3))
          exact (mul_eq_zero.mp h0).resolve_left hp2_pos.ne'
        exact ⟨hq2, hq3⟩
    have hc4 := conv_four P Q p0 q0
    rw [hzero_k, hq2_and_q3.1, hq2_and_q3.2, hq4] at hc4
    simp only [mul_zero, zero_add, add_zero] at hc4
    have hpos : 0 < P.coeff 3 * Q.coeff 1 := mul_pos hPk.1 hQm.1
    have hlt : P.coeff 3 * Q.coeff 1 < 1 :=
      (mul_le_of_le_one_right hPk.1.le hQm.2.le).trans_lt hPk.2
    exact bin_not_frac (hb 4) (by linarith) (by linarith)

private theorem deg7_case_15 {P Q : ℝ[X]} (mp : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hQle : ∀ i, Q.coeff i ≤ 1)
    (hQm : 0 < Q.coeff 1 ∧ Q.coeff 1 < 1)
    (hgapP : P.coeff 6 = 0) (hgapQ : Q.coeff 6 = 0)
    (hPk : 0 < P.coeff 2 ∧ P.coeff 2 < 1) (hzero_k : P.coeff 5 = 0)
    (hlate : ∀ i, 2 < i → i ≤ 7 → P.coeff i = 0 ∨ P.coeff i = 1) : False := by
  have hsat : ∀ i j, i + j = 7 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d7.symm) hj
  have hq5 : Q.coeff 5 = 0 := (mul_eq_zero.mp (hsat 2 5 (by decide) (by decide))).resolve_left hPk.1.ne'
  have hp3 : P.coeff 3 = 0 := by
    rcases hlate 3 (by decide) (by decide) with h | h
    · exact h
    · exfalso
      have hc3 := conv_three P Q p0 q0
      rw [h] at hc3
      linarith [bin_le_one (hb 3), mul_pos hPk.1 hQm.1, mul_nonneg (hp 1) (hq 2), hq 3]
  have hp4 : P.coeff 4 = 0 := by
    rcases hlate 4 (by decide) (by decide) with h | h
    · exact h
    · exfalso
      have hq3 : Q.coeff 3 = 0 := by
        have h43 := hsat 4 3 (by decide) (by decide)
        rw [h, one_mul] at h43; exact h43
      have hc4 := conv_four P Q p0 q0
      rw [h, hp3, hq3, zero_mul, mul_zero, add_zero, add_zero] at hc4
      have hq2 : Q.coeff 2 = 0 := by
        have h0 : P.coeff 2 * Q.coeff 2 = 0 :=
          le_antisymm (by linarith [bin_le_one (hb 4), hq 4]) (mul_nonneg hPk.1.le (hq 2))
        exact (mul_eq_zero.mp h0).resolve_left hPk.1.ne'
      have hc3 := conv_three P Q p0 q0
      rw [hp3, hq2, hq3] at hc3
      simp only [mul_zero, zero_add, add_zero] at hc3
      have hlt : P.coeff 2 * Q.coeff 1 < 1 :=
        (mul_le_of_le_one_right hPk.1.le hQm.2.le).trans_lt hPk.2
      exact bin_not_frac (hb 3) (by linarith [mul_pos hPk.1 hQm.1]) (by linarith)
  have hq4 : Q.coeff 4 = 0 := by
    have hc6 := conv_six P Q p0 q0
    rw [hgapP, hzero_k, hp4, hp3, hq5, hgapQ] at hc6
    simp only [zero_mul, mul_zero, zero_add, add_zero] at hc6
    have hlt : P.coeff 2 * Q.coeff 4 < 1 :=
      (mul_le_of_le_one_right hPk.1.le (hQle 4)).trans_lt hPk.2
    have h0 : (P * Q).coeff 6 = 0 := (hb 6).resolve_right (by linarith)
    exact (mul_eq_zero.mp (by linarith)).resolve_left hPk.1.ne'
  have hq3 : Q.coeff 3 = 0 := by
    have hc5 := conv_five P Q p0 q0
    rw [hzero_k, hp4, hp3, hq4, hq5] at hc5
    simp only [zero_mul, mul_zero, zero_add, add_zero] at hc5
    have hlt : P.coeff 2 * Q.coeff 3 < 1 :=
      (mul_le_of_le_one_right hPk.1.le (hQle 3)).trans_lt hPk.2
    have h0 : (P * Q).coeff 5 = 0 := (hb 5).resolve_right (by linarith)
    exact (mul_eq_zero.mp (by linarith)).resolve_left hPk.1.ne'
  have hq2 : Q.coeff 2 = 0 := by
    have hc4 := conv_four P Q p0 q0
    rw [hp4, hp3, hq3, hq4] at hc4
    simp only [zero_mul, mul_zero, zero_add, add_zero] at hc4
    have hlt : P.coeff 2 * Q.coeff 2 < 1 :=
      (mul_le_of_le_one_right hPk.1.le (hQle 2)).trans_lt hPk.2
    have h0 : (P * Q).coeff 4 = 0 := (hb 4).resolve_right (by linarith)
    exact (mul_eq_zero.mp (by linarith)).resolve_left hPk.1.ne'
  have hc3 := conv_three P Q p0 q0
  rw [hp3, hq2, hq3] at hc3
  simp only [mul_zero, zero_add, add_zero] at hc3
  have hlt : P.coeff 2 * Q.coeff 1 < 1 :=
    (mul_le_of_le_one_right hPk.1.le hQm.2.le).trans_lt hPk.2
  exact bin_not_frac (hb 3) (by linarith [mul_pos hPk.1 hQm.1]) (by linarith)

private theorem deg7_case_16 {P Q : ℝ[X]} (mp : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hQle : ∀ i, Q.coeff i ≤ 1)
    (hPm : 0 < P.coeff 1 ∧ P.coeff 1 < 1) (hQm : 0 < Q.coeff 1 ∧ Q.coeff 1 < 1)
    (hgapP : P.coeff 6 = 0) (hgapQ : Q.coeff 6 = 0)
    (hlate : ∀ i, 1 < i → i ≤ 7 → P.coeff i = 0 ∨ P.coeff i = 1) : False := by
  have hsat : ∀ i j, i + j = 7 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d7.symm) hj
  have hpq1 : 0 < P.coeff 1 * Q.coeff 1 := mul_pos hPm.1 hQm.1
  have hpq1_lt : P.coeff 1 * Q.coeff 1 < 1 :=
    (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
  have hp2 : P.coeff 2 = 0 := by
    rcases hlate 2 (by decide) (by decide) with h | h
    · exact h
    · exfalso; have hc2 := conv_two P Q p0 q0; rw [h] at hc2; linarith [bin_le_one (hb 2), hq 2]
  have hq2_pos : 0 < Q.coeff 2 := by
    have hc2 := conv_two P Q p0 q0; rw [hp2, zero_add] at hc2
    have h2one := bin_eq_one_of_pos (hb 2) (by linarith [hq 2]); linarith
  have hp5 : P.coeff 5 = 0 := (mul_eq_zero.mp (hsat 5 2 (by decide) (by decide))).resolve_right hq2_pos.ne'
  have hp1q2_pos : 0 < P.coeff 1 * Q.coeff 2 := mul_pos hPm.1 hq2_pos
  have hp1q2_lt : P.coeff 1 * Q.coeff 2 < 1 :=
    (mul_le_of_le_one_right hPm.1.le (hQle 2)).trans_lt hPm.2
  have hp3 : P.coeff 3 = 0 := by
    rcases hlate 3 (by decide) (by decide) with h | h
    · exact h
    · exfalso; have hc3 := conv_three P Q p0 q0; rw [h, hp2, zero_mul, add_zero] at hc3
      linarith [bin_le_one (hb 3), hq 3]
  have hq3_pos : 0 < Q.coeff 3 := by
    have hc3 := conv_three P Q p0 q0
    rw [hp3, hp2] at hc3
    simp only [zero_mul, zero_add, add_zero] at hc3
    have h3one := bin_eq_one_of_pos (hb 3) (by linarith [hq 3]); linarith
  have hp4 : P.coeff 4 = 0 := (mul_eq_zero.mp (hsat 4 3 (by decide) (by decide))).resolve_right hq3_pos.ne'
  have hp1q3_pos : 0 < P.coeff 1 * Q.coeff 3 := mul_pos hPm.1 hq3_pos
  have hp1q3_lt : P.coeff 1 * Q.coeff 3 < 1 :=
    (mul_le_of_le_one_right hPm.1.le (hQle 3)).trans_lt hPm.2
  have hq4_pos : 0 < Q.coeff 4 := by
    have hc4 := conv_four P Q p0 q0
    rw [hp4, hp3, hp2, zero_mul, zero_mul, zero_add, zero_add, zero_add] at hc4
    have h4one := bin_eq_one_of_pos (hb 4) (by linarith [hq 4]); linarith
  have hp1q4_pos : 0 < P.coeff 1 * Q.coeff 4 := mul_pos hPm.1 hq4_pos
  have hp1q4_lt : P.coeff 1 * Q.coeff 4 < 1 :=
    (mul_le_of_le_one_right hPm.1.le (hQle 4)).trans_lt hPm.2
  have hq5_pos : 0 < Q.coeff 5 := by
    have hc5 := conv_five P Q p0 q0
    rw [hp5, hp4, hp3, hp2] at hc5
    simp only [zero_mul, zero_add] at hc5
    have h5one := bin_eq_one_of_pos (hb 5) (by linarith [hq 5]); linarith
  have hc6 := conv_six P Q p0 q0
  rw [hgapP, hp5, hp4, hp3, hp2, hgapQ] at hc6
  simp only [zero_mul, zero_add, add_zero] at hc6
  have hpos : 0 < P.coeff 1 * Q.coeff 5 := mul_pos hPm.1 hq5_pos
  have hlt : P.coeff 1 * Q.coeff 5 < 1 :=
    (mul_le_of_le_one_right hPm.1.le (hQle 5)).trans_lt hPm.2
  exact bin_not_frac (hb 6) (by linarith) (by linarith)

private theorem deg7_case_24 {P Q : ℝ[X]} (mp : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hPm : 0 < P.coeff 2 ∧ P.coeff 2 < 1) (hQm : 0 < Q.coeff 2 ∧ Q.coeff 2 < 1)
    (hsum : P.coeff 2 + Q.coeff 2 = 1)
    (hgapP : P.coeff 5 = 0) (hgapQ : Q.coeff 5 = 0)
    (hPk : 0 < P.coeff 3 ∧ P.coeff 3 < 1) (hzero_k : P.coeff 4 = 0)
    (hearly : ∀ j < 2, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1))
    (hlate : ∀ i, 3 < i → i ≤ 7 → P.coeff i = 0 ∨ P.coeff i = 1) : False := by
  have hsat : ∀ i j, i + j = 7 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d7.symm) hj
  have hq4 : Q.coeff 4 = 0 := (mul_eq_zero.mp (hsat 3 4 (by decide) (by decide))).resolve_left hPk.1.ne'
  have hpq2 : 0 < P.coeff 2 * Q.coeff 2 := mul_pos hPm.1 hQm.1
  have hpq2_lt : P.coeff 2 * Q.coeff 2 < 1 :=
    (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
  have hp6 : P.coeff 6 = 0 := by
    rcases hlate 6 (by decide) (by decide) with h | h
    · exact h
    · exfalso
      have hq1 : Q.coeff 1 = 0 := by
        have h61 := hsat 6 1 (by decide) (by decide)
        rw [h, one_mul] at h61; exact h61
      have hc6 := conv_six P Q p0 q0
      rw [h, hgapP, hzero_k, hq4, hgapQ] at hc6
      simp only [zero_mul, mul_zero, add_zero] at hc6
      have hq3 : Q.coeff 3 = 0 := by
        have h0 : P.coeff 3 * Q.coeff 3 = 0 :=
          le_antisymm (by linarith [bin_le_one (hb 6), hq 6]) (mul_nonneg hPk.1.le (hq 3))
        exact (mul_eq_zero.mp h0).resolve_left hPk.1.ne'
      have hc4 := conv_four P Q p0 q0
      rw [hzero_k, hq1, hq3, hq4] at hc4
      simp only [mul_zero, zero_add, add_zero] at hc4
      exact bin_not_frac (hb 4) (by linarith) (by linarith)
  have hp1 : P.coeff 1 = 0 := by
    rcases (hearly 1 (by decide)).1 with h | h
    · exact h
    · exfalso
      have hq1 : Q.coeff 1 = 0 := by
        have hc1 := conv_one P Q p0 q0; rw [h] at hc1; linarith [bin_le_one (hb 1), hq 1]
      have hc3 := conv_three P Q p0 q0
      rw [hq1, h, mul_zero, add_zero, one_mul] at hc3
      have h3one := bin_eq_one_of_pos (hb 3) (by linarith [hPk.1, hQm.1, hq 3])
      have hq3_eq : Q.coeff 3 = P.coeff 2 - P.coeff 3 := by linarith
      have hc4 := conv_four P Q p0 q0
      rw [hzero_k, hq1, h, hq4] at hc4
      simp only [mul_zero, one_mul, zero_add, add_zero] at hc4
      have hpos4 : 0 < (P * Q).coeff 4 := by linarith [hpq2, hq 3]
      have hlt4 : (P * Q).coeff 4 < 1 := by
        have h4eq : (P * Q).coeff 4 = 1 - (1 - P.coeff 2) ^ 2 - P.coeff 3 := by
          rw [hc4, hq3_eq]; nlinarith
        have hsq : 0 < (1 - P.coeff 2) ^ 2 := sq_pos_of_pos (by linarith [hPm.2])
        linarith [hPk.1]
      exact bin_not_frac (hb 4) hpos4 hlt4
  have hc4 := conv_four P Q p0 q0
  rw [hzero_k, hp1, hq4] at hc4
  simp only [zero_mul, zero_add, add_zero] at hc4
  rcases (hearly 1 (by decide)).2 with hq1 | hq1
  · rw [hq1, mul_zero, zero_add] at hc4
    exact bin_not_frac (hb 4) (by linarith) (by linarith)
  · rw [hq1, mul_one] at hc4
    have h4one := bin_eq_one_of_pos (hb 4) (by linarith [hPk.1, hpq2])
    have hp3_eq : P.coeff 3 = 1 - P.coeff 2 * Q.coeff 2 := by linarith
    have hc3 := conv_three P Q p0 q0
    rw [hq1, hp1, mul_one, zero_mul, add_zero] at hc3
    have hgt3 : 1 < (P * Q).coeff 3 := by
      have hsq : 0 < P.coeff 2 ^ 2 := sq_pos_of_pos hPm.1
      nlinarith [hq 3]
    linarith [bin_le_one (hb 3)]

private theorem deg7_case_25 {P Q : ℝ[X]} (mp : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hPm : 0 < P.coeff 2 ∧ P.coeff 2 < 1) (hQm : 0 < Q.coeff 2 ∧ Q.coeff 2 < 1)
    (hsum : P.coeff 2 + Q.coeff 2 = 1)
    (hgapP : P.coeff 5 = 0) (hgapQ : Q.coeff 5 = 0)
    (hearly : ∀ j < 2, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1))
    (hlate : ∀ i, 2 < i → i ≤ 7 → P.coeff i = 0 ∨ P.coeff i = 1) :
    P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0 := by
  have hsat : ∀ i j, i + j = 7 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d7.symm) hj
  have hpq2 : 0 < P.coeff 2 * Q.coeff 2 := mul_pos hPm.1 hQm.1
  have hpq2_lt : P.coeff 2 * Q.coeff 2 < 1 :=
    (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
  have hp6 : P.coeff 6 = 0 := by
    rcases hlate 6 (by decide) (by decide) with h | h
    · exact h
    · exfalso
      have hq1 : Q.coeff 1 = 0 := by
        have h61 := hsat 6 1 (by decide) (by decide)
        rw [h, one_mul] at h61; exact h61
      have hc6 := conv_six P Q p0 q0
      rw [h, hgapP, hgapQ] at hc6
      simp only [zero_mul, mul_zero, add_zero] at hc6
      have hp4 : P.coeff 4 = 0 := by
        have h0 : P.coeff 4 * Q.coeff 2 = 0 := by
          refine le_antisymm ?_ (mul_nonneg (hp 4) (hq 2))
          linarith [bin_le_one (hb 6), mul_nonneg (hp 3) (hq 3),
            mul_nonneg (hp 2) (hq 4), hq 6]
        exact (mul_eq_zero.mp h0).resolve_right hQm.1.ne'
      have hq4 : Q.coeff 4 = 0 := by
        have h0 : P.coeff 2 * Q.coeff 4 = 0 := by
          refine le_antisymm ?_ (mul_nonneg (hp 2) (hq 4))
          linarith [bin_le_one (hb 6), mul_nonneg (hp 4) (hq 2),
            mul_nonneg (hp 3) (hq 3), hq 6]
        exact (mul_eq_zero.mp h0).resolve_left hPm.1.ne'
      rcases (hearly 1 (by decide)).1 with hp1 | hp1
      · have hc4 := conv_four P Q p0 q0
        rw [hp4, hq1, hp1, hq4] at hc4
        simp only [mul_zero, zero_mul, zero_add, add_zero] at hc4
        exact bin_not_frac (hb 4) (by linarith) (by linarith)
      · have hc3 := conv_three P Q p0 q0
        rw [hq1, hp1, mul_zero, add_zero, one_mul] at hc3
        have hp3 : P.coeff 3 = 0 := by
          rcases hlate 3 (by decide) (by decide) with h3 | h3
          · exact h3
          · exfalso; rw [h3] at hc3; linarith [bin_le_one (hb 3), hQm.1, hq 3]
        rw [hp3, zero_add] at hc3
        have h3one := bin_eq_one_of_pos (hb 3) (by linarith [hQm.1, hq 3])
        have hq3 : Q.coeff 3 = P.coeff 2 := by linarith
        have hc4 := conv_four P Q p0 q0
        rw [hp4, hq1, hp1, hq3, hq4] at hc4
        simp only [mul_zero, one_mul, zero_add, add_zero] at hc4
        have h4eq : (P * Q).coeff 4 = 1 - (1 - P.coeff 2) ^ 2 := by rw [hc4]; nlinarith
        have hpos4 : 0 < (P * Q).coeff 4 := by rw [hc4]; linarith [hpq2, hPm.1]
        have hlt4 : (P * Q).coeff 4 < 1 := by
          rw [h4eq]
          have hsq : 0 < (1 - P.coeff 2) ^ 2 := sq_pos_of_pos (by linarith [hPm.2])
          linarith
        exact bin_not_frac (hb 4) hpos4 hlt4
  have hp3 : P.coeff 3 = 0 := by
    rcases hlate 3 (by decide) (by decide) with h | h
    · exact h
    · exfalso
      have hq4 : Q.coeff 4 = 0 := by
        have h34 := hsat 3 4 (by decide) (by decide)
        rw [h, one_mul] at h34; exact h34
      have hc3 := conv_three P Q p0 q0
      rw [h] at hc3
      have hq1 : Q.coeff 1 = 0 := by
        have h0 : P.coeff 2 * Q.coeff 1 = 0 :=
          le_antisymm (by linarith [bin_le_one (hb 3), mul_nonneg (hp 1) (hq 2), hq 3])
            (mul_nonneg hPm.1.le (hq 1))
        exact (mul_eq_zero.mp h0).resolve_left hPm.1.ne'
      have hp1 : P.coeff 1 = 0 := by
        have h0 : P.coeff 1 * Q.coeff 2 = 0 :=
          le_antisymm (by linarith [bin_le_one (hb 3), mul_nonneg (hp 2) (hq 1), hq 3])
            (mul_nonneg (hp 1) hQm.1.le)
        exact (mul_eq_zero.mp h0).resolve_right hQm.1.ne'
      have hq3 : Q.coeff 3 = 0 := by
        linarith [bin_le_one (hb 3), mul_nonneg (hp 2) (hq 1), mul_nonneg (hp 1) (hq 2), hq 3]
      have hc5 := conv_five P Q p0 q0
      rw [hgapP, hq1, h, hq3, hp1, hq4, hgapQ] at hc5
      simp only [mul_zero, one_mul, zero_add, add_zero] at hc5
      exact bin_not_frac (hb 5) (by linarith [hQm.1]) (by linarith [hQm.2])
  have hp1 : P.coeff 1 = 0 := by
    rcases (hearly 1 (by decide)).1 with h | h
    · exact h
    · exfalso
      have hq1 : Q.coeff 1 = 0 := by
        have hc1 := conv_one P Q p0 q0; rw [h] at hc1; linarith [bin_le_one (hb 1), hq 1]
      have hc3 := conv_three P Q p0 q0
      rw [hp3, hq1, h] at hc3
      simp only [mul_zero, one_mul, zero_add, add_zero] at hc3
      have h3one := bin_eq_one_of_pos (hb 3) (by linarith [hQm.1, hq 3])
      have hq3 : Q.coeff 3 = P.coeff 2 := by linarith
      have hc4 := conv_four P Q p0 q0
      rw [hp3, h, hq3, zero_mul, add_zero, one_mul] at hc4
      have h4mid : P.coeff 2 * Q.coeff 2 + P.coeff 2 = 1 - (1 - P.coeff 2) ^ 2 := by nlinarith
      have hmid_pos : 0 < P.coeff 2 * Q.coeff 2 + P.coeff 2 := by linarith [hpq2, hPm.1]
      have hmid_lt : P.coeff 2 * Q.coeff 2 + P.coeff 2 < 1 := by
        rw [h4mid]
        have hsq : 0 < (1 - P.coeff 2) ^ 2 := sq_pos_of_pos (by linarith [hPm.2])
        linarith
      have hp4 : P.coeff 4 = 0 := by
        rcases hlate 4 (by decide) (by decide) with h4 | h4
        · exact h4
        · exfalso; rw [h4] at hc4; linarith [bin_le_one (hb 4), hq 4]
      rw [hp4, zero_add] at hc4
      have h4one := bin_eq_one_of_pos (hb 4) (by linarith [hq 4])
      have hq4_eq : Q.coeff 4 = (1 - P.coeff 2) ^ 2 := by linarith
      have hc5 := conv_five P Q p0 q0
      rw [hgapP, hp4, hp3, h, hq3, hq4_eq, hgapQ] at hc5
      simp only [zero_mul, one_mul, zero_add, add_zero] at hc5
      have h5eq : (P * Q).coeff 5 = 1 - 2 * P.coeff 2 * (1 - P.coeff 2) := by rw [hc5]; ring
      have hpos5 : 0 < (P * Q).coeff 5 := by
        rw [hc5]; exact add_pos_of_pos_of_nonneg (mul_pos hPm.1 hPm.1) (sq_nonneg _)
      have hlt5 : (P * Q).coeff 5 < 1 := by
        rw [h5eq]
        have hprod : 0 < 2 * P.coeff 2 * (1 - P.coeff 2) :=
          mul_pos (by linarith [hPm.1]) (by linarith [hPm.2])
        linarith
      exact bin_not_frac (hb 5) hpos5 hlt5
  exact ⟨hp1, hp3, hgapP, hp6⟩

private theorem deg7_case_34 {P Q : ℝ[X]} (mp : P.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hPm : 0 < P.coeff 3 ∧ P.coeff 3 < 1) (hQm : 0 < Q.coeff 3 ∧ Q.coeff 3 < 1)
    (hgapP : P.coeff 4 = 0) (hgapQ : Q.coeff 4 = 0)
    (hearly : ∀ j < 3, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1))
    (hlate : ∀ i, 3 < i → i ≤ 7 → P.coeff i = 0 ∨ P.coeff i = 1) :
    P.coeff 6 = 0 ∧ P.coeff 4 = 0 ∧ P.coeff 2 = 0 ∧ P.coeff 1 = 0 := by
  have hsat : ∀ i j, i + j = 7 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d7.symm) hj
  have hp6 : P.coeff 6 = 0 := by
    rcases hlate 6 (by decide) (by decide) with h | h
    · exact h
    · exfalso
      have hc6 := conv_six P Q p0 q0
      rw [h] at hc6
      linarith [bin_le_one (hb 6), mul_pos hPm.1 hQm.1, mul_nonneg (hp 5) (hq 1),
        mul_nonneg (hp 4) (hq 2), mul_nonneg (hp 2) (hq 4), mul_nonneg (hp 1) (hq 5), hq 6]
  have hp1 : P.coeff 1 = 0 := by
    rcases (hearly 1 (by decide)).1 with h | h
    · exact h
    · exfalso
      have hq1 : Q.coeff 1 = 0 := by
        have hc1 := conv_one P Q p0 q0; rw [h] at hc1; linarith [bin_le_one (hb 1), hq 1]
      have hc4 := conv_four P Q p0 q0
      rw [hgapP, hq1, h, hgapQ] at hc4
      simp only [mul_zero, one_mul, zero_add, add_zero] at hc4
      have h22 : P.coeff 2 * Q.coeff 2 = 0 ∨ P.coeff 2 * Q.coeff 2 = 1 := by
        rcases (hearly 2 (by decide)).1 with h2 | h2 <;>
        rcases (hearly 2 (by decide)).2 with hq2 | hq2 <;> simp [h2, hq2]
      rcases h22 with h0 | h1
      · rw [h0, zero_add] at hc4
        exact bin_not_frac (hb 4) (by linarith [hQm.1]) (by linarith [hQm.2])
      · rw [h1] at hc4
        linarith [bin_le_one (hb 4), hQm.1]
  have hp2 : P.coeff 2 = 0 := by
    rcases (hearly 2 (by decide)).1 with h | h
    · exact h
    · exfalso
      have hq2 : Q.coeff 2 = 0 := by
        have hc2 := conv_two P Q p0 q0
        rw [h, hp1, zero_mul, add_zero] at hc2
        linarith [bin_le_one (hb 2), hq 2]
      have hc5 := conv_five P Q p0 q0
      rw [hgapP, hq2, h, hp1, hgapQ] at hc5
      simp only [zero_mul, mul_zero, one_mul, add_zero] at hc5
      have hp5 : P.coeff 5 = 0 := by
        rcases hlate 5 (by decide) (by decide) with h5 | h5
        · exact h5
        · exfalso; rw [h5] at hc5; linarith [bin_le_one (hb 5), hQm.1, hq 5]
      rw [hp5, zero_add] at hc5
      have h5one := bin_eq_one_of_pos (hb 5) (by linarith [hQm.1, hq 5])
      have hq5_pos : 0 < Q.coeff 5 := by linarith [hQm.2]
      have h25 := hsat 2 5 (by decide) (by decide)
      rw [h, one_mul] at h25
      linarith
  exact ⟨hp6, hgapP, hp2, hp1⟩

/-- Every non-binary degree-seven factor has `P` or `P.reverse` supported on `{0, 2, 4, 7}`. -/
private theorem deg7_classify_ordered {P Q : ℝ[X]} (mp : P.Monic) (_mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    {m k : ℕ} (hm0 : 0 < m) (hmd : m < 7) (hk0 : 0 < k) (hkd : k < 7)
    (hmk : m < k) (hsum_le : m + k ≤ 7)
    (hPm : 0 < P.coeff m ∧ P.coeff m < 1)
    (hQm : 0 < Q.coeff m ∧ Q.coeff m < 1)
    (hsum : P.coeff m + Q.coeff m = 1)
    (hgapP : P.coeff (7 - m) = 0)
    (hgapQ : Q.coeff (7 - m) = 0)
    (hPk : 0 < P.coeff (7 - k) ∧ P.coeff (7 - k) < 1)
    (hzero_k : P.coeff k = 0)
    (hearly : ∀ j < m, (P.coeff j = 0 ∨ P.coeff j = 1) ∧ (Q.coeff j = 0 ∨ Q.coeff j = 1))
    (hlate : ∀ i, 7 - k < i → i ≤ 7 → P.coeff i = 0 ∨ P.coeff i = 1) :
    (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0) ∨
      (P.coeff 6 = 0 ∧ P.coeff 4 = 0 ∧ P.coeff 2 = 0 ∧ P.coeff 1 = 0) := by
  have hQle : ∀ i, Q.coeff i ≤ 1 :=
    GreenFactorBounds.factor_coeff_upper Q P hq hp mp (by simpa only [mul_comm Q P] using hb)
  have hsat : ∀ i j, i + j = 7 → 0 < j → P.coeff i * Q.coeff j = 0 :=
    fun i j hs hj => saturated_at mp q0 hp hq hb (hs.trans d7.symm) hj
  have hcases :
      (m = 1 ∧ k = 2) ∨ (m = 1 ∧ k = 3) ∨ (m = 1 ∧ k = 4) ∨
      (m = 1 ∧ k = 5) ∨ (m = 1 ∧ k = 6) ∨ (m = 2 ∧ k = 3) ∨
      (m = 2 ∧ k = 4) ∨ (m = 2 ∧ k = 5) ∨ (m = 3 ∧ k = 4) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso
    have hc2 := conv_two P Q p0 q0
    rw [hzero_k, zero_add] at hc2
    have hpq1 : 0 < P.coeff 1 * Q.coeff 1 := mul_pos hPm.1 hQm.1
    have hpq1_lt : P.coeff 1 * Q.coeff 1 < 1 :=
      (mul_le_of_le_one_right hPm.1.le hQm.2.le).trans_lt hPm.2
    have h2one := bin_eq_one_of_pos (hb 2) (by linarith [hq 2])
    have hq2_pos : 0 < Q.coeff 2 := by linarith
    have h52 := hsat 5 2 (by decide) (by decide)
    linarith [mul_pos hPk.1 hq2_pos]
  · exact (deg7_case_13 mp hp hq p0 q0 d7 hb hQle hPm hQm hsum hPk hzero_k).elim
  · exact (deg7_case_14 mp hp hq p0 q0 d7 hb hQle hPm hQm hsum hgapP hgapQ hPk hzero_k hlate).elim
  · exact (deg7_case_15 mp hp hq p0 q0 d7 hb hQle hQm hgapP hgapQ hPk hzero_k hlate).elim
  · exact (deg7_case_16 mp hp hq p0 q0 d7 hb hQle hPm hQm hgapP hgapQ hlate).elim
  · left
    have hq3 : Q.coeff 3 = 0 := (mul_eq_zero.mp (hsat 4 3 (by decide) (by decide))).resolve_left hPk.1.ne'
    have hp6 : P.coeff 6 = 0 := by
      rcases hlate 6 (by decide) (by decide) with h | h
      · exact h
      · exfalso
        have hc6 := conv_six P Q p0 q0
        rw [h] at hc6
        linarith [bin_le_one (hb 6), mul_pos hPk.1 hQm.1, mul_nonneg (hp 5) (hq 1),
          mul_nonneg (hp 3) (hq 3), mul_nonneg (hp 2) (hq 4), mul_nonneg (hp 1) (hq 5), hq 6]
    have hp1 : P.coeff 1 = 0 := by
      rcases (hearly 1 (by decide)).1 with h | h
      · exact h
      · exfalso
        have hq1 : Q.coeff 1 = 0 := by
          have hc1 := conv_one P Q p0 q0; rw [h] at hc1; linarith [bin_le_one (hb 1), hq 1]
        have hc3 := conv_three P Q p0 q0
        rw [hzero_k, hq1, h, hq3] at hc3
        simp only [mul_zero, one_mul, zero_add, add_zero] at hc3
        exact bin_not_frac (hb 3) (by linarith [hQm.1]) (by linarith [hQm.2])
    exact ⟨hp1, hzero_k, hgapP, hp6⟩
  · exact (deg7_case_24 mp hp hq p0 q0 d7 hb hPm hQm hsum hgapP hgapQ hPk hzero_k hearly hlate).elim
  · exact Or.inl (deg7_case_25 mp hp hq p0 q0 d7 hb hPm hQm hsum hgapP hgapQ hearly hlate)
  · exact Or.inr (deg7_case_34 mp hp hq p0 q0 d7 hb hPm hQm hgapP hgapQ hearly hlate)

theorem deg7_even_interior_or_reverse {P Q : ℝ[X]} (mp : P.Monic) (mq : Q.Monic)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1) (d7 : P.natDegree = 7)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (hbad : ¬ (∀ i, P.coeff i = 0 ∨ P.coeff i = 1)) :
    (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0) ∨
      (P.reverse.coeff 1 = 0 ∧ P.reverse.coeff 3 = 0 ∧
        P.reverse.coeff 5 = 0 ∧ P.reverse.coeff 6 = 0) := by
  have hrev_iff :
      (P.reverse.coeff 1 = 0 ∧ P.reverse.coeff 3 = 0 ∧
        P.reverse.coeff 5 = 0 ∧ P.reverse.coeff 6 = 0) ↔
      (P.coeff 6 = 0 ∧ P.coeff 4 = 0 ∧ P.coeff 2 = 0 ∧ P.coeff 1 = 0) := by
    rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      Polynomial.coeff_reverse, Polynomial.coeff_reverse,
      Polynomial.revAt_le (by rw [d7]; omega),
      Polynomial.revAt_le (by rw [d7]; omega),
      Polynomial.revAt_le (by rw [d7]; omega),
      Polynomial.revAt_le (by rw [d7]; omega), d7]
  obtain ⟨m, k, hm0, hmd, _, hk0, hkd, _, hmk, hsum_le, hPm, hQm, hsum, hgapP, hgapQ,
    hPk, hzero_k, hearly, hlate⟩ := corner_constraints mp mq hp hq p0 q0 hb hbad
  rw [d7] at hmd hkd hsum_le hgapP hgapQ hPk hlate
  by_cases hord : m < k
  · rcases deg7_classify_ordered mp mq hp hq p0 q0 d7 hb hm0 hmd hk0 hkd hord hsum_le
      hPm hQm hsum hgapP hgapQ hPk hzero_k hearly hlate with hL | hR
    · exact Or.inl hL
    · exact Or.inr (hrev_iff.mpr hR)
  · obtain ⟨mpr, hpr, p0r, pdeg⟩ := reverse_facts P mp hp p0
    obtain ⟨mqr, hqr, q0r, _⟩ := reverse_facts Q mq hq q0
    have d7r : P.reverse.natDegree = 7 := pdeg.trans d7
    have hbadr : ¬ (∀ i, P.reverse.coeff i = 0 ∨ P.reverse.coeff i = 1) :=
      fun h => hbad ((binary_reverse_iff P).mp h)
    obtain ⟨mr, kr, hmr0, hmrd, _, hkr0, hkrd, _, _, hsumr, hPmr, hQmr, hsum_r,
      hgapPr, hgapQr, hPkr, hzero_kr, hearlyr, hlater⟩ :=
      corner_constraints mpr mqr hpr hqr p0r q0r (reverse_mul_binary hb) hbadr
    rw [d7r] at hmrd hkrd hsumr hgapPr hgapQr hPkr hlater
    have hmr_eq : mr = k := by
      have h1 : mr ≤ k := by
        by_contra hgt
        have hbin := (hearlyr k (by omega)).1
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d7]; omega), d7] at hbin
        rcases hbin with h0 | h1 <;> linarith [hPk.1, hPk.2]
      have h2 : k ≤ mr := by
        by_contra hgt
        have hbin := hlate (7 - mr) (by omega) (by omega)
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d7]; omega), d7] at hPmr
        rcases hbin with h0 | h1 <;> linarith [hPmr.1, hPmr.2]
      omega
    have hkr_eq : kr = m := by
      have h1 : kr ≤ m := by
        by_contra hgt
        have hbin := hlater (7 - m) (by omega) (by omega)
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d7]; omega), d7] at hbin
        have hsub : 7 - (7 - m) = m := by omega
        rw [hsub] at hbin
        rcases hbin with h0 | h1 <;> linarith [hPm.1, hPm.2]
      have h2 : m ≤ kr := by
        by_contra hgt
        have hbin := (hearly kr (by omega)).1
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by rw [d7]; omega), d7] at hPkr
        have hsub : 7 - (7 - kr) = kr := by omega
        rw [hsub] at hPkr
        rcases hbin with h0 | h1 <;> linarith [hPkr.1, hPkr.2]
      omega
    have hordr : mr < kr := by omega
    rcases deg7_classify_ordered mpr mqr hpr hqr p0r q0r d7r (reverse_mul_binary hb)
      hmr0 hmrd hkr0 hkrd hordr hsumr hPmr hQmr hsum_r hgapPr hgapQr
      hPkr hzero_kr hearlyr hlater with hL | hR
    · exact Or.inr hL
    · left
      have hrev_r :
          (P.reverse.coeff 6 = 0 ∧ P.reverse.coeff 4 = 0 ∧
            P.reverse.coeff 2 = 0 ∧ P.reverse.coeff 1 = 0) ↔
          (P.coeff 1 = 0 ∧ P.coeff 3 = 0 ∧ P.coeff 5 = 0 ∧ P.coeff 6 = 0) := by
        rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse,
          Polynomial.coeff_reverse, Polynomial.coeff_reverse,
          Polynomial.revAt_le (by rw [d7]; omega),
          Polynomial.revAt_le (by rw [d7]; omega),
          Polynomial.revAt_le (by rw [d7]; omega),
          Polynomial.revAt_le (by rw [d7]; omega), d7]
      exact hrev_r.mp hR

theorem reverse_nonpalindromic {P Q : ℝ[X]} (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (hrev : ∃ k ≤ P.natDegree, (P * Q).reverse.coeff k ≠ (P * Q).coeff k)
    (pdeg : P.reverse.natDegree = P.natDegree) :
    ∃ k ≤ P.reverse.natDegree,
      (P.reverse * Q.reverse).reverse.coeff k ≠ (P.reverse * Q.reverse).coeff k := by
  obtain ⟨k, hk, hne⟩ := hrev
  refine ⟨k, pdeg.symm ▸ hk, ?_⟩
  have h0 : (P * Q).coeff 0 = 1 := by rw [Polynomial.mul_coeff_zero, p0, q0, one_mul]
  have hntd : (P * Q).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [h0]; exact one_ne_zero))
  have hdeg : (P * Q).reverse.natDegree = (P * Q).natDegree := by
    rw [Polynomial.reverse_natDegree, hntd, Nat.sub_zero]
  rw [← Polynomial.reverse_mul_of_domain, Polynomial.coeff_reverse, hdeg,
    Polynomial.coeff_reverse, Polynomial.revAt_invol]
  exact hne.symm

theorem reverse_non_totally_real {P : ℝ[X]}
    (hTR : ∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) :
    ∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.reverse.coeff n)) = 0 ∧ z.im ≠ 0 := by
  obtain ⟨n, z, hroot, him⟩ := hTR
  have hn : n ≤ P.natDegree := by
    by_contra hgt
    have hz : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hgt)
    rw [hz, minpoly.zero, Polynomial.aeval_X] at hroot
    exact him (by simp [hroot])
  refine ⟨P.natDegree - n, z, ?_, him⟩
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn]
  exact hroot

end OMA.Green28R3Structural



namespace OMA.R_Green28_green_28_R3

open Polynomial
open scoped Polynomial
open GreenFactorBounds

/-- Degree-seven even-interior core: `P(x) = 1 + a x^2 + b x^4 + x^7` with `deg P < deg Q`,
asymmetric product, and a non-real Galois conjugate among the coefficients of `P`. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 7 →
    P.natDegree < Q.natDegree →
    P.coeff 1 = 0 → P.coeff 3 = 0 → P.coeff 5 = 0 → P.coeff 6 = 0 →
    (∃ k ≤ P.natDegree, (P * Q).reverse.coeff k ≠ (P * Q).coeff k) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

/-- Higher-degree core (`deg P >= 8`) with at least two internal zeros (`P.support.card + 1 <= deg P`),
non-reflected support, asymmetric product, and a non-real Galois conjugate. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 8 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    P.support.card + 1 ≤ P.natDegree →
    (∃ i, 0 < P.coeff i ∧ P.coeff (P.natDegree - i) = 0) →
    (∃ k ≤ P.natDegree, (P * Q).reverse.coeff k ≠ (P * Q).coeff k) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

theorem main : H1 → H2 → type_of% @Green28.green_28 := by
  intro hDeg7 hHigh
  apply OMA.Green28Transport.both_factors_transport
  intro P Q monicP monicQ posP posQ productConst binary
  have hk (i : ℕ) : (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1 := by
    by_cases h : (P * Q).coeff i = 0
    · exact Or.inl h
    · exact Or.inr (binary i h)
  obtain ⟨hP0, hQ0⟩ := constant_one P Q monicP monicQ posP posQ hk productConst
  have factors : (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
    by_cases reflected : ∀ k ≤ min P.natDegree Q.natDegree,
        (P * Q).reverse.coeff k = (P * Q).coeff k
    · exact Green28PalindromicFactors.factors_binary_of_reciprocal_prefix
        monicP monicQ posP posQ reflected hk
    push Not at reflected
    have sorted (A B : ℝ[X]) (mA : A.Monic) (mB : B.Monic)
        (posA : ∀ i, 0 ≤ A.coeff i) (posB : ∀ i, 0 ≤ B.coeff i)
        (a0 : A.coeff 0 = 1) (b0 : B.coeff 0 = 1)
        (ord : A.natDegree < B.natDegree)
        (nonpal : ∃ k ≤ A.natDegree, (A * B).reverse.coeff k ≠ (A * B).coeff k)
        (bin : ∀ i, (A * B).coeff i = 0 ∨ (A * B).coeff i = 1) :
        (∀ i, A.coeff i = 0 ∨ A.coeff i = 1) ∧
        (∀ i, B.coeff i = 0 ∨ B.coeff i = 1) := by
      have first : ∀ i, A.coeff i = 0 ∨ A.coeff i = 1 := by
        by_cases hTR : ∀ n, ∀ z : ℂ, aeval z (minpoly ℚ (A.coeff n)) = 0 → z.im = 0
        · exact OMA.Green28TotallyReal.zero_one_of_totally_real mA mB posA posB a0 b0 bin hTR
        push Not at hTR
        by_cases d1 : A.natDegree ≤ 1
        · exact degree_le_one_binary A mA a0 d1
        by_cases d2 : A.natDegree = 2
        · exact degree_two_binary A B mA posA posB a0 b0 d2 bin
        by_cases d4 : A.natDegree ≤ 4
        · exact GreenSmallDegree.degree_three_or_four_binary mA mB posA posB a0 b0 (by omega) bin
        by_cases d5 : A.natDegree = 5
        · exact OMA.Green28Deg5.deg5_binary mA mB posA posB a0 b0 d5 bin
        by_cases d6 : A.natDegree = 6
        · exact OMA.Green28R3Structural.deg6_binary mA mB posA posB a0 b0 d6 bin
        by_cases d7 : A.natDegree = 7
        · by_contra hbad
          rcases OMA.Green28R3Structural.deg7_even_interior_or_reverse mA mB posA posB a0 b0 d7 bin hbad with
              ⟨h1, h3, h5, h6⟩ | ⟨h1, h3, h5, h6⟩
          · exact hbad (hDeg7 A B mA mB posA posB a0 b0 d7 ord h1 h3 h5 h6 nonpal bin hTR)
          · obtain ⟨mAr, posAr, a0r, adeg⟩ := OMA.Green28R3Structural.reverse_facts A mA posA a0
            obtain ⟨mBr, posBr, b0r, bdeg⟩ := OMA.Green28R3Structural.reverse_facts B mB posB b0
            have hbinr := OMA.Green28R3Structural.reverse_mul_binary bin
            have hnonpalr := OMA.Green28R3Structural.reverse_nonpalindromic a0 b0 nonpal adeg
            have hTRr := OMA.Green28R3Structural.reverse_non_totally_real hTR
            have hrev_bin := hDeg7 A.reverse B.reverse mAr mBr posAr posBr a0r b0r
              (adeg.trans d7) (by omega) h1 h3 h5 h6 hnonpalr hbinr hTRr
            exact hbad ((OMA.Green28R3Structural.binary_reverse_iff A).mp hrev_bin)
        · by_contra hbad
          obtain ⟨hcard, hrefl⟩ :=
            OMA.Green28R3Structural.two_internal_zeros mA mB posA posB a0 b0 (by omega) bin hbad
          exact hbad (hHigh A B mA mB posA posB a0 b0 (by omega) ord hcard hrefl nonpal bin hTR)
      exact ⟨first, Green28PalindromicFactors.second_binary_of_first a0 posB first bin⟩
    have hkSwap (i : ℕ) : (Q * P).coeff i = 0 ∨ (Q * P).coeff i = 1 := by
      simpa only [mul_comm Q P] using hk i
    by_cases hdeg : P.natDegree < Q.natDegree
    · exact sorted P Q monicP monicQ posP posQ hP0 hQ0 hdeg
        (by simpa only [min_eq_left hdeg.le] using reflected) hk
    by_cases hdeg' : Q.natDegree < P.natDegree
    · exact (sorted Q P monicQ monicP posQ posP hQ0 hP0 hdeg'
        (by simpa only [min_eq_right hdeg'.le, mul_comm Q P] using reflected) hkSwap).symm
    rcases degree_or_constant P Q monicP monicQ posP posQ hk hP0 hQ0 with h | h | h
    · subst P
      exact ⟨degree_le_one_binary _ monicP hP0 (by simp),
        fun i => by simpa only [one_mul] using hk i⟩
    · subst Q
      exact ⟨fun i => by simpa only [mul_one] using hk i,
        degree_le_one_binary _ monicQ hQ0 (by simp)⟩
    · exact (h (le_antisymm (le_of_not_gt hdeg') (le_of_not_gt hdeg))).elim
  exact ⟨fun i h => (factors.1 i).resolve_left h, fun i h => (factors.2 i).resolve_left h⟩

end OMA.R_Green28_green_28_R3
