import OMAStatements.S_mo_103533
import Mathlib

-- Problem: mo-103533
-- Upstream: https://mathoverflow.net/questions/103533
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_103533
namespace OMA.Aux_mo_103533
open Polynomial
variable {n : ℕ} {R : Type} [CommRing R]

lemma binom (m : ℕ) (hm : m < n) (a b c : R[X]) :
    (a + b)^m * c = ∑ k : Fin n, C (m.choose k.val : R) * (a^k.val * b^(m-k.val) * c) := by
  rw [add_pow, Finset.sum_mul, Fin.sum_univ_eq_sum_range
    (fun k => C (m.choose k : R) * (a^k * b^(m-k) * c))]
  trans ∑ k ∈ Finset.range (m+1), C (m.choose k : R) * (a^k * b^(m-k) * c)
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_natCast]
    ring
  · apply Finset.sum_subset (Finset.range_mono hm)
    intro k _ h
    simp only [Finset.mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (show m < k by omega)]

lemma pas (i j : Fin n) : pascalLower n R i j = (i.val.choose j.val : R) := by
  by_cases h : j ≤ i
  · simp [pascalLower,h]
  · simp [pascalLower,h,Nat.choose_eq_zero_of_lt (show i.val < j.val by omega)]

lemma pinv : pascalLower n R * pascalLowerInv n R = 1 := by
  ext i j
  have h := congrArg (fun p : R[X] => p.coeff j.val)
    (binom i.val i.isLt (X + C (-1 : R)) 1 1)
  simp only [map_neg, map_one, neg_add_cancel_right, one_pow, mul_one,
    finsetSum_coeff, coeff_C_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [coeff_X_pow] at h
  simp only [Fin.val_inj] at h
  simp only [eq_comm (a := j) (b := i)] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  rw [pas, show (-1 : R[X]) = C (-1 : R) by simp, coeff_X_add_C_pow]
  by_cases hj : j ≤ k
  · simp [pascalLowerInv,hj]
  · simp [pascalLowerInv,hj,Nat.choose_eq_zero_of_lt (show k.val < j.val by omega)]

lemma wl (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (longestWeyl n R * M) i j = M i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [longestWeyl, Fin.rev, show i.val + (n - (i.val + 1)) + 1 = n by omega]
  · intro k _ hk
    simp [longestWeyl, show i.val + k.val + 1 ≠ n by
      intro he
      apply hk
      ext
      simp [Fin.rev]
      omega]
  · simp

lemma wr (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (M * longestWeyl n R) i j = M i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp [longestWeyl, Fin.rev, show n - (j.val + 1) + j.val + 1 = n by omega]
  · intro k _ hk
    simp [longestWeyl, show k.val + j.val + 1 ≠ n by
      intro he
      apply hk
      ext
      simp [Fin.rev]
      omega]
  · simp

lemma bru : pascalLower n R = bruhatB1 n R * longestWeyl n R * bruhatB2 n R := by
  ext i j
  let m := n - 1 - i.val
  have hm : m < n := by unfold m; omega
  have h := congrArg (fun p : R[X] => p.coeff j.val)
    (binom m hm (-X) (X+1) ((X+1)^i.val))
  have e : -(X : R[X]) + (X+1) = 1 := by ring
  simp only [e, one_pow, one_mul, coeff_X_add_one_pow, finsetSum_coeff, coeff_C_mul] at h
  rw [pas, h, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [wr]
  have ek : k.rev.val = n - 1 - k.val := by simp [Fin.rev]; omega
  by_cases hk : k.val ≤ m
  · have hb : bruhatB1 n R i k.rev = (m.choose k.val : R) := by
      simp only [bruhatB1, Matrix.of_apply, if_pos (show i ≤ k.rev by unfold m at hk; omega)]
      rw [show k.rev.val - i.val = m - k.val by unfold m; omega, Nat.choose_symm hk]
    rw [hb, mul_assoc ((-X : R[X])^_), ← pow_add,
      show m - k.val + i.val = n - 1 - k.val by unfold m at *; omega,
      neg_pow, mul_assoc, mul_comm (X ^ k.val), show (-1 : R[X]) = C (-1 : R) by simp,
      ← map_pow, coeff_C_mul, coeff_mul_X_pow']
    congr 1
    simp only [bruhatB2, Matrix.of_apply, coeff_X_add_one_pow, Fin.le_def]
    split <;> simp
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk), bruhatB1,
      show ¬ i ≤ k.rev by unfold m at hk; omega]

lemma b1 : (bruhatB1 n R).BlockTriangular id := by
  intro i j h
  simp [bruhatB1, not_le.mpr (show j < i from h)]

lemma b2 : (bruhatB2 n R).BlockTriangular id := by
  intro i j h
  simp [bruhatB2, not_le.mpr (show j < i from h)]

lemma strict {A B M : Matrix (Fin n) (Fin n) R}
    (a : A.BlockTriangular id) (b : B.BlockTriangular id) (h : IsStrictUpper M) :
    IsStrictUpper (A * M * B) := by
  intro i j hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : j < k
  · rw [b hk, mul_zero]
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l < i
  · rw [a hl, zero_mul, zero_mul]
  rw [h l k (by omega), mul_zero, zero_mul]

lemma section_exists (Z : Matrix (Fin n) (Fin n) R) (hz : IsStrictLower Z) :
    ∃ X, IsStrictUpper X ∧ cotangentMap (pascalLower n R) (pascalLowerInv n R) X = Z := by
  let A := bruhatB1 n R
  let B := bruhatB2 n R
  let W := longestWeyl n R
  have ha : A.BlockTriangular id := b1
  have hb : B.BlockTriangular id := b2
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A (by
    rw [Matrix.det_of_isUpperTriangular ha]
    simp [A, bruhatB1])
  let _ : Invertible B := Matrix.invertibleOfIsUnitDet B (by
    rw [Matrix.det_of_isUpperTriangular hb]
    simp only [B, bruhatB2, Matrix.of_apply, le_refl, if_true, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, Finset.prod_pow_eq_pow_sum]
    exact (isUnit_one.neg : IsUnit (-1 : R)).pow _)
  have hw : W * W = 1 := by
    ext i j
    rw [wl, Matrix.one_apply]
    simp only [W, longestWeyl, Matrix.of_apply, Fin.rev]
    split <;> split <;> first | rfl | omega
  let M := A⁻¹ * Z * A
  let L := projStrictLower M
  have hu : (M - L).BlockTriangular id := by
    intro i j h
    simp [L, projStrictLower, show j < i from h]
  have hai := Matrix.blockTriangular_inv_of_blockTriangular ha
  have ht := (ha.mul hu).mul hai
  refine ⟨B⁻¹ * (W * L * W) * B, strict (Matrix.blockTriangular_inv_of_blockTriangular hb) hb ?_, ?_⟩
  · intro i j h
    rw [wr, wl]
    simp [L, projStrictLower, Fin.rev_lt_rev, not_lt.mpr h]
  have hp : pascalLower n R * (B⁻¹ * (W * L * W) * B) =
      A * L * A⁻¹ * pascalLower n R := by
    rw [bru]
    change A * W * B * _ = _ * (A * W * B)
    simp only [← mul_assoc,
      show ∀ T : Matrix (Fin n) (Fin n) R, T * B * B⁻¹ = T from fun T => by
        rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one],
      show ∀ T : Matrix (Fin n) (Fin n) R, T * W * W = T from fun T => by
        rw [mul_assoc, hw, mul_one],
      show ∀ T : Matrix (Fin n) (Fin n) R, T * A⁻¹ * A = T from fun T => by
        rw [mul_assoc, Matrix.inv_mul_of_invertible, mul_one]]
  have he : A * M * A⁻¹ = Z := by
    unfold M
    rw [← mul_assoc, ← mul_assoc, Matrix.mul_inv_of_invertible, one_mul,
      mul_assoc, Matrix.mul_inv_of_invertible, mul_one]
  rw [mul_sub, sub_mul, he] at ht
  unfold cotangentMap
  rw [hp, mul_assoc (A * L * A⁻¹), pinv, mul_one]
  ext i j
  by_cases h : j < i
  · exact (show projStrictLower (A * L * A⁻¹) i j = (A * L * A⁻¹) i j by
      simp [projStrictLower,h]).trans (sub_eq_zero.mp (ht h)).symm
  · simp [projStrictLower,h,hz i j (le_of_not_gt h)]

noncomputable def exps (k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (2*k)

lemma image_mono (k : ℕ) (a : R) :
    sl2Comorphism R (monomial k a) = MvPolynomial.monomial (exps k) (a * (-1)^k) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
  rw [sl2Comorphism, coe_eval₂RingHom, eval₂_C, eval₂_X, exps,
    MvPolynomial.monomial_add_single, ← MvPolynomial.C_mul_X_pow_eq_monomial,
    map_mul, map_pow, map_neg, map_one, mul_pow, neg_pow, pow_mul]
  ring

lemma cf (p : R[X]) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d (sl2Comorphism R p) =
      if d 1 = 2 * d 0 then p.coeff (d 0) * (-1)^d 0 else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, hp, hq, coeff_add]
    split <;> simp [add_mul]
  | monomial k a =>
    rw [image_mono, MvPolynomial.coeff_monomial, coeff_monomial]
    have he : exps k = d ↔ k = d 0 ∧ d 1 = 2 * d 0 := by
      constructor
      · rintro rfl
        simp [exps]
      · rintro ⟨rfl,h⟩
        ext i
        fin_cases i <;> simp [exps,h]
    simp only [he]
    split_ifs <;> simp_all

lemma inj : Function.Injective (sl2Comorphism R) := by
  intro p q h
  ext k
  have he := congrArg (MvPolynomial.coeff (exps k)) h
  rw [cf, cf] at he
  simp [exps] at he
  exact ((isUnit_one.neg : IsUnit (-1 : R)).pow k).mul_right_cancel he

lemma rng (P : MvPolynomial (Fin 2) R) :
    P ∈ Set.range (sl2Comorphism R) ↔
      ∀ d : Fin 2 →₀ ℕ, MvPolynomial.coeff d P ≠ 0 → d 1 = 2 * d 0 := by
  constructor
  · rintro ⟨p,rfl⟩ d hd
    by_contra hn
    exact hd (by rw [cf, if_neg hn])
  intro h
  refine ⟨∑ d ∈ P.support, monomial (d 0) (MvPolynomial.coeff d P * (-1)^d 0), ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ (MvPolynomial.as_sum P).symm
  apply Finset.sum_congr rfl
  intro d hd
  have he : exps (d 0) = d := by
    have hh := h d (MvPolynomial.mem_support_iff.mp hd)
    ext i
    fin_cases i <;> simp [exps,hh]
  rw [image_mono, he, mul_assoc, ← mul_pow]
  simp

end OMA.Aux_mo_103533
open OMA.Aux_mo_103533

theorem OMA.solution : type_of% @OMA.S_mo_103533.main := by
  have unitL (n : ℕ) (R : Type) [CommRing R] : IsUnitLower (pascalLower n R) := by
    constructor
    · intro i
      simp [pascalLower]
    · intro i j h
      simp [pascalLower, not_le.mpr h]
  refine ⟨?_, fun _ _ _ Z => section_exists Z, ?_, ?_, ?_, fun _ _ => ⟨inj, rng⟩, ?_, ?_⟩
  · intro n R _
    exact ⟨unitL n R, fun _ _ h => b1 h, fun _ _ h => b2 h, pinv, mul_eq_one_comm.mp pinv, bru⟩
  · intro n R _ α f g h Z hz
    obtain ⟨X,hx,rfl⟩ := section_exists Z hz
    exact h _ _ X (unitL n R) pinv (mul_eq_one_comm.mp pinv) hx
  · intro n R _ d e hd u v X D E
    have he : E * D = 1 := by
      ext i j
      by_cases h : i = j
      · subst j
        simp [E,D,mul_comm,hd]
      · simp [E,D,h]
    have hc (A B : Matrix (Fin n) (Fin n) R) :
        D * A * E * (D * B * E) = D * (A * B) * E := by
      rw [← mul_assoc, ← mul_assoc, mul_assoc (D*A), he, mul_one, mul_assoc D A]
    have ht : cotangentMap (D*u*E) (D*v*E) (D*X*E) = D * cotangentMap u v X * E := by
      unfold cotangentMap
      rw [hc, hc]
      ext i j
      by_cases h : j < i <;> simp [projStrictLower,D,E,h]
    refine ⟨ht, ?_⟩
    intro i j _
    rw [ht]
    simp [D,E]
    ring
  · intro R _ x y
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2U]
    · simp [cotangentMap, projStrictLower, Matrix.mul_apply, Fin.sum_univ_two, sl2U, sl2X]
      ring
  · intro R _ _
    constructor
    · intro h
      have hh := (rng _).mp h (Finsupp.single 0 1) (by simp [MvPolynomial.coeff_X])
      simp at hh
    · intro h
      have hh := (rng _).mp h (Finsupp.single 1 1) (by simp [MvPolynomial.coeff_X])
      simp at hh
  · intro R _ a b c x y w
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, sl3U, sl3UInv]
      ring
    all_goals
      simp [cotangentMap, projStrictLower, Matrix.mul_apply, Fin.sum_univ_three,
        sl3U, sl3UInv, sl3X]
      ring
