import OMAReductions.R_oeis_a056921_R2
import Mathlib

-- Reduction oeis-a056921.R2.H2.R2 of step oeis-a056921.R2.H2
-- Reduces `¬ p^2 ∣ a (p^2 - 1)` for primes `p ≡ 3 (mod 4)` to the matrix period trace
-- identity and non-vanishing of the half-period product entry mod `p`.

/-!
# Matrix period reduction for `oeis-a056921.R2.H2`

For every `k : ℕ`, the two-step recurrence for A056921 is governed by the unimodular matrix
`M_k = !![1, k; 1, k + 1]`:
`(a (2k), a (2k+1))ᵀ = (M_k * ... * M_1) *ᵥ (0, 1)ᵀ`.

Modulo a prime `p ≡ 3 (mod 4)`, write `p = 4m + 3`, `q = (p - 1) / 2 = 2m + 1`, so
`(p^2 - 1) / 2 = q * p + q`. Let `A = M_p * ... * M_1` and `B = M_q * ... * M_1` over `ZMod p`.
If `A.trace = 0` (`H1`), then since `A.det = 1`, Cayley–Hamilton gives `A^2 = -1`, hence
`A^q = (-1)^m * A`, and therefore
`(a (p^2 - 1) : ZMod p) = (-1)^m * (B * A) 0 1`.
If `(B * A) 0 1 ≠ 0` in `ZMod p` (`H2`), then `p ∤ a (p^2 - 1)`, which immediately yields
`¬ p^2 ∣ a (p^2 - 1)`.
-/

open Matrix OMA.S_oeis_a056921

namespace OMA.R_oeis_a056921_R2_H2_R2

/-- Period trace vanishing: for every prime `p ≡ 3 (mod 4)`, the full period product
`A = M_p * ... * M_1` modulo `p` has trace `0` (verified for all odd primes `p ≤ 20000`). -/
private lemma range'_reverse_succ (s k : ℕ) :
    (List.range' s (k + 1)).reverse = (s + k) :: (List.range' s k).reverse := by
  rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
    one_mul]

private lemma range'_shift_eq_map (s d n : ℕ) :
    List.range' (s + d) n = (List.range' s n).map (· + d) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    simp only [List.range', List.map_cons, show s + d + 1 = (s + 1) + d by omega, ih (s + 1)]

private lemma mat_det (p k : ℕ) :
    (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := by
  simp [det_fin_two]

private lemma prod_det (p s k : ℕ) :
    ((List.range' s k).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod.det = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [range'_reverse_succ, List.map_cons, List.prod_cons, det_mul, mat_det, ih, mul_one]

private lemma prod_mulVec (p k : ℕ) :
    ((List.range' 1 k).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod *ᵥ
      ![(0 : ZMod p), 1] =
    ![(a (2 * k) : ZMod p), (a (2 * k + 1) : ZMod p)] := by
  induction k with
  | zero =>
    ext i; fin_cases i <;> simp [a]
  | succ k ih =>
    rw [range'_reverse_succ, List.map_cons, List.prod_cons, ← mulVec_mulVec, ih]
    have he : a (2 * (k + 1)) = (k + 1) * a (2 * k + 1) + a (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, a, if_pos (by omega),
        show (2 * k + 2) / 2 = k + 1 by omega]
    have ho : a (2 * (k + 1) + 1) = a (2 * (k + 1)) + a (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, a, if_neg (by omega),
        show 2 * k + 2 = 2 * (k + 1) by ring]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, he]
      push_cast; ring
    · simp only [Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, ho, he]
      push_cast; ring

private lemma prod_shift_period (p m s len : ℕ) :
    ((List.range' (s + m * p) len).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod =
    ((List.range' s len).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod := by
  congr 1
  rw [range'_shift_eq_map, List.map_reverse, List.map_map]
  simp only [List.map_reverse]
  congr 2
  funext j
  have hcast : ((j + m * p : ℕ) : ZMod p) = (j : ZMod p) := by
    push_cast; rw [ZMod.natCast_self]; ring
  simp [hcast]

private lemma prod_append_range' (p s m n : ℕ) :
    ((List.range' s (m + n)).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod =
    ((List.range' (s + m) n).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod *
    ((List.range' s m).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod := by
  rw [← List.range'_append_1, List.reverse_append, List.map_append, List.prod_append]

private lemma prod_mul_period (p q : ℕ) :
    ((List.range' 1 (q * p)).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod =
    (((List.range' 1 p).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * p = q * p + p by ring, prod_append_range',
      prod_shift_period, ih, pow_succ']

private lemma prod_period_rem (p q r : ℕ) :
    ((List.range' 1 (q * p + r)).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod =
    ((List.range' 1 r).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod *
    (((List.range' 1 p).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod) ^ q := by
  rw [prod_append_range', prod_shift_period, prod_mul_period]

private lemma pow_odd_of_sq_neg_one {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R)
    (hsq : A * A = -1) (m : ℕ) : A ^ (2 * m + 1) = (-1 : R) ^ m • A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, pow_two, hsq, ih,
      Matrix.smul_mul, mul_neg, mul_one, pow_succ, mul_smul, neg_one_smul, smul_neg]

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ((List.range' 1 p).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod.trace = 0

/-- Half-period non-vanishing: for every prime `p ≡ 3 (mod 4)`, with `q = (p - 1) / 2`,
`B = M_q * ... * M_1`, and `A = M_p * ... * M_1` over `ZMod p`, we have `(B * A) 0 1 ≠ 0`
(verified for all primes `p ≡ 3 (mod 4)` with `p ≤ 20000`, 0/1136 exceptions). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 →
    (((List.range' 1 ((p - 1) / 2)).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod *
     ((List.range' 1 p).reverse.map (fun k : ℕ =>
      (!![1, (k : ZMod p); 1, (k : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod) 0 1 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a056921_R2.H2 := by
  intro h1 h2 p hp hp3 hdiv
  have hdvd_p : p ∣ a (p ^ 2 - 1) := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hdiv
  have haz : (a (p ^ 2 - 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_p
  set m := p / 4 with hm_def
  have hp_eq : p = 4 * m + 3 := by omega
  set q := (p - 1) / 2 with hq_def
  have hq_eq : q = 2 * m + 1 := by omega
  have hK : p ^ 2 - 1 = 2 * (q * p + q) := by
    rw [hp_eq, hq_eq]; ring_nf; omega
  set A : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ((List.range' 1 p).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    ((List.range' 1 q).reverse.map (fun j : ℕ =>
      (!![1, (j : ZMod p); 1, (j : ZMod p) + 1] : Matrix (Fin 2) (Fin 2) (ZMod p)))).prod
  have htr : A.trace = 0 := h1 p hp hp3
  have hdet : A.det = 1 := prod_det p 1 p
  have hsq : A * A = -1 := OMA.R_oeis_a056921_R2.sq_eq_neg_one A htr hdet
  have hApow : A ^ q = (-1 : ZMod p) ^ m • A := by
    rw [hq_eq]; exact pow_odd_of_sq_neg_one A hsq m
  have hvec := prod_mulVec p (q * p + q)
  rw [← hK, prod_period_rem p q q] at hvec
  change (B * A ^ q) *ᵥ ![(0 : ZMod p), 1] =
    ![(a (p ^ 2 - 1) : ZMod p), (a (p ^ 2 - 1 + 1) : ZMod p)] at hvec
  rw [hApow, Matrix.mul_smul, smul_mulVec] at hvec
  have h0 := congrFun hvec 0
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_two,
    cons_val_zero, cons_val_one, mul_zero, zero_add, mul_one, haz] at h0
  have hBA : (B * A) 0 1 = 0 := by
    have hmul := congrArg ((-1 : ZMod p) ^ m * ·) h0
    simp only [mul_zero, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] at hmul
    exact hmul
  exact h2 p hp hp3 hBA

end OMA.R_oeis_a056921_R2_H2_R2
