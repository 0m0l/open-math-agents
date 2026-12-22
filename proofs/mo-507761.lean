import OMAStatements.S_mo_507761
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

/-!
# Proof of `mo-507761`: Explicit Quotient-Stack Description of `Map([𝔸¹/μ₂], [Mat₂/GL₂])`

Complete proof of all four parts:
1. Direct `2 × 2` matrix diagonalization of involutions `J² = I₂` over any field `k` with
   `2 ≠ 0` into the three pairwise non-conjugate representatives `I₂`, `-I₂`, `diag(1, -1)`.
2. Ring-homomorphism functoriality of `invMatrix` and `constMat` establishing the quotient-stack
   action `(𝒢_J, ℳ_J)` and its equivariance under `GL₂(k)`-conjugation.
3. Even/odd polynomial decomposition `k[u] = k[u²] ⊕ u · k[u²]` over `char(k) ≠ 2`, yielding the
   exact polynomial parameterizations of `(ℳ_{I₂}, 𝒢_{I₂})`, `(ℳ_{-I₂}, 𝒢_{-I₂})`, and
   `(ℳ_mix, 𝒢_mix)`.
4. Evaluation at `u = 0` showing `evalZero (invMatrix A) = evalZero A`, whence every
   `μ₂`-cocycle induces an involution `c(0) ∈ Stab_{GL₂}(M(0))` whose stabilizer map is
   injective iff `c(0) ≠ I₂`, invariant under polynomial gauge transformations.
-/

namespace OMA.P_mo_507761

open OMA.S_mo_507761 Polynomial

private lemma neg_one_ne_one {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) : (-1 : k) ≠ 1 := by
  intro h
  apply h2
  calc (2 : k) = 1 - (-1) := by ring
    _ = 1 - 1 := by rw [h]
    _ = 0 := by ring

private lemma diagMix_ne_one {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    diagMix k ≠ (1 : Matrix (Fin 2) (Fin 2) k) := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp [diagMix] at h11
  exact neg_one_ne_one h2 h11

private lemma neg_one_mat_ne_one {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (-1 : Matrix (Fin 2) (Fin 2) k) ≠ (1 : Matrix (Fin 2) (Fin 2) k) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00
  exact neg_one_ne_one h2 h00

private lemma neg_one_mat_ne_diagMix {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) :
    (-1 : Matrix (Fin 2) (Fin 2) k) ≠ diagMix k := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [diagMix] at h00
  exact neg_one_ne_one h2 h00

private lemma classify_involution {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (J : Matrix (Fin 2) (Fin 2) k) (hJ : J * J = 1) :
    ∃ P P' : Matrix (Fin 2) (Fin 2) k,
      P * P' = 1 ∧ P' * P = 1 ∧
      (P' * J * P = 1 ∨ P' * J * P = -1 ∨ P' * J * P = diagMix k) := by
  set a := J 0 0
  set b := J 0 1
  set c := J 1 0
  set d := J 1 1
  have h00 : a * a + b * c = 1 := by
    have h := congrFun (congrFun hJ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c] using h
  have h01 : b * (a + d) = 0 := by
    have h := congrFun (congrFun hJ 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
      at h
    calc b * (a + d) = a * b + b * d := by ring
      _ = 0 := h
  have h10 : c * (a + d) = 0 := by
    have h := congrFun (congrFun hJ 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      at h
    calc c * (a + d) = c * a + d * c := by ring
      _ = 0 := h
  have h11 : c * b + d * d = 1 := by
    have h := congrFun (congrFun hJ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, b, c, d] using h
  by_cases had : a + d ≠ 0
  · have hb : b = 0 := (mul_eq_zero.mp h01).resolve_right had
    have hc : c = 0 := (mul_eq_zero.mp h10).resolve_right had
    have ha2 : (a - 1) * (a + 1) = 0 := by
      calc (a - 1) * (a + 1) = a * a + b * c - 1 := by rw [hb, hc]; ring
        _ = 0 := by rw [h00]; ring
    have hd2 : (d - 1) * (d + 1) = 0 := by
      calc (d - 1) * (d + 1) = c * b + d * d - 1 := by rw [hb, hc]; ring
        _ = 0 := by rw [h11]; ring
    refine ⟨1, 1, by simp, by simp, ?_⟩
    rcases mul_eq_zero.mp ha2 with ha1 | ha_1 <;> rcases mul_eq_zero.mp hd2 with hd1 | hd_1
    · have ha : a = 1 := sub_eq_zero.mp ha1
      have hd : d = 1 := sub_eq_zero.mp hd1
      left
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hb, hc, hd]
    · exfalso; apply had
      have ha : a = 1 := sub_eq_zero.mp ha1
      have hd : d = -1 := eq_neg_of_add_eq_zero_left hd_1
      rw [ha, hd]; ring
    · exfalso; apply had
      have ha : a = -1 := eq_neg_of_add_eq_zero_left ha_1
      have hd : d = 1 := sub_eq_zero.mp hd1
      rw [ha, hd]; ring
    · have ha : a = -1 := eq_neg_of_add_eq_zero_left ha_1
      have hd : d = -1 := eq_neg_of_add_eq_zero_left hd_1
      right; left
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hb, hc, hd]
  · push Not at had
    have hd : d = -a := eq_neg_of_add_eq_zero_right had
    by_cases hb : b ≠ 0
    · have h2b : (-2 : k) * b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hb
      set t : k := (-2 * b)⁻¹
      have ht : (-2 * b) * t = 1 := mul_inv_cancel₀ h2b
      set P : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![b, b], ![1 - a, -(1 + a)]]
      set P' : Matrix (Fin 2) (Fin 2) k :=
        Matrix.of ![![-(1 + a) * t, -b * t], ![-(1 - a) * t, b * t]]
      have hbc : b * c = 1 - a * a := by
        calc b * c = (a * a + b * c) - a * a := by ring
          _ = 1 - a * a := by rw [h00]
      refine ⟨P, P', ?_, ?_, Or.inr (Or.inr ?_)⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, P', Matrix.mul_apply, Fin.sum_univ_two]
        · calc _ = (-2 * b) * t := by ring
            _ = 1 := ht
        · ring
        · calc _ = (-2 * b) * t := by ring
            _ = 1 := ht
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, P', Matrix.mul_apply, Fin.sum_univ_two]
        · calc _ = (-2 * b) * t := by ring
            _ = 1 := ht
        · ring
        · ring
        · calc _ = (-2 * b) * t := by ring
            _ = 1 := ht
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, P', diagMix, Matrix.mul_apply, Fin.sum_univ_two]
        · rw [show J 1 1 = -a from hd]
          calc _ = (-(1 + a) * a * b - b * (b * c) - (1 + a) * b * (1 - a) +
                  b * a * (1 - a)) * t := by ring
            _ = (-(1 + a) * a * b - b * (1 - a * a) - (1 + a) * b * (1 - a) +
                  b * a * (1 - a)) * t := by rw [hbc]
            _ = (-2 * b) * t := by ring
            _ = 1 := ht
        · rw [show J 1 1 = -a from hd]
          calc _ = (-(1 + a) * a * b - b * (b * c) + (1 + a) * b * (1 + a) -
                  b * a * (1 + a)) * t := by ring
            _ = (-(1 + a) * a * b - b * (1 - a * a) + (1 + a) * b * (1 + a) -
                  b * a * (1 + a)) * t := by rw [hbc]
            _ = 0 := by ring
        · rw [show J 1 1 = -a from hd]
          calc _ = (-(1 - a) * a * b + b * (b * c) - (1 - a) * b * (1 - a) -
                  b * a * (1 - a)) * t := by ring
            _ = (-(1 - a) * a * b + b * (1 - a * a) - (1 - a) * b * (1 - a) -
                  b * a * (1 - a)) * t := by rw [hbc]
            _ = 0 := by ring
        · rw [show J 1 1 = -a from hd]
          calc _ = (-(1 - a) * a * b + b * (b * c) + (1 - a) * b * (1 + a) +
                  b * a * (1 + a)) * t := by ring
            _ = (-(1 - a) * a * b + b * (1 - a * a) + (1 - a) * b * (1 + a) +
                  b * a * (1 + a)) * t := by rw [hbc]
            _ = -((-2 * b) * t) := by ring
            _ = -1 := by rw [ht]
    · push Not at hb
      have ha2 : (a - 1) * (a + 1) = 0 := by
        calc (a - 1) * (a + 1) = a * a + b * c - 1 := by rw [hb]; ring
          _ = 0 := by rw [h00]; ring
      set s : k := (2 : k)⁻¹
      have hs : 2 * s = 1 := mul_inv_cancel₀ h2
      rcases mul_eq_zero.mp ha2 with ha1 | ha_1
      · have ha : a = 1 := sub_eq_zero.mp ha1
        have hd1 : J 1 1 = -1 := hd.trans (by rw [ha])
        set P : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![2, 0], ![c, 1]]
        set P' : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![s, 0], ![-c * s, 1]]
        refine ⟨P, P', ?_, ?_, Or.inr (Or.inr ?_)⟩
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [P, P', Matrix.mul_apply, Fin.sum_univ_two]
          exact hs
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [P, P', Matrix.mul_apply, Fin.sum_univ_two]
          · calc _ = 2 * s := by ring
              _ = 1 := hs
          · calc _ = -c * (2 * s) + c := by ring
              _ = -c * 1 + c := by rw [hs]
              _ = 0 := by ring
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [P, P', diagMix, Matrix.mul_apply, Fin.sum_univ_two]
          · rw [show J 0 0 = 1 from ha, show J 0 1 = 0 from hb]
            calc _ = 2 * s := by ring
              _ = 1 := hs
          · right; exact hb
          · rw [show J 0 0 = 1 from ha, show J 0 1 = 0 from hb, hd1]
            calc _ = c - c * (2 * s) := by ring
              _ = c - c * 1 := by rw [hs]
              _ = 0 := by ring
          · rw [show J 0 1 = 0 from hb, hd1]; ring
      · have ha : a = -1 := eq_neg_of_add_eq_zero_left ha_1
        have hd1 : J 1 1 = 1 := by rw [show J 1 1 = -a from hd, ha]; ring
        set P : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![0, 2], ![1, -c]]
        set P' : Matrix (Fin 2) (Fin 2) k := Matrix.of ![![c * s, 1], ![s, 0]]
        refine ⟨P, P', ?_, ?_, Or.inr (Or.inr ?_)⟩
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [P, P', Matrix.mul_apply, Fin.sum_univ_two]
          exact hs
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [P, P', Matrix.mul_apply, Fin.sum_univ_two]
          · calc _ = c * (2 * s) - c := by ring
              _ = c * 1 - c := by rw [hs]
              _ = 0 := by ring
          · calc _ = 2 * s := by ring
              _ = 1 := hs
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [P, P', diagMix, Matrix.mul_apply, Fin.sum_univ_two]
          · rw [show J 0 1 = 0 from hb, hd1]; ring
          · rw [show J 0 0 = -1 from ha, show J 0 1 = 0 from hb, hd1]
            calc _ = c - c * (2 * s) := by ring
              _ = c - c * 1 := by rw [hs]
              _ = 0 := by ring
          · right; exact hb
          · rw [show J 0 0 = -1 from ha, show J 0 1 = 0 from hb]
            calc _ = -(2 * s) := by ring
              _ = -1 := by rw [hs]

/-! ### Ring-homomorphism properties of `negSubst`, `sqSubst`, `invMatrix`, `constMat`, `evalZero` -/

private lemma negSubst_zero {R : Type*} [CommRing R] : negSubst (0 : Polynomial R) = 0 := by
  simp [negSubst]

private lemma negSubst_one {R : Type*} [CommRing R] : negSubst (1 : Polynomial R) = 1 := by
  simp [negSubst]

private lemma negSubst_C {R : Type*} [CommRing R] (a : R) :
    negSubst (C a) = C a := by
  simp [negSubst]

private lemma negSubst_X {R : Type*} [CommRing R] :
    negSubst (X : Polynomial R) = -X := by
  simp [negSubst]

private lemma negSubst_add {R : Type*} [CommRing R] (p q : Polynomial R) :
    negSubst (p + q) = negSubst p + negSubst q := by
  simp [negSubst, eval₂_add]

private lemma negSubst_mul {R : Type*} [CommRing R] (p q : Polynomial R) :
    negSubst (p * q) = negSubst p * negSubst q := by
  simp [negSubst, eval₂_mul]

private lemma invMatrix_one {R : Type*} [CommRing R] :
    invMatrix (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [invMatrix, negSubst_one, negSubst_zero]

private lemma invMatrix_mul {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) (Polynomial R)) :
    invMatrix (A * B) = invMatrix A * invMatrix B := by
  apply Matrix.ext; intro i j
  simp [invMatrix, Matrix.mul_apply, Fin.sum_univ_two, negSubst_add, negSubst_mul]

private lemma invMatrix_constMat {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    invMatrix (constMat A) = constMat A := by
  apply Matrix.ext; intro i j
  simp [invMatrix, constMat, negSubst_C]

private lemma constMat_one {R : Type*} [CommRing R] :
    constMat (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [constMat]

private lemma constMat_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    constMat (A * B) = constMat A * constMat B := by
  apply Matrix.ext; intro i j
  simp [constMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma evalZero_one {R : Type*} [CommRing R] :
    evalZero (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)) = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [evalZero]

private lemma evalZero_mul {R : Type*} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) (Polynomial R)) :
    evalZero (A * B) = evalZero A * evalZero B := by
  apply Matrix.ext; intro i j
  simp [evalZero, Matrix.mul_apply, Fin.sum_univ_two]

private lemma eval_zero_negSubst {R : Type*} [CommRing R] (p : Polynomial R) :
    (negSubst p).eval 0 = p.eval 0 := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    rw [negSubst_add, eval_add, eval_add, hp, hq]
  · intro n a
    simp only [negSubst, eval₂_monomial, eval_mul, eval_C, eval_pow, eval_neg, eval_X,
      eval_monomial]
    simp

private lemma evalZero_invMatrix {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) (Polynomial R)) :
    evalZero (invMatrix A) = evalZero A := by
  apply Matrix.ext; intro i j
  simp [evalZero, invMatrix, eval_zero_negSubst]

/-! ### Even/odd polynomial characterization for Part 3 -/

private lemma coeff_negSubst {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (negSubst p).coeff n = (-1 : R) ^ n * p.coeff n := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro p q hp hq
    rw [negSubst_add, coeff_add, coeff_add, hp, hq]
    ring
  · intro m a
    have hpow : (-X : Polynomial R) ^ m = C ((-1 : R) ^ m) * X ^ m := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
    simp only [negSubst, eval₂_monomial, hpow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases h : m = n
    · subst h; simp [mul_comm]
    · have h' : n ≠ m := Ne.symm h
      simp [h, h']

private lemma sqSubst_add {R : Type*} [CommRing R] (p q : Polynomial R) :
    sqSubst (p + q) = sqSubst p + sqSubst q := by
  simp [sqSubst, eval₂_add]

private lemma sqSubst_monomial {R : Type*} [CommRing R] (m : ℕ) (a : R) :
    sqSubst (monomial m a) = monomial (2 * m) a := by
  simp only [sqSubst, eval₂_monomial, ← pow_mul, C_mul_X_pow_eq_monomial]

private lemma coeff_sqSubst_even {R : Type*} [CommRing R] (q : Polynomial R) (n : ℕ) :
    (sqSubst q).coeff (2 * n) = q.coeff n := by
  refine Polynomial.induction_on' q ?_ ?_
  · intro p1 p2 h1 h2
    rw [sqSubst_add, coeff_add, coeff_add, h1, h2]
  · intro m a
    rw [sqSubst_monomial, coeff_monomial, coeff_monomial]
    have hiff : 2 * m = 2 * n ↔ m = n := by omega
    simp [hiff]

private lemma coeff_sqSubst_odd {R : Type*} [CommRing R] (q : Polynomial R) (n : ℕ) :
    (sqSubst q).coeff (2 * n + 1) = 0 := by
  refine Polynomial.induction_on' q ?_ ?_
  · intro p1 p2 h1 h2
    rw [sqSubst_add, coeff_add, h1, h2, add_zero]
  · intro m a
    rw [sqSubst_monomial, coeff_monomial]
    have hne : 2 * m ≠ 2 * n + 1 := by omega
    simp [hne]

private lemma negSubst_sqSubst {R : Type*} [CommRing R] (q : Polynomial R) :
    negSubst (sqSubst q) = sqSubst q := by
  ext n
  rw [coeff_negSubst]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp [pow_mul]
  · rw [coeff_sqSubst_odd, mul_zero]

private lemma even_poly_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (p : Polynomial k) :
    negSubst p = p ↔ ∃ q : Polynomial k, p = sqSubst q := by
  constructor
  · intro hp
    refine ⟨∑ m ∈ p.support.image (· / 2), monomial m (p.coeff (2 * m)), ?_⟩
    ext n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [coeff_sqSubst_even, finsetSum_coeff]
      simp only [coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · apply notMem_support_iff.mp
        intro hmem
        apply hm
        refine Finset.mem_image.mpr ⟨2 * m, hmem, ?_⟩
        omega
    · rw [coeff_sqSubst_odd]
      have hcoeff := congrArg (fun f => f.coeff (2 * m + 1)) hp
      rw [coeff_negSubst] at hcoeff
      have hodd : (-1 : k) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hodd, neg_one_mul] at hcoeff
      have h2c : (2 : k) * p.coeff (2 * m + 1) = 0 := by
        calc (2 : k) * p.coeff (2 * m + 1)
            = p.coeff (2 * m + 1) - (-p.coeff (2 * m + 1)) := by ring
          _ = p.coeff (2 * m + 1) - p.coeff (2 * m + 1) := by rw [hcoeff]
          _ = 0 := by ring
      exact (mul_eq_zero.mp h2c).resolve_left h2
  · rintro ⟨q, rfl⟩
    exact negSubst_sqSubst q

private lemma odd_poly_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) (p : Polynomial k) :
    negSubst p = -p ↔ ∃ q : Polynomial k, p = X * sqSubst q := by
  constructor
  · intro hp
    refine ⟨∑ m ∈ p.support.image (· / 2), monomial m (p.coeff (2 * m + 1)), ?_⟩
    ext n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · cases m with
      | zero =>
        simp only [Nat.mul_zero, coeff_X_mul_zero]
        have hcoeff := congrArg (fun f => f.coeff 0) hp
        rw [coeff_negSubst, coeff_neg] at hcoeff
        simp only [pow_zero, one_mul] at hcoeff
        have h2c : (2 : k) * p.coeff 0 = 0 := by
          calc (2 : k) * p.coeff 0 = p.coeff 0 - (-p.coeff 0) := by ring
            _ = p.coeff 0 - p.coeff 0 := by rw [← hcoeff]
            _ = 0 := by ring
        exact (mul_eq_zero.mp h2c).resolve_left h2
      | succ m =>
        have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hstep, coeff_X_mul, coeff_sqSubst_odd]
        have hcoeff := congrArg (fun f => f.coeff (2 * (m + 1))) hp
        rw [coeff_negSubst, coeff_neg] at hcoeff
        have heven : (-1 : k) ^ (2 * (m + 1)) = 1 := by simp [pow_mul]
        rw [heven, one_mul] at hcoeff
        have h2c : (2 : k) * p.coeff (2 * (m + 1)) = 0 := by
          calc (2 : k) * p.coeff (2 * (m + 1))
              = p.coeff (2 * (m + 1)) - (-p.coeff (2 * (m + 1))) := by ring
            _ = p.coeff (2 * (m + 1)) - p.coeff (2 * (m + 1)) := by rw [← hcoeff]
            _ = 0 := by ring
        rw [← hstep]
        exact (mul_eq_zero.mp h2c).resolve_left h2
    · rw [coeff_X_mul, coeff_sqSubst_even, finsetSum_coeff]
      simp only [coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · apply notMem_support_iff.mp
        intro hmem
        apply hm
        refine Finset.mem_image.mpr ⟨2 * m + 1, hmem, ?_⟩
        omega
  · rintro ⟨q, rfl⟩
    rw [negSubst_mul, negSubst_X, negSubst_sqSubst, neg_mul]

end OMA.P_mo_507761

theorem OMA.solution : type_of% @OMA.S_mo_507761.main := by
  open OMA.S_mo_507761 OMA.P_mo_507761 Polynomial in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ h2
    refine ⟨classify_involution h2, ?_⟩
    intro P P' _ hPP'
    have h1 : P' * (1 : Matrix (Fin 2) (Fin 2) k) * P = 1 := by
      rw [Matrix.mul_one, hPP']
    have hneg1 : P' * (-1 : Matrix (Fin 2) (Fin 2) k) * P = -1 := by
      rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hPP']
    rw [h1, hneg1]
    exact ⟨(neg_one_mat_ne_one h2).symm, (diagMix_ne_one h2).symm, neg_one_mat_ne_diagMix h2⟩
  · intro R _ J hJ
    have hJJ : constMat J * constMat J = 1 := by
      rw [← constMat_mul, hJ, constMat_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [IsEquivGauge, invMatrix_one, Matrix.mul_one, hJJ]
    · intro g1 g2 hg1 hg2
      simp only [IsEquivGauge] at hg1 hg2 ⊢
      rw [invMatrix_mul, hg1, hg2]
      calc constMat J * g1 * constMat J * (constMat J * g2 * constMat J)
          = constMat J * g1 * (constMat J * constMat J) * g2 * constMat J := by
              simp only [Matrix.mul_assoc]
        _ = constMat J * (g1 * g2) * constMat J := by
              rw [hJJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    · intro g M hg hM
      simp only [IsEquivGauge, IsEquivMap] at hg hM ⊢
      rw [invMatrix_mul, hg, hM]
      calc constMat J * g * constMat J * (constMat J * M)
          = constMat J * g * (constMat J * constMat J) * M := by
              simp only [Matrix.mul_assoc]
        _ = constMat J * (g * M) := by
              rw [hJJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    · intro P P' hPP' _
      have hcPP' : constMat P * constMat P' = 1 := by rw [← constMat_mul, hPP', constMat_one]
      refine ⟨?_, ?_⟩
      · intro g hg
        simp only [IsEquivGauge] at hg ⊢
        rw [invMatrix_mul, invMatrix_mul, invMatrix_constMat, invMatrix_constMat, hg,
          constMat_mul, constMat_mul]
        calc constMat P' * (constMat J * g * constMat J) * constMat P
            = constMat P' * constMat J * (1 * g) * (1 * constMat J) * constMat P := by
                simp only [Matrix.one_mul, Matrix.mul_assoc]
          _ = constMat P' * constMat J * (constMat P * constMat P' * g) *
                (constMat P * constMat P' * constMat J) * constMat P := by rw [hcPP']
          _ = constMat P' * constMat J * constMat P * (constMat P' * g * constMat P) *
                (constMat P' * constMat J * constMat P) := by simp only [Matrix.mul_assoc]
      · intro M hM
        simp only [IsEquivMap] at hM ⊢
        rw [invMatrix_mul, invMatrix_constMat, hM, constMat_mul, constMat_mul]
        calc constMat P' * (constMat J * M)
            = constMat P' * constMat J * (1 * M) := by simp only [Matrix.one_mul, Matrix.mul_assoc]
          _ = constMat P' * constMat J * (constMat P * constMat P' * M) := by rw [hcPP']
          _ = constMat P' * constMat J * constMat P * (constMat P' * M) := by
                simp only [Matrix.mul_assoc]
  · intro k _ h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M
      constructor
      · intro hM
        have hent : ∀ i j, ∃ q, M i j = sqSubst q := fun i j => by
          apply (even_poly_iff h2 (M i j)).mp
          have hij := congrFun (congrFun hM i) j
          simpa [IsEquivMap, invMatrix, constMat_one] using hij
        choose N hN using hent
        exact ⟨N, Matrix.ext fun i j => hN i j⟩
      · rintro ⟨N, rfl⟩
        simp only [IsEquivMap, constMat_one, Matrix.one_mul]
        apply Matrix.ext; intro i j
        simp [invMatrix, negSubst_sqSubst]
    · intro g
      constructor
      · intro hg
        have hent : ∀ i j, ∃ q, g i j = sqSubst q := fun i j => by
          apply (even_poly_iff h2 (g i j)).mp
          have hij := congrFun (congrFun hg i) j
          simpa [IsEquivGauge, invMatrix, constMat_one] using hij
        choose h hh using hent
        exact ⟨h, Matrix.ext fun i j => hh i j⟩
      · rintro ⟨h, rfl⟩
        simp only [IsEquivGauge, constMat_one, Matrix.one_mul, Matrix.mul_one]
        apply Matrix.ext; intro i j
        simp [invMatrix, negSubst_sqSubst]
    · intro M
      have hneg1 : constMat (-1 : Matrix (Fin 2) (Fin 2) k) = -1 := by
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [constMat]
      constructor
      · intro hM
        have hent : ∀ i j, ∃ q, M i j = X * sqSubst q := fun i j => by
          apply (odd_poly_iff h2 (M i j)).mp
          have hij := congrFun (congrFun hM i) j
          simpa [IsEquivMap, invMatrix, hneg1] using hij
        choose N hN using hent
        exact ⟨N, Matrix.ext fun i j => hN i j⟩
      · rintro ⟨N, rfl⟩
        simp only [IsEquivMap, hneg1, Matrix.neg_mul, Matrix.one_mul]
        apply Matrix.ext; intro i j
        simp [invMatrix, negSubst_mul, negSubst_X, negSubst_sqSubst]
    · intro g
      have hneg1 : constMat (-1 : Matrix (Fin 2) (Fin 2) k) = -1 := by
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [constMat]
      constructor
      · intro hg
        have hent : ∀ i j, ∃ q, g i j = sqSubst q := fun i j => by
          apply (even_poly_iff h2 (g i j)).mp
          have hij := congrFun (congrFun hg i) j
          simpa [IsEquivGauge, invMatrix, hneg1] using hij
        choose h hh using hent
        exact ⟨h, Matrix.ext fun i j => hh i j⟩
      · rintro ⟨h, rfl⟩
        simp only [IsEquivGauge, hneg1, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
          Matrix.mul_one, neg_neg]
        apply Matrix.ext; intro i j
        simp [invMatrix, negSubst_sqSubst]
    · intro M
      constructor
      · intro hM
        have hrow0 : ∀ j, ∃ q, M 0 j = sqSubst q := fun j => by
          apply (even_poly_iff h2 (M 0 j)).mp
          have hj := congrFun (congrFun hM 0) j
          simpa [IsEquivMap, invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two]
            using hj
        have hrow1 : ∀ j, ∃ q, M 1 j = X * sqSubst q := fun j => by
          apply (odd_poly_iff h2 (M 1 j)).mp
          have hj := congrFun (congrFun hM 1) j
          simpa [IsEquivMap, invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two]
            using hj
        choose n0 hn0 using hrow0
        choose n1 hn1 using hrow1
        refine ⟨Matrix.of ![n0, n1], ?_, ?_⟩
        · intro j; exact hn0 j
        · intro j; exact hn1 j
      · rintro ⟨N, h0, h1⟩
        simp only [IsEquivMap]
        apply Matrix.ext; intro i j
        fin_cases i
        · simp [invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two, h0,
            negSubst_sqSubst]
        · simp [invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two, h1,
            negSubst_mul, negSubst_X, negSubst_sqSubst]
    · intro g
      constructor
      · intro hg
        have h00 : ∃ q, g 0 0 = sqSubst q := by
          apply (even_poly_iff h2 (g 0 0)).mp
          have h := congrFun (congrFun hg 0) 0
          simpa [IsEquivGauge, invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two]
            using h
        have h11 : ∃ q, g 1 1 = sqSubst q := by
          apply (even_poly_iff h2 (g 1 1)).mp
          have h := congrFun (congrFun hg 1) 1
          simpa [IsEquivGauge, invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two]
            using h
        have h01 : ∃ q, g 0 1 = X * sqSubst q := by
          apply (odd_poly_iff h2 (g 0 1)).mp
          have h := congrFun (congrFun hg 0) 1
          simpa [IsEquivGauge, invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two]
            using h
        have h10 : ∃ q, g 1 0 = X * sqSubst q := by
          apply (odd_poly_iff h2 (g 1 0)).mp
          have h := congrFun (congrFun hg 1) 0
          simpa [IsEquivGauge, invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two]
            using h
        rcases h00 with ⟨a00, ha00⟩
        rcases h11 with ⟨a11, ha11⟩
        rcases h01 with ⟨a01, ha01⟩
        rcases h10 with ⟨a10, ha10⟩
        exact ⟨Matrix.of ![![a00, a01], ![a10, a11]], ha00, ha11, ha01, ha10⟩
      · rintro ⟨h, h00, h11, h01, h10⟩
        simp only [IsEquivGauge]
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;>
          simp [invMatrix, constMat, diagMix, Matrix.mul_apply, Fin.sum_univ_two,
            h00, h11, h01, h10, negSubst_sqSubst, negSubst_mul, negSubst_X]
  · intro k _ h2
    refine ⟨?_, diagMix_ne_one h2, neg_one_mat_ne_one h2⟩
    intro c M hc hM
    have hc0 : evalZero c * evalZero c = 1 := by
      have h := congrArg evalZero hc
      rwa [evalZero_mul, evalZero_invMatrix, evalZero_one] at h
    have hM0 : evalZero c * evalZero M = evalZero M := by
      have h := congrArg evalZero hM
      rw [evalZero_invMatrix, evalZero_mul] at h
      exact h.symm
    refine ⟨hc0, hM0, ?_, ?_⟩
    · constructor
      · intro hinj heq
        have htf : true = false := hinj (by simpa using heq)
        cases htf
      · intro hne b1 b2 h
        cases b1 <;> cases b2
        · rfl
        · exfalso; exact hne (by simpa using h.symm)
        · exfalso; exact hne (by simpa using h)
        · rfl
    · intro g g' hgg' hg'g
      have heval : evalZero (invMatrix g * c * g') = evalZero g * evalZero c * evalZero g' := by
        rw [evalZero_mul, evalZero_mul, evalZero_invMatrix]
      have h0gg' : evalZero g * evalZero g' = 1 := by
        have h := congrArg evalZero hgg'
        rwa [evalZero_mul, evalZero_one] at h
      have h0g'g : evalZero g' * evalZero g = 1 := by
        have h := congrArg evalZero hg'g
        rwa [evalZero_mul, evalZero_one] at h
      refine ⟨heval, ?_⟩
      rw [heval]
      constructor
      · intro hne heq
        apply hne
        rw [heq, Matrix.mul_one, h0gg']
      · intro hne heq
        apply hne
        calc evalZero c
            = 1 * evalZero c * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = (evalZero g' * evalZero g) * evalZero c * (evalZero g' * evalZero g) := by
                rw [h0g'g]
          _ = evalZero g' * (evalZero g * evalZero c * evalZero g') * evalZero g := by
                simp only [Matrix.mul_assoc]
          _ = evalZero g' * 1 * evalZero g := by rw [heq]
          _ = 1 := by rw [Matrix.mul_one, h0g'g]
