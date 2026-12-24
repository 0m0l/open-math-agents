import OMAStatements.S_mo_50729
import Mathlib

-- Credit: @pankajarm
-- Proof: Weyl character theory for sp_{2n} via determinants of Chebyshev-type polynomials
-- S_k(x + 1/x) (symplectic Jacobi-Trudi / Laplace expansion arguments).

open Finset Matrix Polynomial

namespace X302C

noncomputable def Sp : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | (k+2) => X * Sp (k+1) - Sp k

lemma Sp_zero : Sp 0 = 1 := rfl
lemma Sp_one : Sp 1 = X := rfl
lemma Sp_add_two (k : ℕ) : Sp (k+2) = X * Sp (k+1) - Sp k := rfl

lemma Sp_monic_deg : ∀ k, (Sp k).Monic ∧ (Sp k).natDegree = k
  | 0 => by simp [Sp_zero]
  | 1 => by simp [Sp_one]
  | (k+2) => by
    obtain ⟨h1, h2⟩ := Sp_monic_deg (k+1)
    obtain ⟨h3, h4⟩ := Sp_monic_deg k
    have hm : (X * Sp (k+1)).Monic := monic_X.mul h1
    have hd : (X * Sp (k+1)).natDegree = k + 2 := by
      rw [natDegree_mul X_ne_zero h1.ne_zero, natDegree_X, h2]; ring
    have hlt : (Sp k).degree < (X * Sp (k+1)).degree := by
      rw [degree_eq_natDegree h3.ne_zero, degree_eq_natDegree hm.ne_zero, h4, hd]
      exact_mod_cast (by omega : k < k + 2)
    rw [Sp_add_two]
    refine ⟨hm.sub_of_left hlt, ?_⟩
    rw [natDegree_sub_eq_left_of_natDegree_lt, hd]
    rw [h4, hd]; omega

variable {R : Type*} [CommRing R]

/-- evaluation of `Sp` in a commutative ring -/
noncomputable def ev (k : ℕ) (a : R) : R := (Sp k).eval₂ (Int.castRingHom R) a

lemma ev_zero (a : R) : ev 0 a = 1 := by simp [ev, Sp_zero]
lemma ev_one (a : R) : ev 1 a = a := by simp [ev, Sp_one]
lemma ev_add_two (k : ℕ) (a : R) : ev (k+2) a = a * ev (k+1) a - ev k a := by
  simp [ev, Sp_add_two]

lemma prod_rev_swap {m : ℕ} (f : Fin m → Fin m → R) :
    ∏ i : Fin m, ∏ j ∈ univ.filter (fun j => i < j), f (Fin.rev j) (Fin.rev i)
      = ∏ a : Fin m, ∏ b ∈ univ.filter (fun b => a < b), f a b := by
  simp only [Finset.prod_filter]
  rw [← Equiv.prod_comp Fin.revPerm]
  simp_rw [← Equiv.prod_comp Fin.revPerm (fun j => if Fin.revPerm _ < j then _ else _)]
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.rev_lt_rev]
  rw [Finset.prod_comm]

lemma detS [Nontrivial R] (m : ℕ) (v : Fin m → R) :
    det (of fun a j : Fin m => ev (m - 1 - j) (v a))
      = ∏ a : Fin m, ∏ b ∈ univ.filter (fun b => a < b), (v a - v b) := by
  set p : Fin m → R[X] := fun j => (Sp j).map (Int.castRingHom R) with hp
  have hmon : ∀ j, (p j).Monic := fun j => (Sp_monic_deg j).1.map _
  have hdeg : ∀ j, (p j).natDegree = j := by
    intro j
    rw [hp]; simp only
    rw [(Sp_monic_deg j).1.natDegree_map, (Sp_monic_deg j).2]
  have key := det_eval_matrixOfPolynomials_eq_det_vandermonde (v ∘ Fin.rev) p hdeg hmon
  have hN : det (of fun a j : Fin m => ev (m - 1 - j) (v a))
      = det (of fun i j : Fin m => (p j).eval ((v ∘ Fin.rev) i)) := by
    rw [← det_submatrix_equiv_self Fin.revPerm]
    congr 1
    ext i j
    simp only [submatrix_apply, of_apply, Fin.revPerm_apply, Function.comp_apply, hp, eval_map, ev]
    congr 2
    rw [Fin.val_rev]; omega
  rw [hN, ← key, det_vandermonde]
  have : ∀ i : Fin m, Ioi i = univ.filter (fun j => i < j) := by
    intro i; ext j; simp
  simp_rw [this]
  exact prod_rev_swap (fun a b => v a - v b)

/-- `X * S_k = S_{k+1} + S_{k-1}` -/
lemma X_mul_ev (a : R) (k : ℕ) :
    a * ev k a = ev (k+1) a + (if k = 0 then 0 else ev (k-1) a) := by
  rcases k with _ | k
  · simp [ev_zero, ev_one]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    rw [ev_add_two]; ring

/-- the pairing of a polynomial in `T` with the sequence `S_k(X)` -/
noncomputable def Pi' (B : R[X]) (M : ℕ) : R[X] :=
  ∑ p ∈ antidiagonal M, C (B.coeff p.1) * ev p.2 (X : R[X])

lemma Pi'_zero (B : R[X]) : Pi' B 0 = C (B.coeff 0) := by
  simp [Pi', ev_zero]

lemma low_eq (B : R[X]) (M : ℕ) :
    ∑ p ∈ antidiagonal M, C ((B * X).coeff p.1) * ev p.2 (X : R[X])
      = ∑ p ∈ antidiagonal M, C (B.coeff p.1) *
          (if p.2 = 0 then 0 else ev (p.2 - 1) (X : R[X])) := by
  rcases M with _ | M
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [coeff_mul_X, mul_zero, coeff_mul_X_zero, map_zero, zero_mul, zero_add, add_zero,
      if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]

lemma step (B : R[X]) (y : R) (M : ℕ) :
    Pi' (B * (1 - C y * X + X^2)) (M+1)
      = (X - C y) * Pi' B M + C (B.coeff (M+1)) := by
  have e1 : B * (1 - C y * X + X^2) = B - C y * (B * X) + (B * X) * X := by ring
  have hc : ∀ a, (B * (1 - C y * X + X^2)).coeff a
      = B.coeff a - y * (B * X).coeff a + ((B * X) * X).coeff a := by
    intro a; rw [e1, coeff_add, coeff_sub, coeff_C_mul]
  simp only [Pi']
  simp_rw [hc, map_add, map_sub, map_mul, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  -- the three sums
  have s1 : ∑ p ∈ antidiagonal (M+1), C (B.coeff p.1) * ev p.2 (X : R[X])
      = C (B.coeff (M+1)) + ∑ p ∈ antidiagonal M, C (B.coeff p.1) * ev (p.2+1) (X : R[X]) := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp [ev_zero]
  have s2 : ∑ p ∈ antidiagonal (M+1), C y * C ((B * X).coeff p.1) * ev p.2 (X : R[X])
      = C y * ∑ p ∈ antidiagonal M, C (B.coeff p.1) * ev p.2 (X : R[X]) := by
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum]
    simp only [coeff_mul_X_zero, map_zero, mul_zero, zero_mul, zero_add, coeff_mul_X]
    apply Finset.sum_congr rfl; intro p _; ring
  have s3 : ∑ p ∈ antidiagonal (M+1), C ((B * X * X).coeff p.1) * ev p.2 (X : R[X])
      = ∑ p ∈ antidiagonal M, C (B.coeff p.1) *
          (if p.2 = 0 then 0 else ev (p.2 - 1) (X : R[X])) := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [coeff_mul_X_zero, map_zero, zero_mul, zero_add, coeff_mul_X]
    exact low_eq B M
  have hX : (X : R[X]) * ∑ p ∈ antidiagonal M, C (B.coeff p.1) * ev p.2 (X : R[X])
      = ∑ p ∈ antidiagonal M, C (B.coeff p.1) * ev (p.2+1) (X : R[X])
        + ∑ p ∈ antidiagonal M, C (B.coeff p.1) *
          (if p.2 = 0 then 0 else ev (p.2 - 1) (X : R[X])) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    rw [mul_left_comm, X_mul_ev, mul_add]
  rw [s1, s2, s3, hX]
  ring

noncomputable def Pq (y : ℕ → R) (l : ℕ) : R[X] := ∏ i ∈ range l, (1 - C (y i) * X + X^2)
noncomputable def Fq (y : ℕ → R) (l : ℕ) : R[X] := ∏ i ∈ range l, (X - C (y i))

lemma quad_natDegree (a : R) : (1 - C a * X + X^2 : R[X]).natDegree ≤ 2 := by
  compute_degree

lemma quad_reflect (a : R) : reflect 2 (1 - C a * X + X^2 : R[X]) = 1 - C a * X + X^2 := by
  ext k
  rw [coeff_reflect]
  rcases k with _ | _ | _ | k
  · rw [revAt_le (by omega)]; simp [coeff_X, coeff_one, coeff_X_pow]
  · rw [revAt_le (by omega)]
  · rw [revAt_le (by omega)]; simp [coeff_X, coeff_one, coeff_X_pow]
  · rw [revAt_eq_self_of_lt (by omega)]

lemma Pq_natDegree (y : ℕ → R) : ∀ l, (Pq y l).natDegree ≤ 2 * l
  | 0 => by simp [Pq]
  | (l+1) => by
    rw [Pq, Finset.prod_range_succ]
    calc _ ≤ (Pq y l).natDegree + (1 - C (y l) * X + X^2 : R[X]).natDegree := natDegree_mul_le
      _ ≤ 2 * l + 2 := add_le_add (Pq_natDegree y l) (quad_natDegree _)
      _ = 2 * (l+1) := by ring

lemma Pq_reflect (y : ℕ → R) : ∀ l, reflect (2 * l) (Pq y l) = Pq y l
  | 0 => by simp [Pq]
  | (l+1) => by
    have e : Pq y (l+1) = Pq y l * (1 - C (y l) * X + X^2) := by
      rw [Pq, Finset.prod_range_succ]; rfl
    rw [e, show 2 * (l+1) = 2 * l + 2 by ring,
      reflect_mul _ _ (Pq_natDegree y l) (quad_natDegree _), Pq_reflect y l, quad_reflect]

lemma Pq_symm (y : ℕ → R) (l k : ℕ) (hk : k ≤ 2 * l) :
    (Pq y l).coeff k = (Pq y l).coeff (2 * l - k) := by
  conv_lhs => rw [← Pq_reflect y l]
  rw [coeff_reflect, revAt_le hk]

lemma Aq_mid (y : ℕ → R) (l : ℕ) : ((1 - X^2) * Pq y l).coeff (l+1) = 0 := by
  rw [sub_mul, one_mul, coeff_sub]
  rcases l with _ | l
  · simp [Pq, coeff_X_pow]
    rw [Polynomial.coeff_one]; simp
  · rw [show l + 1 + 1 = (l) + 2 by ring, coeff_X_pow_mul', if_pos (by omega)]
    rw [Pq_symm y (l+1) (l+2) (by omega)]
    rw [show 2 * (l+1) - (l+2) = l by omega, show l + 2 - 2 = l by omega]
    ring

lemma Pi'_Aq (y : ℕ → R) : ∀ l, Pi' ((1 - X^2) * Pq y l) l = Fq y l
  | 0 => by
    simp only [Pi'_zero, Pq, Fq, Finset.prod_range_zero, mul_one, coeff_sub, coeff_X_pow]
    simp
  | (l+1) => by
    have e : (1 - X^2) * Pq y (l+1) = ((1 - X^2) * Pq y l) * (1 - C (y l) * X + X^2) := by
      rw [Pq, Finset.prod_range_succ]; simp only [Pq]; ring
    rw [e, step, Pi'_Aq y l, Aq_mid, map_zero, add_zero]
    simp only [Fq, Finset.prod_range_succ]; ring

lemma Pq_zero_coeff (y : ℕ → R) (l : ℕ) : (Pq y l).coeff 0 = 1 := by
  induction l with
  | zero => simp [Pq]
  | succ l ih =>
    rw [Pq, Finset.prod_range_succ, mul_coeff_zero]
    simp only [Pq] at ih
    rw [ih]; simp

lemma Pi'_Pq (y : ℕ → R) : ∀ l M, ∃ q r : R[X], Pi' (Pq y l) M = Fq y l * q + r ∧
    (∀ j, l ≤ j → r.coeff j = 0) ∧ (1 ≤ l → r.coeff (l-1) = if M = l-1 then 1 else 0)
  | 0, M => ⟨Pi' (Pq y 0) M, 0, by simp [Fq], by simp, by intro h; omega⟩
  | (l+1), 0 => by
    refine ⟨0, 1, ?_, ?_, ?_⟩
    · rw [Pi'_zero, Pq_zero_coeff]; simp
    · intro j hj; rw [coeff_one, if_neg (by omega)]
    · intro _
      rw [Nat.add_sub_cancel, coeff_one]
      by_cases h : l = 0
      · simp [h]
      · rw [if_neg h, if_neg (Ne.symm h)]
  | (l+1), (M+1) => by
    obtain ⟨q, r, h1, h2, h3⟩ := Pi'_Pq y l M
    have e : Pq y (l+1) = Pq y l * (1 - C (y l) * X + X^2) := by
      rw [Pq, Finset.prod_range_succ]; rfl
    refine ⟨q, (X - C (y l)) * r + C ((Pq y l).coeff (M+1)), ?_, ?_, ?_⟩
    · rw [e, step, h1]; simp only [Fq, Finset.prod_range_succ]; ring
    · intro j hj
      rw [coeff_add, coeff_C, if_neg (by omega), add_zero, sub_mul, coeff_sub, coeff_C_mul,
        h2 j (by omega)]
      rcases j with _ | j
      · omega
      · rw [coeff_X_mul, h2 j (by omega)]; ring
    · intro _
      rw [Nat.add_sub_cancel, coeff_add, coeff_C, sub_mul, coeff_sub, coeff_C_mul, h2 l le_rfl,
        mul_zero, sub_zero]
      rcases l with _ | l
      · rw [coeff_X_mul_zero, zero_add, if_pos rfl]
        simp only [Pq, Finset.prod_range_zero]
        rw [Polynomial.coeff_one, if_neg (by omega)]
      · have h3' := h3 (by omega)
        rw [Nat.add_sub_cancel] at h3'
        rw [coeff_X_mul, h3']
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, add_zero]
        by_cases h : M = l
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]

section Laurent
open OMA.S_mo_50729

variable {n : ℕ}

lemma lX_mul (i : Fin n) (a b : ℤ) :
    laurentX n i a * laurentX n i b = laurentX n i (a+b) := by
  simp only [laurentX, AddMonoidAlgebra.single_mul_single, Pi.single_add, mul_one]

lemma lX_zero (i : Fin n) : laurentX n i 0 = 1 := by
  simp only [laurentX, Pi.single_zero]; rfl

noncomputable def yv (i : Fin n) : LaurentPoly n := laurentX n i 1 + laurentX n i (-1)
noncomputable def dv (i : Fin n) : LaurentPoly n := laurentX n i 1 - laurentX n i (-1)

lemma dv_ev (i : Fin n) : ∀ m : ℕ,
    dv i * ev m (yv i) = laurentX n i ((m:ℤ)+1) - laurentX n i (-((m:ℤ)+1))
  | 0 => by simp [ev_zero, dv]
  | 1 => by
    rw [ev_one]
    simp only [dv, yv, sub_mul, mul_add, lX_mul]
    push_cast
    norm_num
  | (m+2) => by
    rw [ev_add_two, mul_sub, ← mul_assoc, mul_comm (dv i) (yv i), mul_assoc, dv_ev i (m+1),
      dv_ev i m]
    simp only [yv, add_mul, mul_sub, lX_mul]
    push_cast
    ring_nf

lemma prod_lX (σ : Equiv.Perm (Fin n)) (c : Fin n → ℤ) :
    ∏ j : Fin n, laurentX n (σ j) (c j) = AddMonoidAlgebra.single (fun i => c (σ.symm i)) 1 := by
  simp only [laurentX, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; rw [h]; simp
  · simp

theorem alt_det (ν : Fin n → ℤ) :
    alternator ν = Matrix.det (Matrix.of (fun i j : Fin n => laurentX n i (ν j) - laurentX n i (-ν j))) := by
  rw [Matrix.det_apply]
  have hentry : ∀ (σ : Equiv.Perm (Fin n)) (j : Fin n),
      laurentX n (σ j) (ν j) - laurentX n (σ j) (-ν j)
        = ∑ b : Bool, ((if b then (-1:ℤ) else 1) : LaurentPoly n) *
            laurentX n (σ j) (if b then -ν j else ν j) := by
    intro σ j
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, if_true, Finset.sum_singleton, Bool.false_eq_true, if_false]
    push_cast; ring
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • ∏ j, (Matrix.of (fun i j : Fin n =>
        laurentX n i (ν j) - laurentX n i (-ν j))) (σ j) j
      = ∑ ε : Fin n → Bool, (((∏ j, if ε j then (-1:ℤ) else 1) * (Equiv.Perm.sign σ : ℤ)) •
          AddMonoidAlgebra.single (fun i => if ε (σ.symm i) then -ν (σ.symm i) else ν (σ.symm i))
            (1:ℤ)) := by
    intro σ
    simp only [Matrix.of_apply]
    simp_rw [hentry σ]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Units.smul_def, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro ε _
    rw [Finset.prod_mul_distrib, prod_lX σ (fun j => if ε j then -ν j else ν j)]
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  simp_rw [hterm]
  simp only [alternator, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl Bool))]
  apply Finset.sum_congr rfl
  intro ε _
  simp only [weylSign, weylActWeight, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, id]
  congr 1
  congr 1
  exact (Equiv.prod_comp σ.symm (fun j => if ε j then (-1:ℤ) else 1))

lemma alt_pos (ν : Fin n → ℤ) (hν : ∀ j, 0 < ν j) :
    alternator ν = (∏ i, dv i) * det (of fun i j : Fin n => ev ((ν j).toNat - 1) (yv i)) := by
  rw [alt_det]
  have : (of fun i j : Fin n => laurentX n i (ν j) - laurentX n i (-ν j))
      = diagonal (fun i => dv i) * (of fun i j : Fin n => ev ((ν j).toNat - 1) (yv i)) := by
    ext i j
    rw [diagonal_mul, of_apply, of_apply, dv_ev]
    have h := hν j
    have : (((ν j).toNat - 1 : ℕ) : ℤ) + 1 = ν j := by omega
    rw [this]
  rw [this, det_mul, det_diagonal]

lemma rho_pos (j : Fin n) : 0 < rhoC n j := by
  simp only [rhoC]; have := j.2; omega

theorem denom_formula : weylDenom n =
    (∏ i : Fin n, (laurentX n i 1 - laurentX n i (-1))) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ((laurentX n i 1 + laurentX n i (-1)) - (laurentX n j 1 + laurentX n j (-1)))) := by
  rw [weylDenom, alt_pos _ rho_pos]
  have : (of fun i j : Fin n => ev ((rhoC n j).toNat - 1) (yv i))
      = (of fun a j : Fin n => ev (n - 1 - j) (yv a)) := by
    refine Matrix.ext fun i j => ?_
    simp only [of_apply, rhoC, Int.toNat_natCast]
    rw [show n - (j:ℕ) - 1 = n - 1 - j by omega]
  rw [this, detS]
  rfl

def wHom (w : Hyperoctahedral n) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun := weylActWeight w
  map_zero' := by funext i; simp [weylActWeight]
  map_add' := by
    intro a b; funext i; simp only [weylActWeight, Pi.add_apply]; split_ifs <;> ring

lemma weylAct_eq (w : Hyperoctahedral n) (f : LaurentPoly n) :
    weylAct w f = AddMonoidAlgebra.mapDomainRingHom ℤ (wHom w) f := rfl

def mulW (w w' : Hyperoctahedral n) : Hyperoctahedral n :=
  (fun i => xor (w.1 i) (w'.1 (w.2.symm i)), w.2 * w'.2)

lemma act_mul (w w' : Hyperoctahedral n) (α : Fin n → ℤ) :
    weylActWeight w (weylActWeight w' α) = weylActWeight (mulW w w') α := by
  funext i
  simp only [weylActWeight, mulW, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  rcases Bool.eq_false_or_eq_true (w.1 i) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (w'.1 (w.2.symm i)) with h2 | h2 <;> simp [h1, h2]

lemma sgn_xor (a b : Bool) :
    (if xor a b then (-1:ℤ) else 1) = (if a then -1 else 1) * (if b then -1 else 1) := by
  cases a <;> cases b <;> simp

lemma sign_mulW (w w' : Hyperoctahedral n) :
    weylSign (mulW w w') = weylSign w * weylSign w' := by
  have e : ∀ i, (if (mulW w w').1 i then (-1:ℤ) else 1)
      = (if w.1 i then -1 else 1) * (if w'.1 (w.2.symm i) then -1 else 1) := by
    intro i; simp only [mulW]
    rcases Bool.eq_false_or_eq_true (w.1 i) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (w'.1 (w.2.symm i)) with h2 | h2 <;> simp [h1, h2]
  have e2 : (mulW w w').2 = w.2 * w'.2 := rfl
  simp only [weylSign]
  rw [Finset.prod_congr rfl (fun i _ => e i), e2, Finset.prod_mul_distrib]
  have : ∏ i, (if w'.1 (w.2.symm i) then (-1:ℤ) else 1) = ∏ i, (if w'.1 i then (-1:ℤ) else 1) :=
    Equiv.prod_comp w.2.symm (fun i => if w'.1 i then (-1:ℤ) else 1)
  rw [this, Equiv.Perm.sign_mul]
  push_cast
  ring

lemma mulW_bij (w : Hyperoctahedral n) : Function.Bijective (mulW w) := by
  rw [← Finite.injective_iff_bijective]
  intro a b h
  simp only [mulW, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h2' : a.2 = b.2 := mul_left_cancel h2
  have h1' : a.1 = b.1 := by
    funext j
    have := congrFun h1 (w.2 j)
    simp only [Equiv.symm_apply_apply] at this
    cases ha : a.1 j <;> cases hb : b.1 j <;> cases hw : w.1 (w.2 j) <;> simp_all
  exact Prod.ext h1' h2'

lemma weylSign_sq (w : Hyperoctahedral n) : weylSign w * weylSign w = 1 := by
  simp only [weylSign]
  have h1 : ∀ i : Fin n, (if w.1 i then (-1:ℤ) else 1) * (if w.1 i then (-1:ℤ) else 1) = 1 := by
    intro i; split_ifs <;> norm_num
  have h2 : ((Equiv.Perm.sign w.2 : ℤ)) * (Equiv.Perm.sign w.2 : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  calc _ = (∏ i, ((if w.1 i then (-1:ℤ) else 1) * (if w.1 i then (-1:ℤ) else 1)))
        * ((Equiv.Perm.sign w.2 : ℤ) * (Equiv.Perm.sign w.2 : ℤ)) := by
          rw [Finset.prod_mul_distrib]; ring
    _ = 1 := by simp [h1, h2]

theorem alt_anti (ν : Fin n → ℤ) (w : Hyperoctahedral n) :
    weylAct w (alternator ν) = weylSign w • alternator ν := by
  rw [weylAct_eq, alternator, map_sum]
  simp only [map_zsmul]
  have hm : ∀ w', AddMonoidAlgebra.mapDomainRingHom ℤ (wHom w)
      (AddMonoidAlgebra.single (weylActWeight w' ν) (1:ℤ))
      = AddMonoidAlgebra.single (weylActWeight (mulW w w') ν) 1 := by
    intro w'
    simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    congr 1
    exact act_mul w w' ν
  simp_rw [hm]
  rw [Finset.smul_sum]
  rw [← Function.Bijective.sum_comp (mulW_bij w)
    (fun w'' => weylSign w • (weylSign w'' • AddMonoidAlgebra.single (weylActWeight w'' ν) (1:ℤ)))]
  apply Finset.sum_congr rfl
  intro w' _
  rw [sign_mulW, smul_smul, ← mul_assoc, weylSign_sq, one_mul]

lemma weylAct_lX (w : Hyperoctahedral n) (i : Fin n) (c : ℤ) :
    weylAct w (laurentX n i c) = laurentX n (w.2 i) (if w.1 (w.2 i) then -c else c) := by
  rw [weylAct_eq]
  simp only [laurentX, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  congr 1
  funext j
  simp only [wHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, weylActWeight, Pi.single_apply]
  by_cases hj : j = w.2 i
  · subst hj; simp
  · have : w.2.symm j ≠ i := by intro h; apply hj; rw [← h]; simp
    simp [hj, this]

def pairE : Fin n × Fin 2 ≃ Fin (2*n) where
  toFun p := ⟨2*p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1/2, by omega⟩, ⟨k.1%2, by omega⟩)
  left_inv p := by
    ext
    · simp only; omega
    · simp only; omega
  right_inv k := by ext; simp only; omega

def tauW (w : Hyperoctahedral n) : Equiv.Perm (Fin (2*n)) :=
  pairE.symm.trans ((Equiv.prodShear w.2
    (fun i => if w.1 (w.2 i) then Equiv.swap (0 : Fin 2) 1 else Equiv.refl (Fin 2))).trans pairE)

lemma res_X (i : Fin n) (b : Fin 2) :
    resGLtoSp n (MvPolynomial.X (pairE (i, b))) = laurentX n i (if b = 0 then 1 else -1) := by
  simp only [resGLtoSp, MvPolynomial.eval₂Hom_X']
  have h1 : (pairE (i, b)).1 = 2 * i.1 + b.1 := rfl
  have hi : (⟨(pairE (i, b)).1 / 2, by omega⟩ : Fin n) = i := by
    ext; simp only [h1]; omega
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with hb | hb <;> subst hb
  · have : (pairE (i, (0:Fin 2))).1 % 2 = 0 := by simp only [h1]; simp
    simp only [this, if_true]
    rw [hi]; try simp
  · have : ¬ (pairE (i, (1:Fin 2))).1 % 2 = 0 := by simp only [h1]; simp
    simp only [this, if_false]
    rw [hi]; try simp

theorem part1 (f : MvPolynomial (Fin (2 * n)) ℤ) (hf : f.IsSymmetric) :
    IsWeylInvariant (resGLtoSp n f) := by
  intro w
  have key : (AddMonoidAlgebra.mapDomainRingHom ℤ (wHom w)).comp (resGLtoSp n)
      = (resGLtoSp n).comp (MvPolynomial.rename (tauW w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro k
      obtain ⟨⟨i, b⟩, rfl⟩ := pairE.surjective k
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_X]
      rw [← weylAct_eq, res_X, weylAct_lX]
      have : tauW w (pairE (i, b)) = pairE (w.2 i,
          (if w.1 (w.2 i) then Equiv.swap (0 : Fin 2) 1 else Equiv.refl (Fin 2)) b) := by
        simp [tauW, Equiv.prodShear]
      rw [this, res_X]
      congr 1
      rcases Bool.eq_false_or_eq_true (w.1 (w.2 i)) with h | h <;>
        rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with hb | hb <;> subst hb <;> simp [h]
  have := RingHom.congr_fun key f
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [weylAct_eq, this, hf (tauW w)]

lemma sd_unique (ν : Fin n → ℤ) (hν : IsStrictlyDominant ν) (w : Hyperoctahedral n)
    (hw : IsStrictlyDominant (weylActWeight w ν)) : w = (fun _ => false, 1) := by
  have hε : ∀ i, w.1 i = false := by
    intro i
    have h1 := hw.1 i
    have h2 := hν.1 (w.2.symm i)
    simp only [weylActWeight] at h1
    rcases Bool.eq_false_or_eq_true (w.1 i) with h | h
    · simp [h] at h1; linarith
    · exact h
  have hval : ∀ i, weylActWeight w ν i = ν (w.2.symm i) := by
    intro i; simp [weylActWeight, hε i]
  have hmono : StrictMono (w.2.symm : Fin n → Fin n) := by
    intro i j hij
    have h1 := hw.2 i j hij
    rw [hval, hval] at h1
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with h | h
    · have := hν.2 _ _ h; linarith
    · rw [h] at h1; linarith
  have hid := hmono.eq_id
  have hσ : w.2 = 1 := by
    ext i
    have := congrFun hid (w.2 i)
    simp at this
    simp [← this]
  ext i
  · simp [hε i]
  · rw [hσ]

lemma sd_mem (ν : Fin n → ℤ) (hν : IsStrictlyDominant ν) : weylActWeight (fun _ => false, (1 : Equiv.Perm (Fin n))) ν = ν := by
  funext i; simp [weylActWeight]; rfl

lemma sign_one : weylSign (fun _ => false, (1 : Equiv.Perm (Fin n))) = 1 := by
  simp [weylSign]

theorem part3a (ν ν' : Fin n → ℤ) (hν : IsStrictlyDominant ν) (hν' : IsStrictlyDominant ν') :
    (alternator ν).coeff ν' = if ν' = ν then 1 else 0 := by
  simp only [alternator, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_single, Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (fun _ => false, (1 : Equiv.Perm (Fin n)))]
  · rw [sd_mem ν hν, sign_one]
    by_cases h : ν = ν'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro w _ hw
    rw [if_neg]
    intro h
    apply hw
    apply sd_unique ν hν w
    rw [h]; exact hν'
  · simp

lemma dom_sd (μ : Fin n → ℤ) (h : IsDominant μ) : IsStrictlyDominant (μ + rhoC n) := by
  constructor
  · intro i; have := h.1 i; have := rho_pos i; simp only [Pi.add_apply]; linarith
  · intro i j hij
    have := h.2 i j hij
    simp only [Pi.add_apply, rhoC]
    have : (j:ℕ) > i := hij
    have := j.2
    omega

lemma coeff_combo (S : Finset (Fin n → ℤ)) (m : (Fin n → ℤ) → ℤ) (hS : ∀ μ ∈ S, IsDominant μ)
    (ν : Fin n → ℤ) (hν : IsStrictlyDominant ν) :
    (∑ μ ∈ S, m μ • alternator (μ + rhoC n)).coeff ν = ∑ μ ∈ S, if ν = μ + rhoC n then m μ else 0 := by
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro μ hμ
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, part3a _ _ (dom_sd μ (hS μ hμ)) hν]
  split_ifs <;> simp

theorem part3b (S : Finset (Fin n → ℤ)) (m : (Fin n → ℤ) → ℤ) (χ : LaurentPoly n)
    (hS : ∀ μ ∈ S, IsDominant μ)
    (hχ : weylDenom n * χ = ∑ μ ∈ S, m μ • alternator (μ + rhoC n)) :
    (∀ μ : Fin n → ℤ, IsDominant μ →
      (weylDenom n * χ).coeff (μ + rhoC n) = if μ ∈ S then m μ else 0) ∧
    (∑ μ ∈ S, m μ) =
      ∑ ν ∈ (weylDenom n * χ).coeff.support.filter IsStrictlyDominant,
        (weylDenom n * χ).coeff ν := by
  have h1 : ∀ μ : Fin n → ℤ, IsDominant μ →
      (weylDenom n * χ).coeff (μ + rhoC n) = if μ ∈ S then m μ else 0 := by
    intro μ hμ
    rw [hχ, coeff_combo S m hS _ (dom_sd μ hμ)]
    have : ∀ μ' ∈ S, (if μ + rhoC n = μ' + rhoC n then m μ' else 0)
        = if μ' = μ then m μ' else 0 := by
      intro μ' _
      congr 1
      apply propext
      constructor
      · intro h; exact (add_right_cancel h).symm
      · intro h; rw [h]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  refine ⟨h1, ?_⟩
  set T := (weylDenom n * χ).coeff.support.filter IsStrictlyDominant with hT
  have h2 : ∑ ν ∈ T, (weylDenom n * χ).coeff ν
      = ∑ ν ∈ T, ∑ μ ∈ S, if ν = μ + rhoC n then m μ else 0 := by
    apply Finset.sum_congr rfl
    intro ν hν
    rw [hχ, coeff_combo S m hS _ (Finset.mem_filter.mp hν).2]
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ hμ
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · have hsd := dom_sd μ (hS μ hμ)
    have hnot : (weylDenom n * χ).coeff (μ + rhoC n) = 0 := by
      by_contra hc
      apply hm
      rw [hT, Finset.mem_filter, Finsupp.mem_support_iff]
      exact ⟨hc, hsd⟩
    have := h1 μ (hS μ hμ)
    rw [hnot, if_pos hμ] at this
    exact this.symm

end Laurent

section G2

lemma Sp_coeff_self (j : ℕ) : (Sp j).coeff j = 1 := by
  have h := Sp_monic_deg j
  have := h.1.leadingCoeff
  rwa [leadingCoeff, h.2] at this

lemma Sp_coeff_gt (j N : ℕ) (h : j < N) : (Sp j).coeff N = 0 := by
  apply coeff_eq_zero_of_natDegree_lt; rw [(Sp_monic_deg j).2]; exact h

lemma castHom_eq : (Int.castRingHom R[X]) = (C : R →+* R[X]).comp (Int.castRingHom R) :=
  RingHom.ext_int _ _

lemma evX_eq (j : ℕ) : ev j (X : R[X]) = (Sp j).map (Int.castRingHom R) := by
  rw [ev, castHom_eq]; rfl

lemma evX_coeff (j N : ℕ) : (ev j (X : R[X])).coeff N = ((Sp j).coeff N : R) := by
  rw [evX_eq, coeff_map]; rfl

lemma map_ev {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (a : R) : f (ev k a) = ev k (f a) := by
  rw [ev, ev, hom_eval₂]; congr 1; exact RingHom.ext_int _ _

lemma eval_evX (k : ℕ) (a : R) : eval a (ev k (X : R[X])) = ev k a := by
  rw [← coe_evalRingHom, map_ev]; simp

lemma indep : ∀ (N : ℕ) (a : ℕ → R), ∑ j ∈ range (N+1), C (a j) * ev j (X : R[X]) = 0 →
    ∀ j ≤ N, a j = 0
  | 0, a, h, j, hj => by
    have : j = 0 := by omega
    subst this
    simpa [ev_zero] using h
  | (N+1), a, h, j, hj => by
    have hN : a (N+1) = 0 := by
      have := congrArg (fun p => p.coeff (N+1)) h
      simp only [finsetSum_coeff, coeff_C_mul, evX_coeff, coeff_zero] at this
      rw [Finset.sum_eq_single (N+1)] at this
      · simpa [Sp_coeff_self] using this
      · intro b hb hne
        rw [Sp_coeff_gt b (N+1) (by simp at hb; omega)]; simp
      · simp
    rw [Finset.sum_range_succ, hN] at h
    simp only [map_zero, zero_mul, add_zero] at h
    rcases Nat.lt_or_ge j (N+1) with h' | h'
    · exact indep N a h j (by omega)
    · have : j = N+1 := by omega
      rw [this, hN]

lemma expand : ∀ (N : ℕ) (r : R[X]), r.natDegree ≤ N →
    ∃ a : ℕ → R, r = ∑ j ∈ range (N+1), C (a j) * ev j (X : R[X]) ∧ a N = r.coeff N
  | 0, r, h => ⟨fun _ => r.coeff 0, by
      rw [eq_C_of_natDegree_le_zero h]; simp [ev_zero], rfl⟩
  | (N+1), r, h => by
    set r' := r - C (r.coeff (N+1)) * ev (N+1) (X : R[X]) with hr'
    have hd : r'.natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hr', coeff_sub, coeff_C_mul, evX_coeff]
      rcases Nat.lt_or_ge (N+1) k with h1 | h1
      · rw [Sp_coeff_gt _ _ h1, coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      · have : k = N+1 := by omega
        subst this; rw [Sp_coeff_self]; simp
    obtain ⟨a, ha, -⟩ := expand N r' hd
    refine ⟨fun j => if j = N+1 then r.coeff (N+1) else a j, ?_, by simp⟩
    rw [Finset.sum_range_succ]
    simp only [if_true]
    have : ∑ j ∈ range (N+1), C (if j = N+1 then r.coeff (N+1) else a j) * ev j (X : R[X])
        = ∑ j ∈ range (N+1), C (a j) * ev j (X : R[X]) := by
      apply Finset.sum_congr rfl; intro j hj; simp at hj; rw [if_neg (by omega)]
    rw [this, ← ha, hr']; ring

end G2


section G3

lemma conv_unique (c g h : ℕ → R) (d : R) (hc : c 0 = 1)
    (hg : ∀ k, ∑ a ∈ range (k+1), c a * g (k - a) = if k = 0 then d else 0)
    (hh : ∀ k, ∑ a ∈ range (k+1), c a * h (k - a) = if k = 0 then 1 else 0) :
    ∀ k, g k = d * h k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have e1 := hg k
    have e2 := hh k
    rw [Finset.sum_range_succ'] at e1 e2
    simp only [hc, one_mul, Nat.sub_zero] at e1 e2
    have : ∑ a ∈ range k, c (a+1) * g (k - (a+1)) = d * ∑ a ∈ range k, c (a+1) * h (k - (a+1)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a ha; simp at ha
      rw [ih (k - (a+1)) (by omega)]; ring
    rw [this] at e1
    have e3 : g k = (if k = 0 then d else 0) - d * ∑ a ∈ range k, c (a+1) * h (k - (a+1)) := by
      rw [← e1]; ring
    have e4 : h k = (if k = 0 then 1 else 0) - ∑ a ∈ range k, c (a+1) * h (k - (a+1)) := by
      rw [← e2]; ring
    rw [e3, e4]; split_ifs <;> ring

variable {m : ℕ}

noncomputable def Bm (v : Fin (m+1) → R) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  of fun i j => ev (m - j) (v i)

noncomputable def Phi (v : Fin (m+1) → R) (p : R[X]) : R :=
  det (updateCol (Bm v) 0 (fun i => eval (v i) p))

lemma Phi_add (v : Fin (m+1) → R) (p q : R[X]) : Phi v (p + q) = Phi v p + Phi v q := by
  simp only [Phi, eval_add]
  rw [← det_updateCol_add]; rfl

lemma Phi_Cmul (v : Fin (m+1) → R) (c : R) (p : R[X]) : Phi v (C c * p) = c * Phi v p := by
  simp only [Phi, eval_mul, eval_C]
  rw [← det_updateCol_smul]; rfl

lemma Phi_zero (v : Fin (m+1) → R) : Phi v 0 = 0 := by
  have := Phi_Cmul v 0 0; simpa using this

lemma Phi_sum {ι : Type*} (s : Finset ι) (v : Fin (m+1) → R) (f : ι → R[X]) :
    Phi v (∑ i ∈ s, f i) = ∑ i ∈ s, Phi v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Phi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Phi_add, ih]

lemma Phi_ev_low (v : Fin (m+1) → R) (b : ℕ) (hb : b < m) : Phi v (ev b (X : R[X])) = 0 := by
  unfold Phi
  have hj : (⟨m - b, by omega⟩ : Fin (m+1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  apply det_zero_of_column_eq hj.symm
  intro k
  rw [updateCol_ne hj, updateCol_self, Bm, of_apply, eval_evX]
  congr 1; simp only; omega

lemma Phi_ev_top (v : Fin (m+1) → R) : Phi v (ev m (X : R[X])) = det (Bm v) := by
  unfold Phi
  congr 1
  have : (fun i => eval (v i) (ev m (X : R[X]))) = fun i => Bm v i 0 := by
    funext i; rw [eval_evX, Bm, of_apply]; simp
  rw [this]
  exact updateCol_eq_self (Bm v) 0

lemma Phi_vanish (v : Fin (m+1) → R) (p : R[X]) (h : ∀ i, eval (v i) p = 0) : Phi v p = 0 := by
  unfold Phi
  have : (fun i => eval (v i) p) = (0 : R) • (fun i => eval (v i) p) := by
    funext i; simp [h i]
  rw [this, det_updateCol_smul, zero_mul]

lemma Phi_low (v : Fin (m+1) → R) (r : R[X]) (hr : ∀ j, m + 1 ≤ j → r.coeff j = 0) :
    Phi v r = r.coeff m * det (Bm v) := by
  have hd : r.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact hr k (by exact_mod_cast hk)
  obtain ⟨a, ha, hm⟩ := expand m r hd
  rw [← hm]
  conv_lhs => rw [ha]
  rw [Phi_sum, Finset.sum_range_succ, Phi_Cmul, Phi_ev_top]
  rw [Finset.sum_eq_zero, zero_add]
  intro j hj; simp at hj
  rw [Phi_Cmul, Phi_ev_low v j hj, mul_zero]

lemma Phi_Pi' (y : ℕ → R) (M : ℕ) :
    ∑ p ∈ antidiagonal M, (Pq y (m+1)).coeff p.1 * Phi (fun i : Fin (m+1) => y i) (ev p.2 (X : R[X]))
      = if M = m then det (Bm (fun i : Fin (m+1) => y i)) else 0 := by
  obtain ⟨q, r, h1, h2, h3⟩ := Pi'_Pq y (m+1) M
  have e : Phi (fun i : Fin (m+1) => y i) (Pi' (Pq y (m+1)) M)
      = ∑ p ∈ antidiagonal M, (Pq y (m+1)).coeff p.1 * Phi (fun i : Fin (m+1) => y i) (ev p.2 (X : R[X])) := by
    rw [Pi', Phi_sum]; apply Finset.sum_congr rfl; intro p _; rw [Phi_Cmul]
  rw [← e, h1, Phi_add, Phi_vanish, zero_add, Phi_low _ _ h2]
  · have h3' := h3 (by omega); simp only [Nat.add_sub_cancel] at h3'
    rw [h3']; split_ifs <;> simp
  · intro i
    rw [eval_mul, Fq, eval_prod]
    rw [Finset.prod_eq_zero (i := (i : ℕ)) (by simp; omega)]
    · simp
    · simp

lemma Phi_conv (y : ℕ → R) (k : ℕ) :
    ∑ a ∈ range (k+1), (Pq y (m+1)).coeff a * Phi (fun i : Fin (m+1) => y i) (ev (m + (k - a)) (X : R[X]))
      = if k = 0 then det (Bm (fun i : Fin (m+1) => y i)) else 0 := by
  have h := Phi_Pi' (m := m) y (m + k)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (Pq y (m+1)).coeff a * Phi (fun i : Fin (m+1) => y i) (ev b (X : R[X])))] at h
  have e : (m + k).succ = (k+1) + m := by omega
  rw [e, Finset.sum_range_add] at h
  rw [Finset.sum_eq_zero (s := range m), add_zero] at h
  · rw [show (if m + k = m then det (Bm (fun i : Fin (m+1) => y i)) else 0)
        = if k = 0 then det (Bm (fun i : Fin (m+1) => y i)) else 0 by
        split_ifs <;> first | rfl | omega] at h
    rw [← h]
    apply Finset.sum_congr rfl; intro a ha; simp at ha
    congr 3; omega
  · intro a ha; simp at ha
    rw [Phi_ev_low _ _ (by omega), mul_zero]

end G3


section G4

variable {n : ℕ}

noncomputable def Dn (v : Fin n → R) (j : ℕ) : R :=
  det (of fun i c : Fin n => ev (n - 1 - c + (if (c : ℕ) < j then 1 else 0)) (v i))

noncomputable def wv (v : Fin n → R) : Fin (n+1) → R[X] :=
  fun a => if h : (a : ℕ) < n then C (v ⟨a, h⟩) else X

lemma lap_left (v : Fin n → R) :
    det (of fun a j : Fin (n+1) => ev (n + 1 - 1 - j) (wv v a))
      = ∑ j ∈ range (n+1), C ((-1) ^ (n + j) * Dn v j) * ev (n - j) (X : R[X]) := by
  rw [det_succ_row _ (Fin.last n)]
  rw [← Fin.sum_univ_eq_sum_range (fun j => C ((-1) ^ (n + j) * Dn v j) * ev (n - j) (X : R[X]))]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : det ((of fun a j : Fin (n+1) => ev (n + 1 - 1 - j) (wv v a)).submatrix
      (Fin.last n).succAbove j.succAbove) = C (Dn v j) := by
    rw [Dn, RingHom.map_det]
    congr 1
    refine Matrix.ext fun i c => ?_
    simp only [submatrix_apply, of_apply, Fin.succAbove_last, RingHom.mapMatrix_apply, map_apply]
    rw [map_ev]
    have hw : wv v (Fin.castSucc i) = C (v i) := by
      simp [wv]
    rw [hw]
    congr 1
    by_cases h : (c : ℕ) < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
      simp only [Fin.coe_castSucc, if_pos h]; omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
      simp only [Fin.val_succ, if_neg h]; omega
  rw [hsub]
  have hl : wv v (Fin.last n) = X := by simp [wv]
  simp only [of_apply, hl, Fin.val_last, map_mul, map_pow, map_neg, map_one]
  have : n + 1 - 1 - (j : ℕ) = n - j := by omega
  rw [this]; ring

lemma prod_filter_last (f : Fin (n+1) → R[X]) :
    ∏ b ∈ univ.filter (fun b : Fin (n+1) => Fin.last n < b), f b = 1 := by
  apply Finset.prod_eq_one
  intro b hb
  simp at hb
  exact absurd hb (not_lt.mpr (Fin.le_last b))

lemma lap_right [Nontrivial R] (v : Fin n → R) :
    det (of fun a j : Fin (n+1) => ev (n + 1 - 1 - j) (wv v a))
      = C (∏ a : Fin n, ∏ b ∈ univ.filter (fun b => a < b), (v a - v b))
        * ∏ a : Fin n, (C (v a) - X) := by
  rw [detS]
  rw [Fin.prod_univ_castSucc, prod_filter_last, mul_one, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Finset.prod_filter, map_prod]
  have hw : ∀ i : Fin n, wv v (Fin.castSucc i) = C (v i) := by
    intro i; simp [wv]
  have hl : wv v (Fin.last n) = X := by simp [wv]
  simp only [hw, hl, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  split_ifs <;> simp

lemma sum_reflect_indep (N : ℕ) (a : ℕ → R)
    (h : ∑ j ∈ range (N+1), C (a j) * ev (N - j) (X : R[X]) = 0) : ∀ j ≤ N, a j = 0 := by
  intro j hj
  have h2 : ∑ j ∈ range (N+1), C (a (N - j)) * ev j (X : R[X]) = 0 := by
    rw [← h, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro i hi; simp at hi
    congr 3 <;> omega
  have := indep N (fun i => a (N - i)) h2 (N - j) (by omega)
  simpa [show N - (N - j) = j by omega] using this

lemma coeff_Aq (P : R[X]) (j : ℕ) :
    ((1 - X^2) * P).coeff j = P.coeff j - (if 2 ≤ j then P.coeff (j - 2) else 0) := by
  rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']

lemma part4gen [Nontrivial R] (v : Fin n → R) (y : ℕ → R) (hy : ∀ i : Fin n, y i = v i) :
    ∀ j ≤ n, Dn v j = (∏ a : Fin n, ∏ b ∈ univ.filter (fun b => a < b), (v a - v b))
      * ((-1) ^ j * ((1 - X^2) * Pq y n).coeff j) := by
  set V := ∏ a : Fin n, ∏ b ∈ univ.filter (fun b => a < b), (v a - v b)
  have hF : ∏ a : Fin n, (C (v a) - X) = (-1) ^ n * Fq y n := by
    rw [Fq, ← Fin.prod_univ_eq_prod_range (fun i => X - C (y i)), ← Fin.prod_const n (-1 : R[X]),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro a _; rw [hy]; ring
  have key := (lap_left v).symm.trans (lap_right v)
  rw [hF, ← Pi'_Aq, Pi', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at key
  have key2 : ∑ j ∈ range (n+1), C ((-1) ^ (n + j) * Dn v j - V * ((-1) ^ n *
      ((1 - X^2) * Pq y n).coeff j)) * ev (n - j) (X : R[X]) = 0 := by
    rw [← key]; apply Finset.sum_congr rfl; intro j _
    simp only [map_sub, map_mul, map_pow, map_neg, map_one]; ring
  intro j hj
  have := sum_reflect_indep n _ key2 j hj
  have e : Dn v j = (-1) ^ (n + j) * ((-1) ^ (n + j) * Dn v j) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [e, sub_eq_zero.mp this, pow_add]
  have : ((-1 : R) ^ n * (-1) ^ n) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  linear_combination (V * ((-1) ^ j * ((1 - X ^ 2) * Pq y n).coeff j)) * this

end G4


section G5
open OMA.S_mo_50729

lemma geom_ps (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun j => a ^ j) = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  rcases k with _ | k
  · simp
  · rw [PowerSeries.coeff_succ_X_mul]; simp [pow_succ]; ring

lemma hsymm_zero_ps :
    PowerSeries.mk (fun k => MvPolynomial.eval₂ (Int.castRingHom R) (Fin.elim0 : Fin 0 → R)
      (hsymm 0 k)) = 1 := by
  ext k
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  rcases k with _ | k
  · simp [hsymm]
  · simp [hsymm]

lemma hs_ps : ∀ (m : ℕ) (z : Fin m → R),
    (∏ i : Fin m, (1 - PowerSeries.C (z i) * PowerSeries.X)) *
      PowerSeries.mk (fun k => MvPolynomial.eval₂ (Int.castRingHom R) z (hsymm m k)) = 1
  | 0, z => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have : z = Fin.elim0 := funext (fun i => i.elim0)
    subst this
    exact hsymm_zero_ps
  | (m+1), z => by
    have hm : PowerSeries.mk (fun k => MvPolynomial.eval₂ (Int.castRingHom R) z (hsymm (m+1) k))
        = PowerSeries.mk (fun j => z 0 ^ j) *
          PowerSeries.mk (fun k => MvPolynomial.eval₂ (Int.castRingHom R) (fun i => z i.succ)
            (hsymm m k)) := by
      ext k
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a (PowerSeries.mk (fun j => z 0 ^ j)) *
            PowerSeries.coeff b (PowerSeries.mk (fun k => MvPolynomial.eval₂ (Int.castRingHom R)
              (fun i => z i.succ) (hsymm m k))))]
      simp only [hsymm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename, PowerSeries.coeff_mk]
      rfl
    rw [hm, Fin.prod_univ_succ]
    have := hs_ps m (fun i => z i.succ)
    calc _ = ((1 - PowerSeries.C (z 0) * PowerSeries.X) * PowerSeries.mk (fun j => z 0 ^ j)) *
          ((∏ i : Fin m, (1 - PowerSeries.C (z i.succ) * PowerSeries.X)) *
            PowerSeries.mk (fun k => MvPolynomial.eval₂ (Int.castRingHom R) (fun i => z i.succ)
              (hsymm m k))) := by ring
      _ = 1 := by rw [geom_ps, this, one_mul]

lemma hs_conv (m : ℕ) (z : Fin m → R) (k : ℕ) :
    ∑ a ∈ range (k+1), (∏ i : Fin m, (1 - C (z i) * X)).coeff a *
      MvPolynomial.eval₂ (Int.castRingHom R) z (hsymm m (k - a)) = if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k) (hs_ps m z)
  have hc : (∏ i : Fin m, (1 - PowerSeries.C (z i) * PowerSeries.X))
      = ((∏ i : Fin m, (1 - C (z i) * X) : R[X]) : PowerSeries R) := by
    rw [← coeToPowerSeries.ringHom_apply, map_prod]
    apply Finset.prod_congr rfl; intro i _
    rw [map_sub, map_mul, map_one, coeToPowerSeries.ringHom_apply, coeToPowerSeries.ringHom_apply,
      coe_C, coe_X]
  rw [hc, PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a ((∏ i : Fin m, (1 - C (z i) * X) : R[X]) : PowerSeries R) *
        PowerSeries.coeff b (PowerSeries.mk (fun k => MvPolynomial.eval₂ (Int.castRingHom R) z
          (hsymm m k))))] at h
  rw [← h]
  apply Finset.sum_congr rfl; intro a _
  rw [coeff_coe, PowerSeries.coeff_mk]

end G5


section L2
open OMA.S_mo_50729

variable {n : ℕ}

noncomputable def zz (k : Fin (2 * n)) : LaurentPoly n := resGLtoSp n (MvPolynomial.X k)

noncomputable def yseq (i : ℕ) : LaurentPoly n := if h : i < n then yv ⟨i, h⟩ else 0

lemma yseq_fin (i : Fin n) : yseq (n := n) i = yv i := by
  simp [yseq, i.2]

lemma res_eq (f : MvPolynomial (Fin (2 * n)) ℤ) :
    resGLtoSp n f = MvPolynomial.eval₂ (Int.castRingHom _) zz f := by
  rw [resGLtoSp, MvPolynomial.coe_eval₂Hom]
  congr 1
  funext k
  simp only [zz, resGLtoSp, MvPolynomial.eval₂Hom_X']

lemma pair_prod {M : Type*} [CommMonoid M] (F : LaurentPoly n → M) :
    ∏ k : Fin (2 * n), F (zz k) = ∏ i : Fin n, (F (laurentX n i 1) * F (laurentX n i (-1))) := by
  rw [← Equiv.prod_comp pairE, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro i _
  rw [Fin.prod_univ_two]
  simp only [zz, res_X]
  simp

lemma lX_inv (i : Fin n) : laurentX n i 1 * laurentX n i (-1) = 1 := by
  rw [lX_mul]; simp [lX_zero]

lemma Pq_fin : Pq (yseq (n := n)) n = ∏ i : Fin n, (1 - C (yv i) * X + X^2) := by
  rw [Pq, ← Fin.prod_univ_eq_prod_range (fun i => (1 - C (yseq (n := n) i) * X + X^2))]
  simp only [yseq_fin]

lemma bridge1 : ∏ k : Fin (2 * n), (1 - C (zz k) * X) = Pq (yseq (n := n)) n := by
  rw [pair_prod (fun a => (1 - C a * X : (LaurentPoly n)[X])), Pq_fin]
  apply Finset.prod_congr rfl; intro i _
  have h := congrArg C (lX_inv i)
  rw [map_mul, map_one] at h
  simp only [yv, map_add]
  linear_combination X ^ 2 * h

lemma bridge2 : ∏ k : Fin (2 * n), (X - C (zz k)) = Pq (yseq (n := n)) n := by
  rw [pair_prod (fun a => (X - C a : (LaurentPoly n)[X])), Pq_fin]
  apply Finset.prod_congr rfl; intro i _
  have h := congrArg C (lX_inv i)
  rw [map_mul, map_one] at h
  simp only [yv, map_add]
  linear_combination h

noncomputable def EE (j : ℕ) : LaurentPoly n := resGLtoSp n (MvPolynomial.esymm (Fin (2 * n)) ℤ j)

lemma neg_esymm (j : ℕ) :
    MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPoly n)) (fun k => - zz k)
      (MvPolynomial.esymm (Fin (2 * n)) ℤ j) = (-1) ^ j * EE j := by
  rw [EE, res_eq, MvPolynomial.esymm, map_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro t ht
  rw [Finset.mem_powersetCard] at ht
  rw [map_prod, MvPolynomial.eval₂_prod]
  simp only [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂_X]
  rw [Finset.prod_neg, ht.2]

lemma coeff_Pq_E (j : ℕ) (hj : j ≤ 2 * n) :
    (Pq (yseq (n := n)) n).coeff j = (-1) ^ j * EE j := by
  rw [Pq_symm _ _ _ hj, ← bridge2]
  have h := MvPolynomial.prod_X_add_C_coeff ℤ (Fin (2 * n)) (2 * n - j) (by simp)
  have h2 := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom (LaurentPoly n)) (fun k => - zz k)) h
  rw [← coeff_map, Polynomial.map_prod] at h2
  simp only [Polynomial.map_add, map_X, map_C, MvPolynomial.eval₂Hom_X', Fintype.card_fin,
    show 2 * n - (2 * n - j) = j by omega, neg_esymm, ← sub_eq_add_neg] at h2
  rw [← h2]
  congr 2
  funext k; rw [map_neg, sub_eq_add_neg]

end L2


section L3
open OMA.S_mo_50729

variable {n : ℕ}

lemma denomV : weylDenom n = (∏ i, dv i) * Dn (fun i : Fin n => yv i) 0 := by
  rw [weylDenom, alt_pos _ rho_pos, Dn]
  congr 2
  refine Matrix.ext fun i j => ?_
  simp only [of_apply, rhoC, Int.toNat_natCast]
  congr 1; simp <;> omega

lemma VDn : Dn (fun i : Fin n => yv i) 0
    = ∏ a : Fin n, ∏ b ∈ univ.filter (fun b => a < b), (yv a - yv b) := by
  rw [← detS, Dn]
  congr 1

lemma fw_pos (k : ℕ) (j : Fin n) : 0 < (fundWeight n k + rhoC n) j := by
  have := rho_pos j
  simp only [Pi.add_apply, fundWeight]; split_ifs <;> omega

theorem part4a (k : ℕ) (hk : k ≤ n) :
    weylDenom n * (EE k - if 2 ≤ k then EE (k - 2) else 0)
      = alternator (fundWeight n k + rhoC n) := by
  rw [alt_pos _ (fw_pos k)]
  have hD : det (of fun i j : Fin n => ev (((fundWeight n k + rhoC n) j).toNat - 1) (yv i))
      = Dn (fun i : Fin n => yv i) k := by
    rw [Dn]; congr 1
    refine Matrix.ext fun i j => ?_
    simp only [of_apply, Pi.add_apply, fundWeight, rhoC]
    congr 1
    split_ifs <;> omega
  rw [hD, part4gen (fun i : Fin n => yv i) yseq yseq_fin k hk, denomV, VDn, coeff_Aq,
    coeff_Pq_E k (by omega)]
  have h1 : ((-1 : LaurentPoly n) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_pow]; simp
  split_ifs with h2
  · rw [coeff_Pq_E (k - 2) (by omega)]
    have h3 : ((-1 : LaurentPoly n) ^ k) * (-1) ^ (k - 2) = 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      rw [show k' + 2 - 2 = k' by omega, pow_add, mul_comm, ← mul_assoc, ← mul_pow]; simp
    linear_combination (-(∏ i, dv i) * (∏ a : Fin n, ∏ b ∈ univ.filter (fun b => a < b),
      (yv a - yv b))) * (EE (n := n) k * h1 - EE (n := n) (k - 2) * h3)
  · linear_combination (-(∏ i, dv i) * (∏ a : Fin n, ∏ b ∈ univ.filter (fun b => a < b),
      (yv a - yv b))) * EE (n := n) k * h1

theorem part4b (k : ℕ) (hk : k ≤ n) :
    weylDenom n * EE k
      = ∑ j ∈ range (k / 2 + 1), alternator (fundWeight n (k - 2 * j) + rhoC n) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have ha := part4a k hk
    by_cases h2 : 2 ≤ k
    · rw [if_pos h2] at ha
      have ih2 := ih (k - 2) (by omega) (by omega)
      have e : k / 2 + 1 = ((k - 2) / 2 + 1) + 1 := by omega
      rw [e, Finset.sum_range_succ']
      simp only [Nat.mul_zero, Nat.sub_zero]
      rw [← ha]
      have : ∑ j ∈ range ((k - 2) / 2 + 1), alternator (fundWeight n (k - 2 * (j + 1)) + rhoC n)
          = ∑ j ∈ range ((k - 2) / 2 + 1), alternator (fundWeight n (k - 2 - 2 * j) + rhoC n) := by
        apply Finset.sum_congr rfl; intro j _; congr 3; omega
      rw [this, ← ih2]; ring
    · rw [if_neg h2, sub_zero] at ha
      have e : k / 2 + 1 = 1 := by omega
      rw [e, Finset.sum_range_one, ha]; simp

lemma fw_inj (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (h : fundWeight n a = fundWeight n b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := congrFun h ⟨a, by omega⟩
    simp [fundWeight] at this; omega
  · have := congrFun h ⟨b, by omega⟩
    simp [fundWeight] at this; omega

lemma fw_dom (a : ℕ) : IsDominant (fundWeight n a) := by
  constructor
  · intro i; simp only [fundWeight]; split_ifs <;> omega
  · intro i j hij; simp only [fundWeight]
    have : (i : ℕ) < j := hij
    split_ifs <;> omega

theorem part4c (k : ℕ) (hk : k ≤ n) :
    (∑ ν ∈ (weylDenom n * EE k).coeff.support.filter IsStrictlyDominant,
        (weylDenom n * EE k).coeff ν) = ((k / 2 + 1 : ℕ) : ℤ) := by
  set S := (range (k / 2 + 1)).image (fun j => fundWeight n (k - 2 * j))
  have hinj : Set.InjOn (fun j => fundWeight n (k - 2 * j)) (range (k / 2 + 1)) := by
    intro j1 h1 j2 h2 h
    simp at h1 h2
    have := fw_inj (n := n) _ _ (by omega) (by omega) h
    omega
  have hS : ∀ μ ∈ S, IsDominant μ := by
    intro μ hμ; simp only [S, Finset.mem_image] at hμ
    obtain ⟨j, _, rfl⟩ := hμ; exact fw_dom _
  have hχ : weylDenom n * EE k = ∑ μ ∈ S, (fun _ => (1 : ℤ)) μ • alternator (μ + rhoC n) := by
    rw [Finset.sum_image hinj, part4b k hk]; simp
  have := (part3b S (fun _ => 1) (EE k) hS hχ).2
  rw [← this, Finset.sum_const, Finset.card_image_of_injOn hinj, card_range]; simp

lemma sw_dom (m k : ℕ) : IsDominant (symWeight (m+1) k) := by
  constructor
  · intro i; simp only [symWeight]; split_ifs <;> omega
  · intro i j hij; simp only [symWeight]
    have : (i : ℕ) < j := hij
    split_ifs <;> omega

lemma sw_pos (m k : ℕ) (j : Fin (m+1)) : 0 < (symWeight (m+1) k + rhoC (m+1)) j := by
  have := rho_pos j
  simp only [Pi.add_apply, symWeight]; split_ifs <;> omega

theorem part5a (m k : ℕ) :
    weylDenom (m+1) * resGLtoSp (m+1) (hsymm (2 * (m+1)) k)
      = alternator (symWeight (m+1) k + rhoC (m+1)) := by
  set v : Fin (m+1) → LaurentPoly (m+1) := fun i => yseq (n := m+1) i with hv
  have hvi : ∀ i, v i = yv i := fun i => yseq_fin i
  have hG := conv_unique (fun a => (Pq (yseq (n := m+1)) (m+1)).coeff a)
    (fun k => Phi v (ev (m + k) (X : (LaurentPoly (m+1))[X])))
    (fun k => resGLtoSp (m+1) (hsymm (2 * (m+1)) k)) (det (Bm v)) (Pq_zero_coeff _ _)
    (fun k => Phi_conv (yseq (n := m+1)) k)
    (fun k => by
      have := hs_conv (2 * (m+1)) (zz (n := m+1)) k
      rw [bridge1] at this
      simp only [res_eq]; exact this) k
  have hW : weylDenom (m+1) = (∏ i, dv i) * det (Bm v) := by
    rw [weylDenom, alt_pos _ rho_pos]
    congr 2
    refine Matrix.ext fun i j => ?_
    simp only [Bm, of_apply, rhoC, Int.toNat_natCast, hvi]
    congr 1; omega
  have hA : det (of fun i j : Fin (m+1) => ev (((symWeight (m+1) k + rhoC (m+1)) j).toNat - 1)
      (yv i)) = Phi v (ev (m + k) (X : (LaurentPoly (m+1))[X])) := by
    rw [Phi]; congr 1
    refine Matrix.ext fun i j => ?_
    rw [updateCol_apply]
    split_ifs with hj
    · subst hj
      simp only [of_apply, eval_evX, hvi, Pi.add_apply, symWeight, rhoC]
      congr 1; simp; omega
    · have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp only [of_apply, Bm, hvi, Pi.add_apply, symWeight, rhoC, if_neg this]
      congr 1; omega
  rw [alt_pos _ (sw_pos m k), hA, hG, hW]; ring

theorem part5b (m k : ℕ) :
    (∑ ν ∈ (weylDenom (m+1) * resGLtoSp (m+1) (hsymm (2 * (m+1)) k)).coeff.support.filter
          IsStrictlyDominant,
        (weylDenom (m+1) * resGLtoSp (m+1) (hsymm (2 * (m+1)) k)).coeff ν) = 1 := by
  have hS : ∀ μ ∈ ({symWeight (m+1) k} : Finset _), IsDominant μ := by
    intro μ hμ; rw [Finset.mem_singleton] at hμ; subst hμ; exact sw_dom m k
  have hχ : weylDenom (m+1) * resGLtoSp (m+1) (hsymm (2 * (m+1)) k)
      = ∑ μ ∈ ({symWeight (m+1) k} : Finset _), (fun _ => (1 : ℤ)) μ • alternator (μ + rhoC (m+1)) := by
    rw [Finset.sum_singleton, one_smul, part5a]
  have := (part3b _ (fun _ => 1) _ hS hχ).2
  rw [← this]; simp

end L3

theorem solMain : type_of% @OMA.S_mo_50729.main := by
  refine ⟨fun n f hf => part1 f hf, fun n ν => ⟨alt_det ν, denom_formula, fun w => alt_anti ν w⟩,
    fun n => ⟨fun ν ν' h h' => part3a ν ν' h h', fun S m χ hS hχ => part3b S m χ hS hχ⟩,
    fun n k hn hk => ⟨part4a k hk, part4b k hk, part4c k hk⟩, fun n k hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact ⟨part5a m k, part5b m k⟩

end X302C

theorem OMA.solution : type_of% @OMA.S_mo_50729.main := X302C.solMain
