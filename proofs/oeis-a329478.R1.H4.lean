import OMAReductions.R_oeis_a329478_R1

-- Step oeis-a329478.R1.H4: hypothesis H4 of reduction oeis-a329478.R1, S(p) = 0 mod p^2 for (-15/p) = -1.
-- Credit: @MK-Henry


/-! H4 of oeis-a329478.R1, part A: the Apéry recurrence for `beta` and its values modulo `p`. -/

namespace OMA.H4

open OMA.S_oeis_a329478

/-! ### The recurrence (Zeilberger certificate) -/

/-- The summand `C(n,k)^2 C(n+k,k)` as a rational number. -/
def Fq (n k : ℕ) : ℚ := ((n.choose k : ℕ) : ℚ) ^ 2 * ((n + k).choose k : ℕ)

/-- The polynomial part of the certificate. -/
def Qq (n k : ℕ) : ℚ := (k : ℚ) ^ 2 + 6 * k * n + 7 * k - 11 * (n : ℚ) ^ 2 - 37 * n - 30

/-- The certificate `G(n,k) = k Q(n,k) C(n+1,k-1)^2 C(n+k,k) / (n+1)`. -/
def Gq (n k : ℕ) : ℚ :=
  (k : ℚ) * Qq n k * (((n + 1).choose (k - 1) : ℕ) : ℚ) ^ 2 * ((n + k).choose k : ℕ) / ((n : ℚ) + 1)

lemma key_alg (N J u w c0 c1 c2 w1 w2 w1' : ℚ) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (h2 : (N + 2) * u = c2 * (J + 1)) (h1 : c1 * (J + 1) = u * (N + 1 - J))
    (h0 : c0 * (N + 1) = c1 * (N - J)) (hw1 : w * (N + J + 2) = w1 * (N + 1))
    (hw2 : w1 * (N + J + 3) = w2 * (N + 2)) (hw1' : (N + J + 2) * w = w1' * (J + 2)) :
    (N + 2) ^ 2 * (c2 ^ 2 * w2) - (11 * N ^ 2 + 33 * N + 25) * (c1 ^ 2 * w1)
        - (N + 1) ^ 2 * (c0 ^ 2 * w)
      = (J + 2) * ((J + 2) ^ 2 + 6 * (J + 2) * N + 7 * (J + 2) - 11 * N ^ 2 - 37 * N - 30)
            * c1 ^ 2 * w1' / (N + 1)
        - (J + 1) * ((J + 1) ^ 2 + 6 * (J + 1) * N + 7 * (J + 1) - 11 * N ^ 2 - 37 * N - 30)
            * u ^ 2 * w / (N + 1) := by
  have hJ1 : J + 1 ≠ 0 := by intro h; linarith
  have hJ2 : J + 2 ≠ 0 := by intro h; linarith
  have hN1 : N + 1 ≠ 0 := by intro h; linarith
  have hN2 : N + 2 ≠ 0 := by intro h; linarith
  have e2 : c2 = (N + 2) * u / (J + 1) := by rw [eq_div_iff hJ1]; exact h2.symm
  have e1 : c1 = u * (N + 1 - J) / (J + 1) := by rw [eq_div_iff hJ1]; exact h1
  have e0 : c0 = c1 * (N - J) / (N + 1) := by rw [eq_div_iff hN1]; exact h0
  have ew1 : w1 = w * (N + J + 2) / (N + 1) := by rw [eq_div_iff hN1]; exact hw1.symm
  have ew2 : w2 = w1 * (N + J + 3) / (N + 2) := by rw [eq_div_iff hN2]; exact hw2.symm
  have ew1' : w1' = (N + J + 2) * w / (J + 2) := by rw [eq_div_iff hJ2]; exact hw1'.symm
  subst e0 ew2
  subst e1 e2 ew1 ew1'
  field_simp
  ring

lemma local_id (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * Fq (n + 2) k - (11 * (n : ℚ) ^ 2 + 33 * n + 25) * Fq (n + 1) k
        - ((n : ℚ) + 1) ^ 2 * Fq n k
      = Gq n (k + 1) - Gq n k := by
  rcases k with _ | j
  · have hN1 : (n : ℚ) + 1 ≠ 0 := by positivity
    simp [Fq, Gq, Qq]
    field_simp
    ring
  · have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    have r2 : ((n : ℚ) + 2) * (((n + 1).choose j : ℕ) : ℚ)
        = (((n + 2).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) := by
      have h : (n + 2) * (n + 1).choose j = (n + 2).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq (n + 1) j
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have r1 : (((n + 1).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1)
        = (((n + 1).choose j : ℕ) : ℚ) * ((n : ℚ) + 1 - j) := by
      by_cases hjn : j ≤ n + 1
      · have h := Nat.choose_succ_right_eq (n + 1) j
        have h' := congrArg (Nat.cast : ℕ → ℚ) h
        push_cast [Nat.cast_sub hjn] at h'
        linear_combination h'
      · rw [Nat.choose_eq_zero_of_lt (show n + 1 < j + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n + 1 < j by omega)]
        simp
    have r0 : (((n).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 1)
        = (((n + 1).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) - j) := by
      by_cases hjn : j ≤ n
      · have h := Nat.choose_mul_succ_eq n (j + 1)
        rw [show n + 1 - (j + 1) = n - j by omega] at h
        have h' := congrArg (Nat.cast : ℕ → ℚ) h
        push_cast [Nat.cast_sub hjn] at h'
        linear_combination h'
      · rw [Nat.choose_eq_zero_of_lt (show n < j + 1 by omega),
          Nat.choose_eq_zero_of_lt (show n + 1 < j + 1 by omega)]
        simp
    have rw1 : (((n + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + j + 2)
        = (((n + 1 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 1) := by
      have h := Nat.choose_mul_succ_eq (n + (j + 1)) (j + 1)
      rw [show n + (j + 1) + 1 - (j + 1) = n + 1 by omega,
        show n + (j + 1) + 1 = n + 1 + (j + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have rw2 : (((n + 1 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + j + 3)
        = (((n + 2 + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((n : ℚ) + 2) := by
      have h := Nat.choose_mul_succ_eq (n + 1 + (j + 1)) (j + 1)
      rw [show n + 1 + (j + 1) + 1 - (j + 1) = n + 2 by omega,
        show n + 1 + (j + 1) + 1 = n + 2 + (j + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have rw1' : ((n : ℚ) + j + 2) * (((n + (j + 1)).choose (j + 1) : ℕ) : ℚ)
        = (((n + (j + 1 + 1)).choose (j + 1 + 1) : ℕ) : ℚ) * ((j : ℚ) + 2) := by
      have h := Nat.add_one_mul_choose_eq (n + (j + 1)) (j + 1)
      rw [show n + (j + 1) + 1 = n + (j + 1 + 1) by omega] at h
      have h' := congrArg (Nat.cast : ℕ → ℚ) h
      push_cast at h'
      linear_combination h'
    have K := key_alg (n : ℚ) (j : ℚ) _ _ _ _ _ _ _ _ hn hj r2 r1 r0 rw1 rw2 rw1'
    simp only [Fq, Gq, Qq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linear_combination K

lemma beta_q (m M : ℕ) (h : m ≤ M) :
    ((beta m : ℤ) : ℚ) = ∑ k ∈ Finset.range (M + 1), Fq m k := by
  have e : ((beta m : ℤ) : ℚ) = ∑ k ∈ Finset.range (m + 1), Fq m k := by
    simp only [beta, Fq, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  rw [e]
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    simp [Fq, Nat.choose_eq_zero_of_lt (show m < k by omega)]

/-- Apéry-Rekursion für A005258. -/
theorem beta_rec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * beta (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * beta (n + 1) + ((n : ℤ) + 1) ^ 2 * beta n := by
  have key : ((n : ℚ) + 2) ^ 2 * ((beta (n + 2) : ℤ) : ℚ)
      = (11 * (n : ℚ) ^ 2 + 33 * n + 25) * ((beta (n + 1) : ℤ) : ℚ)
        + ((n : ℚ) + 1) ^ 2 * ((beta n : ℤ) : ℚ) := by
    rw [beta_q (n + 2) (n + 2) le_rfl, beta_q (n + 1) (n + 2) (by omega),
      beta_q n (n + 2) (by omega)]
    have hs : ∑ k ∈ Finset.range (n + 2 + 1), (((n : ℚ) + 2) ^ 2 * Fq (n + 2) k
        - (11 * (n : ℚ) ^ 2 + 33 * n + 25) * Fq (n + 1) k - ((n : ℚ) + 1) ^ 2 * Fq n k)
        = Gq n (n + 2 + 1) - Gq n 0 := by
      rw [← Finset.sum_range_sub (Gq n) (n + 2 + 1)]
      exact Finset.sum_congr rfl (fun k _ => local_id n k)
    have hG0 : Gq n 0 = 0 := by unfold Gq; simp
    have hc : (n + 1).choose (n + 2 + 1 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hG3 : Gq n (n + 2 + 1) = 0 := by unfold Gq; rw [hc]; simp
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hG0, hG3] at hs
    linear_combination hs
  exact_mod_cast key

theorem beta_zero : beta 0 = 1 := by
  simp [beta]

theorem beta_one : beta 1 = 3 := by
  simp [beta, Finset.sum_range_succ]

/-! ### Values modulo a prime -/

lemma beta_zmod (p m : ℕ) : ((beta m : ℤ) : ZMod p)
    = ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : ZMod p) ^ 2 * ((m + j).choose j : ℕ) := by
  simp only [beta, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]

lemma luc (p a b : ℕ) [Fact p.Prime] :
    (((p * a).choose (p * b) : ℕ) : ZMod p) = ((a.choose b : ℕ) : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_mul_mul_modEq_choose_nat

theorem beta_pred_prime (p : ℕ) (hp : p.Prime) : ((beta (p - 1) : ℤ) : ZMod p) = 1 := by
  rw [beta_zmod]
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range (p - 1 + 1) := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    simp [hx]
  rw [← Finset.sum_subset hsub ?_]
  · simp
  · intro j hj hj0
    simp only [Finset.mem_range, Finset.mem_singleton] at hj hj0
    have hp2 := hp.two_le
    have hd : p ∣ (p - 1 + j).choose j := hp.dvd_choose (by omega) (by omega) (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    ring

theorem beta_prime (p : ℕ) (hp : p.Prime) : ((beta p : ℤ) : ZMod p) = 3 := by
  haveI := Fact.mk hp
  rw [beta_zmod]
  have hp0 := hp.ne_zero
  have hsub : ({0, p} : Finset ℕ) ⊆ Finset.range (p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub ?_]
  · have h21 : (((p + p).choose p : ℕ) : ZMod p) = 2 := by
      have h := luc p 2 1
      rw [mul_one, mul_two] at h
      rw [h]
      simp
    have hn1 : (0 : ℕ) ∉ ({p} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    simp only [Finset.sum_insert hn1, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.choose_self, add_zero, Nat.cast_one, one_pow, mul_one,
      one_mul, h21]
    norm_num
  · intro j hj hjs
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hj hjs
    have hd : p ∣ p.choose j := hp.dvd_choose_self hjs.1 (by omega)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]
    ring

theorem beta_two_prime (p : ℕ) (hp : p.Prime) : ((beta (2 * p) : ℤ) : ZMod p) = 19 := by
  haveI := Fact.mk hp
  rw [beta_zmod]
  have hp0 := hp.ne_zero
  have hsub : ({0, p, 2 * p} : Finset ℕ) ⊆ Finset.range (2 * p + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub ?_]
  · have h21 : (((2 * p).choose p : ℕ) : ZMod p) = 2 := by
      have h := luc p 2 1
      rw [mul_one, mul_comm p 2] at h
      rw [h]
      simp
    have h31 : (((2 * p + p).choose p : ℕ) : ZMod p) = 3 := by
      have h := luc p 3 1
      rw [mul_one, show p * 3 = 2 * p + p by ring] at h
      rw [h]
      simp
    have h42 : (((2 * p + 2 * p).choose (2 * p) : ℕ) : ZMod p) = 6 := by
      have h := luc p 4 2
      rw [show p * 4 = 2 * p + 2 * p by ring, show p * 2 = 2 * p by ring] at h
      rw [h, show Nat.choose 4 2 = 6 from rfl]
      simp
    have hn1 : (0 : ℕ) ∉ ({p, 2 * p} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    have hn2 : p ∉ ({2 * p} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    simp only [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    rw [h21, h31, h42]
    simp only [Nat.choose_zero_right, Nat.choose_self, add_zero, Nat.cast_one, one_pow, mul_one,
      one_mul]
    norm_num
  · intro x hx hxs
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hxs
    have hmod : x % p ≠ 0 := by
      intro h0
      have h1 := Nat.mod_add_div x p
      rw [h0, zero_add] at h1
      have h2 : x / p < 3 := Nat.div_lt_of_lt_mul (by omega)
      obtain ⟨hx0, hxp, hx2⟩ := hxs
      generalize x / p = q at h1 h2
      interval_cases q <;> omega
    have hL := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * p) (k := x) (p := p)
    rw [show 2 * p % p = 0 by simp, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hmod),
      zero_mul] at hL
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hL]
    simp

end OMA.H4


/-! H4 of oeis-a329478.R1, part B: derivations and central trinomial coefficients. -/

namespace OMA.H4

section Core

variable {A : Type*} [CommRing A]

/-- An additive map with the Leibniz rule. -/
def IsDer (D : A →+ A) : Prop := ∀ a b, D (a * b) = a * D b + D a * b

lemma IsDer.one {D : A →+ A} (hD : IsDer D) : D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, mul_one] at h
  linear_combination -h

lemma IsDer.natCast {D : A →+ A} (hD : IsDer D) (n : ℕ) : D (n : A) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, hD.one, add_zero]

lemma IsDer.ofNat {D : A →+ A} (hD : IsDer D) (n : ℕ) [n.AtLeastTwo] :
    D (no_index (OfNat.ofNat n) : A) = 0 := by
  rw [← Nat.cast_ofNat]; exact hD.natCast n

lemma IsDer.natCast_mul {D : A →+ A} (hD : IsDer D) (n : ℕ) (a : A) : D ((n : A) * a) = (n : A) * D a := by
  rw [hD, hD.natCast]; ring

lemma IsDer.sq {D : A →+ A} (hD : IsDer D) (a : A) : D (a ^ 2) = 2 * a * D a := by
  rw [pow_two, hD]; ring

end Core

section Trinomial

open Polynomial

variable {R : Type*} [CommRing R]

/-- The central trinomial coefficient: the coefficient of `X^n` in `(X^2 + β X + γ)^n`. -/
noncomputable def Tc (β γ : R) (n : ℕ) : R := ((X ^ 2 + C β * X + C γ : R[X]) ^ n).coeff n

lemma Tc_zero (β γ : R) : Tc β γ 0 = 1 := by simp [Tc]

lemma Tc_one (β γ : R) : Tc β γ 1 = β := by
  simp [Tc, coeff_X, coeff_C, coeff_X_pow]

lemma Tc_rec (β γ : R) (k : ℕ) :
    ((k : R) + 2) * Tc β γ (k + 2) - (2 * (k : R) + 3) * β * Tc β γ (k + 1)
      + ((k : R) + 1) * (β ^ 2 - 4 * γ) * Tc β γ k = 0 := by
  set F : R[X] := X ^ 2 + C β * X + C γ with hF
  set G : R[X] := F ^ (k + 1) * (X ^ 2 - C γ) with hG
  have hd : derivative G
      = (((k + 1 : ℕ) : R[X]) * F ^ k * (2 * X + C β)) * (X ^ 2 - C γ) + F ^ (k + 1) * (2 * X) := by
    rw [hG, derivative_mul, derivative_pow, hF]
    simp only [derivative_sub, derivative_add, derivative_X_pow, derivative_mul, derivative_X,
      derivative_C, Nat.add_sub_cancel]
    simp only [map_add, map_one, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have key : X * derivative G - (((k + 2 : ℕ) : R[X])) * G
      = ((k + 2 : ℕ) : R[X]) * F ^ (k + 2) - (C ((2 * (k : R) + 3) * β)) * (X * F ^ (k + 1))
        + C (((k : R) + 1) * (β ^ 2 - 4 * γ)) * (X ^ 2 * F ^ k) := by
    rw [hd, hG]
    simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_natCast, map_one, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat]
    rw [hF]
    ring
  have hc := congrArg (fun q : R[X] => q.coeff (k + 2)) key
  have c1 : (X * derivative G).coeff (k + 2) = G.coeff (k + 2) * (((k + 1 : ℕ) : R) + 1) := by
    rw [show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, coeff_derivative]
  have c2 : (((k + 2 : ℕ) : R[X]) * G).coeff (k + 2) = ((k + 2 : ℕ) : R) * G.coeff (k + 2) :=
    coeff_natCast_mul
  have c3 : (((k + 2 : ℕ) : R[X]) * F ^ (k + 2)).coeff (k + 2) = ((k + 2 : ℕ) : R) * Tc β γ (k + 2) := by
    rw [coeff_natCast_mul, Tc, ← hF]
  have c4 : (C ((2 * (k : R) + 3) * β) * (X * F ^ (k + 1))).coeff (k + 2)
      = ((2 * (k : R) + 3) * β) * Tc β γ (k + 1) := by
    rw [coeff_C_mul, show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul, Tc, ← hF]
  have c5 : (C (((k : R) + 1) * (β ^ 2 - 4 * γ)) * (X ^ 2 * F ^ k)).coeff (k + 2)
      = (((k : R) + 1) * (β ^ 2 - 4 * γ)) * Tc β γ k := by
    rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show k + 2 - 2 = k by omega, Tc, ← hF]
  simp only [coeff_sub, coeff_add] at hc
  rw [c1, c2, c3, c4, c5] at hc
  push_cast at hc
  linear_combination -hc

lemma Tc_map {S : Type*} [CommRing S] (f : R →+* S) (β γ : R) (n : ℕ) :
    f (Tc β γ n) = Tc (f β) (f γ) n := by
  simp only [Tc]
  rw [← coeff_map]
  simp [Polynomial.map_pow]

lemma Tc_scale (l β γ : R) (n : ℕ) : l ^ n * Tc (l * β) (l ^ 2 * γ) n = l ^ (2 * n) * Tc β γ n := by
  have h1 : (X ^ 2 + C (l * β) * X + C (l ^ 2 * γ) : R[X]).comp (C l * X)
      = C (l ^ 2) * (X ^ 2 + C β * X + C γ) := by
    simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp, map_mul, map_pow]
    ring
  have h2 : ((X ^ 2 + C (l * β) * X + C (l ^ 2 * γ) : R[X]) ^ n).comp (C l * X)
      = C (l ^ (2 * n)) * (X ^ 2 + C β * X + C γ) ^ n := by
    rw [pow_comp, h1, mul_pow, ← map_pow, ← pow_mul]
  have h3 := congrArg (fun q : R[X] => q.coeff n) h2
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at h3
  rw [Tc, Tc]
  linear_combination h3

lemma Tc_two (β γ : R) : 2 * Tc β γ 2 = 2 * (β ^ 2 + 2 * γ) := by
  have h := Tc_rec β γ 0
  rw [Tc_one, Tc_zero] at h
  push_cast at h
  linear_combination h

variable [IsDomain R] [CharZero R]

/-- The derivative of `Tc β γ (n+1)` along a derivation. -/
lemma Tc_der {D : R →+ R} (hD : IsDer D) (β γ : R) (n : ℕ) :
    2 * γ * D (Tc β γ (n + 1))
      = ((n : R) + 1) * (D γ * Tc β γ (n + 1) + (2 * γ * D β - β * D γ) * Tc β γ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp only [zero_add, Tc_one, Tc_zero, Nat.cast_zero]
      ring
    · have h2 : Tc β γ 2 = β ^ 2 + 2 * γ := by
        have h := Tc_two β γ
        exact mul_left_cancel₀ (two_ne_zero) h
      have hd2 : D (β ^ 2 + 2 * γ) = 2 * β * D β + 2 * D γ := by
        rw [map_add, hD.sq, hD, hD.ofNat]; ring
      simp only [zero_add, Nat.reduceAdd, h2, Tc_one, hd2, Nat.cast_one]
      ring
    · have P1 := ih n (by omega)
      have P2 := ih (n + 1) (by omega)
      have r0 := Tc_rec β γ n
      have r1 := Tc_rec β γ (n + 1)
      set a0 := Tc β γ n
      set a1 := Tc β γ (n + 1)
      set a2 := Tc β γ (n + 1 + 1)
      set a3 := Tc β γ (n + 1 + 1 + 1)
      have e1 : (((n + 3 : ℕ) : R)) * a3
          = (((2 * n + 5 : ℕ) : R)) * (β * a2) - (((n + 2 : ℕ) : R)) * ((β * β - 4 * γ) * a1) := by
        push_cast at r1 ⊢
        linear_combination r1
      have e2 := congrArg D e1
      have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
      simp only [h', map_sub, hD.natCast, hD.ofNat] at e2
      have key : (((n : R) + 3)) * (2 * γ * D a3)
          = ((n : R) + 3) * ((((n + 1 + 1 : ℕ) : R) + 1) * (D γ * a3 + (2 * γ * D β - β * D γ) * a2)) := by
        push_cast at e2 r0 r1 P2 ⊢
        linear_combination (2 * γ) * e2 + (2 * (n : R) + 5) * β * P2
          - ((n : R) + 2) * (β * β - 4 * γ) * P1
          - ((n : R) + 2) * (2 * γ * D β - β * D γ) * r0
          - ((n : R) + 3) * D γ * r1
      have hn : ((n : R) + 3) ≠ 0 := by
        have : ((n + 3 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at this
        exact this
      exact mul_left_cancel₀ hn key

end Trinomial

end OMA.H4


/-! H4 of oeis-a329478.R1, part C: the kernel identity and the truncated sum. -/

namespace OMA.H4

section Kern

variable {R : Type*} [CommRing R]

lemma IsDer.pow' {D : R →+ R} (hD : IsDer D) (a : R) (k : ℕ) : D (a ^ k) = (k : R) * a ^ (k - 1) * D a := by
  induction k with
  | zero => simp [hD.one]
  | succ k ih =>
    rw [pow_succ, hD, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- `φ(t) = 1 - 11 t - t²`. -/
def phi (t : R) : R := 1 - 11 * t - t ^ 2

/-- `e = 1 + y X`. -/
def ee (X y : R) : R := 1 + y * X

/-- The numerator of `b`. -/
def bh (X y : R) : R := (X + y) * (1 - y * X) - 22 * y * X

/-- The numerator of `c`. -/
def ch (X y : R) : R := y * X * phi X * phi y

/-- The operator `e^(m+2) L (e^(-m) f)`, written without denominators. -/
def Lt (D : R →+ R) (X y m f : R) : R :=
  phi X * (ee X y ^ 2 * (X * D (X * D f)) - 2 * m * y * X * ee X y * (X * D f)
      + (m ^ 2 * y ^ 2 * X ^ 2 - m * y * X) * f)
    - (11 * X + 2 * X ^ 2) * (ee X y ^ 2 * (X * D f) - m * y * X * ee X y * f)
    - (3 * X + X ^ 2) * ee X y ^ 2 * f

set_option maxHeartbeats 0 in
/-- The algebraic heart: a linear combination of the four relations. -/
lemma stern_alg (X y nn a b0 T2 U V W : R)
    (E0 : 2 * ch X y * U = (nn + 1) * (y * (1 - 22 * X - 3 * X ^ 2) * phi y * a
      + (2 * ch X y * (1 - 2 * X * y - y ^ 2 - 22 * y) - bh X y * (y * (1 - 22 * X - 3 * X ^ 2) * phi y)) * b0))
    (E1 : 2 * ch X y * (bh X y ^ 2 - 4 * ch X y) * W
      = nn * (y * (1 - 22 * X - 3 * X ^ 2) * phi y) * (bh X y ^ 2 - 4 * ch X y) * b0
        + (2 * ch X y * (1 - 2 * X * y - y ^ 2 - 22 * y) - bh X y * (y * (1 - 22 * X - 3 * X ^ 2) * phi y))
          * ((2 * nn + 1) * bh X y * b0 - (nn + 1) * a))
    (E2 : 2 * (y * (1 - 22 * X - 3 * X ^ 2) * phi y) * U + 2 * ch X y * V
      = (nn + 1) * (y * (-22 - 6 * X) * phi y * a + y * (1 - 22 * X - 3 * X ^ 2) * phi y * U
        + (y * (1 - 22 * X - 3 * X ^ 2) * phi y * (1 - 2 * X * y - y ^ 2 - 22 * y) + 2 * ch X y * (-2 * y)
            - bh X y * (y * (-22 - 6 * X) * phi y)) * b0
        + (2 * ch X y * (1 - 2 * X * y - y ^ 2 - 22 * y) - bh X y * (y * (1 - 22 * X - 3 * X ^ 2) * phi y)) * W))
    (E3 : (nn + 2) * T2 = (2 * nn + 3) * bh X y * a - (nn + 1) * (bh X y ^ 2 - 4 * ch X y) * b0) :
    4 * ch X y ^ 2 * (bh X y ^ 2 - 4 * ch X y)
      * ((phi X * (ee X y ^ 2 * (X * (X * V + U)) - 2 * (2 * nn + 3) * y * X * ee X y * (X * U)
            + ((2 * nn + 3) ^ 2 * y ^ 2 * X ^ 2 - (2 * nn + 3) * y * X) * a)
          - (11 * X + 2 * X ^ 2) * (ee X y ^ 2 * (X * U) - (2 * nn + 3) * y * X * ee X y * a)
          - (3 * X + X ^ 2) * ee X y ^ 2 * a)
        - -X * ((nn + 2) ^ 2 * T2 + (11 * (nn + 1) ^ 2 + 11 * (nn + 1) + 3) * ee X y ^ 2 * a
            - (nn + 1) ^ 2 * ee X y ^ 4 * b0)) = 0 := by
  simp only [bh, ch, phi, ee] at *
  linear_combination (X^2*y*(-X + y)^2*(X*y + 1)^3*(X^2 + 11*X - 1)*(y^2 + 11*y - 1)*(5*X^3*nn*y + 9*X^3*y + 66*X^2*nn*y - 3*X^2*nn + 110*X^2*y - 3*X^2 - 7*X*nn*y - 22*X*nn - 11*X*y - 22*X + nn + 1)) * E0
    + (-X^2*y*(-X + y)*(X^2 + 1)*(nn + 1)*(X*y + 1)^3*(X^2 + 11*X - 1)*(y^2 + 11*y - 1)) * E1
    + (-2*X^3*y*(-X + y)^2*(X*y + 1)^4*(X^2 + 11*X - 1)^2*(y^2 + 11*y - 1)) * E2
    + (4*X^3*y^2*(-X + y)^2*(nn + 2)*(X*y + 1)^2*(X^2 + 11*X - 1)^2*(y^2 + 11*y - 1)^2) * E3

lemma Tc_der' [IsDomain R] [CharZero R] {D : R →+ R} (hD : IsDer D) (β γ : R) (n : ℕ) :
    2 * γ * (β ^ 2 - 4 * γ) * D (Tc β γ n)
      = (n : R) * D γ * (β ^ 2 - 4 * γ) * Tc β γ n
        + (2 * γ * D β - β * D γ) * ((2 * (n : R) + 1) * β * Tc β γ n - ((n : R) + 1) * Tc β γ (n + 1)) := by
  rcases n with _ | m
  · simp only [Tc_zero, Tc_one, hD.one, zero_add, Nat.cast_zero]
    ring
  · have P := Tc_der hD β γ m
    have r := Tc_rec β γ m
    push_cast
    linear_combination (β ^ 2 - 4 * γ) * P + (2 * γ * D β - β * D γ) * r

lemma Tc_der2 [IsDomain R] [CharZero R] {D : R →+ R} (hD : IsDer D) (β γ : R) (n : ℕ) :
    2 * D γ * D (Tc β γ (n + 1)) + 2 * γ * D (D (Tc β γ (n + 1)))
      = ((n : R) + 1) * (D (D γ) * Tc β γ (n + 1) + D γ * D (Tc β γ (n + 1))
        + (D γ * D β + 2 * γ * D (D β) - β * D (D γ)) * Tc β γ n
        + (2 * γ * D β - β * D γ) * D (Tc β γ n)) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  have e := congrArg D (Tc_der hD β γ n)
  simp only [h', map_add, map_sub, hD.natCast, hD.ofNat, hD.one] at e
  linear_combination e

/-- The kernel identity at index `n + 1`. -/
theorem stern_succ [IsDomain R] [CharZero R] {D : R →+ R} (hD : IsDer D) (X y : R) (hX : D X = 1)
    (hy : D y = 0) (hc : ch X y ≠ 0) (hΔ : bh X y ^ 2 - 4 * ch X y ≠ 0) (n : ℕ) :
    Lt D X y (2 * (n : R) + 3) (Tc (bh X y) (ch X y) (n + 1))
      = -X * (((n : R) + 2) ^ 2 * Tc (bh X y) (ch X y) (n + 2)
          + (11 * ((n : R) + 1) ^ 2 + 11 * ((n : R) + 1) + 3) * ee X y ^ 2 * Tc (bh X y) (ch X y) (n + 1)
          - ((n : R) + 1) ^ 2 * ee X y ^ 4 * Tc (bh X y) (ch X y) n) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  have hdb : D (bh X y) = 1 - 2 * X * y - y ^ 2 - 22 * y := by
    unfold bh
    simp only [map_add, map_sub, h', hX, hy, hD.ofNat, hD.one]
    ring
  have hphiy : D (phi y) = 0 := by
    unfold phi
    simp only [map_sub, h', hD.pow', hy, hD.ofNat, hD.one]
    ring
  have hphiX : D (phi X) = -11 - 2 * X := by
    unfold phi
    simp only [map_sub, h', hD.pow', hX, hD.ofNat, hD.one, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have hdc : D (ch X y) = y * (1 - 22 * X - 3 * X ^ 2) * phi y := by
    unfold ch
    simp only [h', hX, hy, hphiy, hphiX]
    unfold phi
    ring
  have hddb : D (1 - 2 * X * y - y ^ 2 - 22 * y) = -2 * y := by
    simp only [map_sub, h', hD.pow', hX, hy, hD.ofNat, hD.one]
    ring
  have hddc : D (y * (1 - 22 * X - 3 * X ^ 2) * phi y) = y * (-22 - 6 * X) * phi y := by
    simp only [map_sub, h', hD.pow', hX, hy, hphiy, hD.ofNat, hD.one, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have E0 := Tc_der hD (bh X y) (ch X y) n
  have E1 := Tc_der' hD (bh X y) (ch X y) n
  have E2 := Tc_der2 hD (bh X y) (ch X y) n
  have E3 := Tc_rec (bh X y) (ch X y) n
  rw [hdb, hdc] at E0 E1
  rw [hdb, hdc, hddb, hddc] at E2
  have hθ : D (X * D (Tc (bh X y) (ch X y) (n + 1)))
      = X * D (D (Tc (bh X y) (ch X y) (n + 1))) + D (Tc (bh X y) (ch X y) (n + 1)) := by
    rw [h', hX]; ring
  have key := stern_alg X y (n : R) (Tc (bh X y) (ch X y) (n + 1)) (Tc (bh X y) (ch X y) n)
    (Tc (bh X y) (ch X y) (n + 2)) (D (Tc (bh X y) (ch X y) (n + 1)))
    (D (D (Tc (bh X y) (ch X y) (n + 1)))) (D (Tc (bh X y) (ch X y) n))
    (by linear_combination E0) (by linear_combination E1) (by linear_combination E2)
    (by linear_combination E3)
  have hne : 4 * ch X y ^ 2 * (bh X y ^ 2 - 4 * ch X y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hΔ
  have h3 := (mul_eq_zero.mp key).resolve_left hne
  unfold Lt
  rw [hθ]
  linear_combination h3

/-- The kernel identity at index `0`. -/
theorem stern_zero {D : R →+ R} (hD : IsDer D) (X y : R) :
    Lt D X y 1 (Tc (bh X y) (ch X y) 0)
      = -X * (Tc (bh X y) (ch X y) 1 + 3 * ee X y ^ 2 * Tc (bh X y) (ch X y) 0) := by
  unfold Lt
  simp only [Tc_zero, Tc_one, hD.one, mul_zero, map_zero]
  unfold bh ee phi
  ring

/-- Multiplying by `e` shifts the parameter. -/
theorem Lt_mul_ee {D : R →+ R} (hD : IsDer D) (X y : R) (hX : D X = 1) (hy : D y = 0) (m f : R) :
    Lt D X y (m + 1) (ee X y * f) = ee X y * Lt D X y m f := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  have he : D (ee X y) = y := by
    unfold ee
    simp only [map_add, h', hX, hy, hD.one]
    ring
  have h1 : D (ee X y * f) = ee X y * D f + y * f := by rw [h', he]
  have h2 : D (X * D (ee X y * f)) = X * (ee X y * D (D f) + 2 * y * D f) + (ee X y * D f + y * f) := by
    rw [h1, h', hX, map_add, h', h', he, hy]; ring
  have h3 : D (X * D f) = X * D (D f) + D f := by rw [h', hX]; ring
  unfold Lt
  rw [h2, h1, h3]
  unfold ee phi
  ring

lemma Lt_add {D : R →+ R} (X y m f g : R) : Lt D X y m (f + g) = Lt D X y m f + Lt D X y m g := by
  unfold Lt
  simp only [map_add, mul_add]
  ring

lemma Lt_int_mul {D : R →+ R} (hD : IsDer D) (X y m : R) (z : ℤ) (f : R) :
    Lt D X y m ((z : R) * f) = (z : R) * Lt D X y m f := by
  have hz : ∀ g : R, D ((z : R) * g) = (z : R) * D g := by
    intro g
    have hzz : D (z : R) = 0 := by
      rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
      · simpa using hD.natCast k
      · rw [Int.cast_neg, map_neg, Int.cast_natCast, hD.natCast, neg_zero]
    rw [hD, hzz]; ring
  unfold Lt
  rw [hz, show X * ((z : R) * D f) = (z : R) * (X * D f) by ring, hz]
  ring

end Kern

end OMA.H4


/-! H4 of oeis-a329478.R1, part N: the truncated sum `N_M` and `Lt (2M-1) N_M`. -/

namespace OMA.H4

open Polynomial

section Summe

variable {R : Type*} [CommRing R]

/-- `N_M = Σ_{n<M} u_n T̂_n e^(2(M-1-n))`. -/
noncomputable def NN (u : ℕ → ℤ) (X y : R) (M : ℕ) : R :=
  ∑ n ∈ Finset.range M, ((u n : ℤ) : R) * Tc (bh X y) (ch X y) n * ee X y ^ (2 * (M - 1 - n))

lemma NN_succ (u : ℕ → ℤ) (X y : R) (M : ℕ) :
    NN u X y (M + 1) = ee X y ^ 2 * NN u X y M + ((u M : ℤ) : R) * Tc (bh X y) (ch X y) M := by
  unfold NN
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    rw [show 2 * (M + 1 - 1 - n) = 2 * (M - 1 - n) + 2 by omega, pow_add]
    ring
  · rw [show 2 * (M + 1 - 1 - M) = 0 by omega, pow_zero, mul_one]

lemma Lt_sq_ee {D : R →+ R} (hD : IsDer D) (X y : R) (hX : D X = 1) (hy : D y = 0) (m f : R) :
    Lt D X y (m + 1 + 1) (ee X y ^ 2 * f) = ee X y ^ 2 * Lt D X y m f := by
  rw [pow_two, mul_assoc, Lt_mul_ee hD X y hX hy, Lt_mul_ee hD X y hX hy, mul_assoc]

theorem Lt_NN [IsDomain R] [CharZero R] {D : R →+ R} (hD : IsDer D) (X y : R) (hX : D X = 1)
    (hy : D y = 0) (hc : ch X y ≠ 0) (hΔ : bh X y ^ 2 - 4 * ch X y ≠ 0) (u : ℕ → ℤ) (hu0 : u 0 = 1)
    (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (M : ℕ) :
    Lt D X y (2 * (M : R) + 1) (NN u X y (M + 1))
      = -X * ((M : R) + 1) ^ 2 * (((u (M + 1) : ℤ) : R) * ee X y ^ 2 * Tc (bh X y) (ch X y) M
          + ((u M : ℤ) : R) * Tc (bh X y) (ch X y) (M + 1)) := by
  induction M with
  | zero =>
    have h1 : NN u X y 1 = Tc (bh X y) (ch X y) 0 := by
      simp [NN, hu0]
    have h2 := stern_zero hD X y
    rw [h1]
    simp only [Nat.cast_zero, mul_zero, zero_add, hu0, hu1]
    rw [h2]
    push_cast
    ring
  | succ M ih =>
    have e1 : (2 * ((M + 1 : ℕ) : R) + 1) = (2 * (M : R) + 1) + 1 + 1 := by push_cast; ring
    have e2 : (2 * ((M + 1 : ℕ) : R) + 1) = 2 * (M : R) + 3 := by push_cast; ring
    have s1 : Lt D X y (2 * ((M + 1 : ℕ) : R) + 1) (ee X y ^ 2 * NN u X y (M + 1))
        = ee X y ^ 2 * Lt D X y (2 * (M : R) + 1) (NN u X y (M + 1)) := by
      rw [e1]; exact Lt_sq_ee hD X y hX hy _ _
    have s2 : Lt D X y (2 * ((M + 1 : ℕ) : R) + 1) (((u (M + 1) : ℤ) : R) * Tc (bh X y) (ch X y) (M + 1))
        = ((u (M + 1) : ℤ) : R) * Lt D X y (2 * (M : R) + 3) (Tc (bh X y) (ch X y) (M + 1)) := by
      rw [e2]; exact Lt_int_mul hD X y _ _ _
    rw [NN_succ, Lt_add, s1, s2, ih, stern_succ hD X y hX hy hc hΔ M]
    have hr := congrArg (Int.cast : ℤ → R) (hur M)
    simp only [show M + 1 + 1 = M + 2 from rfl]
    push_cast at hr ⊢
    linear_combination (X * ee X y ^ 2 * Tc (bh X y) (ch X y) (M + 1)) * hr

lemma Lt_map {R' : Type*} [CommRing R'] (Φ : R →+* R') {D : R →+ R} {D' : R' →+ R'}
    (hΦ : ∀ f, Φ (D f) = D' (Φ f)) (X y m f : R) :
    Φ (Lt D X y m f) = Lt D' (Φ X) (Φ y) (Φ m) (Φ f) := by
  unfold Lt phi ee
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, hΦ]

lemma bh_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (X y : R) : Φ (bh X y) = bh (Φ X) (Φ y) := by
  unfold bh
  simp only [map_sub, map_add, map_mul, map_ofNat, map_one]

lemma ch_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (X y : R) : Φ (ch X y) = ch (Φ X) (Φ y) := by
  unfold ch phi
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_one]

lemma ee_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (X y : R) : Φ (ee X y) = ee (Φ X) (Φ y) := by
  unfold ee
  simp only [map_add, map_mul, map_one]

lemma NN_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (u : ℕ → ℤ) (X y : R) (M : ℕ) :
    Φ (NN u X y M) = NN u (Φ X) (Φ y) M := by
  unfold NN
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [map_mul, map_pow, map_intCast, Tc_map, bh_map, ch_map, ee_map]

end Summe

section Poly

/-- The derivative of polynomials as an additive map. -/
noncomputable def dX (S : Type*) [CommRing S] : S[X] →+ S[X] :=
  (derivative : S[X] →ₗ[S] S[X]).toAddMonoidHom

lemma dX_apply {S : Type*} [CommRing S] (f : S[X]) : dX S f = derivative f := rfl

lemma isDer_dX (S : Type*) [CommRing S] : IsDer (dX S) := by
  intro a b
  simp only [dX_apply, derivative_mul]
  ring

/-- Evaluation `X ↦ 1`, `y ↦ 2`. -/
noncomputable def ev12 : ℤ[X][X] →+* ℤ := (evalRingHom (2 : ℤ)).comp (evalRingHom (1 : ℤ[X]))

lemma ch_ne : ch (X : ℤ[X][X]) (C X) ≠ 0 := by
  intro h
  have h2 := congrArg ev12 h
  simp only [ev12, ch, phi, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_sub, eval_pow, eval_X,
    eval_C, eval_one, eval_ofNat, map_zero] at h2
  norm_num at h2

lemma dl_ne : bh (X : ℤ[X][X]) (C X) ^ 2 - 4 * ch (X : ℤ[X][X]) (C X) ≠ 0 := by
  intro h
  have h2 := congrArg ev12 h
  simp only [ev12, bh, ch, phi, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_sub, eval_add, eval_pow,
    eval_X, eval_C, eval_one, eval_ofNat, map_zero] at h2
  norm_num at h2

/-- The specialisation `ℤ[y][X] → A[X]`, `y ↦ y0`. -/
noncomputable def spec {A : Type*} [CommRing A] (y0 : A) : ℤ[X][X] →+* A[X] :=
  mapRingHom (eval₂RingHom (Int.castRingHom A) y0)

lemma spec_X {A : Type*} [CommRing A] (y0 : A) : spec y0 (X : ℤ[X][X]) = X := by
  simp [spec]

lemma spec_CX {A : Type*} [CommRing A] (y0 : A) : spec y0 (C X : ℤ[X][X]) = C y0 := by
  simp [spec]

lemma spec_dX {A : Type*} [CommRing A] (y0 : A) (f : ℤ[X][X]) : spec y0 (dX ℤ[X] f) = dX A (spec y0 f) := by
  simp only [spec, dX_apply, coe_mapRingHom, derivative_map]

theorem Lt_NN_poly {A : Type*} [CommRing A] (y0 : A) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (M : ℕ) :
    Lt (dX A) X (C y0) (2 * (M : A[X]) + 1) (NN u X (C y0) (M + 1))
      = -X * ((M : A[X]) + 1) ^ 2 * (((u (M + 1) : ℤ) : A[X]) * ee X (C y0) ^ 2
            * Tc (bh X (C y0)) (ch X (C y0)) M
          + ((u M : ℤ) : A[X]) * Tc (bh X (C y0)) (ch X (C y0)) (M + 1)) := by
  have h := Lt_NN (isDer_dX ℤ[X]) (X : ℤ[X][X]) (C X) (by simp [dX_apply]) (by simp [dX_apply])
    ch_ne dl_ne u hu0 hu1 hur M
  have h2 := congrArg (spec y0) h
  rw [Lt_map (spec y0) (spec_dX y0), NN_map] at h2
  simp only [map_mul, map_add, map_neg, map_pow, map_one, map_ofNat, map_natCast, map_intCast, Tc_map,
    bh_map, ch_map, ee_map, spec_X, spec_CX] at h2
  exact h2

end Poly

end OMA.H4


/-! H4 of oeis-a329478.R1, part T: degree, leading and constant coefficient of `T̂_n` and `N_p`. -/

namespace OMA.H4

open Polynomial

section Grad

lemma Tc_zero_right {R : Type*} [CommRing R] (β : R) (n : ℕ) : Tc β 0 n = β ^ n := by
  unfold Tc
  have h : (X ^ 2 + C β * X + C 0 : R[X]) ^ n = X ^ n * (X + C β) ^ n := by
    rw [← mul_pow]; congr 1; rw [C_0]; ring
  rw [h, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow, eval_add,
    eval_X, eval_C, zero_add]

variable {A : Type*} [CommRing A]

/-- `Σ_{n<M} u_n x^n` (same as `Fe`). -/
def Fe' (u : ℕ → ℤ) (M : ℕ) (x : A) : A := ∑ n ∈ Finset.range M, ((u n : ℤ) : A) * x ^ n

lemma bh_explicit (y : A) :
    bh (X : A[X]) (C y) = C (-y) * X ^ 2 + C (1 - y ^ 2 - 22 * y) * X + C y := by
  unfold bh
  simp only [map_neg, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

lemma dl_explicit (y : A) :
    bh (X : A[X]) (C y) ^ 2 - 4 * ch (X : A[X]) (C y)
      = C (y ^ 2) * X ^ 4 + C (-(2 * y * (y ^ 2 - 1))) * X ^ 3 + C ((y ^ 2 - 1) ^ 2 - 2 * y ^ 2) * X ^ 2
        + C (2 * y * (y ^ 2 - 1)) * X + C (y ^ 2) := by
  unfold bh ch phi
  simp only [map_neg, map_sub, map_mul, map_pow, map_one, map_ofNat]
  ring

lemma bh_deg (y : A) : (bh (X : A[X]) (C y)).natDegree ≤ 2 := by
  rw [bh_explicit]; compute_degree

lemma bh_coeff (y : A) : (bh (X : A[X]) (C y)).coeff 2 = -y := by
  rw [bh_explicit]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

lemma dl_deg (y : A) : (bh (X : A[X]) (C y) ^ 2 - 4 * ch (X : A[X]) (C y)).natDegree ≤ 4 := by
  rw [dl_explicit]; compute_degree

lemma dl_coeff (y : A) : (bh (X : A[X]) (C y) ^ 2 - 4 * ch (X : A[X]) (C y)).coeff 4 = y ^ 2 := by
  rw [dl_explicit]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num

lemma th_deg_coeff (n : ℕ) :
    (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) n).natDegree ≤ 2 * n
    ∧ (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) n).coeff (2 * n) = (-X) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · rw [Tc_zero]; simp
    · show (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) 1).natDegree ≤ 2
        ∧ (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) 1).coeff 2 = (-X) ^ 1
      rw [Tc_one]
      exact ⟨bh_deg _, by rw [bh_coeff]; ring⟩
    · show (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 2)).natDegree ≤ 2 * (k + 2)
        ∧ (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 2)).coeff (2 * (k + 2))
          = (-X) ^ (k + 2)
      obtain ⟨d1, c1⟩ := ih (k + 1) (by omega)
      obtain ⟨d0, c0⟩ := ih k (by omega)
      have r := Tc_rec (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) k
      have hc : ((k : ℤ[X]) + 2) ≠ 0 := by
        have h : ((k + 2 : ℕ) : ℤ[X]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast at h
        exact h
      have e : C ((k : ℤ[X]) + 2) * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 2)
          = C (2 * (k : ℤ[X]) + 3) * (bh (X : ℤ[X][X]) (C X)
              * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 1))
            - C ((k : ℤ[X]) + 1) * ((bh (X : ℤ[X][X]) (C X) ^ 2 - 4 * ch (X : ℤ[X][X]) (C X))
              * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) k) := by
        simp only [map_add, map_mul, map_natCast, map_ofNat, map_one]
        linear_combination r
      have hd : (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 2)).natDegree ≤ 2 * (k + 2) := by
        rw [← natDegree_C_mul hc, e]
        apply (natDegree_sub_le _ _).trans
        apply max_le
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le (bh_deg _) d1).trans (by omega))
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le (dl_deg _) d0).trans (by omega))
      refine ⟨hd, ?_⟩
      have hcoef := congrArg (fun q : ℤ[X][X] => q.coeff (2 * (k + 2))) e
      simp only [coeff_C_mul, coeff_sub] at hcoef
      have m1 : (bh (X : ℤ[X][X]) (C X)
          * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) (k + 1)).coeff (2 * (k + 2))
          = -X * (-X) ^ (k + 1) := by
        rw [show 2 * (k + 2) = 2 + 2 * (k + 1) by ring, coeff_mul_add_eq_of_natDegree_le (bh_deg _) d1, bh_coeff, c1]
      have m0 : ((bh (X : ℤ[X][X]) (C X) ^ 2 - 4 * ch (X : ℤ[X][X]) (C X))
          * Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) k).coeff (2 * (k + 2))
          = X ^ 2 * (-X) ^ k := by
        rw [show 2 * (k + 2) = 4 + 2 * k by ring, coeff_mul_add_eq_of_natDegree_le (dl_deg _) d0, dl_coeff, c0]
      rw [m1, m0] at hcoef
      apply mul_left_cancel₀ hc
      rw [hcoef]
      ring

lemma That_spec (y0 : A) (n : ℕ) :
    Tc (bh (X : A[X]) (C y0)) (ch (X : A[X]) (C y0)) n
      = spec y0 (Tc (bh (X : ℤ[X][X]) (C X)) (ch (X : ℤ[X][X]) (C X)) n) := by
  rw [Tc_map, bh_map, ch_map, spec_X, spec_CX]

lemma That_deg (y0 : A) (n : ℕ) :
    (Tc (bh (X : A[X]) (C y0)) (ch (X : A[X]) (C y0)) n).natDegree ≤ 2 * n := by
  rw [That_spec]
  unfold spec
  rw [coe_mapRingHom]
  exact natDegree_map_le.trans (th_deg_coeff n).1

lemma That_coeff (y0 : A) (n : ℕ) :
    (Tc (bh (X : A[X]) (C y0)) (ch (X : A[X]) (C y0)) n).coeff (2 * n) = (-y0) ^ n := by
  rw [That_spec]
  unfold spec
  rw [coe_mapRingHom, coeff_map, (th_deg_coeff n).2, coe_eval₂RingHom, eval₂_pow, eval₂_neg, eval₂_X]

lemma ee_deg (y0 : A) : (ee (X : A[X]) (C y0)).natDegree ≤ 1 := by
  unfold ee; compute_degree

lemma ee_coeff_one (y0 : A) : (ee (X : A[X]) (C y0)).coeff 1 = y0 := by
  unfold ee
  simp only [coeff_add, coeff_one, coeff_C_mul_X]
  norm_num

lemma NN_deg (u : ℕ → ℤ) (y0 : A) (p : ℕ) :
    (NN u (X : A[X]) (C y0) p).natDegree ≤ 2 * (p - 1) := by
  unfold NN
  apply natDegree_sum_le_of_forall_le
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have h0 : (((u n : ℤ) : A[X])).natDegree ≤ 0 := by simp
  have e1 := natDegree_mul_le_of_le h0 (That_deg y0 n)
  have e2 := natDegree_mul_le_of_le e1 (natDegree_pow_le_of_le (2 * (p - 1 - n)) (ee_deg y0))
  exact e2.trans (by omega)

lemma NN_coeff_top (u : ℕ → ℤ) (y0 : A) (p : ℕ) :
    (NN u (X : A[X]) (C y0) p).coeff (2 * (p - 1))
      = ∑ n ∈ Finset.range p, ((u n : ℤ) : A) * (-y0) ^ n * y0 ^ (2 * (p - 1 - n)) := by
  unfold NN
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have h0 : (((u n : ℤ) : A[X])).natDegree ≤ 0 := by simp
  have e1 := natDegree_mul_le_of_le h0 (That_deg y0 n)
  have e3 : ((ee (X : A[X]) (C y0)) ^ (2 * (p - 1 - n))).natDegree ≤ 2 * (p - 1 - n) :=
    (natDegree_pow_le_of_le _ (ee_deg y0)).trans (by omega)
  have e4 := coeff_pow_of_natDegree_le (m := 2 * (p - 1 - n)) (ee_deg y0)
  rw [mul_one] at e4
  rw [show 2 * (p - 1) = (0 + 2 * n) + 2 * (p - 1 - n) by omega, coeff_mul_add_eq_of_natDegree_le e1 e3,
    coeff_mul_add_eq_of_natDegree_le h0 (That_deg y0 n), That_coeff, e4, ee_coeff_one,
    intCast_coeff_zero]

lemma NN_coeff_zero (u : ℕ → ℤ) (y0 : A) (p : ℕ) :
    (NN u (X : A[X]) (C y0) p).coeff 0 = Fe' u p y0 := by
  rw [coeff_zero_eq_eval_zero]
  have h := NN_map (evalRingHom (0 : A)) u (X : A[X]) (C y0) p
  simp only [coe_evalRingHom, eval_X, eval_C] at h
  rw [h]
  unfold NN Fe'
  apply Finset.sum_congr rfl
  intro n _
  have hb : bh (0 : A) y0 = y0 := by unfold bh; ring
  have hc : ch (0 : A) y0 = 0 := by unfold ch; ring
  have he : ee (0 : A) y0 = 1 := by unfold ee; ring
  rw [hb, hc, he, Tc_zero_right, one_pow, mul_one]

end Grad

end OMA.H4


/-! H4 of oeis-a329478.R1, part L: the differential operator `L` and its solutions mod p. -/

namespace OMA.H4

open Polynomial

/-- `F_M = Σ_{n<M} u_n X^n`. -/
noncomputable def FF {B : Type*} [CommRing B] (u : ℕ → ℤ) (M : ℕ) : B[X] :=
  ∑ n ∈ Finset.range M, C ((u n : ℤ) : B) * X ^ n

/-- The differential operator `L = (1 - 11X - X²) θ² - (11X + 2X²) θ - (3X + X²)`, `θ = X d/dX`. -/
noncomputable def Lp {B : Type*} [CommRing B] (f : B[X]) : B[X] :=
  (1 - 11 * X - X ^ 2) * (X * derivative (X * derivative f))
    - (11 * X + 2 * X ^ 2) * (X * derivative f) - (3 * X + X ^ 2) * f

lemma coeff_theta {B : Type*} [CommRing B] (f : B[X]) (n : ℕ) :
    (X * derivative f).coeff n = (n : B) * f.coeff n := by
  rcases n with _ | n
  · rw [coeff_X_mul_zero]; simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

lemma coeff_X_mul_one {B : Type*} [CommRing B] (p : B[X]) : (X * p).coeff 1 = p.coeff 0 :=
  coeff_X_mul p 0

lemma Lp_eq {B : Type*} [CommRing B] (f : B[X]) :
    Lp f = X * derivative (X * derivative f)
      - X * (C 11 * (X * derivative (X * derivative f)) + C 11 * (X * derivative f) + C 3 * f)
      - X ^ 2 * (X * derivative (X * derivative f) + C 2 * (X * derivative f) + f) := by
  rw [C_ofNat, C_ofNat, C_ofNat]
  unfold Lp
  ring

/-- Koeffizienten von `Lp f`. -/
theorem coeff_Lp_zero {B : Type*} [CommRing B] (f : B[X]) : (Lp f).coeff 0 = 0 := by
  rw [Lp_eq, coeff_sub, coeff_sub, coeff_X_mul_zero, coeff_X_mul_zero, coeff_X_pow_mul']
  simp

theorem coeff_Lp_one {B : Type*} [CommRing B] (f : B[X]) :
    (Lp f).coeff 1 = f.coeff 1 - 3 * f.coeff 0 := by
  rw [Lp_eq, coeff_sub, coeff_sub, coeff_theta, coeff_theta, coeff_X_mul_one, coeff_X_pow_mul']
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
  simp [coeff_theta]

theorem coeff_Lp_add_two {B : Type*} [CommRing B] (f : B[X]) (n : ℕ) :
    (Lp f).coeff (n + 2) = ((n : B) + 2) ^ 2 * f.coeff (n + 2)
      - (11 * (n : B) ^ 2 + 33 * n + 25) * f.coeff (n + 1) - ((n : B) + 1) ^ 2 * f.coeff n := by
  rw [Lp_eq, coeff_sub, coeff_sub, coeff_theta, coeff_theta, coeff_X_pow_mul,
    show n + 2 = (n + 1) + 1 from rfl, coeff_X_mul]
  rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_C_mul]
  simp only [coeff_theta]
  push_cast
  ring

lemma coeff_FF {B : Type*} [CommRing B] (u : ℕ → ℤ) (N n : ℕ) :
    (FF u N : B[X]).coeff n = if n < N then ((u n : ℤ) : B) else 0 := by
  unfold FF
  rw [finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb
      simp [coeff_C_mul, coeff_X_pow, Ne.symm hb]
    · intro hn
      exact absurd (Finset.mem_range.2 h) hn
  · apply Finset.sum_eq_zero
    intro b hb
    have hnb : n ≠ b := by
      intro e
      subst e
      exact h (Finset.mem_range.1 hb)
    simp [coeff_C_mul, coeff_X_pow, hnb]

/-- `L F_{M+1} = -(M+1)² X^(M+1) (u_{M+1} + u_M X)`. -/
theorem Lp_FF {B : Type*} [CommRing B] (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n) (M : ℕ) :
    Lp (FF u (M + 1) : B[X])
      = -(((M : B[X]) + 1) ^ 2 * X ^ (M + 1) * (C ((u (M + 1) : ℤ) : B) + C ((u M : ℤ) : B) * X)) := by
  have hR : -(((M : B[X]) + 1) ^ 2 * X ^ (M + 1) * (C ((u (M + 1) : ℤ) : B) + C ((u M : ℤ) : B) * X))
      = -(C ((((M : B) + 1) ^ 2) * ((u (M + 1) : ℤ) : B)) * X ^ (M + 1))
        - C ((((M : B) + 1) ^ 2) * ((u M : ℤ) : B)) * X ^ (M + 2) := by
    rw [← map_natCast (C : B →+* B[X]) M]
    simp only [map_mul, map_pow, map_add, map_one]
    ring
  rw [hR]
  ext n
  rw [coeff_sub, coeff_neg, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  match n with
  | 0 =>
    rw [coeff_Lp_zero, if_neg (by omega : ¬ (0 = M + 1)), if_neg (by omega : ¬ (0 = M + 2))]
    simp
  | 1 =>
    rw [coeff_Lp_one, coeff_FF, coeff_FF]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; norm_num [hu0, hu1]
    · rw [if_pos (by omega : 1 < M + 1), if_pos (by omega : 0 < M + 1),
        if_neg (by omega : ¬ (1 = M + 1)), if_neg (by omega : ¬ (1 = M + 2)), hu0, hu1]
      norm_num
  | m + 2 =>
    rw [coeff_Lp_add_two, coeff_FF, coeff_FF, coeff_FF]
    have hB : ((m : B) + 2) ^ 2 * ((u (m + 2) : ℤ) : B)
        = (11 * (m : B) ^ 2 + 33 * m + 25) * ((u (m + 1) : ℤ) : B)
          + ((m : B) + 1) ^ 2 * ((u m : ℤ) : B) := by
      have := congrArg (Int.cast : ℤ → B) (hur m)
      push_cast at this
      exact this
    rcases lt_or_ge (m + 2) (M + 1) with h1 | h1
    · rw [if_pos h1, if_pos (by omega : m + 1 < M + 1), if_pos (by omega : m < M + 1),
        if_neg (by omega : ¬ (m + 2 = M + 1)), if_neg (by omega : ¬ (m + 2 = M + 2))]
      linear_combination hB
    rcases eq_or_lt_of_le h1 with h2 | h2
    · have hM : M = m + 1 := by omega
      rw [if_neg (by omega : ¬ (m + 2 < M + 1)), if_pos (by omega : m + 1 < M + 1),
        if_pos (by omega : m < M + 1), if_pos (by omega : m + 2 = M + 1),
        if_neg (by omega : ¬ (m + 2 = M + 2))]
      have hu' : ((u (M + 1) : ℤ) : B) = ((u (m + 2) : ℤ) : B) := by subst hM; rfl
      have hMB : (M : B) = (m : B) + 1 := by rw [hM, Nat.cast_succ]
      rw [hu', hMB]
      linear_combination hB
    rcases eq_or_lt_of_le (show M + 2 ≤ m + 2 by omega) with h3 | h3
    · have hM : M = m := by omega
      rw [if_neg (by omega : ¬ (m + 2 < M + 1)), if_neg (by omega : ¬ (m + 1 < M + 1)),
        if_pos (by omega : m < M + 1), if_neg (by omega : ¬ (m + 2 = M + 1)),
        if_pos (by omega : m + 2 = M + 2), hM]
      ring
    · rw [if_neg (by omega : ¬ (m + 2 < M + 1)), if_neg (by omega : ¬ (m + 1 < M + 1)),
        if_neg (by omega : ¬ (m < M + 1)), if_neg (by omega : ¬ (m + 2 = M + 1)),
        if_neg (by omega : ¬ (m + 2 = M + 2))]
      ring

/-- Ganze Zahlen 0 < i < p sind Einheiten, wenn p = 0 in B. -/
theorem isUnit_natCast_of_lt {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (i : ℕ) (hi0 : 0 < i) (hi : i < p) : IsUnit (i : B) := by
  have hcop : Nat.Coprime p i :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hi0 hi)
  have h := Nat.gcd_eq_gcd_ab p i
  rw [Nat.Coprime.gcd_eq_one hcop] at h
  have h2 := congrArg (Int.cast : ℤ → B) h
  push_cast at h2
  rw [hpB, zero_mul, zero_add] at h2
  exact IsUnit.of_mul_eq_one _ h2.symm

/-- Abstract recursion lemma. -/
lemma seq_lemma {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0) (u : ℕ → ℤ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (s : ℕ → B) (h1 : s 1 = 3 * s 0)
    (hrec : ∀ j, j + 2 < p → ((j : B) + 2) ^ 2 * s (j + 2)
      = (11 * (j : B) ^ 2 + 33 * j + 25) * s (j + 1) + ((j : B) + 1) ^ 2 * s j) :
    ∀ j, j < p → s j = s 0 * ((u j : ℤ) : B) := by
  have key : ∀ j, j + 1 < p → s j = s 0 * ((u j : ℤ) : B)
      ∧ s (j + 1) = s 0 * ((u (j + 1) : ℤ) : B) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by rw [hu0, Int.cast_one, mul_one], ?_⟩
      show s 1 = s 0 * ((u 1 : ℤ) : B)
      rw [h1, hu1, Int.cast_ofNat]; ring
    | succ j ih =>
      intro hj
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      refine ⟨ih2, ?_⟩
      have hr := hrec j (by omega)
      have hU : IsUnit (((j : B) + 2) ^ 2) := by
        have := isUnit_natCast_of_lt p hp hpB (j + 2) (by omega) (by omega)
        push_cast at this
        exact this.pow 2
      have hb := congrArg (Int.cast : ℤ → B) (hur j)
      push_cast at hb
      apply hU.mul_left_cancel
      rw [show j + 1 + 1 = j + 2 from rfl, hr, ih1, ih2]
      linear_combination (-(s 0)) * hb
  intro j hj
  rcases j with _ | j
  · exact (key 0 (by have := hp.two_le; omega)).1
  · exact (key j (by omega)).2

/-- Lösungen von `Lp G = 0` in Charakteristik p: blockweise Vielfache von u. -/
theorem sol_coeff {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (G : B[X]) (hL : Lp G = 0) (q j : ℕ) (hj : j < p) :
    G.coeff (q * p + j) = G.coeff (q * p) * ((u j : ℤ) : B) := by
  have hrec : ∀ j, j + 2 < p → ((j : B) + 2) ^ 2 * G.coeff (q * p + (j + 2))
      = (11 * (j : B) ^ 2 + 33 * j + 25) * G.coeff (q * p + (j + 1))
        + ((j : B) + 1) ^ 2 * G.coeff (q * p + j) := by
    intro j _
    have h := coeff_Lp_add_two G (q * p + j)
    rw [hL, coeff_zero] at h
    have hqp : ((q * p + j : ℕ) : B) = (j : B) := by push_cast; simp [hpB]
    rw [hqp] at h
    rw [show q * p + (j + 2) = q * p + j + 2 by ring, show q * p + (j + 1) = q * p + j + 1 by ring]
    linear_combination (-1 : B) * h
  have h1 : G.coeff (q * p + 1) = 3 * G.coeff (q * p) := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      have h := coeff_Lp_one G
      rw [hL, coeff_zero] at h
      simp only [zero_mul, zero_add]
      linear_combination (-1 : B) * h
    · have hpos : 0 < q * p := Nat.mul_pos hq hp.pos
      obtain ⟨k, hk⟩ : ∃ k, q * p = k + 1 := ⟨q * p - 1, by omega⟩
      have h := coeff_Lp_add_two G k
      have hk1 : ((k + 1 : ℕ) : B) = 0 := by
        rw [← hk]; push_cast; rw [hpB, mul_zero]
      push_cast at hk1
      have hkB : (k : B) = -1 := by linear_combination hk1
      rw [hL, coeff_zero, hkB] at h
      rw [hk, show k + 1 + 1 = k + 2 from rfl]
      linear_combination (-1 : B) * h
  exact seq_lemma p hp hpB u hu0 hu1 hur (fun j => G.coeff (q * p + j)) h1 hrec j hj

theorem sol_Lp {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (G : B[X]) (hdeg : G.natDegree ≤ 2 * p - 1) (hL : Lp G = 0) :
    G = (C (G.coeff 0) + C (G.coeff p) * X ^ p) * FF u p := by
  have hp2 := hp.two_le
  ext n
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  simp only [coeff_FF]
  rcases lt_or_ge n p with h1 | h1
  · rw [if_pos h1, if_neg (by omega : ¬ p ≤ n), mul_zero, add_zero]
    have := sol_coeff p hp hpB u hu0 hu1 hur G hL 0 n h1
    simpa using this
  · rw [if_neg (by omega : ¬ n < p), if_pos h1, mul_zero, zero_add]
    rcases lt_or_ge n (2 * p) with h2 | h2
    · rw [if_pos (by omega : n - p < p)]
      have := sol_coeff p hp hpB u hu0 hu1 hur G hL 1 (n - p) (by omega)
      rw [one_mul, show p + (n - p) = n by omega] at this
      exact this
    · rw [if_neg (by omega : ¬ n - p < p), mul_zero]
      apply coeff_eq_zero_of_natDegree_lt
      omega

theorem FF_three {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : B) = 3) (hu2p : ((u (2 * p) : ℤ) : B) = 19) :
    (FF u (3 * p) : B[X]) = FF u p * (1 + 3 * X ^ p + 19 * X ^ (2 * p)) := by
  have hp2 := hp.two_le
  have hM : 3 * p = (3 * p - 1) + 1 := by omega
  have hpX : (p : B[X]) = 0 := by rw [← map_natCast (C : B →+* B[X]) p, hpB, map_zero]
  have hL : Lp (FF u (3 * p) : B[X]) = 0 := by
    rw [hM, Lp_FF u hu0 hu1 hur (3 * p - 1)]
    have h3 : ((3 * p - 1 : ℕ) : B[X]) + 1 = 0 := by
      have e : ((3 * p - 1 : ℕ) : B[X]) + 1 = ((3 * p - 1 + 1 : ℕ) : B[X]) := (Nat.cast_succ _).symm
      rw [e, ← hM]; push_cast; rw [hpX, mul_zero]
    rw [h3]; simp
  have hs := sol_coeff p hp hpB u hu0 hu1 hur (FF u (3 * p) : B[X]) hL
  have hR : (FF u p : B[X]) * (1 + 3 * X ^ p + 19 * X ^ (2 * p))
      = FF u p + C 3 * (X ^ p * FF u p) + C 19 * (X ^ (2 * p) * FF u p) := by
    rw [C_ofNat, C_ofNat]; ring
  rw [hR]
  ext n
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [coeff_FF]
  rcases lt_or_ge n p with h1 | h1
  · rw [if_pos (by omega : n < 3 * p), if_pos h1, if_neg (by omega : ¬ p ≤ n),
      if_neg (by omega : ¬ 2 * p ≤ n)]
    ring
  rcases lt_or_ge n (2 * p) with h2 | h2
  · rw [if_pos (by omega : n < 3 * p), if_neg (by omega : ¬ n < p), if_pos h1,
      if_pos (by omega : n - p < p), if_neg (by omega : ¬ 2 * p ≤ n)]
    have h := hs 1 (n - p) (by omega)
    rw [one_mul, show p + (n - p) = n by omega, coeff_FF, coeff_FF,
      if_pos (by omega : n < 3 * p), if_pos (by omega : p < 3 * p), hup] at h
    rw [h]; ring
  rcases lt_or_ge n (3 * p) with h3 | h3
  · rw [if_pos h3, if_neg (by omega : ¬ n < p), if_pos h1, if_neg (by omega : ¬ n - p < p),
      if_pos h2, if_pos (by omega : n - 2 * p < p)]
    have h := hs 2 (n - 2 * p) (by omega)
    rw [show 2 * p + (n - 2 * p) = n by omega, coeff_FF, coeff_FF,
      if_pos h3, if_pos (by omega : 2 * p < 3 * p), hu2p] at h
    rw [h]; ring
  · rw [if_neg (by omega : ¬ n < 3 * p), if_neg (by omega : ¬ n < p), if_pos h1,
      if_neg (by omega : ¬ n - p < p), if_pos h2, if_neg (by omega : ¬ n - 2 * p < p)]
    ring

/-- Spiegelung: `u_{p-1-n} = (-1)^n u_{p-1} u_n` in B. -/
theorem u_reflect {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (n : ℕ) (hn : n < p) :
    ((u (p - 1 - n) : ℤ) : B) = (-1) ^ n * ((u (p - 1) : ℤ) : B) * ((u n : ℤ) : B) := by
  have hp2 := hp.two_le
  have h1 : (-1 : B) ^ 1 * ((u (p - 1 - 1) : ℤ) : B)
      = 3 * ((-1 : B) ^ 0 * ((u (p - 1 - 0) : ℤ) : B)) := by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
    have h := congrArg (Int.cast : ℤ → B) (hur k)
    push_cast at h
    have hkB : (k : B) = -2 := by
      have e : ((k + 2 : ℕ) : B) = 0 := by rw [← hk]; exact hpB
      push_cast at e
      linear_combination e
    rw [hkB] at h
    rw [show p - 1 - 1 = k by omega, show p - 1 - 0 = k + 1 by omega]
    linear_combination h
  have hrec : ∀ j, j + 2 < p → ((j : B) + 2) ^ 2 * ((-1 : B) ^ (j + 2) * ((u (p - 1 - (j + 2)) : ℤ) : B))
      = (11 * (j : B) ^ 2 + 33 * j + 25) * ((-1 : B) ^ (j + 1) * ((u (p - 1 - (j + 1)) : ℤ) : B))
        + ((j : B) + 1) ^ 2 * ((-1 : B) ^ j * ((u (p - 1 - j) : ℤ) : B)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, p = k + j + 3 := ⟨p - j - 3, by omega⟩
    have h := congrArg (Int.cast : ℤ → B) (hur k)
    push_cast at h
    have hkB : (k : B) = -((j : B) + 3) := by
      have e : ((k + j + 3 : ℕ) : B) = 0 := by rw [← hk]; exact hpB
      push_cast at e
      linear_combination e
    rw [hkB] at h
    rw [show p - 1 - (j + 2) = k by omega, show p - 1 - (j + 1) = k + 1 by omega,
      show p - 1 - j = k + 2 by omega]
    linear_combination (-(-1 : B) ^ j) * h
  have key := seq_lemma p hp hpB u hu0 hu1 hur
    (fun m => (-1 : B) ^ m * ((u (p - 1 - m) : ℤ) : B)) h1 hrec n hn
  simp only [pow_zero, one_mul, Nat.sub_zero] at key
  have hsq : ((-1 : B) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination ((-1 : B) ^ n) * key - ((u (p - 1 - n) : ℤ) : B) * hsq

end OMA.H4


/-! H4 of oeis-a329478.R1, part I: algebraic identities of the 2-isogeny
`ξ = k(1-k)²/(1+k)²`, `ξ' = k²(1+k)/(1-k)`, `μ = (1+k)²/(1-k)`; `ip`, `im` are the inverses of `1+k`, `1-k`.
Generated by rechnungen/h4/lean/gen_HI.py. -/

namespace OMA.H4

section IsoAlg

variable {R : Type*} [CommRing R]

/-- Auxiliary expression `Xi`. -/
def Xi (k ip : R) : R := k * (1 - k) ^ 2 * ip ^ 2

/-- Auxiliary expression `dXi`. -/
def dXi (k ip : R) : R := -2*ip^3*k^3 + 4*ip^3*k^2 - 2*ip^3*k + 3*ip^2*k^2 - 4*ip^2*k + ip^2

/-- Auxiliary expression `ddXi`. -/
def ddXi (k ip : R) : R := 6*ip^4*k^3 - 12*ip^4*k^2 + 6*ip^4*k - 12*ip^3*k^2 + 16*ip^3*k - 4*ip^3 + 6*ip^2*k - 4*ip^2

/-- Auxiliary expression `Xi2`. -/
def Xi2 (k im : R) : R := k ^ 2 * (1 + k) * im

/-- Auxiliary expression `dXi2`. -/
def dXi2 (k im : R) : R := im^2*k^3 + im^2*k^2 + 3*im*k^2 + 2*im*k

/-- Auxiliary expression `ddXi2`. -/
def ddXi2 (k im : R) : R := 2*im^3*k^3 + 2*im^3*k^2 + 6*im^2*k^2 + 4*im^2*k + 6*im*k + 2*im

/-- Auxiliary expression `Mu`. -/
def Mu (k im : R) : R := (1 + k) ^ 2 * im

/-- Auxiliary expression `dMu`. -/
def dMu (k im : R) : R := im^2*k^2 + 2*im^2*k + im^2 + 2*im*k + 2*im

/-- Auxiliary expression `ddMu`. -/
def ddMu (k im : R) : R := 2*im^3*k^2 + 4*im^3*k + 2*im^3 + 4*im^2*k + 4*im^2 + 2*im

/-- Auxiliary expression `A2`. -/
def A2 (k : R) : R := k ^ 2 * (k - 1) * (k + 1) ^ 2 * (k ^ 2 - k - 1) * (k ^ 2 + 4 * k - 1)

/-- Auxiliary expression `A1`. -/
def A1 (k : R) : R := k * (k + 1) * (3 * k ^ 6 + 10 * k ^ 5 + k ^ 4 - 36 * k ^ 3 + 5 * k ^ 2 + 10 * k - 1)

/-- Auxiliary expression `A0`. -/
def A0 (k : R) : R := k * (k - 1) * (k ^ 2 + 4 * k - 1) * (k ^ 3 + k ^ 2 + 7 * k + 3)

/-- Auxiliary expression `C1`. -/
def C1 (k im : R) : R := (k ^ 2 + 4 * k - 1) * (1 + k) ^ 4 * im

/-- Auxiliary expression `C2`. -/
def C2 (k : R) : R := 4 * (1 + k) ^ 2 * (k ^ 2 - k - 1)

/-- Auxiliary expression `W3`. -/
def W3 (k : R) : R := 19*k^9 + 152*k^8 + 529*k^7 + 1065*k^6 + 1159*k^5 + 1417*k^4 - 125*k^3 + 867*k^2 - 366*k + 147

set_option maxHeartbeats 0 in
lemma iso_I1 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * dXi k ip ^ 2 = C1 k im * (1 - 11 * (Xi k ip) - (Xi k ip) ^ 2) * (Xi k ip) ^ 2 := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (im*ip^7*k^17 - im*ip^7*k^16 - 14*im*ip^7*k^15 + 38*im*ip^7*k^14 - 9*im*ip^7*k^13 - 79*im*ip^7*k^12 + 92*im*ip^7*k^11 + 20*im*ip^7*k^10 - 97*im*ip^7*k^9 + 49*im*ip^7*k^8 + 18*im*ip^7*k^7 - 26*im*ip^7*k^6 + 9*im*ip^7*k^5 - im*ip^7*k^4 + im*ip^6*k^16 - 2*im*ip^6*k^15 - 12*im*ip^6*k^14 + 50*im*ip^6*k^13 - 59*im*ip^6*k^12 - 20*im*ip^6*k^11 + 112*im*ip^6*k^10 - 92*im*ip^6*k^9 - 5*im*ip^6*k^8 + 54*im*ip^6*k^7 - 36*im*ip^6*k^6 + 10*im*ip^6*k^5 - im*ip^6*k^4 + im*ip^5*k^15 + 8*im*ip^5*k^14 + 2*im*ip^5*k^13 - 84*im*ip^5*k^12 + 3*im*ip^5*k^11 + 384*im*ip^5*k^10 - 404*im*ip^5*k^9 - 216*im*ip^5*k^8 + 519*im*ip^5*k^7 - 168*im*ip^5*k^6 - 110*im*ip^5*k^5 + 76*im*ip^5*k^4 - 11*im*ip^5*k^3 + im*ip^4*k^14 + 7*im*ip^4*k^13 - 5*im*ip^4*k^12 - 79*im*ip^4*k^11 + 82*im*ip^4*k^10 + 302*im*ip^4*k^9 - 706*im*ip^4*k^8 + 490*im*ip^4*k^7 + 29*im*ip^4*k^6 - 197*im*ip^4*k^5 + 87*im*ip^4*k^4 - 11*im*ip^4*k^3 + im*ip^3*k^13 + 6*im*ip^3*k^12 - 12*im*ip^3*k^11 - 71*im*ip^3*k^10 + 158*im*ip^3*k^9 + 160*im*ip^3*k^8 - 876*im*ip^3*k^7 + 1342*im*ip^3*k^6 - 1303*im*ip^3*k^5 + 1122*im*ip^3*k^4 - 1040*im*ip^3*k^3 + 1025*im*ip^3*k^2 - 1024*im*ip^3*k + 1024*im*ip^3 + im*ip^2*k^12 + 5*im*ip^2*k^11 - 17*im*ip^2*k^10 - 54*im*ip^2*k^9 + 212*im*ip^2*k^8 - 52*im*ip^2*k^7 - 824*im*ip^2*k^6 + 2166*im*ip^2*k^5 - 3469*im*ip^2*k^4 + 4591*im*ip^2*k^3 - 5631*im*ip^2*k^2 + 6656*im*ip^2*k - 7680*im*ip^2 + im*ip*k^11 + 4*im*ip*k^10 - 21*im*ip*k^9 - 33*im*ip*k^8 + 245*im*ip*k^7 - 297*im*ip*k^6 - 527*im*ip*k^5 + 2693*im*ip*k^4 - 6162*im*ip*k^3 + 10753*im*ip*k^2 - 16384*im*ip*k + 23040*im*ip + im*k^10 + 3*im*k^9 - 24*im*k^8 - 9*im*k^7 + 254*im*k^6 - 551*im*k^5 + 24*im*k^4 + 2669*im*k^3 - 8831*im*k^2 + 19584*im*k - 35968*im + 4*ip^5*k^14 - 4*ip^5*k^13 - 52*ip^5*k^12 + 144*ip^5*k^11 - 88*ip^5*k^10 - 120*ip^5*k^9 + 184*ip^5*k^8 - 48*ip^5*k^7 - 44*ip^5*k^6 + 28*ip^5*k^5 - 4*ip^5*k^4 - 8*ip^4*k^13 - 4*ip^4*k^12 + 112*ip^4*k^11 - 140*ip^4*k^10 - 196*ip^4*k^9 + 508*ip^4*k^8 - 292*ip^4*k^7 - 68*ip^4*k^6 + 124*ip^4*k^5 - 40*ip^4*k^4 + 4*ip^4*k^3 + ip^3*k^12 + 7*ip^3*k^11 - 5*ip^3*k^10 - 76*ip^3*k^9 + 82*ip^3*k^8 + 242*ip^3*k^7 - 634*ip^3*k^6 + 708*ip^3*k^5 - 595*ip^3*k^4 + 527*ip^3*k^3 - 513*ip^3*k^2 + 512*ip^3*k - 512*ip^3 + ip^2*k^11 + 6*ip^2*k^10 - 11*ip^2*k^9 - 65*ip^2*k^8 + 147*ip^2*k^7 + 95*ip^2*k^6 - 729*ip^2*k^5 + 1437*ip^2*k^4 - 2032*ip^2*k^3 + 2559*ip^2*k^2 - 3072*ip^2*k + 3584*ip^2 + ip*k^10 + 5*ip*k^9 - 16*ip*k^8 - 49*ip*k^7 + 196*ip*k^6 - 101*ip*k^5 - 628*ip*k^4 + 2065*ip*k^3 - 4097*ip*k^2 + 6656*ip*k - 9728*ip + k^9 + 4*k^8 - 20*k^7 - 29*k^6 + 225*k^5 - 326*k^4 - 302*k^3 + 2367*k^2 - 6464*k + 13120) * h1
    + (-k^9 - 4*k^8 + 20*k^7 + 29*k^6 - 225*k^5 + 326*k^4 + 302*k^3 - 2367*k^2 + 6464*k - 13120) * h2
    + (-512*ip^3 + 4096*ip^2 - 13312*ip + 22848) * h3

set_option maxHeartbeats 0 in
lemma iso_I2 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * ddXi k ip + A1 k * dXi k ip = C1 k im * ((1 - 11 * (Xi k ip) - (Xi k ip) ^ 2) * (Xi k ip) - (11 * (Xi k ip) + 2 * (Xi k ip) ^ 2) * (Xi k ip)) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (3*im*ip^5*k^14 + 3*im*ip^5*k^13 - 39*im*ip^5*k^12 + 33*im*ip^5*k^11 + 78*im*ip^5*k^10 - 114*im*ip^5*k^9 - 30*im*ip^5*k^8 + 114*im*ip^5*k^7 - 33*im*ip^5*k^6 - 33*im*ip^5*k^5 + 21*im*ip^5*k^4 - 3*im*ip^5*k^3 + 3*im*ip^4*k^13 - 39*im*ip^4*k^11 + 72*im*ip^4*k^10 + 6*im*ip^4*k^9 - 120*im*ip^4*k^8 + 90*im*ip^4*k^7 + 24*im*ip^4*k^6 - 57*im*ip^4*k^5 + 24*im*ip^4*k^4 - 3*im*ip^4*k^3 + 3*im*ip^3*k^12 + 19*im*ip^3*k^11 + 30*im*ip^3*k^10 - 68*im*ip^3*k^9 - 278*im*ip^3*k^8 + 378*im*ip^3*k^7 + 240*im*ip^3*k^6 - 436*im*ip^3*k^5 + 27*im*ip^3*k^4 + 107*im*ip^3*k^3 - 22*im*ip^3*k^2 + 3*im*ip^2*k^11 + 16*im*ip^2*k^10 + 14*im*ip^2*k^9 - 82*im*ip^2*k^8 - 196*im*ip^2*k^7 + 574*im*ip^2*k^6 - 334*im*ip^2*k^5 - 102*im*ip^2*k^4 + 129*im*ip^2*k^3 - 22*im*ip^2*k^2 + 3*im*ip*k^10 + 13*im*ip*k^9 - 88*im*ip*k^7 - 114*im*ip*k^6 + 698*im*ip*k^5 - 1016*im*ip*k^4 + 912*im*ip*k^3 - 793*im*ip*k^2 + 769*im*ip*k - 768*im*ip + 3*im*k^9 + 10*im*k^8 - 10*im*k^7 - 78*im*k^6 - 36*im*k^5 + 734*im*k^4 - 1750*im*k^3 + 2662*im*k^2 - 3455*im*k + 4224*im + 6*ip^3*k^11 + 6*ip^3*k^10 - 72*ip^3*k^9 + 66*ip^3*k^8 + 72*ip^3*k^7 - 102*ip^3*k^6 + 30*ip^3*k^4 - 6*ip^3*k^3 - 12*ip^2*k^10 - 28*ip^2*k^9 + 88*ip^2*k^8 + 142*ip^2*k^7 - 374*ip^2*k^6 + 136*ip^2*k^5 + 100*ip^2*k^4 - 58*ip^2*k^3 + 6*ip^2*k^2 + 3*ip*k^9 + 16*ip*k^8 + 16*ip*k^7 - 72*ip*k^6 - 186*ip*k^5 + 512*ip*k^4 - 504*ip*k^3 + 408*ip*k^2 - 385*ip*k + 384*ip + 3*k^8 + 13*k^7 + 3*k^6 - 75*k^5 - 111*k^4 + 623*k^3 - 1127*k^2 + 1535*k - 1920) * h1
    + (-3*k^8 - 13*k^7 - 3*k^6 + 75*k^5 + 111*k^4 - 623*k^3 + 1127*k^2 - 1535*k + 1920) * h2
    + (384*ip - 2304) * h3

set_option maxHeartbeats 0 in
lemma iso_I3 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A0 k = -(C1 k im * (3 * (Xi k ip) + (Xi k ip) ^ 2)) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (im*ip^3*k^11 + 3*im*ip^3*k^10 - 8*im*ip^3*k^9 - 8*im*ip^3*k^8 + 18*im*ip^3*k^7 + 6*im*ip^3*k^6 - 16*im*ip^3*k^5 + 5*im*ip^3*k^3 - im*ip^3*k^2 + im*ip^2*k^10 + 2*im*ip^2*k^9 - 10*im*ip^2*k^8 + 2*im*ip^2*k^7 + 16*im*ip^2*k^6 - 10*im*ip^2*k^5 - 6*im*ip^2*k^4 + 6*im*ip^2*k^3 - im*ip^2*k^2 + im*ip*k^9 + 4*im*ip*k^8 + 4*im*ip*k^7 + 16*im*ip*k^6 - 30*im*ip*k^5 - 28*im*ip*k^4 + 28*im*ip*k^3 + 8*im*ip*k^2 - 3*im*ip*k + im*k^8 + 3*im*k^7 + im*k^6 + 15*im*k^5 - 45*im*k^4 + 17*im*k^3 + 11*im*k^2 - 3*im*k) * h1
    + (-k^7 - 4*k^6 - 5*k^5 - 20*k^4 + 25*k^3 + 8*k^2 - 3*k) * h2

set_option maxHeartbeats 0 in
lemma iso_J1 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * (Mu k im) * dXi2 k im ^ 2 = C2 k * (1 - 11 * (Xi2 k im) - (Xi2 k im) ^ 2) * (Xi2 k im) ^ 2 := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (-im^4*k^16 - 9*im^4*k^15 - 27*im^4*k^14 - 26*im^4*k^13 + 32*im^4*k^12 + 108*im^4*k^11 + 116*im^4*k^10 + 58*im^4*k^9 + 9*im^4*k^8 - 3*im^4*k^7 - im^4*k^6 - 9*im^3*k^15 - 66*im^3*k^14 - 165*im^3*k^13 - 107*im^3*k^12 + 265*im^3*k^11 + 637*im^3*k^10 + 589*im^3*k^9 + 255*im^3*k^8 + 28*im^3*k^7 - 15*im^3*k^6 - 4*im^3*k^5 + 4*im^2*k^10 + 12*im^2*k^9 + 4*im^2*k^8 - 24*im^2*k^7 - 36*im^2*k^6 - 20*im^2*k^5 - 4*im^2*k^4) * h2

set_option maxHeartbeats 0 in
lemma iso_J2 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * (2 * dMu k im * dXi2 k im + (Mu k im) * ddXi2 k im) + A1 k * (Mu k im) * dXi2 k im = C2 k * ((1 - 11 * (Xi2 k im) - (Xi2 k im) ^ 2) * (Xi2 k im) - (11 * (Xi2 k im) + 2 * (Xi2 k im) ^ 2) * (Xi2 k im)) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (-4*im^3*k^13 - 32*im^3*k^12 - 76*im^3*k^11 - 28*im^3*k^10 + 156*im^3*k^9 + 276*im^3*k^8 + 188*im^3*k^7 + 44*im^3*k^6 - 8*im^3*k^5 - 4*im^3*k^4 - 27*im^2*k^12 - 169*im^2*k^11 - 328*im^2*k^10 - 48*im^2*k^9 + 666*im^2*k^8 + 978*im^2*k^7 + 576*im^2*k^6 + 112*im^2*k^5 - 23*im^2*k^4 - 9*im^2*k^3 + 4*im*k^7 + 8*im*k^6 - 4*im*k^5 - 20*im*k^4 - 16*im*k^3 - 4*im*k^2) * h2

set_option maxHeartbeats 0 in
lemma iso_J3 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    A2 k * ddMu k im + A1 k * dMu k im + A0 k * (Mu k im) = -(C2 k * (3 * (Xi2 k im) + (Xi2 k im) ^ 2)) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (-2*im^2*k^10 - 14*im^2*k^9 - 24*im^2*k^8 + 10*im^2*k^7 + 68*im^2*k^6 + 70*im^2*k^5 + 24*im^2*k^4 - 2*im^2*k^3 - 2*im^2*k^2 - 9*im*k^9 - 46*im*k^8 - 66*im*k^7 + 16*im*k^6 + 122*im*k^5 + 110*im*k^4 + 34*im*k^3 - im*k) * h2

set_option maxHeartbeats 0 in
lemma iso_E3 (k ip im : R) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    (1 + 3 * (Xi k ip) + 19 * (Xi k ip) ^ 2) - (Mu k im) * (1 + 3 * (Xi2 k im) + 19 * (Xi2 k im) ^ 2) = -(k ^ 3 * W3 k * ip ^ 4 * im ^ 3) := by
  have h3 : 2 * ip * im - ip - im = 0 := by linear_combination im * h1 + ip * h2
  simp only [Xi, dXi, ddXi, Xi2, dXi2, ddXi2, Mu, dMu, ddMu, A2, A1, A0, C1, C2, W3]
  linear_combination (19*im^3*ip^3*k^11 + 133*im^3*ip^3*k^10 + 396*im^3*ip^3*k^9 + 669*im^3*ip^3*k^8 + 490*im^3*ip^3*k^7 + 927*im^3*ip^3*k^6 - 1052*im^3*ip^3*k^5 + 1919*im^3*ip^3*k^4 - 2285*im^3*ip^3*k^3 + 2432*im^3*ip^3*k^2 - 2432*im^3*ip^3*k + 2432*im^3*ip^3 + 19*im^3*ip^2*k^10 + 114*im^3*ip^2*k^9 + 282*im^3*ip^2*k^8 + 387*im^3*ip^2*k^7 + 103*im^3*ip^2*k^6 + 824*im^3*ip^2*k^5 - 1876*im^3*ip^2*k^4 + 3795*im^3*ip^2*k^3 - 6080*im^3*ip^2*k^2 + 8512*im^3*ip^2*k - 10944*im^3*ip^2 + 19*im^3*ip*k^9 + 95*im^3*ip*k^8 + 187*im^3*ip*k^7 + 200*im^3*ip*k^6 - 97*im^3*ip*k^5 + 921*im^3*ip*k^4 - 2797*im^3*ip*k^3 + 6592*im^3*ip*k^2 - 12672*im^3*ip*k + 21184*im^3*ip + 19*im^3*k^8 + 76*im^3*k^7 + 111*im^3*k^6 + 89*im^3*k^5 - 186*im^3*k^4 + 1107*im^3*k^3 - 3904*im^3*k^2 + 10496*im^3*k - 23168*im^3 + 19*ip^3*k^5 - 95*ip^3*k^4 + 209*ip^3*k^3 - 285*ip^3*k^2 + 304*ip^3*k - 304*ip^3 + 19*ip^2*k^4 - 114*ip^2*k^3 + 323*ip^2*k^2 - 608*ip^2*k + 912*ip^2 + 19*ip*k^3 - 130*ip*k^2 + 447*ip*k - 1052*ip + 19*k^2 - 149*k + 596) * h1
    + (3*im^2*k^5 - 10*im^2*k^4 + 195*im^2*k^3 - 912*im^2*k^2 + 2992*im^2*k - 7504*im^2 + 19*im*k^3 - 167*im*k^2 + 748*im*k - 2244*im - 19*k^2 + 149*k - 597) * h2
    + (-1216*im^2*ip^3 + 6080*im^2*ip^2 - 13024*im^2*ip + 15664*im^2 - 608*im*ip^3 + 2736*im*ip^2 - 5144*im*ip + 5260*im - 304*ip^3 + 1216*ip^2 - 1964*ip + 1648) * h3

end IsoAlg

end OMA.H4


/-! H4 of oeis-a329478.R1, part P: the 2-isogeny for truncated series, `F_M(ξ) ≡ μ F_M(ξ') (mod X^M)`. -/

namespace OMA.H4

open Polynomial

section Pull

variable {R : Type*} [CommRing R]

lemma IsDer.intCast {D : R →+ R} (hD : IsDer D) (n : ℤ) : D (n : R) = 0 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hD.natCast m
  · rw [Int.cast_neg, map_neg, Int.cast_natCast, hD.natCast, neg_zero]

/-- Evaluation of an integer polynomial at an element of a ring. -/
noncomputable def ev (x : R) : ℤ[X] →+* R := eval₂RingHom (Int.castRingHom R) x

lemma ev_X (x : R) : ev x X = x := by simp [ev]

lemma ev_C (x : R) (a : ℤ) : ev x (C a) = (a : R) := by simp [ev]

lemma ev_monomial (x : R) (n : ℕ) (a : ℤ) : ev x (monomial n a) = (a : R) * x ^ n := by
  simp [ev, eval₂_monomial]

/-- Chain rule. -/
lemma ev_der {D : R →+ R} (hD : IsDer D) (x : R) (f : ℤ[X]) :
    D (ev x f) = ev x (derivative f) * D x := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]; ring
  | monomial n a =>
    rw [derivative_monomial, ev_monomial, ev_monomial, hD, hD.intCast, hD.pow']
    push_cast
    ring

lemma der_inv_p {D : R →+ R} (hD : IsDer D) (k ip : R) (hk : D k = 1) (h1 : ip * (1 + k) = 1) :
    D ip = -ip ^ 2 := by
  have e := congrArg D h1
  rw [hD, hD.one, map_add, hD.one, hk] at e
  linear_combination ip * e - D ip * h1

lemma der_inv_m {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (h2 : im * (1 - k) = 1) :
    D im = im ^ 2 := by
  have e := congrArg D h2
  rw [hD, hD.one, map_sub, hD.one, hk] at e
  linear_combination im * e - D im * h2

lemma der_Xi {D : R →+ R} (hD : IsDer D) (k ip : R) (hk : D k = 1) (hip : D ip = -ip ^ 2) :
    D (Xi k ip) = dXi k ip := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Xi dXi
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, hip, hD.one, hD.ofNat]
  push_cast
  ring

lemma der_dXi {D : R →+ R} (hD : IsDer D) (k ip : R) (hk : D k = 1) (hip : D ip = -ip ^ 2) :
    D (dXi k ip) = ddXi k ip := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold dXi ddXi
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, hip, hD.one, hD.ofNat]
  push_cast
  ring

lemma der_Xi2 {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (him : D im = im ^ 2) :
    D (Xi2 k im) = dXi2 k im := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Xi2 dXi2
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, him, hD.one, hD.ofNat]
  push_cast
  ring

lemma der_dXi2 {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (him : D im = im ^ 2) :
    D (dXi2 k im) = ddXi2 k im := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold dXi2 ddXi2
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, him, hD.one, hD.ofNat]
  push_cast
  ring

lemma der_Mu {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (him : D im = im ^ 2) :
    D (Mu k im) = dMu k im := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold Mu dMu
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, him, hD.one, hD.ofNat]
  push_cast
  ring

lemma der_dMu {D : R →+ R} (hD : IsDer D) (k im : R) (hk : D k = 1) (him : D im = im ^ 2) :
    D (dMu k im) = ddMu k im := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  unfold dMu ddMu
  simp only [h', hD.pow', map_sub, map_add, map_neg, hk, him, hD.one, hD.ofNat]
  push_cast
  ring

lemma ev_Lp (x : R) (f : ℤ[X]) :
    ev x (Lp f) = (1 - 11 * x - x ^ 2) * (x * (ev x (derivative f) + x * ev x (derivative (derivative f))))
      - (11 * x + 2 * x ^ 2) * (x * ev x (derivative f)) - (3 * x + x ^ 2) * ev x f := by
  unfold Lp
  simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_one, ev_X, derivative_mul, derivative_X,
    one_mul]
  try ring

/-- The pull-back of `L` along `ξ`. -/
theorem pull1 {D : R →+ R} (hD : IsDer D) (k ip im : R) (hk : D k = 1) (h1 : ip * (1 + k) = 1)
    (h2 : im * (1 - k) = 1) (f : ℤ[X]) :
    A2 k * D (D (ev (Xi k ip) f)) + A1 k * D (ev (Xi k ip) f) + A0 k * ev (Xi k ip) f
      = C1 k im * ev (Xi k ip) (Lp f) := by
  have hip := der_inv_p hD k ip hk h1
  have c1 := ev_der hD (Xi k ip) f
  have c2 := ev_der hD (Xi k ip) (derivative f)
  rw [der_Xi hD k ip hk hip] at c1 c2
  have e2 : D (D (ev (Xi k ip) f)) = ev (Xi k ip) (derivative f) * ddXi k ip
      + ev (Xi k ip) (derivative (derivative f)) * dXi k ip * dXi k ip := by
    rw [c1, hD, c2, der_dXi hD k ip hk hip]
  rw [e2, c1, ev_Lp]
  linear_combination (ev (Xi k ip) (derivative (derivative f))) * iso_I1 k ip im h1 h2
    + (ev (Xi k ip) (derivative f)) * iso_I2 k ip im h1 h2 + (ev (Xi k ip) f) * iso_I3 k ip im h1 h2

/-- The pull-back of `L` along `ξ'`, twisted by `μ`. -/
theorem pull2 {D : R →+ R} (hD : IsDer D) (k ip im : R) (hk : D k = 1) (h1 : ip * (1 + k) = 1)
    (h2 : im * (1 - k) = 1) (f : ℤ[X]) :
    A2 k * D (D (Mu k im * ev (Xi2 k im) f)) + A1 k * D (Mu k im * ev (Xi2 k im) f)
        + A0 k * (Mu k im * ev (Xi2 k im) f)
      = C2 k * ev (Xi2 k im) (Lp f) := by
  have him := der_inv_m hD k im hk h2
  have c1 := ev_der hD (Xi2 k im) f
  have c2 := ev_der hD (Xi2 k im) (derivative f)
  rw [der_Xi2 hD k im hk him] at c1 c2
  have e1 : D (Mu k im * ev (Xi2 k im) f)
      = Mu k im * (ev (Xi2 k im) (derivative f) * dXi2 k im) + dMu k im * ev (Xi2 k im) f := by
    rw [hD, c1, der_Mu hD k im hk him]
  have e2 : D (D (Mu k im * ev (Xi2 k im) f))
      = Mu k im * (ev (Xi2 k im) (derivative f) * ddXi2 k im
          + ev (Xi2 k im) (derivative (derivative f)) * dXi2 k im * dXi2 k im)
        + 2 * dMu k im * (ev (Xi2 k im) (derivative f) * dXi2 k im) + ddMu k im * ev (Xi2 k im) f := by
    rw [e1, map_add, hD, hD, hD, c2, c1, der_Mu hD k im hk him, der_dXi2 hD k im hk him,
      der_dMu hD k im hk him]
    ring
  rw [e2, e1, ev_Lp]
  linear_combination (ev (Xi2 k im) (derivative (derivative f))) * iso_J1 k ip im h1 h2
    + (ev (Xi2 k im) (derivative f)) * iso_J2 k ip im h1 h2 + (ev (Xi2 k im) f) * iso_J3 k ip im h1 h2

/-- The operator on `k^(i+1) g`. -/
lemma mfrak_pow {D : R →+ R} (hD : IsDer D) (k : R) (hk : D k = 1) (i : ℕ) (g : R) :
    A2 k * D (D (k ^ (i + 1) * g)) + A1 k * D (k ^ (i + 1) * g) + A0 k * (k ^ (i + 1) * g)
      = k ^ (i + 1) * ((k - 1) * (k + 1) ^ 2 * (k ^ 2 - k - 1) * (k ^ 2 + 4 * k - 1)
            * (k ^ 2 * D (D g) + 2 * ((i : R) + 1) * k * D g + ((i : R) + 1) * (i : R) * g)
          + (k + 1) * (3 * k ^ 6 + 10 * k ^ 5 + k ^ 4 - 36 * k ^ 3 + 5 * k ^ 2 + 10 * k - 1)
            * (k * D g + ((i : R) + 1) * g)
          + k * ((k - 1) * (k ^ 2 + 4 * k - 1) * (k ^ 3 + k ^ 2 + 7 * k + 3)) * g) := by
  have h' : ∀ a b, D (a * b) = a * D b + D a * b := hD
  have hp1 : D (k ^ (i + 1)) = ((i : R) + 1) * k ^ i := by
    rw [hD.pow', hk, Nat.add_sub_cancel, Nat.cast_succ]; ring
  have hp0 : D (k ^ i) * k = (i : R) * k ^ i := by
    rw [hD.pow', hk]
    rcases i with _ | l
    · simp
    · rw [Nat.add_sub_cancel]; ring
  have d1 : D (k ^ (i + 1) * g) = k ^ (i + 1) * D g + ((i : R) + 1) * k ^ i * g := by
    rw [h', hp1]
  have d2 : D (D (k ^ (i + 1) * g))
      = k ^ (i + 1) * D (D g) + 2 * ((i : R) + 1) * k ^ i * D g + ((i : R) + 1) * D (k ^ i) * g := by
    rw [d1]
    simp only [map_add, h', hp1, hD.natCast, hD.one]
    ring
  rw [d2, d1]
  unfold A2 A1 A0
  linear_combination (((i : R) + 1) * ((k - 1) * (k + 1) ^ 2 * (k ^ 2 - k - 1) * (k ^ 2 + 4 * k - 1)) * k * g) * hp0

end Pull

section F4

/-- The derivative of integral power series as an additive map. -/
noncomputable def dP : PowerSeries ℤ →+ PowerSeries ℤ :=
  AddMonoidHom.mk' (fun f => PowerSeries.derivative ℤ f)
    (fun a b => map_add (PowerSeries.derivative ℤ) a b)

lemma dP_apply (f : PowerSeries ℤ) : dP f = PowerSeries.derivative ℤ f := rfl

lemma isDer_dP : IsDer dP := by
  intro a b
  simp only [dP_apply, Derivation.leibniz, smul_eq_mul]
  ring

lemma dP_X : dP PowerSeries.X = 1 := by
  rw [dP_apply]; exact PowerSeries.derivative_X

/-- `1/(1+X)`. -/
noncomputable def ipP : PowerSeries ℤ := PowerSeries.invOfUnit (1 + PowerSeries.X) 1

/-- `1/(1-X)`. -/
noncomputable def imP : PowerSeries ℤ := PowerSeries.invOfUnit (1 - PowerSeries.X) 1

lemma ipP_mul : ipP * (1 + PowerSeries.X) = 1 := by
  rw [mul_comm]; exact PowerSeries.mul_invOfUnit _ _ (by simp)

lemma imP_mul : imP * (1 - PowerSeries.X) = 1 := by
  rw [mul_comm]; exact PowerSeries.mul_invOfUnit _ _ (by simp)

/-- A solution modulo `X^M` with vanishing constant term vanishes modulo `X^M`. -/
theorem uniq (g : PowerSeries ℤ) (M : ℕ) (h0 : PowerSeries.constantCoeff g = 0)
    (hM : (PowerSeries.X : PowerSeries ℤ) ^ M ∣ A2 PowerSeries.X * dP (dP g)
      + A1 PowerSeries.X * dP g + A0 PowerSeries.X * g) :
    (PowerSeries.X : PowerSeries ℤ) ^ M ∣ g := by
  have key : ∀ j, j ≤ M → (PowerSeries.X : PowerSeries ℤ) ^ j ∣ g := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ i ih =>
      intro hj
      rcases i with _ | i
      · simpa using PowerSeries.X_dvd_iff.mpr h0
      · obtain ⟨g', hg'⟩ := ih (by omega)
        rw [hg', mfrak_pow isDer_dP PowerSeries.X dP_X i g'] at hM
        obtain ⟨c, hc⟩ := hM
        obtain ⟨n, hn⟩ : ∃ n, M = (i + 1) + (n + 1) := ⟨M - (i + 1) - 1, by omega⟩
        rw [hn, pow_add PowerSeries.X (i + 1) (n + 1),
          mul_assoc (PowerSeries.X ^ (i + 1)) (PowerSeries.X ^ (n + 1)) c] at hc
        have hE := mul_left_cancel₀ (pow_ne_zero (i + 1) (PowerSeries.X_ne_zero (R := ℤ))) hc
        have hcc := congrArg PowerSeries.constantCoeff hE
        have hc0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * c) = 0 := by
          rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero n), zero_mul]
        rw [hc0] at hcc
        simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat, map_natCast,
          PowerSeries.constantCoeff_X] at hcc
        have hsq : ((i : ℤ) + 1) ^ 2 * PowerSeries.constantCoeff g' = 0 := by
          linear_combination -hcc
        have hg0 : PowerSeries.constantCoeff g' = 0 := by
          rcases mul_eq_zero.mp hsq with h | h
          · exact absurd h (pow_ne_zero 2 (by omega))
          · exact h
        obtain ⟨g'', hg''⟩ := PowerSeries.X_dvd_iff.mpr hg0
        exact ⟨g'', by rw [hg', hg'']; ring⟩
  exact key M le_rfl

end F4

end OMA.H4


/-! H4 of oeis-a329478.R1, part Q: the isogeny relation for the Hasse polynomial `F_p` modulo `p`. -/

namespace OMA.H4

open Polynomial

section Basics

variable {R : Type*} [CommRing R]

/-- `F_M(x) = Σ_{n<M} u_n x^n` for an element `x`. -/
def Fe (u : ℕ → ℤ) (M : ℕ) (x : R) : R := ∑ n ∈ Finset.range M, ((u n : ℤ) : R) * x ^ n

lemma ev_FF (x : R) (u : ℕ → ℤ) (M : ℕ) : ev x (FF u M : ℤ[X]) = Fe u M x := by
  unfold FF Fe
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [ev_X, ev_C]

lemma eval_FF (x : R) (u : ℕ → ℤ) (M : ℕ) : eval x (FF u M : R[X]) = Fe u M x := by
  unfold FF Fe
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [eval_mul, eval_pow, eval_X, eval_C]

lemma ev_hom {R' : Type*} [CommRing R'] (Φ : R →+* R') (x : R) (f : ℤ[X]) : Φ (ev x f) = ev (Φ x) f := by
  unfold ev
  rw [coe_eval₂RingHom, coe_eval₂RingHom, hom_eval₂,
    show Φ.comp (Int.castRingHom R) = Int.castRingHom R' from RingHom.ext_int _ _]

lemma Xi_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (k ip : R) : Φ (Xi k ip) = Xi (Φ k) (Φ ip) := by
  unfold Xi
  simp only [map_mul, map_pow, map_sub, map_one]

lemma Xi2_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (k im : R) : Φ (Xi2 k im) = Xi2 (Φ k) (Φ im) := by
  unfold Xi2
  simp only [map_mul, map_pow, map_add, map_one]

lemma Mu_map {R' : Type*} [CommRing R'] (Φ : R →+* R') (k im : R) : Φ (Mu k im) = Mu (Φ k) (Φ im) := by
  unfold Mu
  simp only [map_mul, map_pow, map_add, map_one]

lemma add_pow_p (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (a b : R) : (a + b) ^ p = a ^ p + b ^ p := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a b
  rw [hr, hpR]
  ring

lemma sub_pow_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpR : (p : R) = 0) (a b : R) :
    (a - b) ^ p = a ^ p - b ^ p := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [sub_eq_add_neg, add_pow_p p hp hpR, hodd.neg_pow]
  ring

lemma Fe_three (p : ℕ) (hp : p.Prime) (hpR : (p : R) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : R) = 3) (hu2p : ((u (2 * p) : ℤ) : R) = 19) (x : R) :
    Fe u (3 * p) x = Fe u p x * (1 + 3 * x ^ p + 19 * x ^ (2 * p)) := by
  have h := congrArg (eval x) (FF_three p hp hpR u hu0 hu1 hur hup hu2p)
  rw [eval_FF, eval_mul, eval_FF] at h
  rw [h]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]

/-- The cleared polynomial for `ξ'`. -/
noncomputable def Pl1 (S : Type*) [CommRing S] (u : ℕ → ℤ) (p : ℕ) : S[X] :=
  ∑ n ∈ Finset.range p, ((u n : ℤ) : S[X]) * X ^ (2 * n) * (1 + X) ^ n * (1 - X) ^ (p - 1 - n)

/-- The cleared polynomial for `ξ`. -/
noncomputable def Pl2 (S : Type*) [CommRing S] (u : ℕ → ℤ) (p : ℕ) : S[X] :=
  ∑ n ∈ Finset.range p, ((u n : ℤ) : S[X]) * X ^ n * (1 - X) ^ (2 * n) * (1 + X) ^ (2 * (p - 1 - n))

lemma Pl1_hom {S : Type*} [CommRing S] (ψ : S[X] →+* R) (k im : R) (hψ : ψ X = k)
    (h2 : im * (1 - k) = 1) (u : ℕ → ℤ) (p : ℕ) :
    ψ (Pl1 S u p) = (1 - k) ^ (p - 1) * Fe u p (Xi2 k im) := by
  unfold Pl1 Fe
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hu : (im * (1 - k)) ^ n = 1 := by rw [h2, one_pow]
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_intCast, hψ]
  have e : (1 - k) ^ (p - 1) = (1 - k) ^ (p - 1 - n) * (1 - k) ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  unfold Xi2
  simp only [mul_pow, ← pow_mul] at hu ⊢
  linear_combination (-(((u n : ℤ) : R) * k ^ (2 * n) * (1 + k) ^ n * (1 - k) ^ (p - 1 - n))) * hu

lemma Pl2_hom {S : Type*} [CommRing S] (ψ : S[X] →+* R) (k ip : R) (hψ : ψ X = k)
    (h1 : ip * (1 + k) = 1) (u : ℕ → ℤ) (p : ℕ) :
    ψ (Pl2 S u p) = (1 + k) ^ (2 * (p - 1)) * Fe u p (Xi k ip) := by
  unfold Pl2 Fe
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  have hu : (ip * (1 + k)) ^ (2 * n) = 1 := by rw [h1, one_pow]
  simp only [map_mul, map_pow, map_add, map_sub, map_one, map_intCast, hψ]
  have e : (1 + k) ^ (2 * (p - 1)) = (1 + k) ^ (2 * (p - 1 - n)) * (1 + k) ^ (2 * n) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  unfold Xi
  simp only [mul_pow, ← pow_mul] at hu ⊢
  linear_combination (-(((u n : ℤ) : R) * k ^ n * (1 - k) ^ (2 * n) * (1 + k) ^ (2 * (p - 1 - n)))) * hu

lemma Pl1_map {S : Type*} [CommRing S] (u : ℕ → ℤ) (p : ℕ) :
    (Pl1 ℤ u p).map (Int.castRingHom S) = Pl1 S u p := by
  unfold Pl1
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_intCast]

lemma Pl2_map {S : Type*} [CommRing S] (u : ℕ → ℤ) (p : ℕ) :
    (Pl2 ℤ u p).map (Int.castRingHom S) = Pl2 S u p := by
  unfold Pl2
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_intCast]

lemma deg_term {S : Type*} [CommRing S] (z : ℤ) (a b c : ℕ) :
    (((z : ℤ) : S[X]) * X ^ a * (1 + X) ^ b * (1 - X) ^ c).natDegree ≤ a + b + c := by
  have h1 : ((1 : S[X]) + X).natDegree ≤ 1 := by compute_degree
  have h2 : ((1 : S[X]) - X).natDegree ≤ 1 := by compute_degree
  have h0 : (((z : ℤ) : S[X])).natDegree ≤ 0 := (natDegree_intCast (R := S) z).le
  have e1 := natDegree_mul_le_of_le h0 (natDegree_X_pow_le (R := S) a)
  have e2 := natDegree_mul_le_of_le e1 (natDegree_pow_le_of_le b h1)
  have e3 := natDegree_mul_le_of_le e2 (natDegree_pow_le_of_le c h2)
  omega

lemma deg_term2 {S : Type*} [CommRing S] (z : ℤ) (a b c : ℕ) :
    (((z : ℤ) : S[X]) * X ^ a * (1 - X) ^ c * (1 + X) ^ b).natDegree ≤ a + b + c := by
  have h1 : ((1 : S[X]) + X).natDegree ≤ 1 := by compute_degree
  have h2 : ((1 : S[X]) - X).natDegree ≤ 1 := by compute_degree
  have h0 : (((z : ℤ) : S[X])).natDegree ≤ 0 := (natDegree_intCast (R := S) z).le
  have e1 := natDegree_mul_le_of_le h0 (natDegree_X_pow_le (R := S) a)
  have e2 := natDegree_mul_le_of_le e1 (natDegree_pow_le_of_le c h2)
  have e3 := natDegree_mul_le_of_le e2 (natDegree_pow_le_of_le b h1)
  omega

end Basics

section F4thm

lemma cc_ev (x : PowerSeries ℤ) (hx : PowerSeries.constantCoeff x = 0) (f : ℤ[X]) :
    PowerSeries.constantCoeff (ev x f) = f.coeff 0 := by
  unfold ev
  rw [coe_eval₂RingHom, hom_eval₂, hx, eval₂_at_zero]
  simp

lemma FF_coeff_zero (u : ℕ → ℤ) (m : ℕ) : (FF u (m + 1) : ℤ[X]).coeff 0 = u 0 := by
  unfold FF
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hb), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h

/-- The 2-isogeny for truncated series. -/
theorem F4 (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (M : ℕ) :
    (PowerSeries.X : PowerSeries ℤ) ^ M ∣ ev (Xi PowerSeries.X ipP) (FF u M)
      - Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u M) := by
  rcases M with _ | m
  · simp
  have hξ : PowerSeries.constantCoeff (Xi PowerSeries.X ipP) = 0 := by simp [Xi]
  have hξ2 : PowerSeries.constantCoeff (Xi2 PowerSeries.X imP) = 0 := by simp [Xi2]
  have hμ : PowerSeries.constantCoeff (Mu PowerSeries.X imP) = 1 := by
    simp [Mu, imP, PowerSeries.constantCoeff_invOfUnit]
  apply uniq
  · rw [map_sub, map_mul, cc_ev _ hξ, cc_ev _ hξ2, hμ, FF_coeff_zero]
    ring
  · have p1 := pull1 isDer_dP PowerSeries.X ipP imP dP_X ipP_mul imP_mul (FF u (m + 1))
    have p2 := pull2 isDer_dP PowerSeries.X ipP imP dP_X ipP_mul imP_mul (FF u (m + 1))
    have hdvd : (X : ℤ[X]) ^ (m + 1) ∣ Lp (FF u (m + 1) : ℤ[X]) := by
      rw [Lp_FF u hu0 hu1 hur m]
      exact dvd_neg.mpr ((dvd_mul_left _ _).mul_right _)
    obtain ⟨Q, hQ⟩ := hdvd
    have hX1 : (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) ∣ Xi PowerSeries.X ipP ^ (m + 1) :=
      pow_dvd_pow_of_dvd ⟨(1 - PowerSeries.X) ^ 2 * ipP ^ 2, by unfold Xi; ring⟩ (m + 1)
    have hX2 : (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) ∣ Xi2 PowerSeries.X imP ^ (m + 1) :=
      pow_dvd_pow_of_dvd ⟨PowerSeries.X * (1 + PowerSeries.X) * imP, by unfold Xi2; ring⟩ (m + 1)
    have e : A2 PowerSeries.X * dP (dP (ev (Xi PowerSeries.X ipP) (FF u (m + 1))
            - Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u (m + 1))))
          + A1 PowerSeries.X * dP (ev (Xi PowerSeries.X ipP) (FF u (m + 1))
            - Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u (m + 1)))
          + A0 PowerSeries.X * (ev (Xi PowerSeries.X ipP) (FF u (m + 1))
            - Mu PowerSeries.X imP * ev (Xi2 PowerSeries.X imP) (FF u (m + 1)))
        = C1 PowerSeries.X imP * ev (Xi PowerSeries.X ipP) (Lp (FF u (m + 1)))
          - C2 PowerSeries.X * ev (Xi2 PowerSeries.X imP) (Lp (FF u (m + 1))) := by
      rw [← p1, ← p2, map_sub, map_sub]
      ring
    rw [e, hQ]
    simp only [map_mul, map_pow, ev_X]
    apply dvd_sub
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hX1 _) _
    · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hX2 _) _

end F4thm

section ModP

variable (p : ℕ)

/-- Reduction of power series modulo `p`. -/
noncomputable def Psi : PowerSeries ℤ →+* PowerSeries (ZMod p) :=
  PowerSeries.map (Int.castRingHom (ZMod p))

lemma Psi_X : Psi p PowerSeries.X = PowerSeries.X := by
  unfold Psi; exact PowerSeries.map_X _

lemma p_zero_K : ((p : ℕ) : PowerSeries (ZMod p)) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (PowerSeries (ZMod p))) p, ZMod.natCast_self, map_zero]

lemma cast_K (z : ℤ) (c : ZMod p) (h : ((z : ℤ) : ZMod p) = c) :
    ((z : ℤ) : PowerSeries (ZMod p)) = algebraMap (ZMod p) (PowerSeries (ZMod p)) c := by
  rw [← h, map_intCast]

/-- The core of the polynomial identity: from the truncated relation with `M = 3p`. -/
theorem Pl_core (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (ip im : PowerSeries (ZMod p))
    (hip : ip * (1 + PowerSeries.X) = 1) (him : im * (1 - PowerSeries.X) = 1)
    (T1 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ Fe u p (Xi PowerSeries.X ip)
          * (1 + 3 * Xi PowerSeries.X ip ^ p + 19 * Xi PowerSeries.X ip ^ (2 * p))
        - Mu PowerSeries.X im * (Fe u p (Xi2 PowerSeries.X im)
          * (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)))) :
    Pl1 (ZMod p) u p = Pl2 (ZMod p) u p := by
  have hpK := p_zero_K p
  have hp1 : 1 ≤ p := hp.one_lt.le
  -- Frobenius
  have hadd : (1 + PowerSeries.X : PowerSeries (ZMod p)) ^ p = 1 + PowerSeries.X ^ p := by
    rw [add_pow_p p hp hpK, one_pow]
  have hsub : (1 - PowerSeries.X : PowerSeries (ZMod p)) ^ p = 1 - PowerSeries.X ^ p := by
    rw [sub_pow_p p hp hp2 hpK, one_pow]
  have h1p : ip ^ p * (1 + PowerSeries.X ^ p) = 1 := by
    rw [← hadd, ← mul_pow, hip, one_pow]
  have h2p : im ^ p * (1 - PowerSeries.X ^ p) = 1 := by
    rw [← hsub, ← mul_pow, him, one_pow]
  have x1 : Xi (PowerSeries.X ^ p) (ip ^ p) = (Xi PowerSeries.X ip) ^ p := by
    unfold Xi; rw [← hsub]; simp only [mul_pow, ← pow_mul]; ring
  have x2 : Xi2 (PowerSeries.X ^ p) (im ^ p) = (Xi2 PowerSeries.X im) ^ p := by
    unfold Xi2; rw [← hadd]; simp only [mul_pow, ← pow_mul]; ring
  have x3 : Mu (PowerSeries.X ^ p) (im ^ p) = (Mu PowerSeries.X im) ^ p := by
    unfold Mu; rw [← hadd]; simp only [mul_pow, ← pow_mul]; ring
  have E3 := iso_E3 (PowerSeries.X ^ p) (ip ^ p) (im ^ p) h1p h2p
  rw [x1, x2, x3] at E3
  have T2 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ (1 + 3 * Xi PowerSeries.X ip ^ p + 19 * Xi PowerSeries.X ip ^ (2 * p))
        - Mu PowerSeries.X im ^ p
          * (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)) :=
    ⟨-(W3 (PowerSeries.X ^ p) * (ip ^ p) ^ 4 * (im ^ p) ^ 3), by linear_combination E3⟩
  -- combine
  have hpow : Mu PowerSeries.X im ^ p = Mu PowerSeries.X im * Mu PowerSeries.X im ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  have T3 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ Mu PowerSeries.X im * ((1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p))
          * (Mu PowerSeries.X im ^ (p - 1) * Fe u p (Xi PowerSeries.X ip) - Fe u p (Xi2 PowerSeries.X im))) := by
    have h := dvd_sub T1 (Dvd.dvd.mul_left T2 (Fe u p (Xi PowerSeries.X ip)))
    have e : Fe u p (Xi PowerSeries.X ip)
          * (1 + 3 * Xi PowerSeries.X ip ^ p + 19 * Xi PowerSeries.X ip ^ (2 * p))
        - Mu PowerSeries.X im * (Fe u p (Xi2 PowerSeries.X im)
          * (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)))
        - Fe u p (Xi PowerSeries.X ip)
          * ((1 + 3 * Xi PowerSeries.X ip ^ p + 19 * Xi PowerSeries.X ip ^ (2 * p))
            - Mu PowerSeries.X im ^ p
              * (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)))
        = Mu PowerSeries.X im * ((1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p))
          * (Mu PowerSeries.X im ^ (p - 1) * Fe u p (Xi PowerSeries.X ip) - Fe u p (Xi2 PowerSeries.X im))) := by
      rw [hpow]; ring
    rw [e] at h
    exact h
  have hμu : IsUnit (Mu PowerSeries.X im) :=
    IsUnit.of_mul_eq_one (ip ^ 2 * (1 - PowerSeries.X)) (by
      unfold Mu
      linear_combination (ip * (1 + PowerSeries.X)) ^ 2 * him + (ip * (1 + PowerSeries.X) + 1) * hip)
  have hΦu : IsUnit (1 + 3 * Xi2 PowerSeries.X im ^ p + 19 * Xi2 PowerSeries.X im ^ (2 * p)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff (Xi2 PowerSeries.X im) = 0 := by simp [Xi2]
    have hp0 : p ≠ 0 := hp.ne_zero
    have h2p0 : 2 * p ≠ 0 := by omega
    simp [hc, hp0, h2p0]
  have T4 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ Mu PowerSeries.X im ^ (p - 1) * Fe u p (Xi PowerSeries.X ip) - Fe u p (Xi2 PowerSeries.X im) :=
    (hΦu.dvd_mul_left).mp ((hμu.dvd_mul_left).mp T3)
  have T5 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ (1 + PowerSeries.X) ^ (2 * (p - 1)) * Fe u p (Xi PowerSeries.X ip)
        - (1 - PowerSeries.X) ^ (p - 1) * Fe u p (Xi2 PowerSeries.X im) := by
    have h := Dvd.dvd.mul_left T4 ((1 - PowerSeries.X) ^ (p - 1))
    have hu : (im * (1 - PowerSeries.X)) ^ (p - 1) = 1 := by rw [him, one_pow]
    have e : (1 - PowerSeries.X) ^ (p - 1)
          * (Mu PowerSeries.X im ^ (p - 1) * Fe u p (Xi PowerSeries.X ip) - Fe u p (Xi2 PowerSeries.X im))
        = (1 + PowerSeries.X) ^ (2 * (p - 1)) * Fe u p (Xi PowerSeries.X ip)
          - (1 - PowerSeries.X) ^ (p - 1) * Fe u p (Xi2 PowerSeries.X im) := by
      unfold Mu
      simp only [mul_pow, ← pow_mul] at hu ⊢
      linear_combination ((1 + PowerSeries.X) ^ (2 * (p - 1)) * Fe u p (Xi PowerSeries.X ip)) * hu
    rw [e] at h
    exact h
  -- back to polynomials
  have c2 := Pl2_hom (S := ZMod p) (Polynomial.coeToPowerSeries.ringHom) PowerSeries.X ip
    Polynomial.coe_X hip u p
  have c1 := Pl1_hom (S := ZMod p) (Polynomial.coeToPowerSeries.ringHom) PowerSeries.X im
    Polynomial.coe_X him u p
  rw [← c2, ← c1, ← map_sub] at T5
  have hcoef : ∀ m, (Pl2 (ZMod p) u p - Pl1 (ZMod p) u p).coeff m = 0 := by
    intro m
    by_cases hm : m < 3 * p
    · have h := PowerSeries.X_pow_dvd_iff.mp T5 m hm
      rwa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] at h
    · apply coeff_eq_zero_of_natDegree_lt
      have d1 : (Pl1 (ZMod p) u p).natDegree ≤ 3 * p - 3 := by
        unfold Pl1
        apply natDegree_sum_le_of_forall_le
        intro n hn
        have hn' := Finset.mem_range.mp hn
        exact (deg_term _ _ _ _).trans (by omega)
      have d2 : (Pl2 (ZMod p) u p).natDegree ≤ 3 * p - 3 := by
        unfold Pl2
        apply natDegree_sum_le_of_forall_le
        intro n hn
        have hn' := Finset.mem_range.mp hn
        exact (deg_term2 _ _ _ _).trans (by omega)
      have d3 := (natDegree_sub_le (Pl2 (ZMod p) u p) (Pl1 (ZMod p) u p)).trans (max_le d2 d1)
      omega
  have hz : Pl2 (ZMod p) u p - Pl1 (ZMod p) u p = 0 :=
    Polynomial.ext (fun m => by rw [hcoef m, coeff_zero])
  exact (sub_eq_zero.mp hz).symm

/-- The polynomial identity behind the 2-isogeny, modulo `p`. -/
theorem Pl_eq (hp : p.Prime) (hp2 : p ≠ 2) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19) :
    Pl1 (ZMod p) u p = Pl2 (ZMod p) u p := by
  have hpK := p_zero_K p
  have hip : Psi p ipP * (1 + PowerSeries.X) = 1 := by
    have h := congrArg (Psi p) ipP_mul
    rwa [map_mul, map_add, map_one, Psi_X] at h
  have him : Psi p imP * (1 - PowerSeries.X) = 1 := by
    have h := congrArg (Psi p) imP_mul
    rwa [map_mul, map_sub, map_one, Psi_X] at h
  have T1 : (PowerSeries.X : PowerSeries (ZMod p)) ^ (3 * p)
      ∣ Fe u (3 * p) (Xi PowerSeries.X (Psi p ipP))
        - Mu PowerSeries.X (Psi p imP) * Fe u (3 * p) (Xi2 PowerSeries.X (Psi p imP)) := by
    have h := map_dvd (Psi p) (F4 u hu0 hu1 hur (3 * p))
    rwa [map_pow, Psi_X, map_sub, map_mul, ev_hom, ev_hom, Xi_map, Xi2_map, Mu_map, Psi_X, ev_FF, ev_FF]
      at h
  have hup' : ((u p : ℤ) : PowerSeries (ZMod p)) = 3 := by
    rw [cast_K p _ _ hup, map_ofNat]
  have hu2p' : ((u (2 * p) : ℤ) : PowerSeries (ZMod p)) = 19 := by
    rw [cast_K p _ _ hu2p, map_ofNat]
  rw [Fe_three p hp hpK u hu0 hu1 hur hup' hu2p', Fe_three p hp hpK u hu0 hu1 hur hup' hu2p'] at T1
  exact Pl_core p hp hp2 u (Psi p ipP) (Psi p imP) hip him T1

end ModP

section Elem

variable {B : Type*} [CommRing B]

/-- The isogeny relation at elements of a ring in which `p = 0`. -/
theorem iso_elem (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpB : (p : B) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1)
    (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (k ip im : B) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1) :
    (1 - k) ^ (p - 1) * Fe u p (Xi2 k im) = (1 + k) ^ (2 * (p - 1)) * Fe u p (Xi k ip) := by
  have hZ := Pl_eq p hp hp2 u hu0 hu1 hur hup hu2p
  have hB : Pl1 B u p = Pl2 B u p := by
    have hd : (Pl1 ℤ u p - Pl2 ℤ u p).map (Int.castRingHom B) = 0 := by
      ext m
      rw [coeff_map, coeff_zero]
      have hm : ((Pl1 ℤ u p - Pl2 ℤ u p).map (Int.castRingHom (ZMod p))).coeff m = 0 := by
        rw [Polynomial.map_sub, Pl1_map, Pl2_map, hZ, sub_self, coeff_zero]
      rw [coeff_map, eq_intCast, CharP.intCast_eq_zero_iff (ZMod p) p] at hm
      obtain ⟨c, hc⟩ := hm
      rw [eq_intCast, hc]
      push_cast
      rw [hpB, zero_mul]
    rw [Polynomial.map_sub, Pl1_map, Pl2_map] at hd
    exact sub_eq_zero.mp hd
  have e1 := Pl1_hom (S := B) (evalRingHom k) k im (by simp) h2 u p
  have e2 := Pl2_hom (S := B) (evalRingHom k) k ip (by simp) h1 u p
  rw [← e1, ← e2, hB]

end Elem

end OMA.H4


/-! H4 of oeis-a329478.R1, part G: the CM points are zeros of the Hasse polynomial `F_p`. -/

namespace OMA.H4

section Zyklus

variable {B : Type*} [CommRing B]

lemma unit_pow_cancel (a b c : B) (hab : a * b = 1) (n : ℕ) (h : a ^ n * c = 0) : c = 0 := by
  have h1 : (a * b) ^ n = 1 := by rw [hab, one_pow]
  have h2 : c = (a * b) ^ n * c := by rw [h1, one_mul]
  rw [h2, mul_pow]
  linear_combination (b ^ n) * h

/-- Reflection: if `z z' = -1`, then `z^(p-1) F_p(z') = F_p(z)`. -/
lemma Fe_reflect (p : ℕ) (hp : p.Prime) (hpB : (p : B) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (z z' : B) (hz : z * z' = -1) :
    z ^ (p - 1) * Fe u p z' = Fe u p z := by
  unfold Fe
  have hR : ∑ n ∈ Finset.range p, ((u n : ℤ) : B) * z ^ n
      = ∑ n ∈ Finset.range p, ((u (p - 1 - n) : ℤ) : B) * z ^ (p - 1 - n) :=
    (Finset.sum_range_reflect (fun n => ((u n : ℤ) : B) * z ^ n) p).symm
  rw [hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_range.mp hn
  rw [u_reflect p hp hpB u hu0 hu1 hur n hn', hup1]
  have e : z ^ (p - 1) = z ^ (p - 1 - n) * z ^ n := by
    rw [← pow_add]; congr 1; omega
  have hzn : (z * z') ^ n = (-1) ^ n := by rw [hz]
  rw [e]
  linear_combination (((u n : ℤ) : B) * z ^ (p - 1 - n)) * hzn

/-- The cycle of two 2-isogenies with multiplier `γ`, `γ² - γ + 4 = 0`. -/
theorem cyc (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hpB : (p : B) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1)
    (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1) (heul : ((-15 : ℤ) : B) ^ (p / 2) = -1)
    (k ip im k' ip' im' γ i2 : B) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1)
    (h1' : ip' * (1 + k') = 1) (h2' : im' * (1 - k') = 1)
    (h6 : Xi k' ip' = Xi2 k im) (h7 : Xi2 k' im' * Xi k ip = -1)
    (h8 : γ = (1 + k) ^ 2 * im * (1 + k') ^ 2 * im' * Xi k ip) (h9 : γ ^ 2 - γ + 4 = 0)
    (hi2 : 2 * i2 = 1) :
    Fe u p (Xi k ip) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hp1 : 1 ≤ p := hp.one_lt.le
  have I1 := iso_elem p hp hp2 hpB u hu0 hu1 hur hup hu2p k ip im h1 h2
  have I2 := iso_elem p hp hp2 hpB u hu0 hu1 hur hup hu2p k' ip' im' h1' h2'
  rw [h6] at I2
  have Rf := Fe_reflect p hp hpB u hu0 hu1 hur hup1 (Xi k ip) (Xi2 k' im') (by rw [mul_comm]; exact h7)
  set x := Xi k ip with hx
  set Fx := Fe u p x with hFx
  set Fw := Fe u p (Xi2 k' im') with hFw
  set F1 := Fe u p (Xi2 k im) with hF1
  -- F(x) * ((1-k)(1-k'))^(p-1) * (1 - γ^(p-1)) = 0
  have hγ : γ * ((1 - k) * (1 - k')) = (1 + k) ^ 2 * (1 + k') ^ 2 * x := by
    rw [h8]
    linear_combination ((1 + k) ^ 2 * (1 + k') ^ 2 * x * (im' * (1 - k'))) * h2
      + ((1 + k) ^ 2 * (1 + k') ^ 2 * x) * h2'
  have hγp : γ ^ (p - 1) * ((1 - k) ^ (p - 1) * (1 - k') ^ (p - 1))
      = (1 + k) ^ (2 * (p - 1)) * (1 + k') ^ (2 * (p - 1)) * x ^ (p - 1) := by
    rw [← mul_pow, ← mul_pow, hγ]
    simp only [mul_pow, ← pow_mul]
  have key0 : ((1 - k) ^ (p - 1) * (1 - k') ^ (p - 1)) * ((1 - γ ^ (p - 1)) * Fx) = 0 := by
    linear_combination ((1 - k') ^ (p - 1) * (1 - k) ^ (p - 1)) * (-Rf)
      + ((1 - k) ^ (p - 1) * x ^ (p - 1)) * I2
      + (x ^ (p - 1) * (1 + k') ^ (2 * (p - 1))) * I1 - Fx * hγp
  have key : ((1 - k) * (1 - k')) ^ (p - 1) * ((1 - γ ^ (p - 1)) * Fx) = 0 := by
    rw [mul_pow]; exact key0
  have key2 : (1 - γ ^ (p - 1)) * Fx = 0 :=
    unit_pow_cancel ((1 - k) * (1 - k')) (im * im') _
      (by linear_combination (im' * (1 - k')) * h2 + h2') (p - 1) key
  -- γ^p = 1 - γ
  have hδ2 : (2 * γ - 1) ^ 2 = ((-15 : ℤ) : B) := by
    push_cast
    linear_combination 4 * h9
  have hpodd : p = 2 * (p / 2) + 1 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hδp : (2 * γ - 1) ^ p = -(2 * γ - 1) := by
    conv_lhs => rw [hpodd]
    rw [pow_succ, pow_mul, hδ2, heul]
    ring
  have h2p : (2 : B) ^ p = 2 := by
    have h := add_pow_p p hp hpB (1 : B) 1
    rw [one_pow] at h
    have e2 : (1 : B) + 1 = 2 := by norm_num
    rw [e2] at h
    exact h
  have hδp2 : (2 * γ - 1) ^ p = 2 * γ ^ p - 1 := by
    rw [sub_pow_p p hp hp2 hpB, mul_pow, h2p, one_pow]
  have hγpow : γ ^ p = 1 - γ := by
    have h := hδp2.symm.trans hδp
    linear_combination i2 * h - (γ ^ p - 1 + γ) * hi2
  have hsplit : γ ^ p = γ * γ ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- (1 - γ^(p-1)) γ (2γ - 1) = -15
  have h15 : (1 - γ ^ (p - 1)) * (γ * (2 * γ - 1)) = ((-15 : ℤ) : B) := by
    rw [← hδ2]
    have h := hsplit.symm.trans hγpow
    linear_combination (-(2 * γ - 1)) * h
  have h15F : ((-15 : ℤ) : B) * Fx = 0 := by
    rw [← h15]
    linear_combination (γ * (2 * γ - 1)) * key2
  have hu3 := isUnit_natCast_of_lt (B := B) p hp hpB 3 (by norm_num) (by omega)
  have hu5 := isUnit_natCast_of_lt (B := B) p hp hpB 5 (by norm_num) (by omega)
  obtain ⟨v3, hv3⟩ := hu3.exists_right_inv
  obtain ⟨v5, hv5⟩ := hu5.exists_right_inv
  rw [Int.cast_neg, Int.cast_ofNat] at h15F
  rw [Nat.cast_ofNat] at hv3 hv5
  linear_combination (-(v3 * v5)) * h15F - (Fx * (5 * v5)) * hv3 - Fx * hv5

/-- From `F_p(X(k)) = 0` to the partner point `y = X'(κ)` and `-1/y`. -/
theorem y_chain (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hpB : (p : B) = 0) (u : ℕ → ℤ) (hu0 : u 0 = 1)
    (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup : ((u p : ℤ) : ZMod p) = 3) (hu2p : ((u (2 * p) : ℤ) : ZMod p) = 19)
    (hup1 : ((u (p - 1) : ℤ) : B) = 1)
    (k ip im κ iκp iκm yi : B) (h1 : ip * (1 + k) = 1) (h2 : im * (1 - k) = 1)
    (h10 : iκp * (1 + κ) = 1) (h11 : iκm * (1 - κ) = 1)
    (h13 : Xi κ iκp * Xi2 k im = -1) (h14 : yi * Xi2 κ iκm = 1)
    (hx : Fe u p (Xi k ip) = 0) :
    Fe u p (Xi2 κ iκm) = 0 ∧ Fe u p (-yi) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have I1 := iso_elem p hp hp2 hpB u hu0 hu1 hur hup hu2p k ip im h1 h2
  rw [hx, mul_zero] at I1
  have F1 : Fe u p (Xi2 k im) = 0 :=
    unit_pow_cancel (1 - k) im _ (by linear_combination h2) (p - 1) I1
  have R1 := Fe_reflect p hp hpB u hu0 hu1 hur hup1 (Xi2 k im) (Xi κ iκp)
    (by rw [mul_comm]; exact h13)
  rw [F1] at R1
  have F2 : Fe u p (Xi κ iκp) = 0 :=
    unit_pow_cancel (Xi2 k im) (-(Xi κ iκp)) _ (by linear_combination -h13) (p - 1) R1
  have I3 := iso_elem p hp hp2 hpB u hu0 hu1 hur hup hu2p κ iκp iκm h10 h11
  rw [F2, mul_zero] at I3
  have F3 : Fe u p (Xi2 κ iκm) = 0 :=
    unit_pow_cancel (1 - κ) iκm _ (by linear_combination h11) (p - 1) I3
  have R2 := Fe_reflect p hp hpB u hu0 hu1 hur hup1 (Xi2 κ iκm) (-yi) (by linear_combination -h14)
  rw [F3] at R2
  have F4' : Fe u p (-yi) = 0 :=
    unit_pow_cancel (Xi2 κ iκm) yi _ (by linear_combination h14) (p - 1) R2
  exact ⟨F3, F4'⟩

end Zyklus

end OMA.H4


/-! H4 of oeis-a329478.R1, part S: vanishing of `N_p(x)` modulo `p²` at pairs of zeros of `F_p`. -/

namespace OMA.H4

open Polynomial

section SatzI

lemma ee_cancel {B : Type*} [CommRing B] (y : B) (f : B[X]) (h : ee (X : B[X]) (C y) * f = 0) :
    f = 0 := by
  have h' : f + C y * (X * f) = 0 := by
    rw [← h]; unfold ee; ring
  ext n
  rw [coeff_zero]
  induction n with
  | zero =>
    have h0 := congrArg (fun q : B[X] => q.coeff 0) h'
    simp only [coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero, coeff_zero] at h0
    exact h0
  | succ n ih =>
    have h1 := congrArg (fun q : B[X] => q.coeff (n + 1)) h'
    simp only [coeff_add, coeff_C_mul, coeff_X_mul, ih, mul_zero, add_zero, coeff_zero] at h1
    exact h1

lemma Lt_zero_eq {B : Type*} [CommRing B] (y : B) (f : B[X]) :
    Lt (dX B) X (C y) 0 f = ee X (C y) ^ 2 * Lp f := by
  unfold Lt Lp phi
  simp only [dX_apply]
  ring

lemma Lt_neg_one {B : Type*} [CommRing B] (y : B) (g : B[X]) (h : Lt (dX B) X (C y) (-1) g = 0) :
    Lp (ee X (C y) * g) = 0 := by
  have h1 := Lt_mul_ee (isDer_dX B) (X : B[X]) (C y) (by simp [dX_apply]) (by simp [dX_apply]) (-1) g
  rw [h, mul_zero, show (-1 : B[X]) + 1 = 0 by ring, Lt_zero_eq, pow_two, mul_assoc] at h1
  exact ee_cancel y _ (ee_cancel y _ h1)

lemma FF_coeff' {B : Type*} [CommRing B] (u : ℕ → ℤ) (M n : ℕ) (hn : n < M) :
    (FF u M : B[X]).coeff n = ((u n : ℤ) : B) := by
  unfold FF
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · simp
  · intro b _ hb
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hb), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hn) h

lemma eval_FF' {B : Type*} [CommRing B] (u : ℕ → ℤ) (M : ℕ) (x : B) :
    eval x (FF u M : B[X]) = Fe' u M x := by
  unfold FF Fe'
  rw [eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [eval_mul, eval_pow, eval_X, eval_C]

lemma ee_mul_coeff_zero {B : Type*} [CommRing B] (y : B) (f : B[X]) :
    (ee (X : B[X]) (C y) * f).coeff 0 = f.coeff 0 := by
  have h : ee (X : B[X]) (C y) * f = f + C y * (X * f) := by unfold ee; ring
  rw [h, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]

lemma ee_mul_coeff_succ {B : Type*} [CommRing B] (y : B) (f : B[X]) (m : ℕ) :
    (ee (X : B[X]) (C y) * f).coeff (m + 1) = f.coeff (m + 1) + y * f.coeff m := by
  have h : ee (X : B[X]) (C y) * f = f + C y * (X * f) := by unfold ee; ring
  rw [h, coeff_add, coeff_C_mul, coeff_X_mul]

/-- Solutions of `Lt (-1)` of degree at most `2p-2` in characteristic `p`. -/
lemma solB {B : Type*} [CommRing B] (p : ℕ) (hp : p.Prime) (hpB : ((p : ℕ) : B) = 0) (u : ℕ → ℤ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (y : B) (g : B[X]) (hdeg : g.natDegree ≤ 2 * (p - 1)) (hL : Lt (dX B) X (C y) (-1) g = 0) :
    ee X (C y) * g = (C (g.coeff 0) + C ((ee X (C y) * g).coeff p) * X ^ p) * FF u p := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hd : (ee (X : B[X]) (C y) * g).natDegree ≤ 2 * p - 1 := by
    have e1 := natDegree_mul_le_of_le (ee_deg y) hdeg
    omega
  have h := sol_Lp p hp hpB u hu0 hu1 hur (ee X (C y) * g) hd (Lt_neg_one y g hL)
  rw [ee_mul_coeff_zero] at h
  exact h

theorem satz_I {A : Type*} [CommRing A] (p : ℕ) (hp : p.Prime) (hpp : ((p : ℕ) : A) ^ 2 = 0)
    (hann : ∀ a : A, ((p : ℕ) : A) * a = 0 → ∃ b : A, a = ((p : ℕ) : A) * b)
    (u : ℕ → ℤ) (hu0 : u 0 = 1) (hu1 : u 1 = 3)
    (hur : ∀ n : ℕ, ((n : ℤ) + 2) ^ 2 * u (n + 2)
      = (11 * (n : ℤ) ^ 2 + 33 * n + 25) * u (n + 1) + ((n : ℤ) + 1) ^ 2 * u n)
    (hup1 : ∃ c : A, ((u (p - 1) : ℤ) : A) = 1 + ((p : ℕ) : A) * c)
    (x y yi ei : A) (hyi : yi * y = 1) (hei : ei * (1 + y * x) = 1)
    (hFy : ∃ c : A, Fe' u p y = ((p : ℕ) : A) * c) (hFy' : ∃ c : A, Fe' u p (-yi) = ((p : ℕ) : A) * c)
    (hFx : ∃ c : A, Fe' u p x = ((p : ℕ) : A) * c) :
    eval x (NN u (X : A[X]) (C y) p) = 0 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpe : p - 1 + 1 = p := by omega
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {((p : ℕ) : A)} := ⟨_, rfl⟩
  obtain ⟨ρ, hrh⟩ : ∃ ρ : A →+* A ⧸ I, ρ = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have hrhp : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast ρ p, hrh, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.mem_span_singleton_self _
  have hker : ∀ a : A, ρ a = 0 → ∃ b, a = ((p : ℕ) : A) * b := by
    intro a ha
    rw [hrh, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by rw [← hb, mul_comm]⟩
  have hin : ∀ b : A, ρ (((p : ℕ) : A) * b) = 0 := by
    intro b
    rw [map_mul, map_natCast, hrhp, zero_mul]
  have hannρ : ∀ a : A, ((p : ℕ) : A) * a = 0 → ρ a = 0 := by
    intro a ha
    obtain ⟨b, hb⟩ := hann a ha
    rw [hb]; exact hin b
  obtain ⟨Ψ, hPs⟩ : ∃ Ψ : A[X] →+* (A ⧸ I)[X], Ψ = mapRingHom ρ := ⟨_, rfl⟩
  have hPsc : ∀ (f : A[X]) (n : ℕ), (Ψ f).coeff n = ρ (f.coeff n) := by
    intro f n; rw [hPs, coe_mapRingHom, coeff_map]
  have hPsd : ∀ f, Ψ (dX A f) = dX (A ⧸ I) (Ψ f) := by
    intro f; simp only [hPs, dX_apply, coe_mapRingHom, derivative_map]
  have hPsX : Ψ X = X := by rw [hPs, coe_mapRingHom, Polynomial.map_X]
  have hPsC : ∀ a, Ψ (C a) = C (ρ a) := by intro a; rw [hPs, coe_mapRingHom, Polynomial.map_C]
  have hPseval : ∀ f : A[X], eval (ρ x) (Ψ f) = ρ (eval x f) := by
    intro f; rw [hPs, coe_mapRingHom, eval_map, eval₂_at_apply]
  have hpX : ((p : ℕ) : (A ⧸ I)[X]) = 0 := by
    rw [← map_natCast (C : (A ⧸ I) →+* (A ⧸ I)[X]) p, hrhp, C_0]
  have hm1 : Ψ (2 * ((p - 1 : ℕ) : A[X]) + 1) = -1 := by
    have h3 : ((p - 1 : ℕ) : (A ⧸ I)[X]) + 1 = 0 := by rw [← Nat.cast_add_one, hpe, hpX]
    rw [map_add, map_mul, map_ofNat, map_natCast, map_one]
    linear_combination 2 * h3
  have key : ∀ g : A[X], Ψ (Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) g) = 0 →
      (Ψ g).natDegree ≤ 2 * (p - 1) →
      ee X (C (ρ y)) * Ψ g
        = (C ((Ψ g).coeff 0) + C ((ee X (C (ρ y)) * Ψ g).coeff p) * X ^ p) * FF u p := by
    intro g hg hdeg
    rw [Lt_map Ψ hPsd, hPsX, hPsC, hm1] at hg
    exact solB p hp hrhp u hu0 hu1 hur (ρ y) (Ψ g) hdeg hg
  obtain ⟨N, hN⟩ : ∃ N : A[X], N = NN u (X : A[X]) (C y) p := ⟨_, rfl⟩
  rw [← hN]
  have hNdeg : N.natDegree ≤ 2 * (p - 1) := by rw [hN]; exact NN_deg u y p
  have hLt : Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) N = 0 := by
    have h := Lt_NN_poly y u hu0 hu1 hur (p - 1)
    rw [hpe] at h
    have h3 : ((p - 1 : ℕ) : A[X]) + 1 = C ((p : ℕ) : A) := by
      rw [← Nat.cast_add_one, hpe, map_natCast]
    rw [hN, h, h3, ← C_pow, hpp, C_0]
    ring
  -- step (i): N vanishes modulo p
  have hPsN : Ψ N = 0 := by
    have hd : (Ψ N).natDegree ≤ 2 * (p - 1) := by
      rw [hPs, coe_mapRingHom]; exact natDegree_map_le.trans hNdeg
    have hG := key N (by rw [hLt, map_zero]) hd
    have h0 : (Ψ N).coeff 0 = 0 := by
      obtain ⟨c, hc⟩ := hFy
      rw [hPsc, hN, NN_coeff_zero, hc]; exact hin c
    rw [h0, C_0, zero_add] at hG
    have hc1 : (ee X (C (ρ y)) * Ψ N).coeff (2 * (p - 1) + 1)
        = (C ((ee X (C (ρ y)) * Ψ N).coeff p) * X ^ p * FF u p).coeff (2 * (p - 1) + 1) :=
      congrArg (fun q : (A ⧸ I)[X] => q.coeff (2 * (p - 1) + 1)) hG
    have hl : (ee X (C (ρ y)) * Ψ N).coeff (2 * (p - 1) + 1) = 0 := by
      rw [ee_mul_coeff_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_add, hPsc, hN, NN_coeff_top]
      obtain ⟨c, hc⟩ := hFy'
      have hs : ∑ n ∈ Finset.range p, ((u n : ℤ) : A) * (-y) ^ n * y ^ (2 * (p - 1 - n))
          = y ^ (2 * (p - 1)) * Fe' u p (-yi) := by
        unfold Fe'
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := Finset.mem_range.mp hn
        have h1 : yi ^ n * y ^ n = 1 := by rw [← mul_pow, hyi, one_pow]
        rw [show 2 * (p - 1) = 2 * (p - 1 - n) + 2 * n by omega, pow_add y (2 * (p - 1 - n)) (2 * n), neg_pow y, neg_pow yi]
        linear_combination (-(((u n : ℤ) : A) * y ^ (2 * (p - 1 - n)) * ((-1) ^ n * y ^ n))) * h1
      rw [hs, hc, map_mul, hin c, mul_zero, mul_zero]
    have hr : (C ((ee X (C (ρ y)) * Ψ N).coeff p) * X ^ p * FF u p).coeff (2 * (p - 1) + 1)
        = (ee X (C (ρ y)) * Ψ N).coeff p := by
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
        show 2 * (p - 1) + 1 - p = p - 1 by omega, FF_coeff' u p (p - 1) (by omega)]
      obtain ⟨c, hc⟩ := hup1
      have h1 : ((u (p - 1) : ℤ) : A ⧸ I) = 1 := by
        rw [← map_intCast ρ, hc, map_add, map_one, hin c, add_zero]
      rw [h1, mul_one]
    rw [hl, hr] at hc1
    rw [← hc1, C_0, zero_mul, zero_mul] at hG
    exact ee_cancel (ρ y) _ hG
  -- step (ii): N = n₁ * p
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : A[X], n₁ * C ((p : ℕ) : A) = N := by
    have hmem : N ∈ Ideal.map (C : A →+* A[X]) I := by
      rw [Ideal.mem_map_C_iff]
      intro n
      have h := hPsc N n
      rw [hPsN, coeff_zero] at h
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hrh]
      exact h.symm
    rw [hI, Ideal.map_span, Set.image_singleton] at hmem
    exact Ideal.mem_span_singleton'.mp hmem
  have hcoefN : ∀ m, N.coeff m = ((p : ℕ) : A) * n₁.coeff m := by
    intro m; rw [← hn₁, coeff_mul_C, mul_comm]
  -- step (iii): Lt n₁ vanishes modulo p
  have hLt1 : Ψ (Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) n₁) = 0 := by
    have hz : (((p : ℕ) : ℤ) : A[X]) * Lt (dX A) X (C y) (2 * ((p - 1 : ℕ) : A[X]) + 1) n₁ = 0 := by
      rw [← Lt_int_mul (isDer_dX A)]
      have e : (((p : ℕ) : ℤ) : A[X]) * n₁ = N := by
        rw [← hn₁, Int.cast_natCast, ← map_natCast (C : A →+* A[X]) p, mul_comm]
      rw [e]; exact hLt
    ext m
    rw [hPsc, coeff_zero]
    apply hannρ
    have h := congrArg (fun q : A[X] => q.coeff m) hz
    simp only [Int.cast_natCast, coeff_natCast_mul, coeff_zero] at h
    exact h
  have hd1 : (Ψ n₁).natDegree ≤ 2 * (p - 1) := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hPsc]
    apply hannρ
    rw [← hcoefN]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hNdeg hm)
  have hG1 := key n₁ hLt1 hd1
  -- step (iv): evaluate at x
  have hev := congrArg (eval (ρ x)) hG1
  have hFxB : eval (ρ x) (FF u p : (A ⧸ I)[X]) = 0 := by
    obtain ⟨c, hc⟩ := hFx
    rw [eval_FF']
    have h : ρ (Fe' u p x) = Fe' u p (ρ x) := by
      unfold Fe'
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [map_mul, map_pow, map_intCast]
    rw [← h, hc]; exact hin c
  rw [eval_mul, eval_mul, hFxB, mul_zero, hPseval] at hev
  have he : eval (ρ x) (ee (X : (A ⧸ I)[X]) (C (ρ y))) = ρ (1 + y * x) := by
    unfold ee
    rw [eval_add, eval_one, eval_mul, eval_C, eval_X, map_add, map_one, map_mul]
  rw [he, ← map_mul] at hev
  have h1 : ρ (eval x n₁) = 0 := by
    have h2 : ρ (ei * ((1 + y * x) * eval x n₁)) = 0 := by rw [map_mul, hev, mul_zero]
    have h3 : ei * ((1 + y * x) * eval x n₁) = eval x n₁ := by linear_combination (eval x n₁) * hei
    rwa [h3] at h2
  obtain ⟨d, hd⟩ := hker _ h1
  rw [← hn₁, eval_mul, eval_C, hd]
  linear_combination d * hpp

end SatzI

end OMA.H4


/-! H4 of oeis-a329478.R1, part M: the CM point as explicit polynomials in `k` (a root of `P8`) and `t = 1/10`.
Generated by rechnungen/h4/lean/gen_HM.py. -/

namespace OMA.H4

section CM

variable {B : Type*} [CommRing B]

/-- `P8 = k^8 + k^7 + 7k^6 - 7k^5 + 7k^3 + 7k^2 - k + 1`. -/
def P8 (k : B) : B := k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1

/-- The element `ip`. -/
def e_ip (k t : B) : B := t ^ 4 * (9375 - 8750 * k + 4375 * k ^ 2 - 8750 * k ^ 3 + 8750 * k ^ 4 - 4375 * k ^ 5 - 625 * k ^ 7)

/-- The element `im`. -/
def e_im (k t : B) : B := t ^ 4 * (9375 + 10000 * k + 5625 * k ^ 2 + 1250 * k ^ 3 + 1250 * k ^ 4 + 5625 * k ^ 5 + 1250 * k ^ 6 + 625 * k ^ 7)

/-- The element `kp`. -/
def e_kp (k t : B) : B := t ^ 1 * (9 - 17 * k - 24 * k ^ 2 - 10 * k ^ 3 + 20 * k ^ 4 - 13 * k ^ 5 - 1 * k ^ 6 - 2 * k ^ 7)

/-- The element `ipp`. -/
def e_ipp (k t : B) : B := t ^ 4 * (4625 + 4000 * k + 4875 * k ^ 2 + 3750 * k ^ 3 - 6250 * k ^ 4 + 6375 * k ^ 5 + 750 * k ^ 6 + 875 * k ^ 7)

/-- The element `imp`. -/
def e_imp (k t : B) : B := t ^ 4 * (2625 - 37750 * k - 22375 * k ^ 2 + 8750 * k ^ 3 + 16250 * k ^ 4 - 24625 * k ^ 5 - 4500 * k ^ 6 - 3375 * k ^ 7)

/-- The element `px`. -/
def e_px (k t : B) : B := t ^ 3 * (875 - 1000 * k + 4625 * k ^ 2 + 3250 * k ^ 3 - 6750 * k ^ 4 + 4125 * k ^ 5 + 250 * k ^ 6 + 625 * k ^ 7)

/-- The element `gam`. -/
def e_gam (k t : B) : B := t ^ 1 * (6 - 46 * k - 52 * k ^ 2 + 30 * k ^ 3 + 30 * k ^ 4 - 42 * k ^ 5 - 8 * k ^ 6 - 6 * k ^ 7)

/-- The element `py`. -/
def e_py (k t : B) : B := t ^ 3 * (-121875 - 21000 * k + 93375 * k ^ 2 + 60750 * k ^ 3 - 149250 * k ^ 4 + 50875 * k ^ 5 - 2250 * k ^ 6 + 9375 * k ^ 7)

/-- The element `ka`. -/
def e_ka (k t : B) : B := t ^ 1 * (95 + 17 * k - 76 * k ^ 2 - 50 * k ^ 3 + 120 * k ^ 4 - 45 * k ^ 5 + 1 * k ^ 6 - 8 * k ^ 7)

/-- The element `ikp`. -/
def e_ikp (k t : B) : B := t ^ 4 * (2625 - 2750 * k + 12625 * k ^ 2 + 8750 * k ^ 3 - 18750 * k ^ 4 + 10375 * k ^ 5 + 500 * k ^ 6 + 1625 * k ^ 7)

/-- The element `ikm`. -/
def e_ikm (k t : B) : B := t ^ 4 * (-375 - 1000 * k + 4875 * k ^ 2 + 3750 * k ^ 3 - 6250 * k ^ 4 + 6375 * k ^ 5 + 750 * k ^ 6 + 875 * k ^ 7)

/-- The element `yi`. -/
def e_yi (k t : B) : B := t ^ 3 * (1125 - 1750 * k + 8125 * k ^ 2 + 5750 * k ^ 3 - 11750 * k ^ 4 + 6875 * k ^ 5 + 500 * k ^ 6 + 1125 * k ^ 7)

/-- The element `ei`. -/
def e_ei (k t : B) : B := t ^ 2 * (3 - 10 * k + 45 * k ^ 2 + 30 * k ^ 3 - 70 * k ^ 4 + 29 * k ^ 5 + 5 * k ^ 7)

set_option maxHeartbeats 0 in
lemma cm_r1 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ip k t*(k + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-625*t^4) * hk + (1000*t^3 + 100*t^2 + 10*t + 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r2 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_im k t*(1 - k) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-625*t^4) * hk + (1000*t^3 + 100*t^2 + 10*t + 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r3 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ipp k t*(e_kp k t + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-1750*k^6*t^5 - 625*k^5*t^5 - 12000*k^4*t^5 + 18000*k^3*t^5 - 16250*k^2*t^5 - 14750*k*t^5 - 12125*t^5) * hk + (t^4*(-875*k^7 - 750*k^6 - 6375*k^5 + 6250*k^4 - 3750*k^3 - 4875*k^2 - 4000*k + 5375) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r4 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_imp k t*(1 - e_kp k t) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-6750*k^6*t^5 - 5625*k^5*t^5 - 44750*k^4*t^5 + 53750*k^3*t^5 - 10000*k^2*t^5 - 90500*k*t^5 - 97375*t^5) * hk + (t^4*(3375*k^7 + 4500*k^6 + 24625*k^5 - 16250*k^4 - 8750*k^3 + 22375*k^2 + 37750*k + 7375) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r5 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_px k t = e_ip k t^2*k*(1 - k)^2 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-390625*k^9*t^8 + 1171875*k^8*t^8 - 4296875*k^7*t^8 + 15234375*k^6*t^8 - 34375000*k^5*t^8 + 53515625*k^4*t^8 - 69921875*k^3*t^8 + 89453125*k^2*t^8 - 100390625*k*t^8 + 87500000*t^8) * hk + (t^7*(-6250000*k^7 - 2500000*k^6 - 41250000*k^5 + 67500000*k^4 - 32500000*k^3 - 46250000*k^2 + 10000000*k - 8750000) + t^6*(-625000*k^7 - 250000*k^6 - 4125000*k^5 + 6750000*k^4 - 3250000*k^3 - 4625000*k^2 + 1000000*k - 875000) + t^5*(-62500*k^7 - 25000*k^6 - 412500*k^5 + 675000*k^4 - 325000*k^3 - 462500*k^2 + 100000*k - 87500) + t^4*(-6250*k^7 - 2500*k^6 - 41250*k^5 + 67500*k^4 - 32500*k^3 - 46250*k^2 + 10000*k - 8750) + t^3*(-625*k^7 - 250*k^6 - 4125*k^5 + 6750*k^4 - 3250*k^3 - 4625*k^2 + 1000*k - 875)) * ht

set_option maxHeartbeats 0 in
lemma cm_r6 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ipp k t^2*e_kp k t*(1 - e_kp k t)^2 = e_im k t*k^2*(k + 1) := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-6125000*k^27*t^11 - 13562500*k^26*t^11 - 177093750*k^25*t^11 - 49546875*k^24*t^11 - 1595687500*k^23*t^11 + 2521031250*k^22*t^11 - 9705656250*k^21*t^11 + 20720671875*k^20*t^11 - 6125000*k^20*t^10 - 59874218750*k^19*t^11 - 10500000*k^19*t^10 + 80234343750*k^18*t^11 - 132031250*k^18*t^10 - 162818906250*k^17*t^11 + 23468750*k^17*t^10 + 212615437500*k^16*t^11 - 823593750*k^16*t^10 - 189959593750*k^15*t^11 + 1585968750*k^15*t^10 - 125060250000*k^14*t^11 - 4072375000*k^14*t^10 - 3104468750*k^13*t^11 + 5740843750*k^13*t^10 - 1531250*k^13*t^9 + 177215093750*k^12*t^11 - 15503156250*k^12*t^10 - 1859375*k^12*t^9 - 229660687500*k^11*t^11 + 11106343750*k^11*t^10 - 22125000*k^11*t^9 - 312460562500*k^10*t^11 - 1756718750*k^10*t^10 + 13703125*k^10*t^9 - 110861656250*k^9*t^11 - 10751625000*k^9*t^10 - 79875000*k^9*t^9 + 3990031250*k^8*t^11 - 11723968750*k^8*t^10 + 153781250*k^8*t^9 + 7541656250*k^7*t^11 - 3496593750*k^7*t^10 - 292812500*k^7*t^9 - 223764625000*k^6*t^11 + 451468750*k^6*t^10 - 10812500*k^6*t^9 - 275637187500*k^5*t^11 - 6851843750*k^5*t^10 - 14656250*k^5*t^9 - 149068078125*k^4*t^11 - 11585250000*k^4*t^10 - 100375000*k^4*t^9 + 25674781250*k^3*t^11 - 15962093750*k^3*t^10 - 42562500*k^3*t^9 + 58272000000*k^2*t^11 - 5121718750*k^2*t^10 - 259515625*k^2*t^9 - 625*k^2*t^4 + 31077093750*k*t^11 + 256781250*k*t^10 - 144375000*k*t^9 - 1250*k*t^4 + 4968765625*t^11 + 1659718750*t^10 - 88734375*t^9 - 1250*t^4) * hk + (t^10*(-312500000*k^7 + 625000000*k^6 - 562500000*k^5 + 9375000000*k^4 - 3125000000*k^3 - 12812500000*k^2 - 8750000000*k + 1062500000) + t^9*(131250000*k^7 + 237500000*k^6 + 1156250000*k^5 + 62500000*k^4 + 312500000*k^3 - 18750000*k^2 - 25000000*k - 406250000) + t^8*(12500000*k^7 + 25000000*k^6 + 112500000*k^5 + 25000000*k^4 + 25000000*k^3 + 12500000*k^2 - 12500000) + t^7*(1250000*k^7 + 2500000*k^6 + 11250000*k^5 + 2500000*k^4 + 2500000*k^3 + 1250000*k^2 - 1250000) + t^6*(125000*k^7 + 250000*k^6 + 1125000*k^5 + 250000*k^4 + 250000*k^3 + 125000*k^2 - 125000) + t^5*(12500*k^7 + 25000*k^6 + 112500*k^5 + 25000*k^4 + 25000*k^3 + 12500*k^2 - 12500) + t^4*(1250*k^7 + 2500*k^6 + 11250*k^5 + 2500*k^4 + 2500*k^3 + 1250*k^2 - 1250)) * ht

set_option maxHeartbeats 0 in
lemma cm_r7 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_imp k t*e_kp k t^2*e_px k t*(e_kp k t + 1) = -1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (16875000*k^27*t^10 + 37687500*k^26*t^10 + 473281250*k^25*t^10 + 97765625*k^24*t^10 + 3931031250*k^23*t^10 - 7302812500*k^22*t^10 + 22760000000*k^21*t^10 - 52452921875*k^20*t^10 - 8437500*k^20*t^9 + 145510343750*k^19*t^10 - 14625000*k^19*t^9 - 182001281250*k^18*t^10 - 174484375*k^18*t^9 + 329513281250*k^17*t^10 + 49046875*k^17*t^9 - 476755187500*k^16*t^10 - 959953125*k^16*t^9 + 285461531250*k^15*t^10 + 2242109375*k^15*t^9 + 601237437500*k^14*t^10 - 4651250000*k^14*t^9 + 30858968750*k^13*t^10 + 6313765625*k^13*t^9 - 1538686656250*k^12*t^10 - 17629328125*k^12*t^9 + 1039118875000*k^11*t^10 + 11370140625*k^11*t^9 + 1767302625000*k^10*t^10 + 12017828125*k^10*t^9 - 663820718750*k^9*t^10 - 16962062500*k^9*t^9 - 1594695593750*k^8*t^10 - 36657640625*k^8*t^9 + 816939468750*k^7*t^10 + 28245390625*k^7*t^9 + 1298686500000*k^6*t^10 + 20832265625*k^6*t^9 - 118420437500*k^5*t^10 - 26626046875*k^5*t^9 - 433023078125*k^4*t^10 - 23355187500*k^4*t^9 + 270875000*k^3*t^10 + 6340734375*k^3*t^9 + 87267593750*k^2*t^10 + 6442890625*k^2*t^9 - 32432375000*k*t^10 - 2542453125*k*t^9 + 7049421875*t^10 + 648546875*t^9) * hk + (t^9*(87500000*k^7 + 75000000*k^6 + 637500000*k^5 - 625000000*k^4 + 375000000*k^3 + 487500000*k^2 + 400000000*k - 537500000) - 100000000*t^8 - 10000000*t^7 - 1000000*t^6 - 100000*t^5 - 10000*t^4 - 1000*t^3 - 100*t^2 - 10*t - 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r8 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_gam k t = e_im k t*e_imp k t*e_px k t*(e_kp k t + 1)^2*(k + 1)^2 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (5273437500*k^29*t^13 + 30234375000*k^28*t^13 + 219443359375*k^27*t^13 + 649541015625*k^26*t^13 + 2284287109375*k^25*t^13 + 3184775390625*k^24*t^13 + 6989697265625*k^23*t^13 + 3063271484375*k^22*t^13 - 5273437500*k^22*t^12 + 18323447265625*k^21*t^13 - 27597656250*k^21*t^12 + 39158974609375*k^20*t^13 - 171367187500*k^20*t^12 + 79127382812500*k^19*t^13 - 437207031250*k^19*t^12 + 91261757812500*k^18*t^13 - 1201406250000*k^18*t^12 - 36777714843750*k^17*t^13 - 1254628906250*k^17*t^12 + 81116464843750*k^16*t^13 - 1692480468750*k^16*t^12 + 539468613281250*k^15*t^13 - 1622714843750*k^15*t^12 + 1318359375*k^15*t^11 + 491091230468750*k^14*t^13 - 6471308593750*k^14*t^12 + 6240234375*k^14*t^11 - 207514042968750*k^13*t^13 - 18665351562500*k^13*t^12 + 31152343750*k^13*t^11 - 120770058593750*k^12*t^13 - 12195878906250*k^12*t^12 + 66347656250*k^12*t^11 + 1056845839843750*k^11*t^13 + 5129238281250*k^11*t^12 + 120498046875*k^11*t^11 + 1327939199218750*k^10*t^13 - 12597832031250*k^10*t^12 + 86650390625*k^10*t^11 + 86576328125000*k^9*t^13 - 52957011718750*k^9*t^12 + 18183593750*k^9*t^11 - 506832304687500*k^8*t^13 - 47144296875000*k^8*t^12 + 285664062500*k^8*t^11 + 503323583984375*k^7*t^13 + 962128906250*k^7*t^12 + 587929687500*k^7*t^11 + 1200235087890625*k^6*t^13 + 5009980468750*k^6*t^12 + 394394531250*k^6*t^11 + 573156396484375*k^5*t^13 - 41952675781250*k^5*t^12 + 30478515625*k^5*t^11 - 136654833984375*k^4*t^13 - 57444316406250*k^4*t^12 + 177373046875*k^4*t^11 - 168838623046875*k^3*t^13 - 22059570312500*k^3*t^12 + 674355468750*k^3*t^11 - 7466650390625*k^2*t^13 + 4139277343750*k^2*t^12 + 680488281250*k^2*t^11 + 8822587890625*k*t^13 + 3022890625000*k*t^12 + 239208984375*k*t^11 - 2494189453125*t^13 + 62402343750*t^12 + 966796875*t^11) * hk + (t^12*(225000000000*k^7 + 350000000000*k^6 + 1725000000000*k^5 - 750000000000*k^4 - 750000000000*k^3 + 825000000000*k^2 + 1700000000000*k + 75000000000) + t^11*(47500000000*k^7 + 65000000000*k^6 + 337500000000*k^5 - 225000000000*k^4 - 225000000000*k^3 + 307500000000*k^2 + 430000000000*k - 37500000000) + t^10*(6000000000*k^7 + 8000000000*k^6 + 42000000000*k^5 - 30000000000*k^4 - 30000000000*k^3 + 52000000000*k^2 + 46000000000*k - 6000000000) + t^9*(600000000*k^7 + 800000000*k^6 + 4200000000*k^5 - 3000000000*k^4 - 3000000000*k^3 + 5200000000*k^2 + 4600000000*k - 600000000) + t^8*(60000000*k^7 + 80000000*k^6 + 420000000*k^5 - 300000000*k^4 - 300000000*k^3 + 520000000*k^2 + 460000000*k - 60000000) + t^7*(6000000*k^7 + 8000000*k^6 + 42000000*k^5 - 30000000*k^4 - 30000000*k^3 + 52000000*k^2 + 46000000*k - 6000000) + t^6*(600000*k^7 + 800000*k^6 + 4200000*k^5 - 3000000*k^4 - 3000000*k^3 + 5200000*k^2 + 4600000*k - 600000) + t^5*(60000*k^7 + 80000*k^6 + 420000*k^5 - 300000*k^4 - 300000*k^3 + 520000*k^2 + 460000*k - 60000) + t^4*(6000*k^7 + 8000*k^6 + 42000*k^5 - 30000*k^4 - 30000*k^3 + 52000*k^2 + 46000*k - 6000) + t^3*(600*k^7 + 800*k^6 + 4200*k^5 - 3000*k^4 - 3000*k^3 + 5200*k^2 + 4600*k - 600) + t^2*(60*k^7 + 80*k^6 + 420*k^5 - 300*k^4 - 300*k^3 + 520*k^2 + 460*k - 60) + t*(6*k^7 + 8*k^6 + 42*k^5 - 30*k^4 - 30*k^3 + 52*k^2 + 46*k - 6)) * ht

set_option maxHeartbeats 0 in
lemma cm_r9 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_gam k t^2 - e_gam k t + 4 = 0 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (36*k^6*t^2 + 60*k^5*t^2 + 256*k^4*t^2 - 112*k^3*t^2 - 336*k^2*t^2 + 284*k*t^2 + 376*t^2) * hk + (t*(-6*k^7 - 8*k^6 - 42*k^5 + 30*k^4 + 30*k^3 - 52*k^2 - 46*k - 34) - 4) * ht

set_option maxHeartbeats 0 in
lemma cm_r10 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ikp k t*(e_ka k t + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-13000*k^6*t^5 + 10625*k^5*t^5 - 75250*k^4*t^5 + 242750*k^3*t^5 - 218500*k^2*t^5 - 68500*k*t^5 + 175625*t^5) * hk + (t^4*(-1625*k^7 - 500*k^6 - 10375*k^5 + 18750*k^4 - 8750*k^3 - 12625*k^2 + 2750*k + 7375) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r11 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ikm k t*(1 - e_ka k t) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (7000*k^6*t^5 - 1875*k^5*t^5 + 42500*k^4*t^5 - 108000*k^3*t^5 + 74250*k^2*t^5 + 23250*k*t^5 - 68125*t^5) * hk + (t^4*(-875*k^7 - 750*k^6 - 6375*k^5 + 6250*k^4 - 3750*k^3 - 4875*k^2 + 1000*k + 10375) + 1000*t^3 + 100*t^2 + 10*t + 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r12 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_py k t = e_ikm k t*e_ka k t^2*(e_ka k t + 1) := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (448000*k^20*t^7 - 232000*k^19*t^7 + 7797000*k^18*t^7 - 23013875*k^17*t^7 + 62346250*k^16*t^7 - 236527875*k^15*t^7 + 543634250*k^14*t^7 - 955703750*k^13*t^7 - 56000*k^13*t^6 + 1855948875*k^12*t^7 + 22000*k^12*t^6 - 2741341250*k^11*t^7 - 656875*k^11*t^6 + 1130326875*k^10*t^7 + 1830875*k^10*t^6 + 2406613500*k^9*t^7 - 3189500*k^9*t^6 - 1859496500*k^8*t^7 + 9410000*k^8*t^6 - 3254948625*k^7*t^7 - 17596500*k^7*t^6 + 4105751250*k^6*t^7 + 10668750*k^6*t^6 + 1263827375*k^5*t^7 + 10876750*k^5*t^6 - 3216109750*k^4*t^7 - 12354000*k^4*t^6 - 460545750*k^3*t^7 - 8438500*k^3*t^6 + 1981830625*k^2*t^7 + 13369000*k^2*t^6 + 46118750*k*t^7 + 1283125*k*t^6 - 791859375*t^7 - 7153125*t^6) * hk + (t^6*(-8487500*k^7 + 2225000*k^6 - 45737500*k^5 + 136625000*k^4 - 55375000*k^3 - 85287500*k^2 + 19200000*k + 111337500) + t^5*(-937500*k^7 + 225000*k^6 - 5087500*k^5 + 14925000*k^4 - 6075000*k^3 - 9337500*k^2 + 2100000*k + 12187500) + t^4*(-93750*k^7 + 22500*k^6 - 508750*k^5 + 1492500*k^4 - 607500*k^3 - 933750*k^2 + 210000*k + 1218750) + t^3*(-9375*k^7 + 2250*k^6 - 50875*k^5 + 149250*k^4 - 60750*k^3 - 93375*k^2 + 21000*k + 121875)) * ht

set_option maxHeartbeats 0 in
lemma cm_r13 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ikp k t^2*e_im k t*e_ka k t*k^2*(1 - e_ka k t)^2*(k + 1) = -1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-845000000000*k^37*t^15 - 1893125000000*k^36*t^15 - 27070234375000*k^35*t^15 + 1004150390625*k^34*t^15 - 253687783203125*k^33*t^15 + 723229736328125*k^32*t^15 - 1681014560546875*k^31*t^15 + 6755437412109375*k^30*t^15 - 211250000000*k^30*t^14 - 16154989960937500*k^29*t^15 - 499687500000*k^29*t^14 + 29953818144531250*k^28*t^15 - 5641738281250*k^28*t^14 - 70889686640625000*k^27*t^15 - 812187500000*k^27*t^14 + 124936820380859375*k^26*t^15 - 37963691406250*k^26*t^14 - 105281926396484375*k^25*t^15 + 101134375000000*k^25*t^14 + 77822743154296875*k^24*t^15 - 166689902343750*k^24*t^14 - 56762073583984375*k^23*t^15 + 584789140625000*k^23*t^14 - 13203125000*k^23*t^13 - 459684585634765625*k^22*t^15 - 1283936152343750*k^22*t^14 - 32880859375*k^22*t^13 + 1135610465449218750*k^21*t^15 + 1198018750000000*k^21*t^14 - 282451171875*k^21*t^13 - 37456773066406250*k^20*t^15 - 1587973593750000*k^20*t^14 - 99160156250*k^20*t^13 - 1952264106718750000*k^19*t^15 + 2730524296875000*k^19*t^14 - 1207031250000*k^19*t^13 + 437497596562500000*k^18*t^15 + 4239325429687500*k^18*t^14 + 2821962890625*k^18*t^13 + 2767529970546875000*k^17*t^15 - 15220191015625000*k^17*t^14 - 2713593750000*k^17*t^13 - 474948755917968750*k^16*t^15 + 3778280195312500*k^16*t^14 + 5307490234375*k^16*t^13 - 3752798418261718750*k^15*t^15 + 20073614843750000*k^15*t^14 - 14493867187500*k^15*t^13 + 493541481162109375*k^14*t^15 - 4727609101562500*k^14*t^14 - 7229394531250*k^14*t^13 + 4174821735478515625*k^13*t^15 - 24397245000000000*k^13*t^14 + 47397177734375*k^13*t^13 - 399449138876953125*k^12*t^15 - 1007552460937500*k^12*t^14 - 15889746093750*k^12*t^13 - 3800853379794921875*k^11*t^15 + 32214150625000000*k^11*t^14 - 44168486328125*k^11*t^13 + 330074362685546875*k^10*t^15 + 1755362031250000*k^10*t^14 + 5484433593750*k^10*t^13 + 2534071077617187500*k^9*t^15 - 29917076328125000*k^9*t^14 + 51603476562500*k^9*t^13 - 144419004707031250*k^8*t^15 - 2201853847656250*k^8*t^14 + 29234716796875*k^8*t^13 - 1120792200156250000*k^7*t^15 + 17972926640625000*k^7*t^14 - 57948710937500*k^7*t^13 + 11079808818359375*k^6*t^15 + 717555683593750*k^6*t^14 - 8065849609375*k^6*t^13 + 282914184423828125*k^5*t^15 - 7101937968750000*k^5*t^14 + 43329375000000*k^5*t^13 + 31938009033203125*k^4*t^15 - 1296443652343750*k^4*t^14 + 9143964843750*k^4*t^13 + 58943465576171875*k^3*t^15 - 1073771484375000*k^3*t^14 + 5372314453125*k^3*t^13 + 48067340087890625*k^2*t^15 - 1024772949218750*k^2*t^14 + 5199462890625*k^2*t^13 + 1256250000000000*k*t^15 - 23750000000000*k*t^14 - 187500000000*k*t^13 + 1131250000000000*t^15 - 18750000000000*t^14 + 562500000000*t^13) * hk + (t^14*(15625000000000*k^7 + 18750000000000*k^6 + 123125000000000*k^5 - 68750000000000*k^4 + 56250000000000*k^3 + 65625000000000*k^2 - 12500000000000*k - 113125000000000) + t^13*(187500000000*k^7 - 375000000000*k^6 + 437500000000*k^5 - 5625000000000*k^4 + 1875000000000*k^3 + 3187500000000*k^2 - 750000000000*k - 9437500000000) - 1000000000000*t^12 - 100000000000*t^11 - 10000000000*t^10 - 1000000000*t^9 - 100000000*t^8 - 10000000*t^7 - 1000000*t^6 - 100000*t^5 - 10000*t^4 - 1000*t^3 - 100*t^2 - 10*t - 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r14 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_py k t*e_yi k t = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (10546875*k^6*t^6 - 8390625*k^5*t^6 + 55125000*k^4*t^6 - 190656250*k^3*t^6 + 169875000*k^2*t^6 + 51546875*k*t^6 - 138109375*t^6) * hk + (100000*t^5 + 10000*t^4 + 1000*t^3 + 100*t^2 + 10*t + 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r15 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    e_ei k t*(e_px k t*e_py k t + 1) = 1 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (29296875*k^13*t^8 - 24609375*k^12*t^8 + 338984375*k^11*t^8 - 1110234375*k^10*t^8 + 1983375000*k^9*t^8 - 5333531250*k^8*t^8 + 10943031250*k^7*t^8 - 7630531250*k^6*t^8 - 6864218750*k^5*t^8 + 12011500000*k^4*t^8 - 2537078125*k^3*t^8 - 3303296875*k^2*t^8 + 949984375*k*t^8 - 416921875*t^8) * hk + (t^7*(-500000*k^7 - 2900000*k^5 + 7000000*k^4 - 3000000*k^3 - 4500000*k^2 + 1000000*k + 9700000) + t^6*(-50000*k^7 - 290000*k^5 + 700000*k^4 - 300000*k^3 - 450000*k^2 + 100000*k + 970000) + t^5*(-5000*k^7 - 29000*k^5 + 70000*k^4 - 30000*k^3 - 45000*k^2 + 10000*k + 97000) + t^4*(-500*k^7 - 2900*k^5 + 7000*k^4 - 3000*k^3 - 4500*k^2 + 1000*k + 9700) + t^3*(-50*k^7 - 290*k^5 + 700*k^4 - 300*k^3 - 450*k^2 + 100*k + 970) + t^2*(-5*k^7 - 29*k^5 + 70*k^4 - 30*k^3 - 45*k^2 + 10*k + 97) + 10*t + 1) * ht

set_option maxHeartbeats 0 in
lemma cm_r16 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    -22*e_px k t*e_py k t + (e_px k t + e_py k t)*(-e_px k t*e_py k t + 1) = -4*(e_px k t*e_py k t + 1)^2 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (137329101562500*k^20*t^12 - 93383789062500*k^19*t^12 + 2412451171875000*k^18*t^12 - 7450898437500000*k^17*t^12 + 20317208007812500*k^16*t^12 - 75767779296875000*k^15*t^12 + 178038045898437500*k^14*t^12 - 316012800781250000*k^13*t^12 - 58593750000*k^13*t^9 + 604975927734375000*k^12*t^12 + 60937500000*k^12*t^9 - 890410286132812500*k^11*t^12 - 670234375000*k^11*t^9 + 355611982421875000*k^10*t^12 + 2367078125000*k^10*t^9 + 907524403320312500*k^9*t^12 - 4190437500000*k^9*t^9 - 1045959314453125000*k^8*t^12 + 11039468750000*k^8*t^9 - 368898019531250000*k^7*t^12 - 23404250000000*k^7*t^9 + 995012194335937500*k^6*t^12 + 17647656250000*k^6*t^9 - 82031250*k^6*t^6 - 8278439453125000*k^5*t^12 + 13925187500000*k^5*t^9 + 68906250*k^5*t^6 - 594953643554687500*k^4*t^12 - 22099312500000*k^4*t^9 - 473375000*k^4*t^6 + 208105000000000000*k^3*t^12 - 8791562500000*k^3*t^9 + 1560562500*k^3*t^6 + 98112677734375000*k^2*t^12 + 19493312500000*k^2*t^9 - 1351000000*k^2*t^6 - 46943045898437500*k*t^12 + 1732140625000*k*t^9 - 419781250*k*t^6 + 41966391601562500*t^12 - 9104265625000*t^9 + 1099218750*t^6) * hk + (t^11*(-26350000000000*k^7 + 8400000000000*k^6 - 139450000000000*k^5 + 436100000000000*k^4 - 174900000000000*k^3 - 270750000000000*k^2 + 61100000000000*k + 352250000000000) + t^10*(-2635000000000*k^7 + 840000000000*k^6 - 13945000000000*k^5 + 43610000000000*k^4 - 17490000000000*k^3 - 27075000000000*k^2 + 6110000000000*k + 35225000000000) + t^9*(-263500000000*k^7 + 84000000000*k^6 - 1394500000000*k^5 + 4361000000000*k^4 - 1749000000000*k^3 - 2707500000000*k^2 + 611000000000*k + 3522500000000) + t^8*(1975000000*k^7 - 850000000*k^6 + 10075000000*k^5 - 34450000000*k^4 + 13550000000*k^3 + 21175000000*k^2 - 4800000000*k - 27675000000) + t^7*(197500000*k^7 - 85000000*k^6 + 1007500000*k^5 - 3445000000*k^4 + 1355000000*k^3 + 2117500000*k^2 - 480000000*k - 2767500000) + t^6*(19750000*k^7 - 8500000*k^6 + 100750000*k^5 - 344500000*k^4 + 135500000*k^3 + 211750000*k^2 - 48000000*k - 276750000) + t^5*(-1000000*k^7 + 200000*k^6 - 5500000*k^5 + 15600000*k^4 - 6400000*k^3 - 9800000*k^2 + 2200000*k + 11700000) + t^4*(-100000*k^7 + 20000*k^6 - 550000*k^5 + 1560000*k^4 - 640000*k^3 - 980000*k^2 + 220000*k + 1170000) + t^3*(-10000*k^7 + 2000*k^6 - 55000*k^5 + 156000*k^4 - 64000*k^3 - 98000*k^2 + 22000*k + 117000) - 400*t^2 - 40*t - 4) * ht

set_option maxHeartbeats 0 in
lemma cm_r17 (k t : B) (hk : P8 k = 0) (ht : 10 * t = 1) :
    (-e_px k t + e_py k t)^2 = 20*(e_px k t*e_py k t + 1)^2 := by
  simp only [P8, e_ip, e_im, e_kp, e_ipp, e_imp, e_px, e_gam, e_py, e_ka, e_ikp, e_ikm, e_yi, e_ei] at hk ⊢
  linear_combination (-686645507812500*k^20*t^12 + 466918945312500*k^19*t^12 - 12062255859375000*k^18*t^12 + 37254492187500000*k^17*t^12 - 101586040039062500*k^16*t^12 + 378838896484375000*k^15*t^12 - 890190229492187500*k^14*t^12 + 1580064003906250000*k^13*t^12 - 3024879638671875000*k^12*t^12 + 4452051430664062500*k^11*t^12 - 1778059912109375000*k^10*t^12 - 4537622016601562500*k^9*t^12 + 5229796572265625000*k^8*t^12 + 1844490097656250000*k^7*t^12 - 4975060971679687500*k^6*t^12 - 157812500*k^6*t^6 + 41392197265625000*k^5*t^12 + 76562500*k^5*t^6 + 2974768217773437500*k^4*t^12 - 943750000*k^4*t^6 - 1040525000000000000*k^3*t^12 + 2700625000*k^3*t^6 - 490563388671875000*k^2*t^12 - 1901000000*k^2*t^6 + 234715229492187500*k*t^12 - 584312500*k*t^6 - 209831958007812500*t^12 + 1700687500*t^6) * hk + (t^11*(131750000000000*k^7 - 42000000000000*k^6 + 697250000000000*k^5 - 2180500000000000*k^4 + 874500000000000*k^3 + 1353750000000000*k^2 - 305500000000000*k - 1761250000000000) + t^10*(13175000000000*k^7 - 4200000000000*k^6 + 69725000000000*k^5 - 218050000000000*k^4 + 87450000000000*k^3 + 135375000000000*k^2 - 30550000000000*k - 176125000000000) + t^9*(1317500000000*k^7 - 420000000000*k^6 + 6972500000000*k^5 - 21805000000000*k^4 + 8745000000000*k^3 + 13537500000000*k^2 - 3055000000000*k - 17612500000000) + t^8*(131750000000*k^7 - 42000000000*k^6 + 697250000000*k^5 - 2180500000000*k^4 + 874500000000*k^3 + 1353750000000*k^2 - 305500000000*k - 1761250000000) + t^7*(13175000000*k^7 - 4200000000*k^6 + 69725000000*k^5 - 218050000000*k^4 + 87450000000*k^3 + 135375000000*k^2 - 30550000000*k - 176125000000) + t^6*(1317500000*k^7 - 420000000*k^6 + 6972500000*k^5 - 21805000000*k^4 + 8745000000*k^3 + 13537500000*k^2 - 3055000000*k - 17612500000) + 2000000*t^5 + 200000*t^4 + 20000*t^3 + 2000*t^2 + 200*t + 20) * ht

end CM

end OMA.H4


namespace OMA.H4

open Polynomial

/-- `P8 = X^8 + X^7 + 7X^6 - 7X^5 + 7X^3 + 7X^2 - X + 1` über `ZMod (p^2)`. -/
noncomputable def P8poly (p : ℕ) : (ZMod (p ^ 2))[X] :=
  X ^ 8 + X ^ 7 + 7 * X ^ 6 - 7 * X ^ 5 + 7 * X ^ 3 + 7 * X ^ 2 - X + 1

lemma one_lt_sq_of (p : ℕ) (hp5 : 5 < p) : 1 < p ^ 2 := by
  have h1 : 1 < p := by omega
  nlinarith

/-- Normiertheit. -/
lemma P8_monic (p : ℕ) (hp5 : 5 < p) : (P8poly p).Monic := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  unfold P8poly
  monicity!

/-- Grad 8. -/
lemma P8_natDegree (p : ℕ) (hp5 : 5 < p) : (P8poly p).natDegree = 8 := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  unfold P8poly
  compute_degree!

/-- Ein Vielfaches von `P8poly p` vom Grad `< 8` ist null. -/
lemma eq_zero_of_dvd (p : ℕ) (hp5 : 5 < p) (q : (ZMod (p ^ 2))[X]) (hq : q.degree < 8)
    (h : P8poly p ∣ q) : q = 0 := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  have hm := P8_monic p hp5
  have hdeg : q.degree < (P8poly p).degree := by
    rw [degree_eq_natDegree hm.ne_zero, P8_natDegree p hp5]
    exact_mod_cast hq
  have h1 : q %ₘ P8poly p = q := (modByMonic_eq_self_iff hm).2 hdeg
  calc q = q %ₘ P8poly p := h1.symm
    _ = 0 := (modByMonic_eq_zero_iff_dvd hm).2 h

/-- Punkt 2: die Wurzel. -/
lemma root_eq (p : ℕ) :
    AdjoinRoot.root (P8poly p) ^ 8 + AdjoinRoot.root (P8poly p) ^ 7
      + 7 * AdjoinRoot.root (P8poly p) ^ 6 - 7 * AdjoinRoot.root (P8poly p) ^ 5
      + 7 * AdjoinRoot.root (P8poly p) ^ 3 + 7 * AdjoinRoot.root (P8poly p) ^ 2
      - AdjoinRoot.root (P8poly p) + 1 = 0 := by
  have h : AdjoinRoot.mk (P8poly p)
      (X ^ 8 + X ^ 7 + 7 * X ^ 6 - 7 * X ^ 5 + 7 * X ^ 3 + 7 * X ^ 2 - X + 1) = 0 :=
    AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, AdjoinRoot.mk_X] at h
  exact h

/-- Punkt 3: `10` ist invertierbar. -/
lemma ten_inv (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    ∃ t : AdjoinRoot (P8poly p), 10 * t = 1 := by
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
  have h5 : Nat.Coprime p 5 := (Nat.coprime_primes hp (by norm_num)).2 (by omega)
  have h10 : Nat.Coprime p 10 := Nat.Coprime.mul_right h2 h5
  have hc : Nat.Coprime 10 (p ^ 2) := (Nat.Coprime.pow_left 2 h10).symm
  refine ⟨AdjoinRoot.of (P8poly p) (((10 : ℕ) : ZMod (p ^ 2))⁻¹), ?_⟩
  have h1 : ((10 : ℕ) : ZMod (p ^ 2)) * ((10 : ℕ) : ZMod (p ^ 2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 10 hc
  have h3 := congrArg (AdjoinRoot.of (P8poly p)) h1
  rw [map_mul, map_one, map_natCast] at h3
  exact_mod_cast h3

/-- Punkt 4: `p^2 = 0`. -/
lemma p_sq_zero (p : ℕ) : ((p : ℕ) : AdjoinRoot (P8poly p)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (AdjoinRoot.of (P8poly p)), ZMod.natCast_self, map_zero]

/-- Koeffizientenweise: `p * c = 0` in `ZMod (p^2)` ergibt `c ∈ (p)`. -/
lemma coeff_mem (p : ℕ) (hp : p.Prime) (c : ZMod (p ^ 2)) (hc : (p : ZMod (p ^ 2)) * c = 0) :
    ∃ a : ZMod (p ^ 2), a * (p : ZMod (p ^ 2)) = c := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hv : ((p * c.val : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hc
  rw [ZMod.natCast_eq_zero_iff] at hv
  have hv' : p * p ∣ p * c.val := by rw [← pow_two]; exact hv
  obtain ⟨m, hm⟩ := (mul_dvd_mul_iff_left hp.ne_zero).1 hv'
  refine ⟨(m : ZMod (p ^ 2)), ?_⟩
  rw [← ZMod.natCast_zmod_val c, hm, Nat.cast_mul, mul_comm]

/-- Punkt 5: Annihilator von `p` ist `p A`. -/
lemma ann_p (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (a : AdjoinRoot (P8poly p))
    (ha : ((p : ℕ) : AdjoinRoot (P8poly p)) * a = 0) :
    ∃ b : AdjoinRoot (P8poly p), a = ((p : ℕ) : AdjoinRoot (P8poly p)) * b := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective (g := P8poly p) a
  have hm := P8_monic p hp5
  set r := f %ₘ P8poly p with hr_def
  have hmr : AdjoinRoot.mk (P8poly p) r = AdjoinRoot.mk (P8poly p) f := by
    conv_rhs => rw [← modByMonic_add_div f (P8poly p)]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  have hrdeg : r.degree < 8 := by
    have := degree_modByMonic_lt f hm
    rw [degree_eq_natDegree hm.ne_zero, P8_natDegree p hp5] at this
    exact_mod_cast this
  have h0 : AdjoinRoot.mk (P8poly p) (C (p : ZMod (p ^ 2)) * r) = 0 := by
    rw [map_mul, AdjoinRoot.mk_C, map_natCast, hmr]
    exact ha
  rw [AdjoinRoot.mk_eq_zero] at h0
  have hCdeg : (C (p : ZMod (p ^ 2)) * r).degree < 8 := by
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    calc (C (p : ZMod (p ^ 2))).degree + r.degree ≤ 0 + r.degree := by
          gcongr
          exact degree_C_le
      _ = r.degree := zero_add _
      _ < 8 := hrdeg
  have hz := eq_zero_of_dvd p hp5 _ hCdeg h0
  have hI : r ∈ Ideal.map (C : ZMod (p ^ 2) →+* (ZMod (p ^ 2))[X])
      (Ideal.span {(p : ZMod (p ^ 2))}) := by
    rw [Ideal.mem_map_C_iff]
    intro n
    rw [Ideal.mem_span_singleton']
    apply coeff_mem p hp
    have := congrArg (fun q => coeff q n) hz
    simpa [coeff_C_mul] using this
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hI
  obtain ⟨s, hs⟩ := hI
  refine ⟨AdjoinRoot.mk (P8poly p) s, ?_⟩
  rw [← hmr, ← hs, map_mul, AdjoinRoot.mk_C, map_natCast, mul_comm]

/-- Punkt 6: ganze Zahlen, die in `A` verschwinden, sind durch `p^2` teilbar. -/
lemma int_zero (p : ℕ) (hp5 : 5 < p) (z : ℤ) (hz : ((z : ℤ) : AdjoinRoot (P8poly p)) = 0) :
    ((p : ℤ) ^ 2) ∣ z := by
  have : Fact (1 < p ^ 2) := ⟨one_lt_sq_of p hp5⟩
  rw [← map_intCast (AdjoinRoot.of (P8poly p)), ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_zero] at hz
  have hdeg : (C (z : ZMod (p ^ 2))).degree < 8 :=
    lt_of_le_of_lt degree_C_le (by exact_mod_cast (by norm_num : (0:ℕ) < 8))
  have h0 := eq_zero_of_dvd p hp5 _ hdeg hz
  rw [C_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact_mod_cast h0

theorem ring_exists (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    ∃ (A : Type) (_ : CommRing A) (k t : A),
      k ^ 8 + k ^ 7 + 7 * k ^ 6 - 7 * k ^ 5 + 7 * k ^ 3 + 7 * k ^ 2 - k + 1 = 0
      ∧ 10 * t = 1
      ∧ ((p : ℕ) : A) ^ 2 = 0
      ∧ (∀ a : A, ((p : ℕ) : A) * a = 0 → ∃ b : A, a = ((p : ℕ) : A) * b)
      ∧ (∀ z : ℤ, ((z : ℤ) : A) = 0 → ((p : ℤ) ^ 2) ∣ z) := by
  obtain ⟨t, ht⟩ := ten_inv p hp hp5
  exact ⟨AdjoinRoot (P8poly p), inferInstance, AdjoinRoot.root (P8poly p), t,
    root_eq p, ht, p_sq_zero p, ann_p p hp hp5, int_zero p hp5⟩

end OMA.H4


/-! H4 of oeis-a329478.R1, part H: assembly. -/

namespace OMA.H4

open Polynomial OMA.S_oeis_a329478

lemma Tc_four (n : ℕ) : Tc (4 : ℤ) (-1) n = t n := by
  have h : (X ^ 2 + C (4 : ℤ) * X + C (-1) : ℤ[X]) = X ^ 2 + 4 * X - 1 := by
    simp only [map_neg, map_one, map_ofNat] <;> ring
  unfold Tc t
  rw [h]

lemma dvd_of_zmod (p : ℕ) (z : ℤ) (h : ((z : ℤ) : ZMod p) = 0) : ∃ c : ℤ, z = (p : ℤ) * c := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h
  exact ⟨c, hc⟩

lemma e_px_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (k t : A) :
    f (e_px k t) = e_px (f k) (f t) := by
  unfold e_px
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, map_one]

lemma e_py_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (k t : A) :
    f (e_py k t) = e_py (f k) (f t) := by
  unfold e_py
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, map_one]

lemma e_yi_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (k t : A) :
    f (e_yi k t) = e_yi (f k) (f t) := by
  unfold e_yi
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, map_one]

lemma Fe'_eq {A : Type*} [CommRing A] (u : ℕ → ℤ) (M : ℕ) (x : A) : Fe' u M x = Fe u M x := rfl

lemma Fe_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (u : ℕ → ℤ) (M : ℕ) (x : A) :
    f (Fe u M x) = Fe u M (f x) := by
  unfold Fe
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, map_pow, map_intCast]

/-- The value of `T̂_n` at the CM point. -/
lemma Tc_at {A : Type*} [CommRing A] (e ei : A) (he : ei * e = 1) (n : ℕ) :
    Tc (-4 * e ^ 2) (-e ^ 4) n = e ^ (2 * n) * ((-1) ^ n * ((t n : ℤ) : A)) := by
  have s1 := Tc_scale (e ^ 2) (-4 : A) (-1) n
  rw [show e ^ 2 * (-4 : A) = -4 * e ^ 2 by ring, show (e ^ 2) ^ 2 * (-1 : A) = -e ^ 4 by ring,
    ← pow_mul, ← pow_mul, show 2 * (2 * n) = 2 * n + 2 * n by ring, pow_add] at s1
  have s2 := Tc_scale (-1 : A) 4 (-1) n
  rw [show (-1 : A) * 4 = -4 by ring, show (-1 : A) ^ 2 * (-1) = -1 by ring] at s2
  have s3 : Tc (4 : A) (-1) n = ((t n : ℤ) : A) := by
    have h := Tc_map (Int.castRingHom A) 4 (-1) n
    rw [Tc_four] at h
    simpa using h.symm
  have h3 : (-1 : A) ^ (2 * n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [s3, h3, one_mul] at s2
  have h1 : ei ^ (2 * n) * e ^ (2 * n) = 1 := by rw [← mul_pow, he, one_pow]
  have h2 : (-1 : A) ^ n * (-1 : A) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  generalize hw : (-1 : A) ^ n = w at s2 h2 ⊢
  generalize hE : e ^ (2 * n) = E at s1 h1 ⊢
  generalize hI : ei ^ (2 * n) = I at h1
  generalize hT : Tc (-4 * e ^ 2) (-e ^ 4) n = T at s1 ⊢
  generalize hT4 : Tc (-4 : A) (-1) n = T4 at s1 s2
  linear_combination (E * T4 - T) * h1 + I * s1 + E * w * s2 - E * T4 * h2

theorem H4_main (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hj : jacobiSym (-15) p = -1) :
    S p ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  haveI := Fact.mk hp
  obtain ⟨A, instA, k, tt, hk, ht, hpp, hann, hinj⟩ := ring_exists p hp hp5
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hu0 := beta_zero
  have hu1 := beta_one
  have hur := beta_rec
  have hup := beta_prime p hp
  have hu2p := beta_two_prime p hp
  obtain ⟨c1, hc1⟩ := dvd_of_zmod p (beta (p - 1) - 1) (by
    rw [Int.cast_sub, Int.cast_one, beta_pred_prime p hp, sub_self])
  have hk8 : P8 k = 0 := by unfold P8; exact hk
  -- the quotient modulo p
  obtain ⟨I, hI⟩ : ∃ I : Ideal A, I = Ideal.span {((p : ℕ) : A)} := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : A →+* A ⧸ I, ρ = Ideal.Quotient.mk I := ⟨_, rfl⟩
  have hρp : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast ρ p, hρ, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.subset_span rfl
  have hker : ∀ a : A, ρ a = 0 → ∃ b, a = ((p : ℕ) : A) * b := by
    intro a ha
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem, hI, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, hb⟩ := ha
    exact ⟨b, by rw [← hb, mul_comm]⟩
  have hkb : P8 (ρ k) = 0 := by
    have h := congrArg ρ hk8
    unfold P8 at h ⊢
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero] using h
  have htb : 10 * ρ tt = 1 := by
    have h := congrArg ρ ht
    simpa only [map_mul, map_ofNat, map_one] using h
  have hup1B : ((beta (p - 1) : ℤ) : A ⧸ I) = 1 := by
    have h : ((beta (p - 1) - 1 : ℤ) : A ⧸ I) = 0 := by
      rw [hc1]; push_cast; rw [hρp, zero_mul]
    push_cast at h
    linear_combination h
  have heul : ((-15 : ℤ) : A ⧸ I) ^ (p / 2) = -1 := by
    obtain ⟨c, hc⟩ := dvd_of_zmod p ((-15) ^ (p / 2) + 1) (by
      rw [Int.cast_add, Int.cast_pow, Int.cast_one, ← legendreSym.eq_pow, jacobiSym.legendreSym.to_jacobiSym, hj,
        Int.cast_neg, Int.cast_one, neg_add_cancel])
    have h : (((-15) ^ (p / 2) + 1 : ℤ) : A ⧸ I) = 0 := by
      rw [hc]; push_cast; rw [hρp, zero_mul]
    push_cast at h ⊢
    linear_combination h
  -- zeros of F_p in the quotient
  have r1 := cm_r1 (ρ k) (ρ tt) hkb htb
  have r2 := cm_r2 (ρ k) (ρ tt) hkb htb
  have r3 := cm_r3 (ρ k) (ρ tt) hkb htb
  have r4 := cm_r4 (ρ k) (ρ tt) hkb htb
  have r5 := cm_r5 (ρ k) (ρ tt) hkb htb
  have r6 := cm_r6 (ρ k) (ρ tt) hkb htb
  have r7 := cm_r7 (ρ k) (ρ tt) hkb htb
  have r8 := cm_r8 (ρ k) (ρ tt) hkb htb
  have r9 := cm_r9 (ρ k) (ρ tt) hkb htb
  have r10 := cm_r10 (ρ k) (ρ tt) hkb htb
  have r11 := cm_r11 (ρ k) (ρ tt) hkb htb
  have r12 := cm_r12 (ρ k) (ρ tt) hkb htb
  have r13 := cm_r13 (ρ k) (ρ tt) hkb htb
  have r14 := cm_r14 (ρ k) (ρ tt) hkb htb
  have hxB : Fe beta p (Xi (ρ k) (e_ip (ρ k) (ρ tt))) = 0 :=
    cyc p hp hp5 hρp beta hu0 hu1 hur hup hu2p hup1B heul (ρ k) (e_ip (ρ k) (ρ tt))
      (e_im (ρ k) (ρ tt)) (e_kp (ρ k) (ρ tt)) (e_ipp (ρ k) (ρ tt)) (e_imp (ρ k) (ρ tt))
      (e_gam (ρ k) (ρ tt)) (5 * ρ tt)
      (by linear_combination r1) (by linear_combination r2) (by linear_combination r3)
      (by linear_combination r4)
      (by unfold Xi Xi2; linear_combination r6)
      (by unfold Xi Xi2
          linear_combination r7
            - (e_kp (ρ k) (ρ tt) ^ 2 * (1 + e_kp (ρ k) (ρ tt)) * e_imp (ρ k) (ρ tt)) * r5)
      (by unfold Xi
          linear_combination r8
            + ((1 + ρ k) ^ 2 * e_im (ρ k) (ρ tt) * (1 + e_kp (ρ k) (ρ tt)) ^ 2 * e_imp (ρ k) (ρ tt)) * r5)
      r9 (by linear_combination htb)
  have hyB := y_chain p hp hp5 hρp beta hu0 hu1 hur hup hu2p hup1B (ρ k) (e_ip (ρ k) (ρ tt))
      (e_im (ρ k) (ρ tt)) (e_ka (ρ k) (ρ tt)) (e_ikp (ρ k) (ρ tt)) (e_ikm (ρ k) (ρ tt))
      (e_yi (ρ k) (ρ tt))
      (by linear_combination r1) (by linear_combination r2) (by linear_combination r10)
      (by linear_combination r11)
      (by unfold Xi Xi2; linear_combination r13)
      (by unfold Xi2; linear_combination r14 - (e_yi (ρ k) (ρ tt)) * r12)
      hxB
  have hxB' : Fe beta p (e_px (ρ k) (ρ tt)) = 0 := by
    rw [show e_px (ρ k) (ρ tt) = Xi (ρ k) (e_ip (ρ k) (ρ tt)) by unfold Xi; linear_combination r5]
    exact hxB
  have hyB' : Fe beta p (e_py (ρ k) (ρ tt)) = 0 := by
    rw [show e_py (ρ k) (ρ tt) = Xi2 (e_ka (ρ k) (ρ tt)) (e_ikm (ρ k) (ρ tt)) by
      unfold Xi2; linear_combination r12]
    exact hyB.1
  -- back to A
  have hFx : ∃ c : A, Fe' beta p (e_px k tt) = ((p : ℕ) : A) * c := by
    apply hker
    rw [Fe'_eq, Fe_map, e_px_map]; exact hxB'
  have hFy : ∃ c : A, Fe' beta p (e_py k tt) = ((p : ℕ) : A) * c := by
    apply hker
    rw [Fe'_eq, Fe_map, e_py_map]; exact hyB'
  have hFy' : ∃ c : A, Fe' beta p (-(e_yi k tt)) = ((p : ℕ) : A) * c := by
    apply hker
    rw [Fe'_eq, Fe_map, map_neg, e_yi_map]; exact hyB.2
  have a14 := cm_r14 k tt hk8 ht
  have a15 := cm_r15 k tt hk8 ht
  have a16 := cm_r16 k tt hk8 ht
  have a17 := cm_r17 k tt hk8 ht
  have hup1A : ∃ c : A, ((beta (p - 1) : ℤ) : A) = 1 + ((p : ℕ) : A) * c := by
    refine ⟨((c1 : ℤ) : A), ?_⟩
    have h := congrArg (Int.cast : ℤ → A) hc1
    push_cast at h
    linear_combination h
  have hzero := satz_I p hp hpp hann beta hu0 hu1 hur hup1A (e_px k tt) (e_py k tt) (e_yi k tt)
    (e_ei k tt) (by linear_combination a14) (by linear_combination a15) hFy hFy' hFx
  -- the value of N_p(x)
  obtain ⟨x, hx⟩ : ∃ x : A, x = e_px k tt := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : A, y = e_py k tt := ⟨_, rfl⟩
  obtain ⟨ei, hei⟩ : ∃ ei : A, ei = e_ei k tt := ⟨_, rfl⟩
  rw [← hx, ← hy] at hzero a15 a16 a17
  rw [← hei] at a15
  obtain ⟨e, he⟩ : ∃ e : A, e = 1 + y * x := ⟨_, rfl⟩
  have hee : ei * e = 1 := by rw [he]; linear_combination a15
  have hbh : bh x y = -4 * e ^ 2 := by
    unfold bh; rw [he]; linear_combination a16
  have h4 : (4 : A) * (25 * tt ^ 2) = 1 := by linear_combination (10 * tt + 1) * ht
  have hch : ch x y = -e ^ 4 := by
    have h4ch : 4 * ch x y = -4 * e ^ 4 := by
      have hid : 4 * ch x y = bh x y ^ 2 - (y - x) ^ 2 * e ^ 2 := by
        unfold bh ch phi; rw [he]; ring
      rw [hid, hbh]
      linear_combination (-(e ^ 2)) * a17 + (20 * e ^ 2 * (e + 1 + x * y)) * he
    linear_combination (25 * tt ^ 2) * h4ch - (ch x y + e ^ 4) * h4
  have hNN : eval x (NN beta (X : A[X]) (C y) p) = e ^ (2 * (p - 1)) * ((S p : ℤ) : A) := by
    have h := NN_map (evalRingHom x) beta (X : A[X]) (C y) p
    simp only [coe_evalRingHom, eval_X, eval_C] at h
    rw [h]
    unfold NN S
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := Finset.mem_range.mp hn
    have hee' : ee x y = e := by unfold ee; rw [he]
    rw [hbh, hch, hee', Tc_at e ei hee n, show 2 * (p - 1) = 2 * n + 2 * (p - 1 - n) by omega, pow_add]
    push_cast
    ring
  rw [hNN] at hzero
  have hS : ((S p : ℤ) : A) = 0 :=
    unit_pow_cancel e ei _ (by linear_combination hee) (2 * (p - 1)) hzero
  exact (Int.modEq_zero_iff_dvd).mpr (hinj (S p) hS)

end OMA.H4

theorem OMA.solution : OMA.R_oeis_a329478_R1.H4 :=
  fun p hp h5 hj => OMA.H4.H4_main p hp h5 hj
