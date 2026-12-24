import OMAStatements.S_oeis_a320625
import Mathlib

-- Credit: @qdrs (first Lean proof)
-- Credit: @StarrySky123123 (one congruence before division)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/64356
-- Source: https://oeis.org/A320625

/-!
The twisted binomial row and its boundary identity are from the
original proof. Work modulo 3^(n+1) for the entire row. The simple
congruence chi(j) ≡ j mod 3 replaces the separate unit classes.
Only one exact division is needed at the end.
-/

namespace Central320
open OMA.S_oeis_a320625 Finset

/-- The nontrivial character mod 3. -/
def chi (d : ℕ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0

/-- `(-1)^j` on the integers prime to 3. -/
def g (j : ℕ) : ℤ := if j % 3 = 0 then 0 else (-1) ^ j

theorem chi_sum3 (D : ℕ) : chi D + chi (D + 1) + chi (D + 2) = 0 := by
  unfold chi
  split_ifs <;> omega

theorem chi_periodic (x y : ℕ) (h : x % 3 = y % 3) : chi x = chi y := by
  unfold chi
  rw [h]

theorem boundary (c : ℕ → ℤ) (D : ℕ) :
    ∑ i ∈ range D, chi (i + 1) * (c i + 2 * c (i + 1) + c (i + 2))
      = c 0 + ∑ i ∈ range D, chi (i + 1) * c (i + 1) - chi (D + 1) * c D
        + chi D * c (D + 1) := by
  induction D with
  | zero => simp [chi]
  | succ D ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h := chi_sum3 D
    rw [show D + 1 + 1 = D + 2 from rfl]
    linear_combination (c (D + 1)) * h

theorem pascal2 (N e : ℕ) :
    (2 * N + 2).choose (N + e + 2)
      = (2 * N).choose (N + e) + 2 * (2 * N).choose (N + (e + 1))
        + (2 * N).choose (N + (e + 2)) := by
  rw [Nat.choose_succ_succ',Nat.choose_succ_succ',Nat.choose_succ_succ']
  simp only [Nat.add_assoc]
  ring

/-- The one-sided twisted row sum. -/
def T (N : ℕ) : ℤ := ∑ i ∈ range N, chi (i + 1) * (((2 * N).choose (N + i + 1) : ℕ) : ℤ)

theorem T_succ (N : ℕ) : T (N + 1) = T N + (((2 * N).choose N : ℕ) : ℤ) := by
  unfold T
  have hb := boundary (fun e => (((2 * N).choose (N + e) : ℕ) : ℤ)) (N + 1)
  have hstep : ∀ i ∈ range (N + 1),
      chi (i + 1) * (((2 * (N + 1)).choose (N + 1 + i + 1) : ℕ) : ℤ)
        = chi (i + 1) * ((((2 * N).choose (N + i) : ℕ) : ℤ)
            + 2 * (((2 * N).choose (N + (i + 1)) : ℕ) : ℤ)
            + (((2 * N).choose (N + (i + 2)) : ℕ) : ℤ)) := by
    intro i _
    have h := pascal2 N i
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, show N + 1 + i + 1 = N + i + 2 by ring, h]
    push_cast
    ring
  rw [Finset.sum_congr rfl hstep, hb, Finset.sum_range_succ]
  have z1 : (2 * N).choose (N + (N + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have z2 : (2 * N).choose (N + (N + 1 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [z1, z2, Nat.cast_zero, mul_zero, add_zero, sub_zero]
  rw [add_comm]
  rfl

theorem T_eq (N : ℕ) : T N = ∑ k ∈ range N, (((2 * k).choose k : ℕ) : ℤ) := by
  induction N with
  | zero => simp [T]
  | succ N ih => rw [T_succ, ih, Finset.sum_range_succ]

theorem T_row (M Q : ℕ) (hQ : 2 * M = Q + 1) (hM : M % 3 = 2) :
    T M = -∑ e ∈ range M, chi (M + e) * ((Q.choose (M + e) : ℕ) : ℤ) := by
  unfold T
  rw [hQ, ← Finset.sum_neg_distrib]
  have h1 : ∀ i ∈ range M, chi (i + 1) * (((Q + 1).choose (M + i + 1) : ℕ) : ℤ)
      = chi (i + 1) * ((Q.choose (M + i) : ℕ) : ℤ)
        + chi (i + 1) * ((Q.choose (M + (i + 1)) : ℕ) : ℤ) := by
    intro i _
    rw [Nat.choose_succ_succ', Nat.add_assoc M i 1]
    push_cast
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have h2 : ∑ i ∈ range M, chi (i + 1) * ((Q.choose (M + (i + 1)) : ℕ) : ℤ)
      = ∑ e ∈ range M, chi e * ((Q.choose (M + e) : ℕ) : ℤ) := by
    have h := Finset.sum_range_succ' (fun e => chi e * ((Q.choose (M + e) : ℕ) : ℤ)) M
    have hz : Q.choose (M + M) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have c0 : chi 0 = 0 := by simp [chi]
    rw [Finset.sum_range_succ] at h
    simp only [hz, c0, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h
    exact h.symm
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h3 := chi_sum3 e
  have h4 : chi (M + e) = chi (e + 2) := chi_periodic _ _ (by omega)
  rw [h4]
  linear_combination ((Q.choose (M + e) : ℕ) : ℤ) * h3

theorem choose_pred_mod (n i : ℕ) (hi : i < 3 ^ n) :
    ((((3 ^ n - 1).choose i : ℕ) : ℤ) - (-1) ^ i) % 3 = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ih' := ih (by omega)
    have h3 : 3 ∣ (3 ^ n).choose (i + 1) :=
      Nat.Prime.dvd_choose_pow Nat.prime_three (by omega) (by omega)
    have hp := Nat.choose_succ_succ' (3 ^ n - 1) i
    have e : 3 ^ n - 1 + 1 = 3 ^ n := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num))
    rw [e] at hp
    rw [hp] at h3
    rw [pow_succ]
    omega


theorem term (n j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 3^n) :
    (3:ℤ)^n * 3 ∣ chi j * ((3^n).choose j : ℤ) + 3^n * g j := by
  by_cases zero : j%3=0
  · simp [chi,g,zero]
  have pos : 0<3^n := by positivity
  have h : 3^n * (3^n-1).choose (j-1) = (3^n).choose j * j := by
    simpa only [Nat.sub_add_cancel pos,Nat.sub_add_cancel lo] using
      Nat.add_one_mul_choose_eq (3^n-1) (j-1)
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ j by omega)).pow_left n
  obtain ⟨u,e⟩ := cop.dvd_of_dvd_mul_right (show 3^n ∣ (3^n).choose j*j from ⟨_,h.symm⟩)
  rw [e,mul_assoc] at h
  have mod := choose_pred_mod n (j-1) (by omega)
  rw [Nat.eq_of_mul_eq_mul_left pos h] at mod
  push_cast at mod
  have unit : chi j ≡ (j:ℤ) [ZMOD 3] := by
    unfold Int.ModEq chi
    split_ifs <;> omega
  have alt : g j = -((-1:ℤ)^(j-1)) := by
    unfold g
    rw [if_neg zero,show (-1:ℤ)^j=(-1:ℤ)^(j-1)*(-1) by
      rw [←pow_succ,Nat.sub_add_cancel lo]]
    ring
  have dv : (3:ℤ) ∣ chi j*u+g j := by
    rw [alt,←sub_eq_add_neg]
    have t := unit.mul_right (u:ℤ)
    rw [mul_comm (j:ℤ)] at t
    exact Int.dvd_of_emod_eq_zero (by unfold Int.ModEq at t;omega)
  rw [e]
  push_cast
  obtain ⟨l,e⟩ := dv
  exact ⟨l,by linear_combination (3:ℤ)^n*e⟩

theorem gsum (x : ℕ) :
    ∑ j ∈ range x, g j = if x % 6 = 2 then -1 else if x % 6 = 5 then 1 else 0 := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (-1 : ℤ) ^ x = if x % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd x with he | ho
      · rw [he.neg_one_pow, if_pos (Nat.even_iff.mp he)]
      · rw [ho.neg_one_pow, if_neg (by have := Nat.odd_iff.mp ho; omega)]
    unfold g
    rw [hpow]
    split_ifs <;> omega


end Central320

open Central320 OMA.S_oeis_a320625 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a320625.main := by
  intro n hn
  have p12 : 3^n%12=if n%2=1 then 3 else 9 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ h => rw [pow_succ];split_ifs at h ⊢ <;> omega
  have rem : 3^n%12=3 ∨ 3^n%12=9 := by split at p12 <;> omega
  let M := (3^n-1)/2+1
  have hpos : 1 ≤ 3^n := Nat.one_le_pow _ _ (by decide)
  have hM : 2*M=3^n+1 := by unfold M;omega
  have f : (s ((3^n-1)/2):ℤ) = T M := by
    rw [s,Nat.cast_sum,T_eq]
  have total := T_row M (3^n) hM (by omega)
  have eq : (3:ℤ)^n*3 ∣ ∑ i ∈ range M,
      (chi (M+i)*((3^n).choose (M+i):ℤ)+3^n*g (M+i)) := by
    refine dvd_sum fun i hi => ?_
    rw [mem_range] at hi
    exact term _ _ (by omega) (by omega)
  have cut : ∑ i ∈ range M, g (M+i) =
      (∑ j ∈ range (M+M),g j)-∑ i ∈ range M,g i := by
    rw [sum_range_add g M M];ring
  rw [sum_add_distrib,←mul_sum,cut,gsum,gsum] at eq
  have h2 : (M+M)%6=4 := by omega
  rw [h2] at eq
  obtain ⟨k,hk⟩ := eq
  have ans : (a n:ℤ) = -(if M%6=2 then -1 else if M%6=5 then 1 else 0)-3*k := by
    rw [a,Int.natCast_div,f,total]
    push_cast
    apply Int.ediv_eq_of_eq_mul_right (by positivity : (3:ℤ)^n≠0)
    norm_num at hk
    split_ifs at hk ⊢ <;> linear_combination -hk
  rw [Nat.odd_iff,Nat.even_iff]
  split_ifs at p12 ans <;> omega
