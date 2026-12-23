import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

-- Reduction of mo-297054.R1.H2.R1.H2.R1.H2. Credit: @wanghaozong88.
-- The formal derivative of a finite truncated exponential gives its normalized
-- logarithmic-jet recurrence through the last contributing power. At a given
-- degree only compositions of active moment indices contribute. The longest
-- such composition bounds the Taylor order required. The residual targets
-- are explicit coefficients in the atomic moments, with no unknown sequences.
-- The four-factor coefficient is addressed by the accompanying projection proof.
-- For earlier gap results see https://arxiv.org/abs/2610.23817 and
-- https://arxiv.org/abs/1311.7668 .

namespace KrzyzReduction
open Finset PowerSeries

theorem coeff_product (A B : PowerSeries ℂ) (n : ℕ) :
    coeff n (A*B) = ∑ i ∈ range (n+1), coeff i A * coeff (n-i) B := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B) n

theorem support {n : ℕ} (b q : ℕ → ℂ)
    (rec : ∀ k, 0 < k → k ≤ n →
      (k:ℂ)*b k = ∑ i ∈ range k, ((k-i:ℕ):ℂ)*(-2*q (k-i))*b i) :
    ∀ k ≤ n, b k ≠ 0 → ∃ l : List ℕ, l.sum = k ∧ ∀ j ∈ l, 0 < j ∧ q j ≠ 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn hb
    by_cases hk : k = 0
    · exact ⟨[], by simp [hk], by simp⟩
    have hsum : (∑ i ∈ range k, ((k-i:ℕ):ℂ)*(-2*q (k-i))*b i) ≠ 0 := by
      rw [← rec k (by omega) hkn]
      exact mul_ne_zero (by exact_mod_cast hk) hb
    obtain ⟨i, hi, ht⟩ := exists_ne_zero_of_sum_ne_zero hsum
    have hik := mem_range.mp hi
    have hq : q (k-i) ≠ 0 := by intro hz; simp [hz] at ht
    have hbi : b i ≠ 0 := by intro hz; simp [hz] at ht
    obtain ⟨l, hl, hal⟩ := ih i hik (by omega) hbi
    refine ⟨(k-i)::l, by simp [hl, Nat.sub_add_cancel hik.le], ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨by omega, hq⟩
    · exact hal j hj

/-- At any specified degree the longest active composition bounds the
number of terms of the scalar exponential series that enter the coefficient. -/

theorem finite_jet {n : ℕ} (b q : ℕ → ℂ)
    (rec : ∀ k, 0 < k → k ≤ n →
      (k:ℂ)*b k = ∑ i ∈ range k, ((k-i:ℕ):ℂ)*(-2*q (k-i))*b i) (d : ℕ)
    (hs : ∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ d) :
    b n = b 0 * coeff n (∑ k ∈ Finset.range (d+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * (PowerSeries.mk (fun j => if j=0 then 0 else q j))^k) := by
  let moments (q : ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk (fun k => if k=0 then 0 else q k)
  let weight (d : ℕ) : ℂ := (-2)^d/d.factorial
  let truncExp (Q : PowerSeries ℂ) (d : ℕ) := ∑ k ∈ range (d+1), C (weight k)*Q^k
  have tz (Q : PowerSeries ℂ) : truncExp Q 0 = 1 := by simp [truncExp, weight]
  have ts (Q : PowerSeries ℂ) (d : ℕ) :
      truncExp Q (d+1) = truncExp Q d + C (weight (d+1))*Q^(d+1) := sum_range_succ _ _
  have weight_next (d : ℕ) : weight (d+1)*(d+1) = -2 * weight d := by
    unfold weight
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hd : (d:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have hf : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
    field_simp
  have derivative_trunc (Q : PowerSeries ℂ) (d : ℕ) :
      derivative ℂ (truncExp Q (d+1)) =
        truncExp Q d * (C (-2) * derivative ℂ Q) := by
    have term (j : ℕ) : derivative ℂ (C (weight (j+1))*Q^(j+1)) =
        C (weight j)*Q^j*(C (-2)*derivative ℂ Q) := by
      rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, derivative_pow]
      simp only [Nat.add_sub_cancel]
      have hw : C (R := ℂ) (weight (j+1)) * ((j+1 : ℕ) : PowerSeries ℂ) =
          C (-2)*C (weight j) := by
        rw [← map_natCast (C : ℂ →+* PowerSeries ℂ), ← map_mul, Nat.cast_succ,
          weight_next, map_mul]
      linear_combination Q^j * derivative ℂ Q * hw
    induction d with
    | zero => simp [ts, tz, weight]
    | succ d ih =>
      rw [ts, map_add, ih, term, ts, add_mul]
  have coeff_trunc_step (q : ℕ → ℂ) (d n : ℕ) (hn : 0 < n) :
      (n:ℂ)*coeff n (truncExp (moments q) (d+1)) =
        ∑ i ∈ range n, ((n-i:ℕ):ℂ)*(-2*q (n-i))*coeff i (truncExp (moments q) d) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := congrArg (coeff k) (derivative_trunc (moments q) d)
    rw [coeff_derivative, coeff_product] at h
    rw [Nat.cast_succ, mul_comm, h]
    apply sum_congr rfl
    intro i hi
    have hik : i ≤ k := by simpa using mem_range.mp hi
    have hsub : k-i+1 = k+1-i := by omega
    have hc : ((k-i:ℕ):ℂ)+1 = ((k+1-i:ℕ):ℂ) := by exact_mod_cast hsub
    have hq : coeff (k-i+1) (moments q) = q (k+1-i) := by
      dsimp only [moments]; rw [coeff_mk, if_neg (by omega), hsub]
    rw [coeff_C_mul, coeff_derivative, hq, hc]
    ring
  have coeff_zero_trunc (q : ℕ → ℂ) (d : ℕ) : coeff 0 (truncExp (moments q) d) = 1 := by
    induction d with
    | zero => simp [tz]
    | succ d ih =>
      rw [ts, map_add, ih, coeff_C_mul]
      have hzero : constantCoeff (moments q) = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; dsimp only [moments]; rw [coeff_mk]; simp
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, hzero, zero_pow (by omega), mul_zero, add_zero]
  have sparse_coefficient {N : ℕ} (b q : ℕ → ℂ)
      (rec : ∀ k, 0 < k → k ≤ N →
        (k:ℂ)*b k = ∑ i ∈ range k, ((k-i:ℕ):ℂ)*(-2*q (k-i))*b i) (d : ℕ) :
      ∀ n ≤ N, (∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ d) →
        b n = b 0 * coeff n (truncExp (moments q) d) := by
    induction d with
    | zero =>
      intro n hn hs
      by_cases hz : n=0
      · simp [hz, coeff_zero_trunc]
      simp only [tz, coeff_one, if_neg hz, mul_zero]
      by_contra h
      obtain ⟨l,he,ha⟩ := support b q rec n hn h
      have hempty : l = [] := List.length_eq_zero_iff.mp (by have := hs l he ha; omega)
      simp_all
    | succ d ih =>
      intro n hn hs
      by_cases hz : n=0
      · simp [hz, coeff_zero_trunc]
      apply mul_left_cancel₀ (by exact_mod_cast hz : (n:ℂ) ≠ 0)
      rw [rec n (by omega) hn, mul_left_comm, coeff_trunc_step q d n (by omega), mul_sum]
      apply sum_congr rfl
      intro i hi
      have hin := mem_range.mp hi
      by_cases hq : q (n-i) = 0
      · simp [hq]
      have small : ∀ l : List ℕ, l.sum = i → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ d := by
        intro l hl hal
        have hlen := hs ((n-i)::l) (by simp [hl, Nat.sub_add_cancel hin.le]) (by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨by omega, hq⟩
          · exact hal j hj)
        simp only [List.length_cons] at hlen
        omega
      rw [ih i (by omega) small]
      ring
  exact sparse_coefficient b q rec d n le_rfl hs

end KrzyzReduction

namespace OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖ = 1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i : ℂ)*u i^k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∃ l : List ℕ, l.sum = n ∧ (∀ j ∈ l, 0 < j ∧ q j ≠ 0) ∧ l.length = 4) →
    (∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ 4) →
    Real.exp (-t)*‖PowerSeries.coeff n (∑ k ∈ Finset.range (4+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * (PowerSeries.mk (fun j => if j=0 then 0 else q j))^k)‖ ≤ 2/Real.exp 1

def H2 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖ = 1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i : ℂ)*u i^k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∃ l : List ℕ, l.sum = n ∧ (∀ j ∈ l, 0 < j ∧ q j ≠ 0) ∧ l.length = 5) →
    (∀ l : List ℕ, l.sum = n → (∀ j ∈ l, 0 < j ∧ q j ≠ 0) → l.length ≤ 5) →
    Real.exp (-t)*‖PowerSeries.coeff n (∑ k ∈ Finset.range (5+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * (PowerSeries.mk (fun j => if j=0 then 0 else q j))^k)‖ ≤ 2/Real.exp 1

def H3 : Prop :=
  ∀ n m : ℕ, 6 ≤ n → m ≤ 2*n+1 →
  ∀ (w : Fin m → ℝ) (u : Fin m → ℂ), (∀ i, 0 ≤ w i) → (∀ i, ‖u i‖ = 1) →
    let t := ∑ i, w i
    let q (k : ℕ) : ℂ := ∑ i, (w i : ℂ)*u i^k
    Real.exp (t-1) < t*(1+2*t)^(n-1) →
    (∃ l : List ℕ, l.sum = n ∧ (∀ j ∈ l, 0 < j ∧ q j ≠ 0) ∧ 6 ≤ l.length) →
    Real.exp (-t)*‖PowerSeries.coeff n (∑ k ∈ Finset.range (n+1), PowerSeries.C ((-2:ℂ)^k / k.factorial) * (PowerSeries.mk (fun j => if j=0 then 0 else q j))^k)‖ ≤ 2/Real.exp 1

theorem main : H1 → H2 → H3 → OMA.R_mo_297054_R1_H2_R1_H2_R1.H2 := by
  intro four five many n m hn hm w u hw hu t q hmass hex b hb rec
  by_cases h4 : ∀ l : List ℕ, l.sum = n → (∀ k ∈ l, 0 < k ∧ q k ≠ 0) → l.length ≤ 4
  · obtain ⟨l,hl,ha,hk⟩ := hex
    have hupp := h4 l hl ha
    rw [KrzyzReduction.finite_jet b q rec 4 h4, norm_mul, hb]
    exact four n m hn hm w u hw hu hmass ⟨l,hl,ha,by omega⟩ h4
  push Not at h4
  by_cases h5 : ∀ l : List ℕ, l.sum = n → (∀ k ∈ l, 0 < k ∧ q k ≠ 0) → l.length ≤ 5
  · obtain ⟨l,hl,ha,hk⟩ := h4
    have hupp := h5 l hl ha
    rw [KrzyzReduction.finite_jet b q rec 5 h5, norm_mul, hb]
    exact five n m hn hm w u hw hu hmass ⟨l,hl,ha,by omega⟩ h5
  · push Not at h5
    obtain ⟨l,hl,ha,hk⟩ := h5
    have upper (s : List ℕ) (hp : ∀ k ∈ s, 0 < k) : s.length ≤ s.sum := by
      induction s with
      | nil => simp
      | cons x s ih =>
        have h₁ := hp x (by simp)
        have h₂ := ih (fun k hk => hp k (by simp [hk]))
        simp only [List.length_cons, List.sum_cons]
        omega
    rw [KrzyzReduction.finite_jet b q rec n (fun s he hp => he ▸ upper s (fun k hk => (hp k hk).1)), norm_mul, hb]
    exact many n m hn hm w u hw hu hmass ⟨l,hl,ha,by omega⟩

end OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1
