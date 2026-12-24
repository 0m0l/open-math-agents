import OMAReductions.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Products with specified binary blocks

Apply factors of the form 1+2^k, which have isolated ones. For
the low digits, multiplying an odd number by such a factor flips
bit k without changing any lower bit. For the leading block choose
a large d divisible by the prescribed modulus. Repeatedly multiply
by 1+2^d and increase the exponent by d. The normalized quantity
grows by the factor 1+2^(-d). Bernoulli's inequality supplies
a finite crossing and the overshoot is less than one unit.
-/

namespace FibBand
open OMA.S_oeis_a269363

private def Sparse (L : List ℕ) : Prop :=
  ∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a

private lemma join {a b k : ℕ} (ha : IsFibbinary a) (hb : IsFibbinary b)
    (small : a < 2 ^ k) : IsFibbinary (a + 2 ^ (k+1) * b) := by
  have sm : a < 2 ^ (k+1) := small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have low (j : ℕ) (hj : j < k+1) :
      (a + 2^(k+1)*b).testBit j = a.testBit j := by
    have e := Nat.testBit_mod_two_pow (a + 2^(k+1)*b) (k+1) j
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt sm, hj] using e.symm
  have high (j : ℕ) :
      (a + 2^(k+1)*b).testBit (j+(k+1)) = b.testBit j := by
    rw [Nat.testBit_add, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt sm, zero_add]
  intro i
  rcases lt_trichotomy i k with h|rfl|h
  · rw [low i (by omega),low (i+1) (by omega)]
    exact ha i
  · rw [low i (by omega),Nat.testBit_lt_two_pow small]
    simp
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i by omega)
    rw [add_comm (k+1) j,show j+(k+1)+1=(j+1)+(k+1) by omega,high,high]
    exact hb j

private lemma unit : IsFibbinary 1 := by
  intro i
  rw [Nat.testBit_lt_two_pow (show 1 < 2^(i+1) by
    exact lt_of_le_of_lt (by omega : 1 ≤ i+1) Nat.lt_two_pow_self)]
  simp

private lemma factor {k : ℕ} (hk : 2 ≤ k) :
    (1+2^k) % 4 = 1 ∧ IsFibbinary (1+2^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have sm : 1 < 2^(1+j) := by
    exact lt_of_le_of_lt (by omega : 1 ≤ 1+j) Nat.lt_two_pow_self
  constructor
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (show 4 ∣ 2^(2+j) from
        pow_dvd_pow 2 (show 2 ≤ 2+j by omega))]
  · have h := join unit unit sm
    rw [mul_one,show 1+j+1=2+j by omega] at h
    exact h

private lemma residue {L : List ℕ} (h : Sparse L) : L.prod % 4 = 1 := by
  induction L with
  | nil => decide
  | cons a L ih =>
    rw [List.prod_cons,Nat.mul_mod,(h a (by simp)).1,ih (fun x hx => h x (by simp [hx]))]

private lemma raise_bit {x t k : ℕ} (hx : x % 4 = 1) (h : x ≡ t [MOD 2^k]) :
    x ≡ t [MOD 2^(k+1)] ∨ x*(1+2^k) ≡ t [MOD 2^(k+1)] := by
  obtain ⟨q,hq⟩ := Nat.modEq_iff_dvd.mp h
  rcases Int.even_or_odd q with ⟨j,hj⟩|⟨j,hj⟩
  · left
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨j,?_⟩
    rw [hq,hj,pow_succ]
    push_cast
    ring
  · right
    apply Nat.modEq_iff_dvd.mpr
    obtain ⟨r, hr⟩ : ∃ r : ℤ, (x:ℤ) = 2*r+1 := ⟨↑(x/2),by omega⟩
    refine ⟨j-r,?_⟩
    rw [hj] at hq
    push_cast at hq ⊢
    rw [pow_succ]
    linear_combination hq - (2:ℤ)^k * hr

private lemma suffix (x t : ℕ) (hx : x % 4 = 1) (ht : t % 4 = 1)
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : List ℕ, Sparse L ∧ x*L.prod ≡ t [MOD 2^k] := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨[],by simp [Sparse],by
      rw [List.prod_nil,mul_one,show (2:ℕ)^2=4 by decide]
      exact hx.trans ht.symm⟩
  | succ k hk ih =>
    obtain ⟨L,hL,h⟩ := ih
    have hl : (x*L.prod) % 4 = 1 := by rw [Nat.mul_mod,hx,residue hL]
    rcases raise_bit hl h with h|h
    · exact ⟨L,hL,h⟩
    · refine ⟨(1+2^k)::L,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact factor hk
        · exact hL a ha
      · simpa only [List.prod_cons,mul_assoc,mul_comm,mul_left_comm] using h

private lemma growth (N j : ℕ) : (N+j)*N^j ≤ N*(1+N)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ ((N+j)*N^j)*(1+N) := by
        rw [pow_succ]
        nlinarith [show 0 ≤ j*N^j by positivity]
      _ ≤ _ := by
        rw [pow_succ,← mul_assoc]
        exact Nat.mul_le_mul_right _ ih

private lemma cross (N x T : ℕ) (hn : 0 < N) (hx : 0 < x) (h0 : x < T) :
    ∃ j : ℕ, T*N^j ≤ x*(1+N)^j ∧ x*(1+N)^j*N < T*N^j*(1+N) := by
  have found : ∃ j : ℕ, T*N^j ≤ x*(1+N)^j := by
    refine ⟨N*T,?_⟩
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ = N*T * N^(N*T) := by rw [mul_assoc]
      _ ≤ (N+N*T) * N^(N*T) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ N*(1+N)^(N*T) := growth _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hx)
  refine ⟨Nat.find found,Nat.find_spec found,?_⟩
  cases h : Nat.find found with
  | zero =>
    have u := Nat.find_spec found
    rw [h] at u
    simp at u
    omega
  | succ j =>
    have lt := lt_of_not_ge (Nat.find_min found (show j < Nat.find found by omega))
    rw [pow_succ,pow_succ]
    calc
      _ = x*(1+N)^j * ((1+N)*N) := by ring
      _ < T*N^j * ((1+N)*N) := Nat.mul_lt_mul_of_pos_right lt (by positivity)
      _ = _ := by ring

theorem bands (x t k c m r B : ℕ) (hx : x%4=1) (ht : t%4=1) (hk : 2 ≤ k)
    (hc : 0 < c) (hm : 0 < m) :
    ∃ (L : List ℕ) (e : ℕ), (∀ a ∈ L, a%4=1 ∧ IsFibbinary a) ∧ B ≤ e ∧
      e % m = r % m ∧ x*L.prod ≡ t [MOD 2^k] ∧
      c * 2^e ≤ x*L.prod ∧ x*L.prod < (c+1) * 2^e := by
  obtain ⟨L,hL,h⟩ := suffix x t hx ht k hk
  let y := x*L.prod
  have yp : 0 < y := by
    have u : y%4=1 := by rw [show y=x*L.prod by rfl,Nat.mul_mod,hx,residue hL]
    omega
  let t₀ := r + m*(B+y)
  let d := m*(k+c)
  let N := 2^d
  have d0 : k+c ≤ d := Nat.le_mul_of_pos_left _ hm
  have t0 : B+y ≤ t₀ := (Nat.le_mul_of_pos_left (B+y) hm).trans (Nat.le_add_left _ _)
  have yn : y < c*2^t₀ := calc
    _ ≤ t₀ := by omega
    _ < 2^t₀ := Nat.lt_two_pow_self
    _ ≤ _ := Nat.le_mul_of_pos_left _ hc
  have npos : 0 < N := by unfold N; positivity
  have cn : c ≤ N := (show c ≤ d by omega).trans Nat.lt_two_pow_self.le
  obtain ⟨j,hlo,hhi⟩ := cross N y (c*2^t₀) npos yp yn
  refine ⟨L ++ List.replicate j (1+N), t₀+d*j,?_,by omega,?_,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact hL a ha
    · have eq := (List.mem_replicate.mp ha).2
      rw [eq]
      exact factor (by omega : 2 ≤ d)
  · rw [show t₀+d*j = r + m*((B+y)+(k+c)*j) by unfold t₀ d; ring]
    exact Nat.add_mul_mod_self_left _ _ _
  · have u : N ≡ 0 [MOD 2^k] := Nat.modEq_zero_iff_dvd.mpr
      (pow_dvd_pow 2 (show k ≤ d by omega))
    have v : (1+N)^j ≡ 1 [MOD 2^k] := by
      simpa using Nat.ModEq.pow j (u.add_left 1)
    rw [List.prod_append,List.prod_replicate,← mul_assoc]
    simpa only [mul_one] using h.mul v
  · rw [List.prod_append,List.prod_replicate,← mul_assoc,pow_add,pow_mul,← mul_assoc]
    exact hlo
  · rw [List.prod_append,List.prod_replicate,← mul_assoc,pow_add,pow_mul]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
    change y*(1+N)^j*N < (c+1)*(2^t₀*N^j)*N
    calc
      _ < c*2^t₀*N^j*(1+N) := hhi
      _ = c*(1+N)*(2^t₀*N^j) := by ring
      _ ≤ ((c+1)*N)*(2^t₀*N^j) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

end FibBand

theorem OMA.solution : OMA.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1.H1 := FibBand.bands
