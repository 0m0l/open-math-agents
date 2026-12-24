import OMAReductions.R_oeis_a135528_R1
import Mathlib

/-!
# A dyadic mixing criterion for the Gilbreath array
Credit: @Zihanbubu
Source: https://oeis.org/A135528

Sample only rows k = 2,4,8,... . Allow fours, but use a mismatch
of the odd prime residues at shift k to plant a two in each long
window. Absolute differences then preclude a four at its apex.
-/

namespace OMA.R_oeis_a135528_R1_H1_R1
open OMA.S_oeis_a135528

/-- A relaxed height bound, only at dyadic depths. -/
def H1 : Prop :=
  ∀ r : ℕ, let k := 2^(r+1)
           ∀ j : ℕ, 2 ≤ j → j < 3*k → T k j ≤ min k 4

/-- A short initial segment of odd primes does not repeat its
residues modulo four at the indicated dyadic shift. -/
def H2 : Prop :=
  ∀ r : ℕ, let k := 2^(r+2)
           ∃ j : ℕ, 2 ≤ j ∧ j ≤ k ∧ T 0 j % 4 ≠ T 0 (j+k) % 4

lemma base_odd (j : ℕ) (hj : 2 ≤ j) : T 0 j % 2 = 1 := by
  cases j with
  | zero => omega
  | succ i =>
    rw [T]
    have hi : 2 < Nat.nth Nat.Prime i := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    have hp : (Nat.nth Nat.Prime i).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    exact hp.eq_two_or_odd.resolve_left hi.ne'

lemma tail_even (n j : ℕ) (hn : 1 ≤ n) (hj : 2 ≤ j) : T n j % 2 = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [T, Nat.dist]
    by_cases h : n = 0
    · subst n
      have h₁ := base_odd j hj
      have h₂ := base_odd (j+1) (by omega)
      omega
    · have h₁ := ih j (by omega) hj
      have h₂ := ih (j+1) (by omega) (by omega)
      omega

lemma dyadic (r n j : ℕ) (hj : 2 ≤ j) :
    T (n+2^r) j % 4 = 0 ↔ T n j % 4 = T n (j+2^r) % 4 := by
  induction r generalizing n j with
  | zero =>
    have hs (a b : ℕ) : T (a+1) b = Nat.dist (T a (b+1)) (T a b) := by rw [T]
    change T (n+1) j % 4 = 0 ↔ T n j % 4 = T n (j+1) % 4
    rw [hs, Nat.dist]
    omega
  | succ r ih =>
    rw [pow_succ, mul_two, ← Nat.add_assoc, ← Nat.add_assoc, ih _ j hj]
    have hp : 0 < (2:ℕ)^r := by positivity
    have h₁ := ih n j hj
    have h₂ := ih n (j+2^r) (by omega)
    have h₃ := tail_even (n+2^r) j (by omega) hj
    have h₄ := tail_even (n+2^r) (j+2^r) (by omega) (by omega)
    have h₅ : T n j % 2 = T n (j+2^r) % 2 ∧
        T n (j+2^r) % 2 = T n (j+2^r+2^r) % 2 := by
      by_cases hn : n = 0
      · subst n
        rw [base_odd j hj, base_odd _ (by omega), base_odd _ (by omega)]
        exact ⟨rfl,rfl⟩
      · rw [tail_even n j (by omega) hj, tail_even n _ (by omega) (by omega),
          tail_even n _ (by omega) (by omega)]
        exact ⟨rfl,rfl⟩
    omega

lemma apex (t k : ℕ) (hk : 1 ≤ k)
    (small : ∀ j : ℕ, 2 ≤ j → j ≤ t+2 → T k j ≤ 2) : T (k+t) 2 ≤ 2 := by
  induction t generalizing k with
  | zero => exact small 2 le_rfl le_rfl
  | succ t ih =>
    rw [show k+t.succ = k+1+t by omega]
    apply ih (k+1) (by omega)
    intro j hj h
    rw [T, Nat.dist]
    have a := small j hj (by omega)
    have b := small (j+1) (by omega) (by omega)
    omega

lemma mixed (t k : ℕ) (hk : 1 ≤ k)
    (cap : ∀ j : ℕ, 2 ≤ j → j ≤ t+2 → T k j ≤ 4)
    (hit : ∃ i : ℕ, 2 ≤ i ∧ i ≤ t+2 ∧ T k i = 2) :
    T (k+t) 2 ≤ 2 := by
  induction t generalizing k with
  | zero =>
    obtain ⟨i,hi,hj,h⟩ := hit
    have : i = 2 := by omega
    subst i
    exact h.le
  | succ t ih =>
    by_cases hnext : ∃ i : ℕ, 2 ≤ i ∧ i ≤ t+2 ∧ T (k+1) i = 2
    · rw [show k+t.succ = k+1+t by omega]
      refine ih (k+1) (by omega) ?_ hnext
      intro j hj h
      rw [T, Nat.dist]
      have a := cap j hj (by omega)
      have b := cap (j+1) (by omega) (by omega)
      omega
    · have same (j : ℕ) (hj : 2 ≤ j) (h : j ≤ t.succ+2) :
          T k 2 = 2 ↔ T k j = 2 := by
        induction j, hj using Nat.le_induction with
        | base => rfl
        | succ j hj ih =>
          rw [ih (by omega)]
          have a := cap j hj (by omega)
          have b := cap (j+1) (by omega) (by omega)
          have c := tail_even k j hk hj
          have d := tail_even k (j+1) hk (by omega)
          have e : T (k+1) j ≠ 2 := fun he => hnext ⟨j,hj,by omega,he⟩
          rw [T, Nat.dist] at e
          omega
      obtain ⟨i,hi,hj,h⟩ := hit
      apply apex _ _ hk
      intro j hj' hj''
      exact ((same j hj' hj'').mp ((same i hi hj).mpr h)).le

lemma second (a : H1) (b : H2) (q : ℕ) (hq : 2 ≤ q) : T q 2 ≤ 2 := by
  have hl : 2 ≤ Nat.log 2 (q+2) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : q+2 ≠ 0)).mpr (by norm_num; omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  have he : Nat.log 2 (q+2) = r+2 := by omega
  have hlo := Nat.pow_log_le_self 2 (by omega : q+2 ≠ 0)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q+2)
  rw [he, pow_succ] at hlo
  rw [he, pow_succ, pow_succ 2 (r+1)] at hhi
  let k : ℕ := 2^(r+1)
  have hk : 2 ≤ k := by
    change 2^1 ≤ (2:ℕ)^(r+1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have lo : k*2 ≤ q+2 := hlo
  have hi : q+2 < k*2*2 := hhi
  let t := q-k
  have eq : q = k+t := by dsimp [t]; omega
  have cap (j : ℕ) (hj : 2 ≤ j) (h : j ≤ t+2) : T k j ≤ min k 4 :=
    a r j hj (show j < 3*k by omega)
  rw [eq]
  cases r with
  | zero =>
    have h : k = 2 := rfl
    exact apex _ _ (by omega) (fun j hj h' => (cap j hj h').trans (by omega))
  | succ r =>
    obtain ⟨j,hj,hjk,h⟩ := b r
    change j ≤ k at hjk
    have hh := dyadic (r+2) 0 j hj
    rw [zero_add] at hh
    have hn : T k j % 4 ≠ 0 := mt hh.mp h
    have heven := tail_even k j (by omega) hj
    have hu := cap j hj (by omega)
    exact mixed _ _ (by omega) (fun m h₁ h₂ => (cap m h₁ h₂).trans (min_le_right _ _))
      ⟨j,hj,by omega,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a135528_R1.H1 := by
  intro a b
  have one (n : ℕ) : T (n+1) 1 = 1 := by
    induction n with
    | zero => norm_num [T,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,Nat.dist]
    | succ n ih =>
      rw [T, ih]
      change Nat.dist (T (n+1) 2) 1 = 1
      have h : T (n+1) 2 ≤ 2 := by
        by_cases hn : n = 0
        · subst n
          norm_num [T,Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five,Nat.dist]
        · exact second a b _ (by omega)
      have hl := tail_even (n+1) 2 (by omega) (by decide)
      rcases (show T (n+1) 2 = 0 ∨ T (n+1) 2 = 2 by omega) with he|he <;> rw [he] <;> decide
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    cases n with
    | zero => norm_num [T,Nat.nth_prime_zero_eq_two,Nat.dist]
    | succ n =>
      rw [T, one, Nat.dist]
      omega

end OMA.R_oeis_a135528_R1_H1_R1
