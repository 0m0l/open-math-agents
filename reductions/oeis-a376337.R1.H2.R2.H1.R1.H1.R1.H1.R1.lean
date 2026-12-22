import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1

/-! A376337, squarefree 2p+1. Credit: @HelpfulEngineer.
Write n = 2p+1. The putative equality gives n+1 = 4 ∏ (q-1).
For d = 3 and 5 dividing n, no prime factor q can be 1 modulo d.
In each of the four cases, charge each prime a factor 2100/2099,
then include the excess for every eligible prime below 2100.
This bounds n/φ(n) by 3.99 for at most 500 distinct factors.
Source: https://oeis.org/A376337 -/
namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → Squarefree (2 * p + 1) →
    (2*p+1).primeFactors.card ≤ 500 →
    p + 1 ≠ 2 * ∏ q ∈ (2*p+1).primeFactors, (q-1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → Squarefree (2 * p + 1) →
    500 < (2*p+1).primeFactors.card →
    p + 1 ≠ 2 * ∏ q ∈ (2*p+1).primeFactors, (q-1)

theorem envelope (f g : ℕ → ℕ) (l : List ℕ) (s : Finset ℕ)
    (hl : ∀ q ∈ l, g q ≤ f q)
    (hs : ∀ q ∈ s, q ∉ l → f q ≤ g q) :
    (∏ q ∈ s, f q) * (l.map g).prod ≤ (∏ q ∈ s, g q) * (l.map f).prod := by
  induction l generalizing s with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    exact prod_le_prod' fun q hq => hs q hq (by simp)
  | cons a l ih =>
    have ht : ∀ q ∈ l, g q ≤ f q := fun q h => hl q (by simp [h])
    simp only [List.map_cons, List.prod_cons]
    by_cases ha : a ∈ s
    · have h := ih (s.erase a) ht (by
        intro q hq hn
        obtain ⟨ne, mem⟩ := mem_erase.mp hq
        exact hs q mem (by simp [ne, hn]))
      rw [← mul_prod_erase s f ha, ← mul_prod_erase s g ha]
      calc
        _ = (f a * g a) * ((∏ q ∈ s.erase a, f q) * (l.map g).prod) := by ac_rfl
        _ ≤ (f a * g a) * ((∏ q ∈ s.erase a, g q) * (l.map f).prod) := Nat.mul_le_mul_left _ h
        _ = _ := by ac_rfl
    · have h := ih s ht (by
        intro q hq hn
        have ne : q ≠ a := by rintro rfl; contradiction
        exact hs q hq (by simp [ne, hn]))
      rw [mul_left_comm _ (g a), mul_left_comm _ (f a)]
      exact Nat.mul_le_mul (hl a (by simp)) h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem few : H1 := by
  intro p hp h4 hsf hc he
  let n := 2*p+1
  let s := n.primeFactors
  let P := ∏ q ∈ s, (q-1)
  change p+1 = 2*P at he
  have hn : n+1 = 4*P := by unfold n; omega
  have large : 400 ≤ n := by
    by_contra! h
    have chk : ∀ i : Fin 200, i.val.Prime → i.val % 4 = 3 →
        i.val+1 ≠ 2 * ∏ q ∈ (2*i.val+1).primeFactors, (q-1) := by decide +kernel
    exact chk ⟨p, by unfold n at h; omega⟩ hp h4 he
  let pool := fun (a b : Bool) => (List.range 2100).filter fun q =>
    decide (3 ≤ q ∧ (if q ≤ 43 then q.minFac = q else q.Coprime 13082761331670030) ∧ (if a then q % 3 ≠ 1 else q ≠ 3) ∧
      (if b then q % 5 ≠ 1 else q ≠ 5))
  let f := fun q : ℕ => q * 2099
  let g := fun q : ℕ => (q-1) * 2100
  have cert : ∀ a b : Bool, let l := pool a b
    0 < (l.map g).prod ∧
    100 * 2100^500 * (l.map f).prod ≤ 399 * 2099^500 * (l.map g).prod := by
    decide +kernel
  let l := pool (decide (3 ∣ n)) (decide (5 ∣ n))
  have ineq := envelope f g l s (by
    intro q hq
    obtain ⟨hr, ht⟩ := List.mem_filter.mp hq
    have hlt := List.mem_range.mp hr
    have hq3 := (of_decide_eq_true ht).1
    unfold f g
    omega) (by
    intro q hq hnq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have hq3 : 3 ≤ q := by
      have := pr.two_le
      by_contra! hh
      have : q = 2 := by omega
      rw [this] at dv
      unfold n at dv
      omega
    by_cases h : q < 2100
    · exfalso
      apply hnq
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr h, decide_eq_true ?_⟩
      have fac : q-1 ∣ P := dvd_prod_of_mem (fun x : ℕ => x-1) hq
      have dn : q-1 ∣ n+1 := hn.symm ▸ dvd_mul_of_dvd_right fac 4
      refine ⟨hq3,?_,?_,?_⟩
      · split
        · exact pr.minFac_eq
        · have aux (m : ℕ) (hm : 0 < m) (hm' : m ≤ 43) : q.Coprime m :=
            pr.coprime_iff_not_dvd.mpr (fun div => by have := Nat.le_of_dvd hm div; omega)
          change q.Coprime (2*3*5*7*11*13*17*19*23*29*31*37*41*43)
          simp only [Nat.coprime_mul_iff_right]
          repeat' first | constructor | exact aux _ (by decide) (by decide)
      · by_cases h3 : 3 ∣ n
        · simp only [h3, decide_true, if_true]
          intro hmod
          have := dvd_trans (by omega : 3 ∣ q-1) dn
          omega
        · simp only [h3, decide_false, Bool.false_eq_true, if_false]
          exact fun eq => h3 (eq ▸ dv)
      · by_cases h5 : 5 ∣ n
        · simp only [h5, decide_true, if_true]
          intro hmod
          have := dvd_trans (by omega : 5 ∣ q-1) dn
          omega
        · simp only [h5, decide_false, Bool.false_eq_true, if_false]
          exact fun eq => h5 (eq ▸ dv)
    · unfold f g
      omega)
  change (∏ q ∈ s, q * 2099) * (l.map g).prod ≤
    (∏ q ∈ s, (q-1) * 2100) * (l.map f).prod at ineq
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
      Nat.prod_primeFactors_of_squarefree hsf] at ineq
  obtain ⟨pos, bound⟩ := cert (decide (3 ∣ n)) (decide (5 ∣ n))
  have pow : 2100^s.card * 2099^500 ≤ 2099^s.card * 2100^500 := by
    have e : 500 = s.card + (500 - s.card) := by change s.card ≤ 500 at hc; omega
    nth_rw 1 [e]
    rw [pow_add]
    calc
      _ ≤ 2100^s.card * (2099^s.card * 2100^(500-s.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [mul_left_comm, ← pow_add, ← e]
  have res : n * 100 ≤ P * 399 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2099^s.card * (l.map g).prod * 2100^500 by
      change 0 < (l.map g).prod at pos
      positivity)
    calc
      _ = (n * 2099^s.card * (l.map g).prod) * (100 * 2100^500) := by ac_rfl
      _ ≤ (P * 2100^s.card * (l.map f).prod) * (100 * 2100^500) := Nat.mul_le_mul_right _ ineq
      _ = P * 2100^s.card * (100 * 2100^500 * (l.map f).prod) := by ac_rfl
      _ ≤ P * 2100^s.card * (399 * 2099^500 * (l.map g).prod) := Nat.mul_le_mul_left _ bound
      _ = P * 399 * (l.map g).prod * (2100^s.card * 2099^500) := by ac_rfl
      _ ≤ P * 399 * (l.map g).prod * (2099^s.card * 2100^500) := Nat.mul_le_mul_left _ pow
      _ = _ := by ac_rfl
  omega

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ p hp h4 hsf
  rcases le_or_gt (2*p+1).primeFactors.card 500 with h | h
  · exact h₁ p hp h4 hsf h
  · exact h₂ p hp h4 hsf h

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H1_R1
