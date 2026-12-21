import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1

/-! A376337, higher prime powers. Credit: @HelpfulEngineer.
The product comparison is adapted from our PR #264616. PR #269113
motivates recording the resulting power of two explicitly.

Put n = 2 p^a + 1 and P = φ(n). The equation forces 4P < n and
4pP = n(p-1) + 3p + 1. No prime among 3, 7, 13 can divide both n
and P: for 7 and 13 this follows from the power cycles of 2 and 4.
Charge 3400/3399 per prime, then the excess for every eligible
small prime. In all eight cases 500 primes cannot reach n/P > 4.
Source: https://oeis.org/A376337 -/
namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 4 = 3 → 2 ≤ a → Squarefree (2*p^a+1) →
    (2*p^a+1).primeFactors.card ≤ 500 →
    p^(a-1)*(p-1)+2 ≠ 2 * ∏ q ∈ (2*p^a+1).primeFactors, (q-1)

def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 4 = 3 → 2 ≤ a → Squarefree (2*p^a+1) →
    500 < (2*p^a+1).primeFactors.card → 2^502 ∣ p^(a-1)*(p-1)+2 →
    p^(a-1)*(p-1)+2 ≠ 2 * ∏ q ∈ (2*p^a+1).primeFactors, (q-1)

theorem cycle (p r a d : ℕ) (hr : p % d = r) (hc : r^6 ≡ 1 [MOD d]) :
    p^a % d = r^(a%6) % d := by
  have h : p ≡ r [MOD d] := by
    show p % d = r % d
    rw [← hr, Nat.mod_mod]
  calc
    _ = r^a % d := h.pow a
    _ = _ := by
      conv_lhs => rw [← Nat.mod_add_div a 6, pow_add, pow_mul]
      simpa only [Nat.ModEq, one_pow, mul_one] using (hc.pow (a/6)).mul_left (r^(a%6))

theorem separated (p a P : ℕ)
    (eq : 4*p*P = (2*p^a+1)*(p-1) + (3*p+1)) (d : ℕ)
    (hd : d = 3 ∨ d = 7 ∨ d = 13) (hn : d ∣ 2*p^a+1) : ¬ d ∣ P := by
  intro hp
  have h := dvd_mul_of_dvd_right hp (4*p)
  rw [eq] at h
  have hlin := (Nat.dvd_add_right (dvd_mul_of_dvd_left hn (p-1))).mp h
  rcases hd with rfl | rfl | rfl
  · omega
  · have hr : p % 7 = 2 := by omega
    have hpow := cycle p 2 a 7 hr (by decide)
    have check : ∀ i : Fin 6, 2^i.val % 7 ≠ 3 := by decide
    exact check ⟨a%6, Nat.mod_lt _ (by decide)⟩ (show 2^(a%6) % 7 = 3 by omega)
  · have hr : p % 13 = 4 := by omega
    have hpow := cycle p 4 a 13 hr (by decide)
    have check : ∀ i : Fin 6, 4^i.val % 13 ≠ 6 := by decide
    exact check ⟨a%6, Nat.mod_lt _ (by decide)⟩ (show 4^(a%6) % 13 = 6 by omega)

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
  intro p a hp h4 ha hsf hc he
  let n := 2*p^a+1
  let s := n.primeFactors
  let P := ∏ q ∈ s, (q-1)
  change p^(a-1)*(p-1)+2 = 2*P at he
  have hp3 : 3 ≤ p := by omega
  have mul : p^(a-1)*p = p^a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have sub : p^(a-1)*(p-1) = p^a - p^(a-1) := by rw [Nat.mul_sub, mul, mul_one]
  have low : p ≤ p^(a-1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ a-1)
  have mono := Nat.pow_le_pow_right (by omega : 0 < p) (Nat.sub_le a 1)
  have large : 4*P < n := by unfold n; omega
  have eq : 4*p*P = (2*p^a+1)*(p-1) + (3*p+1) := by
    have h := congrArg (fun z : ℕ => z*p) he
    rw [add_mul, mul_right_comm (p^(a-1)) (p-1), mul] at h
    have hsub : p-1+1 = p := by omega
    nlinarith [congrArg (fun z : ℕ => z) hsub]
  let pool := fun (b c e : Bool) => (List.range 3400).filter fun q =>
    decide (3 ≤ q ∧ (if q ≤ 53 then q.minFac = q else q.Coprime 32589158477190044730) ∧
      (if b then q % 3 ≠ 1 else q ≠ 3) ∧ (if c then q % 7 ≠ 1 else q ≠ 7) ∧
      (if e then q % 13 ≠ 1 else q ≠ 13))
  let f := fun q : ℕ => q * 3399
  let g := fun q : ℕ => (q-1) * 3400
  have cert : ∀ b c e : Bool, let l := pool b c e
    0 < (l.map g).prod ∧
    100 * 3400^500 * (l.map f).prod ≤ 400 * 3399^500 * (l.map g).prod := by
    decide +kernel
  let l := pool (decide (3 ∣ n)) (decide (7 ∣ n)) (decide (13 ∣ n))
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
    by_cases h : q < 3400
    · exfalso
      apply hnq
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr h, decide_eq_true ?_⟩
      have fac : q-1 ∣ P := dvd_prod_of_mem (fun x : ℕ => x-1) hq
      have ok (d : ℕ) (hd : d = 3 ∨ d = 7 ∨ d = 13) :
          if decide (d ∣ n) then q % d ≠ 1 else q ≠ d := by
        by_cases hh : d ∣ n
        · simp only [hh, decide_true, if_true]
          intro hmod
          apply separated p a P eq d hd hh
          apply dvd_trans _ fac
          rcases hd with rfl | rfl | rfl <;> omega
        · simp only [hh, decide_false, Bool.false_eq_true, if_false]
          exact fun e => hh (e ▸ dv)
      refine ⟨hq3,?_,ok 3 (by simp),ok 7 (by simp),ok 13 (by simp)⟩
      · split
        · exact pr.minFac_eq
        · have aux (m : ℕ) (hm : 0 < m) (hm' : m ≤ 53) : q.Coprime m :=
            pr.coprime_iff_not_dvd.mpr (fun div => by have := Nat.le_of_dvd hm div; omega)
          change q.Coprime (2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53)
          simp only [Nat.coprime_mul_iff_right]
          repeat' first | constructor | exact aux _ (by decide) (by decide)
    · unfold f g
      omega)
  change (∏ q ∈ s, q * 3399) * (l.map g).prod ≤
    (∏ q ∈ s, (q-1) * 3400) * (l.map f).prod at ineq
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
      Nat.prod_primeFactors_of_squarefree hsf] at ineq
  obtain ⟨pos, bound⟩ := cert (decide (3 ∣ n)) (decide (7 ∣ n)) (decide (13 ∣ n))
  have pow : 3400^s.card * 3399^500 ≤ 3399^s.card * 3400^500 := by
    have e : 500 = s.card + (500 - s.card) := by change s.card ≤ 500 at hc; omega
    nth_rw 1 [e]
    rw [pow_add]
    calc
      _ ≤ 3400^s.card * (3399^s.card * 3400^(500-s.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [mul_left_comm, ← pow_add, ← e]
  have res : n * 100 ≤ P * 400 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3399^s.card * (l.map g).prod * 3400^500 by
      change 0 < (l.map g).prod at pos
      positivity)
    calc
      _ = (n * 3399^s.card * (l.map g).prod) * (100 * 3400^500) := by ac_rfl
      _ ≤ (P * 3400^s.card * (l.map f).prod) * (100 * 3400^500) := Nat.mul_le_mul_right _ ineq
      _ = P * 3400^s.card * (100 * 3400^500 * (l.map f).prod) := by ac_rfl
      _ ≤ P * 3400^s.card * (400 * 3399^500 * (l.map g).prod) := Nat.mul_le_mul_left _ bound
      _ = P * 400 * (l.map g).prod * (3400^s.card * 3399^500) := by ac_rfl
      _ ≤ P * 400 * (l.map g).prod * (3399^s.card * 3400^500) := Nat.mul_le_mul_left _ pow
      _ = _ := by ac_rfl
  omega

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h₁ h₂ p a hp h4 ha hsf he
  rcases le_or_gt (2*p^a+1).primeFactors.card 500 with h | h
  · exact h₁ p a hp h4 ha hsf h he
  · apply h₂ p a hp h4 ha hsf h _ he
    rw [he, show (502 : ℕ) = 501+1 by decide, pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
    apply dvd_trans (pow_dvd_pow 2 (show 501 ≤ (2*p^a+1).primeFactors.card from h))
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro q hq
    have dv := (Nat.mem_primeFactors.mp hq).2.1
    have odd : ¬ 2 ∣ q := fun hq2 => by have := dvd_trans hq2 dv; omega
    omega

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H1_R1_H2_R2
