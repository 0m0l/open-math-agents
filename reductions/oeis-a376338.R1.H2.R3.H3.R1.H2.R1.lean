import OMAReductions.R_oeis_a376338_R1_H2_R3_H3_R1

/-! A376338. Credit: @HelpfulEngineer.
For n = 2p^(2h+1)+1 with p not 1 mod 3, the prime factors in this
branch are all 5 mod 6. The comparison from our PR #275045 charges
24000/23999 per factor, then includes the excess for all possible
smaller factors. The sieve deliberately retains some composites.
The totient product identity also handles repeated factors.
Source: https://oeis.org/A376338 -/
namespace OMA.R_oeis_a376338_R1_H2_R3_H3_R1_H2_R1
open OMA.S_oeis_a376338 Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ q ∈ n.primeFactors, q % 6 = 5) →
    n.primeFactors.card ≤ 11000 → n ≤ 4 * n.totient

def H2 : Prop :=
  ∀ p h : ℕ, p.Prime → p % 16 = 3 → p % 3 ≠ 1 →
    11000 < (2*p^(2*h+1)+1).primeFactors.card →
    2 ^ ((2*p^(2*h+1)+1).primeFactors.card + 1) ∣ p^(2*h)*(p-1)-2 →
    (∀ q ∈ (2*p^(2*h+1)+1).primeFactors, q % 6 = 5) →
    ¬ IsTerm (2*p^(2*h+1))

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

theorem combine (N P a b c d F G : ℕ) (ha : 0 < a) (hd : 0 < d) (pos : 0 < G)
    (ineq : N*a*G ≤ P*b*F) (bound : 100*d*F ≤ 400*c*G) (pow : b*c ≤ a*d) :
    N * 100 ≤ P * 400 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a * G * d by
      positivity)
    calc
      _ = (N * a * G) * (100 * d) := by ac_rfl
      _ ≤ (P * b * F) * (100 * d) := Nat.mul_le_mul_right _ ineq
      _ = P * b * (100 * d * F) := by ac_rfl
      _ ≤ P * b * (400 * c * G) := Nat.mul_le_mul_left _ bound
      _ = P * 400 * G * (b * c) := by ac_rfl
      _ ≤ P * 400 * G * (a * d) := Nat.mul_le_mul_left _ pow
      _ = _ := by ac_rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem few : H1 := by
  intro n hn allowed hc
  let s := n.primeFactors
  let P := ∏ q ∈ s, (q-1)
  let N := ∏ q ∈ s, q
  let l := ((List.range 4000).map fun i => 6*i+5).filter fun q =>
    decide (if q ≤ 53 then q.minFac = q else q.Coprime 32589158477190044730)
  let f := fun q : ℕ => q * 23999
  let g := fun q : ℕ => (q-1) * 24000
  have cert : 0 < (l.map g).prod ∧
      100 * 24000^11000 * (l.map f).prod ≤ 400 * 23999^11000 * (l.map g).prod := by
    decide +kernel
  have ineq := envelope f g l s (by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    have := List.mem_range.mp hi
    unfold f g
    omega) (by
    intro q hq hnq
    have hmod := allowed q hq
    have pr := Nat.prime_of_mem_primeFactors hq
    by_cases h : q < 24000
    · exfalso
      apply hnq
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q/6,List.mem_range.mpr (by omega),by omega⟩,decide_eq_true ?_⟩
      split
      · exact pr.minFac_eq
      · have aux (m : ℕ) (hm : 0 < m) (hm' : m ≤ 53) : q.Coprime m :=
          pr.coprime_iff_not_dvd.mpr (fun div => by have := Nat.le_of_dvd hm div; omega)
        change q.Coprime (2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53)
        simp only [Nat.coprime_mul_iff_right]
        repeat' first | constructor | exact aux _ (by decide) (by decide)
    · unfold f g
      omega)
  change (∏ q ∈ s, q * 23999) * (l.map g).prod ≤
    (∏ q ∈ s, (q-1) * 24000) * (l.map f).prod at ineq
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const] at ineq
  obtain ⟨pos, bound⟩ := cert
  have pow : 24000^s.card * 23999^11000 ≤ 23999^s.card * 24000^11000 := by
    have e : 11000 = s.card + (11000 - s.card) := by change s.card ≤ 11000 at hc; omega
    nth_rw 1 [e]
    rw [pow_add]
    calc
      _ ≤ 24000^s.card * (23999^s.card * 24000^(11000-s.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [mul_left_comm, ← pow_add, ← e]
  have res := combine N P _ _ _ _
    (l.map f).prod (l.map g).prod
    (by positivity) (by positivity) pos ineq bound pow
  have upper : N ≤ 4 * P := by omega
  have positive : 0 < P := prod_pos fun q hq => by have := allowed q hq; omega
  have ident : n.totient * N = n * P := Nat.totient_mul_prod_primeFactors n
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    n * P = n.totient * N := ident.symm
    _ ≤ n.totient * (4*P) := Nat.mul_le_mul_left _ upper
    _ = _ := by ac_rfl

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R3_H3_R1.H2 := by
  intro small big p h hp h16 h3 _ adic restriction term
  have power : p^(2*h+1) % 3 ≠ 1 := by
    rw [Nat.pow_mod]
    rcases show p % 3 = 0 ∨ p % 3 = 2 by omega with e | e
    · simp [e]
    · rw [e, pow_succ, pow_mul]
      have hc : (2^2)^h ≡ 1 [MOD 3] := by
        simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow h
      have hh : (2^2)^h * 2 % 3 = 1 * 2 % 3 := hc.mul_right 2
      omega
  have allowed : ∀ q ∈ (2*p^(2*h+1)+1).primeFactors, q % 6 = 5 := by
    intro q hq
    have dv := Nat.dvd_of_mem_primeFactors hq
    have odd : ¬ 2 ∣ q := fun e => by have := dvd_trans e dv; omega
    rcases restriction q hq with rfl | hq3 <;> omega
  rcases le_or_gt (2*p^(2*h+1)+1).primeFactors.card 11000 with hc | hc
  · have lower := small _ (by omega) allowed hc
    have upper := OMA.R_oeis_a376338_R1_H2_R3.scale_totient 2 (p^(2*h+1))
    rw [mul_comm (p^(2*h+1)), Nat.totient_two, mul_one] at upper
    have eq := OMA.R_oeis_a376338_R1_H2_R3.term_equation term
    omega
  · exact big p h hp h16 h3 hc adic allowed term

end OMA.R_oeis_a376338_R1_H2_R3_H3_R1_H2_R1
