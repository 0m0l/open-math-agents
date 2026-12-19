import OMAReductions.R_oeis_a376338_R1_H2_R3_H2_R1

/-! A376338, even exponents with p = 1 mod 3. Credit: @HelpfulEngineer.
The 8 and 3 conditions restrict prime factors to 3 and two classes mod 24.
The product comparison from our PR #275127 charges 96000/95999 per prime
then includes the excess for every eligible small prime. The sieve may
retain composites, which only weakens the estimate.
Source: https://oeis.org/A376338 -/
namespace OMA.R_oeis_a376338_R1_H2_R3_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ q ∈ n.primeFactors, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17) →
    n.primeFactors.card ≤ 50000 → n ≤ 4 * n.totient

def H2 : Prop :=
  ∀ p g : ℕ, p.Prime → p % 3 = 1 → 2 ^ 50002 ∣ p + 1 →
    let N := 2 * p ^ (2 * (g + 1)) + 1
    50000 < N.primeFactors.card → 2 ^ (N.primeFactors.card + 1) ∣ p + 1 →
    (∀ q ∈ N.primeFactors, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17) →
    2 ^ N.primeFactors.card ∣ N.totient → N.totient % 3 = 2 →
    p ^ (2 * g + 1) * (p - 1) ≠ 2 * (N.totient + 1)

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
  let l := (3 :: (((List.range 4000).map fun i => 24*i+11) ++
      ((List.range 4000).map fun i => 24*i+17))).filter fun q =>
    decide (if q ≤ 53 then q.minFac = q else q.Coprime 32589158477190044730)
  let f := fun q : ℕ => q * 95999
  let g := fun q : ℕ => (q-1) * 96000
  have cert : 0 < (l.map g).prod ∧
      100 * 96000^50000 * (l.map f).prod ≤ 400 * 95999^50000 * (l.map g).prod := by
    decide +kernel
  have ineq := envelope f g l s (by
    intro q hq
    have mem := (List.mem_filter.mp hq).1
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at mem
    unfold f g
    rcases mem with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> omega) (by
    intro q hq hnq
    have hmod := allowed q hq
    have pr := Nat.prime_of_mem_primeFactors hq
    by_cases h : q < 96000
    · exfalso
      apply hnq
      refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
      · simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
        rcases hmod with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl ⟨q/24,by omega,by omega⟩)
        · exact Or.inr (Or.inr ⟨q/24,by omega,by omega⟩)
      split
      · exact pr.minFac_eq
      · have aux (m : ℕ) (hm : 0 < m) (hm' : m ≤ 53) : q.Coprime m :=
          pr.coprime_iff_not_dvd.mpr (fun div => by have := Nat.le_of_dvd hm div; omega)
        change q.Coprime (2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53)
        simp only [Nat.coprime_mul_iff_right]
        repeat' first | constructor | exact aux _ (by decide) (by decide)
    · unfold f g
      omega)
  change (∏ q ∈ s, q * 95999) * (l.map g).prod ≤
    (∏ q ∈ s, (q-1) * 96000) * (l.map f).prod at ineq
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const] at ineq
  obtain ⟨pos, bound⟩ := cert
  have pow : 96000^s.card * 95999^50000 ≤ 95999^s.card * 96000^50000 := by
    have e : 50000 = s.card + (50000 - s.card) := by change s.card ≤ 50000 at hc; omega
    nth_rw 1 [e]
    rw [pow_add]
    calc
      _ ≤ 96000^s.card * (95999^s.card * 96000^(50000-s.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [mul_left_comm, ← pow_add, ← e]
  have res := combine N P _ _ _ _
    (l.map f).prod (l.map g).prod
    (by positivity) (by positivity) pos ineq bound pow
  have upper : N ≤ 4 * P := by omega
  have positive : 0 < P := prod_pos fun q hq => by have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
  have ident : n.totient * N = n * P := Nat.totient_mul_prod_primeFactors n
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    n * P = n.totient * N := ident.symm
    _ ≤ n.totient * (4*P) := Nat.mul_le_mul_left _ upper
    _ = _ := by ac_rfl

theorem classes (q : ℕ) (pr : q.Prime) (h8 : q % 8 = 1 ∨ q % 8 = 3)
    (h3 : q % 3 ≠ 1) : q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17 := by
  by_cases hd : 3 ∣ q
  · rcases pr.eq_one_or_self_of_dvd 3 hd with e | e <;> omega
  have test : ∀ i : Fin 24, (i.val % 8 = 1 ∨ i.val % 8 = 3) →
      i.val % 3 = 2 → i.val = 11 ∨ i.val = 17 := by decide
  right
  apply test ⟨q%24, Nat.mod_lt _ (by decide)⟩
  · change q%24%8 = 1 ∨ q%24%8 = 3
    rw [Nat.mod_mod_of_dvd q (by decide : 8 ∣ 24)]
    exact h8
  · change q%24%3 = 2
    rw [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 24)]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R3_H2_R1.H1 := by
  intro small big p g hp h3 _ N _ hd h8 hr hφ hmod he
  have allowed : ∀ q ∈ N.primeFactors, q = 3 ∨ q % 24 = 11 ∨ q % 24 = 17 :=
    fun q hq => classes q (Nat.prime_of_mem_primeFactors hq) (h8 q hq) (hr q hq)
  rcases le_or_gt N.primeFactors.card 50000 with hc | hc
  · have low := small N (by unfold N; omega) allowed hc
    have high : p ^ (2*g+1) * (p-1) ≤ p ^ (2*(g+1)) := by
      rw [show 2*(g+1) = 2*g+1+1 by omega, pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.sub_le p 1)
    unfold N at low he
    omega
  · have large : 2^50002 ∣ p+1 :=
      dvd_trans (pow_dvd_pow 2 (show 50002 ≤ N.primeFactors.card + 1 by omega)) hd
    exact big p g hp h3 large hc hd allowed hφ hmod he

end OMA.R_oeis_a376338_R1_H2_R3_H2_R1_H1_R1
