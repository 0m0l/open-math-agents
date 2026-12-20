import OMAReductions.R_oeis_a276495_R1

-- Reduction oeis-a276495.R1.H3.R1 of step oeis-a276495.R1.H3
-- Credit: @NotAnonymous33
-- Parent reduction by @GunungApi.
namespace OMA.R_oeis_a276495_R1_H3_R1

open OMA.S_oeis_a276495 (IsDePolignac)

/-- The sharp finite sieve. A divisor equal to the shift itself is allowed.
At 12606053 no smaller uniform exponent budget works. -/
def H1 : Prop :=
  ∀ n : ℕ, 31951 ≤ n → n < 30666137 → IsDePolignac n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 983 ∧
      ∀ d : ℕ, 2 ≤ d → d ≤ 65535 → d ∣ n + 2^k → d = n + 2^k

/-- First survivor a semiprime. The lower endpoint occurs at n = 12460861,
where n + 2^32 = 65629 * 65633. -/
def H2 : Prop :=
  ∀ n : ℕ, 31951 ≤ n → n < 30666137 → IsDePolignac n →
    ∀ k : ℕ, 32 ≤ k → k ≤ 983 →
    (∀ i : ℕ, 1 ≤ i → i < k → ∃ d : ℕ, 2 ≤ d ∧ d ≤ 65535 ∧ d ∣ n + 2^i ∧ d ≠ n + 2^i) →
    ∀ a b : ℕ, 65537 ≤ a → a ≤ b → a.Prime → b.Prime → n + 2^k = a*b →
      ∃ j : ℕ, k < j ∧ (n + 2^j).Prime

/-- At least three prime factors, counted with multiplicity. The lower
endpoint occurs at n = 12749807, with factors 79229, 83939 and 84649. -/
def H3 : Prop :=
  ∀ n : ℕ, 31951 ≤ n → n < 30666137 → IsDePolignac n →
    ∀ k : ℕ, 49 ≤ k → k ≤ 983 →
    (∀ i : ℕ, 1 ≤ i → i < k → ∃ d : ℕ, 2 ≤ d ∧ d ≤ 65535 ∧ d ∣ n + 2^i ∧ d ≠ n + 2^i) →
    ∀ a b c : ℕ, 65537 ≤ a → a ≤ b → b ≤ c → a.Prime → b.Prime →
      (∀ p : ℕ, p.Prime → p ∣ c → b ≤ p) → n + 2^k = a*b*c →
      ∃ j : ℕ, k < j ∧ (n + 2^j).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a276495_R1.H3 := by
  classical
  intro sieve two many n lo hi hd
  let ok (k : ℕ) := 1 ≤ k ∧ ∀ d : ℕ, 2 ≤ d → d ≤ 65535 → d ∣ n + 2^k → d = n + 2^k
  obtain ⟨w,hw,bw,dw⟩ := sieve n lo hi hd
  have exists_ok : ∃ k, ok k := ⟨w,hw,dw⟩
  let k := Nat.find exists_ok
  have hk : k ≤ 983 := (Nat.find_min' exists_ok (show ok w from ⟨hw,dw⟩)).trans bw
  obtain ⟨pk,safe⟩ : ok k := Nat.find_spec exists_ok
  have prev : ∀ i : ℕ, 1 ≤ i → i < k →
      ∃ d : ℕ, 2 ≤ d ∧ d ≤ 65535 ∧ d ∣ n + 2^i ∧ d ≠ n + 2^i := by
    intro i pi ik
    by_contra! h
    exact Nat.find_min exists_ok ik ⟨pi,h⟩
  let m := n+2^k
  by_cases prime : m.Prime
  · exact ⟨k,pk,prime⟩
  have m2 : 2 ≤ m := (show 2 ≤ n by omega).trans (Nat.le_add_right _ _)
  let a := m.minFac
  let q := m/a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have da : a ∣ m := Nat.minFac_dvd _
  have eq : m = a*q := (Nat.mul_div_cancel' da).symm
  have aq : a ≤ q := Nat.minFac_le_div (by omega) prime
  have al : 65537 ≤ a := by
    have gt : 65535 < a := lt_of_not_ge fun t =>
      ((Nat.not_prime_iff_minFac_lt m2).mp prime).ne (safe a ha.two_le t da)
    have : a ≠ 65536 := by
      intro e
      have p : Nat.Prime 65536 := e ▸ ha
      have := (Nat.dvd_prime_two_le p (show 2 ≤ 2 by decide)).mp (by decide)
      omega
    omega
  suffices later : ∃ j : ℕ, k < j ∧ (n+2^j).Prime by
    obtain ⟨j,hj,hp⟩ := later
    exact ⟨j,by omega,hp⟩
  by_cases hq : q.Prime
  · have lk : 32 ≤ k := by
      by_contra! h
      have x := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show k ≤ 31 by omega)
      have y := Nat.mul_le_mul al (al.trans aq)
      unfold m at eq
      omega
    exact two n lo hi hd k lk hk prev a q al aq ha hq eq
  let b := q.minFac
  let c := q/b
  have hb : b.Prime := Nat.minFac_prime (by omega)
  have db : b ∣ q := Nat.minFac_dvd _
  have eq' : q = b*c := (Nat.mul_div_cancel' db).symm
  have bc : b ≤ c := Nat.minFac_le_div (by omega) hq
  have ab : a ≤ b := Nat.minFac_le_of_dvd hb.two_le (db.trans ⟨a,eq.trans (Nat.mul_comm _ _)⟩)
  have split : n+2^k = a*b*c := by rw [Nat.mul_assoc, ← eq']; exact eq
  have lk : 49 ≤ k := by
    by_contra! h
    have x := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show k ≤ 48 by omega)
    have y := Nat.mul_le_mul (Nat.mul_le_mul al (al.trans ab)) ((al.trans ab).trans bc)
    omega
  refine many n lo hi hd k lk hk prev a b c al ab bc ha hb ?_ split
  intro p hp dv
  exact Nat.minFac_le_of_dvd hp.two_le (dv.trans ⟨b,eq'.trans (Nat.mul_comm _ _)⟩)

end OMA.R_oeis_a276495_R1_H3_R1
