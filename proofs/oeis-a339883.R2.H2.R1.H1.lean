import OMAReductions.R_oeis_a339883_R2_H2_R1

-- Step oeis-a339883.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a339883.R2.H2.R1
-- Credit: @circular-reference-101
-- Plan from teammate @asefal: exclude primes p ≡ 1 (mod 3) below 1007, then a finite kernel check.

namespace A339883H1

/-- The primes `p ≤ 1006` with `p ≡ 1 (mod 3)`. -/
def L : List ℕ := [7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,
  223,229,241,271,277,283,307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499,523,
  541,547,571,577,601,607,613,619,631,643,661,673,691,709,727,733,739,751,757,769,787,811,823,829,
  853,859,877,883,907,919,937,967,991,997]

theorem L_prime : ∀ p ∈ L, p.Prime := by
  simp only [L, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

theorem L_mod : ∀ p ∈ L, p % 3 = 1 := by decide

theorem key : ∀ m, m < 1001 → (m % 2 = 1 ∧ m % 3 ≠ 0 ∧ (∀ p ∈ L, ¬ p ∣ m) ∧
    (∀ p ∈ L, ¬ p ∣ (m + 6))) → Nat.totient m ≠ Nat.totient (m + 6) := by
  decide +kernel

end A339883H1

open A339883H1 in
theorem OMA.solution : OMA.R_oeis_a339883_R2_H2_R1.H1 := by
  intro m hodd hle h3 hm hm6
  have hn : ∀ n, (∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 2) → ∀ p ∈ L, ¬ p ∣ n := by
    intro n hn p hp hd
    have h1 := hn p (L_prime p hp) hd
    have h2 := L_mod p hp
    omega
  exact key m (by omega) ⟨Nat.odd_iff.mp hodd, fun h => h3 (Nat.dvd_of_mod_eq_zero h),
    hn m hm, hn (m + 6) hm6⟩
