import OMAReductions.R_oeis_a064915_R1

-- Reduction oeis-a064915.R1.H2.R1 of step oeis-a064915.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a064915_R1_H2_R1

open OMA.S_oeis_a064915 (leastNonDivisorPrime)

def H1 : Prop :=
  ∀ m : ℕ, 630 < m → (¬ 3 ∣ m) →
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop :=
  ∀ m : ℕ, 210 < m → (¬ 5 ∣ m) →
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H3 : Prop :=
  ∀ m : ℕ, 42 < m → (¬ 7 ∣ m) →
    ∃ q : ℕ, q.Prime ∧ (30 * m - q * 49).Prime

def H4 : Prop :=
  ∀ r m : ℕ, r.Prime → 11 ≤ r → 0 < m → (r = 11 → 6 < m) → (¬ r ∣ m) →
    ∃ q : ℕ, q.Prime ∧ (primorial (r - 1) * m - q * r ^ 2).Prime

private theorem small_prime_cases {r : ℕ} (hp : r.Prime) (hlo : 2 < r) (hhi : r < 11) :
    r = 3 ∨ r = 5 ∨ r = 7 := by
  interval_cases r <;> norm_num at *

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a064915_R1.H2 := by
  intro h1 h2 h3 h4 n hn he
  let S : Set ℕ := {p | p.Prime ∧ ¬ p ∣ n}
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes (n + 1)
  have hS : S.Nonempty := ⟨p, hp, fun hd => by
    have hle := Nat.le_of_dvd (show 0 < n by omega) hd
    omega⟩
  generalize hr_eq : leastNonDivisorPrime n = r
  have hr : r.Prime ∧ ¬ r ∣ n := by
    rw [← hr_eq]
    exact Nat.sInf_mem hS
  have hsmall (s : ℕ) (hs : s < r) (hsp : s.Prime) : s ∣ n := by
    by_contra hsn
    have hle := Nat.sInf_le (s := S) (m := s) ⟨hsp, hsn⟩
    change leastNonDivisorPrime n ≤ s at hle
    omega
  have hr2 : 2 < r := by
    refine lt_of_le_of_ne hr.1.two_le ?_
    intro h
    exact hr.2 (h ▸ Nat.dvd_of_mod_eq_zero he)
  have hprimorial : primorial (r - 1) ∣ n := by
    rw [primorial_eq_prod_primesLE]
    refine Finset.prod_primes_dvd n (fun s hs => (Nat.prime_of_mem_primesLE hs).prime) ?_
    intro s hs
    obtain ⟨hle, hsp⟩ := Nat.mem_primesLE.mp hs
    exact hsmall s (by omega) hsp
  obtain ⟨m, hm⟩ := hprimorial
  have hmgt : 1260 < primorial (r - 1) * m := by simpa only [← hm] using hn
  have hrm : ¬ r ∣ m := fun hd => hr.2 (hm ▸ dvd_mul_of_dvd_right hd _)
  have hex : ∃ q : ℕ, q.Prime ∧ (n - q * r ^ 2).Prime := by
    rw [hm]
    by_cases hr11 : 11 ≤ r
    · refine h4 r m hr.1 hr11 (Nat.pos_of_ne_zero ?_) ?_ hrm
      · intro hm0
        simp [hm0] at hmgt
      · intro h
        subst h
        rw [show primorial (11 - 1) = 210 by decide] at hmgt
        omega
    · rcases small_prime_cases hr.1 hr2 (by omega) with h | h | h
      · subst h
        rw [show primorial (3 - 1) = 2 by decide] at hmgt ⊢
        exact h1 m (by omega) hrm
      · subst h
        rw [show primorial (5 - 1) = 6 by decide] at hmgt ⊢
        exact h2 m (by omega) hrm
      · subst h
        rw [show primorial (7 - 1) = 30 by decide] at hmgt ⊢
        exact h3 m (by omega) hrm
  obtain ⟨q, hq, hdiff⟩ := hex
  have hpos := hdiff.pos
  exact ⟨n - q * r ^ 2, q, hdiff, hq, (Nat.sub_add_cancel (by omega)).symm⟩

end OMA.R_oeis_a064915_R1_H2_R1
