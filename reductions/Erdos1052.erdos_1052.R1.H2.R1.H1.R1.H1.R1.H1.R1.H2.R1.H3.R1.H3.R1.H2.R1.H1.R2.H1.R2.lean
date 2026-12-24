import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R2.H1
-- Credit: @JinhyeokYun
-- uses note #372557

/-!
The Fermat-index leaf t >= 512 with 5, 7, 11, 13 in Q, reduced to an interval
gap that mentions neither t nor the Fermat number.

The step supplies a prime r in Q with r | 2^(2^t)+1, 2^(t+2) | r-1 and r = 2 mod 3; in particular
r > 2^123. Delete it: Q' = Q minus r. From the balance
(2^a+1) * 256 * prod (q+1) = 2^(a+1) * 243 * prod q, a = 2^t, the file proves

* every prime factor of p+1 (p in Q') is 2, 3 or lies in Q' (it cannot be r, which already
  divides 2^a+1 and occurs only once on the right);
* no l in Q' has l^2 dividing prod_Q' (p+1), and 3^5 does not divide prod_Q' (p+1), because
  r+1 already takes one of the five threes;
* (256/243) * prod_Q' (1+1/p) = 2 * 2^a * r / ((2^a+1) * (r+1)), which is below 2 and at least
  2^121 / (2^120 + 1).

H1 and H2 say that no finite set of primes with these properties containing 5, 7, 11, 13 has
its normalised abundancy in [2^121/(2^120+1), 2); they are split by whether 17 is in the set. main deduces the step with B = 0: under its hypotheses no t >= 512 occurs.

The deletion idea is from note #372557 by @endrehj on a sibling step. The hypotheses are special
cases of the interval gap of reduction ...R3.H3.R1.H2.R1.H4.R3 (pull request 100341), for which
two independent exact searches (5380664 and 5090745 nodes) found no set at all; they are not
kernel-checked here.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R2

/-- Interval gap for closed sets with 5, 7, 11, 13 and 17. -/
def H1 : Prop :=
  ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (∀ p ∈ Q, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ Q) →
    (∀ l ∈ Q, ¬ l ^ 2 ∣ ∏ p ∈ Q, (p + 1)) →
    ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1) →
    5 ∈ Q → 7 ∈ Q → 11 ∈ Q → 13 ∈ Q → 17 ∈ Q →
    2 ^ 121 * 243 * (∏ p ∈ Q, p) ≤ (2 ^ 120 + 1) * 256 * (∏ p ∈ Q, (p + 1)) →
    256 * (∏ p ∈ Q, (p + 1)) < 486 * (∏ p ∈ Q, p) → False

/-- Interval gap for closed sets with 5, 7, 11, 13, without 17. -/
def H2 : Prop :=
  ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) →
    (∀ p ∈ Q, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ Q) →
    (∀ l ∈ Q, ¬ l ^ 2 ∣ ∏ p ∈ Q, (p + 1)) →
    ¬ 3 ^ 5 ∣ ∏ p ∈ Q, (p + 1) →
    5 ∈ Q → 7 ∈ Q → 11 ∈ Q → 13 ∈ Q → 17 ∉ Q →
    2 ^ 121 * 243 * (∏ p ∈ Q, p) ≤ (2 ^ 120 + 1) * 256 * (∏ p ∈ Q, (p + 1)) →
    256 * (∏ p ∈ Q, (p + 1)) < 486 * (∏ p ∈ Q, p) → False

lemma prime_dvd_prod_primes {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {l : ℕ} (hl : l.Prime)
    (h : l ∣ ∏ s ∈ S, s) : l ∈ S := by
  obtain ⟨s, hs, hls⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hl) _).mp h
  have e := (Nat.prime_dvd_prime_iff_eq hl (hS s hs)).mp hls
  rw [e]
  exact hs

lemma prime_dvd_rhs {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {l : ℕ} (hl : l.Prime) (a : ℕ)
    (h : l ∣ 2 ^ (a + 1) * 243 * ∏ s ∈ S, s) : l = 2 ∨ l = 3 ∨ l ∈ S := by
  rcases (Nat.Prime.dvd_mul hl).mp h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hl).mp h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h2))
    · refine Or.inr (Or.inl ?_)
      have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
      rw [h243] at h2
      exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow h2)
  · exact Or.inr (Or.inr (prime_dvd_prod_primes hS hl h1))

lemma ineq_aux (K X t : ℕ) (hX : 1 ≤ X) (htX : t ≤ X + 1) (ht : 8 * K ≤ t) :
    K * (X + 1) * (t + 1) ≤ (K + 1) * (X * t) := by
  have k1 : X * (8 * K) ≤ X * t := Nat.mul_le_mul_left X ht
  have k2 : K * (t + 1) ≤ K * (7 * X) := Nat.mul_le_mul_left K (by omega)
  nlinarith [k1, k2]

/-- The two-sided bound on the normalised abundancy of the set left after deleting t. -/
lemma bounds (a t N D : ℕ) (hN : 0 < N)
    (ht1 : 8 * 2 ^ 120 ≤ t) (ht2 : t ≤ 2 ^ a + 1)
    (E : (2 ^ a + 1) * 256 * ((t + 1) * N) = 2 ^ (a + 1) * 243 * (t * D)) :
    2 ^ 121 * 243 * D ≤ (2 ^ 120 + 1) * 256 * N ∧ 256 * N < 486 * D := by
  have hX : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h3 : (2 ^ a + 1) * (t + 1) * (256 * N) = 2 ^ a * t * (486 * D) := by
    calc (2 ^ a + 1) * (t + 1) * (256 * N) = (2 ^ a + 1) * 256 * ((t + 1) * N) := by ring
      _ = 2 ^ (a + 1) * 243 * (t * D) := E
      _ = 2 ^ a * t * (486 * D) := by rw [pow_succ]; ring
  constructor
  · by_contra hlow'
    have hlow := not_le.mp hlow'
    have key := ineq_aux (2 ^ 120) (2 ^ a) t hX ht2 ht1
    have m1 : (2 ^ 120 + 1) * 256 * N * ((2 ^ a + 1) * (t + 1)) <
        2 ^ 121 * 243 * D * ((2 ^ a + 1) * (t + 1)) :=
      mul_lt_mul_of_pos_right hlow (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    have m2 : (2 ^ 120 + 1) * 256 * N * ((2 ^ a + 1) * (t + 1)) =
        (2 ^ 120 + 1) * (2 ^ a * t * (486 * D)) := by
      rw [← h3]
      ring
    have m3 : 2 ^ 121 * 243 * D * ((2 ^ a + 1) * (t + 1)) =
        486 * D * (2 ^ 120 * (2 ^ a + 1) * (t + 1)) := by ring
    have m4 : 486 * D * (2 ^ 120 * (2 ^ a + 1) * (t + 1)) ≤
        486 * D * ((2 ^ 120 + 1) * (2 ^ a * t)) := Nat.mul_le_mul_left _ key
    have m5 : 486 * D * ((2 ^ 120 + 1) * (2 ^ a * t)) =
        (2 ^ 120 + 1) * (2 ^ a * t * (486 * D)) := by ring
    rw [m2, m3] at m1
    rw [m5] at m4
    exact absurd (lt_of_lt_of_le m1 m4) (lt_irrefl _)
  · by_contra hge'
    have hge := not_lt.mp hge'
    have h1 : 2 ^ a * t * (486 * D) ≤ 2 ^ a * t * (256 * N) := Nat.mul_le_mul_left _ hge
    have h0 : 2 ^ a * t < (2 ^ a + 1) * (t + 1) := by nlinarith [hX]
    have h2 : 2 ^ a * t * (256 * N) < (2 ^ a + 1) * (t + 1) * (256 * N) :=
      mul_lt_mul_of_pos_right h0 (Nat.mul_pos (by norm_num) hN)
    rw [h3] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

/-- The factor 3 of t+1 leaves at most four threes for the remaining set. -/
lemma three_bound (a t N D : ℕ) (h3t : 3 ∣ t + 1)
    (E : (2 ^ a + 1) * 256 * ((t + 1) * N) = 2 ^ (a + 1) * 243 * (t * D))
    (hcop : ¬ 3 ∣ 2 ^ (a + 1) * (t * D)) : ¬ 3 ^ 5 ∣ N := by
  intro h35
  apply hcop
  have h1 : 3 * 3 ^ 5 ∣ (t + 1) * N := Nat.mul_dvd_mul h3t h35
  have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (a + 1) * (t * D)) := by
    have e : 3 ^ 5 * (2 ^ (a + 1) * (t * D)) = (2 ^ a + 1) * 256 * ((t + 1) * N) := by
      rw [E]
      ring
    rw [e, mul_comm (3 ^ 5) 3]
    exact Dvd.dvd.mul_left h1 _
  exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3 ^ 5)).mp h2

/-- What the balance gives for the set left after deleting a large prime factor r of 2^a+1
that is 2 mod 3. -/
lemma core_root (a : ℕ) (P : Finset ℕ) (t : ℕ) (ht : t.Prime) (htd : t ∣ 2 ^ a + 1)
    (ht3 : t % 3 = 2) (ht3' : 3 < t) (ht1 : 8 * 2 ^ 120 ≤ t)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ))
    (E : (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 243 * (∏ p ∈ P, p)) :
    (∀ p ∈ P.erase t, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ)) ∧
    (∀ p ∈ P.erase t, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ P.erase t) ∧
    (∀ l ∈ P.erase t, ¬ l ^ 2 ∣ ∏ p ∈ P.erase t, (p + 1)) ∧
    ¬ 3 ^ 5 ∣ ∏ p ∈ P.erase t, (p + 1) ∧
    2 ^ 121 * 243 * (∏ p ∈ P.erase t, p) ≤ (2 ^ 120 + 1) * 256 * (∏ p ∈ P.erase t, (p + 1)) ∧
    256 * (∏ p ∈ P.erase t, (p + 1)) < 486 * (∏ p ∈ P.erase t, p) := by
  have hPprime : ∀ s ∈ P, s.Prime := fun s hs => (hP s hs).1
  have htP : t ∈ P := by
    have h1 : t ∣ 2 ^ (a + 1) * 243 * ∏ p ∈ P, p := by
      rw [← E]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right htd _) _
    rcases prime_dvd_rhs hPprime ht a h1 with h | h | h
    · omega
    · omega
    · exact h
  have hQprime : ∀ s ∈ P.erase t, s.Prime := fun s hs => hPprime s (Finset.mem_of_mem_erase hs)
  have hprodP : ∏ p ∈ P, p = t * ∏ p ∈ P.erase t, p :=
    (Finset.mul_prod_erase P (fun p => p) htP).symm
  have hprodP1 : ∏ p ∈ P, (p + 1) = (t + 1) * ∏ p ∈ P.erase t, (p + 1) :=
    (Finset.mul_prod_erase P (fun p => p + 1) htP).symm
  have E' : (2 ^ a + 1) * 256 * ((t + 1) * ∏ p ∈ P.erase t, (p + 1)) =
      2 ^ (a + 1) * 243 * (t * ∏ p ∈ P.erase t, p) := by
    rw [← hprodP, ← hprodP1]
    exact E
  have hNpos : 0 < ∏ p ∈ P.erase t, (p + 1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  -- membership
  have hQ1 : ∀ p ∈ P.erase t, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ) :=
    fun p hp => hP p (Finset.mem_of_mem_erase hp)
  -- closure
  have hQ2 : ∀ p ∈ P.erase t, ∀ l : ℕ, l.Prime → l ∣ p + 1 → l = 2 ∨ l = 3 ∨ l ∈ P.erase t := by
    intro p hp l hl hlp
    have hpP := Finset.mem_of_mem_erase hp
    have h1 : l ∣ 2 ^ (a + 1) * 243 * ∏ p ∈ P, p := by
      rw [← E]
      exact Dvd.dvd.mul_left (hlp.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hpP)) _
    rcases prime_dvd_rhs hPprime hl a h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Finset.mem_erase.mpr ⟨?_, h⟩))
      intro hlt
      rw [hlt] at hlp
      have h2 : t * t ∣ (2 ^ a + 1) * ∏ p ∈ P.erase t, (p + 1) :=
        Nat.mul_dvd_mul htd (hlp.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))
      have h3 : t * t ∣ t * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase t, p) := by
        have e : t * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase t, p) =
            (2 ^ a + 1) * (∏ p ∈ P.erase t, (p + 1)) * (256 * (t + 1)) := by
          calc t * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase t, p)
              = 2 ^ (a + 1) * 243 * (t * ∏ p ∈ P.erase t, p) := by ring
            _ = (2 ^ a + 1) * 256 * ((t + 1) * ∏ p ∈ P.erase t, (p + 1)) := E'.symm
            _ = (2 ^ a + 1) * (∏ p ∈ P.erase t, (p + 1)) * (256 * (t + 1)) := by ring
        rw [e]
        exact Dvd.dvd.mul_right h2 _
      have h4 : t ∣ 2 ^ (a + 1) * 243 * ∏ p ∈ P.erase t, p :=
        (Nat.mul_dvd_mul_iff_left ht.pos).mp h3
      rcases prime_dvd_rhs hQprime ht a h4 with h | h | h
      · omega
      · omega
      · exact (Finset.mem_erase.mp h).1 rfl
  -- no square of an element of Q divides the product of the p+1
  have hQ3 : ∀ l ∈ P.erase t, ¬ l ^ 2 ∣ ∏ p ∈ P.erase t, (p + 1) := by
    intro l hl hsq
    have hlP := Finset.mem_of_mem_erase hl
    have hlprime := hPprime l hlP
    have hl3 := (hP l hlP).2.1
    have h1 : l ^ 2 ∣ 2 ^ (a + 1) * 243 * ∏ p ∈ P, p := by
      rw [← E, hprodP1]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hsq _) _
    have hprodl : ∏ p ∈ P, p = l * ∏ p ∈ P.erase l, p :=
      (Finset.mul_prod_erase P (fun p => p) hlP).symm
    rw [hprodl] at h1
    have h2 : l * l ∣ l * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase l, p) := by
      have e : l * (2 ^ (a + 1) * 243 * ∏ p ∈ P.erase l, p) =
          2 ^ (a + 1) * 243 * (l * ∏ p ∈ P.erase l, p) := by ring
      rw [e, ← pow_two]
      exact h1
    have h3 := (Nat.mul_dvd_mul_iff_left hlprime.pos).mp h2
    rcases prime_dvd_rhs (S := P.erase l)
        (fun s hs => hPprime s (Finset.mem_of_mem_erase hs)) hlprime a h3 with h | h | h
    · omega
    · omega
    · exact (Finset.mem_erase.mp h).1 rfl
  -- at most four threes are left
  have hQ4 : ¬ 3 ^ 5 ∣ ∏ p ∈ P.erase t, (p + 1) := by
    refine three_bound a t _ _ (Nat.dvd_of_mod_eq_zero (by omega)) E' ?_
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
      · have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h
        omega
      · have hmem := prime_dvd_prod_primes hQprime Nat.prime_three h
        have h' := (hQ1 3 hmem).2.1
        omega
  have ht2 : t ≤ 2 ^ a + 1 := Nat.le_of_dvd (Nat.succ_pos _) htd
  obtain ⟨hlow, hupp⟩ := bounds a t _ _ hNpos ht1 ht2 E'
  exact ⟨hQ1, hQ2, hQ3, hQ4, hlow, hupp⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2.H1 := by
  intro g1 g2
  refine ⟨0, ?_⟩
  intro t Q ht512 hQ h23 h137 h547 E hrs hmem
  exfalso
  obtain ⟨r, hrQ, s, _, _, hrd, _, hr2, _, hr3⟩ := hrs
  have hP : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ) := by
    intro p hp
    have h := hQ p hp
    have h2 := h.1.two_le
    refine ⟨h.1, by omega, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact h23 hp
    · exact h137 hp
    · exact h547 hp
  have hrprime := (hQ r hrQ).1
  have hr3' : 3 < r := (hP r hrQ).2.1
  -- r is large: 2^(t+2) divides r - 1 and t >= 512
  have hpow : 8 * 2 ^ 120 ≤ 2 ^ (t + 2) := by
    have h8 : (8 : ℕ) * 2 ^ 120 = 2 ^ 123 := by norm_num
    rw [h8]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrbig : 8 * 2 ^ 120 ≤ r := by
    have h := Nat.le_of_dvd (by omega) hr2
    omega
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := core_root (2 ^ t) Q r hrprime hrd hr3 hr3' hrbig hP E
  have hsmall : ∀ x : ℕ, x ≤ 19 → x ∈ Q → x ∈ Q.erase r := by
    intro x hx hxQ
    refine Finset.mem_erase.mpr ⟨?_, hxQ⟩
    intro hxr
    have h20 : (20 : ℕ) ≤ 8 * 2 ^ 120 := by norm_num
    omega
  have m5 : 5 ∈ Q.erase r := hsmall 5 (by norm_num) (hmem 5 (by simp))
  have m7 : 7 ∈ Q.erase r := hsmall 7 (by norm_num) (hmem 7 (by simp))
  have m11 : 11 ∈ Q.erase r := hsmall 11 (by norm_num) (hmem 11 (by simp))
  have m13 : 13 ∈ Q.erase r := hsmall 13 (by norm_num) (hmem 13 (by simp))
  by_cases h17 : 17 ∈ Q.erase r
  · exact g1 (Q.erase r) c1 c2 c3 c4 m5 m7 m11 m13 h17 c5 c6
  · exact g2 (Q.erase r) c1 c2 c3 c4 m5 m7 m11 m13 h17 c5 c6

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H1_R2
