import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4
import Mathlib

/-!
# The 3^11 branch of Erdős 1052

Pass to the exact product equation on the simple odd primes P. First
eliminate the ninth Fermat layer by forcing two distinct suppliers of 7.
For all remaining exponents trace the unique supplier p of 5 backwards.
It is supplied either by the binary component or by a larger prime q.
The two cases are disjoint by the square obstruction in the balance equation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one not_dvd_fourth_5 prime_dvd_prime_pow two_mul_le zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

set_option maxHeartbeats 800000 in
private lemma fermatFactor : Nat.Prime 2424833 := by
  refine lucas_primality 2424833 (3 : ZMod 2424833) ?_ (fun q hq hd => ?_)
  · rw [show 2424833 - 1 = 2424832 by norm_num]
    reduce_mod_char
  · rw [show 2424833 - 1 = 2 ^ 16 * 37 by norm_num] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      subst q
      rw [show (2424833 - 1) / 2 = 1212416 by norm_num]
      have r : (3 : ZMod 2424833) ^ 1212416 = ((2424832 : ℕ) : ZMod 2424833) := by
        push_cast
        reduce_mod_char
      rw [r]
      exact zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)).mp h
      subst q
      rw [show (2424833 - 1) / 37 = 65536 by norm_num]
      have r : (3 : ZMod 2424833) ^ 65536 = ((2139377 : ℕ) : ZMod 2424833) := by
        push_cast
        reduce_mod_char
      rw [r]
      exact zmod_ne_one (by norm_num)

private lemma excludeNinth {a : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (bal : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (h : a % 1024 = 512) : False := by
  obtain ⟨step, seed, unique, _, _, _, fixed, _⟩ :=
    facts hp (prime_dvd_prime_pow (z := 3) (e := 11) Nat.prime_three) bal
  have h661 := fixed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := step 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := step 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have f : 2 ^ 512 + 1 ∣ 2 ^ a + 1 :=
    two_pow_add_one_dvd_of_odd_mul (d := 512) h
  have df : 2424833 ∣ 2 ^ 512 + 1 := by decide +kernel
  have hf := seed 2424833 fermatFactor (by decide) (by decide) (df.trans f)
  have h1259 := step 1259 (by norm_num) (by decide) (by decide) 2424833 hf (by decide)
  exact (by decide : (83 : ℕ) ≠ 1259)
    (unique 7 (by norm_num) (by decide) (by decide) 83 h83 1259 h1259 (by decide) (by decide))

private lemma nextLayer {a : ℕ} (h : a % 512 = 0) (ex : a % 1024 = 512 → False) :
    1024 ∣ a := by
  have hn : a % 1024 ≠ 512 := ex
  omega

private lemma supplier {a c : ℕ} {P : Finset ℕ}
    (bal : (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hc : c.Prime) (hm : c ∈ P) (hx : ¬ c ∣ 1 + 3 ^ 11) :
    c ∣ 2 ^ a + 1 ∨ ∃ p ∈ P, c ∣ p + 1 := by
  have d : c ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem (fun p => p) hm
  have e : c ∣ 2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p := d.mul_left _
  rw [← bal] at e
  rcases hc.dvd_mul.mp e with l | r
  · exact Or.inl ((hc.dvd_mul.mp l).resolve_right hx)
  · exact Or.inr ((Prime.dvd_finsetProd_iff hc.prime _).mp r)

private lemma fixedCannotSupply {p : ℕ} (hp : p.Prime) (h5 : 5 ∣ p + 1) :
    ¬ p ∣ 1 + 3 ^ 11 := by
  intro h
  rw [show 1 + 3 ^ 11 = 2 ^ 2 * 67 * 661 by norm_num] at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      subst p
      exact (by decide : ¬ 5 ∣ (2 : ℕ) + 1) h5
    · have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 67)).mp h
      subst p
      exact (by decide : ¬ 5 ∣ (67 : ℕ) + 1) h5
  · have e := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 661)).mp h
    subst p
    exact (by decide : ¬ 5 ∣ (661 : ℕ) + 1) h5

private lemma simpleFactors {n : ℕ} (hn : n ≠ 0)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
  intro p hp h2 h3
  have prime := Nat.prime_of_mem_primeFactors hp
  have lo := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hi : ¬ 2 ≤ n.factorization p := fun h =>
    h3 ((hs p).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

/-- A prime divisor of the binary component supplies the factor 5 directly. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 1000 ^ 6 < a → 1024 ∣ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 5 ∈ P →
    (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p →
    ∀ p ∈ P, 5 ∣ p + 1 → p ∣ 2 ^ a + 1 → a ≤ A

/-- A larger simple prime supplies the unique prime feeding 5. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 1000 ^ 6 < a → 1024 ∣ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 5 ∈ P →
    (2 ^ a + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 11 * ∏ p ∈ P, p →
    ∀ p ∈ P, 5 ∣ p + 1 → ¬ p ∣ 2 ^ a + 1 →
    ∀ q ∈ P, 2 * p ≤ q + 1 → p ∣ q + 1 → a ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4.H1 := by
  rintro ⟨A, direct⟩ ⟨B, indirect⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs he _ _ _ h5 large _ _ residue
  have d3 : 3 ∣ n := (Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr
    (show 1 ≤ n.factorization 3 by rw [he]; decide)
  have mem3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, d3, hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hp, bal⟩ := kernel_balance_one hn mem3 (by decide) (simpleFactors hn.2.ne' hs)
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  have h3 : 3 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hm : 5 ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩⟩, by decide⟩
  have hd : 1024 ∣ padicValNat 2 n := nextLayer residue (excludeNinth hp bal)
  have no5 : ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨k, hk⟩ : 4 ∣ padicValNat 2 n := dvd_trans (by decide : 4 ∣ 1024) hd
    rw [hk, Nat.mul_comm 4 k, pow_mul]
    exact not_dvd_fourth_5 _
  obtain ⟨p, pm, fp⟩ := (supplier bal (by norm_num : Nat.Prime 5) hm (by decide)).resolve_left no5
  have pp := (hp p pm).1
  by_cases h : p ∣ 2 ^ padicValNat 2 n + 1
  · exact (direct _ P large hd hp h3 hm bal p pm fp h).trans (Nat.le_max_left _ _)
  · obtain ⟨q, qm, pq⟩ := (supplier bal pp pm (fixedCannotSupply pp fp)).resolve_left h
    have size := two_mul_le pp (hp p pm).2 (hp q qm).1 (hp q qm).2 pq
    exact (indirect _ P large hd hp h3 hm bal p pm fp h q qm size pq).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4_H1_R1
