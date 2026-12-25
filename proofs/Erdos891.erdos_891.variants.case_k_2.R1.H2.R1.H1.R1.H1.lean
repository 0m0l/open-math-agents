import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1
import Mathlib

/-! Erdős 891. Composite exponents on the two boundary families. -/
-- Credit: @pankajarm

open Finset Filter
open scoped ArithmeticFunction.omega

-- Credit: @bdharris26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190815
/- The growth and factor-count lemmas are from the parent reduction.
Its new-prime argument is extended to bases of either parity when
the difference is not divisible by four. This covers odd powers of 3. -/

namespace CompositeRay

private lemma growth {u d : ℕ} (hu : 2 ≤ u) (hd : 2 ≤ d) :
    d * (u - 1) < u ^ d - 1 := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [pow_two]
    have h := Nat.mul_le_mul_right u hu
    omega
  | succ d hd ih =>
    rw [pow_succ, Nat.succ_mul]
    have hpow : u ≤ u ^ d := Nat.le_self_pow (by omega) u
    have hh := Nat.mul_le_mul_left (u ^ d) hu
    omega

private lemma fresh {u d : ℕ} (hu : 2 ≤ u) (hd : 2 ≤ d) (h4 : ¬ 4 ∣ u ^ d - 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ u ^ d - 1 ∧ ¬ q ∣ u - 1 := by
  have hb : 0 < u - 1 := by omega
  have hg := growth hu hd
  by_contra! old
  have bound : u ^ d - 1 ∣ d * (u - 1) := by
    apply (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases dvd : p ∣ u ^ d - 1
      · have hbdiv := old p hp dvd
        by_cases h2 : p = 2
        · subst p
          have hlo := Nat.prime_two.factorization_pos_of_dvd
            (by positivity : d * (u - 1) ≠ 0) (dvd_mul_of_dvd_right hbdiv d)
          have hhi : ¬ 2 ≤ (u ^ d - 1).factorization 2 := fun h =>
            h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
          omega
        have hpu : ¬p ∣ u := by
          intro h
          have hh := Nat.dvd_sub h hbdiv
          have heq : u - (u - 1) = 1 := by omega
          exact hp.not_dvd_one (heq ▸ hh)
        have : Fact p.Prime := ⟨hp⟩
        have odd : Odd p := hp.odd_of_ne_two h2
        rw [Nat.factorization_mul (by omega : d ≠ 0) hb.ne', Finsupp.add_apply]
        simp only [Nat.factorization_def _ hp]
        have h := padicValNat.pow_sub_pow (x := u) (y := 1) odd (by omega) hbdiv hpu (by omega : d ≠ 0)
        rw [one_pow] at h
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd dvd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (not_lt_of_ge (Nat.le_of_dvd (by positivity) bound)) hg

private lemma countThree {m p q r : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (dp : p ∣ m) (dq : q ∣ m) (dr : r ∣ m) : 3 ≤ ω m := by
  have sub : ({p, q, r} : Finset ℕ) ⊆ m.primeFactors := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, dp, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, dq, hm⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr, dr, hm⟩
  have h := Finset.card_le_card sub
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset] at *
  simpa [hpq, hpr, hqr] using h

private lemma odd_power {a m d : ℕ} (h : a ^ 2 ≡ 1 [MOD m]) (hd : Odd d) :
    a ^ d ≡ a [MOD m] := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using (h.pow k).mul_right a

private lemma split_odd {n : ℕ} (h : 3 ≤ n) (ho : Odd n) (hp : ¬ n.Prime) :
    ∃ d e : ℕ, 2 ≤ d ∧ 2 ≤ e ∧ Odd d ∧ n = d * e := by
  obtain ⟨d, e, hd, he, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
  refine ⟨d, e, ?_, ?_, (Nat.odd_mul.mp ho).1, rfl⟩
  · by_contra! h
    interval_cases d <;> simp_all
  · by_contra! h
    interval_cases e <;> simp_all

/-- On the first ray the two new primes avoid 2 because 2 already divides 3−1. -/
private lemma ternary {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) (hp : ¬ n.Prime) :
    3 ≤ ω (2 * (3^n - 1)) := by
  obtain ⟨d,e,hd,he,od,rfl⟩ := split_odd hn ho hp
  have h4 {k : ℕ} (hk : Odd k) : ¬ 4 ∣ 3 ^ k - 1 := by
    have hm : 3 ^ k % 4 = 3 := odd_power (by decide : 3 ^ 2 ≡ 1 [MOD 4]) hk
    have hu := Nat.mod_add_div (3 ^ k) 4
    omega
  have hsize := Nat.le_self_pow (by omega : d ≠ 0) 3
  have hsize' := Nat.le_self_pow (by omega : d*e ≠ 0) 3
  obtain ⟨p, pf, pd, pn⟩ := fresh (by decide : 2 ≤ 3) hd (h4 od)
  obtain ⟨q, qf, qd, qn⟩ := fresh (by omega : 2 ≤ 3^d) he (by rw [← pow_mul]; exact h4 ho)
  rw [← pow_mul] at qd
  have sub := Nat.sub_one_dvd_pow_sub_one (3^d) e
  rw [← pow_mul] at sub
  have h2 : 2 ∣ 3^d - 1 := Nat.sub_one_dvd_pow_sub_one 3 d
  exact countThree (by omega) Nat.prime_two pf qf (fun h => pn (h ▸ (dvd_refl 2)))
    (fun h => qn (h ▸ h2)) (fun h => qn (h ▸ pd)) (dvd_mul_right _ _)
    (dvd_mul_of_dvd_right (pd.trans sub) _) (dvd_mul_of_dvd_right qd _)

/-- On the second ray the multiplier 3 cannot divide 2^n−1 at odd n. -/
private lemma binary {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) (hp : ¬ n.Prime) :
    3 ≤ ω (3 * (2^n - 1)) := by
  obtain ⟨d,e,hd,he,od,rfl⟩ := split_odd hn ho hp
  have h4 {k : ℕ} (hk : 2 ≤ k) : ¬ 4 ∣ 2 ^ k - 1 := by
    have hm : 4 ∣ 2^k := pow_dvd_pow 2 hk
    have hs := Nat.le_self_pow (by omega : k ≠ 0) 2
    omega
  have hsize := Nat.le_self_pow (by omega : d ≠ 0) 2
  have hsize' := Nat.le_self_pow (by omega : d*e ≠ 0) 2
  obtain ⟨p,pf,pd,_⟩ := fresh (by decide : 2 ≤ 2) hd (h4 hd)
  obtain ⟨q,qf,qd,qn⟩ := fresh hsize he (by rw [← pow_mul]; exact h4 (by omega))
  rw [← pow_mul] at qd
  have sub := Nat.sub_one_dvd_pow_sub_one (2^d) e
  rw [← pow_mul] at sub
  have hm : 2 ^ (d*e) % 3 = 2 := odd_power (by decide : 2 ^ 2 ≡ 1 [MOD 3]) ho
  have no : ¬ 3 ∣ 2 ^ (d*e) - 1 := by omega
  exact countThree (by omega) Nat.prime_three pf qf (fun h => no (h ▸ (pd.trans sub)))
    (fun h => no (h ▸ qd)) (fun h => qn (h ▸ pd)) (dvd_mul_right _ _)
    (dvd_mul_of_dvd_right (pd.trans sub) _) (dvd_mul_of_dvd_right qd _)

end CompositeRay

theorem composite_exponents : ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime →
    3 ≤ ω (2 * (3^n - 1)) ∧ 3 ≤ ω (3 * (2^n - 1)) := by
  intro n hn ho hp
  exact ⟨CompositeRay.ternary hn ho hp, CompositeRay.binary hn ho hp⟩

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H1_R1.H1 :=
  composite_exponents
