import OMAReductions.R_oeis_a268984_R1
import Mathlib

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A268984 and https://oeis.org/A268986
-- The final specialization uses P_spec and P_strictMono of the merged R1.
-- This proof concerns only H1. The separate density-one gap bound is open.

/-!
An elementary estimate for primes ending in one. For a finite set of such
primes up to N we bound the ninth power of their product by 33^N. No prime
number theorem or asymptotic estimate is needed.
-/

open Finset
namespace LastOne

def strip (m : ℕ) : ℕ := ∏ j ∈ range m, (10 * (j + 1) + 1)
def clearDen (m : ℕ) : ℕ := 2 ^ m * 5 ^ (m / 4)

/-- Away from two and five one can translate the progression to a
multiple of a block of consecutive integers, modulo each prime power. -/
lemma away {m q : ℕ} (hq : 1 < q) (hc : Nat.Coprime 10 q) (hd : q ∣ m.factorial) :
    q ∣ strip m := by
  obtain ⟨a, _, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hq
  have ha' : 10 * a ≡ 1 [MOD q] := by
    unfold Nat.ModEq
    rw [ha, Nat.mod_eq_of_lt hq]
  have h : 10 ^ m * (a + 1).ascFactorial m ≡ strip m [MOD q] := by
    rw [Nat.ascFactorial_eq_prod_range, strip]
    have he : 10 ^ m = ∏ _j ∈ range m, (10 : ℕ) := by simp
    rw [he, ← prod_mul_distrib]
    refine Nat.ModEq.prod (fun j _ => ?_)
    rw [show 10 * (a + 1 + j) = 10 * (j + 1) + 10 * a by ring]
    exact ha'.add_left _
  exact (h.dvd_iff (dvd_refl q)).mp
    (dvd_mul_of_dvd_right (hd.trans (Nat.factorial_dvd_ascFactorial _ _)) _)

lemma factorial_dvd (m : ℕ) : m.factorial ∣ clearDen m * strip m := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 ?_
  intro p k hp hpk
  have h := (hp.pow_dvd_iff_le_factorization m.factorial_ne_zero).mp hpk
  have h' := Nat.sub_one_mul_factorization_factorial (n := m) hp
  by_cases hd : p ∣ 10
  · apply dvd_mul_of_dvd_left
    have hc : p = 2 ∨ p = 5 := by
      change p ∣ 2 * 5 at hd
      simpa only [Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_five] using hp.dvd_mul.mp hd
    unfold clearDen
    rcases hc with rfl | rfl
    · apply dvd_mul_of_dvd_left
      exact pow_dvd_pow _ (by omega)
    · apply dvd_mul_of_dvd_right
      exact pow_dvd_pow _ (by omega)
  · rcases k with _ | k
    · simp
    apply dvd_mul_of_dvd_right
    apply away _ (((hp.coprime_iff_not_dvd.mpr hd).symm).pow_right _) hpk
    exact one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)

lemma clear_le (m : ℕ) : clearDen m ≤ 3 ^ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [clearDen, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  calc
    _ ≤ 2 ^ (m * 4) * 5 ^ m :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 80 ^ m := by rw [mul_comm m 4, pow_mul, ← mul_pow, show (2 : ℕ) ^ 4 * 5 = 80 by decide]
    _ ≤ 3 ^ (m * 4) := by
      rw [mul_comm m 4, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _

lemma strip_le (m : ℕ) : strip m ≤ 11 ^ m * m.factorial := by
  rw [strip, Nat.factorial_eq_prod_range_add_one]
  have he : 11 ^ m = ∏ _j ∈ range m, (11 : ℕ) := by simp
  rw [he, ← prod_mul_distrib]
  exact prod_le_prod' (fun _ _ => by omega)

/-- Factorial cancellation leaves at most 33 per term. -/
lemma large_primes {m : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p % 10 = 1 ∧ m < p ∧ p ≤ 10 * m + 1) :
    ∏ p ∈ s, p ≤ 33 ^ m := by
  have hco : Nat.Coprime (∏ p ∈ s, p) m.factorial := by
    refine Nat.Coprime.prod_left ?_
    intro p hp
    obtain ⟨h, _, hlt, _⟩ := hs p hp
    exact h.coprime_iff_not_dvd.mpr fun d => hlt.not_ge (h.dvd_factorial.mp d)
  have hd : (∏ p ∈ s, p) ∣ strip m := by
    apply Finset.prod_primes_dvd _ (fun i hi => (hs i hi).1.prime)
    intro p hp
    obtain ⟨h, hm, _, hu⟩ := hs p hp
    have htwo := h.two_le
    have hi : p / 10 - 1 ∈ range m := mem_range.mpr (by omega)
    have he : 10 * (p / 10 - 1 + 1) + 1 = p := by omega
    rw [← he]
    exact dvd_prod_of_mem (fun j => 10 * (j + 1) + 1) hi
  have hpos : 0 < clearDen m * strip m := by
    unfold clearDen strip
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun j _ => by omega)
  have hdiv := hco.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hd _) (factorial_dvd m)
  apply Nat.le_of_mul_le_mul_right _ m.factorial_pos
  calc
    _ ≤ clearDen m * strip m := Nat.le_of_dvd hpos hdiv
    _ ≤ 3 ^ m * (11 ^ m * m.factorial) := Nat.mul_le_mul (clear_le m) (strip_le m)
    _ = 33 ^ m * m.factorial := by rw [← mul_assoc, ← mul_pow, show (3 : ℕ) * 11 = 33 by decide]

/-- A Chebyshev bound on every finite subset of the progression. -/
theorem prod_bound (N : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p % 10 = 1 ∧ p ≤ N) :
    (∏ p ∈ s, p) ^ 9 ≤ 33 ^ N := by
  induction N using Nat.strong_induction_on generalizing s with
  | h N ih =>
    rcases eq_or_ne N 0 with rfl | hN
    · have he : s = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        exact (hs p hp).1.ne_zero (Nat.eq_zero_of_le_zero (hs p hp).2.2)
      simp [he]
    let m := N / 10
    have hm : m < N := Nat.div_lt_self (by omega) (by decide)
    have lo : (∏ p ∈ s with p ≤ m, p) ^ 9 ≤ 33 ^ m := by
      apply ih m hm
      intro p hp
      obtain ⟨hi,hl⟩ := mem_filter.mp hp
      exact ⟨(hs p hi).1, (hs p hi).2.1, hl⟩
    have hi : (∏ p ∈ s with ¬p ≤ m, p) ≤ 33 ^ m := by
      apply large_primes
      intro p hp
      obtain ⟨hi,hl⟩ := mem_filter.mp hp
      obtain ⟨hpr,hmod,hle⟩ := hs p hi
      exact ⟨hpr,hmod,by omega,by dsimp [m]; omega⟩
    rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ m), mul_pow]
    refine le_trans (Nat.mul_le_mul lo (Nat.pow_le_pow_left hi 9)) ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)

variable {P : ℕ → ℕ}

lemma term_lower (hs : StrictMono P) (hp : ∀ j, (P j).Prime ∧ P j % 10 = 1)
    (j : ℕ) : 10 * (j + 1) ≤ P j := by
  induction j with
  | zero =>
    have := (hp 0).1.two_le
    have := (hp 0).2
    omega
  | succ j ih =>
    have h : P j < P (j + 1) := hs (Nat.lt_succ_self j)
    have h₁ := (hp j).2
    have h₂ := (hp (j + 1)).2
    omega

lemma compare_products (hs : StrictMono P) (hp : ∀ j, (P j).Prime ∧ P j % 10 = 1)
    (k : ℕ) : (10 ^ (k + 1) * (k + 1).factorial) ^ 9 ≤ 33 ^ (P k) := by
  have h := prod_bound (P k) ((range (k + 1)).image P) (by
    intro p h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact ⟨(hp j).1, (hp j).2, hs.monotone (Nat.le_of_lt_succ (mem_range.mp hj))⟩)
  rw [prod_image hs.injective.injOn] at h
  refine le_trans (Nat.pow_le_pow_left ?_ 9) h
  rw [Nat.factorial_eq_prod_range_add_one]
  have he : 10 ^ (k + 1) = ∏ _j ∈ range (k + 1), (10 : ℕ) := by simp
  rw [he, ← prod_mul_distrib]
  exact prod_le_prod' (fun i _ => term_lower hs hp i)

/-- A single term of the exponential series suffices for the lower bound. -/
lemma factorial_lower (t : ℕ) :
    (Real.exp 1 * (t : ℝ)) ^ t ≤ 10 ^ t * (t.factorial : ℝ) := by
  have ht : 0 < (t.factorial : ℝ) := by exact_mod_cast t.factorial_pos
  have h := (div_le_iff₀ ht).mp (Real.pow_div_factorial_le_exp (t : ℝ) (by positivity) t)
  rw [show Real.exp (t : ℝ) = Real.exp 1 ^ t by
    simpa only [mul_one] using Real.exp_nat_mul 1 t] at h
  have he : Real.exp 1 * Real.exp 1 ≤ 10 := by
    have hp := Real.exp_pos 1
    nlinarith [Real.exp_one_lt_d9]
  rw [mul_pow]
  calc
    _ ≤ Real.exp 1 ^ t * (Real.exp 1 ^ t * (t.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (Real.exp 1 * Real.exp 1) ^ t * (t.factorial : ℝ) := by rw [← mul_assoc, mul_pow]
    _ ≤ 10 ^ t * (t.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he t) ht.le

lemma log_bound : 2 * Real.log 33 ≤ 7 := by
  have h : (33 : ℝ) ^ 2 ≤ Real.exp 7 := by
    have hd : Real.exp 7 = Real.exp 1 ^ 7 := by
      simp [← Real.exp_nat_mul]
    rw [hd]
    have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact le_trans (by norm_num : (33 : ℝ)^2 ≤ 2.718^7)
      (pow_le_pow_left₀ (by norm_num) he 7)
  have hl := (Real.log_le_iff_le_exp (show 0 < (33:ℝ)^2 by norm_num)).mpr h
  rw [Real.log_pow] at hl
  norm_num at hl
  exact hl

/-- A uniform bound valid even at the first index. -/
theorem explicit_lower (hs : StrictMono P) (hp : ∀ j, (P j).Prime ∧ P j % 10 = 1)
    (k : ℕ) :
    18 * ((k : ℝ) + 1) * (1 + Real.log ((k : ℝ) + 1)) ≤ 7 * (P k : ℝ) := by
  have upper : ((10 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) ^ 9 ≤ (33 : ℝ) ^ P k := by
    exact_mod_cast compare_products hs hp k
  have h := le_trans (pow_le_pow_left₀ (by positivity) (factorial_lower (k + 1)) 9) upper
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_exp] at hlog
  push_cast at hlog
  linarith only [hlog, mul_le_mul_of_nonneg_left log_bound (Nat.cast_nonneg (α := ℝ) (P k))]

theorem lower (hs : StrictMono P) (hp : ∀ j, (P j).Prime ∧ P j % 10 = 1)
    (k : ℕ) : (k : ℝ) * Real.log (k : ℝ) ≤ (P k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hl := Real.log_le_log hk' (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith)
  have hb := Real.log_nonneg (show 1 ≤ (k : ℝ) + 1 by linarith)
  have h := explicit_lower hs hp k
  nlinarith [mul_le_mul_of_nonneg_left hl hk'.le, mul_nonneg hk'.le hb, (Nat.cast_nonneg (α := ℝ) (P k))]

end LastOne

theorem OMA.solution : OMA.R_oeis_a268984_R1.H1 := by
  exact ⟨0, fun k _ => LastOne.lower OMA.R_oeis_a268984_R1.P_strictMono
    OMA.R_oeis_a268984_R1.P_spec k⟩
