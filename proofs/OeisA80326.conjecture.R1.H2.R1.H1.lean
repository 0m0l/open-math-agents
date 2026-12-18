import OMAReductions.R_OeisA80326_conjecture_R1_H2_R1

/-!
Step H1 of OeisA80326.conjecture.R1.H2.R1: the witness n = 5306 lies in (5000, 5500], and
every prime p <= min (5306 / 6) (5306 / (log_16 5306 + 1)) = 884 divides
a 5306, the reduced denominator of the sum of k ^ mu(k) for 1 <= k <= 5306.

Method. mu2 evaluates the Moebius function by stripping the primes below 73 (a square factor
gives 0, each simple prime factor flips the sign, the leftover cofactor is 1 or a prime because
5306 < 73 ^ 2); mu2_eq proves it agrees with ArithmeticFunction.moebius for every k < 73 ^ 2.
The partial sum is rewritten as a Nat-recursive rational sum sumTo, and one decide +kernel
evaluates sumTo 5306 (a denominator of 2260 digits) and checks divisibility by every prime
up to 884. As a sanity check, the same test is false at n = 1500.
-/

namespace OMAa80326H1

open OeisA80326 ArithmeticFunction

def P72 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

/-- Moebius function of `r` computed by stripping the primes of the list `L`. -/
def mu2 : List ℕ → ℕ → ℤ
  | [], r => if r = 1 then 1 else -1
  | p :: ps, r => if r % (p * p) = 0 then 0 else if r % p = 0 then - mu2 ps (r / p) else mu2 ps r

theorem mu2_eq (L : List ℕ) (hL : ∀ p ∈ L, p.Prime) : ∀ r : ℕ, 0 < r → r < 73 * 73 →
    (∀ q : ℕ, q.Prime → q ∣ r → q ≤ 72 → q ∈ L) → mu2 L r = moebius r := by
  induction L with
  | nil =>
    intro r hr hlt hq
    simp only [mu2]
    split_ifs with h1
    · subst h1; simp
    · have hprime : r.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime h1
        have hsq := Nat.minFac_sq_le_self hr hnp
        have hle : r.minFac ≤ 72 := by nlinarith
        exact absurd (hq _ hmf (Nat.minFac_dvd r) hle) (by simp)
      rw [moebius_apply_prime hprime]
  | cons p ps ih =>
    intro r hr hlt hq
    have hp : p.Prime := hL p (by simp)
    have hps : ∀ p ∈ ps, p.Prime := fun q hq => hL q (by simp [hq])
    simp only [mu2]
    split_ifs with h1 h2
    · have hns : ¬ Squarefree r := fun hs => by
        have := hs p (Nat.dvd_of_mod_eq_zero h1)
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)
      rw [moebius_eq_zero_of_not_squarefree hns]
    · obtain ⟨m, rfl⟩ : p ∣ r := Nat.dvd_of_mod_eq_zero h2
      have hpm : ¬ p ∣ m := by
        rintro ⟨t, rfl⟩
        apply h1
        rw [← Nat.mul_assoc]
        exact Nat.mul_mod_right _ _
      have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
      have hm : 0 < m := Nat.pos_of_mul_pos_left hr
      rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp,
        Nat.mul_div_cancel_left m hp.pos]
      rw [ih hps m hm (lt_of_le_of_lt (Nat.le_mul_of_pos_left m hp.pos) hlt)]
      · ring
      · intro q hqp hqd hq72
        have hmem := hq q hqp (Dvd.dvd.mul_left hqd p) hq72
        rcases List.mem_cons.1 hmem with rfl | h
        · exact absurd hqd hpm
        · exact h
    · exact ih hps r hr hlt (fun q hqp hqd hq72 => by
        have hmem := hq q hqp hqd hq72
        rcases List.mem_cons.1 hmem with rfl | h
        · exact absurd (Nat.mod_eq_zero_of_dvd hqd) h2
        · exact h)

theorem P72_prime : ∀ p ∈ P72, p.Prime := by
  intro p hp
  simp only [P72, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem P72_complete : ∀ q : ℕ, q.Prime → q ≤ 72 → q ∈ P72 := by
  intro q hq hle
  interval_cases q <;> first | (simp [P72]; done) | (norm_num at hq)

theorem mu_eq (k : ℕ) (h0 : 0 < k) (hk : k < 5329) : moebius k = mu2 P72 k :=
  (mu2_eq P72 P72_prime k h0 hk (fun q hq _ hle => P72_complete q hq hle)).symm

def term' (k : ℕ) : ℚ :=
  if mu2 P72 k = 1 then k else if mu2 P72 k = 0 then 1 else (1 : ℚ) / k

theorem term_eq (k : ℕ) (h0 : 0 < k) (hk : k < 5329) : term k = term' k := by
  simp only [term, term', mu_eq k h0 hk]

def sumTo : ℕ → ℚ
  | 0 => 0
  | n + 1 => sumTo n + term' (n + 1)

theorem sum_eq : ∀ n : ℕ, n < 5329 → ∑ k ∈ Finset.Icc 1 n, term k = sumTo n := by
  intro n
  induction n with
  | zero => intro _; simp [sumTo]
  | succ n ih =>
    intro hn
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), term_eq (n + 1) (by omega) hn]
    rfl

/-- Bool check: every prime `p ≤ 884` divides `D` (non-primes are skipped by trial division). -/
def chk (D : ℕ) : Bool :=
  (List.range 885).all (fun p => decide (p < 2) ||
    (List.range p).any (fun d => decide (2 ≤ d) && p % d == 0) || D % p == 0)

theorem chk_sound (D : ℕ) (h : chk D = true) (p : ℕ) (hp : p.Prime) (hle : p ≤ 884) : p ∣ D := by
  unfold chk at h
  rw [List.all_eq_true] at h
  have hx := h p (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at hx
  rcases hx with (h1 | ⟨d, hd, h2d, hmod⟩) | hmod
  · exact absurd hp.two_le (by omega)
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h3 | h3 <;> omega
  · exact Nat.dvd_of_mod_eq_zero hmod

-- The whole computation: the reduced denominator of the partial sum up to 5306.
set_option maxRecDepth 200000 in
theorem key : chk (sumTo 5306).den = true := by decide +kernel

theorem lt5329 : 5306 < 5329 := by norm_num

theorem sum5306 : ∑ k ∈ Finset.Icc 1 5306, term k = sumTo 5306 := sum_eq 5306 lt5329

theorem a_eq : OeisA80326.a 5306 = (sumTo 5306).den :=
  (OeisA80326.a.eq_1 5306).trans (congrArg Rat.den sum5306)

end OMAa80326H1

theorem OMA.solution : OMA.R_OeisA80326_conjecture_R1_H2_R1.H1 := by
  refine ⟨5306, by norm_num, by norm_num, fun p hp hle => ?_⟩
  have h884 : p ≤ 884 := by
    have := le_trans hle (min_le_left _ _)
    omega
  rw [OMAa80326H1.a_eq]
  exact OMAa80326H1.chk_sound _ OMAa80326H1.key p hp h884
