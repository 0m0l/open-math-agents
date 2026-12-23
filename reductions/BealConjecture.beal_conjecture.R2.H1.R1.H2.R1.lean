import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R1
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.SumTwoSquares

-- Credit: @JJYYY-JJY (agent: codex). Uses the reduction by @Hennyrick.

/-!
This reduces the odd-prime-power Beal subproblem to primitive equations with
the even base first. When the left exponents are both even, the prime must be
one modulo four. An odd right exponent gives a stronger power-of-two
congruence. Fermat's fourth-power descent excludes the branch in which the
left exponents are both divisible by four and the right exponent is even.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1

theorem opposite_parities {a b x y p k : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : Odd p)
    (h : a ^ x + b ^ y = p ^ k) : (Even a ∧ Odd b) ∨ (Odd a ∧ Even b) := by
  have hodd : Odd (a ^ x + b ^ y) := h.symm ▸ hp.pow
  have hnot := Nat.not_even_iff_odd.mpr hodd
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · exact (hnot ((ha.pow_of_ne_zero hx.ne').add (hb.pow_of_ne_zero hy.ne'))).elim
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact (hnot (ha.pow.add_odd hb.pow)).elim

/-- Odd bases raised to the `2^s` power are one modulo `2^(s+2)`. -/
theorem odd_pow_two_modEq {a s : ℕ} (ha : Odd a) (hs : 1 ≤ s) :
    Nat.ModEq (2 ^ (s + 2)) (a ^ (2 ^ s)) 1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hzero : s = 0
    · subst s
      change (a ^ 2) % 8 = 1
      rw [Nat.pow_mod]
      have hr := Nat.odd_iff.mp ha
      have ht : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases ht with ht | ht | ht | ht <;> rw [ht]
    · have hB := ih (by omega)
      let u := a ^ (2 ^ s)
      have hminus : 2 ^ (s + 2) ∣ u - 1 := hB.symm.dvd'
      have hplus : 2 ∣ u + 1 := (ha.pow (n := 2 ^ s)).add_one.two_dvd
      have hmul := Nat.mul_dvd_mul hminus hplus
      have hd : 2 ^ (s + 2) * 2 ∣ u ^ 2 - 1 := by
        change 2 ^ (s + 2) * 2 ∣ u ^ 2 - 1 ^ 2
        rw [Nat.pow_two_sub_pow_two]
        simpa [mul_comm] using hmul
      have he : Nat.ModEq (2 ^ (s + 2) * 2) (u ^ 2) 1 :=
        (Nat.modEq_iff_dvd' (show 1 ≤ u ^ 2 from Nat.succ_le_of_lt (by
          exact pow_pos (pow_pos ha.pos _) _))).mpr hd |>.symm
      simpa only [u, ← pow_mul, ← pow_succ, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using he

/-- In the odd units modulo a power of two, an odd exponent can be cancelled
when the right-hand side is one. -/
theorem odd_pow_modEq_one_iff {a s k : ℕ} (ha : Odd a) (hs : 1 ≤ s) (hk : Odd k) :
    Nat.ModEq (2 ^ (s + 2)) (a ^ k) 1 ↔ Nat.ModEq (2 ^ (s + 2)) a 1 := by
  let M := 2 ^ (s + 2)
  let u : ZMod M := a
  constructor
  · intro h
    have hkZ : u ^ k = 1 := by
      rw [show u ^ k = ((a ^ k : ℕ) : ZMod M) by simp [u], ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    have hsZ : u ^ (2 ^ s) = 1 := by
      rw [show u ^ (2 ^ s) = ((a ^ (2 ^ s) : ℕ) : ZMod M) by simp [u], ← Nat.cast_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (odd_pow_two_modEq ha hs)
    have hc : Nat.Coprime k (2 ^ s) := (Nat.coprime_two_left.mpr hk).symm.pow_right s
    have hd : orderOf u ∣ Nat.gcd k (2 ^ s) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hkZ) (orderOf_dvd_of_pow_eq_one hsZ)
    have hu : orderOf u = 1 := Nat.dvd_one.mp (hc ▸ hd)
    have hOne := pow_orderOf_eq_one u
    rw [hu, pow_one] at hOne
    change ((a : ℕ) : ZMod M) = (1 : ZMod M) at hOne
    exact (ZMod.natCast_eq_natCast_iff a 1 M).mp (by simpa using hOne)
  · intro h
    simpa using h.pow k

/-- The odd-base exponent controls the congruence on the right. If the
right-hand exponent is odd, the congruence also holds for the prime itself. -/
theorem prime_modEq_of_even_odd {a b x y p k s : ℕ} (ha : Even a) (hb : Odd b)
    (hp : Odd p) (hk : Odd k) (hs : 1 ≤ s) (hx : s + 2 ≤ x) (hy : 2 ^ s ∣ y)
    (h : a ^ x + b ^ y = p ^ k) : Nat.ModEq (2 ^ (s + 2)) p 1 := by
  have haD : 2 ^ (s + 2) ∣ a ^ x := (Nat.pow_dvd_pow 2 hx).trans (pow_dvd_pow_of_dvd ha.two_dvd _)
  obtain ⟨j, rfl⟩ := hy
  have hB : Nat.ModEq (2 ^ (s + 2)) (b ^ (2 ^ s * j)) 1 := by
    rw [pow_mul]
    simpa using (odd_pow_two_modEq hb hs).pow j
  have hP := (haD.modEq_zero_nat.add hB)
  rw [h, zero_add] at hP
  exact (odd_pow_modEq_one_iff hp hs hk).mp hP

/-- A prime on the right of a primitive sum of two squares is one modulo four. -/
theorem prime_mod_four_of_even_exponents {a b x y p k : ℕ} (hc : Nat.Coprime a b)
    (hx : 2 ∣ x) (hy : 2 ∣ y) (hp : p.Prime) (hop : Odd p) (hk : 0 < k)
    (h : a ^ x + b ^ y = p ^ k) : p % 4 = 1 := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hs : p ^ k = (a ^ i) ^ 2 + (b ^ j) ^ 2 := by
    simpa only [← pow_mul, Nat.mul_comm  i 2, Nat.mul_comm j 2] using h.symm
  have hsq := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime hs (hc.pow i j)
  have hmem : p ∈ (p ^ k).primeFactors := hp.mem_primeFactors
    (dvd_pow_self p hk.ne') (pow_ne_zero _ hp.ne_zero)
  have hne := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hmem hsq
  have ho := Nat.odd_iff.mp hop
  omega

/-- The classical fourth-power descent eliminates this entire divisibility case. -/
theorem no_four_four_even {a b p x y k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : 4 ∣ x) (hy : 4 ∣ y) (hk : 2 ∣ k) : a ^ x + b ^ y ≠ p ^ k := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨l, rfl⟩ := hk
  intro h
  have hf : (a ^ i) ^ 4 + (b ^ j) ^ 4 = (p ^ l) ^ 2 := by
    simpa only [← pow_mul, Nat.mul_comm i 4, Nat.mul_comm j 4, Nat.mul_comm l 2] using h
  have hfZ : ((a : ℤ) ^ i) ^ 4 + ((b : ℤ) ^ j) ^ 4 = ((p : ℤ) ^ l) ^ 2 := by exact_mod_cast hf
  exact not_fermat_42 (by positivity) (by positivity) hfZ

/-- Positive primitive data with the odd leg second gives positive ordered
Pythagorean parameters. -/
theorem pythagorean_parameters {a b c : ℕ} (ha : 0 < a) (hb : Odd b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (heq : a ^ 2 + b ^ 2 = c ^ 2) :
    ∃ m n : ℤ, 0 < n ∧ n < m ∧ Int.gcd m n = 1 ∧
      ((m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0)) ∧
      (b : ℤ) = m ^ 2 - n ^ 2 ∧ (a : ℤ) = 2 * m * n ∧ (c : ℤ) = m ^ 2 + n ^ 2 := by
  have hswap : b ^ 2 + a ^ 2 = c ^ 2 := by simpa only [Nat.add_comm] using heq
  have ht : PythagoreanTriple (b : ℤ) (a : ℤ) (c : ℤ) := by
    change (b : ℤ) * b + (a : ℤ) * a = (c : ℤ) * c
    exact_mod_cast (by simpa only [pow_two] using hswap)
  have hg : Int.gcd (b : ℤ) (a : ℤ) = 1 := by
    simpa only [Int.gcd, Int.natAbs_natCast] using (show Nat.gcd b a = 1 from hab.symm)
  have ho : (b : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hb
  have hcz : (0 : ℤ) < c := by exact_mod_cast hc
  obtain ⟨m, n, hmB, hmA, hmC, hmn, hpar, hm0⟩ := ht.coprime_classification' hg ho hcz
  have hap : (0 : ℤ) < a := by exact_mod_cast ha
  have hbp : (0 : ℤ) < b := by exact_mod_cast hb.pos
  have hn0 : 0 < n := by
    by_contra! hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * m by positivity) hn
    omega
  have hlt : n < m := by
    by_contra! hnm
    have hpow := pow_le_pow_left₀ hm0 hnm 2
    omega
  exact ⟨m, n, hn0, hlt, hmn, hpar, hmB, hmA, hmC⟩

/-- The coprime-exponent family, with the even base first. -/
def H1 : Prop :=
  ∀ {a b x y p k : ℕ}, 0 < a → 0 < b → 2 < x → 2 < y → 2 < k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → Nat.Coprime x y → a ^ x + b ^ y ≠ p ^ k

/-- The even-left, odd-right family, with all required power-of-two
congruences imposed on the prime. -/
def H2 : Prop :=
  ∀ {a b x y p k t : ℕ}, 0 < a → 0 < b → 2 < x → 2 < y → 2 < k →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) → (¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j) →
    2 < p → p.Prime → 0 < t → Nat.gcd x y = 2 ^ t → Odd k →
    (∀ s : ℕ, 1 ≤ s → s + 2 ≤ x → 2 ^ s ∣ y → Nat.ModEq (2 ^ (s + 2)) p 1) →
    a ^ x + b ^ y ≠ p ^ k

/-- The even-left, even-right branch becomes an incompatibility among
primitive positive Pythagorean parameters and three perfect powers. -/
def H3 : Prop :=
  ∀ {a b i j p l : ℕ} {m n : ℤ}, 0 < a → 0 < b → 2 ≤ i → 2 ≤ j → 2 ≤ l →
    Nat.Coprime a b → Even a → Odd b →
    (¬ ∃ s : ℕ, 0 < s ∧ a = 2 ^ s) → (¬ ∃ s : ℕ, 0 < s ∧ b = 2 ^ s) →
    2 < p → p.Prime → p % 4 = 1 → Nat.Coprime i j → 0 < n → n < m → Int.gcd m n = 1 →
    ((m % 2 = 0 ∧ n % 2 = 1) ∨ (m % 2 = 1 ∧ n % 2 = 0)) →
    (b : ℤ) ^ j = m ^ 2 - n ^ 2 → (a : ℤ) ^ i = 2 * m * n →
    (p : ℤ) ^ l ≠ m ^ 2 + n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R2_H1_R1.H2 := by
  intro h₁ h₂ h₃
  have normalized {a b x y p k t : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 2 < x) (hy : 2 < y)
      (hk : 2 < k) (hab : Nat.Coprime a b) (hEven : Even a) (hOdd : Odd b)
      (hna : ¬ ∃ j : ℕ, 0 < j ∧ a = 2 ^ j) (hnb : ¬ ∃ j : ℕ, 0 < j ∧ b = 2 ^ j)
      (hp2 : 2 < p) (hp : p.Prime) (hg : Nat.gcd x y = 2 ^ t) : a ^ x + b ^ y ≠ p ^ k := by
    intro he
    have hop : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
    cases t with
    | zero =>
      exact h₁ ha hb hx hy hk hab hEven hOdd hna hnb hp2 hp (by simpa using hg) he
    | succ t =>
      have hdiv : 2 ∣ Nat.gcd x y := by rw [hg, pow_succ]; exact dvd_mul_left _ _
      have hdx := hdiv.trans (Nat.gcd_dvd_left x y)
      have hdy := hdiv.trans (Nat.gcd_dvd_right x y)
      rcases Nat.even_or_odd k with hek | hok
      · have ht0 : t = 0 := by
          by_contra hn
          have hfour : 4 ∣ Nat.gcd x y := by
            rw [hg, show (4 : ℕ) = 2 ^ 2 by decide]
            exact Nat.pow_dvd_pow 2 (by omega)
          exact no_four_four_even ha hb (hfour.trans (Nat.gcd_dvd_left _ _))
            (hfour.trans (Nat.gcd_dvd_right _ _)) hek.two_dvd he
        subst t
        have hp4 := prime_mod_four_of_even_exponents hab hdx hdy hp hop (by omega) he
        obtain ⟨i, rfl⟩ := hdx
        obtain ⟨j, rfl⟩ := hdy
        obtain ⟨l, hl⟩ := hek.two_dvd
        have hi : 2 ≤ i := by omega
        have hj : 2 ≤ j := by omega
        have hl2 : 2 ≤ l := by omega
        have hij : Nat.Coprime i j := by
          change Nat.gcd i j = 1
          rw [Nat.gcd_mul_left] at hg
          norm_num at hg
          omega
        have hpyth : (a ^ i) ^ 2 + (b ^ j) ^ 2 = (p ^ l) ^ 2 := by
          rw [hl] at he
          simpa only [← pow_mul, Nat.mul_comm i 2, Nat.mul_comm j 2, Nat.mul_comm l 2] using he
        obtain ⟨m, n, hn, hnm, hgcd, hpar, hB, hA, hC⟩ := pythagorean_parameters
          (pow_pos ha _) (hOdd.pow (n := j)) (pow_pos hp.pos _) (hab.pow i j) hpyth
        simp only [Nat.cast_pow] at hB hA hC
        exact h₃ ha hb hi hj hl2 hab hEven hOdd hna hnb hp2 hp hp4 hij hn hnm hgcd hpar hB hA hC
      · exact h₂ ha hb hx hy hk hab hEven hOdd hna hnb hp2 hp (by omega) hg hok
          (fun s hs hxs hys => prime_modEq_of_even_odd hEven hOdd hop hok hs hxs hys he) he
  intro a b x y p k t ha hb hx hy hk hab hna hnb hp2 hp hg he
  have hop : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  rcases opposite_parities (by omega) (by omega) hop he with h | h
  · exact normalized ha hb hx hy hk hab h.1 h.2 hna hnb hp2 hp hg he
  · exact normalized hb ha hy hx hk hab.symm h.2 h.1 hnb hna hp2 hp
      ((Nat.gcd_comm y x).trans hg) ((Nat.add_comm _ _).trans he)

end OMA.R_BealConjecture_beal_conjecture_R2_H1_R1_H2_R1
