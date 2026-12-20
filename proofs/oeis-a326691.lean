import OMAStatements.S_oeis_a326691
import Mathlib.Tactic

open Finset OMA.S_oeis_a326691

private def cs (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

private lemma rs {n p : ℕ} (hp : p.Prime) (hpow : p ^ 2 ∣ n) : p ∣ cs n ∧ p ∣ arithmeticDerivative n := by
  have rc : ∀ q ∈ n.primeFactors, p ∣ n / q := fun q hq => by
    have qd := Nat.dvd_of_mem_primeFactors hq
    by_cases h : p = q
    · subst q; exact (Nat.dvd_div_iff_mul_dvd qd).mpr (by simpa [pow_two] using hpow)
    · have pdvd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpow
      have no : ¬p ∣ q := fun hdiv => h ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hdiv)
      exact (hp.dvd_mul.mp (show p ∣ (n / q) * q by rwa [Nat.div_mul_cancel qd])).resolve_right no
  exact ⟨Finset.dvd_sum rc, Finset.dvd_sum fun _ hq => dvd_mul_of_dvd_right (rc _ hq) _⟩

private lemma sc {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (av : ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → ¬p ∣ d) :
    (cs n : ZMod d) = (arithmeticDerivative n : ZMod d) := by
  simp only [cs, arithmeticDerivative, Nat.cast_sum, Nat.cast_mul]
  refine sum_congr rfl fun p hm => ?_
  have hp := Nat.prime_of_mem_primeFactors hm; have pn := Nat.dvd_of_mem_primeFactors hm
  by_cases on1 : n.factorization p = 1; · simp [on1]
  have := hp.factorization_pos_of_dvd hn.ne' pn
  have sq : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
  have dz := (hp.coprime_iff_not_dvd.mpr (av p hp sq)).symm.dvd_of_dvd_mul_right (show d ∣ (n / p) * p by rwa [Nat.div_mul_cancel pn])
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr dz, mul_zero]

private lemma tr {n d a b : ℕ} (cg : (a : ZMod d) = b) (ha : d ∣ 1 + (n - 1) * a) : d ∣ 1 + (n - 1) * b := by
  rw [← ZMod.natCast_eq_zero_iff] at ha ⊢; push_cast at ha ⊢; rwa [← cg]

private lemma av {n d b : ℕ} (hd : d ∣ 1 + (n - 1) * b) (hb : ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → p ∣ b) :
    ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → ¬p ∣ d := fun p hp hpow pd =>
  hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (hb p hp hpow) (n - 1))).mpr (pd.trans hd))

theorem OMA.solution : type_of% @OMA.S_oeis_a326691.main := fun n hn => by
  have nz : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have cd : (∑ p ∈ n.primeFactors, (1 : ℚ) / p) * n = cs n := by
    rw [sum_mul]; simp only [cs, Nat.cast_sum]
    refine sum_congr rfl fun p hp => ?_
    have : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have pr : ((n / p : ℕ) : ℚ) * p = n := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    field_simp; linear_combination -pr
  have fr : (∑ p ∈ n.primeFactors, (1 : ℚ) / p) - 1 / n = mkRat ((cs n : ℤ) - 1) n := by
    rw [Rat.mkRat_eq_div, eq_div_iff nz, sub_mul, cd, div_mul_cancel₀ _ nz]; push_cast; rfl
  have df : sequence n = n.gcd ((cs n : ℤ) - 1).natAbs := by
    unfold OMA.S_oeis_a326691.sequence; rw [fr, Rat.den_mkRat, if_neg hn.ne', Nat.div_div_self (Nat.gcd_dvd_left _ _) hn.ne']
  have gt (s : ℕ) : n.gcd ((s : ℤ) - 1).natAbs = n.gcd (1 + (n - 1) * s) := by
    have eq (d : ℕ) (hd : d ∣ n) : d ∣ ((s : ℤ) - 1).natAbs ↔ d ∣ 1 + (n - 1) * s := by
      have hc : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; rw [hc]; exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
    exact Nat.dvd_antisymm
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((eq _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)))
      (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((eq _ (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)))
  rw [df, gt]; refine Nat.dvd_antisymm ?_ ?_
  · have hd := Nat.gcd_dvd_right n (1 + (n - 1) * cs n)
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (tr (sc hn (Nat.gcd_dvd_left _ _) (av hd fun _ hp hw => (rs hp hw).1)) hd)
  · have hd := Nat.gcd_dvd_right n (1 + (n - 1) * arithmeticDerivative n)
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (tr (sc hn (Nat.gcd_dvd_left _ _) (av hd fun _ hp hw => (rs hp hw).2)).symm hd)
