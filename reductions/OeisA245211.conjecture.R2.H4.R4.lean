import OMAReductions.R_OeisA245211_conjecture_R2
import Mathlib

/-!
# A245211, step `OeisA245211.conjecture.R2.H4`: the exponent-class split from the 2-adic parity law

Split of the non-squarefree half into `class (a) | class (b) | complement`; the complement is excluded
here by the 2-adic parity law, and `H1 → H2 → H4`. Full explanation of the engine, the two exclusion
theorems and the scope of `H1`/`H2`: see the comment block at the end of this file.
-/open Finset

namespace OMA.R_OeisA245211_conjecture_R2_H4_R4

/-- Hypothesis 1 (class (a)): every exponent is `0` or `1` mod `4`, and some exponent is `1` mod `4`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, n.factorization p % 4 = 0 ∨ n.factorization p % 4 = 1) →
    (∃ p ∈ n.primeFactors, n.factorization p % 4 = 1) → OeisA245211.a n ≠ n

/-- Hypothesis 2 (class (b)): every exponent is even, and an odd number of them is `2` mod `4`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, 2 ∣ n.factorization p) →
    Odd (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card → OeisA245211.a n ≠ n

theorem a_two : OeisA245211.a 2 = 1 := by
  rw [OeisA245211.a, show (2 : ℕ).properDivisors = {1} by decide]
  simp

private def T (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * d.divisors.card

private def W (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e + 1), p ^ j * (j + 1)

private def tauMulId : ArithmeticFunction ℕ := ⟨fun n => n * n.divisors.card, by simp⟩

private lemma tauMulId_apply (n : ℕ) : tauMulId n = n * n.divisors.card := rfl

private lemma tauMulId_mult : tauMulId.IsMultiplicative := by
  refine ⟨by simp [tauMulId_apply], ?_⟩
  intro m n h
  simp only [tauMulId_apply, Nat.Coprime.card_divisors_mul h]
  ring

private lemma T_eq_conv (n : ℕ) : T n = (ArithmeticFunction.zeta * tauMulId) n := by
  rw [T, ArithmeticFunction.zeta_mul_apply]
  rfl

theorem T_mul_coprime (m n : ℕ) (h : m.Coprime n) : T (m * n) = T m * T n := by
  rw [T_eq_conv, T_eq_conv, T_eq_conv,
    (ArithmeticFunction.isMultiplicative_zeta.mul tauMulId_mult).map_mul_of_coprime h]

theorem T_prime_pow (p k : ℕ) (hp : p.Prime) : T (p ^ k) = W p k := by
  rw [T, W, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.divisors_prime_pow hp, Finset.card_map]
  simp

theorem T_eq_a_add (n : ℕ) (hn : 0 < n) :
    T n = OeisA245211.a n + n * n.divisors.card := by
  unfold T OeisA245211.a
  conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne']
  rw [Finset.sum_insert Nat.self_notMem_properDivisors]
  exact Nat.add_comm _ _

theorem T_prod (s : Finset ℕ) (f : ℕ → ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (f a).Coprime (f b)) :
    T (s.prod f) = s.prod (fun a => T (f a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : (f a).Coprime (s.prod f) :=
      Nat.Coprime.prod_right (fun b hb => hcop a (Finset.mem_insert_self a s) b
        (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb)))
    rw [T_mul_coprime (f a) (s.prod f) hc]
    congr 1
    exact ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy)

theorem card_prod (s : Finset ℕ) (f : ℕ → ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (f a).Coprime (f b)) :
    (s.prod f).divisors.card = s.prod (fun a => (f a).divisors.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : (f a).Coprime (s.prod f) :=
      Nat.Coprime.prod_right (fun b hb => hcop a (Finset.mem_insert_self a s) b
        (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb)))
    rw [hc.card_divisors_mul]
    congr 1
    exact ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy) hxy)

/-- The master identity: at a fixed point, `∏_{p ∣ n} W p e_p = n * (τ n + 1)`. -/
theorem master_prod (n : ℕ) (hn : 0 < n) (hfix : OeisA245211.a n = n) :
    (∏ p ∈ n.primeFactors, W p (n.factorization p)) = n * (n.divisors.card + 1) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hcop : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, a ≠ b →
      (a ^ n.factorization a).Coprime (b ^ n.factorization b) := by
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _
  have hprod : n.primeFactors.prod (fun p => p ^ n.factorization p) = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hT : T n = ∏ p ∈ n.primeFactors, W p (n.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [T_prod _ _ hcop]
    exact Finset.prod_congr rfl fun p hp =>
      T_prime_pow p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
  have hτ : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    conv_lhs => rw [← hprod]
    rw [card_prod _ _ hcop]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.card_map,
        Finset.card_range]
  rw [← hT, T_eq_a_add n hn, hfix, hτ]
  ring

theorem W_pos (p e : ℕ) : 0 < W p e := by
  apply Finset.sum_pos'
  · intro j _; positivity
  · exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

theorem v2_prod_finset (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p ≠ 0) :
    padicValNat 2 (∏ p ∈ s, f p) = ∑ p ∈ s, padicValNat 2 (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have h2 : (∏ p ∈ s, f p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul h1 h2,
      ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]

theorem val_choose_two_succ (e : ℕ) :
    padicValNat 2 (Nat.choose (e + 2) 2) + 1 = padicValNat 2 (e + 1) + padicValNat 2 (e + 2) := by
  have hne1 : e + 1 ≠ 0 := by omega
  have hne2 : e + 2 ≠ 0 := by omega
  have hdvd : 2 ∣ (e + 1) * (e + 2) := by
    rcases Nat.even_or_odd (e + 2) with h | h
    · obtain ⟨k, hk⟩ := h
      exact ⟨(e + 1) * k, by rw [show e + 2 = 2 * k by omega]; ring⟩
    · obtain ⟨k, hk⟩ := h
      exact ⟨k * (e + 2), by rw [show e + 1 = 2 * k by omega]; ring⟩
  have hsplit : Nat.choose (e + 2) 2 = (e + 1) * (e + 2) / 2 := by
    rw [Nat.choose_two_right, show e + 2 - 1 = e + 1 by omega, Nat.mul_comm]
  have hle1 : 1 ≤ padicValNat 2 (e + 1) + padicValNat 2 (e + 2) := by
    rcases Nat.even_or_odd (e + 2) with h | h
    · obtain ⟨k, hk⟩ := h
      have h2 : 2 ∣ e + 2 := ⟨k, by omega⟩
      have := (padicValNat_dvd_iff_le (p := 2) (a := e + 2) (n := 1) hne2).mp (by simpa using h2)
      omega
    · obtain ⟨k, hk⟩ := h
      have h2 : 2 ∣ e + 1 := ⟨k, by omega⟩
      have := (padicValNat_dvd_iff_le (p := 2) (a := e + 1) (n := 1) hne1).mp (by simpa using h2)
      omega
  rw [hsplit, padicValNat.div (p := 2) hdvd, padicValNat.mul hne1 hne2]
  omega

theorem val_choose_two_eq_zero_iff (e : ℕ) :
    padicValNat 2 (Nat.choose (e + 2) 2) = 0 ↔ e % 4 = 0 ∨ e % 4 = 1 := by
  have hmod : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by
    have := Nat.mod_lt e (by norm_num : 0 < 4); omega
  have key := val_choose_two_succ e
  constructor
  · intro h
    rcases hmod with h0 | h1 | h2 | h3
    · exact Or.inl h0
    · exact Or.inr h1
    · exfalso
      have h4d : 4 ∣ e + 2 := by
        obtain ⟨k, hk⟩ : ∃ k, e + 2 = 4 * k + 4 := ⟨e / 4, by omega⟩
        exact ⟨k + 1, by omega⟩
      have hnn : e + 2 ≠ 0 := by omega
      have hge : 2 ≤ padicValNat 2 (e + 2) :=
        (padicValNat_dvd_iff_le (p := 2) (a := e + 2) (n := 2) hnn).mp (by simpa using h4d)
      omega
    · exfalso
      have h4d : 4 ∣ e + 1 := by
        obtain ⟨k, hk⟩ : ∃ k, e + 1 = 4 * k + 4 := ⟨e / 4, by omega⟩
        exact ⟨k + 1, by omega⟩
      have hnn : e + 1 ≠ 0 := by omega
      have hge : 2 ≤ padicValNat 2 (e + 1) :=
        (padicValNat_dvd_iff_le (p := 2) (a := e + 1) (n := 2) hnn).mp (by simpa using h4d)
      omega
  · rintro (h | h)
    · have h1 : padicValNat 2 (e + 1) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd; obtain ⟨k, hk⟩ := hd; omega
      have h2 : padicValNat 2 (e + 2) = 1 := by
        have hne : e + 2 ≠ 0 := by omega
        have h2d : 2 ∣ e + 2 := by
          obtain ⟨k, hk⟩ : ∃ k, e + 2 = 4 * k + 2 := ⟨e / 4, by omega⟩
          exact ⟨2 * k + 1, by omega⟩
        have h4d : ¬ 4 ∣ e + 2 := by
          intro hd; obtain ⟨k, hk⟩ := hd; omega
        have hle : 1 ≤ padicValNat 2 (e + 2) :=
          (padicValNat_dvd_iff_le (p := 2) (a := e + 2) (n := 1) hne).mp (by simpa using h2d)
        have hlt : ¬ 2 ≤ padicValNat 2 (e + 2) :=
          fun hh => h4d ((padicValNat_dvd_iff_le (p := 2) (a := e + 2) (n := 2) hne).mpr hh)
        omega
      rw [h1, h2] at key; omega
    · have h1 : padicValNat 2 (e + 1) = 1 := by
        have hne : e + 1 ≠ 0 := by omega
        have h2d : 2 ∣ e + 1 := by
          obtain ⟨k, hk⟩ : ∃ k, e + 1 = 4 * k + 2 := ⟨e / 4, by omega⟩
          exact ⟨2 * k + 1, by omega⟩
        have h4d : ¬ 4 ∣ e + 1 := by
          intro hd; obtain ⟨k, hk⟩ := hd; omega
        have hle : 1 ≤ padicValNat 2 (e + 1) :=
          (padicValNat_dvd_iff_le (p := 2) (a := e + 1) (n := 1) hne).mp (by simpa using h2d)
        have hlt : ¬ 2 ≤ padicValNat 2 (e + 1) :=
          fun hh => h4d ((padicValNat_dvd_iff_le (p := 2) (a := e + 1) (n := 2) hne).mpr hh)
        omega
      have h2 : padicValNat 2 (e + 2) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd; obtain ⟨k, hk⟩ := hd; omega
      rw [h1, h2] at key; omega

theorem v2_eq_zero_iff_odd {m : ℕ} (hm : 0 < m) : padicValNat 2 m = 0 ↔ m % 2 = 1 := by
  have h : padicValNat 2 m = 0 ↔ ¬ 2 ∣ m := by
    constructor
    · intro h hd
      have := (padicValNat_dvd_iff_le (p := 2) (a := m) (n := 1) hm.ne').mp (by simpa using hd)
      omega
    · exact padicValNat.eq_zero_of_not_dvd
  rw [h, Nat.dvd_iff_mod_eq_zero]
  have := Nat.mod_lt m (by norm_num : 0 < 2); omega

theorem two_mul_sum_succ (n : ℕ) :
    2 * (∑ j ∈ Finset.range (n + 1), (j + 1)) = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

theorem W_odd_iff (p e : ℕ) (hp : Odd p) : Odd (W p e) ↔ e % 4 = 0 ∨ e % 4 = 1 := by
  have hp1 : p ≡ 1 [MOD 2] := by
    rw [Nat.ModEq, Nat.odd_iff.mp hp]
  have hmod : W p e ≡ (∑ j ∈ Finset.range (e + 1), (j + 1)) [MOD 2] := by
    apply Nat.ModEq.sum
    intro j _
    simpa using (hp1.pow j).mul (Nat.ModEq.refl (j + 1))
  have hC : Nat.choose (e + 2) 2 = (e + 1) * (e + 2) / 2 := by
    rw [Nat.choose_two_right, show e + 2 - 1 = e + 1 by omega, Nat.mul_comm]
  have hsumC : (∑ j ∈ Finset.range (e + 1), (j + 1)) = Nat.choose (e + 2) 2 := by
    rw [hC, ← two_mul_sum_succ e, Nat.mul_comm 2, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  rw [hsumC] at hmod
  rw [Nat.odd_iff]
  rw [show W p e % 2 = Nat.choose (e + 2) 2 % 2 from hmod]
  rw [← v2_eq_zero_iff_odd (Nat.choose_pos (by omega))]
  exact val_choose_two_eq_zero_iff e

theorem prod_succ_zmod4 (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ p ∈ s, 2 ∣ e p) :
    ((∏ p ∈ s, (e p + 1) : ℕ) : ZMod 4)
      = 3 ^ (s.filter (fun p => e p % 4 = 2)).card := by
  have hfac : ∀ p ∈ s, ((e p + 1 : ℕ) : ZMod 4) = if e p % 4 = 2 then 3 else 1 := by
    intro p hp
    obtain ⟨k, hk⟩ := he p hp
    have hmod : e p % 4 = 0 ∨ e p % 4 = 2 := by
      have := Nat.mod_lt (e p) (by norm_num : 0 < 4); omega
    rcases hmod with h0 | h2
    · have hle : ((e p + 1 : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := by
        rw [ZMod.natCast_eq_natCast_iff']; omega
      rw [if_neg (by omega)]
      exact hle
    · have hle : ((e p + 1 : ℕ) : ZMod 4) = ((3 : ℕ) : ZMod 4) := by
        rw [ZMod.natCast_eq_natCast_iff']; omega
      rw [if_pos h2]
      exact hle
  rw [Nat.cast_prod]
  rw [Finset.prod_congr rfl hfac, Finset.prod_ite]
  simp

theorem three_pow_zmod4_even (c : ℕ) (h : Even c) : (3 : ZMod 4) ^ c = 1 := by
  have h3 : (3 : ZMod 4) = -1 := by decide
  rw [h3]
  exact h.neg_one_pow

theorem prod_succ_mod4_even_count (s : Finset ℕ) (e : ℕ → ℕ) (he : ∀ p ∈ s, 2 ∣ e p)
    (hc : Even (s.filter (fun p => e p % 4 = 2)).card) :
    (∏ p ∈ s, (e p + 1)) % 4 = 1 := by
  have h := prod_succ_zmod4 s e he
  rw [three_pow_zmod4_even _ hc] at h
  have h' : ((∏ p ∈ s, (e p + 1) : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := h
  have := (ZMod.natCast_eq_natCast_iff' (∏ p ∈ s, (e p + 1)) 1 4).mp h'
  simpa using this

theorem val_add_one_eq_zero_of_even (m : ℕ) (h : 2 ∣ m) : padicValNat 2 (m + 1) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  obtain ⟨k, hk⟩ := h
  intro h2
  obtain ⟨j, hj⟩ := h2
  omega

theorem val_add_one_eq_one_of_mod4_one (m : ℕ) (h : m % 4 = 1) : padicValNat 2 (m + 1) = 1 := by
  have hm : m + 1 = 4 * (m / 4) + 2 := by
    have := Nat.div_add_mod m 4; omega
  have hne : m + 1 ≠ 0 := by omega
  have h2d : 2 ∣ m + 1 := by
    rw [hm]
    exact ⟨2 * (m / 4) + 1, by omega⟩
  have h4d : ¬ 4 ∣ m + 1 := by
    rw [hm]; intro hd; obtain ⟨k, hk⟩ := hd; omega
  have hle : 1 ≤ padicValNat 2 (m + 1) :=
    (padicValNat_dvd_iff_le (p := 2) (a := m + 1) (n := 1) hne).mp (by simpa using h2d)
  have hlt : ¬ 2 ≤ padicValNat 2 (m + 1) :=
    fun hh => h4d ((padicValNat_dvd_iff_le (p := 2) (a := m + 1) (n := 2) hne).mpr hh)
  omega

theorem even_prod_of_even_mem {s : Finset ℕ} {f : ℕ → ℕ} {q : ℕ} (hq : q ∈ s)
    (h : Even (f q)) : Even (∏ p ∈ s, f p) := by
  classical
  rw [← Finset.mul_prod_erase s f hq]
  exact h.mul_right _

/- ## The two exponent classes killed by the 2-adic parity law -/

theorem ne_of_mixed (n : ℕ) (hn : 0 < n) (hodd : Odd n) (hfix : OeisA245211.a n = n)
    (hmix : ∃ p ∈ n.primeFactors, n.factorization p % 4 = 2 ∨ n.factorization p % 4 = 3)
    (hexp : ∃ q ∈ n.primeFactors, n.factorization q % 2 = 1) : False := by
  obtain ⟨p, hp, hpm⟩ := hmix
  obtain ⟨q, hq, hqm⟩ := hexp
  have hm := master_prod n hn hfix
  have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn.ne'
  have hτeven : Even n.divisors.card := by
    rw [hcard]
    refine even_prod_of_even_mem hq ?_
    have hqodd : Odd (n.factorization q) := Nat.odd_iff.mpr hqm
    obtain ⟨k, hk⟩ := hqodd
    exact ⟨k + 1, by omega⟩
  have hRHS : padicValNat 2 (n * (n.divisors.card + 1)) = 0 := by
    rw [padicValNat.mul hn.ne' (by omega), padicValNat.eq_zero_of_not_dvd hodd.not_two_dvd_nat,
      val_add_one_eq_zero_of_even _ (even_iff_two_dvd.mp hτeven), Nat.zero_add]
  have hLHS : 0 < padicValNat 2 (∏ p ∈ n.primeFactors, W p (n.factorization p)) := by
    rw [v2_prod_finset _ _ (fun q _ => (W_pos q _).ne')]
    have hWev : Even (W p (n.factorization p)) := by
      rw [← Nat.not_odd_iff_even]
      intro ho
      have := (W_odd_iff p _ hpodd).mp ho
      omega
    have h2d : 2 ∣ W p (n.factorization p) := even_iff_two_dvd.mp hWev
    have h1 : 1 ≤ padicValNat 2 (W p (n.factorization p)) :=
      (padicValNat_dvd_iff_le (p := 2) (a := W p (n.factorization p)) (n := 1)
        (W_pos p _).ne').mp (by simpa using h2d)
    have hle := Finset.single_le_sum
      (f := fun q => padicValNat 2 (W q (n.factorization q))) (fun i _ => Nat.zero_le _) hp
    omega
  rw [hm, hRHS] at hLHS
  omega

theorem ne_of_even_count (n : ℕ) (hn : 0 < n) (hodd : Odd n) (hfix : OeisA245211.a n = n)
    (hall : ∀ p ∈ n.primeFactors, 2 ∣ n.factorization p)
    (hc : Even (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card) : False := by
  have hm := master_prod n hn hfix
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn.ne'
  have hmod : n.divisors.card % 4 = 1 := by
    rw [hcard]
    exact prod_succ_mod4_even_count _ _ hall hc
  have hRHS : padicValNat 2 (n * (n.divisors.card + 1)) = 1 := by
    rw [padicValNat.mul hn.ne' (by omega), padicValNat.eq_zero_of_not_dvd hodd.not_two_dvd_nat,
      val_add_one_eq_one_of_mod4_one _ hmod, Nat.zero_add]
  have hsum : ∑ p ∈ n.primeFactors, padicValNat 2 (W p (n.factorization p)) = 1 := by
    rw [← v2_prod_finset _ _ (fun q _ => (W_pos q _).ne'), hm, hRHS]
  have hcge : (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card
      ≤ ∑ p ∈ n.primeFactors, padicValNat 2 (W p (n.factorization p)) := by
    have h1 : (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card
        = ∑ p ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2), 1 := by simp
    rw [h1]
    calc ∑ p ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2), (1 : ℕ)
        ≤ ∑ p ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2),
            padicValNat 2 (W p (n.factorization p)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
          have hWev : Even (W p (n.factorization p)) := by
            rw [← Nat.not_odd_iff_even]
            intro ho
            have := (W_odd_iff p _ hpodd).mp ho
            omega
          have h2d : 2 ∣ W p (n.factorization p) := even_iff_two_dvd.mp hWev
          exact (padicValNat_dvd_iff_le (p := 2) (a := W p (n.factorization p)) (n := 1)
            (W_pos p _).ne').mp (by simpa using h2d)
      _ ≤ ∑ p ∈ n.primeFactors, padicValNat 2 (W p (n.factorization p)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p _ _ => Nat.zero_le _)
  rcases Nat.eq_zero_or_pos
    (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card with h0 | hpos
  · have hemp : n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = ∅ :=
      Finset.card_eq_zero.mp h0
    have hz : ∀ p ∈ n.primeFactors, n.factorization p % 4 = 0 := by
      intro p hp
      have hn2 : ¬ n.factorization p % 4 = 2 := by
        intro h2
        have : p ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) :=
          Finset.mem_filter.mpr ⟨hp, h2⟩
        rw [hemp] at this
        exact absurd this (Finset.notMem_empty p)
      have := hall p hp
      omega
    have hzero : ∀ p ∈ n.primeFactors, padicValNat 2 (W p (n.factorization p)) = 0 := by
      intro p hp
      have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have : W p (n.factorization p) % 2 = 1 := Nat.odd_iff.mp ((W_odd_iff p _ hpodd).mpr (Or.inl (hz p hp)))
      exact (v2_eq_zero_iff_odd (W_pos p _)).mpr this
    rw [Finset.sum_eq_zero hzero] at hsum
    omega
  · have h2 : 2 ≤ (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card := by
      obtain ⟨k, hk⟩ := hc
      omega
    omega

/- ## No prime power is a fixed point -/

theorem evenpp_two_le_card_divisors {d : ℕ} (h0 : d ≠ 0) (h1 : d ≠ 1) :
    2 ≤ d.divisors.card := by
  have hone : 1 ∈ d.divisors := Nat.one_mem_divisors.mpr h0
  have hne : d.divisors.card ≠ 1 := fun hc => h1 ((Nat.divisors_card_eq_one_iff d).mp hc)
  have hpos : 0 < d.divisors.card := Finset.card_pos.mpr ⟨1, hone⟩
  omega

theorem evenpp_a_gt_of_even (n : ℕ) (hn : 0 < n) (he : 2 ∣ n) (h4 : 4 ≤ n) :
    n < OeisA245211.a n := by
  have hdvd : n / 2 ∣ n := Nat.div_dvd_of_dvd he
  have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
  have hmem : n / 2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have hmem1 : 1 ∈ n.properDivisors := (Nat.one_mem_properDivisors_iff_one_lt).mpr (by omega)
  have hd0 : n / 2 ≠ 0 := by
    have := Nat.div_mul_cancel he; omega
  have hd1 : n / 2 ≠ 1 := by
    have := Nat.div_mul_cancel he; omega
  have hne1 : (1 : ℕ) ≠ n / 2 := by omega
  have hsub : ({1, n / 2} : Finset ℕ) ⊆ n.properDivisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le (x * x.divisors.card))
  rw [show (∑ x ∈ ({1, n / 2} : Finset ℕ), x * x.divisors.card)
      = 1 + (n / 2) * (n / 2).divisors.card by
    rw [sum_insert (by simp [hne1]), sum_singleton]
    simp] at hsum
  have h2 : 2 ≤ (n / 2).divisors.card := evenpp_two_le_card_divisors hd0 hd1
  have hle : 2 * (n / 2) ≤ (n / 2) * (n / 2).divisors.card := by
    calc 2 * (n / 2) = (n / 2) * 2 := by ring
      _ ≤ (n / 2) * (n / 2).divisors.card := Nat.mul_le_mul_left _ h2
  have hx : 2 * (n / 2) = n := by
    have := Nat.div_mul_cancel he; omega
  unfold OeisA245211.a
  omega

/- ## The reduction -/

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2.H4 := by
  intro h1 h2 n hn hns hfix
  have hn0 : n ≠ 0 := hn.ne'
  by_cases hev : 2 ∣ n
  · obtain ⟨k, hk⟩ := hev
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · omega
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_iff.mpr hkpos) with hk1 | hk2
      · have hn2 : n = 2 := by omega
        rw [hn2, a_two] at hfix
        omega
      · have h4 : 4 ≤ n := by omega
        have := evenpp_a_gt_of_even n hn ⟨k, hk⟩ h4
        omega
  · have hodd : Odd n := by
      rcases Nat.even_or_odd n with h | h
      · exact absurd (even_iff_two_dvd.mp h) hev
      · exact h
    have hcard0 : n.primeFactors.card ≠ 0 := by
      intro h0
      have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      have hn1 : n = 1 := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
        rw [hpf]; simp
      exact hns (hn1 ▸ by decide +kernel)
    by_cases hall01 : ∀ p ∈ n.primeFactors, n.factorization p % 4 = 0 ∨ n.factorization p % 4 = 1
    · by_cases hone : ∃ p ∈ n.primeFactors, n.factorization p % 4 = 1
      · exact h1 n hn hns hall01 hone hfix
      · push_neg at hone
        have hz : ∀ p ∈ n.primeFactors, n.factorization p % 4 = 0 := by
          intro p hp
          rcases hall01 p hp with h | h
          · exact h
          · exact absurd h (hone p hp)
        have hemp : n.primeFactors.filter (fun p => n.factorization p % 4 = 2) = ∅ :=
          Finset.filter_eq_empty_iff.mpr (fun p hp h => by have := hz p hp; omega)
        refine ne_of_even_count n hn hodd hfix (fun p hp => by have := hz p hp; omega) ?_
        rw [hemp]; simp
    · push_neg at hall01
      obtain ⟨p, hp, hpm⟩ := hall01
      have hpm23 : n.factorization p % 4 = 2 ∨ n.factorization p % 4 = 3 := by
        have := Nat.mod_lt (n.factorization p) (by norm_num : 0 < 4); omega
      by_cases hexp : ∃ q ∈ n.primeFactors, n.factorization q % 2 = 1
      · exact ne_of_mixed n hn hodd hfix ⟨p, hp, hpm23⟩ hexp
      · push_neg at hexp
        have hall_even : ∀ q ∈ n.primeFactors, 2 ∣ n.factorization q := by
          intro q hq
          have := hexp q hq
          omega
        by_cases hce : Even (n.primeFactors.filter (fun q => n.factorization q % 4 = 2)).card
        · exact ne_of_even_count n hn hodd hfix hall_even hce
        · exact h2 n hn hns hall_even (Nat.not_even_iff_odd.mp hce) hfix

end OMA.R_OeisA245211_conjecture_R2_H4_R4

/-
# A245211, step `OeisA245211.conjecture.R2.H4`: the exponent-class split from the 2-adic parity law

A245211: `a n = ∑ d ∈ n.properDivisors, d * τ(d)`; Křížek's conjecture is `a n = n ↔ n = 21`.
Step `H4` is the whole non-squarefree half, `∀ n, 0 < n → ¬ Squarefree n → a n ≠ n`. This file does
not prove `H4`: it splits it into the **two exponent classes the 2-adic parity law leaves open** and
proves the rest. The split is three-way, `class (a) | class (b) | complement`: every non-squarefree
`n` outside (a) and (b) is excluded here, hence `H1 → H2 → H4`.

Engine. `T n = ∑ d ∈ n.divisors, d * τ(d) = a n + n * τ n` (`T_eq_a_add`) is multiplicative, and
`T (p^e) = W p e := ∑_{j ≤ e} (j+1) p^j`. Hence at a fixed point `a n = n` (`master_prod`):

  `∏_{p ∣ n} W p e_p = n * (τ n + 1)`,   `e_p = v_p(n)`.

For **odd** `p`, `W p e ≡ ∑_{j ≤ e}(j+1) = C(e+2,2) (mod 2)`, so `W p e` is odd exactly for
`e ≡ 0,1 (mod 4)` (`W_odd_iff`). Two families are then killed by parity alone, with `n` odd:

* mixed: some `e_p ≡ 2,3 (mod 4)` and some `e_q` odd (`ne_of_mixed`): the left side is even while
  `τ n` is even, so `n * (τ n + 1)` is odd — contradiction;
* all exponents even with an **even** number `c` of them `≡ 2 (mod 4)`, `c = 0` included
  (`ne_of_even_count`): `τ n ≡ 3^c ≡ 1 (mod 4)`, so the right side has `v2 = 1`, while the left side
  has `v2 ≥ c` (each `e_p ≡ 2 mod 4` makes `W p e_p` even); for `c = 0` it has `v2 = 0`.

Residual — two classes, both strictly weaker than `H4`: `H1` (class (a): all `e_p ≡ 0,1 (mod 4)` with
some `e_p ≡ 1 (mod 4)`; then `τ n ≡ 2 (mod 4)` and parity is the identity `0 = 0`) and `H2` (class (b):
all `e_p` even with an **odd** number of them `≡ 2 (mod 4)` — exactly the class-(b) patterns that pass
the parity filter). The argument also disposes of every even `n` and of `n = 1`. It is necessary-only:
`12006225 = 3^4*5^2*7^2*11^2` is class (b) and parity-consistent but not a fixed point, so `H2` is real
work, not a tautology.

For `ω n = 2` both classes are closed by the earlier kernel-checked two-prime classification
(`FINAL13`); for `ω n ≥ 3` they are open. Exact numerics (`n ≤ 10^6`, 94496 odd non-squarefree `n`,
`ω n ≥ 2`): 0 complement patterns survive, and class (b) has 141 members below `2*10^6`, of which 3
pass the full 2-adic valuation filter (`455625`, `1265625`, `1750329`), none fixed.

Credit. PRIOR WORK: the prime-power congruence `S(p^e) ≡ C(e+2,2) (mod 2)` for odd `p` — i.e. that the
parity of `S(p^e)` is the parity of a binomial coefficient — and the resulting General Parity Obstruction
(Theorem 5.2(1)) are due to Mar Allen P. Sugui, Su26 paper, `Parity.lean`; the cofactor divisor-count
budget used by the earlier A245211 team is Sugui's as well. This file specialises that congruence to
`W_odd_iff` (`W p e` odd iff `e ≡ 0,1 (mod 4)`, for odd `p`) and otherwise does not re-prove it.
ASSEMBLED HERE (not in the prior work): `master_prod`, the exact multiplicative identity
`∏_{p ∣ n} W p e_p = n * (τ n + 1)` at a fixed point, obtained from `T` multiplicativity; the two
exclusion theorems `ne_of_mixed` and `ne_of_even_count` — in particular the even-count exclusion,
`c = 0` included, which the General Parity Obstruction alone does not give; and the three-way
`class (a) | class (b) | complement` split with `main : H1 → H2 → H4`. `T` multiplicativity and the
even-`n` exclusion are ported from the earlier A245211 team's kernel-checked `FINAL13.lean`.
-/
