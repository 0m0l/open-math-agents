import OMAReductions.R_oeis_a108068_R3_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

namespace ErdosSquare

open Finset

/-! ## Section 1: Small k, ascFactorial product, and Bertrand (n ≤ k) -/

lemma ascFactorial_eq_prod (n k : ℕ) :
    n.ascFactorial k = ∏ i ∈ range k, (n + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

lemma ascFactorial_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < n.ascFactorial k := by
  rw [ascFactorial_eq_prod]
  exact Finset.prod_pos fun i _ => by omega

lemma not_isSquare_between {a b : ℕ} (h1 : a ^ 2 < b) (h2 : b < (a + 1) ^ 2) :
    ¬ IsSquare b := by
  rintro ⟨r, hr⟩
  have hsq : b = r ^ 2 := by simpa [pow_two] using hr
  rw [hsq] at h1 h2
  have ha : a < r := by nlinarith
  have hb : r < a + 1 := by nlinarith
  omega

lemma even_factorization_of_isSquare {N : ℕ} (hsq : IsSquare N) (p : ℕ) :
    Even (N.factorization p) := by
  rcases hsq with ⟨r, rfl⟩
  by_cases hr : r = 0
  · simp [hr]
  · rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨r.factorization p, rfl⟩

lemma isSquare_of_even_factorization {N : ℕ} (hN : N ≠ 0)
    (heven : ∀ p, Even (N.factorization p)) : IsSquare N := by
  let r := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / 2)
  refine ⟨r, ?_⟩
  rw [← pow_two]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
  rw [Finsupp.prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul]
  obtain ⟨t, ht⟩ := heven p
  congr 1
  omega

lemma isSquare_right_of_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) (hsq : IsSquare (a * b)) : IsSquare b := by
  apply isSquare_of_even_factorization hb
  intro p
  have hev := even_factorization_of_isSquare hsq p
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at hev
  by_cases hp : p.Prime
  · by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa h)
      rw [Nat.factorization_eq_zero_of_not_dvd hpb]
      exact ⟨0, rfl⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa, zero_add] at hev
      exact hev
  · rw [Nat.factorization_eq_zero_of_not_prime b hp]
    exact ⟨0, rfl⟩

lemma case_k2 (m : ℕ) : ¬ IsSquare ((m + 1).ascFactorial 2) := by
  rw [ascFactorial_eq_prod]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero]
  exact not_isSquare_between (a := m + 1) (by nlinarith) (by nlinarith)

lemma case_k3 (m : ℕ) : ¬ IsSquare ((m + 1).ascFactorial 3) := by
  rw [ascFactorial_eq_prod]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero]
  intro hsq
  have hprod : (m + 1) * (m + 1 + 1) * (m + 1 + 2) = (m + 2) * ((m + 1) * (m + 3)) := by ring
  rw [hprod] at hsq
  have hcop : Nat.Coprime (m + 2) ((m + 1) * (m + 3)) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (m + 2) ((m + 1) * (m + 3)) ∣ m + 2 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (m + 2) ((m + 1) * (m + 3)) ∣ (m + 1) * (m + 3) := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (m + 2) ((m + 1) * (m + 3)) ∣ (m + 2) * (m + 2) := dvd_mul_of_dvd_left hd1 _
    have heq : (m + 2) * (m + 2) = (m + 1) * (m + 3) + 1 := by ring
    rw [heq] at hd3
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp hd3)
  have hsq2 := isSquare_right_of_mul_coprime (by omega) (by positivity) hcop hsq
  exact not_isSquare_between (a := m + 1) (by nlinarith) (by nlinarith) hsq2

lemma case_k4 (m : ℕ) : ¬ IsSquare ((m + 1).ascFactorial 4) := by
  rw [ascFactorial_eq_prod]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, add_zero]
  have hprod : (m + 1) * (m + 1 + 1) * (m + 1 + 2) * (m + 1 + 3) + 1 = (m ^ 2 + 5 * m + 5) ^ 2 := by ring
  exact not_isSquare_between (a := m ^ 2 + 5 * m + 4) (by nlinarith) (by nlinarith)

lemma prime_not_in_range_of_isSquare {n k p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hlo : n ≤ p) (hhi : p < n + k) (h2p : n + k ≤ 2 * p) :
    ¬ IsSquare (n.ascFactorial k) := by
  intro hsq
  have heven := even_factorization_of_isSquare hsq p
  rw [ascFactorial_eq_prod] at heven
  have hnz : ∀ i ∈ range k, n + i ≠ 0 := fun i _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply] at heven
  have hmem : p - n ∈ range k := mem_range.mpr (by omega)
  have hsum : ∑ i ∈ range k, (n + i).factorization p = (n + (p - n)).factorization p := by
    apply Finset.sum_eq_single (p - n)
    · intro i hi hne
      have hi' := mem_range.mp hi
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      obtain ⟨c, hc⟩ := hd
      have hc2 : 2 ≤ c := by
        by_contra h
        interval_cases c
        · omega
        · simp at hc; omega
      have : 2 * p ≤ n + i := by nlinarith
      omega
    · intro h; exact absurd hmem h
  rw [hsum, show n + (p - n) = p by omega, hp.factorization_self] at heven
  exact (by decide : ¬ Even 1) heven

lemma case_n_le_k {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (hle : n ≤ k) :
    ¬ IsSquare (n.ascFactorial k) := by
  let N := n + k - 1
  have hhalf : N / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hgt, hle2⟩ := Nat.exists_prime_lt_and_le_two_mul (N / 2) hhalf
  exact prime_not_in_range_of_isSquare hn hp (by omega) (by omega) (by omega)

/-! ## Section 2: Primorial bound (prod_{p <= x} p)^5 <= 480^x and prime in (2m, 3m] -/

def primorial (x : ℕ) : ℕ :=
  ∏ p ∈ (range (x + 1)).filter Nat.Prime, p

lemma choose_mul_pow_le_add_pow (a b n k : ℕ) (hk : k ≤ n) :
    n.choose k * a ^ k * b ^ (n - k) ≤ (a + b) ^ n := by
  rw [add_pow]
  have hmem : k ∈ range (n + 1) := mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun m => a ^ m * b ^ (n - m) * n.choose m)
    (fun _ _ => Nat.zero_le _) hmem
  calc n.choose k * a ^ k * b ^ (n - k)
      = a ^ k * b ^ (n - k) * n.choose k := by ring
    _ ≤ _ := hle

lemma multinomial_bound (r : ℕ) :
    (6 * r).choose (3 * r) * (3 * r).choose r ≤ 432 ^ r := by
  have h1 : (6 * r).choose (3 * r) ≤ 64 ^ r := by
    have h := choose_mul_pow_le_add_pow 1 1 (6 * r) (3 * r) (by omega)
    simp only [one_pow, mul_one] at h
    calc (6 * r).choose (3 * r) ≤ (1 + 1) ^ (6 * r) := h
      _ = (2 ^ 6) ^ r := by rw [pow_mul]
      _ = 64 ^ r := by norm_num
  have h2 : (3 * r).choose r * 4 ^ r ≤ 27 ^ r := by
    have h := choose_mul_pow_le_add_pow 1 2 (3 * r) r (by omega)
    simp only [one_pow, mul_one, show 3 * r - r = 2 * r by omega] at h
    calc (3 * r).choose r * 4 ^ r
        = (3 * r).choose r * (2 ^ 2) ^ r := by norm_num
      _ = (3 * r).choose r * 2 ^ (2 * r) := by rw [← pow_mul]
      _ ≤ (1 + 2) ^ (3 * r) := h
      _ = (3 ^ 3) ^ r := by rw [pow_mul]
      _ = 27 ^ r := by norm_num
  have h3 : (6 * r).choose (3 * r) * (3 * r).choose r * 4 ^ r ≤ 432 ^ r * 4 ^ r := by
    calc (6 * r).choose (3 * r) * (3 * r).choose r * 4 ^ r
        = (6 * r).choose (3 * r) * ((3 * r).choose r * 4 ^ r) := by ring
      _ ≤ 64 ^ r * 27 ^ r := Nat.mul_le_mul h1 h2
      _ = (64 * 27) ^ r := by rw [← mul_pow]
      _ = (432 * 4) ^ r := by norm_num
      _ = 432 ^ r * 4 ^ r := by rw [mul_pow]
  exact Nat.le_of_mul_le_mul_right h3 (pow_pos (by decide) r)

lemma factorization_factorial_eq {n p b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) :
    n.factorial.factorization p = ∑ i ∈ Ico 1 b, n / p ^ i := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, padicValNat_factorial hb]

lemma prime_dvd_multinomial {r p : ℕ} (hp : p.Prime) (hlo : r < p) (hhi : p ≤ 6 * r) :
    p ∣ (6 * r).choose (3 * r) * (3 * r).choose r := by
  have heq : (6 * r).choose (3 * r) * (3 * r).choose r * ((3 * r).factorial * (2 * r).factorial * r.factorial) =
      (6 * r).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 * r ≤ 6 * r by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 3 * r by omega)
    rw [show 6 * r - 3 * r = 3 * r by omega] at h1
    rw [show 3 * r - r = 2 * r by omega] at h2
    calc (6 * r).choose (3 * r) * (3 * r).choose r * ((3 * r).factorial * (2 * r).factorial * r.factorial)
        = (6 * r).choose (3 * r) * ((3 * r).choose r * r.factorial * (2 * r).factorial) * (3 * r).factorial := by ring
      _ = (6 * r).choose (3 * r) * (3 * r).factorial * (3 * r).factorial := by rw [h2]
      _ = (6 * r).factorial := h1
  have hnzM : (6 * r).choose (3 * r) * (3 * r).choose r ≠ 0 :=
    mul_ne_zero (Nat.choose_pos (by omega)).ne' (Nat.choose_pos (by omega)).ne'
  have hnzD : (3 * r).factorial * (2 * r).factorial * r.factorial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)
  have hfac := congrArg (fun x => x.factorization p) heq
  rw [Nat.factorization_mul hnzM hnzD,
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hfac
  simp only [Finsupp.add_apply] at hfac
  let b := Nat.log p (6 * r) + 1
  have hb6 : Nat.log p (6 * r) < b := Nat.lt_succ_self _
  have hb3 : Nat.log p (3 * r) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  have hb2 : Nat.log p (2 * r) < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  have hb1 : Nat.log p r < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb6
  have hb_ge2 : 1 < b := by
    have : 1 ≤ Nat.log p (6 * r) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hhi)
    omega
  have hlt : (3 * r).factorial.factorization p + (2 * r).factorial.factorization p + r.factorial.factorization p <
      (6 * r).factorial.factorization p := by
    rw [factorization_factorial_eq hp hb6, factorization_factorial_eq hp hb3,
      factorization_factorial_eq hp hb2, factorization_factorial_eq hp hb1,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum ?_ ⟨1, mem_Ico.mpr ⟨le_rfl, hb_ge2⟩, ?_⟩
    · intro i _
      have h1 := Nat.div_add_div_le_add_div (x := 3 * r) (y := 2 * r) (z := p ^ i)
      have h2 := Nat.div_add_div_le_add_div (x := 3 * r + 2 * r) (y := r) (z := p ^ i)
      have h3 : 3 * r + 2 * r + r = 6 * r := by ring
      rw [h3] at h2
      omega
    · simp only [pow_one]
      have h0 : r / p = 0 := Nat.div_eq_of_lt hlo
      have hlt6 : 6 * r / p < 6 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      have hge1 : 1 ≤ 6 * r / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h6 : 3 * r / p + 2 * r / p < 6 * r / p := by
        have hq6 := Nat.div_add_mod (6 * r) p
        have hm6 := Nat.mod_lt (6 * r) hp.pos
        have h3le : ∀ a, 3 * r < a * p → 3 * r / p < a := fun a ha =>
          (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [mul_comm] using ha)
        have h2le : ∀ a, 2 * r < a * p → 2 * r / p < a := fun a ha =>
          (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [mul_comm] using ha)
        interval_cases hq : 6 * r / p
        · have := h3le 1 (by omega); have := h2le 1 (by omega); omega
        · have := h3le 2 (by omega); have := h2le 1 (by omega); omega
        · have := h3le 2 (by omega); have := h2le 2 (by omega); omega
        · have := h3le 3 (by omega); have := h2le 2 (by omega); omega
        · have := h3le 3 (by omega); have := h2le 3 (by omega); omega
      omega
  exact (hp.dvd_iff_one_le_factorization hnzM).mpr (by omega)

lemma prod_primes_Ioc_le_multinomial (r : ℕ) :
    ∏ p ∈ (Ioc r (6 * r)).filter Nat.Prime, p ≤ 432 ^ r := by
  have hdvd : (∏ p ∈ (Ioc r (6 * r)).filter Nat.Prime, p) ∣ (6 * r).choose (3 * r) * (3 * r).choose r := by
    refine Finset.prod_primes_dvd _ ?_ ?_
    · intro p hp; exact (mem_filter.mp hp).2.prime
    · intro p hp
      obtain ⟨hIoc, hp'⟩ := mem_filter.mp hp
      exact prime_dvd_multinomial hp' (mem_Ioc.mp hIoc).1 (mem_Ioc.mp hIoc).2
  have hpos : 0 < (6 * r).choose (3 * r) * (3 * r).choose r :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  exact (Nat.le_of_dvd hpos hdvd).trans (multinomial_bound r)

lemma step_480 (n : ℕ) (hn : 126 ≤ n) : (6 * n + 5) ^ 2 * 432 ^ n ≤ 480 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (6 * (k + 1) + 5) ^ 2 * 432 ≤ (6 * k + 5) ^ 2 * 480 := by nlinarith
    calc (6 * (k + 1) + 5) ^ 2 * 432 ^ (k + 1)
        = (6 * (k + 1) + 5) ^ 2 * 432 * 432 ^ k := by rw [pow_succ]; ring
      _ ≤ (6 * k + 5) ^ 2 * 480 * 432 ^ k := Nat.mul_le_mul_right _ hstep
      _ = 480 * ((6 * k + 5) ^ 2 * 432 ^ k) := by ring
      _ ≤ 480 * 480 ^ k := Nat.mul_le_mul_left _ ih
      _ = 480 ^ (k + 1) := by rw [pow_succ']

private def noDivUpTo (x : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 1 => if x % (d + 1) == 0 then false else noDivUpTo x d

private def isPrimeFast (x : ℕ) : Bool :=
  if x < 2 then false
  else noDivUpTo x (min (x - 1) 29)

private lemma noDivUpTo_of_prime {x : ℕ} (hx : x.Prime) : ∀ d < x, noDivUpTo x d = true
  | 0, _ => rfl
  | 1, _ => rfl
  | d + 2, hd => by
    change (if (x % (d + 2) == 0) = true then false else noDivUpTo x (d + 1)) = true
    have hnd : ¬ (d + 2) ∣ x := fun h => by
      rcases (Nat.dvd_prime hx).mp h with h1 | h2 <;> omega
    have hmod : (x % (d + 2) == 0) = false := beq_false_of_ne (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    rw [hmod]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact noDivUpTo_of_prime hx (d + 1) (by omega)

private lemma isPrimeFast_of_prime {x : ℕ} (hx : x.Prime) : isPrimeFast x = true := by
  unfold isPrimeFast
  rw [if_neg (by have := hx.two_le; omega)]
  exact noDivUpTo_of_prime hx _ (by have := hx.two_le; omega)

private def checkPrimorial (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, x, curP, cur480 =>
    let curP' := if isPrimeFast x then curP * x else curP
    if curP' ^ 5 ≤ cur480 then
      if x + 1 ≥ limit then true
      else checkPrimorial limit fuel (x + 1) curP' (cur480 * 480)
    else false

private lemma primorial_succ (x : ℕ) :
    primorial (x + 1) = if Nat.Prime (x + 1) then primorial x * (x + 1) else primorial x := by
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert (by simp), mul_comm]
  · rfl

private lemma checkPrimorial_sound (limit fuel x curP cur480 : ℕ)
    (hcur : (if x = 0 then 1 else primorial (x - 1)) ≤ curP)
    (h480 : cur480 = 480 ^ x)
    (hfuel : limit ≤ x + fuel)
    (hok : checkPrimorial limit fuel x curP cur480 = true) :
    ∀ y, x ≤ y → y < limit → primorial y ^ 5 ≤ 480 ^ y := by
  induction fuel generalizing x curP cur480 with
  | zero => intro y hxy hyl; omega
  | succ fuel ih =>
    unfold checkPrimorial at hok
    dsimp only at hok
    set curP' := if isPrimeFast x then curP * x else curP
    have hleP : primorial x ≤ curP' := by
      dsimp only [curP']
      cases x with
      | zero =>
        have h0 : primorial 0 = 1 := by decide
        rw [h0]
        simp only [isPrimeFast, Nat.zero_lt_two, ↓reduceIte]
        simpa using hcur
      | succ x' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hcur
        rw [primorial_succ]
        split_ifs with hp hf
        · exact Nat.mul_le_mul_right _ hcur
        · exact absurd (isPrimeFast_of_prime hp) hf
        · exact hcur.trans (Nat.le_mul_of_pos_right _ (by omega))
        · exact hcur
    rw [h480] at hok
    by_cases hle : curP' ^ 5 ≤ 480 ^ x
    · rw [if_pos hle] at hok
      by_cases hdone : x + 1 ≥ limit
      · intro y hxy hyl
        have : y = x := by omega
        subst this
        exact (Nat.pow_le_pow_left hleP 5).trans hle
      · rw [if_neg hdone] at hok
        intro y hxy hyl
        by_cases hy : y = x
        · subst hy
          exact (Nat.pow_le_pow_left hleP 5).trans hle
        · exact ih (x + 1) curP' (480 ^ x * 480) (by simpa using hleP) (by rw [pow_succ])
            (by omega) hok y (by omega) hyl
    · rw [if_neg hle] at hok
      exact absurd hok Bool.false_ne_true

set_option maxRecDepth 4096 in
private lemma primorial_small : ∀ x < 756, primorial x ^ 5 ≤ 480 ^ x := by
  have hcheck : checkPrimorial 756 756 0 1 1 = true := by decide +kernel
  intro x hx
  exact checkPrimorial_sound 756 756 0 1 1 (by simp) (by simp) (by omega) hcheck x (Nat.zero_le _) hx

lemma primorial_pow_five_le (x : ℕ) : primorial x ^ 5 ≤ 480 ^ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 756
    · exact primorial_small x hx
    let n := x / 6
    have hn : 126 ≤ n := by omega
    have hnx : n < x := by omega
    have hsplit : primorial x = primorial n *
        (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, p) *
        (∏ p ∈ (Ioc (6 * n) x).filter Nat.Prime, p) := by
      unfold primorial
      have h1 : (range (x + 1)).filter Nat.Prime =
          ((range (n + 1)).filter Nat.Prime ∪ (Ioc n (6 * n)).filter Nat.Prime) ∪
          (Ioc (6 * n) x).filter Nat.Prime := by
        ext p; simp only [mem_union, mem_filter, mem_range, mem_Ioc]
        constructor
        · intro ⟨hp1, hp2⟩
          by_cases h1 : p ≤ n
          · left; left; exact ⟨by omega, hp2⟩
          · by_cases h2 : p ≤ 6 * n
            · left; right; exact ⟨⟨by omega, h2⟩, hp2⟩
            · right; exact ⟨⟨by omega, by omega⟩, hp2⟩
        · rintro ((⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩) | ⟨⟨_, h1⟩, h2⟩) <;> exact ⟨by omega, h2⟩
      rw [h1, Finset.prod_union, Finset.prod_union]
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        have := (mem_filter.mp hp1).1
        have := (mem_filter.mp hp2).1
        simp only [mem_range, mem_Ioc] at *
        omega
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_union, mem_filter, mem_range, mem_Ioc] at hp1 hp2
        omega
    have htail : ∏ p ∈ (Ioc (6 * n) x).filter Nat.Prime, p ≤ (6 * n + 5) ^ 2 := by
      have hsub : (Ioc (6 * n) x).filter Nat.Prime ⊆ {6 * n + 1, 6 * n + 5} := by
        intro p hp
        obtain ⟨hIoc, hp'⟩ := mem_filter.mp hp
        have hlo := (mem_Ioc.mp hIoc).1
        have hhi := (mem_Ioc.mp hIoc).2
        have hxle : x ≤ 6 * n + 5 := by omega
        have hp_gt3 : 3 < p := by omega
        have h2 : p % 2 ≠ 0 := fun h => by
          have := (Nat.dvd_prime hp').mp (Nat.dvd_of_mod_eq_zero h)
          omega
        have h3 : p % 3 ≠ 0 := fun h => by
          have := (Nat.dvd_prime hp').mp (Nat.dvd_of_mod_eq_zero h)
          omega
        simp only [mem_insert, mem_singleton]
        omega
      calc ∏ p ∈ (Ioc (6 * n) x).filter Nat.Prime, p
          ≤ ∏ p ∈ ({6 * n + 1, 6 * n + 5} : Finset ℕ), p :=
            Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => by
              simp only [mem_insert, mem_singleton] at hp; omega
        _ = (6 * n + 1) * (6 * n + 5) := by
            rw [Finset.prod_pair (by omega)]
        _ ≤ (6 * n + 5) ^ 2 := by nlinarith
    have h1 := ih n hnx
    have h2 := prod_primes_Ioc_le_multinomial n
    have hstep := step_480 n hn
    calc primorial x ^ 5
        = primorial n ^ 5 * (∏ p ∈ (Ioc n (6 * n)).filter Nat.Prime, p) ^ 5 *
            (∏ p ∈ (Ioc (6 * n) x).filter Nat.Prime, p) ^ 5 := by rw [hsplit]; ring
      _ ≤ 480 ^ n * (432 ^ n) ^ 5 * ((6 * n + 5) ^ 2) ^ 5 :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 5)) (Nat.pow_le_pow_left htail 5)
      _ = 480 ^ n * ((6 * n + 5) ^ 2 * 432 ^ n) ^ 5 := by ring
      _ ≤ 480 ^ n * (480 ^ n) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hstep 5)
      _ = 480 ^ (6 * n) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ 480 ^ x := Nat.pow_le_pow_right (by decide) (by omega)

/-! ## Section 2B: Binomial prime-power bound and prime in (2m, 3m] -/

lemma choose_factorization_le_log {N k p : ℕ} (_hN : 1 ≤ N) (hk : k ≤ N) (hp : p.Prime) :
    (N.choose k).factorization p ≤ Nat.log p N := by
  have heq := Nat.choose_mul_factorial_mul_factorial hk
  have hnzC : N.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hnz1 : k.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hnz2 : (N - k).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hfac := congrArg (fun x => x.factorization p) heq
  rw [Nat.factorization_mul (mul_ne_zero hnzC hnz1) hnz2, Nat.factorization_mul hnzC hnz1] at hfac
  simp only [Finsupp.add_apply] at hfac
  let b := Nat.log p N + 1
  have hbN : Nat.log p N < b := Nat.lt_succ_self _
  have hbk : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right hk) hbN
  have hbNk : Nat.log p (N - k) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le N k)) hbN
  rw [factorization_factorial_eq hp hbN, factorization_factorial_eq hp hbk,
    factorization_factorial_eq hp hbNk] at hfac
  have hsum_le : ∑ i ∈ Ico 1 b, (N / p ^ i) ≤
      ∑ i ∈ Ico 1 b, (k / p ^ i + (N - k) / p ^ i + 1) := by
    apply Finset.sum_le_sum
    intro i _
    have hq1 := Nat.div_add_mod k (p ^ i)
    have hq2 := Nat.div_add_mod (N - k) (p ^ i)
    have hq3 := Nat.div_add_mod N (p ^ i)
    have hp_pos : 0 < p ^ i := pow_pos hp.pos i
    have hm1 := Nat.mod_lt k hp_pos
    have hm2 := Nat.mod_lt (N - k) hp_pos
    have : N < p ^ i * (k / p ^ i + (N - k) / p ^ i + 2) := by
      have : k + (N - k) = N := Nat.add_sub_of_le hk
      nlinarith
    have hlt := (Nat.div_lt_iff_lt_mul hp_pos).mpr (by rw [mul_comm]; exact this)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsum_le
  omega

lemma choose_pow_factorization_le {N k p : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) (hp : p.Prime) :
    p ^ (N.choose k).factorization p ≤ N :=
  (Nat.pow_le_pow_right hp.pos (choose_factorization_le_log hN hk hp)).trans
    (Nat.pow_log_le_self p (by omega))

lemma choose_le_of_prime_bound {N k M : ℕ} (hN : 1 ≤ N) (hk : k ≤ N)
    (hmax : ∀ p, p.Prime → p ∣ N.choose k → p ≤ M) :
    N.choose k ≤ N ^ ((range (Nat.sqrt N + 1)).filter Nat.Prime).card * primorial M := by
  have hnz : N.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hnz]
  rw [Finsupp.prod]
  let S := (N.choose k).primeFactors
  have hsplit : ∏ p ∈ S, p ^ (N.choose k).factorization p =
      (∏ p ∈ S.filter (· ≤ Nat.sqrt N), p ^ (N.choose k).factorization p) *
      (∏ p ∈ S.filter (fun p => ¬ p ≤ Nat.sqrt N), p ^ (N.choose k).factorization p) :=
    (Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt N) _).symm
  change ∏ p ∈ S, p ^ (N.choose k).factorization p ≤ _
  rw [hsplit]
  apply Nat.mul_le_mul
  · have hsub : S.filter (· ≤ Nat.sqrt N) ⊆ (range (Nat.sqrt N + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hS, hle⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (Nat.mem_primeFactors.mp hS).1⟩
    calc ∏ p ∈ S.filter (· ≤ Nat.sqrt N), p ^ (N.choose k).factorization p
        ≤ ∏ _p ∈ S.filter (· ≤ Nat.sqrt N), N :=
          Finset.prod_le_prod' fun p hp =>
            choose_pow_factorization_le hN hk (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
      _ = N ^ (S.filter (· ≤ Nat.sqrt N)).card := by simp
      _ ≤ N ^ ((range (Nat.sqrt N + 1)).filter Nat.Prime).card :=
          Nat.pow_le_pow_right hN (Finset.card_le_card hsub)
  · have hsub : S.filter (fun p => ¬ p ≤ Nat.sqrt N) ⊆ (range (M + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hS, _⟩ := mem_filter.mp hp
      obtain ⟨hp', hdvd, _⟩ := Nat.mem_primeFactors.mp hS
      exact mem_filter.mpr ⟨mem_range.mpr (by have := hmax p hp' hdvd; omega), hp'⟩
    calc ∏ p ∈ S.filter (fun p => ¬ p ≤ Nat.sqrt N), p ^ (N.choose k).factorization p
        ≤ ∏ p ∈ S.filter (fun p => ¬ p ≤ Nat.sqrt N), p := by
          apply Finset.prod_le_prod'
          intro p hp
          obtain ⟨hS, hgt⟩ := mem_filter.mp hp
          have hp' := (Nat.mem_primeFactors.mp hS).1
          have hsq : N < p ^ 2 := by
            have := Nat.lt_succ_sqrt' N
            have : Nat.sqrt N + 1 ≤ p := by omega
            nlinarith
          have hlog : Nat.log p N ≤ 1 := by
            by_contra h
            have h2 : 2 ≤ Nat.log p N := by omega
            have := (Nat.pow_le_pow_right hp'.pos h2).trans (Nat.pow_log_le_self p (by omega))
            omega
          have hle1 := (choose_factorization_le_log hN hk hp').trans hlog
          calc p ^ (N.choose k).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp'.pos hle1
            _ = p := pow_one p
      _ ≤ primorial M :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
            (mem_filter.mp hp).2.pos

lemma prime_count_le_div_three (x : ℕ) :
    ((range (x + 1)).filter Nat.Prime).card ≤ x / 3 + 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 10
    · interval_cases x <;> decide
    · have hsplit : (range (x + 1)).filter Nat.Prime =
          (range (x - 6 + 1)).filter Nat.Prime ∪ (Ioc (x - 6) x).filter Nat.Prime := by
        ext p; simp only [mem_union, mem_filter, mem_range, mem_Ioc]
        constructor
        · intro ⟨h1, h2⟩
          by_cases h : p ≤ x - 6
          · left; exact ⟨by omega, h2⟩
          · right; exact ⟨⟨by omega, by omega⟩, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩) <;> exact ⟨by omega, h2⟩
      have hblock : ((Ioc (x - 6) x).filter Nat.Prime).card ≤ 2 := by
        have hsub2 : (Ioc (x - 6) x).filter Nat.Prime ⊆
            (Ioc (x - 6) x).filter (fun p => p % 6 = 1 ∨ p % 6 = 5) := by
          intro p hp
          obtain ⟨hI, hp'⟩ := mem_filter.mp hp
          have hlo := (mem_Ioc.mp hI).1
          refine mem_filter.mpr ⟨hI, ?_⟩
          have hm2 : p % 2 ≠ 0 := fun h => by
            have := (Nat.dvd_prime hp').mp (Nat.dvd_of_mod_eq_zero h); omega
          have hm3 : p % 3 ≠ 0 := fun h => by
            have := (Nat.dvd_prime hp').mp (Nat.dvd_of_mod_eq_zero h); omega
          omega
        have hbi : ((Ioc (x - 6) x).filter (fun p => p % 6 = 1 ∨ p % 6 = 5)).card ≤ 2 := by
          have hinj : Set.InjOn (fun p => p % 6) ((Ioc (x - 6) x).filter (fun p => p % 6 = 1 ∨ p % 6 = 5) : Set ℕ) := by
            intro a ha b hb hab
            have haI := mem_Ioc.mp (mem_filter.mp ha).1
            have hbI := mem_Ioc.mp (mem_filter.mp hb).1
            dsimp only at hab
            omega
          have himg : ((Ioc (x - 6) x).filter (fun p => p % 6 = 1 ∨ p % 6 = 5)).image (· % 6) ⊆ {1, 5} := by
            intro r hr
            obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
            rcases (mem_filter.mp hp).2 with h1 | h5
            · simp [h1]
            · simp [h5]
          calc _ = (((Ioc (x - 6) x).filter (fun p => p % 6 = 1 ∨ p % 6 = 5)).image (· % 6)).card :=
                (card_image_of_injOn hinj).symm
            _ ≤ ({1, 5} : Finset ℕ).card := card_le_card himg
            _ = 2 := by decide
        exact (card_le_card hsub2).trans hbi
      have hih := ih (x - 6) (by omega)
      rw [hsplit]
      have := card_union_le ((range (x - 6 + 1)).filter Nat.Prime) ((Ioc (x - 6) x).filter Nat.Prime)
      omega

lemma pow_27_le_choose_3m (m : ℕ) :
    27 ^ m ≤ (3 * m + 1) * (3 * m).choose m * 4 ^ m := by
  have hsum : (1 + 2 : ℕ) ^ (3 * m) = ∑ j ∈ range (3 * m + 1), (3 * m).choose j * 2 ^ (3 * m - j) := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  have h27 : (1 + 2 : ℕ) ^ (3 * m) = 27 ^ m := by
    calc (1 + 2 : ℕ) ^ (3 * m) = (3 ^ 3) ^ m := by rw [pow_mul]
      _ = 27 ^ m := by norm_num
  have hmax : ∀ j ∈ range (3 * m + 1),
      (3 * m).choose j * 2 ^ (3 * m - j) ≤ (3 * m).choose m * 2 ^ (2 * m) := by
    have hinc : ∀ j, j < m → (3 * m).choose j * 2 ^ (3 * m - j) ≤
        (3 * m).choose (j + 1) * 2 ^ (3 * m - (j + 1)) := by
      intro j hj
      have hrec : (3 * m).choose (j + 1) * (j + 1) = (3 * m).choose j * (3 * m - j) := by
        have := Nat.choose_succ_right_eq (3 * m) j
        linarith
      have hpow : 2 ^ (3 * m - j) = 2 * 2 ^ (3 * m - (j + 1)) := by
        rw [show 3 * m - j = (3 * m - (j + 1)) + 1 by omega, pow_succ']
      rw [hpow]
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j + 1)
      calc (3 * m).choose j * (2 * 2 ^ (3 * m - (j + 1))) * (j + 1)
          = (3 * m).choose j * (2 * (j + 1)) * 2 ^ (3 * m - (j + 1)) := by ring
        _ ≤ (3 * m).choose j * (3 * m - j) * 2 ^ (3 * m - (j + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = (3 * m).choose (j + 1) * (j + 1) * 2 ^ (3 * m - (j + 1)) := by rw [← hrec]
        _ = (3 * m).choose (j + 1) * 2 ^ (3 * m - (j + 1)) * (j + 1) := by ring
    have hdec : ∀ j, m ≤ j → j < 3 * m → (3 * m).choose (j + 1) * 2 ^ (3 * m - (j + 1)) ≤
        (3 * m).choose j * 2 ^ (3 * m - j) := by
      intro j hmj hj
      have hrec : (3 * m).choose (j + 1) * (j + 1) = (3 * m).choose j * (3 * m - j) := by
        have := Nat.choose_succ_right_eq (3 * m) j
        linarith
      have hpow : 2 ^ (3 * m - j) = 2 * 2 ^ (3 * m - (j + 1)) := by
        rw [show 3 * m - j = (3 * m - (j + 1)) + 1 by omega, pow_succ']
      rw [hpow]
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < j + 1)
      calc (3 * m).choose (j + 1) * 2 ^ (3 * m - (j + 1)) * (j + 1)
          = (3 * m).choose (j + 1) * (j + 1) * 2 ^ (3 * m - (j + 1)) := by ring
        _ = (3 * m).choose j * (3 * m - j) * 2 ^ (3 * m - (j + 1)) := by rw [hrec]
        _ ≤ (3 * m).choose j * (2 * (j + 1)) * 2 ^ (3 * m - (j + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = (3 * m).choose j * (2 * 2 ^ (3 * m - (j + 1))) * (j + 1) := by ring
    intro j hj
    have hj' := mem_range.mp hj
    rcases le_or_gt j m with hle | hgt
    · have : ∀ d, j + d ≤ m → (3 * m).choose j * 2 ^ (3 * m - j) ≤
          (3 * m).choose (j + d) * 2 ^ (3 * m - (j + d)) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          exact (ih (by omega)).trans (hinc (j + d) (by omega))
      have h := this (m - j) (by omega)
      rwa [Nat.add_sub_of_le hle, show 3 * m - m = 2 * m by omega] at h
    · have : ∀ d, m + d ≤ 3 * m → (3 * m).choose (m + d) * 2 ^ (3 * m - (m + d)) ≤
          (3 * m).choose m * 2 ^ (2 * m) := by
        intro d; induction d with
        | zero => intro _; simp [show 3 * m - m = 2 * m by omega]
        | succ d ih =>
          intro hd
          exact (hdec (m + d) (by omega) (by omega)).trans (ih (by omega))
      have h := this (j - m) (by omega)
      rwa [Nat.add_sub_of_le hgt.le] at h
  have hle : 27 ^ m ≤ (3 * m + 1) * ((3 * m).choose m * 2 ^ (2 * m)) := by
    rw [← h27, hsum]
    simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hmax
  calc 27 ^ m ≤ (3 * m + 1) * ((3 * m).choose m * 2 ^ (2 * m)) := hle
    _ = (3 * m + 1) * (3 * m).choose m * (2 ^ 2) ^ m := by rw [pow_mul]; ring
    _ = (3 * m + 1) * (3 * m).choose m * 4 ^ m := by norm_num

lemma sq_succ_le_pow_1055 (t : ℕ) (ht : 209 ≤ t) :
    (t + 1) ^ 2 * 1000 ^ t ≤ 1055 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 2 * 1000 ≤ (k + 1) ^ 2 * 1055 := by nlinarith
    calc (k + 1 + 1) ^ 2 * 1000 ^ (k + 1)
        = (k + 2) ^ 2 * 1000 * 1000 ^ k := by rw [pow_succ]; ring
      _ ≤ (k + 1) ^ 2 * 1055 * 1000 ^ k := Nat.mul_le_mul_right _ hstep
      _ = 1055 * ((k + 1) ^ 2 * 1000 ^ k) := by ring
      _ ≤ 1055 * 1055 ^ k := Nat.mul_le_mul_left _ ih
      _ = 1055 ^ (k + 1) := by rw [pow_succ']

lemma prime_in_2m_3m_large {m : ℕ} (hm : 15000 ≤ m) :
    ∃ p, p.Prime ∧ 2 * m < p ∧ p ≤ 3 * m := by
  by_contra hnone
  push Not at hnone
  have hmax : ∀ p, p.Prime → p ∣ (3 * m).choose m → p ≤ 3 * m / 2 := by
    intro p hp hdvd
    have hle3m : p ≤ 3 * m := by
      have hfac : p ∣ (3 * m).factorial :=
        hdvd.trans ⟨m.factorial * (3 * m - m).factorial, by
          have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
          linarith⟩
      exact hp.dvd_factorial.mp hfac
    have hle2m : p ≤ 2 * m := by
      by_contra h
      exact absurd hle3m (not_le_of_gt (hnone p hp (by omega)))
    by_contra hgt
    -- Here 3*m/2 < p <= 2*m, so ⌊3m/p⌋ = 1, ⌊m/p⌋ = 0, ⌊2m/p⌋ = 1, so v_p(C(3m, m)) = 0!
    have heq := Nat.choose_mul_factorial_mul_factorial (show m ≤ 3 * m by omega)
    rw [show 3 * m - m = 2 * m by omega] at heq
    have hnzC : (3 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hfac := congrArg (fun x => x.factorization p) heq
    rw [Nat.factorization_mul (mul_ne_zero hnzC (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      Nat.factorization_mul hnzC (Nat.factorial_ne_zero _)] at hfac
    simp only [Finsupp.add_apply] at hfac
    have hp2 : 3 * m < p ^ 2 := by
      have : 3 * m / 2 < p := by omega
      have : 3 * m < 2 * p := by omega
      nlinarith
    have hlog3 : Nat.log p (3 * m) < 2 := Nat.log_lt_of_lt_pow (by omega) hp2
    have hlog2 : Nat.log p (2 * m) < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    have hlog1 : Nat.log p m < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    rw [factorization_factorial_eq hp hlog3, factorization_factorial_eq hp hlog2,
      factorization_factorial_eq hp hlog1] at hfac
    have hIco : Ico 1 2 = {1} := by decide
    simp only [hIco, Finset.sum_singleton, pow_one] at hfac
    have hd3 : 3 * m / p = 1 := by
      have h1 : 1 ≤ 3 * m / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h2 : 3 * m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    have hd2 : 2 * m / p = 1 := by
      have h1 : 1 ≤ 2 * m / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      have h2 : 2 * m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
      omega
    have hd1 : m / p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hd3, hd2, hd1] at hfac
    have hzero : ((3 * m).choose m).factorization p = 0 := by omega
    have hpos := (hp.dvd_iff_one_le_factorization hnzC).mp hdvd
    omega
  have hC := choose_le_of_prime_bound (by omega : 1 ≤ 3 * m) (by omega : m ≤ 3 * m) hmax
  let t := Nat.sqrt (3 * m)
  have ht2 : t ^ 2 ≤ 3 * m := Nat.sqrt_le' (3 * m)
  have h3m_lt : 3 * m < (t + 1) ^ 2 := Nat.lt_succ_sqrt' (3 * m)
  have ht_ge : 209 ≤ t := by
    by_contra h
    have : t + 1 ≤ 209 := by omega
    nlinarith
  have hpi : ((range (t + 1)).filter Nat.Prime).card ≤ t / 3 + 2 := prime_count_le_div_three t
  have hC1 : (3 * m).choose m ≤ (3 * m) ^ (t / 3 + 2) * primorial (3 * m / 2) :=
    hC.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi))
  have h27 := pow_27_le_choose_3m m
  have hbound : 27 ^ m ≤ (3 * m + 1) * (3 * m) ^ (t / 3 + 2) * primorial (3 * m / 2) * 4 ^ m := by
    calc 27 ^ m ≤ (3 * m + 1) * (3 * m).choose m * 4 ^ m := h27
      _ ≤ (3 * m + 1) * ((3 * m) ^ (t / 3 + 2) * primorial (3 * m / 2)) * 4 ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC1)
      _ = _ := by ring
  have hprim : primorial (3 * m / 2) ^ 10 ≤ 480 ^ (3 * m) := by
    have h5 := primorial_pow_five_le (3 * m / 2)
    calc primorial (3 * m / 2) ^ 10 = (primorial (3 * m / 2) ^ 5) ^ 2 := by rw [← pow_mul]
      _ ≤ (480 ^ (3 * m / 2)) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 480 ^ (2 * (3 * m / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 480 ^ (3 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow20 : 27 ^ (20 * m) ≤ ((3 * m + 1) ^ 20 * (3 * m) ^ (20 * (t / 3 + 2))) * 480 ^ (6 * m) * 4 ^ (20 * m) := by
    have h1 := Nat.pow_le_pow_left hbound 20
    have h2 : primorial (3 * m / 2) ^ 20 ≤ 480 ^ (6 * m) := by
      calc primorial (3 * m / 2) ^ 20 = (primorial (3 * m / 2) ^ 10) ^ 2 := by rw [← pow_mul]
        _ ≤ (480 ^ (3 * m)) ^ 2 := Nat.pow_le_pow_left hprim 2
        _ = 480 ^ (6 * m) := by rw [← pow_mul]; congr 1; ring
    calc 27 ^ (20 * m) = (27 ^ m) ^ 20 := by rw [← pow_mul, mul_comm]
      _ ≤ ((3 * m + 1) * (3 * m) ^ (t / 3 + 2) * primorial (3 * m / 2) * 4 ^ m) ^ 20 := h1
      _ = ((3 * m + 1) ^ 20 * (3 * m) ^ (20 * (t / 3 + 2))) * primorial (3 * m / 2) ^ 20 * 4 ^ (20 * m) := by
          simp only [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
  have h3m_le : 3 * m + 1 ≤ (t + 1) ^ 2 := by omega
  have h1055 := sq_succ_le_pow_1055 t ht_ge
  let E := 20 + 20 * (t / 3 + 2)
  have hE_le : E * t ≤ 21 * m := by
    -- E * t = 20 * (t/3) * t + 60 * t <= 20 * (3*m/3) + 60 * t = 20 * m + 60 * t <= 21 * m
    have h60 : 60 * t ≤ m := by
      have : (60 * t) ^ 2 ≤ m ^ 2 := by nlinarith
      nlinarith
    have ht3 : 3 * (t / 3) ≤ t := Nat.mul_div_le t 3
    have h20 : 20 * (t / 3) * t ≤ 20 * m := by nlinarith
    dsimp [E]
    nlinarith
  have hpoly : ((3 * m + 1) ^ 20 * (3 * m) ^ (20 * (t / 3 + 2))) * 1000 ^ (21 * m) ≤ 1055 ^ (21 * m) := by
    have h1 : (3 * m + 1) ^ 20 * (3 * m) ^ (20 * (t / 3 + 2)) ≤ ((t + 1) ^ 2) ^ E := by
      dsimp [E]
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h3m_le 20)
        (Nat.pow_le_pow_left (by omega : 3 * m ≤ (t + 1) ^ 2) _)
    have h2 : ((t + 1) ^ 2) ^ E * 1000 ^ (E * t) ≤ 1055 ^ (E * t) := by
      calc ((t + 1) ^ 2) ^ E * 1000 ^ (E * t)
          = ((t + 1) ^ 2) ^ E * (1000 ^ t) ^ E := by rw [mul_comm E t, pow_mul]
        _ = ((t + 1) ^ 2 * 1000 ^ t) ^ E := by rw [← mul_pow]
        _ ≤ (1055 ^ t) ^ E := Nat.pow_le_pow_left h1055 E
        _ = 1055 ^ (E * t) := by rw [← pow_mul, mul_comm]
    have h3 : 1000 ^ (21 * m - E * t) ≤ 1055 ^ (21 * m - E * t) :=
      Nat.pow_le_pow_left (by decide) _
    calc ((3 * m + 1) ^ 20 * (3 * m) ^ (20 * (t / 3 + 2))) * 1000 ^ (21 * m)
        ≤ ((t + 1) ^ 2) ^ E * 1000 ^ (E * t + (21 * m - E * t)) := by
          rw [Nat.add_sub_of_le hE_le]; exact Nat.mul_le_mul_right _ h1
      _ = (((t + 1) ^ 2) ^ E * 1000 ^ (E * t)) * 1000 ^ (21 * m - E * t) := by
          rw [pow_add]; ring
      _ ≤ 1055 ^ (E * t) * 1055 ^ (21 * m - E * t) := Nat.mul_le_mul h2 h3
      _ = 1055 ^ (21 * m) := by rw [← pow_add, Nat.add_sub_of_le hE_le]
  have hconst : 1055 ^ 21 * 480 ^ 6 * 4 ^ 20 < 27 ^ 20 * 1000 ^ 21 := by norm_num
  have hlt : (1055 ^ 21 * 480 ^ 6 * 4 ^ 20) ^ m < (27 ^ 20 * 1000 ^ 21) ^ m :=
    Nat.pow_lt_pow_left hconst (by omega)
  have hge : (27 ^ 20 * 1000 ^ 21) ^ m ≤ (1055 ^ 21 * 480 ^ 6 * 4 ^ 20) ^ m := by
    calc (27 ^ 20 * 1000 ^ 21) ^ m
        = 27 ^ (20 * m) * 1000 ^ (21 * m) := by simp only [mul_pow, ← pow_mul]
      _ ≤ (((3 * m + 1) ^ 20 * (3 * m) ^ (20 * (t / 3 + 2))) * 480 ^ (6 * m) * 4 ^ (20 * m)) * 1000 ^ (21 * m) :=
          Nat.mul_le_mul_right _ hpow20
      _ = (((3 * m + 1) ^ 20 * (3 * m) ^ (20 * (t / 3 + 2))) * 1000 ^ (21 * m)) * 480 ^ (6 * m) * 4 ^ (20 * m) := by ring
      _ ≤ 1055 ^ (21 * m) * 480 ^ (6 * m) * 4 ^ (20 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpoly)
      _ = (1055 ^ 21 * 480 ^ 6 * 4 ^ 20) ^ m := by simp only [mul_pow, ← pow_mul]
  omega

private def ladder23 : List ℕ :=
  [5, 7, 11, 17, 23, 31, 47, 71, 107, 157, 233, 349, 523, 773, 1153,
   1723, 2579, 3863, 5791, 8681, 13009, 19507, 29251, 43867]

private lemma ladder23_prime : ∀ p ∈ ladder23, p.Prime := by
  intro p hp
  simp only [ladder23, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ladder23_cover {m : ℕ} (hm1 : 2 ≤ m) (hm2 : m < 15000) :
    ∃ p ∈ ladder23, 2 * m < p ∧ p ≤ 3 * m := by
  have hstep : ∀ p q, p ∈ ladder23 → q ∈ ladder23 → False → False := fun _ _ _ _ h => h
  -- Direct case split on 2 * m against the 24 ladder primes:
  by_cases h0 : 2 * m < 5; · exact ⟨5, by simp [ladder23], h0, by omega⟩
  by_cases h1 : 2 * m < 7; · exact ⟨7, by simp [ladder23], h1, by omega⟩
  by_cases h2 : 2 * m < 11; · exact ⟨11, by simp [ladder23], h2, by omega⟩
  by_cases h3 : 2 * m < 17; · exact ⟨17, by simp [ladder23], h3, by omega⟩
  by_cases h4 : 2 * m < 23; · exact ⟨23, by simp [ladder23], h4, by omega⟩
  by_cases h5 : 2 * m < 31; · exact ⟨31, by simp [ladder23], h5, by omega⟩
  by_cases h6 : 2 * m < 47; · exact ⟨47, by simp [ladder23], h6, by omega⟩
  by_cases h7 : 2 * m < 71; · exact ⟨71, by simp [ladder23], h7, by omega⟩
  by_cases h8 : 2 * m < 107; · exact ⟨107, by simp [ladder23], h8, by omega⟩
  by_cases h9 : 2 * m < 157; · exact ⟨157, by simp [ladder23], h9, by omega⟩
  by_cases h10 : 2 * m < 233; · exact ⟨233, by simp [ladder23], h10, by omega⟩
  by_cases h11 : 2 * m < 349; · exact ⟨349, by simp [ladder23], h11, by omega⟩
  by_cases h12 : 2 * m < 523; · exact ⟨523, by simp [ladder23], h12, by omega⟩
  by_cases h13 : 2 * m < 773; · exact ⟨773, by simp [ladder23], h13, by omega⟩
  by_cases h14 : 2 * m < 1153; · exact ⟨1153, by simp [ladder23], h14, by omega⟩
  by_cases h15 : 2 * m < 1723; · exact ⟨1723, by simp [ladder23], h15, by omega⟩
  by_cases h16 : 2 * m < 2579; · exact ⟨2579, by simp [ladder23], h16, by omega⟩
  by_cases h17 : 2 * m < 3863; · exact ⟨3863, by simp [ladder23], h17, by omega⟩
  by_cases h18 : 2 * m < 5791; · exact ⟨5791, by simp [ladder23], h18, by omega⟩
  by_cases h19 : 2 * m < 8681; · exact ⟨8681, by simp [ladder23], h19, by omega⟩
  by_cases h20 : 2 * m < 13009; · exact ⟨13009, by simp [ladder23], h20, by omega⟩
  by_cases h21 : 2 * m < 19507; · exact ⟨19507, by simp [ladder23], h21, by omega⟩
  by_cases h22 : 2 * m < 29251; · exact ⟨29251, by simp [ladder23], h22, by omega⟩
  exact ⟨43867, by simp [ladder23], by omega, by omega⟩

lemma prime_in_2m_3m {m : ℕ} (hm : 2 ≤ m) :
    ∃ p, p.Prime ∧ 2 * m < p ∧ p ≤ 3 * m := by
  by_cases h : m < 15000
  · obtain ⟨p, hp, hlo, hhi⟩ := ladder23_cover hm h
    exact ⟨p, ladder23_prime p hp, hlo, hhi⟩
  · exact prime_in_2m_3m_large (by omega)

/-! ## Section 3: Sylvester-Schur and reduction to n > k^2 -/

lemma descFactorial_eq_prod (N k : ℕ) :
    N.descFactorial k = ∏ j ∈ range k, (N - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

lemma factorial_eq_prod_sub (k : ℕ) :
    k.factorial = ∏ j ∈ range k, (k - j) := by
  rw [← descFactorial_eq_prod, Nat.descFactorial_self]

lemma pow_le_choose_mul_pow {N k : ℕ} (hk : k ≤ N) :
    N ^ k ≤ k ^ k * N.choose k := by
  have h1 : N ^ k * k.factorial ≤ k ^ k * (N.choose k * k.factorial) := by
    rw [mul_comm (N.choose k), ← Nat.descFactorial_eq_factorial_mul_choose,
      descFactorial_eq_prod, factorial_eq_prod_sub]
    calc N ^ k * ∏ j ∈ range k, (k - j)
        = (∏ _j ∈ range k, N) * ∏ j ∈ range k, (k - j) := by simp
      _ = ∏ j ∈ range k, (N * (k - j)) := by rw [← Finset.prod_mul_distrib]
      _ ≤ ∏ j ∈ range k, (k * (N - j)) := by
          apply Finset.prod_le_prod'
          intro j hj
          have hj' := mem_range.mp hj
          zify [show j ≤ k by omega, show j ≤ N by omega]
          nlinarith
      _ = (∏ _j ∈ range k, k) * ∏ j ∈ range k, (N - j) := by rw [Finset.prod_mul_distrib]
      _ = k ^ k * ∏ j ∈ range k, (N - j) := by simp
  exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using h1) (Nat.factorial_pos k)

lemma two_pow_mul_factorial_le (k : ℕ) : 2 ^ k * k.factorial ≤ (k + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbinom : 2 * (k + 1) ^ (k + 1) ≤ (k + 2) ^ (k + 1) := by
      have h := add_pow (k + 1) 1 (k + 1)
      rw [show k + 1 + 1 = k + 2 by omega] at h
      simp only [one_pow, mul_one] at h
      have hsub : ({k, k + 1} : Finset ℕ) ⊆ range (k + 2) := by
        intro x hx; simp only [mem_insert, mem_singleton, mem_range] at hx ⊢; omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun m => (k + 1) ^ m * (k + 1).choose m)
        hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (by omega)] at hle
      simp only [Nat.choose_self, Nat.choose_succ_self_right, mul_one] at hle
      rw [h]
      calc 2 * (k + 1) ^ (k + 1)
          = (k + 1) ^ k * (k + 1) + (k + 1) ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ _ := hle
    calc 2 ^ (k + 1) * (k + 1).factorial
        = 2 * (k + 1) * (2 ^ k * k.factorial) := by rw [pow_succ', Nat.factorial_succ]; ring
      _ ≤ 2 * (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = 2 * (k + 1) ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ (k + 2) ^ (k + 1) := hbinom

lemma choose_ge_pow_two_mul {N k : ℕ} (hk : k ≤ N) :
    (2 * (N - k + 1)) ^ k ≤ (k + 1) ^ k * N.choose k := by
  have h1 : (N - k + 1) ^ k ≤ N.choose k * k.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod]
    calc (N - k + 1) ^ k = ∏ _j ∈ range k, (N - k + 1) := by simp
      _ ≤ ∏ j ∈ range k, (N - j) := Finset.prod_le_prod' fun j hj => by
          have := mem_range.mp hj; omega
  calc (2 * (N - k + 1)) ^ k
      = 2 ^ k * (N - k + 1) ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (N.choose k * k.factorial) := Nat.mul_le_mul_left _ h1
    _ = (2 ^ k * k.factorial) * N.choose k := by ring
    _ ≤ (k + 1) ^ k * N.choose k := Nat.mul_le_mul_right _ (two_pow_mul_factorial_le k)

lemma sq_succ_le_pow_5_4 (t : ℕ) (ht : 32 ≤ t) :
    (t + 1) ^ 2 * 4 ^ t ≤ 5 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 2 * 4 ≤ (k + 1) ^ 2 * 5 := by nlinarith
    calc (k + 1 + 1) ^ 2 * 4 ^ (k + 1)
        = (k + 2) ^ 2 * 4 * 4 ^ k := by rw [pow_succ]; ring
      _ ≤ (k + 1) ^ 2 * 5 * 4 ^ k := Nat.mul_le_mul_right _ hstep
      _ = 5 * ((k + 1) ^ 2 * 4 ^ k) := by ring
      _ ≤ 5 * 5 ^ k := Nat.mul_le_mul_left _ ih
      _ = 5 ^ (k + 1) := by rw [pow_succ']

lemma sq_succ_le_pow_117 (t : ℕ) (ht : 52 ≤ t) :
    (t + 1) ^ 2 * 100 ^ t ≤ 117 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 2 * 100 ≤ (k + 1) ^ 2 * 117 := by nlinarith
    calc (k + 1 + 1) ^ 2 * 100 ^ (k + 1)
        = (k + 2) ^ 2 * 100 * 100 ^ k := by rw [pow_succ]; ring
      _ ≤ (k + 1) ^ 2 * 117 * 100 ^ k := Nat.mul_le_mul_right _ hstep
      _ = 117 * ((k + 1) ^ 2 * 100 ^ k) := by ring
      _ ≤ 117 * 117 ^ k := Nat.mul_le_mul_left _ ih
      _ = 117 ^ (k + 1) := by rw [pow_succ']

lemma dyadic_3b (b : ℕ) (hb : 14 ≤ b) :
    (25 * (b + 1)) ^ 6 < 500 * 33 ^ 6 * 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (25 * (k + 2)) ^ 6 ≤ 2 * (25 * (k + 1)) ^ 6 := by
      have : (k + 2) ^ 6 ≤ 2 * (k + 1) ^ 6 := by
        have h1 : (k + 2) * 15 ≤ 16 * (k + 1) := by omega
        have h2 : (k + 2) ^ 6 * 15 ^ 6 ≤ 16 ^ 6 * (k + 1) ^ 6 := by
          calc (k + 2) ^ 6 * 15 ^ 6 = ((k + 2) * 15) ^ 6 := by rw [mul_pow]
            _ ≤ (16 * (k + 1)) ^ 6 := Nat.pow_le_pow_left h1 6
            _ = 16 ^ 6 * (k + 1) ^ 6 := by rw [mul_pow]
        have h3 : 16 ^ 6 ≤ 2 * 15 ^ 6 := by norm_num
        have h4 : (k + 2) ^ 6 * 15 ^ 6 ≤ 2 * (k + 1) ^ 6 * 15 ^ 6 := by
          calc (k + 2) ^ 6 * 15 ^ 6 ≤ 16 ^ 6 * (k + 1) ^ 6 := h2
            _ ≤ 2 * 15 ^ 6 * (k + 1) ^ 6 := Nat.mul_le_mul_right _ h3
            _ = 2 * (k + 1) ^ 6 * 15 ^ 6 := by ring
        exact Nat.le_of_mul_le_mul_right h4 (by positivity)
      have hmul : (25 * (k + 2)) ^ 6 = 25 ^ 6 * (k + 2) ^ 6 := by rw [mul_pow]
      have hmul2 : (25 * (k + 1)) ^ 6 = 25 ^ 6 * (k + 1) ^ 6 := by rw [mul_pow]
      rw [hmul, hmul2]; nlinarith
    calc (25 * (k + 1 + 1)) ^ 6
        ≤ 2 * (25 * (k + 1)) ^ 6 := hstep
      _ < 2 * (500 * 33 ^ 6 * 2 ^ k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 500 * 33 ^ 6 * 2 ^ (k + 1) := by rw [pow_succ]; ring

lemma choose_le_pow_pi {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N)
    (hmax : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k) :
    N.choose k ≤ N ^ (k / 3 + 2) := by
  have hnz : N.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hnz]
  rw [Finsupp.prod]
  have hsub : (N.choose k).primeFactors ⊆ (range (k + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp', hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := hmax p hp' hdvd; omega), hp'⟩
  calc ∏ p ∈ (N.choose k).primeFactors, p ^ (N.choose k).factorization p
      ≤ ∏ _p ∈ (N.choose k).primeFactors, N :=
        Finset.prod_le_prod' fun p hp =>
          choose_pow_factorization_le hN hk (Nat.mem_primeFactors.mp hp).1
    _ = N ^ (N.choose k).primeFactors.card := by simp
    _ ≤ N ^ ((range (k + 1)).filter Nat.Prime).card :=
        Nat.pow_le_pow_right hN (card_le_card hsub)
    _ ≤ N ^ (k / 3 + 2) := Nat.pow_le_pow_right hN (prime_count_le_div_three k)

private lemma sylvester_3a {N k : ℕ} (hk : 171 ≤ k) (hN : 3 * k - 2 ≤ N) (h6k : N ≤ 6 * k)
    (hC5 : (N.choose k) ^ 5 ≤ N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k) : False := by
  have hchoose_mono : (3 * k - 2).choose k ≤ N.choose k := Nat.choose_le_choose k hN
  have h3k_le : (3 * k).choose k ≤ 3 * (3 * k - 2).choose k := by
    have h1 : (3 * k).choose k * (2 * k) = (3 * k - 1).choose k * (3 * k) := by
      have ha := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
      have hb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k - 1 by omega)
      rw [show 3 * k - k = 2 * k by omega] at ha
      rw [show 3 * k - 1 - k = 2 * k - 1 by omega] at hb
      have hf1 : (3 * k).factorial = 3 * k * (3 * k - 1).factorial := by
        conv_lhs => rw [show 3 * k = (3 * k - 1) + 1 by omega, Nat.factorial_succ]
        congr 1; omega
      have hf2 : (2 * k).factorial = 2 * k * (2 * k - 1).factorial := by
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.factorial_succ]
        congr 1; omega
      rw [hf1, hf2] at ha
      have hcancel : (3 * k).choose k * (2 * k) * (k.factorial * (2 * k - 1).factorial) =
          (3 * k - 1).choose k * (3 * k) * (k.factorial * (2 * k - 1).factorial) := by
        calc _ = (3 * k).choose k * k.factorial * (2 * k * (2 * k - 1).factorial) := by ring
          _ = 3 * k * (3 * k - 1).factorial := ha
          _ = 3 * k * ((3 * k - 1).choose k * k.factorial * (2 * k - 1).factorial) := by rw [hb]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hcancel
    have h2 : (3 * k - 1).choose k * (2 * k - 1) = (3 * k - 2).choose k * (3 * k - 1) := by
      have ha := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k - 1 by omega)
      have hb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k - 2 by omega)
      rw [show 3 * k - 1 - k = 2 * k - 1 by omega] at ha
      rw [show 3 * k - 2 - k = 2 * k - 2 by omega] at hb
      have hf1 : (3 * k - 1).factorial = (3 * k - 1) * (3 * k - 2).factorial := by
        conv_lhs => rw [show 3 * k - 1 = (3 * k - 2) + 1 by omega, Nat.factorial_succ]
        congr 1; omega
      have hf2 : (2 * k - 1).factorial = (2 * k - 1) * (2 * k - 2).factorial := by
        conv_lhs => rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, Nat.factorial_succ]
        congr 1; omega
      rw [hf1, hf2] at ha
      have hcancel : (3 * k - 1).choose k * (2 * k - 1) * (k.factorial * (2 * k - 2).factorial) =
          (3 * k - 2).choose k * (3 * k - 1) * (k.factorial * (2 * k - 2).factorial) := by
        calc _ = (3 * k - 1).choose k * k.factorial * ((2 * k - 1) * (2 * k - 2).factorial) := by ring
          _ = (3 * k - 1) * (3 * k - 2).factorial := ha
          _ = (3 * k - 1) * ((3 * k - 2).choose k * k.factorial * (2 * k - 2).factorial) := by rw [hb]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hcancel
    have h3 : (3 * k).choose k * (2 * k * (2 * k - 1)) = (3 * k - 2).choose k * (3 * k * (3 * k - 1)) := by
      calc (3 * k).choose k * (2 * k * (2 * k - 1))
          = (3 * k).choose k * (2 * k) * (2 * k - 1) := by ring
        _ = (3 * k - 1).choose k * (3 * k) * (2 * k - 1) := by rw [h1]
        _ = (3 * k - 1).choose k * (2 * k - 1) * (3 * k) := by ring
        _ = (3 * k - 2).choose k * (3 * k - 1) * (3 * k) := by rw [h2]
        _ = _ := by ring
    have h4 : 3 * k * (3 * k - 1) ≤ 3 * (2 * k * (2 * k - 1)) := by
      zify [show 1 ≤ 2 * k by omega, show 1 ≤ 3 * k by omega]; nlinarith
    have h5 : (3 * k).choose k * (2 * k * (2 * k - 1)) ≤ 3 * (3 * k - 2).choose k * (2 * k * (2 * k - 1)) := by
      rw [h3]
      calc (3 * k - 2).choose k * (3 * k * (3 * k - 1))
          ≤ (3 * k - 2).choose k * (3 * (2 * k * (2 * k - 1))) := Nat.mul_le_mul_left _ h4
        _ = 3 * (3 * k - 2).choose k * (2 * k * (2 * k - 1)) := by ring
    exact Nat.le_of_mul_le_mul_right h5 (Nat.mul_pos (by omega) (by omega))
  have h27 : 27 ^ k ≤ 3 * (3 * k + 1) * N.choose k * 4 ^ k := by
    have h := pow_27_le_choose_3m k
    have hle := h3k_le.trans (Nat.mul_le_mul_left 3 hchoose_mono)
    calc 27 ^ k ≤ (3 * k + 1) * (3 * k).choose k * 4 ^ k := h
      _ ≤ (3 * k + 1) * (3 * N.choose k) * 4 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
      _ = 3 * (3 * k + 1) * N.choose k * 4 ^ k := by ring
  let t := Nat.sqrt (6 * k)
  have ht_le : Nat.sqrt N ≤ t := Nat.sqrt_le_sqrt h6k
  have ht2 : t ^ 2 ≤ 6 * k := Nat.sqrt_le' (6 * k)
  have h6k_lt : 6 * k < (t + 1) ^ 2 := Nat.lt_succ_sqrt' (6 * k)
  have ht32 : 32 ≤ t := by
    by_contra h
    have : t + 1 ≤ 32 := by omega
    nlinarith
  have h29 : (29 * 4 ^ 5 * 480) ^ k ≤ 27 ^ (5 * k) := by
    have hc : 29 * 4 ^ 5 * 480 ≤ 27 ^ 5 := by norm_num
    calc (29 * 4 ^ 5 * 480) ^ k ≤ (27 ^ 5) ^ k := Nat.pow_le_pow_left hc k
      _ = 27 ^ (5 * k) := by rw [← pow_mul]
  have h5_4 := sq_succ_le_pow_5_4 t ht32
  have hpoly : (3 * (3 * k + 1)) ^ 5 * (6 * k) ^ (5 * (t / 3 + 2)) * 4 ^ (14 * k) ≤ 5 ^ (14 * k) := by
    let E := 10 + 5 * (t / 3 + 2)
    have h3k1 : 3 * (3 * k + 1) ≤ ((t + 1) ^ 2) ^ 2 := by nlinarith
    have h1 : (3 * (3 * k + 1)) ^ 5 * (6 * k) ^ (5 * (t / 3 + 2)) ≤ ((t + 1) ^ 2) ^ E := by
      dsimp [E]
      rw [pow_add]
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega : 6 * k ≤ (t + 1) ^ 2) _)
      calc (3 * (3 * k + 1)) ^ 5 ≤ (((t + 1) ^ 2) ^ 2) ^ 5 := Nat.pow_le_pow_left h3k1 5
        _ = ((t + 1) ^ 2) ^ 10 := by rw [← pow_mul]
    have hEt : E * t ≤ 14 * k := by
      have ht3 : 3 * (t / 3) ≤ t := Nat.mul_div_le t 3
      have h20t : 20 * t ≤ 4 * k := by
        have : (20 * t) ^ 2 ≤ (4 * k) ^ 2 := by nlinarith
        nlinarith
      dsimp [E]
      nlinarith
    have h2 : ((t + 1) ^ 2) ^ E * 4 ^ (E * t) ≤ 5 ^ (E * t) := by
      calc ((t + 1) ^ 2) ^ E * 4 ^ (E * t)
          = ((t + 1) ^ 2) ^ E * (4 ^ t) ^ E := by rw [mul_comm E t, pow_mul]
        _ = ((t + 1) ^ 2 * 4 ^ t) ^ E := by rw [← mul_pow]
        _ ≤ (5 ^ t) ^ E := Nat.pow_le_pow_left h5_4 E
        _ = 5 ^ (E * t) := by rw [← pow_mul, mul_comm]
    have h3 : 4 ^ (14 * k - E * t) ≤ 5 ^ (14 * k - E * t) := Nat.pow_le_pow_left (by decide) _
    calc (3 * (3 * k + 1)) ^ 5 * (6 * k) ^ (5 * (t / 3 + 2)) * 4 ^ (14 * k)
        ≤ ((t + 1) ^ 2) ^ E * 4 ^ (E * t + (14 * k - E * t)) := by
          rw [Nat.add_sub_of_le hEt]; exact Nat.mul_le_mul_right _ h1
      _ = (((t + 1) ^ 2) ^ E * 4 ^ (E * t)) * 4 ^ (14 * k - E * t) := by rw [pow_add]; ring
      _ ≤ 5 ^ (E * t) * 5 ^ (14 * k - E * t) := Nat.mul_le_mul h2 h3
      _ = 5 ^ (14 * k) := by rw [← pow_add, Nat.add_sub_of_le hEt]
  have hNle : N ^ (5 * (Nat.sqrt N / 3 + 2)) ≤ (6 * k) ^ (5 * (t / 3 + 2)) :=
    (Nat.pow_le_pow_left h6k _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hstep1 : 27 ^ (5 * k) * 4 ^ (14 * k) ≤ 5 ^ (14 * k) * (4 ^ 5 * 480) ^ k := by
    calc 27 ^ (5 * k) * 4 ^ (14 * k)
        = (27 ^ k) ^ 5 * 4 ^ (14 * k) := by rw [mul_comm 5 k, pow_mul]
      _ ≤ (3 * (3 * k + 1) * N.choose k * 4 ^ k) ^ 5 * 4 ^ (14 * k) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h27 5)
      _ = (3 * (3 * k + 1)) ^ 5 * (N.choose k) ^ 5 * 4 ^ (14 * k) * (4 ^ 5) ^ k := by
          simp only [mul_pow, ← pow_mul]; ring
      _ ≤ (3 * (3 * k + 1)) ^ 5 * (N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k) * 4 ^ (14 * k) * (4 ^ 5) ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC5))
      _ ≤ (3 * (3 * k + 1)) ^ 5 * ((6 * k) ^ (5 * (t / 3 + 2)) * 480 ^ k) * 4 ^ (14 * k) * (4 ^ 5) ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hNle)))
      _ = ((3 * (3 * k + 1)) ^ 5 * (6 * k) ^ (5 * (t / 3 + 2)) * 4 ^ (14 * k)) * ((4 ^ 5) ^ k * 480 ^ k) := by ring
      _ = ((3 * (3 * k + 1)) ^ 5 * (6 * k) ^ (5 * (t / 3 + 2)) * 4 ^ (14 * k)) * (4 ^ 5 * 480) ^ k := by rw [← mul_pow]
      _ ≤ 5 ^ (14 * k) * (4 ^ 5 * 480) ^ k := Nat.mul_le_mul_right _ hpoly
  have hstep2 : (29 * 4 ^ 14) ^ k * (4 ^ 5 * 480) ^ k ≤ (5 ^ 14) ^ k * (4 ^ 5 * 480) ^ k := by
    calc (29 * 4 ^ 14) ^ k * (4 ^ 5 * 480) ^ k
        = (29 * 4 ^ 5 * 480) ^ k * 4 ^ (14 * k) := by simp only [mul_pow, ← pow_mul]; ring
      _ ≤ 27 ^ (5 * k) * 4 ^ (14 * k) := Nat.mul_le_mul_right _ h29
      _ ≤ 5 ^ (14 * k) * (4 ^ 5 * 480) ^ k := hstep1
      _ = (5 ^ 14) ^ k * (4 ^ 5 * 480) ^ k := by rw [← pow_mul]
  have hcontra := Nat.le_of_mul_le_mul_right hstep2 (pow_pos (by decide) k)
  have hlt : (5 ^ 14) ^ k < (29 * 4 ^ 14) ^ k :=
    Nat.pow_lt_pow_left (by norm_num : 5 ^ 14 < 29 * 4 ^ 14) (by omega)
  omega

private lemma sylvester_3b1 {N k : ℕ} (hk : 171 ≤ k) (h6k : 6 * k < N) (h16k : N ≤ 16 * k)
    (hC5 : (N.choose k) ^ 5 ≤ N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k) : False := by
  have h9 : 9 ^ k ≤ N.choose k := by
    have h1 := choose_ge_pow_two_mul (show k ≤ N by omega)
    have h2 : 9 * (k + 1) ≤ 2 * (N - k + 1) := by omega
    have h3 : (9 * (k + 1)) ^ k ≤ (k + 1) ^ k * N.choose k :=
      (Nat.pow_le_pow_left h2 k).trans h1
    rw [mul_pow, mul_comm (9 ^ k)] at h3
    exact Nat.le_of_mul_le_mul_left h3 (pow_pos (by omega) k)
  let t := Nat.sqrt (16 * k)
  have ht_le : Nat.sqrt N ≤ t := Nat.sqrt_le_sqrt h16k
  have ht2 : t ^ 2 ≤ 16 * k := Nat.sqrt_le' (16 * k)
  have h16k_lt : 16 * k < (t + 1) ^ 2 := Nat.lt_succ_sqrt' (16 * k)
  have ht52 : 52 ≤ t := by
    by_contra h
    have : t + 1 ≤ 52 := by omega
    nlinarith
  have h117 := sq_succ_le_pow_117 t ht52
  have hpoly : (16 * k) ^ (5 * (t / 3 + 2)) * 100 ^ (30 * k) ≤ 117 ^ (30 * k) := by
    let E := 5 * (t / 3 + 2)
    have hEt : E * t ≤ 30 * k := by
      have ht3 : 3 * (t / 3) ≤ t := Nat.mul_div_le t 3
      have h3t : 3 * t ≤ k := by
        have : (3 * t) ^ 2 ≤ k ^ 2 := by nlinarith
        nlinarith
      dsimp [E]
      nlinarith
    have h1 : (16 * k) ^ E ≤ ((t + 1) ^ 2) ^ E := Nat.pow_le_pow_left (by omega) E
    have h2 : ((t + 1) ^ 2) ^ E * 100 ^ (E * t) ≤ 117 ^ (E * t) := by
      calc ((t + 1) ^ 2) ^ E * 100 ^ (E * t)
          = ((t + 1) ^ 2) ^ E * (100 ^ t) ^ E := by congr 1; rw [mul_comm, pow_mul]
        _ = ((t + 1) ^ 2 * 100 ^ t) ^ E := by rw [← mul_pow]
        _ ≤ (117 ^ t) ^ E := Nat.pow_le_pow_left h117 E
        _ = 117 ^ (E * t) := by rw [← pow_mul, mul_comm]
    have h3 : 100 ^ (30 * k - E * t) ≤ 117 ^ (30 * k - E * t) := Nat.pow_le_pow_left (by decide) _
    calc (16 * k) ^ E * 100 ^ (30 * k)
        ≤ ((t + 1) ^ 2) ^ E * 100 ^ (E * t + (30 * k - E * t)) := by
          rw [Nat.add_sub_of_le hEt]; exact Nat.mul_le_mul_right _ h1
      _ = (((t + 1) ^ 2) ^ E * 100 ^ (E * t)) * 100 ^ (30 * k - E * t) := by rw [pow_add]; ring
      _ ≤ 117 ^ (E * t) * 117 ^ (30 * k - E * t) := Nat.mul_le_mul h2 h3
      _ = 117 ^ (30 * k) := by rw [← pow_add, Nat.add_sub_of_le hEt]
  have hNle : N ^ (5 * (Nat.sqrt N / 3 + 2)) ≤ (16 * k) ^ (5 * (t / 3 + 2)) :=
    (Nat.pow_le_pow_left h16k _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h123 : (123 * 480) ^ k ≤ 9 ^ (5 * k) := by
    calc (123 * 480) ^ k ≤ (9 ^ 5) ^ k := Nat.pow_le_pow_left (by norm_num) k
      _ = 9 ^ (5 * k) := by rw [← pow_mul]
  have hstep : (123 * 100 ^ 30) ^ k * 480 ^ k ≤ (117 ^ 30) ^ k * 480 ^ k := by
    calc (123 * 100 ^ 30) ^ k * 480 ^ k
        = (123 * 480) ^ k * 100 ^ (30 * k) := by simp only [mul_pow, ← pow_mul]; ring
      _ ≤ 9 ^ (5 * k) * 100 ^ (30 * k) := Nat.mul_le_mul_right _ h123
      _ = (9 ^ k) ^ 5 * 100 ^ (30 * k) := by rw [mul_comm 5 k, pow_mul]
      _ ≤ (N.choose k) ^ 5 * 100 ^ (30 * k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h9 5)
      _ ≤ (N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k) * 100 ^ (30 * k) := Nat.mul_le_mul_right _ hC5
      _ ≤ ((16 * k) ^ (5 * (t / 3 + 2)) * 480 ^ k) * 100 ^ (30 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hNle)
      _ = ((16 * k) ^ (5 * (t / 3 + 2)) * 100 ^ (30 * k)) * 480 ^ k := by ring
      _ ≤ 117 ^ (30 * k) * 480 ^ k := Nat.mul_le_mul_right _ hpoly
      _ = (117 ^ 30) ^ k * 480 ^ k := by rw [← pow_mul]
  have hcontra := Nat.le_of_mul_le_mul_right hstep (pow_pos (by decide) k)
  have hlt : (117 ^ 30) ^ k < (123 * 100 ^ 30) ^ k :=
    Nat.pow_lt_pow_left (by norm_num : 117 ^ 30 < 123 * 100 ^ 30) (by omega)
  omega

private lemma sylvester_3b2 {N k : ℕ} (hk : 171 ≤ k) (h16k : 16 * k < N)
    (hN3_le_k5 : N ^ 3 ≤ k ^ 5)
    (hC5 : (N.choose k) ^ 5 ≤ N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k) : False := by
  have h16 : 16 ^ k ≤ N.choose k := by
    have h1 := pow_le_choose_mul_pow (show k ≤ N by omega)
    have h2 : (16 * k) ^ k ≤ k ^ k * N.choose k :=
      (Nat.pow_le_pow_left (by omega : 16 * k ≤ N) k).trans h1
    rw [mul_pow, mul_comm (16 ^ k)] at h2
    exact Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega) k)
  have h2184 : 2184 ^ k ≤ N ^ (5 * (Nat.sqrt N / 3 + 2)) := by
    have h1 : (2184 * 480) ^ k ≤ 16 ^ (5 * k) := by
      calc (2184 * 480) ^ k ≤ (16 ^ 5) ^ k := Nat.pow_le_pow_left (by norm_num) k
        _ = 16 ^ (5 * k) := by rw [← pow_mul]
    have h2 : 2184 ^ k * 480 ^ k ≤ N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k := by
      calc 2184 ^ k * 480 ^ k = (2184 * 480) ^ k := by rw [mul_pow]
        _ ≤ 16 ^ (5 * k) := h1
        _ = (16 ^ k) ^ 5 := by rw [← pow_mul, mul_comm]
        _ ≤ (N.choose k) ^ 5 := Nat.pow_le_pow_left h16 5
        _ ≤ N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k := hC5
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos (by decide) k)
  let t := Nat.sqrt N
  have ht6 : t ^ 6 ≤ k ^ 5 := by
    calc t ^ 6 = (t ^ 2) ^ 3 := by rw [← pow_mul]
      _ ≤ N ^ 3 := Nat.pow_le_pow_left (Nat.sqrt_le' N) 3
      _ ≤ k ^ 5 := hN3_le_k5
  have hk_pow : 2 ^ (33 * k) ≤ k ^ (25 * (t / 3 + 2)) := by
    have h2_33 : 2 ^ 33 ≤ 2184 ^ 3 := by norm_num
    calc 2 ^ (33 * k) = (2 ^ 33) ^ k := by rw [pow_mul]
      _ ≤ (2184 ^ 3) ^ k := Nat.pow_le_pow_left h2_33 k
      _ = (2184 ^ k) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (N ^ (5 * (t / 3 + 2))) ^ 3 := Nat.pow_le_pow_left h2184 3
      _ = (N ^ 3) ^ (5 * (t / 3 + 2)) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (k ^ 5) ^ (5 * (t / 3 + 2)) := Nat.pow_le_pow_left hN3_le_k5 _
      _ = k ^ (25 * (t / 3 + 2)) := by rw [← pow_mul]; congr 1; ring
  let b := Nat.log 2 k
  have hb_lo : 2 ^ b ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hb_hi : k < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hb7 : 7 ≤ b := by
    by_contra h
    have : b + 1 ≤ 7 := by omega
    have : 2 ^ (b + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) this
    omega
  have hexp_lt : 25 * (b + 1) * (t / 3 + 2) < 33 * k := by
    by_cases hb14 : 14 ≤ b
    · have hk16384 : 16384 ≤ k := (by norm_num : 16384 ≤ 2 ^ 14).trans
        ((Nat.pow_le_pow_right (by decide) hb14).trans hb_lo)
      have hA6 : 500 * (t / 3 + 2) ^ 6 ≤ k ^ 5 := by
        by_cases ht180 : t < 180
        · have h1 : t / 3 + 2 ≤ 61 := by omega
          calc 500 * (t / 3 + 2) ^ 6 ≤ 500 * 61 ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 6)
            _ ≤ 16384 ^ 5 := by norm_num
            _ ≤ k ^ 5 := Nat.pow_le_pow_left hk16384 5
        · have h1 : 29 * (t / 3 + 2) ≤ 10 * t := by omega
          have h2 : 500 * (10 * t) ^ 6 ≤ 29 ^ 6 * t ^ 6 := by
            have hc : 500 * 10 ^ 6 ≤ 29 ^ 6 := by norm_num
            calc 500 * (10 * t) ^ 6 = (500 * 10 ^ 6) * t ^ 6 := by rw [mul_pow]; ring
              _ ≤ 29 ^ 6 * t ^ 6 := Nat.mul_le_mul_right _ hc
          have h3 : 500 * (t / 3 + 2) ^ 6 * 29 ^ 6 ≤ k ^ 5 * 29 ^ 6 := by
            calc 500 * (t / 3 + 2) ^ 6 * 29 ^ 6
                = 500 * (29 * (t / 3 + 2)) ^ 6 := by rw [mul_pow]; ring
              _ ≤ 500 * (10 * t) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 6)
              _ ≤ 29 ^ 6 * t ^ 6 := h2
              _ ≤ 29 ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ ht6
              _ = k ^ 5 * 29 ^ 6 := by ring
          exact Nat.le_of_mul_le_mul_right h3 (by positivity)
      have hdyad := dyadic_3b b hb14
      have hpow6 : (25 * (b + 1) * (t / 3 + 2)) ^ 6 < (33 * k) ^ 6 := by
        have hmul : 500 * (25 * (b + 1) * (t / 3 + 2)) ^ 6 < 500 * (33 * k) ^ 6 := by
          calc 500 * (25 * (b + 1) * (t / 3 + 2)) ^ 6
              = (25 * (b + 1)) ^ 6 * (500 * (t / 3 + 2) ^ 6) := by rw [mul_pow]; ring
            _ ≤ (25 * (b + 1)) ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ hA6
            _ < (500 * 33 ^ 6 * 2 ^ b) * k ^ 5 := Nat.mul_lt_mul_of_pos_right hdyad (pow_pos (by omega) 5)
            _ ≤ (500 * 33 ^ 6 * k) * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb_lo)
            _ = 500 * (33 * k) ^ 6 := by rw [mul_pow]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      by_contra hge
      exact absurd (Nat.pow_le_pow_left (by omega : 33 * k ≤ 25 * (b + 1) * (t / 3 + 2)) 6)
        (not_le_of_gt hpow6)
    · have h3 : (25 * (b + 1) * (t / 3 + 2)) * 3 ≤ 25 * (b + 1) * (t + 6) := by
        calc (25 * (b + 1) * (t / 3 + 2)) * 3 = 25 * (b + 1) * (3 * (t / 3 + 2)) := by ring
          _ ≤ 25 * (b + 1) * (t + 6) := Nat.mul_le_mul_left _ (by omega)
      have h99 : 25 * (b + 1) * (t + 6) < 99 * k := by
        interval_cases b
        · have h2 : (200 * t) ^ 6 < (91 * k) ^ 6 := by
            calc (200 * t) ^ 6 = 200 ^ 6 * t ^ 6 := by rw [mul_pow]
              _ ≤ 200 ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ ht6
              _ < 91 ^ 6 * 171 * k ^ 5 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by omega) 5)
              _ ≤ 91 ^ 6 * k * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
              _ = (91 * k) ^ 6 := by rw [mul_pow]; ring
          have h3 : 200 * t < 91 * k := by
            by_contra h; exact absurd (Nat.pow_le_pow_left (by omega) 6) (not_le_of_gt h2)
          omega
        · have h2 : (225 * t) ^ 6 < (93 * k) ^ 6 := by
            calc (225 * t) ^ 6 = 225 ^ 6 * t ^ 6 := by rw [mul_pow]
              _ ≤ 225 ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ ht6
              _ < 93 ^ 6 * 256 * k ^ 5 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by omega) 5)
              _ ≤ 93 ^ 6 * k * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num at hb_lo; omega))
              _ = (93 * k) ^ 6 := by rw [mul_pow]; ring
          have h3 : 225 * t < 93 * k := by
            by_contra h; exact absurd (Nat.pow_le_pow_left (by omega) 6) (not_le_of_gt h2)
          norm_num at hb_lo; omega
        · have h2 : (250 * t) ^ 6 < (96 * k) ^ 6 := by
            calc (250 * t) ^ 6 = 250 ^ 6 * t ^ 6 := by rw [mul_pow]
              _ ≤ 250 ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ ht6
              _ < 96 ^ 6 * 512 * k ^ 5 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by omega) 5)
              _ ≤ 96 ^ 6 * k * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num at hb_lo; omega))
              _ = (96 * k) ^ 6 := by rw [mul_pow]; ring
          have h3 : 250 * t < 96 * k := by
            by_contra h; exact absurd (Nat.pow_le_pow_left (by omega) 6) (not_le_of_gt h2)
          norm_num at hb_lo; omega
        · have h2 : (275 * t) ^ 6 < (97 * k) ^ 6 := by
            calc (275 * t) ^ 6 = 275 ^ 6 * t ^ 6 := by rw [mul_pow]
              _ ≤ 275 ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ ht6
              _ < 97 ^ 6 * 1024 * k ^ 5 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by omega) 5)
              _ ≤ 97 ^ 6 * k * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num at hb_lo; omega))
              _ = (97 * k) ^ 6 := by rw [mul_pow]; ring
          have h3 : 275 * t < 97 * k := by
            by_contra h; exact absurd (Nat.pow_le_pow_left (by omega) 6) (not_le_of_gt h2)
          norm_num at hb_lo; omega
        · have h2 : (300 * t) ^ 6 < (98 * k) ^ 6 := by
            calc (300 * t) ^ 6 = 300 ^ 6 * t ^ 6 := by rw [mul_pow]
              _ ≤ 300 ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ ht6
              _ < 98 ^ 6 * 2048 * k ^ 5 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by omega) 5)
              _ ≤ 98 ^ 6 * k * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num at hb_lo; omega))
              _ = (98 * k) ^ 6 := by rw [mul_pow]; ring
          have h3 : 300 * t < 98 * k := by
            by_contra h; exact absurd (Nat.pow_le_pow_left (by omega) 6) (not_le_of_gt h2)
          norm_num at hb_lo; omega
        · have h2 : (325 * t) ^ 6 < (98 * k) ^ 6 := by
            calc (325 * t) ^ 6 = 325 ^ 6 * t ^ 6 := by rw [mul_pow]
              _ ≤ 325 ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ ht6
              _ < 98 ^ 6 * 4096 * k ^ 5 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by omega) 5)
              _ ≤ 98 ^ 6 * k * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num at hb_lo; omega))
              _ = (98 * k) ^ 6 := by rw [mul_pow]; ring
          have h3 : 325 * t < 98 * k := by
            by_contra h; exact absurd (Nat.pow_le_pow_left (by omega) 6) (not_le_of_gt h2)
          norm_num at hb_lo; omega
        · have h2 : (350 * t) ^ 6 < (98 * k) ^ 6 := by
            calc (350 * t) ^ 6 = 350 ^ 6 * t ^ 6 := by rw [mul_pow]
              _ ≤ 350 ^ 6 * k ^ 5 := Nat.mul_le_mul_left _ ht6
              _ < 98 ^ 6 * 8192 * k ^ 5 := Nat.mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by omega) 5)
              _ ≤ 98 ^ 6 * k * k ^ 5 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by norm_num at hb_lo; omega))
              _ = (98 * k) ^ 6 := by rw [mul_pow]; ring
          have h3 : 350 * t < 98 * k := by
            by_contra h; exact absurd (Nat.pow_le_pow_left (by omega) 6) (not_le_of_gt h2)
          norm_num at hb_lo; omega
      omega
  have hlt : k ^ (25 * (t / 3 + 2)) < 2 ^ (33 * k) := by
    calc k ^ (25 * (t / 3 + 2))
        < (2 ^ (b + 1)) ^ (25 * (t / 3 + 2)) := Nat.pow_lt_pow_left hb_hi (by omega)
      _ = 2 ^ (25 * (b + 1) * (t / 3 + 2)) := by rw [← pow_mul]; congr 1; ring
      _ < 2 ^ (33 * k) := Nat.pow_lt_pow_right (by decide) hexp_lt
  omega

lemma sylvester_schur_large {N k : ℕ} (hk : 171 ≤ k) (hN : 3 * k - 2 ≤ N) :
    ∃ p, p.Prime ∧ k < p ∧ p ∣ N.choose k := by
  by_contra hnone
  push Not at hnone
  have hmax : ∀ p, p.Prime → p ∣ N.choose k → p ≤ k := fun p hp hd => by
    by_contra h; exact hnone p hp (by omega) hd
  have hC_pi := choose_le_pow_pi (by omega : 1 ≤ N) (by omega : k ≤ N) hmax
  have hN_pow : N ^ k ≤ k ^ k * N ^ (k / 3 + 2) :=
    (pow_le_choose_mul_pow (by omega : k ≤ N)).trans (Nat.mul_le_mul_left _ hC_pi)
  have hN3_le_k5 : N ^ 3 ≤ k ^ 5 := by
    have hexp : 3 * k ≤ 5 * (k - (k / 3 + 2)) := by omega
    have h1 : N ^ (k - (k / 3 + 2)) ≤ k ^ k := by
      have hmul : N ^ (k - (k / 3 + 2)) * N ^ (k / 3 + 2) ≤ k ^ k * N ^ (k / 3 + 2) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]; exact hN_pow
      exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) _)
    have h2 : (N ^ 3) ^ k ≤ (k ^ 5) ^ k := by
      calc (N ^ 3) ^ k = N ^ (3 * k) := by rw [← pow_mul]
        _ ≤ N ^ (5 * (k - (k / 3 + 2))) := Nat.pow_le_pow_right (by omega) hexp
        _ = (N ^ (k - (k / 3 + 2))) ^ 5 := by rw [mul_comm, pow_mul]
        _ ≤ (k ^ k) ^ 5 := Nat.pow_le_pow_left h1 5
        _ = (k ^ 5) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    by_contra hgt
    have : (k ^ 5) ^ k < (N ^ 3) ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  have hC_bound := choose_le_of_prime_bound (by omega : 1 ≤ N) (by omega : k ≤ N) hmax
  have hC5 : (N.choose k) ^ 5 ≤ N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k := by
    have h1 : N.choose k ≤ N ^ (Nat.sqrt N / 3 + 2) * primorial k :=
      hC_bound.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (prime_count_le_div_three (Nat.sqrt N))))
    calc (N.choose k) ^ 5
        ≤ (N ^ (Nat.sqrt N / 3 + 2) * primorial k) ^ 5 := Nat.pow_le_pow_left h1 5
      _ = N ^ (5 * (Nat.sqrt N / 3 + 2)) * primorial k ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm _ 5]
      _ ≤ N ^ (5 * (Nat.sqrt N / 3 + 2)) * 480 ^ k := Nat.mul_le_mul_left _ (primorial_pow_five_le k)
  by_cases h6k : N ≤ 6 * k
  · exact sylvester_3a hk hN h6k hC5
  · by_cases h16k : N ≤ 16 * k
    · exact sylvester_3b1 hk (by omega) h16k hC5
    · exact sylvester_3b2 hk (by omega) hN3_le_k5 hC5

/-! ## Section 3B: Reduction to k^2 < n for all k >= 5 -/

private def trialOdd (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialOdd n fuel (d + 2)

private def isPrimeExact (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialOdd n (Nat.sqrt n) 3

private lemma trialOdd_sound {n : ℕ} : ∀ fuel d, Odd d → 3 ≤ d →
    d + 2 * fuel > Nat.sqrt n →
    (∀ t, 2 ≤ t → t < d → ¬ t ∣ n) →
    trialOdd n fuel d = true →
    ∀ t, 2 ≤ t → t * t ≤ n → ¬ t ∣ n
  | 0, d, _, _, hlim, hprev, _ => fun t ht2 htsq => by
      have hlt : t < d := by
        have : t ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by simpa [pow_two] using htsq)
        omega
      exact hprev t ht2 hlt
  | fuel + 1, d, hodd, hd3, hlim, hprev, hok => by
      unfold trialOdd at hok
      by_cases hgt : d * d > n
      · intro t ht2 htsq
        have : t < d := by nlinarith
        exact hprev t ht2 this
      · rw [if_neg hgt] at hok
        by_cases hdiv : (n % d == 0) = true
        · rw [if_pos hdiv] at hok; exact absurd hok Bool.false_ne_true
        · rw [if_neg hdiv] at hok
          have hnd : ¬ d ∣ n := fun h => hdiv (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h))
          have hprev' : ∀ t, 2 ≤ t → t < d + 2 → ¬ t ∣ n := by
            intro t ht2 htlt
            by_cases htd : t < d
            · exact hprev t ht2 htd
            · by_cases hteq : t = d
              · subst hteq; exact hnd
              · have hteven : t = d + 1 := by omega
                subst hteven
                intro hdvd
                have h2dvd : 2 ∣ d + 1 := by obtain ⟨m, hm⟩ := hodd; exact ⟨m + 1, by omega⟩
                exact hprev 2 le_rfl (by omega) (h2dvd.trans hdvd)
          exact trialOdd_sound fuel (d + 2) (by obtain ⟨m, hm⟩ := hodd; exact ⟨m + 1, by omega⟩)
            (by omega) (by omega) hprev' hok

private lemma isPrimeExact_sound {n : ℕ} (h : isPrimeExact n = true) : n.Prime := by
  unfold isPrimeExact at h
  by_cases hlt2 : n < 2
  · rw [if_pos hlt2] at h; exact absurd h Bool.false_ne_true
  rw [if_neg hlt2] at h
  by_cases heq2 : (n == 2) = true
  · have : n = 2 := beq_iff_eq.mp heq2; subst this; exact Nat.prime_two
  rw [if_neg heq2] at h
  by_cases heven : (n % 2 == 0) = true
  · rw [if_pos heven] at h; exact absurd h Bool.false_ne_true
  rw [if_neg heven] at h
  have hnd2 : ¬ 2 ∣ n := fun hd => heven (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  have hprev : ∀ t, 2 ≤ t → t < 3 → ¬ t ∣ n := fun t ht2 ht3 => by
    have : t = 2 := by omega
    subst this; exact hnd2
  have hnodiv := trialOdd_sound (Nat.sqrt n) 3 ⟨1, rfl⟩ le_rfl (by omega) hprev h
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
  rcases le_or_gt (m * m) n with hle | hgt
  · exact hnodiv m hm2 hle hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hq2 : 2 ≤ q := by
      by_contra hq1
      interval_cases q
      · simp at hq; omega
      · simp at hq; omega
    have hqsq : q * q ≤ n := by nlinarith
    exact hnodiv q hq2 hqsq ⟨m, by rw [mul_comm, hq]⟩

private def checkLadder (gap : ℕ) : List ℕ → Bool
  | [] => true
  | [p] => isPrimeExact p
  | p :: q :: rest =>
    isPrimeExact p && decide (p < q) && decide (q ≤ p + gap) && checkLadder gap (q :: rest)

private lemma checkLadder_sound (gap : ℕ) :
    ∀ L, checkLadder gap L = true →
      ∀ n, 1 ≤ n → L.headD 0 < n + gap → n ≤ L.getLastD 0 → ∃ i < gap, (n + i).Prime
  | [], _, n, hn1, _, h2 => by simp at h2; omega
  | [p], hok, n, _, h1, h2 => by
      unfold checkLadder at hok
      simp only [List.headD_cons, List.getLastD_cons, List.getLastD_nil] at h1 h2
      exact ⟨p - n, by omega, by rw [show n + (p - n) = p by omega]; exact isPrimeExact_sound hok⟩
  | p :: q :: rest, hok, n, hn1, h1, h2 => by
      unfold checkLadder at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [List.headD_cons] at h1
      by_cases hnp : n ≤ p
      · exact ⟨p - n, by omega, by rw [show n + (p - n) = p by omega]; exact isPrimeExact_sound hok.1.1.1⟩
      · have hlast : (p :: q :: rest).getLastD 0 = (q :: rest).getLastD 0 := by simp
        rw [hlast] at h2
        exact checkLadder_sound gap (q :: rest) hok.2 n hn1 (by simp; omega) h2

private def ladder14 : List ℕ := [
  23, 37, 47, 61, 73, 83, 97, 109, 113, 127, 139, 151, 163, 173, 181, 193,
  199, 211, 223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 337, 349, 359,
  373, 383, 397, 409, 421, 433, 443
]

private def ladder22 : List ℕ := [
  43, 61, 83, 103, 113, 131, 151, 173, 193, 211, 233, 251, 271, 293, 313, 331,
  353, 373, 389, 409, 431, 449, 467, 487, 509, 523, 541, 563, 577, 599, 619, 641,
  661, 683, 701, 719, 739, 761, 773, 787, 809, 829, 839, 859, 881, 887, 907, 929,
  947, 967, 983, 997, 1019, 1039, 1061, 1069, 1091
]

private def ladder34 : List ℕ := [
  67, 101, 131, 163, 197, 229, 263, 293, 317, 349, 383, 409, 443, 467, 499, 523,
  557, 587, 619, 653, 683, 709, 743, 773, 797, 829, 863, 887, 919, 953, 983, 1013,
  1039, 1069, 1103, 1129, 1163, 1193, 1223, 1249, 1283, 1307, 1327, 1361, 1381, 1409, 1439, 1471,
  1499, 1531, 1559, 1583, 1613, 1637, 1669, 1699, 1733, 1759, 1789, 1823, 1847, 1879, 1913, 1933,
  1951, 1979, 2011, 2039, 2069, 2099, 2131, 2161, 2179, 2213, 2243, 2273, 2297, 2311, 2341, 2371,
  2399, 2423, 2447, 2477, 2503, 2531, 2557, 2591, 2621
]

private def ladder52 : List ℕ := [
  103, 151, 199, 251, 293, 337, 389, 439, 491, 541, 593, 643, 691, 743, 787, 839,
  887, 937, 983, 1033, 1069, 1117, 1163, 1213, 1259, 1307, 1327, 1373, 1423, 1471, 1523, 1571,
  1621, 1669, 1721, 1759, 1811, 1861, 1913, 1951, 2003, 2053, 2099, 2143, 2179, 2221, 2273, 2311,
  2357, 2399, 2447, 2477, 2521, 2557, 2609, 2659, 2711, 2753, 2803, 2851, 2903, 2953, 3001, 3049,
  3089, 3137, 3187, 3229, 3271, 3323, 3373, 3413, 3463, 3511, 3559, 3607, 3659, 3709, 3761, 3803,
  3853, 3889, 3931, 3967, 4019, 4057, 4099, 4139, 4177, 4229, 4273, 4297, 4349, 4397, 4447, 4493,
  4523, 4567, 4603, 4651, 4703, 4751, 4801, 4831, 4877, 4919, 4969, 5021, 5059, 5107, 5153, 5197,
  5237, 5281, 5333, 5381, 5431, 5483, 5531, 5581, 5623, 5669, 5717, 5749, 5801, 5851, 5903, 5953,
  5987, 6037, 6089, 6133, 6173, 6221, 6271, 6323, 6373, 6421, 6473, 6521, 6571, 6619, 6661, 6709,
  6761, 6803, 6841, 6883, 6917, 6967, 7019, 7069, 7121, 7159, 7211, 7253, 7297, 7349, 7393, 7433,
  7481, 7529, 7577, 7621, 7673, 7723, 7759, 7793, 7841, 7883, 7933, 7963, 8011, 8059, 8111, 8161,
  8209, 8243, 8293, 8329, 8377, 8429, 8467, 8513, 8563, 8609, 8647, 8699, 8747, 8783, 8831, 8867,
  8893, 8941, 8971, 9013, 9059, 9109, 9161, 9209, 9257, 9293, 9343, 9391, 9439, 9491, 9539, 9587,
  9631, 9679, 9721, 9769, 9817, 9859, 9907, 9949, 9973, 10009, 10061, 10111, 10163, 10211, 10259, 10303,
  10343, 10391, 10433, 10477, 10529, 10567, 10613, 10663, 10711, 10753, 10799, 10847, 10891, 10939, 10987, 11027,
  11071, 11119, 11171, 11213, 11261, 11311, 11353, 11399, 11447, 11497, 11549, 11597, 11633, 11681, 11731, 11783,
  11833, 11867, 11909, 11959, 12011, 12049, 12101, 12149, 12197, 12241, 12289, 12329, 12379, 12421, 12473, 12517,
  12569, 12619, 12671, 12721, 12763, 12809, 12853, 12899, 12941, 12983, 13033, 13063, 13109, 13159, 13187, 13229,
  13267, 13313, 13339, 13381, 13421, 13469, 13513, 13553, 13597, 13649, 13697, 13729, 13781, 13831, 13883, 13933,
  13967, 14011, 14057, 14107, 14159, 14207, 14251, 14303, 14347, 14389, 14437, 14489, 14537, 14563, 14593, 14639,
  14683, 14731, 14783, 14831, 14879, 14929, 14969, 15017, 15061, 15107, 15149, 15199, 15241, 15289, 15331, 15383,
  15427, 15473, 15511, 15559, 15607, 15649, 15683, 15733, 15773, 15823, 15859, 15907, 15959, 16007, 16057, 16103,
  16141, 16193, 16231, 16273, 16319, 16369, 16421, 16453, 16493, 16529, 16573, 16619, 16661, 16703, 16747, 16787,
  16831, 16883, 16931, 16981, 17033, 17077, 17123, 17167, 17209, 17257, 17299, 17351, 17401, 17449, 17497, 17539,
  17581, 17627, 17669, 17713, 17761, 17807, 17851, 17903, 17939, 17989, 18041, 18089, 18133, 18181, 18233, 18269,
  18313, 18353, 18401, 18451, 18503, 18553, 18593, 18637, 18679, 18731, 18773, 18803, 18839, 18869, 18919, 18959,
  19009, 19051, 19087, 19139, 19183, 19231, 19273, 19319, 19333, 19381, 19433, 19483, 19531, 19583, 19609, 19661,
  19709, 19759, 19801, 19853, 19891, 19937, 19979, 20029, 20071, 20123, 20173, 20219, 20269, 20297, 20347, 20399,
  20443, 20483, 20533, 20563, 20611, 20663, 20707, 20759, 20809, 20857, 20903, 20947, 20983, 21031, 21067, 21107,
  21157, 21193, 21227, 21277, 21323, 21347, 21397, 21433, 21481, 21529, 21577, 21617, 21661, 21713, 21757, 21803,
  21851, 21893, 21943, 21991, 22039, 22091, 22133, 22171, 22193, 22229, 22279, 22307, 22349, 22397, 22447, 22483,
  22531, 22573, 22621, 22669, 22721, 22769, 22817, 22861, 22907, 22943, 22993, 23041, 23087, 23131, 23173, 23209,
  23251, 23297, 23339, 23371, 23417, 23459, 23509, 23561, 23609, 23633, 23677, 23719, 23767, 23819, 23869, 23917,
  23957, 24007, 24049, 24097, 24137, 24181, 24229, 24281, 24329, 24379, 24421, 24473, 24517, 24551, 24593, 24631,
  24683, 24733, 24781, 24821, 24859, 24907, 24953, 24989, 25037, 25087, 25127, 25171, 25219, 25261, 25309, 25357,
  25409, 25457, 25471, 25523, 25561, 25609, 25657, 25703, 25747, 25799, 25849, 25889, 25939, 25981, 26029, 26053,
  26099, 26141, 26189, 26237, 26267, 26317, 26357, 26407, 26459, 26501, 26539, 26591, 26641, 26693, 26737, 26783,
  26833, 26881, 26927, 26959, 27011, 27061, 27109, 27143, 27191, 27241, 27283, 27329, 27367, 27409, 27457, 27509,
  27551, 27583, 27631, 27673, 27701, 27751, 27803, 27851, 27901, 27953, 28001, 28051, 28099, 28151, 28201, 28229,
  28279, 28319, 28351, 28403, 28447, 28499, 28549, 28597, 28649, 28697, 28729, 28771, 28817, 28867, 28909
]

private def stripDiv (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % p == 0 then stripDiv p fuel (x / p) else x

private lemma stripDiv_dvd (p : ℕ) : ∀ fuel x, stripDiv p fuel x ∣ x
  | 0, _ => dvd_refl _
  | fuel + 1, x => by
      unfold stripDiv
      split_ifs with h
      · exact (stripDiv_dvd p fuel (x / p)).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)))
      · exact dvd_refl _

private lemma stripDiv_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ fuel x, 0 < x → x ≤ fuel → ¬ p ∣ stripDiv p fuel x
  | 0, x, hx, hle => by omega
  | fuel + 1, x, hx, hle => by
      unfold stripDiv
      split_ifs with h
      · have hlt : x / p < x := Nat.div_lt_self hx (by omega)
        have hpos : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h))) (by omega)
        exact stripDiv_not_dvd hp fuel (x / p) hpos (by omega)
      · intro hd; exact h (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))

private def stripUpTo : ℕ → ℕ → ℕ
  | 0, x => x
  | 1, x => x
  | d + 2, x => stripUpTo (d + 1) (stripDiv (d + 2) x x)

private lemma stripUpTo_dvd : ∀ k x, stripUpTo k x ∣ x
  | 0, _ => dvd_refl _
  | 1, _ => dvd_refl _
  | d + 2, x => (stripUpTo_dvd (d + 1) _).trans (stripDiv_dvd (d + 2) x x)

private lemma stripUpTo_not_dvd : ∀ k x d, 0 < x → 2 ≤ d → d ≤ k → ¬ d ∣ stripUpTo k x
  | 0, _, _, _, hd2, hdk => by omega
  | 1, _, _, _, hd2, hdk => by omega
  | k' + 2, x, d, hx, hd2, hdk => by
      unfold stripUpTo
      have hpos : 0 < stripDiv (k' + 2) x x :=
        Nat.pos_of_dvd_of_pos (stripDiv_dvd (k' + 2) x x) hx
      by_cases heq : d = k' + 2
      · subst heq
        intro hdvd
        exact stripDiv_not_dvd (by omega) x x hx le_rfl (hdvd.trans (stripUpTo_dvd (k' + 1) _))
      · exact stripUpTo_not_dvd (k' + 1) (stripDiv (k' + 2) x x) d hpos hd2 (by omega)

private def hasLargePrimeInWindow (k n : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => if 1 < stripUpTo k (n + i) then true else hasLargePrimeInWindow k n i

private lemma hasLargePrimeInWindow_sound {k n : ℕ} (hn : 0 < n) :
    ∀ m, hasLargePrimeInWindow k n m = true →
      ∃ i < m, ∃ p, p.Prime ∧ k < p ∧ p ∣ n + i
  | 0, h => by simp [hasLargePrimeInWindow] at h
  | m + 1, h => by
      unfold hasLargePrimeInWindow at h
      split_ifs at h with hgt
      · let y := stripUpTo k (n + m)
        have hy1 : y ≠ 1 := by omega
        refine ⟨m, by omega, y.minFac, Nat.minFac_prime hy1, ?_, (Nat.minFac_dvd y).trans (stripUpTo_dvd k (n + m))⟩
        by_contra hle
        exact stripUpTo_not_dvd k (n + m) y.minFac (by omega) (Nat.minFac_prime hy1).two_le (by omega) (Nat.minFac_dvd y)
      · obtain ⟨i, hi, p, hp, hkp, hd⟩ := hasLargePrimeInWindow_sound hn m h
        exact ⟨i, by omega, p, hp, hkp, hd⟩

private def checkSmallSylvester : Bool :=
  (List.range 9).all fun j =>
    let k := j + 5
    (List.range (k * k + 1 - (2 * k - 1))).all fun t =>
      hasLargePrimeInWindow k (2 * k - 1 + t) k

set_option maxRecDepth 65536 in
private lemma small_sylvester_5_13 : ∀ k, 5 ≤ k → k < 14 → ∀ n, 2 * k - 1 ≤ n → n ≤ k ^ 2 →
    ∃ i < k, ∃ p, p.Prime ∧ k < p ∧ p ∣ n + i := by
  have hok : checkSmallSylvester = true := by decide +kernel
  intro k hk5 hk14 n hlo hhi
  have hj : k - 5 ∈ List.range 9 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hok (k - 5) hj
  dsimp only at h1
  rw [show k - 5 + 5 = k by omega] at h1
  have ht : n - (2 * k - 1) ∈ List.range (k * k + 1 - (2 * k - 1)) :=
    List.mem_range.mpr (by rw [pow_two] at hhi; omega)
  have h2 := List.all_eq_true.mp h1 (n - (2 * k - 1)) ht
  rw [show 2 * k - 1 + (n - (2 * k - 1)) = n by omega] at h2
  exact hasLargePrimeInWindow_sound (by omega) k h2

set_option maxRecDepth 8192 in
private lemma gap_14 : ∀ n, 14 ≤ n → n ≤ 441 → ∃ i < 14, (n + i).Prime := by
  have hok : checkLadder 14 ladder14 = true := by decide +kernel
  intro n h1 h2
  exact checkLadder_sound 14 ladder14 hok n (by omega) (by simp [ladder14]; omega) (by simp [ladder14]; omega)

set_option maxRecDepth 8192 in
private lemma gap_22 : ∀ n, 22 ≤ n → n ≤ 1089 → ∃ i < 22, (n + i).Prime := by
  have hok : checkLadder 22 ladder22 = true := by decide +kernel
  intro n h1 h2
  exact checkLadder_sound 22 ladder22 hok n (by omega) (by simp [ladder22]; omega) (by simp [ladder22]; omega)

set_option maxRecDepth 8192 in
private lemma gap_34 : ∀ n, 34 ≤ n → n ≤ 2601 → ∃ i < 34, (n + i).Prime := by
  have hok : checkLadder 34 ladder34 = true := by decide +kernel
  intro n h1 h2
  exact checkLadder_sound 34 ladder34 hok n (by omega) (by simp [ladder34]; omega) (by simp [ladder34]; omega)

set_option maxRecDepth 16384 in
private lemma gap_52 : ∀ n, 52 ≤ n → n ≤ 28900 → ∃ i < 52, (n + i).Prime := by
  have hok : checkLadder 52 ladder52 = true := by decide +kernel
  intro n h1 h2
  exact checkLadder_sound 52 ladder52 hok n (by omega) (by simp [ladder52]; omega) (by simp [ladder52]; omega)

lemma prime_gt_k_forces_gt_k_sq {n k p : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hp : p.Prime) (hkp : k < p) (hdvd : p ∣ n.ascFactorial k)
    (hsq : IsSquare (n.ascFactorial k)) : k ^ 2 < n := by
  rw [ascFactorial_eq_prod] at hdvd
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  have hi' := mem_range.mp hi
  have heven := even_factorization_of_isSquare hsq p
  rw [ascFactorial_eq_prod, Nat.factorization_prod (fun j _ => by omega), Finsupp.finsetSum_apply] at heven
  have hsum : ∑ j ∈ range k, (n + j).factorization p = (n + i).factorization p := by
    apply Finset.sum_eq_single i
    · intro j hj hne
      have hj' := mem_range.mp hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpj
      have hdiff : p ∣ (if i ≤ j then j - i else i - j) := by
        split_ifs with hij
        · have : n + j = (n + i) + (j - i) := by omega
          rw [this] at hpj
          exact (Nat.dvd_add_right hpi).mp hpj
        · have : n + i = (n + j) + (i - j) := by omega
          rw [this] at hpi
          exact (Nat.dvd_add_right hpj).mp hpi
      have hpos : 0 < (if i ≤ j then j - i else i - j) := by split_ifs <;> omega
      have hle := Nat.le_of_dvd hpos hdiff
      split_ifs at hle <;> omega
    · intro h; exact absurd hi h
  rw [hsum] at heven
  have hpos : 1 ≤ (n + i).factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpi
  have hge2 : 2 ≤ (n + i).factorization p := by obtain ⟨t, ht⟩ := heven; omega
  have hp2 : p ^ 2 ∣ n + i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2
  have hle : p ^ 2 ≤ n + i := Nat.le_of_dvd (by omega) hp2
  have hp1 : k + 1 ≤ p := by omega
  nlinarith

lemma n_gt_k_sq_of_isSquare {n k : ℕ} (hn : 0 < n) (hk : 5 ≤ k)
    (hsq : IsSquare (n.ascFactorial k)) : k ^ 2 < n := by
  by_cases hle1 : n ≤ k
  · exact absurd hsq (case_n_le_k hn (by omega) hle1)
  by_cases hle2 : n ≤ 2 * k - 2
  · obtain ⟨p, hp, hlo, hhi⟩ := prime_in_2m_3m (m := n / 2) (by omega)
    exact absurd hsq (prime_not_in_range_of_isSquare hn hp (by omega) (by omega) (by omega))
  by_cases hk171 : 171 ≤ k
  · obtain ⟨p, hp, hkp, hdvd⟩ := sylvester_schur_large hk171 (N := n + k - 1) (by omega)
    have hdvd_asc : p ∣ n.ascFactorial k := by
      have heq : (n + k - 1).choose k * k.factorial = n.ascFactorial k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod, ascFactorial_eq_prod]
        have hbij : ∏ j ∈ range k, (n + k - 1 - j) = ∏ i ∈ range k, (n + i) := by
          refine Finset.prod_bij (fun j _ => k - 1 - j) (fun j hj => mem_range.mpr (by have := mem_range.mp hj; omega))
            (fun a ha b hb hab => by have := mem_range.mp ha; have := mem_range.mp hb; omega)
            (fun i hi => ⟨k - 1 - i, mem_range.mpr (by have := mem_range.mp hi; omega), by have := mem_range.mp hi; omega⟩)
            (fun j hj => by have := mem_range.mp hj; omega)
        exact hbij
      rw [← heq]
      exact dvd_mul_of_dvd_left hdvd _
    exact prime_gt_k_forces_gt_k_sq hn (by omega) hp hkp hdvd_asc hsq
  · by_contra hle_sq
    push Not at hle_sq
    have hex : ∃ i < k, ∃ p, p.Prime ∧ k < p ∧ p ∣ n + i := by
      by_cases hk14 : k < 14
      · exact small_sylvester_5_13 k hk hk14 n (by omega) hle_sq
      by_cases hk22 : k < 22
      · obtain ⟨i, hi, hp⟩ := gap_14 n (by omega) (by nlinarith)
        exact ⟨i, by omega, n + i, hp, by omega, dvd_refl _⟩
      by_cases hk34 : k < 34
      · obtain ⟨i, hi, hp⟩ := gap_22 n (by omega) (by nlinarith)
        exact ⟨i, by omega, n + i, hp, by omega, dvd_refl _⟩
      by_cases hk52 : k < 52
      · obtain ⟨i, hi, hp⟩ := gap_34 n (by omega) (by nlinarith)
        exact ⟨i, by omega, n + i, hp, by omega, dvd_refl _⟩
      · obtain ⟨i, hi, hp⟩ := gap_52 n (by omega) (by nlinarith)
        exact ⟨i, by omega, n + i, hp, by omega, dvd_refl _⟩
    obtain ⟨i, hi, p, hp, hkp, hpi⟩ := hex
    have hdvd_asc : p ∣ n.ascFactorial k := by
      rw [ascFactorial_eq_prod]
      exact hpi.trans (Finset.dvd_prod_of_mem _ (mem_range.mpr hi))
    have := prime_gt_k_forces_gt_k_sq hn (by omega) hp hkp hdvd_asc hsq
    omega

/-! ## Section 5.1: Squarefree part `sfPart` -/

def sfPart (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), p

lemma sfPart_pos (m : ℕ) : 0 < sfPart m := by
  unfold sfPart
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma sfPart_ne_zero (m : ℕ) : sfPart m ≠ 0 := (sfPart_pos m).ne'

lemma sfPart_factorization {m : ℕ} (p : ℕ) :
    (sfPart m).factorization p = if Odd (m.factorization p) then 1 else 0 := by
  unfold sfPart
  have hne : ∀ q ∈ m.primeFactors.filter (fun q => Odd (m.factorization q)), q ≠ 0 :=
    fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  by_cases hodd : Odd (m.factorization p)
  · rw [if_pos hodd]
    have hp_pos : m.factorization p ≠ 0 := by
      rcases hodd with ⟨t, ht⟩; omega
    have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hp_pos),
       Nat.dvd_of_factorization_pos hp_pos,
       by intro hm0; subst hm0; simp at hp_pos⟩
    have hmem : p ∈ m.primeFactors.filter (fun q => Odd (m.factorization q)) :=
      Finset.mem_filter.mpr ⟨hp_mem, hodd⟩
    rw [Finset.sum_eq_single p]
    · exact (Nat.prime_of_mem_primeFactors hp_mem).factorization_self
    · intro q hq hqp
      have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [hqp'.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
    · intro h; exact absurd hmem h
  · rw [if_neg hodd]
    apply Finset.sum_eq_zero
    intro q hq
    have hq_mem := Finset.mem_filter.mp hq
    have hne_qp : q ≠ p := by
      rintro rfl; exact hodd hq_mem.2
    have hqp' := Nat.prime_of_mem_primeFactors hq_mem.1
    rw [hqp'.factorization, Finsupp.single_eq_of_ne (Ne.symm hne_qp)]

lemma sfPart_squarefree (m : ℕ) : Squarefree (sfPart m) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have h2 : 2 ≤ (sfPart m).factorization p :=
    (hp.pow_dvd_iff_le_factorization (sfPart_ne_zero m)).mp (by simpa [pow_two] using hsq)
  rw [sfPart_factorization] at h2
  split_ifs at h2 <;> omega

lemma sfPart_mul_sq {m : ℕ} (hm : m ≠ 0) :
    ∃ b, 0 < b ∧ m = sfPart m * b ^ 2 := by
  let b := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hb_pos : 0 < b := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨b, hb_pos, ?_⟩
  apply Nat.eq_of_factorization_eq hm (mul_ne_zero (sfPart_ne_zero m) (pow_ne_zero 2 hb_pos.ne'))
  intro p
  rw [Nat.factorization_mul (sfPart_ne_zero m) (pow_ne_zero 2 hb_pos.ne'), Finsupp.add_apply,
      sfPart_factorization, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hb_fac : b.factorization p = m.factorization p / 2 := by
    dsimp only [b]
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero),
        Finsupp.finsetSum_apply]
    by_cases hp : p ∈ m.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
      · intro q hq hqp
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors hq).factorization,
            Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero]
      · intro h; exact absurd hp h
    · have h0 : m.factorization p = 0 := by
        by_contra hne
        exact hp (Finsupp.mem_support_iff.mpr hne)
      rw [h0, Nat.zero_div]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := by rintro rfl; exact hp hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors hq).factorization,
          Finsupp.single_eq_of_ne (Ne.symm hqp), mul_zero]
  rw [hb_fac]
  by_cases hodd : Odd (m.factorization p)
  · rw [if_pos hodd]; rcases hodd with ⟨t, ht⟩; omega
  · rw [if_neg hodd]
    have hev : Even (m.factorization p) := Nat.not_odd_iff_even.mp hodd
    rcases hev with ⟨t, ht⟩; omega

/-! ## Section 5.2: Pairwise distinctness and prime factors `< k` -/

lemma sfPart_injOn {n k : ℕ} (hn : k ^ 2 < n) :
    Set.InjOn (fun i => sfPart (n + i)) (range k : Set ℕ) := by
  intro i hi j hj heq
  have hi' : i < k := mem_range.mp hi
  have hj' : j < k := mem_range.mp hj
  by_contra hne
  have haux : ∀ u v, u < k → v < k → u < v → sfPart (n + u) = sfPart (n + v) → False := by
    intro u v hu hv huv hsf
    obtain ⟨bu, hbu, hnu⟩ := sfPart_mul_sq (m := n + u) (by omega)
    obtain ⟨bv, hbv, hnv⟩ := sfPart_mul_sq (m := n + v) (by omega)
    rw [← hsf] at hnv
    set a := sfPart (n + u)
    have ha : 1 ≤ a := sfPart_pos (n + u)
    have hlt : bu < bv := by
      by_contra hle
      push Not at hle
      have hsq : bv ^ 2 ≤ bu ^ 2 := Nat.pow_le_pow_left hle 2
      have : a * bv ^ 2 ≤ a * bu ^ 2 := Nat.mul_le_mul_left a hsq
      omega
    have hdiff : v - u = a * (bv ^ 2 - bu ^ 2) := by
      have : a * bu ^ 2 + (v - u) = a * bv ^ 2 := by omega
      have hle : bu ^ 2 ≤ bv ^ 2 := Nat.pow_le_pow_left hlt.le 2
      zify [hle, huv.le] at this ⊢
      linarith
    have hge : 2 * bu + 1 ≤ bv ^ 2 - bu ^ 2 := by
      have h1 : (bu + 1) ^ 2 ≤ bv ^ 2 := Nat.pow_le_pow_left hlt 2
      have h2 : (bu + 1) ^ 2 = bu ^ 2 + 2 * bu + 1 := by ring
      omega
    have h1 : a * (2 * bu + 1) ≤ v - u := by
      rw [hdiff]; exact Nat.mul_le_mul_left a hge
    have h2 : a * bu ^ 2 < (a * (2 * bu + 1)) ^ 2 := by
      have ha2 : a ≤ a ^ 2 := by nlinarith
      have hb2 : bu ^ 2 < (2 * bu + 1) ^ 2 := by nlinarith
      calc a * bu ^ 2 ≤ a ^ 2 * bu ^ 2 := Nat.mul_le_mul_right _ ha2
        _ < a ^ 2 * (2 * bu + 1) ^ 2 := Nat.mul_lt_mul_of_pos_left hb2 (by positivity)
        _ = (a * (2 * bu + 1)) ^ 2 := by ring
    have h3 : k ^ 2 < (v - u) ^ 2 := by
      calc k ^ 2 < n := hn
        _ ≤ n + u := Nat.le_add_right n u
        _ = a * bu ^ 2 := hnu
        _ < (a * (2 * bu + 1)) ^ 2 := h2
        _ ≤ (v - u) ^ 2 := Nat.pow_le_pow_left h1 2
    have : v - u < k := by omega
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux i j hi' hj' hlt heq
  · exact haux j i hj' hi' hgt heq.symm

lemma prod_sfPart_factorization {n k : ℕ} (p : ℕ) :
    (∏ i ∈ range k, sfPart (n + i)).factorization p =
      ((range k).filter (fun i => Odd ((n + i).factorization p))).card := by
  rw [Nat.factorization_prod (fun i _ => sfPart_ne_zero (n + i)), Finsupp.finsetSum_apply]
  simp_rw [sfPart_factorization]
  rw [Finset.sum_boole, Nat.cast_id]

lemma prod_sfPart_factorization_even {n k : ℕ} (hn : 0 < n)
    (hsq : IsSquare (n.ascFactorial k)) (p : ℕ) :
    Even ((∏ i ∈ range k, sfPart (n + i)).factorization p) := by
  have hev := even_factorization_of_isSquare hsq p
  rw [ascFactorial_eq_prod, Nat.factorization_prod (fun i _ => by omega),
      Finsupp.finsetSum_apply] at hev
  rw [Nat.factorization_prod (fun i _ => sfPart_ne_zero (n + i)), Finsupp.finsetSum_apply]
  have hmod : (∑ i ∈ range k, (sfPart (n + i)).factorization p) % 2 =
      (∑ i ∈ range k, (n + i).factorization p) % 2 := by
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    apply congrArg (· % 2)
    apply Finset.sum_congr rfl
    intro i _
    rw [sfPart_factorization]
    by_cases hodd : Odd ((n + i).factorization p)
    · rw [if_pos hodd]; rcases hodd with ⟨t, ht⟩; rw [ht]; omega
    · rw [if_neg hodd]
      rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩; rw [ht]; omega
  rw [Nat.even_iff] at hev ⊢
  omega

lemma prod_sfPart_factorization_eq_zero_of_ge {n k p : ℕ} (hn : 0 < n)
    (hsq : IsSquare (n.ascFactorial k)) (hp : k ≤ p) :
    (∏ i ∈ range k, sfPart (n + i)).factorization p = 0 := by
  rw [prod_sfPart_factorization, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi hodd
  have hi' := mem_range.mp hi
  have hp_pos : (n + i).factorization p ≠ 0 := by rcases hodd with ⟨t, ht⟩; omega
  have hpi : p ∣ n + i := Nat.dvd_of_factorization_pos hp_pos
  have heven := even_factorization_of_isSquare hsq p
  rw [ascFactorial_eq_prod, Nat.factorization_prod (fun j _ => by omega),
      Finsupp.finsetSum_apply] at heven
  have hsum : ∑ j ∈ range k, (n + j).factorization p = (n + i).factorization p := by
    apply Finset.sum_eq_single i
    · intro j hj hne
      have hj' := mem_range.mp hj
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpj
      have hdiff : p ∣ (if i ≤ j then j - i else i - j) := by
        split_ifs with hij
        · have : n + j = (n + i) + (j - i) := by omega
          rw [this] at hpj; exact (Nat.dvd_add_right hpi).mp hpj
        · have : n + i = (n + j) + (i - j) := by omega
          rw [this] at hpi; exact (Nat.dvd_add_right hpj).mp hpi
      have hpos : 0 < (if i ≤ j then j - i else i - j) := by split_ifs <;> omega
      have hle := Nat.le_of_dvd hpos hdiff
      split_ifs at hle <;> omega
    · intro h; exact absurd hi h
  rw [hsum] at heven
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-! ## Section 5.3: Fast periodic counting & upper bounds on `v_p(P)` -/

lemma card_dvd_range_le {n k p : ℕ} (hk : 1 ≤ k) (_hp : 1 ≤ p) :
    ((range k).filter (fun i => p ∣ n + i)).card ≤ (k - 1) / p + 1 := by
  set S := (range k).filter (fun i => p ∣ n + i)
  by_cases hne : S.Nonempty
  · let i0 := S.min' hne
    have hi0_mem : i0 ∈ S := Finset.min'_mem S hne
    have hi0_dvd : p ∣ n + i0 := (Finset.mem_filter.mp hi0_mem).2
    have hinj : Set.InjOn (fun i => (i - i0) / p) (S : Set ℕ) := by
      intro a ha b hb hab
      have ha_ge : i0 ≤ a := Finset.min'_le S a ha
      have hb_ge : i0 ≤ b := Finset.min'_le S b hb
      have ha_dvd : p ∣ a - i0 := by
        have h1 : p ∣ n + a := (Finset.mem_filter.mp ha).2
        have h2 : n + a = (n + i0) + (a - i0) := by omega
        rw [h2] at h1; exact (Nat.dvd_add_right hi0_dvd).mp h1
      have hb_dvd : p ∣ b - i0 := by
        have h1 : p ∣ n + b := (Finset.mem_filter.mp hb).2
        have h2 : n + b = (n + i0) + (b - i0) := by omega
        rw [h2] at h1; exact (Nat.dvd_add_right hi0_dvd).mp h1
      have hmul : p * ((a - i0) / p) = p * ((b - i0) / p) := congrArg (p * ·) hab
      rw [Nat.mul_div_cancel' ha_dvd, Nat.mul_div_cancel' hb_dvd] at hmul
      omega
    have hmaps : Set.MapsTo (fun i => (i - i0) / p) (S : Set ℕ) (range ((k - 1) / p + 1) : Set ℕ) := by
      intro a ha
      have ha_lt : a < k := mem_range.mp (Finset.mem_filter.mp ha).1
      rw [mem_coe, mem_range]
      dsimp only
      have : (a - i0) / p ≤ (k - 1) / p := Nat.div_le_div_right (by omega)
      omega
    calc S.card ≤ (range ((k - 1) / p + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = (k - 1) / p + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma prod_sfPart_factorization_le_div_add_one {n k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (∏ i ∈ range k, sfPart (n + i)).factorization p ≤ (k - 1) / p + 1 := by
  rw [prod_sfPart_factorization]
  calc ((range k).filter (fun i => Odd ((n + i).factorization p))).card
      ≤ ((range k).filter (fun i => p ∣ n + i)).card := by
        apply Finset.card_le_card
        intro i hi
        have h1 := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨h1.1, ?_⟩
        exact Nat.dvd_of_factorization_pos (by rcases h1.2 with ⟨t, ht⟩; omega)
    _ ≤ (k - 1) / p + 1 := card_dvd_range_le hk hp

private def countMod (pred : ℕ → Bool) (M r : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => countMod pred M r s + if pred ((r + s) % M) then 1 else 0

private lemma card_filter_eq_countMod (pred : ℕ → Bool) (M r : ℕ) :
    ∀ s, ((range s).filter (fun j => pred ((r + j) % M))).card = countMod pred M r s
  | 0 => by simp [countMod]
  | s + 1 => by
      rw [Finset.range_add_one, Finset.filter_insert, countMod]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp), card_filter_eq_countMod pred M r s]
      · rw [card_filter_eq_countMod pred M r s, add_zero]

private def checkBlock (pred : ℕ → Bool) (M c K r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, s, cnt =>
    decide (cnt * M ≤ c * s + K) &&
    checkBlock pred M c K r fuel (s + 1) (cnt + if pred ((r + s) % M) then 1 else 0)

private lemma checkBlock_sound (pred : ℕ → Bool) (M c K r : ℕ) :
    ∀ fuel s cnt, cnt = countMod pred M r s →
      checkBlock pred M c K r fuel s cnt = true →
      ∀ t, s ≤ t → t < s + fuel → countMod pred M r t * M ≤ c * t + K
  | 0, _, _, _, _, _, h1, h2 => by omega
  | fuel + 1, s, cnt, hcnt, hok, t, h1, h2 => by
      unfold checkBlock at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      by_cases ht : t = s
      · subst ht; rw [← hcnt]; exact hok.1
      · exact checkBlock_sound pred M c K r fuel (s + 1)
          (cnt + if pred ((r + s) % M) then 1 else 0)
          (by rw [countMod, hcnt]) hok.2 t (by omega) (by omega)

private def checkAllBlocks (pred : ℕ → Bool) (M c K : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 =>
    decide (countMod pred M r M ≤ c) &&
    checkBlock pred M c K r M 0 0 &&
    checkAllBlocks pred M c K r

private lemma checkAllBlocks_sound (pred : ℕ → Bool) (M c K : ℕ) :
    ∀ R, checkAllBlocks pred M c K R = true →
      (∀ r < R, countMod pred M r M ≤ c) ∧
      (∀ r < R, ∀ s < M, countMod pred M r s * M ≤ c * s + K)
  | 0, _ => ⟨fun _ h => by omega, fun _ h => by omega⟩
  | R + 1, hok => by
      unfold checkAllBlocks at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨ih1, ih2⟩ := checkAllBlocks_sound pred M c K R hok.2
      refine ⟨fun r hr => ?_, fun r hr s hs => ?_⟩
      · by_cases h : r = R
        · subst h; exact hok.1.1
        · exact ih1 r (by omega)
      · by_cases h : r = R
        · subst h
          exact checkBlock_sound pred M c K r M 0 0 rfl hok.1.2 s (Nat.zero_le _) (by omega)
        · exact ih2 r (by omega) s hs

lemma card_filter_mod_linear_K (M c K : ℕ) (hM : 0 < M) (pred : ℕ → Bool)
    (hfull : ∀ r < M, countMod pred M r M ≤ c)
    (hrem : ∀ r < M, ∀ s < M, countMod pred M r s * M ≤ c * s + K)
    (n k : ℕ) :
    ((range k).filter (fun i => pred ((n + i) % M))).card * M ≤ c * k + K := by
  have hmain : ∀ q r, r < M →
      ((range (M * q + r)).filter (fun i => pred ((n + i) % M))).card * M ≤
        c * (M * q + r) + K := by
    intro q
    induction q with
    | zero =>
      intro r hr
      simp only [mul_zero, zero_add]
      have h1 : ((range r).filter (fun i => pred ((n + i) % M))).card =
          countMod pred M (n % M) r := by
        rw [← card_filter_eq_countMod]
        congr 1; ext j
        simp only [mem_filter, mem_range]
        have : (n + j) % M = (n % M + j) % M := by
          conv_lhs => rw [Nat.add_mod]
          conv_rhs => rw [Nat.add_mod]
          rw [Nat.mod_mod]
        rw [this]
      rw [h1]
      exact hrem (n % M) (Nat.mod_lt n hM) r hr
    | succ q ih =>
      intro r hr
      have hsplit : M * (q + 1) + r = (M * q + r) + M := by ring
      rw [hsplit]
      have hcard : ((range ((M * q + r) + M)).filter (fun i => pred ((n + i) % M))).card =
          ((range (M * q + r)).filter (fun i => pred ((n + i) % M))).card +
          countMod pred M ((n + (M * q + r)) % M) M := by
        rw [Finset.range_add, Finset.filter_union, Finset.card_union_of_disjoint]
        · congr 1
          rw [Finset.filter_map, Finset.card_map, ← card_filter_eq_countMod]
          congr 1; ext j
          simp only [mem_filter, mem_range, Function.comp_apply, addLeftEmbedding_apply]
          have : (n + (M * q + r + j)) % M = ((n + (M * q + r)) % M + j) % M := by
            rw [← add_assoc]
            conv_lhs => rw [Nat.add_mod]
            conv_rhs => rw [Nat.add_mod]
            rw [Nat.mod_mod]
          rw [this]
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := mem_range.mp (Finset.mem_filter.mp hx1).1
          have h2 := Finset.mem_map.mp (Finset.mem_filter.mp hx2).1
          rcases h2 with ⟨y, _, rfl⟩
          simp only [addLeftEmbedding_apply] at h1
          omega
      rw [hcard, Nat.add_mul]
      have htail : countMod pred M ((n + (M * q + r)) % M) M ≤ c :=
        hfull _ (Nat.mod_lt _ hM)
      have h2 := ih r hr
      have h3 : countMod pred M ((n + (M * q + r)) % M) M * M ≤ c * M :=
        Nat.mul_le_mul_right M htail
      nlinarith
  have hq := hmain (k / M) (k % M) (Nat.mod_lt k hM)
  rwa [Nat.div_add_mod] at hq

private def pred2 (r : ℕ) : Bool :=
  r % 2 == 0 && r % 8 != 4 && r % 32 != 16

private def pred3 (r : ℕ) : Bool :=
  r % 3 == 0 && r % 27 != 9 && r % 27 != 18

private lemma pred2_of_odd_fac2 {x : ℕ} (hodd : Odd (x.factorization 2)) :
    pred2 (x % 32) = true := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hodd
  have h2 : 2 ∣ x := Nat.dvd_of_factorization_pos (by rcases hodd with ⟨t, ht⟩; omega)
  have hne4 : x % 8 ≠ 4 := by
    intro h4
    have h4dvd : 2 ^ 2 ∣ x := by omega
    have h8ndvd : ¬ 2 ^ 3 ∣ x := by omega
    have hge : 2 ≤ x.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mp h4dvd
    have hlt : ¬ 3 ≤ x.factorization 2 := fun h =>
      h8ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hx0).mpr h)
    have : x.factorization 2 = 2 := by omega
    rw [this] at hodd; exact (by decide : ¬ Odd 2) hodd
  have hne16 : x % 32 ≠ 16 := by
    intro h16
    have h16dvd : 2 ^ 4 ∣ x := by omega
    have h32ndvd : ¬ 2 ^ 5 ∣ x := by omega
    have hge : 4 ≤ x.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mp h16dvd
    have hlt : ¬ 5 ≤ x.factorization 2 := fun h =>
      h32ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hx0).mpr h)
    have : x.factorization 2 = 4 := by omega
    rw [this] at hodd; exact (by decide : ¬ Odd 4) hodd
  simp only [pred2, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨by omega, by omega⟩, by omega⟩

private lemma pred3_of_odd_fac3 {x : ℕ} (hodd : Odd (x.factorization 3)) :
    pred3 (x % 27) = true := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hodd
  have h3 : 3 ∣ x := Nat.dvd_of_factorization_pos (by rcases hodd with ⟨t, ht⟩; omega)
  have hne9 : x % 27 ≠ 9 := by
    intro h9
    have h9dvd : 3 ^ 2 ∣ x := by omega
    have h27ndvd : ¬ 3 ^ 3 ∣ x := by omega
    have hge : 2 ≤ x.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hx0).mp h9dvd
    have hlt : ¬ 3 ≤ x.factorization 3 := fun h =>
      h27ndvd ((Nat.prime_three.pow_dvd_iff_le_factorization hx0).mpr h)
    have : x.factorization 3 = 2 := by omega
    rw [this] at hodd; exact (by decide : ¬ Odd 2) hodd
  have hne18 : x % 27 ≠ 18 := by
    intro h18
    have h9dvd : 3 ^ 2 ∣ x := by omega
    have h27ndvd : ¬ 3 ^ 3 ∣ x := by omega
    have hge : 2 ≤ x.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hx0).mp h9dvd
    have hlt : ¬ 3 ≤ x.factorization 3 := fun h =>
      h27ndvd ((Nat.prime_three.pow_dvd_iff_le_factorization hx0).mpr h)
    have : x.factorization 3 = 2 := by omega
    rw [this] at hodd; exact (by decide : ¬ Odd 2) hodd
  simp only [pred3, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨⟨by omega, by omega⟩, by omega⟩

lemma prod_sfPart_factorization_two_le (n k : ℕ) :
    (∏ i ∈ range k, sfPart (n + i)).factorization 2 ≤ 11 * k / 32 + 2 := by
  have hok : checkAllBlocks pred2 32 11 64 32 = true := by decide +kernel
  obtain ⟨hf, hr⟩ := checkAllBlocks_sound pred2 32 11 64 32 hok
  have hmul := card_filter_mod_linear_K 32 11 64 (by norm_num) pred2 hf hr n k
  rw [prod_sfPart_factorization]
  have hle : ((range k).filter (fun i => Odd ((n + i).factorization 2))).card ≤
      ((range k).filter (fun i => pred2 ((n + i) % 32))).card := by
    apply Finset.card_le_card
    intro i hi
    have h := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h.1, pred2_of_odd_fac2 h.2⟩
  omega

lemma prod_sfPart_factorization_two_le_three_of_le_eight {n k : ℕ} (hk : k ≤ 8) :
    (∏ i ∈ range k, sfPart (n + i)).factorization 2 ≤ 3 := by
  have hfin : (List.range 32).all (fun r => decide (countMod pred2 32 r 8 ≤ 3)) = true := by
    decide +kernel
  rw [prod_sfPart_factorization]
  calc ((range k).filter (fun i => Odd ((n + i).factorization 2))).card
      ≤ ((range 8).filter (fun i => pred2 ((n + i) % 32))).card := by
        apply Finset.card_le_card
        intro i hi
        have h := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h.1; omega), pred2_of_odd_fac2 h.2⟩
    _ = countMod pred2 32 (n % 32) 8 := by
        rw [← card_filter_eq_countMod]
        congr 1; ext j
        simp only [mem_filter, mem_range]
        have : (n + j) % 32 = (n % 32 + j) % 32 := by omega
        rw [this]
    _ ≤ 3 := by
        have h1 := List.all_eq_true.mp hfin (n % 32) (List.mem_range.mpr (Nat.mod_lt n (by norm_num)))
        exact of_decide_eq_true h1

lemma prod_sfPart_factorization_three_le (n k : ℕ) :
    (∏ i ∈ range k, sfPart (n + i)).factorization 3 ≤ 7 * k / 27 + 2 := by
  have hok : checkAllBlocks pred3 27 7 54 27 = true := by decide +kernel
  obtain ⟨hf, hr⟩ := checkAllBlocks_sound pred3 27 7 54 27 hok
  have hmul := card_filter_mod_linear_K 27 7 54 (by norm_num) pred3 hf hr n k
  rw [prod_sfPart_factorization]
  have hle : ((range k).filter (fun i => Odd ((n + i).factorization 3))).card ≤
      ((range k).filter (fun i => pred3 ((n + i) % 27))).card := by
    apply Finset.card_le_card
    intro i hi
    have h := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨h.1, pred3_of_odd_fac3 h.2⟩
  omega

/-! ## Section 5.4: Squarefree density lower bound (`25/16`) -/

private def predSf (r : ℕ) : Bool :=
  r % 4 != 0 && r % 9 != 0 && r % 25 != 0

set_option maxRecDepth 8192 in
lemma card_no_4_9_25_le (M : ℕ) :
    25 * ((Icc 1 M).filter (fun x => ¬ 4 ∣ x ∧ ¬ 9 ∣ x ∧ ¬ 25 ∣ x)).card ≤ 16 * M + 57 := by
  have hfull : countMod predSf 900 1 900 ≤ 576 := by decide +kernel
  have hrem_ok : checkBlock predSf 900 576 2052 1 900 0 0 = true := by decide +kernel
  have hrem : ∀ s < 900, countMod predSf 900 1 s * 900 ≤ 576 * s + 2052 :=
    fun s hs => checkBlock_sound predSf 900 576 2052 1 900 0 0 rfl hrem_ok s (Nat.zero_le _) (by omega)
  have hmain : ∀ q r, r < 900 →
      ((range (900 * q + r)).filter (fun i => predSf ((1 + i) % 900))).card * 900 ≤
        576 * (900 * q + r) + 2052 := by
    intro q
    induction q with
    | zero =>
      intro r hr
      simp only [mul_zero, zero_add]
      rw [card_filter_eq_countMod]
      exact hrem r hr
    | succ q ih =>
      intro r hr
      have hsplit : 900 * (q + 1) + r = (900 * q + r) + 900 := by ring
      rw [hsplit]
      have hcard : ((range ((900 * q + r) + 900)).filter (fun i => predSf ((1 + i) % 900))).card =
          ((range (900 * q + r)).filter (fun i => predSf ((1 + i) % 900))).card +
          countMod predSf 900 1 900 := by
        rw [Finset.range_add, Finset.filter_union, Finset.card_union_of_disjoint]
        · congr 1
          rw [Finset.filter_map, Finset.card_map, ← card_filter_eq_countMod]
          refine Finset.card_bij (fun j _ => (r + j) % 900)
            (fun j hj => by
              have h := Finset.mem_filter.mp hj
              refine Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
              have heq : (1 + (r + j) % 900) % 900 = (1 + (900 * q + r + j)) % 900 := by omega
              rw [heq]; exact h.2)
            (fun a ha b hb hab => by
              have ha' := mem_range.mp (Finset.mem_filter.mp ha).1
              have hb' := mem_range.mp (Finset.mem_filter.mp hb).1
              omega)
            (fun y hy => by
              have h := Finset.mem_filter.mp hy
              have hy' := mem_range.mp h.1
              refine ⟨(y + 900 - r) % 900, Finset.mem_filter.mpr
                ⟨mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩, by omega⟩
              have heq : (1 + (900 * q + r + (y + 900 - r) % 900)) % 900 = (1 + y) % 900 := by omega
              simp only [Function.comp_apply, addLeftEmbedding_apply]
              rw [heq]; exact h.2)
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := mem_range.mp (Finset.mem_filter.mp hx1).1
          have h2 := Finset.mem_map.mp (Finset.mem_filter.mp hx2).1
          rcases h2 with ⟨y, _, rfl⟩
          simp only [addLeftEmbedding_apply] at h1
          omega
      rw [hcard, Nat.add_mul]
      have h2 := ih r hr
      have h3 : countMod predSf 900 1 900 * 900 ≤ 576 * 900 := Nat.mul_le_mul_right 900 hfull
      exact (Nat.add_le_add h2 h3).trans (le_of_eq (by ring))
  have hM := hmain (M / 900) (M % 900) (Nat.mod_lt M (by norm_num))
  rw [Nat.div_add_mod] at hM
  have heq : ((Icc 1 M).filter (fun x => ¬ 4 ∣ x ∧ ¬ 9 ∣ x ∧ ¬ 25 ∣ x)).card =
      ((range M).filter (fun i => predSf ((1 + i) % 900))).card := by
    refine Finset.card_bij (fun x _ => x - 1)
      (fun x hx => by
        have h := Finset.mem_filter.mp hx
        have hx1 := (Finset.mem_Icc.mp h.1).1
        have hx2 := (Finset.mem_Icc.mp h.1).2
        refine Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        simp only [predSf, Bool.and_eq_true, bne_iff_ne]
        have h1 : 1 + (x - 1) = x := by omega
        rw [h1]
        have hd4 : ¬ 4 ∣ x := h.2.1
        have hd9 : ¬ 9 ∣ x := h.2.2.1
        have hd25 : ¬ 25 ∣ x := h.2.2.2
        refine ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun a ha b hb hab => by
        have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        omega)
      (fun i hi => by
        have h := Finset.mem_filter.mp hi
        have hi' := mem_range.mp h.1
        refine ⟨1 + i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        simp only [predSf, Bool.and_eq_true, bne_iff_ne] at h
        refine ⟨by omega, by omega, by omega⟩)
  rw [heq]
  omega

private lemma getD_eq_getElem {L : List ℕ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 = L[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma prod_sf_lower_bound {S : Finset ℕ} {k : ℕ} (hk : 3 ≤ k) (hcard : S.card = k)
    (hsf : ∀ x ∈ S, 0 < x ∧ Squarefree x) :
    6 * 25 ^ (k - 3) * (k - 3).factorial ≤ 16 ^ (k - 3) * ∏ x ∈ S, x := by
  let L := S.sort (· ≤ ·)
  have hlen : L.length = k := by rw [Finset.length_sort, hcard]
  have hprod : ∏ x ∈ S, x = L.prod := by
    change (S.val.map id).prod = L.prod
    rw [Multiset.map_id, ← Finset.sort_eq (r := (· ≤ ·)), Multiset.prod_coe]
  have hsorted : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hmem : ∀ j (hj : j < L.length), L[j] ∈ S := fun j hj =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hle_elem : ∀ j (hj : j < k), 25 * (j + 1) ≤ 16 * L.getD j 0 + 57 := by
    intro j hj
    have hj' : j < L.length := by omega
    rw [getD_eq_getElem hj']
    let sub := (range (j + 1)).image (fun t => L.getD t 0)
    have hsub_card : sub.card = j + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have ha' : a < L.length := by have := mem_range.mp ha; omega
      have hb' : b < L.length := by have := mem_range.mp hb; omega
      dsimp only at hab
      rw [getD_eq_getElem ha', getD_eq_getElem hb'] at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd hab (ne_of_lt (List.pairwise_iff_getElem.mp hsorted a b ha' hb' hlt))
      · exact absurd hab.symm (ne_of_lt (List.pairwise_iff_getElem.mp hsorted b a hb' ha' hgt))
    have hsub_le : sub ⊆ (Icc 1 L[j]).filter (fun x => ¬ 4 ∣ x ∧ ¬ 9 ∣ x ∧ ¬ 25 ∣ x) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have ht' : t < L.length := by have := mem_range.mp ht; omega
      rw [getD_eq_getElem ht']
      have hxt := hsf _ (hmem t ht')
      have hle_j : L[t] ≤ L[j] := by
        by_cases htj : t = j
        · subst htj; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsorted t j ht' hj' (by have := mem_range.mp ht; omega)).le
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxt.1, hle_j⟩, ?_, ?_, ?_⟩
      · intro hd; exact absurd (hxt.2 2 (by simpa using hd)) (by decide)
      · intro hd; exact absurd (hxt.2 3 (by simpa using hd)) (by decide)
      · intro hd; exact absurd (hxt.2 5 (by simpa using hd)) (by decide)
    have hcard_le := Finset.card_le_card hsub_le
    rw [hsub_card] at hcard_le
    exact (Nat.mul_le_mul_left 25 hcard_le).trans (card_no_4_9_25_le _)
  have hL0 : 1 ≤ L.getD 0 0 := by
    rw [getD_eq_getElem (by omega)]; exact (hsf _ (hmem 0 (by omega))).1
  have hL1 : 2 ≤ L.getD 1 0 := by
    rw [getD_eq_getElem (by omega)]
    have h0 := (hsf _ (hmem 0 (by omega))).1
    have h01 := List.pairwise_iff_getElem.mp hsorted 0 1 (by omega) (by omega) (by omega)
    omega
  have hL2 : 3 ≤ L.getD 2 0 := by
    rw [getD_eq_getElem (by omega)]
    have h0 := (hsf _ (hmem 0 (by omega))).1
    have h01 := List.pairwise_iff_getElem.mp hsorted 0 1 (by omega) (by omega) (by omega)
    have h12 := List.pairwise_iff_getElem.mp hsorted 1 2 (by omega) (by omega) (by omega)
    omega
  have hprod_fin : L.prod = ∏ j ∈ range k, L.getD j 0 := by
    have hlist : ∀ (M : List ℕ), M.prod = ∏ j ∈ range M.length, M.getD j 0 := by
      intro M
      induction M with
      | nil => simp
      | cons a tl ih =>
        rw [List.prod_cons, List.length_cons, Finset.prod_range_succ', ih]
        simp [mul_comm]
    rw [hlist L, hlen]
  rw [hprod, hprod_fin]
  have hsplit : ∏ j ∈ range k, L.getD j 0 =
      (L.getD 0 0 * L.getD 1 0 * L.getD 2 0) * ∏ j ∈ Ico 3 k, L.getD j 0 := by
    have hunion : range k = ({0, 1, 2} : Finset ℕ) ∪ Ico 3 k := by
      ext x; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
    rw [hunion, Finset.prod_union]
    · simp [Finset.prod_insert, mul_assoc]
    · rw [Finset.disjoint_left]; intro x hx; simp only [mem_insert, mem_singleton, mem_Ico] at hx ⊢; omega
  rw [hsplit]
  have hhead : 6 ≤ L.getD 0 0 * L.getD 1 0 * L.getD 2 0 := by
    have h01 : 2 ≤ L.getD 0 0 * L.getD 1 0 := Nat.mul_le_mul hL0 hL1
    exact (Nat.mul_le_mul h01 hL2)
  have htail : 25 ^ (k - 3) * (k - 3).factorial ≤ 16 ^ (k - 3) * ∏ j ∈ Ico 3 k, L.getD j 0 := by
    have h1 : ∏ j ∈ Ico 3 k, (25 * (j - 2)) ≤ ∏ j ∈ Ico 3 k, (16 * L.getD j 0) := by
      apply Finset.prod_le_prod'
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      have := hle_elem j hj'.2
      omega
    have hL : ∏ j ∈ Ico 3 k, (25 * (j - 2)) = 25 ^ (k - 3) * (k - 3).factorial := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
      congr 1
      have hfac : ∀ m, ∏ j ∈ Ico 3 (m + 3), (j - 2) = m.factorial := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show m + 1 + 3 = (m + 3) + 1 by omega, Finset.prod_Ico_succ_top (by omega),
              ih, Nat.factorial_succ]
          have : m + 3 - 2 = m + 1 := by omega
          rw [this, mul_comm]
      have hk3 : k = (k - 3) + 3 := by omega
      conv_lhs => rw [hk3]
      exact hfac (k - 3)
    have hR : ∏ j ∈ Ico 3 k, (16 * L.getD j 0) = 16 ^ (k - 3) * ∏ j ∈ Ico 3 k, L.getD j 0 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
    rwa [hL, hR] at h1
  calc 6 * 25 ^ (k - 3) * (k - 3).factorial
      = 6 * (25 ^ (k - 3) * (k - 3).factorial) := by ring
    _ ≤ (L.getD 0 0 * L.getD 1 0 * L.getD 2 0) *
        (16 ^ (k - 3) * ∏ j ∈ Ico 3 k, L.getD j 0) := Nat.mul_le_mul hhead htail
    _ = 16 ^ (k - 3) * ((L.getD 0 0 * L.getD 1 0 * L.getD 2 0) *
        ∏ j ∈ Ico 3 k, L.getD j 0) := by ring

/-! ## Section 5.5: Analytic contradiction for `k ≥ 781` -/

private lemma primorial_factorization {x p : ℕ} (hp : p.Prime) (hpx : p ≤ x) :
    (primorial x).factorization p = 1 := by
  unfold primorial
  have hne : ∀ q ∈ (range (x + 1)).filter Nat.Prime, q ≠ 0 :=
    fun q hq => (Finset.mem_filter.mp hq).2.ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hmem : p ∈ (range (x + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  rw [Finset.sum_eq_single p]
  · exact hp.factorization_self
  · intro q hq hqp
    rw [(Finset.mem_filter.mp hq).2.factorization, Finsupp.single_eq_of_ne (Ne.symm hqp)]
  · intro h; exact absurd hmem h

private lemma factorial_factorization_ge_sum {n p m : ℕ} (hp : p.Prime) :
    ∑ i ∈ Ico 1 (m + 1), n / p ^ i ≤ n.factorial.factorization p := by
  have hb : Nat.log p n < max (m + 1) (Nat.log p n + 1) := by omega
  rw [factorization_factorial_eq hp hb]
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (le_max_left _ _))

private lemma step5_hAB :
    3050 * (480 ^ 40 * 16 ^ 200) ≤ 25 ^ 200 * 2 ^ 129 * 3 ^ 47 * 5 ^ 9 * 7 ^ 4 * 11 := by
  norm_num

private lemma step5_hstep_poly : 795 ^ 200 ≤ 3050 * 793 ^ 200 := by
  norm_num

private lemma step5_hbase_rem :
    480 ^ 80 * (794 * 793) ^ 200 * (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197) <
      6 ^ 200 * 3050 ^ 792 := by
  have h480 : 480 ^ 80 < 3050 ^ 63 := by
    have h1 : 480 ^ 9 < 3050 ^ 7 := by norm_num
    have h2 : 480 ^ 8 < 3050 ^ 7 := by norm_num
    calc 480 ^ 80 = (480 ^ 9) ^ 8 * 480 ^ 8 := by rw [← pow_mul, ← pow_add]
      _ < (3050 ^ 7) ^ 8 * 3050 ^ 7 := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left h1 (by omega)) h2
      _ = 3050 ^ 63 := by rw [← pow_mul, ← pow_add]
  have h794 : (794 * 793) ^ 200 < 3050 ^ 334 := by
    have h1 : (794 * 793) ^ 3 < 3050 ^ 5 := by norm_num
    have h2 : (794 * 793) ^ 2 < 3050 ^ 4 := by norm_num
    calc (794 * 793) ^ 200 = ((794 * 793) ^ 3) ^ 66 * (794 * 793) ^ 2 := by rw [← pow_mul, ← pow_add]
      _ < (3050 ^ 5) ^ 66 * 3050 ^ 4 := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left h1 (by omega)) h2
      _ = 3050 ^ 334 := by rw [← pow_mul, ← pow_add]
  have h2 : 2 ^ 1013 < 3050 ^ 89 := by
    have ha : 2 ^ 23 < 3050 ^ 2 := by norm_num
    have hb : 2 ^ 1 < 3050 ^ 1 := by norm_num
    calc 2 ^ 1013 = (2 ^ 23) ^ 44 * 2 ^ 1 := by rw [← pow_mul, ← pow_add]
      _ < (3050 ^ 2) ^ 44 * 3050 ^ 1 := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left ha (by omega)) hb
      _ = 3050 ^ 89 := by rw [← pow_mul, ← pow_add]
  have h3 : 3 ^ 859 < 3050 ^ 119 := by
    have ha : 3 ^ 29 < 3050 ^ 4 := by norm_num
    have hb : 3 ^ 18 < 3050 ^ 3 := by norm_num
    calc 3 ^ 859 = (3 ^ 29) ^ 29 * 3 ^ 18 := by rw [← pow_mul, ← pow_add]
      _ < (3050 ^ 4) ^ 29 * 3050 ^ 3 := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left ha (by omega)) hb
      _ = 3050 ^ 119 := by rw [← pow_mul, ← pow_add]
  have h5 : 5 ^ 373 < 3050 ^ 78 := by
    have ha : 5 ^ 24 < 3050 ^ 5 := by norm_num
    have hb : 5 ^ 13 < 3050 ^ 3 := by norm_num
    calc 5 ^ 373 = (5 ^ 24) ^ 15 * 5 ^ 13 := by rw [← pow_mul, ← pow_add]
      _ < (3050 ^ 5) ^ 15 * 3050 ^ 3 := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left ha (by omega)) hb
      _ = 3050 ^ 78 := by rw [← pow_mul, ← pow_add]
  have h7 : 7 ^ 188 < 3050 ^ 47 := by
    have ha : 7 ^ 4 < 3050 := by norm_num
    calc 7 ^ 188 = (7 ^ 4) ^ 47 := by rw [← pow_mul]
      _ < 3050 ^ 47 := Nat.pow_lt_pow_left ha (by omega)
  have h11 : 11 ^ 197 < 3050 ^ 60 := by
    have ha : 11 ^ 10 < 3050 ^ 3 := by norm_num
    have hb : 11 ^ 7 < 3050 ^ 3 := by norm_num
    calc 11 ^ 197 = (11 ^ 10) ^ 19 * 11 ^ 7 := by rw [← pow_mul, ← pow_add]
      _ < (3050 ^ 3) ^ 19 * 3050 ^ 3 := Nat.mul_lt_mul'' (Nat.pow_lt_pow_left ha (by omega)) hb
      _ = 3050 ^ 60 := by rw [← pow_mul, ← pow_add]
  have hmul : 480 ^ 80 * (794 * 793) ^ 200 * 2 ^ 1013 * 3 ^ 859 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197 <
      3050 ^ 790 := by
    calc 480 ^ 80 * (794 * 793) ^ 200 * 2 ^ 1013 * 3 ^ 859 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197
        < 3050 ^ 63 * 3050 ^ 334 * 3050 ^ 89 * 3050 ^ 119 * 3050 ^ 78 * 3050 ^ 47 * 3050 ^ 60 := by gcongr
      _ = 3050 ^ 790 := by simp only [← pow_add]
  have hle792 : 3050 ^ 790 ≤ 3050 ^ 792 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h6 : 6 ^ 200 = 2 ^ 200 * 3 ^ 200 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
  have hsplit : 480 ^ 80 * (794 * 793) ^ 200 * (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197) =
      6 ^ 200 * (480 ^ 80 * (794 * 793) ^ 200 * 2 ^ 1013 * 3 ^ 859 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197) := by
    rw [h6, show (1213 : ℕ) = 200 + 1013 by norm_num, show (1059 : ℕ) = 200 + 859 by norm_num,
        pow_add, pow_add]
    generalize 480 ^ 80 = x0; generalize (794 * 793) ^ 200 = x1
    generalize 2 ^ 200 = x2a; generalize 2 ^ 1013 = x2b
    generalize 3 ^ 200 = x3a; generalize 3 ^ 859 = x3b
    generalize 5 ^ 373 = x5; generalize 7 ^ 188 = x7; generalize 11 ^ 197 = x11
    ring
  rw [hsplit]
  exact Nat.mul_lt_mul_of_pos_left (hmul.trans_le hle792) (by positivity)

private lemma mul_rearr_base_L (x1 x2 x3 x4 x5 : ℕ) :
    x1 * x2 * (x3 * x4 * x5) = (x1 * x3 * x2 * x4) * x5 := by ring

private lemma mul_rearr_base_R (x6 x25 a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : ℕ) :
    x25 * (a1 * a2) * (b1 * b2) * (c1 * c2) * (d1 * d2) * (e1 * e2) * x6 =
      (x6 * x25 * (a1 * b1 * c1 * d1 * e1)) * (a2 * b2 * c2 * d2 * e2) := by ring

private lemma mul_rearr_step_L1 (a b c d e : ℕ) :
    a * b * (c * d) * e = a * c * (b * d) * e := by ring

private lemma mul_rearr_step_L2 (a b c d : ℕ) :
    a * b * c * (3050 * d) = (a * b * d) * (3050 * c) := by ring

private lemma mul_rearr_step_R (x6 a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 : ℕ) :
    x6 * (a1 * a2) * ((b1 * b2) * (c1 * c2) * (d1 * d2) * (e1 * e2) * (f1 * f2)) =
      (x6 * a1 * (b1 * c1 * d1 * e1 * f1)) * (a2 * b2 * c2 * d2 * e2 * f2) := by ring

private lemma step5_base_L_eq (q e1 e2 _x3 x4 x5 : ℕ)
    (he1 : e1 = 40 * q + 80) (he2 : e2 = 200 * q) :
    (480 ^ 40 * 16 ^ 200) ^ q * (480 ^ 80 * x4 * x5) =
      (480 ^ e1 * 16 ^ e2 * x4) * x5 := by
  rw [he1, he2, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.pow_add]
  exact mul_rearr_base_L _ _ _ _ _

private lemma step5_base_R_eq (q x6 a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : ℕ)
    (ha : 129 * q = a1 + a2) (hb : 47 * q = b1 + b2) (hc : 9 * q = c1 + c2)
    (hd : 4 * q = d1 + d2) (he : q = e1 + e2) :
    (25 ^ 200 * 2 ^ 129 * 3 ^ 47 * 5 ^ 9 * 7 ^ 4 * 11) ^ q * x6 =
      (x6 * 25 ^ (200 * q) * (2 ^ a1 * 3 ^ b1 * 5 ^ c1 * 7 ^ d1 * 11 ^ e1)) *
        (2 ^ a2 * 3 ^ b2 * 5 ^ c2 * 7 ^ d2 * 11 ^ e2) := by
  conv_lhs => simp only [Nat.mul_pow, ← Nat.pow_mul]
  rw [ha, hb, hc, hd, show 11 ^ q = 11 ^ (e1 + e2) by rw [he]]
  simp only [Nat.pow_add]
  exact mul_rearr_base_R _ _ _ _ _ _ _ _ _ _ _ _

private lemma step5_base_795 :
    480 ^ (40 * (795 - 1)) * 16 ^ (200 * (795 - 3)) * ((795 - 1) * (795 - 2)) ^ 200 <
      6 ^ 200 * 25 ^ (200 * (795 - 3)) *
        (2 ^ (129 * 795 - 1600) * 3 ^ (47 * 795 - 1200) * 5 ^ (9 * 795 - 400) *
          7 ^ (4 * 795 - 200) * 11 ^ (795 - 200)) := by
  have hmul := Nat.mul_lt_mul_of_pos_left step5_hbase_rem
    (show 0 < (480 ^ 40 * 16 ^ 200) ^ 792 by positivity)
  have hBA : (480 ^ 40 * 16 ^ 200) ^ 792 * 3050 ^ 792 ≤
      (25 ^ 200 * 2 ^ 129 * 3 ^ 47 * 5 ^ 9 * 7 ^ 4 * 11) ^ 792 := by
    rw [← mul_pow, mul_comm]; exact Nat.pow_le_pow_left step5_hAB 792
  have hL : (480 ^ 40 * 16 ^ 200) ^ 792 *
      (480 ^ 80 * (794 * 793) ^ 200 * (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197)) =
      (480 ^ (40 * (795 - 1)) * 16 ^ (200 * (795 - 3)) * ((795 - 1) * (795 - 2)) ^ 200) *
        (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197) := by
    have h3 : (795 - 1) * (795 - 2) = 794 * 793 := by norm_num
    rw [h3]
    exact step5_base_L_eq 792 (40 * (795 - 1)) (200 * (795 - 3)) (480 ^ 80) ((794 * 793) ^ 200)
      (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197) (by norm_num) (by norm_num)
  have hR : (25 ^ 200 * 2 ^ 129 * 3 ^ 47 * 5 ^ 9 * 7 ^ 4 * 11) ^ 792 * 6 ^ 200 =
      (6 ^ 200 * 25 ^ (200 * (795 - 3)) *
        (2 ^ (129 * 795 - 1600) * 3 ^ (47 * 795 - 1200) * 5 ^ (9 * 795 - 400) *
          7 ^ (4 * 795 - 200) * 11 ^ (795 - 200))) *
        (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197) := by
    have e25 : 200 * (795 - 3) = 200 * 792 := by norm_num
    rw [e25]
    exact step5_base_R_eq 792 (6 ^ 200)
      (129 * 795 - 1600) 1213 (47 * 795 - 1200) 1059 (9 * 795 - 400) 373
      (4 * 795 - 200) 188 (795 - 200) 197
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcomb :
      (480 ^ (40 * (795 - 1)) * 16 ^ (200 * (795 - 3)) * ((795 - 1) * (795 - 2)) ^ 200) *
        (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197) <
      (6 ^ 200 * 25 ^ (200 * (795 - 3)) *
        (2 ^ (129 * 795 - 1600) * 3 ^ (47 * 795 - 1200) * 5 ^ (9 * 795 - 400) *
          7 ^ (4 * 795 - 200) * 11 ^ (795 - 200))) *
        (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197) := by
    rw [← hL, ← hR]
    calc (480 ^ 40 * 16 ^ 200) ^ 792 *
            (480 ^ 80 * (794 * 793) ^ 200 * (2 ^ 1213 * 3 ^ 1059 * 5 ^ 373 * 7 ^ 188 * 11 ^ 197))
        < (480 ^ 40 * 16 ^ 200) ^ 792 * (6 ^ 200 * 3050 ^ 792) := hmul
      _ = ((480 ^ 40 * 16 ^ 200) ^ 792 * 3050 ^ 792) * 6 ^ 200 := by
          rw [mul_comm (6 ^ 200) (3050 ^ 792), ← mul_assoc]
      _ ≤ (25 ^ 200 * 2 ^ 129 * 3 ^ 47 * 5 ^ 9 * 7 ^ 4 * 11) ^ 792 * 6 ^ 200 :=
          Nat.mul_le_mul_right _ hBA
  exact Nat.lt_of_mul_lt_mul_right hcomb

private lemma step5_hrat {m : ℕ} (hm : 795 ≤ m) :
    (m * (m - 1)) ^ 200 ≤ 3050 * ((m - 1) * (m - 2)) ^ 200 := by
  have h1 : m * 793 ≤ 795 * (m - 2) := by omega
  have h2 : (m * 793) ^ 200 ≤ (795 * (m - 2)) ^ 200 := Nat.pow_le_pow_left h1 200
  have h3 : m ^ 200 * 793 ^ 200 ≤ 795 ^ 200 * (m - 2) ^ 200 := by simpa [mul_pow] using h2
  have h4 : m ^ 200 * 793 ^ 200 ≤ (3050 * 793 ^ 200) * (m - 2) ^ 200 :=
    h3.trans (Nat.mul_le_mul_right _ step5_hstep_poly)
  have h5 : m ^ 200 ≤ 3050 * (m - 2) ^ 200 := by
    have : m ^ 200 * 793 ^ 200 ≤ (3050 * (m - 2) ^ 200) * 793 ^ 200 := by
      calc m ^ 200 * 793 ^ 200 ≤ (3050 * 793 ^ 200) * (m - 2) ^ 200 := h4
        _ = (3050 * (m - 2) ^ 200) * 793 ^ 200 := by rw [mul_right_comm]
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  calc (m * (m - 1)) ^ 200 = m ^ 200 * (m - 1) ^ 200 := mul_pow _ _ _
    _ ≤ (3050 * (m - 2) ^ 200) * (m - 1) ^ 200 := Nat.mul_le_mul_right _ h5
    _ = 3050 * ((m - 1) * (m - 2)) ^ 200 := by
        rw [mul_pow, mul_assoc, mul_comm ((m - 2) ^ 200)]

set_option maxRecDepth 4096 in
private lemma step5_step_aux {m : ℕ} (hm : 795 ≤ m)
    (hih : 480 ^ (40 * (m - 1)) * 16 ^ (200 * (m - 3)) * ((m - 1) * (m - 2)) ^ 200 <
      6 ^ 200 * 25 ^ (200 * (m - 3)) *
        (2 ^ (129 * m - 1600) * 3 ^ (47 * m - 1200) * 5 ^ (9 * m - 400) *
          7 ^ (4 * m - 200) * 11 ^ (m - 200))) :
    480 ^ (40 * (m + 1 - 1)) * 16 ^ (200 * (m + 1 - 3)) * ((m + 1 - 1) * (m + 1 - 2)) ^ 200 <
      6 ^ 200 * 25 ^ (200 * (m + 1 - 3)) *
        (2 ^ (129 * (m + 1) - 1600) * 3 ^ (47 * (m + 1) - 1200) * 5 ^ (9 * (m + 1) - 400) *
          7 ^ (4 * (m + 1) - 200) * 11 ^ ((m + 1) - 200)) := by
  have hrat := step5_hrat hm
  have e1 : 40 * (m + 1 - 1) = 40 * (m - 1) + 40 := by clear hih hrat; omega
  have e2 : 200 * (m + 1 - 3) = 200 * (m - 3) + 200 := by clear hih hrat; omega
  have e3 : m + 1 - 1 = m := by clear hih hrat; omega
  have e4 : m + 1 - 2 = m - 1 := by clear hih hrat; omega
  have e2' : 129 * (m + 1) - 1600 = (129 * m - 1600) + 129 := by clear hih hrat; omega
  have e3' : 47 * (m + 1) - 1200 = (47 * m - 1200) + 47 := by clear hih hrat; omega
  have e5' : 9 * (m + 1) - 400 = (9 * m - 400) + 9 := by clear hih hrat; omega
  have e7' : 4 * (m + 1) - 200 = (4 * m - 200) + 4 := by clear hih hrat; omega
  have e11' : (m + 1) - 200 = (m - 200) + 1 := by clear hih hrat; omega
  have hL_step :
      480 ^ (40 * (m + 1 - 1)) * 16 ^ (200 * (m + 1 - 3)) * ((m + 1 - 1) * (m + 1 - 2)) ^ 200 ≤
        (480 ^ (40 * (m - 1)) * 16 ^ (200 * (m - 3)) * ((m - 1) * (m - 2)) ^ 200) *
          (3050 * (480 ^ 40 * 16 ^ 200)) := by
    rw [e1, e2, e3, e4, pow_add, pow_add]
    calc 480 ^ (40 * (m - 1)) * 480 ^ 40 * (16 ^ (200 * (m - 3)) * 16 ^ 200) * (m * (m - 1)) ^ 200
        = 480 ^ (40 * (m - 1)) * 16 ^ (200 * (m - 3)) * (480 ^ 40 * 16 ^ 200) * (m * (m - 1)) ^ 200 :=
          mul_rearr_step_L1 _ _ _ _ _
      _ ≤ 480 ^ (40 * (m - 1)) * 16 ^ (200 * (m - 3)) * (480 ^ 40 * 16 ^ 200) *
            (3050 * ((m - 1) * (m - 2)) ^ 200) := Nat.mul_le_mul_left _ hrat
      _ = (480 ^ (40 * (m - 1)) * 16 ^ (200 * (m - 3)) * ((m - 1) * (m - 2)) ^ 200) *
            (3050 * (480 ^ 40 * 16 ^ 200)) := mul_rearr_step_L2 _ _ _ _
  have hR_step :
      6 ^ 200 * 25 ^ (200 * (m + 1 - 3)) *
        (2 ^ (129 * (m + 1) - 1600) * 3 ^ (47 * (m + 1) - 1200) * 5 ^ (9 * (m + 1) - 400) *
          7 ^ (4 * (m + 1) - 200) * 11 ^ ((m + 1) - 200)) =
        (6 ^ 200 * 25 ^ (200 * (m - 3)) *
          (2 ^ (129 * m - 1600) * 3 ^ (47 * m - 1200) * 5 ^ (9 * m - 400) *
            7 ^ (4 * m - 200) * 11 ^ (m - 200))) *
          (25 ^ 200 * 2 ^ 129 * 3 ^ 47 * 5 ^ 9 * 7 ^ 4 * 11) := by
    rw [e2, e2', e3', e5', e7', e11', pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_one]
    exact mul_rearr_step_R _ _ _ _ _ _ _ _ _ _ _ _ _
  calc 480 ^ (40 * (m + 1 - 1)) * 16 ^ (200 * (m + 1 - 3)) * ((m + 1 - 1) * (m + 1 - 2)) ^ 200
      ≤ (480 ^ (40 * (m - 1)) * 16 ^ (200 * (m - 3)) * ((m - 1) * (m - 2)) ^ 200) *
          (3050 * (480 ^ 40 * 16 ^ 200)) := hL_step
    _ < (6 ^ 200 * 25 ^ (200 * (m - 3)) *
          (2 ^ (129 * m - 1600) * 3 ^ (47 * m - 1200) * 5 ^ (9 * m - 400) *
            7 ^ (4 * m - 200) * 11 ^ (m - 200))) * (3050 * (480 ^ 40 * 16 ^ 200)) :=
        Nat.mul_lt_mul_of_pos_right hih (by positivity)
    _ ≤ (6 ^ 200 * 25 ^ (200 * (m - 3)) *
          (2 ^ (129 * m - 1600) * 3 ^ (47 * m - 1200) * 5 ^ (9 * m - 400) *
            7 ^ (4 * m - 200) * 11 ^ (m - 200))) *
          (25 ^ 200 * 2 ^ 129 * 3 ^ 47 * 5 ^ 9 * 7 ^ 4 * 11) := Nat.mul_le_mul_left _ step5_hAB
    _ = 6 ^ 200 * 25 ^ (200 * (m + 1 - 3)) *
          (2 ^ (129 * (m + 1) - 1600) * 3 ^ (47 * (m + 1) - 1200) * 5 ^ (9 * (m + 1) - 400) *
            7 ^ (4 * (m + 1) - 200) * 11 ^ ((m + 1) - 200)) := hR_step.symm

lemma step5_large_aux (k : ℕ) (hk : 795 ≤ k) :
    480 ^ (40 * (k - 1)) * 16 ^ (200 * (k - 3)) * ((k - 1) * (k - 2)) ^ 200 <
      6 ^ 200 * 25 ^ (200 * (k - 3)) *
        (2 ^ (129 * k - 1600) * 3 ^ (47 * k - 1200) * 5 ^ (9 * k - 400) *
          7 ^ (4 * k - 200) * 11 ^ (k - 200)) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 795 := ⟨k - 795, by omega⟩
  induction t with
  | zero =>
    simp only [zero_add]
    exact step5_base_795
  | succ t ih =>
    have hih := ih (by omega)
    have h1 : t + 1 + 795 = (t + 795) + 1 := by clear ih hih; omega
    rw [h1]
    exact step5_step_aux (by clear ih hih; omega) hih

private def s5_v2f (n1 : ℕ) : ℕ :=
  n1 / 2 + n1 / 4 + n1 / 8 + n1 / 16 + n1 / 32 + n1 / 64 + n1 / 128

private def s5_d2 (k : ℕ) : ℕ :=
  s5_v2f (k - 1) + 1 - (11 * k / 32 + 2)

private def s5_v3f (n1 : ℕ) : ℕ :=
  n1 / 3 + n1 / 9 + n1 / 27 + n1 / 81 + n1 / 243

private def s5_d3 (k : ℕ) : ℕ :=
  s5_v3f (k - 1) + 1 - (7 * k / 27 + 2)

private def s5_d5 (n1 : ℕ) : ℕ := n1 / 25 + n1 / 125
private def s5_d7 (n1 : ℕ) : ℕ := n1 / 49
private def s5_d11 (n1 : ℕ) : ℕ := n1 / 121

private lemma div_mul_ge (a b : ℕ) (hb : 0 < b) : a ≤ b * (a / b) + (b - 1) := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  omega

private lemma s5_v2f_ge {k : ℕ} (hk : 795 ≤ k) : 11 * k / 32 + 2 ≤ s5_v2f (k - 1) + 1 := by
  set n1 := k - 1
  have q2 := div_mul_ge n1 2 (by norm_num)
  have q4 := div_mul_ge n1 4 (by norm_num)
  have q8 := div_mul_ge n1 8 (by norm_num)
  have q16 := div_mul_ge n1 16 (by norm_num)
  have q32 := div_mul_ge n1 32 (by norm_num)
  have q64 := div_mul_ge n1 64 (by norm_num)
  have q128 := div_mul_ge n1 128 (by norm_num)
  have q32k : 32 * (11 * k / 32) ≤ 11 * k := Nat.mul_div_le (11 * k) 32
  have hn1k : n1 + 1 = k := by omega
  have : 128 * (11 * k / 32 + 2) ≤ 128 * (s5_v2f n1 + 1) := by unfold s5_v2f; linarith
  exact Nat.le_of_mul_le_mul_left this (by norm_num)

private lemma s5_v3f_ge {k : ℕ} (hk : 795 ≤ k) : 7 * k / 27 + 2 ≤ s5_v3f (k - 1) + 1 := by
  set n1 := k - 1
  have q3 := div_mul_ge n1 3 (by norm_num)
  have q9 := div_mul_ge n1 9 (by norm_num)
  have q27 := div_mul_ge n1 27 (by norm_num)
  have q81 := div_mul_ge n1 81 (by norm_num)
  have q243 := div_mul_ge n1 243 (by norm_num)
  have q27k : 27 * (7 * k / 27) ≤ 7 * k := Nat.mul_div_le (7 * k) 27
  have hn1k : n1 + 1 = k := by omega
  have : 243 * (7 * k / 27 + 2) ≤ 243 * (s5_v3f n1 + 1) := by unfold s5_v3f; linarith
  exact Nat.le_of_mul_le_mul_left this (by norm_num)

private lemma s5_d2_lin {k : ℕ} (hk : 795 ≤ k) : 129 * k - 1600 ≤ 200 * s5_d2 k := by
  set n1 := k - 1
  have q2 := div_mul_ge n1 2 (by norm_num)
  have q4 := div_mul_ge n1 4 (by norm_num)
  have q8 := div_mul_ge n1 8 (by norm_num)
  have q16 := div_mul_ge n1 16 (by norm_num)
  have q32 := div_mul_ge n1 32 (by norm_num)
  have q64 := div_mul_ge n1 64 (by norm_num)
  have q128 := div_mul_ge n1 128 (by norm_num)
  have q32k : 32 * (11 * k / 32) ≤ 11 * k := Nat.mul_div_le (11 * k) 32
  have h128v : 127 * n1 ≤ 128 * s5_v2f n1 + 769 := by unfold s5_v2f; linarith
  have hadd : (11 * k / 32 + 2) + s5_d2 k = s5_v2f n1 + 1 := by
    unfold s5_d2; exact Nat.add_sub_of_le (s5_v2f_ge hk)
  have hn1k : n1 + 1 = k := by omega
  have h128d : 83 * k ≤ 128 * s5_d2 k + 1024 := by linarith
  have hsub : 129 * k - 1600 + 1600 = 129 * k := by omega
  have h1 : 128 * (129 * k - 1600) ≤ 128 * (200 * s5_d2 k) := by linarith
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

private lemma s5_d3_lin {k : ℕ} (hk : 795 ≤ k) : 47 * k - 1200 ≤ 200 * s5_d3 k := by
  set n1 := k - 1
  have q3 := div_mul_ge n1 3 (by norm_num)
  have q9 := div_mul_ge n1 9 (by norm_num)
  have q27 := div_mul_ge n1 27 (by norm_num)
  have q81 := div_mul_ge n1 81 (by norm_num)
  have q243 := div_mul_ge n1 243 (by norm_num)
  have q27k : 27 * (7 * k / 27) ≤ 7 * k := Nat.mul_div_le (7 * k) 27
  have h243v : 121 * n1 ≤ 243 * s5_v3f n1 + 1094 := by unfold s5_v3f; linarith
  have hadd : (7 * k / 27 + 2) + s5_d3 k = s5_v3f n1 + 1 := by
    unfold s5_d3; exact Nat.add_sub_of_le (s5_v3f_ge hk)
  have hn1k : n1 + 1 = k := by omega
  have h243d : 58 * k ≤ 243 * s5_d3 k + 1458 := by linarith
  have hsub : 47 * k - 1200 + 1200 = 47 * k := by omega
  have h1 : 243 * (47 * k - 1200) ≤ 243 * (200 * s5_d3 k) := by linarith
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

private lemma s5_d5_lin {k : ℕ} (hk : 795 ≤ k) : 9 * k - 400 ≤ 200 * s5_d5 (k - 1) := by
  set n1 := k - 1
  have q25 := div_mul_ge n1 25 (by norm_num)
  have q125 := div_mul_ge n1 125 (by norm_num)
  have hn1k : n1 + 1 = k := by omega
  have h125d : 6 * k ≤ 125 * s5_d5 n1 + 250 := by unfold s5_d5; linarith
  have hsub : 9 * k - 400 + 400 = 9 * k := by omega
  have h1 : 125 * (9 * k - 400) ≤ 125 * (200 * s5_d5 n1) := by linarith
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

private lemma s5_d7_lin {k : ℕ} (hk : 795 ≤ k) : 4 * k - 200 ≤ 200 * s5_d7 (k - 1) := by
  set n1 := k - 1
  have q49 := div_mul_ge n1 49 (by norm_num)
  have hn1k : n1 + 1 = k := by omega
  have h49d : k ≤ 49 * s5_d7 n1 + 49 := by unfold s5_d7; linarith
  have hsub : 4 * k - 200 + 200 = 4 * k := by omega
  have h1 : 49 * (4 * k - 200) ≤ 49 * (200 * s5_d7 n1) := by linarith
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

private lemma s5_d11_lin {k : ℕ} (hk : 795 ≤ k) : k - 200 ≤ 200 * s5_d11 (k - 1) := by
  set n1 := k - 1
  have q121 := div_mul_ge n1 121 (by norm_num)
  have hn1k : n1 + 1 = k := by omega
  have h121d : k ≤ 121 * s5_d11 n1 + 121 := by unfold s5_d11; linarith
  have hsub : k - 200 + 200 = k := by omega
  have h1 : 121 * (k - 200) ≤ 121 * (200 * s5_d11 n1) := by linarith
  exact Nat.le_of_mul_le_mul_left h1 (by norm_num)

lemma step5_large {n k : ℕ} (hn : k ^ 2 < n) (hk : 795 ≤ k)
    (hsq : IsSquare (n.ascFactorial k))
    (hprim : primorial (k - 1) ^ 5 ≤ 480 ^ (k - 1)) : False := by
  have hn_pos : 0 < n := by nlinarith
  set P := ∏ i ∈ range k, sfPart (n + i)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => sfPart_pos (n + i)
  set n1 := k - 1
  set D := 2 ^ s5_d2 k * 3 ^ s5_d3 k * 5 ^ s5_d5 n1 * 7 ^ s5_d7 n1 * 11 ^ s5_d11 n1
  have hD_pos : 0 < D := by positivity
  have hprim_pos : 0 < primorial n1 := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  -- Step 1: P * D ∣ n1.factorial * primorial n1
  have hdvd : P * D ∣ n1.factorial * primorial n1 := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hP_pos.ne' hD_pos.ne')
      (mul_ne_zero (Nat.factorial_ne_zero n1) hprim_pos.ne')]
    intro p
    rw [Nat.factorization_mul hP_pos.ne' hD_pos.ne',
        Nat.factorization_mul (Nat.factorial_ne_zero n1) hprim_pos.ne',
        Finsupp.add_apply, Finsupp.add_apply]
    by_cases hp : p.Prime
    · by_cases hpk : k ≤ p
      · have hP0 := prod_sfPart_factorization_eq_zero_of_ge hn_pos hsq hpk
        have hD0 : D.factorization p = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          have hmem : p ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hD_pos.ne'⟩
          have : p ≤ 11 := by
            dsimp only [D] at hd
            have h1 := hp.prime.dvd_mul.mp hd
            rcases h1 with h1 | h11
            · rcases hp.prime.dvd_mul.mp h1 with h1 | h7
              · rcases hp.prime.dvd_mul.mp h1 with h1 | h5
                · rcases hp.prime.dvd_mul.mp h1 with h2 | h3
                  · have := hp.dvd_of_dvd_pow h2; exact (Nat.le_of_dvd (by norm_num) this).trans (by norm_num)
                  · have := hp.dvd_of_dvd_pow h3; exact (Nat.le_of_dvd (by norm_num) this).trans (by norm_num)
                · have := hp.dvd_of_dvd_pow h5; exact (Nat.le_of_dvd (by norm_num) this).trans (by norm_num)
              · have := hp.dvd_of_dvd_pow h7; exact (Nat.le_of_dvd (by norm_num) this).trans (by norm_num)
            · have := hp.dvd_of_dvd_pow h11; exact Nat.le_of_dvd (by norm_num) this
          omega
        rw [hP0, hD0]; exact Nat.zero_le _
      · have hpn1 : p ≤ n1 := by omega
        have hprim_p : (primorial n1).factorization p = 1 := primorial_factorization hp hpn1
        rw [hprim_p]
        have hD_fac : D.factorization p =
            (if p = 2 then s5_d2 k else 0) + (if p = 3 then s5_d3 k else 0) +
            (if p = 5 then s5_d5 n1 else 0) + (if p = 7 then s5_d7 n1 else 0) +
            (if p = 11 then s5_d11 n1 else 0) := by
          dsimp only [D]
          rw [Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity)]
          simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.prime_two.factorization, Nat.prime_three.factorization,
            (by norm_num : Nat.Prime 5).factorization,
            (by norm_num : Nat.Prime 7).factorization,
            (by norm_num : Nat.Prime 11).factorization,
            Finsupp.single_apply, mul_ite, mul_one, mul_zero,
            eq_comm (a := 2), eq_comm (a := 3), eq_comm (a := 5), eq_comm (a := 7), eq_comm (a := 11)]
        rw [hD_fac]
        by_cases hp2 : p = 2
        · subst hp2
          have hP2 : P.factorization 2 ≤ 11 * k / 32 + 2 := prod_sfPart_factorization_two_le n k
          have hf2 := factorial_factorization_ge_sum (n := n1) (p := 2) (m := 7) Nat.prime_two
          have hsum2 : ∑ i ∈ Ico 1 (7 + 1), n1 / 2 ^ i = s5_v2f n1 := by
            rw [show Ico 1 (7 + 1) = {1, 2, 3, 4, 5, 6, 7} by decide]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
              or_self, not_false_eq_true, Finset.sum_singleton]
            unfold s5_v2f; norm_num; ring
          rw [hsum2] at hf2
          simp only [↓reduceIte, Nat.reduceEqDiff, add_zero]
          have hadd : (11 * k / 32 + 2) + s5_d2 k = s5_v2f n1 + 1 := by
            unfold s5_d2; exact Nat.add_sub_of_le (s5_v2f_ge hk)
          linarith
        by_cases hp3 : p = 3
        · subst hp3
          have hP3 : P.factorization 3 ≤ 7 * k / 27 + 2 := prod_sfPart_factorization_three_le n k
          have hf3 := factorial_factorization_ge_sum (n := n1) (p := 3) (m := 5) Nat.prime_three
          have hsum3 : ∑ i ∈ Ico 1 (5 + 1), n1 / 3 ^ i = s5_v3f n1 := by
            rw [show Ico 1 (5 + 1) = {1, 2, 3, 4, 5} by decide]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
              or_self, not_false_eq_true, Finset.sum_singleton]
            unfold s5_v3f; norm_num; ring
          rw [hsum3] at hf3
          simp only [↓reduceIte, Nat.reduceEqDiff, zero_add, add_zero]
          have hadd : (7 * k / 27 + 2) + s5_d3 k = s5_v3f n1 + 1 := by
            unfold s5_d3; exact Nat.add_sub_of_le (s5_v3f_ge hk)
          linarith
        by_cases hp5 : p = 5
        · subst hp5
          have hP5 : P.factorization 5 ≤ n1 / 5 + 1 :=
            prod_sfPart_factorization_le_div_add_one (n := n) (k := k) (p := 5) (by omega) (by omega)
          have hf5 := factorial_factorization_ge_sum (n := n1) (p := 5) (m := 3) (by norm_num)
          have hsum5 : ∑ i ∈ Ico 1 (3 + 1), n1 / 5 ^ i = n1 / 5 + s5_d5 n1 := by
            rw [show Ico 1 (3 + 1) = {1, 2, 3} by decide]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
              or_self, not_false_eq_true, Finset.sum_singleton]
            unfold s5_d5; norm_num
          rw [hsum5] at hf5
          simp only [↓reduceIte, Nat.reduceEqDiff, zero_add, add_zero]
          linarith
        by_cases hp7 : p = 7
        · subst hp7
          have hP7 : P.factorization 7 ≤ n1 / 7 + 1 :=
            prod_sfPart_factorization_le_div_add_one (n := n) (k := k) (p := 7) (by omega) (by omega)
          have hf7 := factorial_factorization_ge_sum (n := n1) (p := 7) (m := 2) (by norm_num)
          have hsum7 : ∑ i ∈ Ico 1 (2 + 1), n1 / 7 ^ i = n1 / 7 + s5_d7 n1 := by
            rw [show Ico 1 (2 + 1) = {1, 2} by decide]
            simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff,
              not_false_eq_true, Finset.sum_singleton]
            unfold s5_d7; norm_num
          rw [hsum7] at hf7
          simp only [↓reduceIte, Nat.reduceEqDiff, zero_add, add_zero]
          linarith
        by_cases hp11 : p = 11
        · subst hp11
          have hP11 : P.factorization 11 ≤ n1 / 11 + 1 :=
            prod_sfPart_factorization_le_div_add_one (n := n) (k := k) (p := 11) (by omega) (by omega)
          have hf11 := factorial_factorization_ge_sum (n := n1) (p := 11) (m := 2) (by norm_num)
          have hsum11 : ∑ i ∈ Ico 1 (2 + 1), n1 / 11 ^ i = n1 / 11 + s5_d11 n1 := by
            rw [show Ico 1 (2 + 1) = {1, 2} by decide]
            simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff,
              not_false_eq_true, Finset.sum_singleton]
            unfold s5_d11; norm_num
          rw [hsum11] at hf11
          simp only [↓reduceIte, Nat.reduceEqDiff, zero_add, add_zero]
          linarith
        · simp only [if_neg hp2, if_neg hp3, if_neg hp5, if_neg hp7, if_neg hp11, add_zero]
          have hPp : P.factorization p ≤ n1 / p + 1 :=
            prod_sfPart_factorization_le_div_add_one (n := n) (k := k) (p := p) (by omega) hp.one_le
          have hfp := factorial_factorization_ge_sum (n := n1) (p := p) (m := 1) hp
          rw [show Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton, pow_one] at hfp
          linarith
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
      simp
  -- Step 2: Lower bound on P via prod_sf_lower_bound
  have hS_prod : P = ∏ x ∈ (range k).image (fun i => sfPart (n + i)), x := by
    rw [Finset.prod_image (sfPart_injOn hn)]
  have hS_card : ((range k).image (fun i => sfPart (n + i))).card = k := by
    rw [Finset.card_image_of_injOn (sfPart_injOn hn), Finset.card_range]
  have hS_sf : ∀ x ∈ (range k).image (fun i => sfPart (n + i)), 0 < x ∧ Squarefree x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact ⟨sfPart_pos _, sfPart_squarefree _⟩
  have hLB := prod_sf_lower_bound (by omega) hS_card hS_sf
  rw [← hS_prod] at hLB
  -- Step 3: Combine LB and UB, raise to 200th power!
  have hUB : P * D ≤ n1.factorial * primorial n1 :=
    Nat.le_of_dvd (mul_pos (Nat.factorial_pos n1) hprim_pos) hdvd
  have hfac_split : n1.factorial = (k - 1) * (k - 2) * (k - 3).factorial := by
    have h1 : n1 = (k - 2) + 1 := by omega
    have h2 : k - 2 = (k - 3) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
    rw [← h2, ← h1]
    dsimp only [n1]; ring
  have hcomb1 : 6 * 25 ^ (k - 3) * D ≤ 16 ^ (k - 3) * ((k - 1) * (k - 2)) * primorial n1 := by
    have h1 : (6 * 25 ^ (k - 3) * D) * (k - 3).factorial ≤
        (16 ^ (k - 3) * ((k - 1) * (k - 2)) * primorial n1) * (k - 3).factorial := by
      calc (6 * 25 ^ (k - 3) * D) * (k - 3).factorial
          = (6 * 25 ^ (k - 3) * (k - 3).factorial) * D := by ring
        _ ≤ (16 ^ (k - 3) * P) * D := Nat.mul_le_mul_right D hLB
        _ = 16 ^ (k - 3) * (P * D) := by ring
        _ ≤ 16 ^ (k - 3) * (n1.factorial * primorial n1) := Nat.mul_le_mul_left _ hUB
        _ = (16 ^ (k - 3) * ((k - 1) * (k - 2)) * primorial n1) * (k - 3).factorial := by
            rw [hfac_split]; ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos _)
  have hcomb5 : (6 * 25 ^ (k - 3) * D) ^ 5 ≤
      16 ^ (5 * (k - 3)) * ((k - 1) * (k - 2)) ^ 5 * 480 ^ n1 := by
    calc (6 * 25 ^ (k - 3) * D) ^ 5
        ≤ (16 ^ (k - 3) * ((k - 1) * (k - 2)) * primorial n1) ^ 5 := Nat.pow_le_pow_left hcomb1 5
      _ = 16 ^ (5 * (k - 3)) * ((k - 1) * (k - 2)) ^ 5 * primorial n1 ^ 5 := by
          simp only [mul_pow, ← pow_mul]; ring
      _ ≤ 16 ^ (5 * (k - 3)) * ((k - 1) * (k - 2)) ^ 5 * 480 ^ n1 :=
          Nat.mul_le_mul_left _ hprim
  have hcomb200 : 6 ^ 200 * 25 ^ (200 * (k - 3)) * D ^ 200 ≤
      480 ^ (40 * n1) * 16 ^ (200 * (k - 3)) * ((k - 1) * (k - 2)) ^ 200 := by
    have h40 := Nat.pow_le_pow_left hcomb5 40
    have hL200 : 6 ^ 200 * 25 ^ (200 * (k - 3)) * D ^ 200 = ((6 * 25 ^ (k - 3) * D) ^ 5) ^ 40 := by
      conv_rhs => rw [← pow_mul, mul_pow, mul_pow, ← pow_mul]
      have e1 : 5 * 40 = 200 := by norm_num
      have e2 : (k - 3) * 200 = 200 * (k - 3) := mul_comm _ _
      rw [e1, e2]
    have hR200 : (16 ^ (5 * (k - 3)) * ((k - 1) * (k - 2)) ^ 5 * 480 ^ n1) ^ 40 =
        480 ^ (40 * n1) * 16 ^ (200 * (k - 3)) * ((k - 1) * (k - 2)) ^ 200 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have e1 : 5 * (k - 3) * 40 = 200 * (k - 3) := by ring
      have e2 : 5 * 40 = 200 := by norm_num
      have e3 : n1 * 40 = 40 * n1 := mul_comm _ _
      rw [e1, e2, e3]
      generalize 16 ^ (200 * (k - 3)) = x1; generalize ((k - 1) * (k - 2)) ^ 200 = x2
      generalize 480 ^ (40 * n1) = x3; ring
    rw [hL200, ← hR200]
    exact h40
  have hD200 :
      2 ^ (129 * k - 1600) * 3 ^ (47 * k - 1200) * 5 ^ (9 * k - 400) *
        7 ^ (4 * k - 200) * 11 ^ (k - 200) ≤ D ^ 200 := by
    have h2 : 2 ^ (129 * k - 1600) ≤ 2 ^ (200 * s5_d2 k) := Nat.pow_le_pow_right (by norm_num) (s5_d2_lin hk)
    have h3 : 3 ^ (47 * k - 1200) ≤ 3 ^ (200 * s5_d3 k) := Nat.pow_le_pow_right (by norm_num) (s5_d3_lin hk)
    have h5 : 5 ^ (9 * k - 400) ≤ 5 ^ (200 * s5_d5 n1) := Nat.pow_le_pow_right (by norm_num) (s5_d5_lin hk)
    have h7 : 7 ^ (4 * k - 200) ≤ 7 ^ (200 * s5_d7 n1) := Nat.pow_le_pow_right (by norm_num) (s5_d7_lin hk)
    have h11 : 11 ^ (k - 200) ≤ 11 ^ (200 * s5_d11 n1) := Nat.pow_le_pow_right (by norm_num) (s5_d11_lin hk)
    calc 2 ^ (129 * k - 1600) * 3 ^ (47 * k - 1200) * 5 ^ (9 * k - 400) *
          7 ^ (4 * k - 200) * 11 ^ (k - 200)
        ≤ 2 ^ (200 * s5_d2 k) * 3 ^ (200 * s5_d3 k) * 5 ^ (200 * s5_d5 n1) * 7 ^ (200 * s5_d7 n1) * 11 ^ (200 * s5_d11 n1) := by
          gcongr
      _ = D ^ 200 := by
          dsimp only [D]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          simp only [mul_comm _ 200]
  have hcontra := step5_large_aux k hk
  have hle : 6 ^ 200 * 25 ^ (200 * (k - 3)) *
      (2 ^ (129 * k - 1600) * 3 ^ (47 * k - 1200) * 5 ^ (9 * k - 400) *
        7 ^ (4 * k - 200) * 11 ^ (k - 200)) ≤
      480 ^ (40 * (k - 1)) * 16 ^ (200 * (k - 3)) * ((k - 1) * (k - 2)) ^ 200 :=
    (Nat.mul_le_mul_left _ hD200).trans hcomb200
  exact not_lt_of_ge hle hcontra

/-! ## Section 5.6: Finite check for `5 ≤ k < 781` -/

private def isSf1300 (x : ℕ) : Bool :=
  x % 4 != 0 && x % 9 != 0 && x % 25 != 0 && x % 49 != 0 &&
  x % 121 != 0 && x % 169 != 0 && x % 289 != 0 && x % 361 != 0 &&
  x % 529 != 0 && x % 841 != 0 && x % 961 != 0

private lemma isSf1300_of_squarefree {x : ℕ} (hx : Squarefree x) : isSf1300 x = true := by
  have hnd : ∀ p : ℕ, 2 ≤ p → ¬ p * p ∣ x := fun p hp hd => by
    have hu := hx p hd
    rw [Nat.isUnit_iff] at hu; omega
  have h4 : ¬ 4 ∣ x := hnd 2 (by norm_num)
  have h9 : ¬ 9 ∣ x := hnd 3 (by norm_num)
  have h25 : ¬ 25 ∣ x := hnd 5 (by norm_num)
  have h49 : ¬ 49 ∣ x := hnd 7 (by norm_num)
  have h121 : ¬ 121 ∣ x := hnd 11 (by norm_num)
  have h169 : ¬ 169 ∣ x := hnd 13 (by norm_num)
  have h289 : ¬ 289 ∣ x := hnd 17 (by norm_num)
  have h361 : ¬ 361 ∣ x := hnd 19 (by norm_num)
  have h529 : ¬ 529 ∣ x := hnd 23 (by norm_num)
  have h841 : ¬ 841 ∣ x := hnd 29 (by norm_num)
  have h961 : ¬ 961 ∣ x := hnd 31 (by norm_num)
  simp only [isSf1300, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
    by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

private def sfList1300 : List ℕ :=
  (List.range 1350).filter (fun x => x ≥ 1 && isSf1300 x)

private lemma sfList1300_sorted : sfList1300.Pairwise (· < ·) := by
  unfold sfList1300
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma mem_sfList1300_of_squarefree {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x < 1350)
    (hsf : Squarefree x) : x ∈ sfList1300 := by
  unfold sfList1300
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr hx2, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hx1, isSf1300_of_squarefree hsf⟩

private def maxExp (k p : ℕ) : ℕ :=
  if p == 2 then
    2 * ((if k ≤ 8 then 3 else 11 * k / 32 + 2) / 2)
  else if p == 3 then
    2 * (min (7 * k / 27 + 2) ((k - 1) / 3 + 1) / 2)
  else
    2 * (((k - 1) / p + 1) / 2)

private def noDivSmall (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivSmall n fuel (d + 1)

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false else noDivSmall n 30 2

private lemma noDivSmall_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ fuel d, 2 ≤ d → noDivSmall p fuel d = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
      unfold noDivSmall
      by_cases hgt : d * d > p
      · rw [if_pos hgt]
      · rw [if_neg hgt]
        have hnd : p % d ≠ 0 := by
          intro hmod
          have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
          rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
          · omega
          · nlinarith
        rw [if_neg (by simp [hnd])]
        exact noDivSmall_of_prime hp fuel (d + 1) (by omega)

private lemma isPrimeSmall_of_prime {p : ℕ} (hp : p.Prime) : isPrimeSmall p = true := by
  unfold isPrimeSmall
  rw [if_neg (by have := hp.two_le; omega)]
  exact noDivSmall_of_prime hp 30 2 le_rfl

private def primes781 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787]

private lemma mem_primes781_of_prime {p : ℕ} (hp : p.Prime) (hlt : p < 795) : p ∈ primes781 := by
  have hok : (List.range 795).all (fun n => !isPrimeSmall n || primes781.elem n) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hok p (List.mem_range.mpr hlt)
  rw [isPrimeSmall_of_prime hp] at h1
  simpa using h1

private def ubStep (k : ℕ) (curUB : ℕ) : ℕ :=
  primes781.foldl (fun acc p =>
    if p < k + 1 then
      let old := if p < k then maxExp k p else 0
      let new := maxExp (k + 1) p
      if old < new then acc * p ^ (new - old) else acc
    else acc) curUB

private def ubProdExact (k : ℕ) : ℕ :=
  primes781.foldl (fun acc p => if p < k then acc * p ^ maxExp k p else acc) 1

private lemma foldl_mul_factor (f : ℕ → ℕ) : ∀ (L : List ℕ) (init : ℕ),
    L.foldl (fun acc p => acc * f p) init = init * (L.map f).prod
  | [], init => by simp
  | a :: tl, init => by
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, foldl_mul_factor f tl, mul_assoc]

private lemma ubProdExact_eq_prod (k : ℕ) :
    ubProdExact k = (primes781.map (fun p => if p < k then p ^ maxExp k p else 1)).prod := by
  unfold ubProdExact
  have h1 : ∀ (L : List ℕ) (init : ℕ),
      L.foldl (fun acc p => if p < k then acc * p ^ maxExp k p else acc) init =
      L.foldl (fun acc p => acc * (if p < k then p ^ maxExp k p else 1)) init := by
    intro L
    induction L with
    | nil => intro init; rfl
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons]
      split_ifs <;> simp [ih]
  rw [h1, foldl_mul_factor, one_mul]

private lemma maxExp_mono (k p : ℕ) :
    (if p < k then maxExp k p else 0) ≤ (if p < k + 1 then maxExp (k + 1) p else 0) := by
  split_ifs with h1 h2
  · unfold maxExp
    by_cases hp2 : p == 2
    · simp only [hp2, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      by_cases hp3 : p == 3
      · simp only [hp3, ↓reduceIte]
        have h3 : 7 * k / 27 ≤ 7 * (k + 1) / 27 := Nat.div_le_div_right (by omega)
        have h4 : (k - 1) / 3 ≤ (k + 1 - 1) / 3 := Nat.div_le_div_right (by omega)
        omega
      · simp only [hp3, Bool.false_eq_true, ↓reduceIte]
        have : (k - 1) / p ≤ (k + 1 - 1) / p := Nat.div_le_div_right (by omega)
        omega
  · omega
  · exact Nat.zero_le _
  · exact le_rfl

private lemma ubProdExact_mono {k1 k2 : ℕ} (h : k1 ≤ k2) : ubProdExact k1 ≤ ubProdExact k2 := by
  rw [ubProdExact_eq_prod, ubProdExact_eq_prod]
  have haux : ∀ (L : List ℕ), (∀ p ∈ L, 1 ≤ p) →
      (L.map (fun p => if p < k1 then p ^ maxExp k1 p else 1)).prod ≤
      (L.map (fun p => if p < k2 then p ^ maxExp k2 p else 1)).prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons]
      have ha1 : 1 ≤ a := hL a (by simp)
      have htl : ∀ p ∈ tl, 1 ≤ p := fun p hp => hL p (by simp [hp])
      apply Nat.mul_le_mul _ (ih htl)
      have hm : (if a < k1 then maxExp k1 a else 0) ≤ (if a < k2 then maxExp k2 a else 0) := by
        clear ih htl ha1 hL
        induction h with
        | refl => exact le_rfl
        | @step m _ ihm => exact ihm.trans (maxExp_mono m a)
      split_ifs with h1 h2
      · exact Nat.pow_le_pow_right ha1 (by simpa [h1, h2] using hm)
      · omega
      · exact Nat.one_le_pow _ _ ha1
      · exact le_rfl
  apply haux
  have hall : primes781.all (fun q => decide (1 ≤ q)) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp hall p hp)

private lemma take_sfList1300_prod_mono {k1 k2 : ℕ} (h : k1 ≤ k2) :
    (sfList1300.take k1).prod ≤ (sfList1300.take k2).prod := by
  have hall : ∀ x ∈ sfList1300, 1 ≤ x := by
    intro x hx
    unfold sfList1300 at hx
    have h1 := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < sfList1300.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
          List.prod_append, List.prod_singleton]
      exact ih.trans (Nat.le_mul_of_pos_right _ (hall _ (List.getElem_mem hm)))
    · rw [List.take_of_length_le (show sfList1300.length ≤ m by omega)] at ih
      rw [List.take_of_length_le (show sfList1300.length ≤ m + 1 by omega)]
      exact ih

private def takeProdStep : ℕ → List ℕ → ℕ → ℕ × List ℕ
  | 0, l, acc => (acc, l)
  | _ + 1, [], acc => (acc, [])
  | n + 1, x :: xs, acc => takeProdStep n xs (acc * x)

private lemma takeProdStep_spec : ∀ n (l : List ℕ) acc,
    takeProdStep n l acc = (acc * (l.take n).prod, l.drop n)
  | 0, l, acc => by simp [takeProdStep]
  | n + 1, [], acc => by simp [takeProdStep]
  | n + 1, x :: xs, acc => by
    simp only [takeProdStep, takeProdStep_spec n xs (acc * x), List.take_succ_cons,
      List.prod_cons, List.drop_succ_cons, mul_assoc]

private lemma take_append_drop_take (l : List ℕ) {i a : ℕ} (hia : i ≤ a) :
    l.take i ++ (l.drop i).take (a - i) = l.take a := by
  induction l generalizing i a with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      cases a with
      | zero => omega
      | succ a =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_sub_succ]
        rw [ih (by omega)]

private def checkIntervalsAux (idx : ℕ) (curProd : ℕ) (rem : List ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    if idx ≤ a && a < b then
      let res := takeProdStep (a - idx) rem curProd
      decide (ubProdExact (b - 1) < res.1) && checkIntervalsAux a res.1 res.2 (b :: rest)
    else false

private lemma checkIntervalsAux_sound :
    ∀ L idx,
      checkIntervalsAux idx (sfList1300.take idx).prod (sfList1300.drop idx) L = true →
      ∀ k, L.headD 0 ≤ k → k < L.getLastD 0 → ubProdExact k < (sfList1300.take k).prod
  | [], _, _, _, _, h2 => by simp at h2
  | [_], _, _, _, h1, h2 => by simp at h1 h2; omega
  | a :: b :: rest, idx, hok, k, h1, h2 => by
      unfold checkIntervalsAux at hok
      split_ifs at hok with hcond
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hok
        have hstep := takeProdStep_spec (a - idx) (sfList1300.drop idx) (sfList1300.take idx).prod
        have hprod_eq : (takeProdStep (a - idx) (sfList1300.drop idx) (sfList1300.take idx).prod).1 =
            (sfList1300.take a).prod := by
          rw [hstep, ← List.prod_append, take_append_drop_take sfList1300 hcond.1]
        have hdrop_eq : (takeProdStep (a - idx) (sfList1300.drop idx) (sfList1300.take idx).prod).2 =
            sfList1300.drop a := by
          rw [hstep, List.drop_drop, Nat.add_sub_cancel' hcond.1]
        simp only [List.headD_cons] at h1
        by_cases hkb : k < b
        · rw [hprod_eq] at hok
          calc ubProdExact k ≤ ubProdExact (b - 1) := ubProdExact_mono (by omega)
            _ < (sfList1300.take a).prod := hok.1
            _ ≤ (sfList1300.take k).prod := take_sfList1300_prod_mono h1
        · rw [hprod_eq, hdrop_eq] at hok
          have hlast : (a :: b :: rest).getLastD 0 = (b :: rest).getLastD 0 := by simp
          rw [hlast] at h2
          exact checkIntervalsAux_sound (b :: rest) a hok.2 k (by simp; omega) h2

private def smallCheckpoints : List ℕ :=
  [5, 6, 8, 9, 12, 14, 16, 18, 20, 24, 30, 36, 42, 48, 56, 64, 72, 84, 96, 108,
   123, 140, 160, 182, 206, 232, 262, 294, 330, 372, 418, 468, 522, 582, 650, 722, 795]

set_option maxRecDepth 8192 in
private lemma small_k_ineq : ∀ k, 5 ≤ k → k < 795 → ubProdExact k < (sfList1300.take k).prod := by
  have hok : checkIntervalsAux 0 1 sfList1300 smallCheckpoints = true := by decide +kernel
  have hok' : checkIntervalsAux 0 (sfList1300.take 0).prod (sfList1300.drop 0) smallCheckpoints = true := by
    simpa using hok
  intro k hk5 hk795
  exact checkIntervalsAux_sound smallCheckpoints 0 hok' k (by simpa [smallCheckpoints] using hk5)
    (by simpa [smallCheckpoints] using hk795)

set_option maxRecDepth 4096 in
lemma step5_small {n k : ℕ} (hn : k ^ 2 < n) (hk5 : 5 ≤ k) (hk795 : k < 795)
    (hsq : IsSquare (n.ascFactorial k)) : False := by
  have hn_pos : 0 < n := by nlinarith
  set P := ∏ i ∈ range k, sfPart (n + i)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => sfPart_pos (n + i)
  -- Lower bound: (sfList1300.take k).prod ≤ P
  let S := (range k).image (fun i => sfPart (n + i))
  let L := S.sort (· ≤ ·)
  have hS_prod : P = L.prod := by
    have h1 : P = ∏ x ∈ S, x := by
      dsimp only [P, S]
      rw [Finset.prod_image (sfPart_injOn hn)]
    rw [h1]
    change (S.val.map id).prod = L.prod
    rw [Multiset.map_id, ← Finset.sort_eq (r := (· ≤ ·)), Multiset.prod_coe]
  have hlenL : L.length = k := by
    rw [Finset.length_sort, Finset.card_image_of_injOn (sfPart_injOn hn), Finset.card_range]
  have hsortedL : L.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hlenSf : 795 ≤ sfList1300.length := by decide +kernel
  have hle_j : ∀ j (hj : j < k), sfList1300.getD j 0 ≤ L.getD j 0 := by
    intro j hj
    have hjL : j < L.length := by omega
    have hjSf : j < sfList1300.length := by omega
    rw [getD_eq_getElem hjSf, getD_eq_getElem hjL]
    by_contra hlt
    push Not at hlt
    have hlt1300 : ∀ t (ht : t ≤ j), L[t]'(by omega) < 1350 := by
      intro t ht
      have hsf_lt : sfList1300[j] < 1350 := by
        have hmem := List.getElem_mem hjSf
        unfold sfList1300 at hmem
        exact List.mem_range.mp (List.mem_filter.mp hmem).1
      have hLe : L[t]'(by omega) ≤ L[j] := by
        by_cases h : t = j
        · subst h; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hsortedL t j (by omega) hjL (by omega)).le
      omega
    -- Every L[t] for t ≤ j is in sfList1300 and < sfList1300[j], so it's in (sfList1300.take j).toFinset!
    let A := (range (j + 1)).image (fun t => L.getD t 0)
    let B := (range j).image (fun t => sfList1300.getD t 0)
    have hA_card : A.card = j + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have ha' : a < L.length := by have := mem_range.mp ha; omega
      have hb' : b < L.length := by have := mem_range.mp hb; omega
      dsimp only at hab
      rw [getD_eq_getElem ha', getD_eq_getElem hb'] at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact absurd hab (ne_of_lt (List.pairwise_iff_getElem.mp hsortedL a b ha' hb' h1))
      · exact absurd hab.symm (ne_of_lt (List.pairwise_iff_getElem.mp hsortedL b a hb' ha' h2))
    have hAB : A ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have ht' : t < L.length := by have := mem_range.mp ht; omega
      rw [getD_eq_getElem ht']
      have hx_memS : L[t] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ht')
      rcases Finset.mem_image.mp hx_memS with ⟨i, _, hi⟩
      have hsf_x : Squarefree L[t] := hi ▸ sfPart_squarefree (n + i)
      have hpos_x : 1 ≤ L[t] := hi ▸ sfPart_pos (n + i)
      have hmem_sf : L[t] ∈ sfList1300 :=
        mem_sfList1300_of_squarefree hpos_x (hlt1300 t (by have := mem_range.mp ht; omega)) hsf_x
      obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_sf
      have hidx_lt : idx < j := by
        by_contra hge
        push Not at hge
        have h1 : sfList1300[j] ≤ sfList1300[idx] := by
          by_cases h : j = idx
          · subst h; exact le_rfl
          · exact (List.pairwise_iff_getElem.mp sfList1300_sorted j idx hjSf hidx (by omega)).le
        have h2 : L[t] ≤ L[j] := by
          by_cases h : t = j
          · subst h; exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hsortedL t j ht' hjL (by have := mem_range.mp ht; omega)).le
        omega
      refine Finset.mem_image.mpr ⟨idx, mem_range.mpr hidx_lt, ?_⟩
      rw [getD_eq_getElem hidx, hidx_eq]
    have hcard_le := Finset.card_le_card hAB
    have hB_card : B.card ≤ j := (Finset.card_image_le).trans (by rw [Finset.card_range])
    omega
  have hLB : (sfList1300.take k).prod ≤ P := by
    rw [hS_prod]
    have hlist_prod : ∀ (M : List ℕ), M.prod = ∏ j ∈ range M.length, M.getD j 0 := by
      intro M
      induction M with
      | nil => simp
      | cons a tl ih =>
        rw [List.prod_cons, List.length_cons, Finset.prod_range_succ', ih]
        simp [mul_comm]
    rw [hlist_prod (sfList1300.take k), hlist_prod L, hlenL, List.length_take_of_le (by omega)]
    apply Finset.prod_le_prod'
    intro j hj
    have hj' := mem_range.mp hj
    have hget : (sfList1300.take k).getD j 0 = sfList1300.getD j 0 := by
      rw [getD_eq_getElem (by rw [List.length_take_of_le (by omega)]; exact hj'),
          List.getElem_take, getD_eq_getElem (by omega)]
    rw [hget]
    exact hle_j j hj'
  -- Upper bound: P ≤ ubProdExact k
  have hUB : P ≤ ubProdExact k := by
    rw [ubProdExact_eq_prod]
    have hP_eq : P = ∏ p ∈ P.primeFactors, p ^ P.factorization p :=
      (Nat.prod_factorization_pow_eq_self hP_pos.ne').symm
    have hsub : P.primeFactors ⊆ primes781.toFinset.filter (· < k) := by
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hpk : p < k := by
        by_contra hge
        push Not at hge
        have h0 := prod_sfPart_factorization_eq_zero_of_ge hn_pos hsq hge
        have hne : P.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
        exact hne h0
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hpk⟩
      exact mem_primes781_of_prime hp_prime (by omega)
    have hnodup : primes781.Nodup := by decide +kernel
    have hprod_rhs : (primes781.map (fun p => if p < k then p ^ maxExp k p else 1)).prod =
        ∏ p ∈ primes781.toFinset.filter (· < k), p ^ maxExp k p := by
      rw [← List.prod_toFinset _ hnodup]
      rw [← Finset.prod_filter_mul_prod_filter_not primes781.toFinset (· < k)
            (fun p => if p < k then p ^ maxExp k p else 1)]
      have h1 : ∏ p ∈ primes781.toFinset.filter (· < k), (if p < k then p ^ maxExp k p else 1) =
          ∏ p ∈ primes781.toFinset.filter (· < k), p ^ maxExp k p :=
        Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_filter.mp hp).2
      have h2 : ∏ p ∈ primes781.toFinset.filter (fun p => ¬ p < k), (if p < k then p ^ maxExp k p else 1) = 1 :=
        Finset.prod_eq_one fun p hp => if_neg (Finset.mem_filter.mp hp).2
      rw [h1, h2, mul_one]
    rw [hprod_rhs, hP_eq]
    calc ∏ p ∈ P.primeFactors, p ^ P.factorization p
        ≤ ∏ p ∈ P.primeFactors, p ^ maxExp k p := by
          apply Finset.prod_le_prod'
          intro p hp
          have hp_prime := Nat.prime_of_mem_primeFactors hp
          apply Nat.pow_le_pow_right hp_prime.pos
          have hev : Even (P.factorization p) := prod_sfPart_factorization_even hn_pos hsq p
          rcases hev with ⟨t, ht⟩
          unfold maxExp
          by_cases hp2 : p = 2
          · subst hp2
            simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hk8 : k ≤ 8
            · rw [if_pos hk8]
              have hle : P.factorization 2 ≤ 3 := prod_sfPart_factorization_two_le_three_of_le_eight (n := n) hk8
              omega
            · rw [if_neg hk8]
              have hle : P.factorization 2 ≤ 11 * k / 32 + 2 := prod_sfPart_factorization_two_le n k
              omega
          · simp only [beq_iff_eq, hp2, ↓reduceIte]
            by_cases hp3 : p = 3
            · subst hp3
              simp only [↓reduceIte]
              have hle1 : P.factorization 3 ≤ 7 * k / 27 + 2 := prod_sfPart_factorization_three_le n k
              have hle2 : P.factorization 3 ≤ (k - 1) / 3 + 1 :=
                prod_sfPart_factorization_le_div_add_one (n := n) (k := k) (p := 3) (by omega) (by omega)
              omega
            · simp only [hp3, ↓reduceIte]
              have hle : P.factorization p ≤ (k - 1) / p + 1 :=
                prod_sfPart_factorization_le_div_add_one (n := n) (k := k) (p := p) (by omega) hp_prime.one_le
              omega
      _ ≤ ∏ p ∈ primes781.toFinset.filter (· < k), p ^ maxExp k p := by
          apply Finset.prod_le_prod_of_subset_of_one_le' hsub
          intro p hp _
          have hp_mem : p ∈ primes781 := List.mem_toFinset.mp (Finset.mem_filter.mp hp).1
          have hp2 : 2 ≤ p := by
            have hall : primes781.all (fun q => decide (2 ≤ q)) = true := by decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
          exact Nat.one_le_pow _ _ (by omega)
  have hlt := small_k_ineq k hk5 hk795
  exact not_lt_of_ge (hLB.trans hUB) hlt

theorem erdos_square_main (m k : ℕ) (hk : 2 ≤ k) : ¬ IsSquare ((m + 1).ascFactorial k) := by
  intro hsq
  have hn : 0 < m + 1 := Nat.succ_pos m
  by_cases hk2 : k = 2
  · subst hk2; exact case_k2 m hsq
  by_cases hk3 : k = 3
  · subst hk3; exact case_k3 m hsq
  by_cases hk4 : k = 4
  · subst hk4; exact case_k4 m hsq
  have hk5 : 5 ≤ k := by omega
  have hgt : k ^ 2 < m + 1 := n_gt_k_sq_of_isSquare hn hk5 hsq
  by_cases hk795 : 795 ≤ k
  · exact step5_large hgt hk795 hsq (primorial_pow_five_le (k - 1))
  · exact step5_small hgt hk5 (by omega) hsq

end ErdosSquare

theorem OMA.solution : OMA.R_oeis_a108068_R3_H2_R1.H2 :=
  ErdosSquare.erdos_square_main
