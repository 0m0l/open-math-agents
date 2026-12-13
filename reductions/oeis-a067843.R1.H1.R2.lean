import OMAReductions.R_oeis_a067843_R1
import Mathlib

/-! # A refinement of the A067843 H1 split

The open reduction in PR #111625 splits the counterexample equation
`N = 2 * phi(N) + 3` at `omega(N) = 33`.  Its small-cardinality half is the
part forced by the Euler product: if all prime factors of `N` are `2 mod 3`
and `omega(N) < 33`, then `N < 2 * phi(N)`, so the equation is impossible.

This reduction proves that small-cardinality half outright.  The remaining
open equation is then split at the critical cardinality `33`: exactly 33
prime factors, or at least 34.  The structure lemmas below are adapted from
PR #111625 with credit; the small-cardinality Euler-product argument and this
refined split are the new content. -/


namespace OMA.R_oeis_a067843_R1_H1_R2

open scoped BigOperators

namespace A067843SmallCard

set_option maxRecDepth 100000 in
theorem prod_gt_half (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p) (hc : s.card ≤ 32) :
    (1 / 2 : ℚ) < ∏ p ∈ s, (1 - (p : ℚ)⁻¹) := by
  classical
  let smallPrimes : List ℕ :=
    [5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,
     137,149,167,173,179,191,197,227,233,239,251,257,263,269,281,293]
  let AllowedOdd : ℕ → Prop := fun p => p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p
  letI (p : ℕ) : Decidable (AllowedOdd p) := by
    dsimp [AllowedOdd]
    infer_instance
  let efac : ℕ → ℚ := fun p => 1 - (p : ℚ)⁻¹
  have efac_mono {a b : ℕ} (ha : 5 ≤ a) (hab : a ≤ b) : efac a ≤ efac b := by
    unfold efac
    have h1 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
    have habQ : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
    have hba : (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le h1 habQ
    linarith

  have efac_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ efac p := by
    unfold efac
    have hpQ : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    have hle : (p : ℚ)⁻¹ ≤ 1 := by
      rw [inv_eq_one_div]
      simpa using one_div_le_one_div_of_le zero_lt_one hpQ
    linarith

  have efac_le_one {p : ℕ} (hp : 1 ≤ p) : efac p ≤ 1 := by
    unfold efac
    have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
    linarith

  have smallPrimes_length : smallPrimes.length = 32 := by decide

  have card_allowedBelow : ∀ k : Fin 32,
      ((Finset.range (smallPrimes.getD k.val 0)).filter
        (fun q => AllowedOdd q)).card = k.val := by
    decide

  have smallPrimes_allowed : ∀ k : Fin 32, AllowedOdd (smallPrimes.getD k.val 0) := by
    decide

  have smallPrimes_allowed' : ∀ i < 32, AllowedOdd (smallPrimes.getD i 0) :=
    fun i hi => smallPrimes_allowed ⟨i, hi⟩

  have getD_ge (i : ℕ) (hi : 32 ≤ i) : smallPrimes.getD i 0 = 0 :=
    List.getD_eq_default _ _ (by rw [smallPrimes_length]; exact hi)

  have efac_getD_nonneg (i : ℕ) : 0 ≤ efac (smallPrimes.getD i 0) := by
    by_cases hi : i < 32
    · exact efac_nonneg (by have h := (smallPrimes_allowed' i hi).2.2; omega)
    · rw [getD_ge i (by omega)]; unfold efac; norm_num

  have efac_getD_le_one (i : ℕ) : efac (smallPrimes.getD i 0) ≤ 1 := by
    by_cases hi : i < 32
    · exact efac_le_one (by have h := (smallPrimes_allowed' i hi).2.2; omega)
    · rw [getD_ge i (by omega)]; unfold efac; norm_num

  have prod_range_antitone {f : ℕ → ℚ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
      ∀ k ≤ 32, (∏ i ∈ Finset.range 32, f i) ≤ ∏ i ∈ Finset.range k, f i := by
    intro k hk
    obtain ⟨d, hd⟩ : ∃ d, 32 = k + d := ⟨32 - k, by omega⟩
    rw [hd]
    clear hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, Finset.prod_range_succ]
      have hnonneg : 0 ≤ ∏ i ∈ Finset.range (k + d), f i :=
        Finset.prod_nonneg (fun i _ => hf0 i)
      have hle1 : f (k + d) ≤ 1 := hf1 _
      have hmul : (∏ i ∈ Finset.range (k + d), f i) * f (k + d)
          ≤ (∏ i ∈ Finset.range (k + d), f i) * 1 :=
        mul_le_mul_of_nonneg_left hle1 hnonneg
      rw [mul_one] at hmul
      exact le_trans hmul ih

  have prod_lower_bound (s : Finset ℕ) (hs : ∀ p ∈ s, AllowedOdd p)
      (hcard : s.card ≤ 32) :
      (∏ p ∈ s, efac p) ≥ ∏ i ∈ Finset.range 32, efac (smallPrimes.getD i 0) := by
    classical
    have H : ∀ k : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, AllowedOdd p) → s.card = k →
        k ≤ 32 →
        (∏ p ∈ s, efac p) ≥ ∏ i ∈ Finset.range k, efac (smallPrimes.getD i 0) := by
      intro k
      induction k with
      | zero =>
        intro s hs hc _
        have hs0 : s = ∅ := Finset.card_eq_zero.mp hc
        subst hs0
        simp
      | succ k ih =>
        intro s hs hc hkle
        have hne : s.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0; rw [h0] at hc; simp at hc
        let m : ℕ := s.max' hne
        have hms : m ∈ s := Finset.max'_mem s hne
        have hle : ∀ q ∈ s, q ≤ m := fun q hq => Finset.le_max' s q hq
        have hs' : ∀ q ∈ s.erase m, AllowedOdd q := fun q hq => hs q (Finset.mem_of_mem_erase hq)
        have hc1 : (s.erase m).card + 1 = s.card := Finset.card_erase_add_one hms
        have hc' : (s.erase m).card = k := by omega
        have ih' := ih (s.erase m) hs' hc' (by omega)
        have hk32 : k < 32 := by omega
        have hrank : smallPrimes.getD k 0 ≤ m := by
          by_contra hlt
          rw [not_le] at hlt
          have hsub : s ⊆ (Finset.range (smallPrimes.getD k 0)).filter (fun q => AllowedOdd q) := by
            intro q hq
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨lt_of_le_of_lt (hle q hq) hlt, hs q hq⟩
          have hcardle := Finset.card_le_card hsub
          have hck : ((Finset.range (smallPrimes.getD k 0)).filter
              (fun q => AllowedOdd q)).card = k := card_allowedBelow ⟨k, hk32⟩
          rw [hck] at hcardle
          omega
        have hmono : efac (smallPrimes.getD k 0) ≤ efac m :=
          efac_mono (smallPrimes_allowed ⟨k, hk32⟩).2.2 hrank
        have hprodnonneg : (0 : ℚ) ≤ ∏ i ∈ Finset.range k, efac (smallPrimes.getD i 0) :=
          Finset.prod_nonneg (fun i _ => efac_getD_nonneg i)
        rw [Finset.prod_range_succ]
        calc
          ∏ q ∈ s, efac q = (∏ q ∈ s.erase m, efac q) * efac m :=
            (Finset.prod_erase_mul s efac hms).symm
          _ ≥ (∏ i ∈ Finset.range k, efac (smallPrimes.getD i 0)) * efac m := by
            exact mul_le_mul_of_nonneg_right ih' (efac_nonneg (by
              have h := (hs m hms).2.2
              omega))
          _ ≥ (∏ i ∈ Finset.range k, efac (smallPrimes.getD i 0)) *
                efac (smallPrimes.getD k 0) := by
            exact mul_le_mul_of_nonneg_left hmono hprodnonneg
    have hH := H s.card s hs rfl hcard
    have hpad := prod_range_antitone efac_getD_nonneg efac_getD_le_one s.card hcard
    linarith

  have product_gt_half :
      (1 / 2 : ℚ) < ∏ i ∈ Finset.range 32, efac (smallPrimes.getD i 0) := by
    have h : (∏ i ∈ Finset.range 32, efac (smallPrimes.getD i 0)) =
        20102672544522360417736460584783708160000000000 /
          40142451999073388981994137283365799661708673987 := by
      norm_num [efac, smallPrimes, Finset.prod_range_succ]
    rw [h]
    norm_num

  have hs' : ∀ p ∈ s, AllowedOdd p := by
    intro p hp
    exact hs p hp
  have hprod := prod_lower_bound s hs' hc
  exact lt_of_lt_of_le product_gt_half hprod

/-- If `N ≠ 0` is odd and all its prime factors are `2 mod 3`, with fewer than
33 distinct prime factors, then `N < 2 φ(N)`. -/
theorem N_lt_two_mul_totient {N : ℕ} (hN : N ≠ 0) (h2 : ¬ 2 ∣ N)
    (hall : ∀ p ∈ N.primeFactors, p % 3 = 2)
    (hcard : N.primeFactors.card < 33) :
    N < 2 * Nat.totient N := by
  classical
  have hs : ∀ p ∈ N.primeFactors, p.Prime ∧ p % 3 = 2 ∧ 5 ≤ p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hpmod : p % 3 = 2 := hall p hp
    have hp2 : p ≠ 2 := by
      intro h
      subst h
      exact h2 hpd
    refine ⟨hpp, hpmod, ?_⟩
    have h2le : 2 ≤ p := hpp.two_le
    omega
  have hgt : (1 / 2 : ℚ) < ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) :=
    prod_gt_half N.primeFactors hs (by omega)
  have htot : (Nat.totient N : ℚ) = (N : ℚ) * ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [Nat.totient_eq_mul_prod_factors]
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlt : (N : ℚ) * (1 / 2) < (Nat.totient N : ℚ) := by
    rw [htot]
    exact mul_lt_mul_of_pos_left hgt hNpos
  have hlt' : (N : ℚ) < 2 * (Nat.totient N : ℚ) := by linarith
  exact_mod_cast hlt'

/-- No `N ≠ 0` with all prime factors `2 mod 3` and fewer than 33 distinct prime
factors satisfies `N = 2 φ(N) + 3`. -/
theorem no_solution_small_card {N : ℕ} (hN : N ≠ 0)
    (hall : ∀ p ∈ N.primeFactors, p % 3 = 2)
    (hcard : N.primeFactors.card < 33) :
    N ≠ 2 * Nat.totient N + 3 := by
  intro heq
  by_cases h2 : 2 ∣ N
  · have hdvd : 2 ∣ 2 * Nat.totient N + 3 := heq ▸ h2
    have h0 : (2 * Nat.totient N + 3) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    have h1 : (2 * Nat.totient N + 3) % 2 = 1 := by omega
    omega
  · have hlt := N_lt_two_mul_totient hN h2 hall hcard
    omega

end A067843SmallCard

/-- The residual equation with exactly the critical number of prime factors. -/
def H1 : Prop := ∀ N : ℕ, Squarefree N → Nat.Coprime N 6 →
    (∀ p ∈ N.primeFactors, p % 3 = 2) → N % 24 = 11 →
    Odd N.primeFactors.card → N.primeFactors.card = 33 →
    N ≠ 2 * Nat.totient N + 3

/-- The residual equation with more than the critical number of prime factors. -/
def H2 : Prop := ∀ N : ℕ, Squarefree N → Nat.Coprime N 6 →
    (∀ p ∈ N.primeFactors, p % 3 = 2) → N % 24 = 11 →
    Odd N.primeFactors.card → 33 < N.primeFactors.card →
    N ≠ 2 * Nat.totient N + 3

/-- Euler's product formula in the squarefree case (from the independent
H1 development, reused with credit). -/
lemma totient_eq_prod_of_squarefree {N : ℕ} (hsq : Squarefree N) :
    Nat.totient N = ∏ p ∈ N.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero), one_mul]

lemma prod_modEq_three {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ x ∈ s, f x % 3 = g x % 3) :
    (∏ x ∈ s, f x) % 3 = (∏ x ∈ s, g x) % 3 := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.ModEq.mul (h a (Finset.mem_insert_self a s))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

lemma prod_mod_three_of_one {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ s, f x % 3 = 1) : (∏ x ∈ s, f x) % 3 = 1 := by
  have h1 : (∏ x ∈ s, f x) % 3 = (∏ _x ∈ s, (1 : ℕ)) % 3 :=
    prod_modEq_three (g := fun _ => 1) (fun x hx => by rw [h x hx])
  have h2 : (∏ _x ∈ s, (1 : ℕ)) = 1 := by simp
  rw [h2] at h1
  rwa [show (1 : ℕ) % 3 = 1 by norm_num] at h1

lemma totient_mod_three {N : ℕ} (hsq : Squarefree N)
    (hmod : ∀ p ∈ N.primeFactors, p % 3 = 2) : Nat.totient N % 3 = 1 := by
  rw [totient_eq_prod_of_squarefree hsq]
  refine prod_mod_three_of_one ?_
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have := hmod p hp
  omega

lemma target_mod_twelve {q N : ℕ} (hsq : Squarefree N)
    (hmod : ∀ p ∈ N.primeFactors, p % 3 = 2) (h4 : q % 4 = 3)
    (hphi : Nat.totient N + 3 = q) : q % 12 = 7 := by
  have ht : Nat.totient N % 3 = 1 := totient_mod_three hsq hmod
  omega

/-- In the counterexample class the number of prime factors is odd:
`N = 2*phi(N)+3 ≡ 2 (mod 3)`, while the product of an even number of
primes `2 mod 3` would be `1 mod 3`. -/
lemma odd_card_primeFactors {N : ℕ} (hN : N = 2 * Nat.totient N + 3)
    (hsq : Squarefree N) (hmod : ∀ p ∈ N.primeFactors, p % 3 = 2) :
    Odd N.primeFactors.card := by
  have hphi : Nat.totient N % 3 = 1 := totient_mod_three hsq hmod
  have hNmod : N % 3 = 2 := by omega
  have hprod : (∏ p ∈ N.primeFactors, p) = N :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hmodprod : (∏ p ∈ N.primeFactors, p) % 3 = 2 ^ N.primeFactors.card % 3 := by
    simpa using (prod_modEq_three (s := N.primeFactors) (f := fun p => p)
      (g := fun _ => 2) hmod)
  rw [hprod, hNmod] at hmodprod
  have hz : (2 : ZMod 3) ^ N.primeFactors.card = 2 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod 3)) hmodprod.symm
    simpa using hc
  rw [show (2 : ZMod 3) = -1 by decide, neg_one_pow_eq_ite] at hz
  by_cases he : Even N.primeFactors.card
  · rw [if_pos he] at hz
    exact ((by decide : (1 : ZMod 3) ≠ 2) hz).elim
  · exact Nat.not_even_iff_odd.mp he

/-- A counterexample is not merely `3 mod 8`; it is `11 mod 24`. -/
lemma N_mod_24 {q N : ℕ} (hN : N = 2 * q - 3) (hsq : Squarefree N)
    (hmod : ∀ p ∈ N.primeFactors, p % 3 = 2) (h4 : q % 4 = 3)
    (hphi : Nat.totient N + 3 = q) : N % 24 = 11 := by
  have hq12 : q % 12 = 7 := target_mod_twelve hsq hmod h4 hphi
  have hq : q = 12 * (q / 12) + 7 := by
    have := Nat.div_add_mod q 12
    omega
  have h2q : 2 * q = 14 + (q / 12) * 24 := by omega
  have h2qmod : (2 * q) % 24 = 14 := by
    rw [h2q, Nat.add_mul_mod_self_right]
  have hN' : N = 11 + (q / 12) * 24 := by omega
  rw [hN', Nat.add_mul_mod_self_right]

/-- A common divisor of `N` and `phi(N)` divides `3` when `N = 2 phi(N) + 3`.
Adapted from PR #111625. -/
lemma dvd_three_of_dvd {N p : ℕ} (hN : N = 2 * Nat.totient N + 3) (hpN : p ∣ N)
    (hpt : p ∣ Nat.totient N) : p ∣ 3 := by
  have h2 : p ∣ 2 * Nat.totient N := Dvd.dvd.mul_left hpt 2
  rw [hN] at hpN
  exact (Nat.dvd_add_right h2).mp hpN

/-- The structure forced by `N = 2 phi(N) + 3` for odd `N` not divisible by `3`.
Adapted from PR #111625. -/
lemma structure_of_eq {N : ℕ} (hN : N = 2 * Nat.totient N + 3) (h3 : ¬ 3 ∣ N)
    (h2 : ¬ 2 ∣ N) :
    Squarefree N ∧ Nat.Coprime N 6 ∧ (∀ p ∈ N.primeFactors, p % 3 = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp' : p.Prime := hp
    have hsq : p ^ 2 ∣ N := by rw [pow_two]; exact hpp
    have ht : Nat.totient (p ^ 2) ∣ Nat.totient N := Nat.totient_dvd_of_dvd hsq
    rw [Nat.totient_prime_pow hp' (by norm_num)] at ht
    have hpt : p ∣ Nat.totient N :=
      (Dvd.dvd.mul_right (dvd_pow_self p (by norm_num)) (p - 1)).trans ht
    have hpN : p ∣ N := (dvd_mul_right p p).trans hpp
    have hp3 : p ∣ 3 := dvd_three_of_dvd hN hpN hpt
    have hpeq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).mp hp3
    exact h3 (hpeq ▸ hpN)
  · have c2 : Nat.Coprime N 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      exact h2
    have c3 : Nat.Coprime N 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
      exact h3
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6]
    exact Nat.Coprime.mul_right c2 c3
  · intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hne3 : p ≠ 3 := fun h => h3 (h ▸ hpN)
    have hmod0 : p % 3 ≠ 0 := by
      intro h
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp h3p).symm
    have hmod1 : p % 3 ≠ 1 := by
      intro h
      have hp1 : 1 ≤ p := hp'.one_lt.le
      have h31 : 3 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by omega)
      have ht : Nat.totient p ∣ Nat.totient N := Nat.totient_dvd_of_dvd hpN
      rw [Nat.totient_prime hp'] at ht
      have h3t : 3 ∣ Nat.totient N := h31.trans ht
      have h3N : 3 ∣ N := by
        rw [hN]
        exact Nat.dvd_add (Dvd.dvd.mul_left h3t 2) (dvd_refl 3)
      exact h3 h3N
    omega

/-- The small-cardinality case of PR #111625, proved here rather than assumed. -/
lemma card_lt_33 (N : ℕ) (hN : N = 2 * Nat.totient N + 3) (h3 : ¬ 3 ∣ N)
    (h2 : ¬ 2 ∣ N) (hcard : N.primeFactors.card < 33) : False := by
  obtain ⟨-, -, hmod⟩ := structure_of_eq hN h3 h2
  have hN0 : N ≠ 0 := by omega
  exact (A067843SmallCard.no_solution_small_card hN0 hmod hcard) hN

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1.H1 := by
  intro hH1 hH2 q hq hq4 h
  have hq2 : 2 ≤ q := hq.two_le
  by_cases hq3 : q = 3
  · subst hq3
    have h0 : Nat.totient (2 * 3 - 3) = 0 := by omega
    rw [Nat.totient_eq_zero] at h0
    omega
  have hq7 : 7 ≤ q := by omega
  have hN : 2 * q - 3 = 2 * Nat.totient (2 * q - 3) + 3 := by omega
  have h2 : ¬ 2 ∣ 2 * q - 3 := by omega
  have h3 : ¬ 3 ∣ 2 * q - 3 := by
    intro hd
    have h2q : 3 ∣ 2 * q := by
      have he : 2 * q = (2 * q - 3) + 3 := by omega
      rw [he]
      exact Nat.dvd_add hd (dvd_refl 3)
    have h3q : 3 ∣ q := Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h2q
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm
  obtain ⟨hsq, hcop, hmod⟩ := structure_of_eq hN h3 h2
  have hN24 : (2 * q - 3) % 24 = 11 :=
    N_mod_24 (q := q) (N := 2 * q - 3) rfl hsq hmod hq4 (by omega)
  have hodd : Odd (2 * q - 3).primeFactors.card :=
    odd_card_primeFactors hN hsq hmod
  by_cases hc : (2 * q - 3).primeFactors.card < 33
  · exact card_lt_33 (2 * q - 3) hN h3 h2 hc
  · by_cases hc33 : (2 * q - 3).primeFactors.card = 33
    · exact hH1 (2 * q - 3) hsq hcop hmod hN24 hodd hc33 hN
    · exact hH2 (2 * q - 3) hsq hcop hmod hN24 hodd (by omega) hN


end OMA.R_oeis_a067843_R1_H1_R2
