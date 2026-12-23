import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1
import Mathlib

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R2.H1.R1.H1.R1
-- Credit: @William7743

/-
# Bounding the square factors in the 9/7 abundancy branch

Write n = 7t and suppose σ(n) = 9t with t odd and coprime to 3.
Group the complete prime powers of n by exponent. D contains all powers
with exponent at least four. Among the squares, Y contains the primes
congruent to 2 modulo 3 with their full exponents. The remaining primes
form S, and R denotes their product.

The theorem `bounded_solutions` proves that Y divides σ(D), that S has
at most two members and that both Y and R are at most
L = (σ(D) / Y) σ(Y) ≤ 9D/7. Thus 343n ≤ 729D⁴. No bound on D is assumed.
The two-prime bound uses the invariant and square obstruction for σ₂,₂
pairs from S. Bibby, P. Vyncke and J. Zelinsky, *On the third largest
prime divisor of an odd perfect number*, Lemmas 5 and 6,
https://arxiv.org/abs/1908.09420. The proofs needed here are included.

For each D, enumerate the divisors Y of σ(D). In the two-prime
case also search p² < L. The last prime is recovered by integer division
in both nonempty cases. Excluding all three families remains open.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H1_R1

open Finset ArithmeticFunction

-- No exceptional prime.
def H1 : Prop :=
  ∀ D : ℕ, 625 ≤ D → IsSquare D → (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
  ∀ Y ∈ (sigma 1 D).divisors, D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    let L := sigma 1 D / Y * sigma 1 Y
    Y ≤ L → 7*L ≤ 9*D →
    Odd (D*Y) → ¬3 ∣ D*Y → ¬13 ∣ D*Y → 7*L ≠ 9*D

-- One exceptional prime. It is forced by D and Y.
def H2 : Prop :=
  ∀ D : ℕ, 625 ≤ D → IsSquare D → (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
  ∀ Y ∈ (sigma 1 D).divisors, D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    let L := sigma 1 D / Y * sigma 1 Y
    Y ≤ L → 7*L ≤ 9*D →
    7*L < 9*D →
    let q := 9*D / (9*D - 7*L)
    q.Prime → q % 3 = 1 → ¬q ∣ D*Y → q^2 ∣ 7*L → q ∣ L →
    let n := D*Y*q^2
    Odd n → ¬3 ∣ n → ¬13 ∣ n →
    7*L*(q^2+q+1) ≠ 9*D*q^2

-- Two exceptional primes. Only the smaller prime needs a search, with p² < L.
def H3 : Prop :=
  ∀ D : ℕ, 625 ≤ D → IsSquare D → (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
  ∀ Y ∈ (sigma 1 D).divisors, D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    let L := sigma 1 D / Y * sigma 1 Y
    Y ≤ L → 7*L ≤ 9*D →
    ∀ p : ℕ, p^2 < L → p.Prime → p % 3 = 1 → ¬p ∣ D*Y →
    let A := 7*L*(p^2+p+1)
    let B := 9*D*p^2
    A < B →
    let q := B / (B-A)
    p < q → p*q ≤ L → q.Prime → q % 3 = 1 → ¬q ∣ D*Y →
    q^2 ∣ A → p^2 ∣ 7*L*(q^2+q+1) →
    let n := D*Y*(p*q)^2
    Odd n → ¬3 ∣ n → ¬13 ∣ n →
    A*(q^2+q+1) ≠ B*q^2

lemma not_self {p : ℕ} (hp : 1 < p) : ¬p ∣ p^2 + p + 1 := by
  intro h
  have hd : p ∣ p^2 + p := ⟨p+1, by ring⟩
  have := (Nat.dvd_add_iff_right hd).mpr h
  exact hp.ne' (Nat.eq_one_of_dvd_one this)

-- The invariant in Bibby, Vyncke & Zelinsky, arXiv:1908.09420, Lemma 5.
-- Descend on the smaller coordinate, without assuming primality.
lemma mutual_invariant {p q : ℕ} (hp : 0 < p) (hle : p ≤ q)
    (h : p ∣ q^2 + q + 1) (k : q ∣ p^2 + p + 1) :
    p^2 + q^2 + p + q + 1 = 5*p*q := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases h₁ : p = 1
    · subst p
      have hu := Nat.le_of_dvd (by decide : 0 < 1^2 + 1 + 1) k
      norm_num at hu
      interval_cases q <;> norm_num at *
    have hp' : 1 < p := by omega
    have hlt : p < q := lt_of_le_of_ne hle (by rintro rfl; exact not_self hp' h)
    obtain ⟨a, ha⟩ := k
    have ha' : 0 < a := Nat.pos_of_ne_zero (by intro e; simp [e] at ha)
    have had : a ∣ p^2 + p + 1 := ⟨q, ha.trans (mul_comm _ _)⟩
    have hap : a < p := by
      have hne : a ≠ p := by rintro rfl; exact not_self hp' had
      by_contra! hn
      have hmul := Nat.mul_le_mul (show p+1 ≤ q by omega) (show p+1 ≤ a by omega)
      nlinarith
    have hpa : p ∣ a^2 + a + 1 := by
      have hmul := dvd_mul_of_dvd_right h (a^2)
      have e : a^2 * (q^2 + q + 1) = p*((p+1)*(q*a+1+a)) + (a^2 + a + 1) := by
        symm
        linear_combination (q*a+1+a)*ha
      rw [e] at hmul
      exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hmul
    have hi := ih a hap ha' hap.le had hpa
    have he : a + q + 1 = 5*p := by
      apply Nat.eq_of_mul_eq_mul_left ha'
      linear_combination hi - ha
    linear_combination ha + q*he

-- Exclude a square cross-divisor (cf. Lemma 6 of the same paper).
-- The invariant forces p to divide 31, leaving just one larger candidate.
lemma no_square_cross {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (k : q ∣ p^2 + p + 1) : ¬ p^2 ∣ q^2 + q + 1 := by
  intro hd
  have hv := mutual_invariant hp.pos hlt.le (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd) k
  obtain ⟨u, hu⟩ := hd
  have e : 5*q = 1 + p*(1+u) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination hu - hv
  have h31 : p ∣ 31 := by
    have hd' : p ∣ 25*(q^2+q+1) :=
      dvd_mul_of_dvd_right (show p ∣ q^2+q+1 from ⟨p*u, by rw [hu]; ring⟩) _
    have he : 25*(q^2+q+1) = p*((1+u)*(5*q+6)) + 31 := by
      linear_combination (5*q+6)*e
    rw [he] at hd'
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hd'
  have hpeq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31)).mp h31
  subst p
  change q ∣ 3 * 331 at k
  rcases hq.dvd_mul.mp k with h3 | h331
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  · have hqeq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 331)).mp h331
    subst q
    norm_num at hu
    omega

lemma sigma_sq {p : ℕ} (hp : p.Prime) :
    sigma 1 (p^2) = p^2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]
  ring

lemma sigma_ge {n : ℕ} (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

lemma even_power {p e : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : Odd (sigma 1 (p^e))) : Even e := by
  rw [sigma_one_apply_prime_pow hp, Nat.odd_iff, Finset.sum_nat_mod] at hs
  have h : ∀ i : ℕ, p^i % 2 = 1 := fun _ => Nat.odd_iff.mp ho.pow
  simp only [h, sum_const, card_range, smul_eq_mul, mul_one] at hs
  rw [Nat.even_iff]
  omega

-- A prime 2 mod 3 cannot divide a third cyclotomic value.
lemma avoid_two_mod_three {q : ℕ} (hq : q.Prime) (hmod : q % 3 = 2) (x : ℕ) :
    ¬q ∣ x^2 + x + 1 := by
  intro hd
  have hcop : x.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have hh : q ∣ x^2 + x := by rw [sq]; exact dvd_add (dvd_mul_of_dvd_left h _) h
    exact hq.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hh).mpr hd))
  have hzero := Nat.modEq_zero_iff_dvd.mpr hd
  have hcube : x^3 ≡ 1 [MOD q] := by
    have e : (x^2 + x + 1) + x^3 = (x^2 + x + 1)*x + 1 := by ring
    apply hzero.add_left_cancel
    rw [e]
    simpa only [zero_mul] using (hzero.mul_right x).add_right 1
  have hfer := Nat.ModEq.pow_card_sub_one_eq_one hq hcop
  rw [show q - 1 = 3*(q/3) + 1 by omega, pow_succ, pow_mul] at hfer
  have hx : x ≡ 1 [MOD q] := by
    have hh : (x^3)^(q/3)*x ≡ x [MOD q] := by
      simpa using (hcube.pow (q/3)).mul_right x
    exact hh.symm.trans hfer
  have h3 : q ∣ 3 := (((hx.pow 2).add hx).add_right 1).dvd_iff (dvd_refl _) |>.mp hd
  have he := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3
  omega

lemma one_mod_three {p : ℕ} (h : p % 3 = 1) : 3 ∣ p^2 + p + 1 := by
  have e : p ≡ 1 [MOD 3] := h
  exact ((((e.pow 2).add e).add_right 1).dvd_iff (dvd_refl _)).mpr (by decide)

-- If the last prime is left unspecified, ordinary integer division recovers it.
lemma recover_prime {A B q : ℕ} (hq : q.Prime) (hA : 0 < A)
    (he : A*(q^2+q+1) = B*q^2) :
    A < B ∧ q^2 ∣ A ∧ B / (B-A) = q := by
  have hcop := (hq.coprime_iff_not_dvd.mpr (not_self hq.one_lt)).pow_left 2
  have hd : q^2 ∣ A := hcop.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left _ _)
  refine ⟨?_, hd, ?_⟩
  · apply Nat.lt_of_mul_lt_mul_right (a := q^2)
    rw [← he]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hA
  · obtain ⟨k, hk⟩ := hd
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [hk, h] at hA)
    have hB : B = k*(q^2+q+1) := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos 2)
      rw [← he, hk]; ring
    have hdiff : B-A = k*(q+1) := by
      apply Nat.sub_eq_of_eq_add
      rw [hB, hk]; ring
    rw [hdiff, hB]
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith [Nat.mul_pos hk0 hq.pos]

lemma single_bound {p L : ℕ} (hp : p.Prime) (hd : p^2 ∣ 7*L) : p ∣ L := by
  by_cases h : p = 7
  · subst p
    rw [sq] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7) hd
  · have hc := (Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr h
    exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) ((hc.pow_left 2).dvd_of_dvd_mul_left hd)

-- If q does not divide the smaller cyclotomic value, the full q² divides L.
-- Otherwise q divides L, and the descent lemma forces p to divide L too.
lemma pair_bound {p q L : ℕ} (hp : p.Prime) (hq : q.Prime) (hp1 : p % 3 = 1)
    (hlt : p < q) (hL : 0 < L)
    (hdp : p^2 ∣ 7*L*(q^2+q+1)) (hdq : q^2 ∣ 7*L*(p^2+p+1)) :
    p*q ≤ L := by
  have hp7 : 7 ≤ p := by
    by_contra! h
    have := hp.one_lt
    have h4 : p = 4 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp
  have hq7 := (Nat.coprime_primes hq (by decide : Nat.Prime 7)).mpr (by omega)
  rw [mul_assoc] at hdq
  have hqd := (hq7.pow_left 2).dvd_of_dvd_mul_left hdq
  by_cases hk : q ∣ p^2 + p + 1
  · have hqL : q ∣ L := by
      by_contra hn
      have hsq := ((hq.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left hqd
      have hle := Nat.le_of_dvd (by positivity : 0 < p^2+p+1) hsq
      nlinarith [Nat.pow_le_pow_left (show p+1 ≤ q by omega) 2]
    have hpL : p ∣ L := by
      by_cases he : p = 7
      · subst p
        change q ∣ 3 * 19 at hk
        rcases hq.dvd_mul.mp hk with h3 | h19
        · have := Nat.le_of_dvd (by decide : 0 < 3) h3
          omega
        · have heq := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp h19
          subst q
          have hcop : Nat.Coprime 7 (19^2+19+1) := by decide
          exact single_bound hp ((hcop.pow_left 2).dvd_of_dvd_mul_right hdp)
      · by_contra hn
        have hcop := ((Nat.coprime_primes hp (by decide : Nat.Prime 7)).mpr he).mul_right
          (hp.coprime_iff_not_dvd.mpr hn)
        exact no_square_cross hp hq hlt hk ((hcop.pow_left 2).dvd_of_dvd_mul_left hdp)
    exact Nat.le_of_dvd hL (Nat.Prime.dvd_mul_of_dvd_ne hlt.ne hp hq hpL hqL)
  · have hsq := ((hq.coprime_iff_not_dvd.mpr hk).pow_left 2).dvd_of_dvd_mul_right hqd
    exact (Nat.mul_le_mul_right q hlt.le).trans (by rw [← sq]; exact Nat.le_of_dvd hL hsq)

-- D retains all high powers, Y the complete squares at primes 2 mod 3.
-- The exceptional squares are indexed by S. All three parts are coprime.
set_option maxHeartbeats 800000 in
lemma split_blocks (n : ℕ) (hn : Odd n) (hs : Odd (sigma 1 n)) (h3 : ¬3 ∣ n) :
    ∃ D Y : ℕ, ∃ S : Finset ℕ,
      n = D*Y*(∏ r ∈ S, r)^2 ∧
      sigma 1 n = sigma 1 D * sigma 1 Y * ∏ r ∈ S, (r^2+r+1) ∧
      IsSquare D ∧ (∀ q : ℕ, q.Prime → q ∣ D → q^4 ∣ D) ∧
      D.Coprime Y ∧
      (∀ q : ℕ, q.Prime → q ∣ Y → q % 3 = 2 ∧ q^2 ∣ Y ∧ ¬q^3 ∣ Y) ∧
      (∀ q : ℕ, q.Prime → q % 3 = 2 → ¬q ∣ sigma 1 Y) ∧
      (∀ q ∈ S, q.Prime ∧ q % 3 = 1 ∧ ¬q ∣ D*Y) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp at h3
  | one =>
    refine ⟨1, 1, ∅, ?_, ?_, ⟨1, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · exact fun q hq h => (hq.ne_one (Nat.eq_one_of_dvd_one h)).elim
    · simp
    · exact fun q hq h => (hq.ne_one (Nat.eq_one_of_dvd_one h)).elim
    · intro q hq _ h
      exact hq.ne_one (Nat.eq_one_of_dvd_one (by simpa using h))
    · simp
  | prime_pow_mul a p e hp hpa he ih =>
    have hc := hp.coprime_iff_not_dvd.mpr hpa
    have hmul := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hc.pow_left e)
    rw [hmul] at hs
    obtain ⟨hop, hoa⟩ := Nat.odd_mul.mp hn
    obtain ⟨hsp, hsa⟩ := Nat.odd_mul.mp hs
    have hev := even_power hp (hop.of_dvd_nat (dvd_pow_self _ he.ne')) hsp
    obtain ⟨D, Y, S, hn', hs', hsq, hD, hDY, hY, hσY, hS⟩ :=
      ih hoa hsa (fun h => h3 (dvd_mul_of_dvd_right h _))
    have hc' := Nat.Coprime.of_dvd_right (show D*Y ∣ a by rw [hn']; exact dvd_mul_right _ _) hc
    obtain ⟨hpD, hpY⟩ := Nat.coprime_mul_iff_right.mp hc'
    have hfresh : p ∉ S := by
      intro hm
      apply hpa
      rw [hn']
      exact dvd_mul_of_dvd_right
        (dvd_pow (dvd_prod_of_mem (fun r : ℕ => r) hm) (by decide : 2 ≠ 0)) _
    have hkeep (q : ℕ) (hq : q ∈ S) :
        q.Prime ∧ q % 3 = 1 ∧ ¬q ∣ p^e*(D*Y) := by
      obtain ⟨h, h1, hd⟩ := hS q hq
      refine ⟨h, h1, fun hdiv => ?_⟩
      rcases h.dvd_mul.mp hdiv with hpow | hdy
      · exact hfresh (((Nat.prime_dvd_prime_iff_eq h hp).mp
          (h.dvd_of_dvd_pow hpow)) ▸ hq)
      · exact hd hdy
    by_cases he2 : e = 2
    · subst e
      by_cases h1 : p % 3 = 1
      · refine ⟨D, Y, insert p S, ?_, ?_, hsq, hD, hDY, hY, hσY, ?_⟩
        · rw [hn', prod_insert hfresh]; ring
        · rw [hmul, hs', prod_insert hfresh, sigma_sq hp]; ring
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · exact ⟨hp, h1, hp.coprime_iff_not_dvd.mp hc'⟩
          · exact hS _ hq
      · have h2 : p % 3 = 2 := by
          have hz : p % 3 ≠ 0 := fun h => h3 (dvd_mul_of_dvd_left
            (dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide : 2 ≠ 0)) _)
          omega
        have hmy := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hpY.pow_left 2)
        refine ⟨D, p^2*Y, S, ?_, ?_, hsq, hD, (hpD.symm.pow_right 2).mul_right hDY, ?_, ?_, ?_⟩
        · rw [hn']; ring
        · rw [hmul, hs', hmy]; ring
        · intro q hq hd
          by_cases hqp : q = p
          · subst q
            refine ⟨h2, dvd_mul_right _ _, fun hh => ?_⟩
            rw [pow_succ] at hh
            exact hp.coprime_iff_not_dvd.mp hpY
              (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) hh)
          · have hcp := (Nat.coprime_primes hq hp).mpr hqp
            obtain ⟨hmod, hy2, hy3⟩ := hY q hq ((hcp.pow_right 2).dvd_of_dvd_mul_left hd)
            exact ⟨hmod, dvd_mul_of_dvd_right hy2 _, fun h =>
              hy3 (((hcp.pow_right 2).pow_left 3).dvd_of_dvd_mul_left h)⟩
        · intro q hq hq2 hd
          rw [hmy, sigma_sq hp] at hd
          exact (hq.dvd_mul.mp hd).elim (avoid_two_mod_three hq hq2 p) (hσY q hq hq2)
        · rw [mul_left_comm D (p^2) Y]
          exact hkeep
    · have h4 : 4 ≤ e := by rw [Nat.even_iff] at hev; omega
      refine ⟨p^e*D, Y, S, ?_, ?_, (hev.isSquare_pow p).mul hsq, ?_,
        (hpY.pow_left e).mul_left hDY, hY, hσY, ?_⟩
      · rw [hn']; ring
      · rw [hmul, hs', isMultiplicative_sigma.map_mul_of_coprime (hpD.pow_left e)]; ring
      · intro q hq hd
        rcases hq.dvd_mul.mp hd with hh | hh
        · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hh)
          subst q
          exact dvd_mul_of_dvd_left (pow_dvd_pow p h4) _
        · exact dvd_mul_of_dvd_right (hD q hq hh) _
      · rw [mul_assoc (p^e) D Y]
        exact hkeep

lemma normalize_blocks {D Y t : ℕ} {S : Finset ℕ} (ht : 0 < t) (ht3 : ¬3 ∣ t)
    (hn : 7*t = D*Y*(∏ r ∈ S, r)^2)
    (hs : 9*t = sigma 1 D * sigma 1 Y * ∏ r ∈ S, (r^2+r+1))
    (hY : ∀ q : ℕ, q.Prime → q ∣ Y → q % 3 = 2 ∧ q^2 ∣ Y ∧ ¬q^3 ∣ Y)
    (hσY : ∀ q : ℕ, q.Prime → q % 3 = 2 → ¬q ∣ sigma 1 Y)
    (hS : ∀ q ∈ S, q.Prime ∧ q % 3 = 1 ∧ ¬q ∣ D*Y) :
    S.card ≤ 2 ∧ Y ∣ sigma 1 D ∧
    ∃ L : ℕ, L = sigma 1 D / Y * sigma 1 Y ∧ 0 < Y ∧ Y ≤ L ∧ 7*L ≤ 9*D ∧
      7*L*(∏ r ∈ S, (r^2+r+1)) = 9*D*(∏ r ∈ S, r)^2 := by
  have hcard : S.card ≤ 2 := by
    have hd : 3^S.card ∣ 9*t := by
      rw [hs, ← prod_const]
      exact dvd_mul_of_dvd_right (prod_dvd_prod_of_dvd _ _
        (fun i hi => one_mod_three (hS i hi).2.1)) _
    by_contra! h
    have h27 : 9*3 ∣ 9*t := (pow_dvd_pow 3 (show 3 ≤ S.card from h)).trans hd
    exact ht3 (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 9) h27)
  let R := ∏ r ∈ S, r
  let Q := ∏ r ∈ S, (r^2+r+1)
  have hn0 : 0 < D*Y*R^2 := hn ▸ (by positivity : 0 < 7*t)
  have hdy := Nat.pos_of_dvd_of_pos (dvd_mul_right (D*Y) (R^2)) hn0
  have hr := Nat.pos_of_dvd_of_pos (dvd_mul_left (R^2) (D*Y)) hn0
  have hy := Nat.pos_of_dvd_of_pos (dvd_mul_left Y D) hdy
  have hd0 := Nat.pos_of_dvd_of_pos (dvd_mul_right D Y) hdy
  have bal : sigma 1 D * (7*sigma 1 Y*Q) = Y*(9*D*R^2) := by
    calc
      _ = 7*(sigma 1 D * sigma 1 Y * Q) := by ring
      _ = 7*(9*t) := by rw [← hs]
      _ = 9*(7*t) := by ring
      _ = _ := by rw [hn]; ring
  have hcop : Y.Coprime (7*sigma 1 Y*Q) := by
    apply Nat.coprime_of_dvd
    intro q hq hqy
    have h2 := (hY q hq hqy).1
    have h7 : ¬q ∣ 7 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp h
      omega
    have hQ : q.Coprime Q := Nat.coprime_prod_right_iff.mpr fun r _ =>
      hq.coprime_iff_not_dvd.mpr (avoid_two_mod_three hq h2 r)
    exact hq.coprime_iff_not_dvd.mp
      (((hq.coprime_iff_not_dvd.mpr h7).mul_right
        (hq.coprime_iff_not_dvd.mpr (hσY q hq h2))).mul_right hQ)
  have hd : Y ∣ sigma 1 D := hcop.dvd_of_dvd_mul_right (by rw [bal]; exact dvd_mul_right _ _)
  let L := sigma 1 D / Y * sigma 1 Y
  have he : 7*L*Q = 9*D*R^2 := by
    apply Nat.eq_of_mul_eq_mul_left hy
    calc
      _ = (Y*(sigma 1 D / Y)) * (7*sigma 1 Y*Q) := by dsimp [L]; ring
      _ = _ := by rw [Nat.mul_div_cancel' hd]; exact bal
  have hL : Y ≤ L := by
    have hk0 := Nat.div_pos (Nat.le_of_dvd (sigma_pos 1 D hd0.ne') hd) hy
    exact (sigma_ge hy).trans (Nat.le_mul_of_pos_left _ hk0)
  have hle : R^2 ≤ Q := by
    unfold R Q
    rw [← Finset.prod_pow]
    exact prod_le_prod' fun r _ => by omega
  exact ⟨hcard, hd, L, rfl, hy, hL,
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hle).trans he.le) hr, he⟩

-- For each fixed D there are only finitely many candidates for the
-- entire original number 7t. The bound is uniform over Y and the primes.
lemma search_cutoff {t D Y R L : ℕ} (ht : 0 < t) (ho : Odd (7*t))
    (h3 : ¬3 ∣ 7*t) (hn : 7*t = D*Y*R^2)
    (hD : ∀ q : ℕ, q.Prime → q ∣ D → q^4 ∣ D)
    (hY : Y ≤ L) (hR : R ≤ L) (hL : 7*L ≤ 9*D) :
    625 ≤ D ∧ 343*(7*t) ≤ 729*D^4 := by
  have hb : 343*(7*t) ≤ 729*D^4 := by
    calc
      _ = 343*(D*Y*R^2) := by rw [hn]
      _ ≤ 343*(D*L*L^2) := by gcongr
      _ = D*(7*L)^3 := by ring
      _ ≤ D*(9*D)^3 := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hL 3)
      _ = _ := by ring
  refine ⟨?_, hb⟩
  have hd : D ≠ 1 := by intro e; rw [e] at hb; norm_num at hb; omega
  have hp := Nat.minFac_prime hd
  have hpd := Nat.minFac_dvd D
  have hpt : D.minFac ∣ 7*t := by
    rw [hn]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpd _) _
  have h5 : 5 ≤ D.minFac := by
    have ho' := Nat.odd_iff.mp (ho.of_dvd_nat hpt)
    have hne : D.minFac ≠ 3 := fun h => h3 (h ▸ hpt)
    have := hp.two_le
    omega
  have hpos : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro e
    simp [e, ht.ne'] at hn
  exact (Nat.pow_le_pow_left h5 4).trans (Nat.le_of_dvd hpos (hD _ hp hpd))

lemma cases_small {S : Finset ℕ} (hc : S.card ≤ 2) :
    S = ∅ ∨ (∃ q, S = {q}) ∨ (∃ p q, p < q ∧ S = {p,q}) := by
  have := Nat.lt_or_eq_of_le hc
  rcases this with hlt | h2
  · rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
    · exact Or.inl (card_eq_zero.mp h0)
    · exact Or.inr (Or.inl (card_eq_one.mp h1))
  · obtain ⟨p, q, hne, he⟩ := card_eq_two.mp h2
    right; right
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p, q, h, he⟩
    · exact ⟨q, p, h, he.trans (Finset.pair_comm _ _)⟩

lemma balance_pair {p q D L : ℕ}
    (he : 7*L*((p^2+p+1)*(q^2+q+1)) = 9*D*(p*q)^2) :
    7*L*(p^2+p+1)*(q^2+q+1) = 9*D*p^2*q^2 ∧
    7*L*(q^2+q+1)*(p^2+p+1) = 9*D*q^2*p^2 := by
  constructor <;> linear_combination he

-- This theorem needs no search hypotheses. It also works without excluding 13.
set_option maxHeartbeats 800000 in
lemma bounded_solutions {t : ℕ} (ht : Odd t) (ht3 : ¬3 ∣ t)
    (hs : sigma 1 (7*t) = 9*t) :
    ∃ D Y L : ℕ, ∃ S : Finset ℕ,
      625 ≤ D ∧ 343*(7*t) ≤ 729*D^4 ∧ IsSquare D ∧
      (∀ q : ℕ, q.Prime → q ∣ D → q^4 ∣ D) ∧
      Y ∈ (sigma 1 D).divisors ∧ D.Coprime Y ∧
      (∀ q : ℕ, q.Prime → q ∣ Y → q % 3 = 2 ∧ q^2 ∣ Y ∧ ¬q^3 ∣ Y) ∧
      L = sigma 1 D / Y * sigma 1 Y ∧ Y ≤ L ∧ 7*L ≤ 9*D ∧
      S.card ≤ 2 ∧ (∀ q ∈ S, q.Prime ∧ q % 3 = 1 ∧ ¬q ∣ D*Y) ∧
      (∏ r ∈ S, r) ≤ L ∧ 7*t = D*Y*(∏ r ∈ S, r)^2 ∧
      7*L*(∏ r ∈ S, (r^2+r+1)) = 9*D*(∏ r ∈ S, r)^2 := by
  have ht0 : 0 < t := by rw [Nat.odd_iff] at ht; omega
  have ho : Odd (7*t) := (by decide : Odd (7:ℕ)).mul ht
  have h3 : ¬3 ∣ 7*t := fun h => ht3
    ((by decide : Nat.Coprime 3 7).dvd_of_dvd_mul_left h)
  have hodd : Odd (sigma 1 (7*t)) := by rw [hs]; exact (by decide : Odd (9:ℕ)).mul ht
  obtain ⟨D, Y, S, hn, he, hsq, hD, hc, hY, hσY, hS⟩ := split_blocks _ ho hodd h3
  obtain ⟨hcard, hd, L, hdef, hy, hyL, hL, hbal⟩ :=
    normalize_blocks ht0 ht3 hn (hs.symm.trans he) hY hσY hS
  have hl := hy.trans_le hyL
  have hR : (∏ r ∈ S, r) ≤ L := by
    rcases cases_small hcard with h0 | ⟨q, hq⟩ | ⟨p, q, hlt, hpq⟩
    · rw [h0, prod_empty]
      exact Nat.succ_le_of_lt hl
    · subst S
      have h := (hS q (mem_singleton_self _)).1
      simp only [prod_singleton] at hbal ⊢
      exact Nat.le_of_dvd hl (single_bound h (recover_prime h (by positivity) hbal).2.1)
    · subst S
      obtain ⟨hp, hp1, _⟩ := hS p (by simp)
      have hq := (hS q (by simp)).1
      simp only [prod_insert (show p ∉ ({q} : Finset ℕ) by simp [hlt.ne]), prod_singleton] at hbal ⊢
      obtain ⟨eqQ, eqP⟩ := balance_pair hbal
      exact pair_bound hp hq hp1 hlt hl (recover_prime hp (by positivity) eqP).2.1
        (recover_prime hq (by positivity) eqQ).2.1
  obtain ⟨hmin, hb⟩ := search_cutoff ht0 ho h3 hn hD hyL hR hL
  have hd0 : D ≠ 0 := by omega
  exact ⟨D, Y, L, S, hmin, hb, hsq, hD, Nat.mem_divisors.mpr ⟨hd, (sigma_pos 1 D hd0).ne'⟩,
    hc, hY, hdef, hyL, hL, hcard, hS, hR, hn, hbal⟩

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3 t ht ht3 ht13 hs
  obtain ⟨D, Y, L, S, hmin, _, hsq, hD, hy, hc, hY, hdef, hyL, hL, hcard, hS, hR, hn, he⟩ :=
    bounded_solutions ht ht3 hs
  have hl : 0 < L := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hy).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hy).2)).trans_le hyL
  have ho : Odd (7*t) := (by decide : Odd (7:ℕ)).mul ht
  have hnt : ¬3 ∣ 7*t := fun h => ht3
    ((by decide : Nat.Coprime 3 7).dvd_of_dvd_mul_left h)
  have hnt' : ¬13 ∣ 7*t := fun h => ht13
    ((by decide : Nat.Coprime 13 7).dvd_of_dvd_mul_left h)
  rw [hn] at ho hnt hnt'
  rcases cases_small hcard with h0 | ⟨q, hq⟩ | ⟨p, q, hlt, hpq⟩
  · subst S
    simp only [prod_empty, one_pow, mul_one] at ho hnt hnt' he
    have g := h1 D hmin hsq hD Y hy hc hY
    dsimp only at g
    rw [← hdef] at g
    exact g hyL hL ho hnt hnt' he
  · subst S
    obtain ⟨hq', hq1, hqd⟩ := hS q (mem_singleton_self _)
    simp only [prod_singleton] at ho hnt hnt' he
    obtain ⟨hlt, hd, hrec⟩ := recover_prime hq' (by positivity) he
    have g := h2 D hmin hsq hD Y hy hc hY
    dsimp only at g
    rw [← hdef, hrec] at g
    exact g hyL hL hlt hq' hq1 hqd hd (single_bound hq' hd) ho hnt hnt' he
  · subst S
    obtain ⟨hp, hp1, hpd⟩ := hS p (by simp)
    obtain ⟨hq, hq1, hqd⟩ := hS q (by simp)
    simp only [prod_insert (show p ∉ ({q} : Finset ℕ) by simp [hlt.ne]), prod_singleton]
      at ho hnt hnt' hR he
    obtain ⟨eqQ, eqP⟩ := balance_pair he
    obtain ⟨hab, hdq, hrec⟩ := recover_prime hq (by positivity) eqQ
    have hdp := (recover_prime hp (by positivity) eqP).2.1
    have hp2 : p^2 < L := by rw [sq]; exact (Nat.mul_lt_mul_of_pos_left hlt hp.pos).trans_le hR
    have g := h3 D hmin hsq hD Y hy hc hY
    dsimp only at g
    rw [← hdef] at g
    specialize g hyL hL p hp2 hp hp1 hpd hab
    rw [hrec] at g
    exact g hlt hR hq hq1 hqd hdq hdp ho hnt hnt' eqQ

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1_H1_R1
