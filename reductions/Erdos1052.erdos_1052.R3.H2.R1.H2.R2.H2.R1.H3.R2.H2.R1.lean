import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2

/-!
Let S = 2^a + 1. For odd a > 3 there is a prime q ≠ 3 dividing S
with q = 3 modulo 8. If q = 19 modulo 24 and its exponent in n is odd,
(q + 1) / 4 is odd and has a prime factor r = 2 modulo 3. All other cases
can use q itself. Thus an even exponent occurs at one of these two
positions, or an odd exponent at such a position supplies an extra 3.

In both cases the divisor of n contains the entire factor S.
When the prime comes from (q + 1) / 4, the divisibility also keeps that
whole factor. Lifting the exponent gives the full power of 3 from an odd
exponent. For an even exponent equal to 2 modulo 4 and r equal to 3 or 5
modulo 8, a prime equal to 5 modulo 8 occurs with odd multiplicity in
(r²+1)/2 and divides n outside S. The two bounds below are open.

For the quadratic-residue calculation at odd binary exponents, see
@DPS0340 (Erdos1052.erdos_1052.R1.H2.R2). For the prime other than 3,
see @archittyagi06, PR 52012. The successor (q + 1) / 4 for a simple q occurs
in @stubbi's Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.
The valuation computation uses mathlib's padicValNat.pow_add_pow.
-/

-- Credit: @UlteriorAI

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2_H2_R1

open Finset

private theorem shift_dvd (x : ℕ) {e : ℕ} (he : Odd e) : x + 1 ∣ x ^ e + 1 := by
  simpa using he.nat_add_dvd_pow_add_pow x 1

private theorem odd_seed_classes {a q : ℕ} (ha : Odd a) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hq2).mp
  obtain ⟨k, rfl⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rw [pow_succ, two_mul, pow_add] at hz
  refine ⟨(2 : ZMod q) ^ k * 2, ?_⟩
  linear_combination -2 * hz

private theorem factor_not_one_mod {w m : ℕ} (hw : w ≠ 0) (hm : ¬ w ≡ 1 [MOD m]) :
    ∃ q ∈ w.primeFactors, ¬ q ^ w.factorization q ≡ 1 [MOD m] := by
  by_contra! hall
  apply hm
  rw [← Nat.prod_factorization_pow_eq_self hw]
  exact Nat.ModEq.prod_one hall

private theorem prime_not_one_mod {w m : ℕ} (hw : w ≠ 0) (hm : ¬ w ≡ 1 [MOD m]) :
    ∃ q, q.Prime ∧ q ∣ w ∧ ¬ q ≡ 1 [MOD m] := by
  obtain ⟨q, hq, hpow⟩ := factor_not_one_mod hw hm
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq,
    fun h => hpow (by simpa using h.pow (w.factorization q))⟩

private theorem marked_coprime_three {d : ℕ} (ho : Odd d) (h3 : ¬ 3 ∣ d) (hl : 3 ≤ d) :
    ∃ q, q.Prime ∧ q ≠ 3 ∧ q % 8 = 3 ∧ q ∣ 2 ^ d + 1 := by
  obtain ⟨w, hw⟩ := shift_dvd 2 ho
  have h8 : 8 ∣ 2 ^ d := pow_dvd_pow 2 hl
  have hw8 : w % 8 = 3 := by omega
  have hperiod : 2 ^ d + 1 ≡ 2 ^ (d % 6) + 1 [MOD 9] := by
    calc
      2 ^ d + 1 = (2 ^ 6) ^ (d / 6) * 2 ^ (d % 6) + 1 := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≡ 1 * 2 ^ (d % 6) + 1 [MOD 9] := by
        simpa only [one_pow] using (((show 2 ^ 6 ≡ 1 [MOD 9] by decide).pow (d / 6)).mul_right
          (2 ^ (d % 6))).add_right 1
      _ = _ := by simp
  have hdodd := Nat.odd_iff.mp ho
  have hr : d % 6 = 1 ∨ d % 6 = 5 := by omega
  have hw3 : ¬ 3 ∣ w := by
    rcases hr with h | h <;> rw [h] at hperiod
    · change (2 ^ d + 1) % 9 = 3 at hperiod
      omega
    · change (2 ^ d + 1) % 9 = 6 at hperiod
      omega
  obtain ⟨q, hp, hqw, hq1⟩ := prime_not_one_mod (w := w) (m := 8) (by omega)
    (by change ¬ w % 8 = 1; omega)
  have hd : q ∣ 2 ^ d + 1 := hw ▸ hqw.trans (dvd_mul_left _ _)
  exact ⟨q, hp, fun h => hw3 (h ▸ hqw),
    (odd_seed_classes ho hp (by rintro rfl; omega) hd).resolve_left hq1, hd⟩

private theorem marked_prime {a : ℕ} (ho : Odd a) (hl : 3 < a) :
    ∃ q, q.Prime ∧ q ≠ 3 ∧ q % 8 = 3 ∧ q ∣ 2 ^ a + 1 := by
  have ha := Nat.odd_iff.mp ho
  by_cases h9 : 9 ∣ a
  · obtain ⟨k, hk⟩ := h9
    have hkodd : Odd k := Nat.odd_iff.mpr (by omega)
    refine ⟨19, by decide, by decide, by decide, ?_⟩
    rw [hk, pow_mul]
    exact (by decide : 19 ∣ 2 ^ 9 + 1).trans (shift_dvd _ hkodd)
  by_cases h3 : 3 ∣ a
  · obtain ⟨k, hk⟩ := h3
    obtain ⟨q, hp, hq3, hq8, hd⟩ := marked_coprime_three (d := k)
      (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)
    refine ⟨q, hp, hq3, hq8, ?_⟩
    rw [hk, mul_comm 3 k, pow_mul]
    exact hd.trans (shift_dvd _ (by decide : Odd 3))
  exact marked_coprime_three ho h3 (by omega)

private theorem successor_prime {q : ℕ} (hq : q % 24 = 19) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ (q + 1) / 4 := by
  let c := (q + 1) / 4
  have hc : c % 3 = 2 := by dsimp [c]; omega
  have hcodd : c % 2 = 1 := by dsimp [c]; omega
  obtain ⟨r, hp, hd, h1⟩ := prime_not_one_mod (w := c) (m := 3) (by omega)
    (by change ¬ c % 3 = 1; omega)
  have hn0 : r % 3 ≠ 0 := by
    intro h
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hd)
    omega
  change ¬ r % 3 = 1 at h1
  exact ⟨r, hp, by rintro rfl; omega, by omega, hd⟩

private theorem mem_of_shift {n p r : ℕ} (hn : 0 < n)
    (bal : ∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i) = 2 * n)
    (hp : p ∈ n.primeFactors) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ p ^ n.factorization p + 1) : r ∈ n.primeFactors := by
  have ht : r ∣ 2 * n := by
    rw [← bal]
    exact (add_comm _ 1 ▸ hd).trans (Finset.dvd_prod_of_mem _ hp)
  exact Nat.mem_primeFactors.mpr ⟨hr, (hr.dvd_mul.mp ht).resolve_left
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)), hn.ne'⟩

private theorem find_prime {n : ℕ} (hn : 0 < n) (h2 : 2 ∈ n.primeFactors)
    (bal : ∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i) = 2 * n)
    (ho : Odd (padicValNat 2 n)) (hl : 3 < padicValNat 2 n) :
    ∃ r c, (r ∈ n.primeFactors ∧ r ≠ 2 ∧
        ((c = 1 ∧ r ≠ 3 ∧ r % 8 = 3 ∧ r ∣ 2 ^ padicValNat 2 n + 1) ∨
         (r % 3 = 2 ∧ ∃ q ∈ n.primeFactors, q % 24 = 19 ∧
           q ∣ 2 ^ padicValNat 2 n + 1 ∧ Odd (n.factorization q) ∧
           c = (q + 1) / 4 ∧ r ∣ c))) ∧
      (Even (n.factorization r) ∨ r % 3 = 2) := by
  obtain ⟨q, hq, hq3, hq8, hd⟩ := marked_prime ho hl
  have hqmem := mem_of_shift hn bal h2 hq (by omega)
    (by simpa only [Nat.factorization_def n Nat.prime_two] using hd)
  by_cases hstop : Even (n.factorization q) ∨ q % 3 = 2
  · exact ⟨q, 1, ⟨hqmem, by omega, Or.inl ⟨rfl, hq3, hq8, hd⟩⟩, hstop⟩
  have hoq := Nat.not_even_iff_odd.mp (fun h => hstop (Or.inl h))
  have hq0 : q % 3 ≠ 0 := fun h => hq3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hq24 : q % 24 = 19 := by
    have h := fun (e : q % 3 = 2) => hstop (Or.inr e)
    omega
  obtain ⟨r, hr, hr2, hr3, hrc⟩ := successor_prime hq24
  have hc : (q + 1) / 4 ∣ q + 1 := Nat.div_dvd_of_dvd (by omega)
  have hrmem := mem_of_shift hn bal hqmem hr hr2 (hrc.trans (hc.trans (shift_dvd q hoq)))
  exact ⟨r, (q + 1) / 4, ⟨hrmem, hr2, Or.inr ⟨hr3, q, hqmem, hq24, hd, hoq, rfl, hrc⟩⟩,
    Or.inr hr3⟩

private theorem product_divides {n r c d : ℕ} (h2 : 2 ∈ n.primeFactors)
    (bal : ∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i) = 2 * n)
    (ha : 0 < padicValNat 2 n)
    (h : r ∈ n.primeFactors ∧ r ≠ 2 ∧
        ((c = 1 ∧ r ≠ 3 ∧ r % 8 = 3 ∧ r ∣ 2 ^ padicValNat 2 n + 1) ∨
         (r % 3 = 2 ∧ ∃ q ∈ n.primeFactors, q % 24 = 19 ∧
           q ∣ 2 ^ padicValNat 2 n + 1 ∧ Odd (n.factorization q) ∧
           c = (q + 1) / 4 ∧ r ∣ c)))
    (hd : Odd d) (hrd : d ∣ r ^ n.factorization r + 1) :
    (2 ^ padicValNat 2 n + 1) * c * d ∣ n := by
  let F := fun p : ℕ => 1 + p ^ n.factorization p
  have hseed : 2 ^ padicValNat 2 n + 1 = F 2 := by
    simp only [F, Nat.factorization_def n Nat.prime_two, add_comm]
  have hSo : Odd (2 ^ padicValNat 2 n + 1) := by
    have := dvd_pow_self 2 ha.ne'
    exact Nat.odd_iff.mpr (by omega)
  have hdr : d ∣ F r := by simpa only [F, add_comm] using hrd
  obtain ⟨hrn, hr2, h | h⟩ := h
  · obtain ⟨rfl, _⟩ := h
    rw [mul_one]
    apply (hSo.mul hd).coprime_two_right.dvd_of_dvd_mul_left
    rw [hseed, ← bal]
    have hs : ({2, r} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset_iff.mpr ⟨h2, Finset.singleton_subset_iff.mpr hrn⟩
    have ht := Finset.prod_dvd_prod_of_subset _ _ F hs
    apply (Nat.mul_dvd_mul (dvd_refl (F 2)) hdr).trans
    simpa [Ne.symm hr2] using ht
  · obtain ⟨hr3, q, hqn, hq24, _, hoq, rfl, _⟩ := h
    have hco : Odd ((q + 1) / 4) := Nat.odd_iff.mpr (by omega)
    apply ((hSo.mul hco).mul hd).coprime_two_right.dvd_of_dvd_mul_left
    rw [hseed, ← bal]
    have hq2 : q ≠ 2 := by omega
    have hqr : q ≠ r := by omega
    have hcq : (q + 1) / 4 ∣ F q := by
      simpa only [F, add_comm 1] using
        (Nat.div_dvd_of_dvd (by omega : 4 ∣ q + 1)).trans (shift_dvd q hoq)
    have hs : ({2, q, r} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset_iff.mpr ⟨h2, Finset.insert_subset_iff.mpr
        ⟨hqn, Finset.singleton_subset_iff.mpr hrn⟩⟩
    have ht := Finset.prod_dvd_prod_of_subset _ _ F hs
    apply (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (F 2)) hcq) hdr).trans
    simpa [Ne.symm hq2, Ne.symm hr2, hqr, mul_assoc] using ht

private theorem even_exponent_half {r e : ℕ} (hr : Odd r) (he : Even e) :
    Odd ((r ^ e + 1) / 2) ∧ (r ^ e + 1) / 2 ∣ r ^ e + 1 := by
  obtain ⟨k, rfl⟩ := he
  have ho := Nat.odd_iff.mp (hr.pow (n := k))
  have hs : (r ^ (k + k)) % 4 = 1 := by
    rw [pow_add, Nat.mul_mod]
    rcases (show r ^ k % 4 = 1 ∨ r ^ k % 4 = 3 by omega) with h | h <;> rw [h]
  exact ⟨Nat.odd_iff.mpr (by omega), Nat.div_dvd_of_dvd (by omega)⟩

/-- A square shift whose odd part is 5 modulo 8 has a prime factor of odd
multiplicity that cannot divide 2^a + 1 for odd a. -/
theorem square_shift_prime {n r : ℕ} (hn : 0 < n)
    (bal : ∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i) = 2 * n)
    (ha : Odd (padicValNat 2 n)) (hr : r ∈ n.primeFactors)
    (hr8 : r % 8 = 3 ∨ r % 8 = 5) (he : n.factorization r % 4 = 2) :
    ∃ u ∈ n.primeFactors, u % 8 = 5 ∧ u ∣ r ^ 2 + 1 ∧
      Odd (((r ^ 2 + 1) / 2).factorization u) ∧ ¬ u ∣ 2 ^ padicValNat 2 n + 1 := by
  let w := (r ^ 2 + 1) / 2
  have hs : r ^ 2 % 16 = 9 := by
    rw [Nat.pow_mod]
    rcases (show r % 16 = 3 ∨ r % 16 = 5 ∨ r % 16 = 11 ∨ r % 16 = 13 by omega)
      with h | h | h | h <;> rw [h]
  have hw8 : w % 8 = 5 := by dsimp [w]; omega
  have hwd : w ∣ r ^ 2 + 1 := Nat.div_dvd_of_dvd (by omega)
  obtain ⟨u, huw, hpow⟩ := factor_not_one_mod (w := w) (m := 8) (by omega)
    (by change ¬ w % 8 = 1; omega)
  have hu := Nat.prime_of_mem_primeFactors huw
  have hd := Nat.dvd_of_mem_primeFactors huw
  have hud := hd.trans hwd
  have hu2 : u ≠ 2 := by rintro rfl; omega
  let : Fact u.Prime := ⟨hu⟩
  have hz := (ZMod.natCast_eq_zero_iff _ u).mpr hud
  push_cast at hz
  have hneg : IsSquare (-1 : ZMod u) := ⟨(r : ZMod u), by linear_combination -hz⟩
  have hu4 := (ZMod.exists_sq_eq_neg_one_iff (p := u)).mp hneg
  have huo := Nat.odd_iff.mp (hu.odd_of_ne_two hu2)
  have hu8 : u % 8 = 5 := by
    by_contra h
    have h1 : u ≡ 1 [MOD 8] := by change u % 8 = 1; omega
    exact hpow (by simpa using h1.pow (w.factorization u))
  have hv : Odd (w.factorization u) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k, hk⟩
    have hsq : u ^ 2 ≡ 1 [MOD 8] := (show u ≡ 5 [MOD 8] from hu8).pow 2 |>.trans (by decide)
    apply hpow
    rw [hk, ← two_mul, pow_mul]
    simpa using hsq.pow k
  have hshift : r ^ 2 + 1 ∣ r ^ n.factorization r + 1 := by
    have heq : n.factorization r = 2 * (n.factorization r / 2) := by omega
    conv_rhs => rw [heq, pow_mul]
    exact shift_dvd _ (Nat.odd_iff.mpr (by omega))
  refine ⟨u, mem_of_shift hn bal hr hu hu2 (hud.trans hshift), hu8, hud, hv, ?_⟩
  intro h
  rcases odd_seed_classes ha hu hu2 h with h1 | h3 <;> omega

/-- For every odd binary exponent larger than three, an even exponent at the
specified prime contributes its entire odd half-shift, or an odd exponent
contributes its full power of three in addition to the factor 2^a + 1. -/
theorem binary_prime_alternatives {n : ℕ} (hn : 0 < n) (h2 : 2 ∈ n.primeFactors)
    (bal : ∏ i ∈ n.primeFactors, (1 + i ^ n.factorization i) = 2 * n)
    (ha : Odd (padicValNat 2 n)) (hl : 3 < padicValNat 2 n) :
    ∃ r c, (r ∈ n.primeFactors ∧ r ≠ 2 ∧
        ((c = 1 ∧ r ≠ 3 ∧ r % 8 = 3 ∧ r ∣ 2 ^ padicValNat 2 n + 1) ∨
         (r % 3 = 2 ∧ ∃ q ∈ n.primeFactors, q % 24 = 19 ∧
           q ∣ 2 ^ padicValNat 2 n + 1 ∧ Odd (n.factorization q) ∧
           c = (q + 1) / 4 ∧ r ∣ c))) ∧
      ((Even (n.factorization r) ∧
        (2 ^ padicValNat 2 n + 1) * c * ((r ^ n.factorization r + 1) / 2) ∣ n) ∨
       (r % 3 = 2 ∧ Odd (n.factorization r) ∧
        (2 ^ padicValNat 2 n + 1) * c *
          3 ^ (padicValNat 3 (r + 1) + padicValNat 3 (n.factorization r)) ∣ n)) := by
  obtain ⟨r, c, hf, hrc⟩ := find_prime hn h2 bal ha hl
  refine ⟨r, c, hf, ?_⟩
  by_cases he : Even (n.factorization r)
  · have hrodd := (Nat.prime_of_mem_primeFactors hf.1).odd_of_ne_two hf.2.1
    obtain ⟨ho, hd⟩ := even_exponent_half hrodd he
    exact Or.inl ⟨he, product_divides h2 bal (by omega) hf ho hd⟩
  · have hr3 := hrc.resolve_left he
    have hor := Nat.not_even_iff_odd.mp he
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hv : padicValNat 3 (r ^ n.factorization r + 1) =
        padicValNat 3 (r + 1) + padicValNat 3 (n.factorization r) := by
      simpa only [one_pow] using (padicValNat.pow_add_pow (p := 3) (x := r) (y := 1)
        (by decide) (by omega) (by omega) hor)
    have hd : 3 ^ (padicValNat 3 (r + 1) + padicValNat 3 (n.factorization r)) ∣
        r ^ n.factorization r + 1 := hv ▸ pow_padicValNat_dvd
    exact Or.inr ⟨hr3, hor, product_divides h2 bal (by omega) hf ((by decide : Odd 3).pow) hd⟩

/-- Bound the binary exponent when the indicated prime has even exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n % 4 = 1 → ∀ r c : ℕ,
    (r ∈ n.primeFactors ∧ r ≠ 2 ∧
        ((c = 1 ∧ r ≠ 3 ∧ r % 8 = 3 ∧ r ∣ 2 ^ padicValNat 2 n + 1) ∨
         (r % 3 = 2 ∧ ∃ q ∈ n.primeFactors, q % 24 = 19 ∧
           q ∣ 2 ^ padicValNat 2 n + 1 ∧ Odd (n.factorization q) ∧
           c = (q + 1) / 4 ∧ r ∣ c))) →
    Even (n.factorization r) →
    (2 ^ padicValNat 2 n + 1) * c * ((r ^ n.factorization r + 1) / 2) ∣ n →
    ((r % 8 = 3 ∨ r % 8 = 5) → n.factorization r % 4 = 2 →
      ∃ u ∈ n.primeFactors, u % 8 = 5 ∧ u ∣ r ^ 2 + 1 ∧
        Odd (((r ^ 2 + 1) / 2).factorization u) ∧ ¬ u ∣ 2 ^ padicValNat 2 n + 1) →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent when an odd exponent supplies a further factor of 3. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    padicValNat 2 n % 4 = 1 → ∀ r c : ℕ,
    (r ∈ n.primeFactors ∧ r ≠ 2 ∧
        ((c = 1 ∧ r ≠ 3 ∧ r % 8 = 3 ∧ r ∣ 2 ^ padicValNat 2 n + 1) ∨
         (r % 3 = 2 ∧ ∃ q ∈ n.primeFactors, q % 24 = 19 ∧
           q ∣ 2 ^ padicValNat 2 n + 1 ∧ Odd (n.factorization q) ∧
           c = (q + 1) / 4 ∧ r ∣ c))) →
    r % 3 = 2 → Odd (n.factorization r) →
    (2 ^ padicValNat 2 n + 1) * c *
      3 ^ (padicValNat 3 (r + 1) + padicValNat 3 (n.factorization r)) ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hprod _
  refine ⟨max 1 (max A B), ?_⟩
  intro n hn hcard hmod
  by_cases hl : 3 < padicValNat 2 n
  · obtain ⟨hpos, heven, bal⟩ := hprod n hn
    have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hpos.ne'⟩
    have ha : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
    obtain ⟨r, c, hf, he | ht⟩ := binary_prime_alternatives hpos h2 bal ha hl
    · have hb := hA n hn hcard hmod r c hf he.1 he.2 (square_shift_prime hpos bal ha hf.1)
      exact hb.trans ((le_max_left A B).trans (le_max_right 1 _))
    · have hb := hB n hn hcard hmod r c hf ht.1 ht.2.1 ht.2.2
      exact hb.trans ((le_max_right A B).trans (le_max_right 1 _))
  · have : padicValNat 2 n ≤ 1 := by omega
    exact this.trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R2_H2_R1
