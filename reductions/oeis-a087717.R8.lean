-- Credit: @MBimrose
import OMAStatements.S_oeis_a087717
import Mathlib

/-!
# Reduction oeis-a087717.R8

A strictly weaker variant of R1/R3/R4: the hypotheses are restricted to primes with a
FOUR-element prime Cunningham chain (plus one explicit residual subcase).

Sieve facts proved below (Mathlib only): a residual prime `p` (`p`, `2p-1`, `4p-3` prime)
with `p > 3` satisfies `p % 3 = 1`, `p % 5 ∈ {1,4}` and `p % 7 ∈ {1,2,3,5}`.  Hence:
  * if `p % 5 = 1` and `a_3 = 8p-7` is COMPOSITE, then `minFac a_3 ≥ 11` (it is odd and
    3, 5, 7 do not divide it), so `step^[4] p = a_3 / minFac a_3 ≤ (8p-7)/11 < p`:
    a PROVED descent;
  * if `p % 5 = 4`, then `5 ∣ a_3` and `minFac a_3 = 5`, so `step^[4] p = v = (8p-7)/5`;
    if `v` is COMPOSITE then `step^[5] p = v / minFac v ≤ v/3 < p`: a PROVED descent.
Level 4: the same residues give `minFac (16p-15) ≥ 11` (2,3,5,7 do not divide `16p-15`), and a
PROVED level-4 descent holds whenever `minFac (16p-15) ≥ 17`:
`step^[5] p = (16p-15)/minFac ≤ (16p-15)/17 < p`.
Level 5: similarly `minFac (32p-31) ≥ 11` (proved in
`drafts/oeis-a087717/level5_dynamics.lean`, which I re-verified; not copied
here), and a PROVED level-5 descent holds whenever `minFac (32p-31) ≥ 37`:
`step^[6] p ≤ (32p-31)/37 < p`.

So the target follows from four descent statements on the surviving subfamilies:
  `H1 : p ≡ 1 (mod 5)`, residual, `p > 19`, `8p-7`, `16p-15`, `32p-31` prime (SIX-element chain)
        =>  some iterate is `< p`,
  `H2 : p ≡ 1 (mod 5)`, residual, `p > 19`, chain-5, `32p-31` composite with `minFac ≤ 36`
        (i.e. `minFac ∈ {11,13,17,19,23,29,31}`)  =>  some iterate is `< p`,
  `H3 : p ≡ 1 (mod 5)`, residual, `p > 19`, chain-4, `16p-15` composite with
        `minFac ∈ {11,13}`  =>  some iterate is `< p`,
  `H4 : p ≡ 4 (mod 5)`, residual, `p > 19`, `(8p-7)/5` prime  =>  some iterate is `< p`.
Each of H1–H4 is implied by R1's H1/H2, by R3's/R4's hypotheses and by R6's/R7's, so this is
strictly weaker than all of them (and sparser: only six-element chains and the two explicit
growth classes survive).  The theorem `main` below is complete.  Lemmas `step_prime`, `step_comp`, `comp_bounds`,
`minFac_ne_two`, `shift` are copied from `reductions/oeis-a087717.R1.lean` (credit: that
file's authors); the sieve/growth lemmas are kernel-checked lemmas in
`drafts/oeis-a087717/sieve.lean` and `drafts/oeis-a087717/growth.lean`.
-/

namespace OMA.R_oeis_a087717_R8

open OMA.S_oeis_a087717

/-- Residual `p ≡ 1 (mod 5)`, `p > 19`, with a SIX-element prime chain (`8p-7`, `16p-15` and
`32p-31` prime): some iterate is below `p`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 5 = 1 →
  (8 * p - 7).Prime → (16 * p - 15).Prime → (32 * p - 31).Prime → 19 < p →
  ∃ j : ℕ, (step^[j]) p < p

/-- Residual `p ≡ 1 (mod 5)`, `p > 19`, with a FIVE-element chain whose fifth element
`32p-31` is composite with no prime factor above 36 (`minFac ≤ 36`; by the level-5 exclusion
`11 ≤ minFac`, so this is `minFac ∈ {11,13,17,19,23,29,31}`, the non-descending classes at
level 5): some iterate is below `p`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 5 = 1 →
  (8 * p - 7).Prime → (16 * p - 15).Prime → ¬ (32 * p - 31).Prime →
  (32 * p - 31).minFac ≤ 36 → 19 < p → ∃ j : ℕ, (step^[j]) p < p

/-- Residual `p ≡ 1 (mod 5)`, `p > 19`, with a FOUR-element chain whose fourth element
`16p-15` is composite but has no prime factor above 16 (i.e. `minFac ∈ {11,13}`): some iterate
is below `p`. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 5 = 1 →
  (8 * p - 7).Prime → ¬ (16 * p - 15).Prime → (16 * p - 15).minFac ≤ 16 → 19 < p →
  ∃ j : ℕ, (step^[j]) p < p

/-- Residual `p ≡ 4 (mod 5)`, `p > 19`, whose chain-break value `(8p-7)/5` is prime:
some iterate is below `p`. -/
def H4 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 5 = 4 →
  19 < p → ((8 * p - 7) / 5).Prime → ∃ j : ℕ, (step^[j]) p < p

/-! ### Copied from `reductions/oeis-a087717.R1.lean` -/

lemma step_prime (p : ℕ) (hp : p.Prime) : step p = 2 * p - 1 := by
  unfold step; rw [if_pos (Or.inr hp)]

lemma step_comp (x : ℕ) (hx : 2 ≤ x) (hc : ¬ x.Prime) : step x = x / x.minFac := by
  unfold step; rw [if_neg (by rintro (h | h) <;> [omega; exact hc h])]

/-- For composite x ≥ 2: the image x / minFac x is in [minFac x, x). -/
lemma comp_bounds (x : ℕ) (hx : 2 ≤ x) (hc : ¬ x.Prime) :
    x.minFac ≤ x / x.minFac ∧ x / x.minFac < x := by
  have hq : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2 := hq.two_le
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hc
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  · exact Nat.div_lt_self (by omega) (by omega)

lemma minFac_ne_two (y : ℕ) (hy : y % 2 = 1) : y.minFac ≠ 2 := by
  intro h
  have := Nat.minFac_dvd y
  rw [h] at this
  omega

lemma shift (n m j : ℕ) (hj : step^[j] n = m)
    (hm : ∃ k : ℕ, step^[k] m = 3 ∨ step^[k] m = 19) :
    ∃ k : ℕ, step^[k] n = 3 ∨ step^[k] n = 19 := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨k + j, by rw [Function.iterate_add_apply, hj]; exact hk⟩


/-! ### Kernel-checked growth and sieve lemmas (drafts/oeis-a087717/sieve.lean, drafts/oeis-a087717/growth.lean) -/

/-- A prime dividing a prime equals it. -/
lemma prime_dvd_prime_eq {a q : ℕ} (hq : q.Prime) (ha : a.Prime) (hd : q ∣ a) : a = q :=
  (ha.dvd_iff_eq (by rintro rfl; exact Nat.not_prime_one hq)).mp hd

/-- Residual `p ≡ 4 (mod 5)`, `p > 5` ⇒ `minFac (8p-7) = 5`. -/
theorem minFac_eight_mul_sub_seven (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (h5 : p % 5 = 4) (hgt : 5 < p) :
    (8 * p - 7).minFac = 5 := by
  have hodd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    exact Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
  -- residual p ≡ 1 (mod 3): p ≡ 2 would force 3 | 2p-1, so 2p-1 = 3 and p = 2
  have h3 : p % 3 = 1 := by
    have hlt : p % 3 < 3 := Nat.mod_lt _ (by decide)
    have hrepr : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
    interval_cases h : p % 3
    · -- p = 3 => 4*3-3 = 9 composite
      have hp3 : p = 3 := prime_dvd_prime_eq Nat.prime_three hp (by
        exact ⟨p / 3, by rw [hrepr]; omega⟩)
      rw [hp3] at hp2
      norm_num at hp2
    · rfl
    · -- 3 | 2p-1 => 2p-1 = 3 => p = 2
      have hd : 3 ∣ 2 * p - 1 := ⟨2 * (p / 3) + 1, by rw [hrepr]; omega⟩
      have h3v := prime_dvd_prime_eq Nat.prime_three hp1 hd
      omega
  -- 5 divides 8p-7
  have hrepr : p = 5 * (p / 5) + 4 := by
    have := Nat.div_add_mod p 5
    omega
  have hdvd5 : 5 ∣ 8 * p - 7 := ⟨8 * (p / 5) + 5, by rw [hrepr]; omega⟩
  -- 3 does not divide 8p-7
  have hrepr3 : p = 3 * (p / 3) + 1 := by
    have := Nat.div_add_mod p 3
    omega
  have hnd3 : ¬ 3 ∣ 8 * p - 7 := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    have : 8 * p - 7 = 3 * k := hk
    omega
  have hval : 5 ≤ 8 * p - 7 := by omega
  have hnot1 : 8 * p - 7 ≠ 1 := by omega
  have hprime5 : (8 * p - 7).minFac.Prime := Nat.minFac_prime hnot1
  have hle : (8 * p - 7).minFac ≤ 5 :=
    Nat.minFac_le_of_dvd (by norm_num : 2 ≤ 5) hdvd5
  have hge : 2 ≤ (8 * p - 7).minFac := hprime5.two_le
  have hne3 : (8 * p - 7).minFac ≠ 3 := by
    intro h
    exact hnd3 (h ▸ Nat.minFac_dvd _)
  have hne2 : (8 * p - 7).minFac ≠ 2 := by
    intro h
    have h2 := Nat.minFac_dvd (8 * p - 7)
    rw [h] at h2
    omega
  interval_cases h : (8 * p - 7).minFac
  · omega
  · omega
  · norm_num at hprime5
  · omega

/-- Iterated step along the chain: `step^[3] p = 8p-7`. -/
theorem three_steps (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) : step^[3] p = 8 * p - 7 := by
  have hpge : 2 ≤ p := hp.two_le
  have h1 : step p = 2 * p - 1 := step_prime p hp
  have h2 : step (2 * p - 1) = 2 * (2 * p - 1) - 1 := step_prime (2 * p - 1) hp1
  have h3 : step (4 * p - 3) = 2 * (4 * p - 3) - 1 := step_prime (4 * p - 3) hp2
  have hkey : 2 * (2 * p - 1) - 1 = 4 * p - 3 := by omega
  show step (step (step p)) = 8 * p - 7
  rw [h1, h2, hkey, h3]
  omega

/-- **First-break growth bound**: for residual `p ≡ 4 (mod 5)`, `p > 5`, the fourth step lands
on `(8p-7)/5`, which is below `2p`. -/
theorem four_steps (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (h5 : p % 5 = 4) (hgt : 5 < p) :
    step^[4] p = (8 * p - 7) / 5 ∧ (8 * p - 7) / 5 < 2 * p := by
  have h3 := three_steps p hp hp1 hp2
  have hmf := minFac_eight_mul_sub_seven p hp hp1 hp2 h5 hgt
  have hrepr : p = 5 * (p / 5) + 4 := by
    have := Nat.div_add_mod p 5
    omega
  have hdiv5 : 5 ∣ 8 * p - 7 := ⟨8 * (p / 5) + 5, by rw [hrepr]; omega⟩
  have hcomp : ¬ (8 * p - 7).Prime := by
    intro hpr
    have h5eq := prime_dvd_prime_eq Nat.prime_five hpr hdiv5
    omega
  have hstep : step (8 * p - 7) = (8 * p - 7) / (8 * p - 7).minFac :=
    step_comp (8 * p - 7) (by omega) hcomp
  have hkey : step^[4] p = step (step^[3] p) := rfl
  rw [hkey, h3, hstep, hmf]
  constructor
  · rfl
  · omega


/-- **Descent for the `p ≡ 4 (mod 5)` class when `v = (8p-7)/5` is composite**:
if `v` is composite then the fifth iterate is `v / minFac v ≤ v/3 < p`. -/
theorem five_steps_drop_of_composite (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (h5 : p % 5 = 4) (hgt : 5 < p)
    (hv : ¬ ((8 * p - 7) / 5).Prime) : step^[5] p < p := by
  have hpge : 2 ≤ p := hp.two_le
  have hne2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
  have h4 := four_steps p hp hp1 hp2 h5 hgt
  obtain ⟨hstep4, -⟩ := h4
  -- `v = (8p-7)/5` is odd
  have hrepr : p = 5 * (p / 5) + 4 := by
    have := Nat.div_add_mod p 5
    omega
  have hdiv5 : 5 ∣ 8 * p - 7 := ⟨8 * (p / 5) + 5, by rw [hrepr]; omega⟩
  have h5v : 5 * ((8 * p - 7) / 5) = 8 * p - 7 := Nat.mul_div_cancel' hdiv5
  have hvodd : ((8 * p - 7) / 5) % 2 = 1 := by omega
  have hvpos : 0 < (8 * p - 7) / 5 := by omega
  have hvne1 : (8 * p - 7) / 5 ≠ 1 := by omega
  have hminprime : ((8 * p - 7) / 5).minFac.Prime := Nat.minFac_prime hvne1
  have hmin2 : 2 ≤ ((8 * p - 7) / 5).minFac := hminprime.two_le
  have hminne2 : ((8 * p - 7) / 5).minFac ≠ 2 := by
    intro h
    have hd := Nat.minFac_dvd ((8 * p - 7) / 5)
    rw [h] at hd
    omega
  have hmin3 : 3 ≤ ((8 * p - 7) / 5).minFac := by omega
  have hstep5 : step^[5] p = ((8 * p - 7) / 5) / ((8 * p - 7) / 5).minFac := by
    show step (step^[4] p) = _
    rw [hstep4, step_comp _ (by omega) hv]
  rw [hstep5, Nat.div_lt_iff_lt_mul (by omega)]
  have hv3 : (8 * p - 7) / 5 < 3 * p := by omega
  nlinarith [hmin3, hv3, Nat.zero_le p]


/-- Residual `p` that is odd satisfies `p ≡ 1 (mod 3)`. -/
theorem mod_three (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (hodd : p % 2 = 1) : p % 3 = 1 := by
  have hrepr : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
  have hlt : p % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : p % 3
  · -- 3 | p, so p = 3, but 4*3-3 = 9 is composite
    have hp3 : p = 3 := prime_dvd_prime_eq Nat.prime_three hp (by
      exact ⟨p / 3, by rw [hrepr]; omega⟩)
    rw [hp3] at hp2
    norm_num at hp2
  · rfl
  · -- 3 | 2p-1, so 2p-1 = 3, p = 2, contradicting oddness
    have hd : 3 ∣ 2 * p - 1 := ⟨2 * (p / 3) + 1, by rw [hrepr]; omega⟩
    have h3 := prime_dvd_prime_eq Nat.prime_three hp1 hd
    omega

/-- Residual `p > 3` satisfies `p % 5 = 1 ∨ p % 5 = 4`.
(Residues 0, 2, 3 are excluded by the primes `p`, `4p-3`, `2p-1`; residue 4 is NOT
excludable because it is trapped only at `a_3 = 8p-7`, which need not be prime.) -/
theorem mod_five (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (hgt : 3 < p) : p % 5 = 1 ∨ p % 5 = 4 := by
  have hrepr : p = 5 * (p / 5) + p % 5 := (Nat.div_add_mod p 5).symm
  have hlt : p % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases h : p % 5
  · -- 5 | p, so p = 5, but 4*5-3 = 17 is prime!  Check: 2*5-1 = 9 is composite
    have hp5 : p = 5 := prime_dvd_prime_eq Nat.prime_five hp (by
      exact ⟨p / 5, by rw [hrepr]; omega⟩)
    rw [hp5] at hp1
    norm_num at hp1
  · exact Or.inl rfl
  · -- 5 | 4p-3, so 4p-3 = 5, p = 2
    have hd : 5 ∣ 4 * p - 3 := ⟨4 * (p / 5) + 1, by rw [hrepr]; omega⟩
    have h5 := prime_dvd_prime_eq Nat.prime_five hp2 hd
    omega
  · -- 5 | 2p-1, so 2p-1 = 5, p = 3
    have hd : 5 ∣ 2 * p - 1 := ⟨2 * (p / 5) + 1, by rw [hrepr]; omega⟩
    have h5 := prime_dvd_prime_eq Nat.prime_five hp1 hd
    omega
  · -- residue 4 is admissible here: it is trapped only at a_3 = 8p-7
    exact Or.inr rfl

/-- Residual `p > 3` satisfies `p % 7 ∈ {1,2,3,5}`. -/
theorem mod_seven (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (hgt : 3 < p) :
    p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 5 := by
  have hrepr : p = 7 * (p / 7) + p % 7 := (Nat.div_add_mod p 7).symm
  have hlt : p % 7 < 7 := Nat.mod_lt _ (by decide)
  interval_cases h : p % 7
  · -- p = 7, but 4*7-3 = 25 is composite
    have hp7 : p = 7 := prime_dvd_prime_eq Nat.prime_seven hp (by
      exact ⟨p / 7, by rw [hrepr]; omega⟩)
    rw [hp7] at hp2
    norm_num at hp2
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · -- 7 | 2p-1, so 2p-1 = 7 and p = 4 is not prime
    have hd : 7 ∣ 2 * p - 1 := ⟨2 * (p / 7) + 1, by rw [hrepr]; omega⟩
    have h7 := prime_dvd_prime_eq Nat.prime_seven hp1 hd
    have : p = 4 := by omega
    rw [this] at hp
    norm_num at hp
  · exact Or.inr (Or.inr (Or.inr rfl))
  · -- 7 | 4p-3, so 4p-3 = 7 gives 4p = 10, impossible
    have hd : 7 ∣ 4 * p - 3 := ⟨4 * (p / 7) + 3, by rw [hrepr]; omega⟩
    have h7 := prime_dvd_prime_eq Nat.prime_seven hp2 hd
    omega

/-- **Level-3 exclusion**: if residual `p ≡ 1 (mod 5)` has `a_3 = 8p-7` composite, then
`minFac a_3 ≥ 11` (it is odd; `3` is excluded by `p ≡ 1 (mod 3)`, `5` by `p ≡ 1 (mod 5)`,
and `7` by `7 ∣ 8p-7 → 7 ∣ p → p = 7 → 4p-3 = 25`). -/
lemma minFac_eight_mul_sub_seven_ge_eleven (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (h5 : p % 5 = 1) (hgt : 3 < p) :
    11 ≤ (8 * p - 7).minFac := by
  have hne2p : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2p)
  have hodd7 : (8 * p - 7) % 2 = 1 := by omega
  have hnot1 : 8 * p - 7 ≠ 1 := by omega
  have hprime := Nat.minFac_prime hnot1
  have hge2 : 2 ≤ (8 * p - 7).minFac := hprime.two_le
  have hne2 : (8 * p - 7).minFac ≠ 2 := minFac_ne_two _ hodd7
  -- `3 ∤ 8p-7`
  have hrepr3 : p = 3 * (p / 3) + 1 := by
    have h3 : p % 3 = 1 := mod_three p hp hp1 hp2 hodd
    have := Nat.div_add_mod p 3
    omega
  have hne3 : (8 * p - 7).minFac ≠ 3 := by
    intro h
    have hd := Nat.minFac_dvd (n := 8 * p - 7)
    rw [h] at hd
    obtain ⟨k, hk⟩ := hd
    omega
  -- `5 ∤ 8p-7`
  have hrepr5 : p = 5 * (p / 5) + 1 := by
    have := Nat.div_add_mod p 5
    omega
  have hne5 : (8 * p - 7).minFac ≠ 5 := by
    intro h
    have hd := Nat.minFac_dvd (n := 8 * p - 7)
    rw [h] at hd
    obtain ⟨k, hk⟩ := hd
    omega
  -- `7 ∤ 8p-7`  (would force `p = 7`, but `4p-3 = 25`)
  have hne7 : (8 * p - 7).minFac ≠ 7 := by
    intro h
    have hd := Nat.minFac_dvd (n := 8 * p - 7)
    rw [h] at hd
    have hsplit : 8 * p - 7 = p + 7 * (p - 1) := by omega
    have h7p : 7 ∣ p := by
      have h2 : 7 ∣ 7 * (p - 1) := ⟨p - 1, by ring⟩
      rw [hsplit] at hd
      have hsub := Nat.dvd_sub hd h2
      have heq : p + 7 * (p - 1) - 7 * (p - 1) = p := by omega
      rwa [heq] at hsub
    have hp7 : p = 7 := by
      rcases hp.eq_one_or_self_of_dvd 7 h7p with h1v | h7v
      · omega
      · exact h7v.symm
    subst hp7
    norm_num at hp2
  by_contra hlt
  have hle : (8 * p - 7).minFac ≤ 10 := by omega
  interval_cases h : (8 * p - 7).minFac
  · exact absurd rfl hne2
  · exact absurd rfl hne3
  · norm_num at hprime
  · exact absurd rfl hne5
  · norm_num at hprime
  · exact absurd rfl hne7
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime

/-- **Proved descent for `p ≡ 1 (mod 5)` with composite `8p-7`**: `step^[4] p < p`. -/
theorem four_steps_drop_of_composite (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (h5 : p % 5 = 1) (hgt : 3 < p) (hc : ¬ (8 * p - 7).Prime) :
    step^[4] p < p := by
  have h3 := three_steps p hp hp1 hp2
  have hmf := minFac_eight_mul_sub_seven_ge_eleven p hp hp1 hp2 h5 hgt
  have hstep : step (8 * p - 7) = (8 * p - 7) / (8 * p - 7).minFac :=
    step_comp (8 * p - 7) (by omega) hc
  have h4 : step^[4] p = (8 * p - 7) / (8 * p - 7).minFac := by
    show step (step (step (step p))) = _
    rw [show step (step (step p)) = 8 * p - 7 from h3, hstep]
  rw [h4]
  have hpos : 0 < (8 * p - 7).minFac := by have := Nat.minFac_prime (by omega : 8*p-7 ≠ 1); omega
  rw [Nat.div_lt_iff_lt_mul hpos]
  calc 8 * p - 7 < 11 * p := by omega
    _ = p * 11 := by ring
    _ ≤ p * (8 * p - 7).minFac := Nat.mul_le_mul_left p hmf



/-- Iterates of `x ≥ 2` stay `≥ 2`. -/
lemma step_ge_two {x : ℕ} (hx : 2 ≤ x) : 2 ≤ step x := by
  by_cases hp : x = 1 ∨ x.Prime
  · rw [step, if_pos hp]; omega
  · rw [step, if_neg hp]
    have hc : ¬ x.Prime := fun h => hp (Or.inr h)
    have hb := comp_bounds x hx hc
    have hmf : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
    omega

lemma iterate_ge_two {x : ℕ} (hx : 2 ≤ x) : ∀ j : ℕ, 2 ≤ (step^[j]) x := by
  intro j
  induction j with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_ge_two ih

/-- Among the residual primes in `[5,19]` only `19` survives (kernel-decided). -/
lemma small_residual : ∀ p : Fin 20, 5 ≤ (p : ℕ) → (p : ℕ).Prime → (2 * (p : ℕ) - 1).Prime →
    (4 * (p : ℕ) - 3).Prime → (p : ℕ) = 19 := by decide

set_option maxHeartbeats 1600000 in
/-- The sieve residues of a residual `p > 3` force `minFac (16p-15) ≥ 11`. -/
theorem minFac_sixteen_mul_sub_fifteen_ge_eleven (p : ℕ) (hp : p.Prime)
    (hp1 : (2 * p - 1).Prime) (hp2 : (4 * p - 3).Prime) (hgt : 3 < p) :
    11 ≤ (16 * p - 15).minFac := by
  have hne2p : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2p)
  have hodd4 : (16 * p - 15) % 2 = 1 := by omega
  have hnot1 : 16 * p - 15 ≠ 1 := by omega
  have hprime := Nat.minFac_prime hnot1
  have hge2 : 2 ≤ (16 * p - 15).minFac := hprime.two_le
  have hne2 : (16 * p - 15).minFac ≠ 2 := minFac_ne_two _ hodd4
  have h3 : p % 3 = 1 := mod_three p hp hp1 hp2 hodd
  have h5 : p % 5 = 1 ∨ p % 5 = 4 := mod_five p hp hp1 hp2 hgt
  have h7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 5 :=
    mod_seven p hp hp1 hp2 hgt
  have hrepr3 : p = 3 * (p / 3) + 1 := by have := Nat.div_add_mod p 3; omega
  have hne3 : (16 * p - 15).minFac ≠ 3 := by
    intro h
    have hd := Nat.minFac_dvd (n := 16 * p - 15)
    rw [h] at hd
    obtain ⟨k, hk⟩ := hd
    omega
  have hrepr5 : p = 5 * (p / 5) + p % 5 := (Nat.div_add_mod p 5).symm
  have hne5 : (16 * p - 15).minFac ≠ 5 := by
    intro h
    have hd := Nat.minFac_dvd (n := 16 * p - 15)
    rw [h] at hd
    obtain ⟨k, hk⟩ := hd
    rcases h5 with h5v | h5v <;> omega
  have hrepr7 : p = 7 * (p / 7) + p % 7 := (Nat.div_add_mod p 7).symm
  have hne7 : (16 * p - 15).minFac ≠ 7 := by
    intro h
    have hd := Nat.minFac_dvd (n := 16 * p - 15)
    rw [h] at hd
    obtain ⟨k, hk⟩ := hd
    rcases h7 with h7v | h7v | h7v | h7v <;> omega
  by_contra hlt
  have hle : (16 * p - 15).minFac ≤ 10 := by omega
  interval_cases h : (16 * p - 15).minFac
  · exact absurd rfl hne2
  · exact absurd rfl hne3
  · norm_num at hprime
  · exact absurd rfl hne5
  · norm_num at hprime
  · exact absurd rfl hne7
  · norm_num at hprime
  · norm_num at hprime
  · norm_num at hprime

set_option maxHeartbeats 1600000 in
/-- **Proved level-4 descent**: on a four-element chain, if `16p-15` is composite with
`minFac ≥ 17` then `step^[5] p ≤ (16p-15)/17 < p`. -/
theorem five_steps_drop_level_four (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (ha3 : (8 * p - 7).Prime)
    (hc : ¬ (16 * p - 15).Prime) (hmf : 17 ≤ (16 * p - 15).minFac) (hgt : 3 < p) :
    step^[5] p < p := by
  have h3 := three_steps p hp hp1 hp2
  have h4 : step^[4] p = 16 * p - 15 := by
    show step (step (step (step p))) = _
    rw [show step (step (step p)) = 8 * p - 7 from h3, step_prime _ ha3]
    have : 2 * (8 * p - 7) - 1 = 16 * p - 15 := by omega
    exact this
  have h5 : step^[5] p = (16 * p - 15) / (16 * p - 15).minFac := by
    show step (step (step (step (step p)))) = _
    rw [show step (step (step (step p))) = 16 * p - 15 from h4,
      step_comp _ (by omega) hc]
  rw [h5]
  have h1 : (16 * p - 15) / (16 * p - 15).minFac ≤ (16 * p - 15) / 17 :=
    Nat.div_le_div_left hmf (by norm_num)
  have h2 : (16 * p - 15) / 17 < p := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 17)]
    omega
  omega

set_option maxHeartbeats 1600000 in
/-- **Proved level-5 descent**: on a five-element chain, if `32p-31` is composite with
`minFac ≥ 37` then `step^[6] p ≤ (32p-31)/37 < p`. -/
theorem six_steps_drop_level_five (p : ℕ) (hp : p.Prime) (hp1 : (2 * p - 1).Prime)
    (hp2 : (4 * p - 3).Prime) (ha3 : (8 * p - 7).Prime) (ha4 : (16 * p - 15).Prime)
    (hc : ¬ (32 * p - 31).Prime) (hmf : 37 ≤ (32 * p - 31).minFac) (hgt : 3 < p) :
    step^[6] p < p := by
  have h3 := three_steps p hp hp1 hp2
  have h4 : step^[4] p = 16 * p - 15 := by
    show step (step (step (step p))) = _
    rw [show step (step (step p)) = 8 * p - 7 from h3, step_prime _ ha3]
    have : 2 * (8 * p - 7) - 1 = 16 * p - 15 := by omega
    exact this
  have h5 : step^[5] p = 32 * p - 31 := by
    show step (step (step (step (step p)))) = _
    rw [show step (step (step (step p))) = 16 * p - 15 from h4, step_prime _ ha4]
    have : 2 * (16 * p - 15) - 1 = 32 * p - 31 := by omega
    exact this
  have h6 : step^[6] p = (32 * p - 31) / (32 * p - 31).minFac := by
    show step (step (step (step (step (step p))))) = _
    rw [show step (step (step (step (step p)))) = 32 * p - 31 from h5,
      step_comp _ (by omega) hc]
  rw [h6]
  have h1 : (32 * p - 31) / (32 * p - 31).minFac ≤ (32 * p - 31) / 37 :=
    Nat.div_le_div_left hmf (by norm_num)
  have h2 : (32 * p - 31) / 37 < p := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 37)]
    omega
  omega

/-- **The reduction**: `H1`, `H2`, `H3` imply the full target. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a087717.main := by
  intro h1 h2 h3 h4 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · by_cases hn2 : n = 2
      · subst hn2
        exact ⟨1, Or.inl (by rw [Function.iterate_one, step_prime 2 Nat.prime_two])⟩
      by_cases hn3 : n = 3
      · subst hn3; exact ⟨0, Or.inl rfl⟩
      have hn5 : 5 ≤ n := by
        have := hp.two_le
        have h4 : n ≠ 4 := by rintro rfl; norm_num at hp
        omega
      by_cases hq1 : (2 * n - 1).Prime
      · by_cases hq2 : (4 * n - 3).Prime
        · -- residual prime
          have hodd : n % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hn2)
          have h5c : n % 5 = 1 ∨ n % 5 = 4 := mod_five n hp hq1 hq2 (by omega)
          by_cases hle : n ≤ 19
          · have hn19 : n = 19 := small_residual ⟨n, by omega⟩ hn5 hp hq1 hq2
            subst hn19; exact ⟨0, Or.inr rfl⟩
          · have hgt : 19 < n := by omega
            have go : ∀ (j : ℕ), (step^[j]) n < n →
                ∃ k : ℕ, (step^[k]) n = 3 ∨ (step^[k]) n = 19 := by
              intro j hj
              have hge : 2 ≤ (step^[j]) n := iterate_ge_two (by omega) j
              exact shift n _ j rfl (ih _ hj (by omega))
            rcases h5c with h51 | h54
            · by_cases ha3 : (8 * n - 7).Prime
              · by_cases ha4 : (16 * n - 15).Prime
                · by_cases ha5 : (32 * n - 31).Prime
                  · obtain ⟨j, hj⟩ := h1 n hp hq1 hq2 h51 ha3 ha4 ha5 hgt
                    exact go j hj
                  · by_cases hmf5 : (32 * n - 31).minFac ≤ 36
                    · obtain ⟨j, hj⟩ := h2 n hp hq1 hq2 h51 ha3 ha4 ha5 hmf5 hgt
                      exact go j hj
                    · exact go 6
                        (six_steps_drop_level_five n hp hq1 hq2 ha3 ha4 ha5 (by omega) (by omega))
                · by_cases hmf : (16 * n - 15).minFac ≤ 16
                  · obtain ⟨j, hj⟩ := h3 n hp hq1 hq2 h51 ha3 ha4 hmf hgt
                    exact go j hj
                  · exact go 5
                      (five_steps_drop_level_four n hp hq1 hq2 ha3 ha4 (by omega) (by omega))
              · exact go 4 (four_steps_drop_of_composite n hp hq1 hq2 h51 (by omega) ha3)
            · by_cases hv : ((8 * n - 7) / 5).Prime
              · obtain ⟨j, hj⟩ := h4 n hp hq1 hq2 h54 hgt hv
                exact go j hj
              · exact go 5 (five_steps_drop_of_composite n hp hq1 hq2 h54 (by omega) hv)
        · -- `4n-3` composite: drop in three steps
          have hy : 2 ≤ 4 * n - 3 := by omega
          have hb := comp_bounds (4 * n - 3) hy hq2
          have hqp := Nat.minFac_prime (by omega : 4 * n - 3 ≠ 1)
          have hq2' := minFac_ne_two (4 * n - 3) (by omega)
          have hq3 : (4 * n - 3).minFac ≠ 3 := by
            intro h
            have hd := Nat.minFac_dvd (4 * n - 3)
            rw [h] at hd
            obtain ⟨c, hc⟩ := hd
            have h3 : 3 ∣ n := ⟨c - n + 1, by omega⟩
            rcases hp.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega
          have hq4 : (4 * n - 3).minFac ≠ 4 := by
            intro h; rw [h] at hqp; norm_num at hqp
          have hq5 : 5 ≤ (4 * n - 3).minFac := by have := hqp.two_le; omega
          have hlt : (4 * n - 3) / (4 * n - 3).minFac < n := by
            have hm := Nat.mul_le_mul_left n hq5
            rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
          have e : step^[3] n = (4 * n - 3) / (4 * n - 3).minFac := by
            show step (step (step n)) = _
            rw [step_prime n hp, step_prime _ hq1,
              show 2 * (2 * n - 1) - 1 = 4 * n - 3 by omega, step_comp _ hy hq2]
          exact shift n _ 3 e (ih _ hlt (by omega))
      · -- `2n-1` composite: drop in two steps
        have hy : 2 ≤ 2 * n - 1 := by omega
        have hb := comp_bounds (2 * n - 1) hy hq1
        have hqp := Nat.minFac_prime (by omega : 2 * n - 1 ≠ 1)
        have hq2' := minFac_ne_two (2 * n - 1) (by omega)
        have hq3 : 3 ≤ (2 * n - 1).minFac := by have := hqp.two_le; omega
        have hlt : (2 * n - 1) / (2 * n - 1).minFac < n := by
          have hm := Nat.mul_le_mul_left n hq3
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        have e : step^[2] n = (2 * n - 1) / (2 * n - 1).minFac := by
          show step (step n) = _
          rw [step_prime n hp, step_comp _ hy hq1]
        exact shift n _ 2 e (ih _ hlt (by omega))
    · -- composite n
      have hb := comp_bounds n (by omega) hp
      have hq := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
      exact shift n (n / n.minFac) 1 (by rw [Function.iterate_one, step_comp n (by omega) hp])
        (ih _ hb.2 (by omega))

end OMA.R_oeis_a087717_R8
