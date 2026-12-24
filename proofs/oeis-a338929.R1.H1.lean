import OMAReductions.R_oeis_a338929_R1

/-!
# Primes p for which (p+1)/2 is prime
Credit: @sashaMSU. We sieve p(p+1) by odd primes only, with the
even truncation of inclusion-exclusion. At most z exceptional p
have (p+1)/2 ≤ z, by injectivity on odd primes. The two distinct
forbidden classes for every odd prime give the square of a Mertens
factor, enough to save a logarithmic power over Chebyshev.

Source: https://github.com/lefttosolve2/open-math-agents/blob/ebe0aa3322911901b30d0ca83c686577aca54f5e/proofs/oeis-a117351.R1.H1.lean
The Euler product, Mertens, Bonferroni, CRT and dyadic band lemmas
below are extracted from that accepted proof. The final counting
argument adapts its uniformPairs_of_bands to a different prime test.
Credit to @mariebks, @thejaytang, @deetilya and @YevhenDiachenko0.
Original: https://github.com/mariebks/open-math-agents/blob/4e785f1738bb5bfd00a4d9f2121dc7de4872d4d8/proofs/oeis-a117351.lean
SPDX-License-Identifier: Apache-2.0
-/

namespace OddPair.EulerBounds

open Finset
open scoped BigOperators

noncomputable section

/-- The reciprocal one-dimensional local density. -/
def oneFactor (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

/-- Number of forbidden residue classes for a pair separated by `h`. -/
def pairNu (h p : ℕ) : ℝ := if p ∣ h then 1 else 2

/-- Reciprocal local density for the prime-pair sieve. -/
def pairFactor (h p : ℕ) : ℝ :=
  (1 - pairNu h p / (p : ℝ))⁻¹

def mertensProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, oneFactor p

def pairProduct (P : Finset ℕ) (h : ℕ) : ℝ := ∏ p ∈ P, pairFactor h p

def oneDensity (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - (p : ℝ)⁻¹)

def pairDensity (P : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ P, (1 - pairNu h p / (p : ℝ))

def divisorCorrection (P : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ P.filter (fun p => p ∣ h), oneFactor p

/-- The slightly smaller unsigned product occurring in direct Bonferroni
tail estimates. -/
def simpleUnsignedProduct (P : Finset ℕ) (h : ℕ) : ℝ :=
  ∏ p ∈ P, (1 + 2 * pairNu h p / (p : ℝ))

/-- Odd sieving primes up to the numerical cutoff `z`. -/
def oddPrimesLE (z : ℕ) : Finset ℕ := (Nat.primesLE z).erase 2

lemma prime_of_mem_oddPrimesLE {z p : ℕ} (hp : p ∈ oddPrimesLE z) : p.Prime := by
  simp only [oddPrimesLE, mem_erase, Nat.mem_primesLE] at hp
  exact hp.2.2

lemma ne_two_of_mem_oddPrimesLE {z p : ℕ} (hp : p ∈ oddPrimesLE z) : p ≠ 2 := by
  simp only [oddPrimesLE, mem_erase] at hp
  exact hp.1

lemma oneFactor_eq (p : ℕ) (hp : 1 < p) :
    oneFactor p = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [oneFactor]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpgt : (1 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]

lemma oneFactor_pos {p : ℕ} (hp : 1 < p) : 0 < oneFactor p := by
  rw [oneFactor_eq p hp]
  exact div_pos (by positivity) (sub_pos.2 (by exact_mod_cast hp))

lemma oneFactor_le_two {p : ℕ} (hp : 1 < p) : oneFactor p ≤ 2 := by
  rw [oneFactor_eq p hp]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  apply (div_le_iff₀ hden).2
  linarith

lemma one_le_oneFactor {p : ℕ} (hp : 1 < p) : 1 ≤ oneFactor p := by
  rw [oneFactor_eq p hp]
  have hden : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 (by exact_mod_cast hp)
  exact (le_div_iff₀ hden).2 (by linarith)

lemma oneDensity_mul_mertensProduct (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    oneDensity P * mertensProduct P = 1 := by
  rw [oneDensity, mertensProduct, ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  rw [oneFactor]
  exact mul_inv_cancel₀ (ne_of_gt <| by
    have hpR : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    have hinv : (p : ℝ)⁻¹ < 1 := by
      rw [inv_eq_one_div]
      exact (div_lt_one (by positivity)).2 hpR
    linarith)

lemma oneDensity_eq_mertensProduct_inv (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) :
    oneDensity P = (mertensProduct P)⁻¹ := by
  have hpos : 0 < mertensProduct P := by
    rw [mertensProduct]
    exact prod_pos fun p hp => oneFactor_pos (hprime p hp).one_lt
  rw [inv_eq_one_div]
  exact (eq_div_iff hpos.ne').2 (oneDensity_mul_mertensProduct P hprime)

lemma oneDensity_le_six_div_log_of_lower (z : ℕ)
    (hlog : 0 < Real.log (z + 1))
    (hlower : Real.log (z + 1) / 6 ≤ mertensProduct (oddPrimesLE z)) :
    oneDensity (oddPrimesLE z) ≤ 6 / Real.log (z + 1) := by
  rw [oneDensity_eq_mertensProduct_inv _
    (fun _ hp => prime_of_mem_oddPrimesLE hp)]
  have hMpos : 0 < mertensProduct (oddPrimesLE z) := by
    exact lt_of_lt_of_le (div_pos hlog (by norm_num)) hlower
  have hinv := (inv_le_inv₀ hMpos (div_pos hlog (by norm_num))).2 hlower
  calc
    (mertensProduct (oddPrimesLE z))⁻¹ ≤
        (Real.log (z + 1) / 6)⁻¹ := hinv
    _ = 6 / Real.log (z + 1) := by field_simp

lemma pairNu_pos (h p : ℕ) : 0 < pairNu h p := by
  simp only [pairNu]
  split_ifs <;> norm_num

lemma pairNu_le_two (h p : ℕ) : pairNu h p ≤ 2 := by
  simp only [pairNu]
  split_ifs <;> norm_num

lemma pairNu_lt {h p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    pairNu h p < p := by
  have hp3 : 3 ≤ p := (hp.two_le.eq_or_lt).resolve_left hp2.symm
  have hnu := pairNu_le_two h p
  exact lt_of_le_of_lt hnu (by exact_mod_cast hp3)

lemma pairFactor_pos {h p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    0 < pairFactor h p := by
  rw [pairFactor]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlt := pairNu_lt (h := h) hp hp2
  have : pairNu h p / (p : ℝ) < 1 := (div_lt_one hp0).2 hlt
  positivity

lemma divisorCorrection_eq_product_ite (P : Finset ℕ) (h : ℕ) :
    divisorCorrection P h =
      ∏ p ∈ P, if p ∣ h then oneFactor p else 1 := by
  rw [divisorCorrection, prod_filter]

lemma simpleUnsignedFactor_le_pairFactor_sq {h p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    1 + 2 * pairNu h p / (p : ℝ) ≤ pairFactor h p ^ 2 := by
  let x : ℝ := pairNu h p / p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx0 : 0 ≤ x := div_nonneg (pairNu_pos h p).le hp0.le
  have hx1 : x < 1 := (div_lt_one hp0).2 (pairNu_lt (h := h) hp hp2)
  have hden : (0 : ℝ) < 1 - x := sub_pos.2 hx1
  rw [pairFactor, mul_div_assoc]
  change 1 + 2 * x ≤ (1 - x)⁻¹ ^ 2
  rw [inv_pow, inv_eq_one_div]
  apply (le_div_iff₀ (sq_pos_of_pos hden)).2
  have hthree : 0 ≤ 3 - 2 * x := by linarith
  have haux : 0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) hthree
  nlinarith [haux]

theorem simpleUnsignedProduct_le_pairProduct_sq (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    simpleUnsignedProduct P h ≤ pairProduct P h ^ 2 := by
  rw [simpleUnsignedProduct, pairProduct, ← prod_pow]
  apply prod_le_prod
  · intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    exact add_nonneg zero_le_one <| div_nonneg
      (mul_nonneg (by norm_num) (pairNu_pos h p).le) hp0.le
  · intro p hp
    exact simpleUnsignedFactor_le_pairFactor_sq (hprime p hp) (hodd p hp)

lemma pairDensity_local_le {h p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) :
    1 - pairNu h p / (p : ℝ) ≤
      (1 - (p : ℝ)⁻¹) ^ 2 * (if p ∣ h then oneFactor p else 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hd : p ∣ h
  · simp only [hd, if_pos, pairNu]
    rw [oneFactor]
    have hbase : 1 - (p : ℝ)⁻¹ ≠ 0 := by
      have : (p : ℝ)⁻¹ < 1 := by
        rw [inv_eq_one_div]
        exact (div_lt_one hp0).2 (by exact_mod_cast hp.one_lt)
      linarith
    field_simp [one_div, hbase]
    exact le_rfl
  · simp only [hd, if_false, pairNu, mul_one]
    rw [div_eq_mul_inv]
    have hnonneg : 0 ≤ ((p : ℝ)⁻¹) ^ 2 := sq_nonneg _
    nlinarith

/-- Direct signed-density form used by Bonferroni: the two-dimensional
density is at most the square of the one-dimensional density, times only
the correction from prime divisors of the shift. -/
theorem pairDensity_le_oneDensity_sq_mul_correction (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    pairDensity P h ≤ oneDensity P ^ 2 * divisorCorrection P h := by
  rw [pairDensity, oneDensity, divisorCorrection_eq_product_ite]
  calc
    (∏ p ∈ P, (1 - pairNu h p / (p : ℝ))) ≤
        ∏ p ∈ P, (1 - (p : ℝ)⁻¹) ^ 2 *
          (if p ∣ h then oneFactor p else 1) := by
      apply prod_le_prod
      · intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
        have hlt := pairNu_lt (h := h) (hprime p hp) (hodd p hp)
        exact (sub_pos.2 ((div_lt_one hp0).2 hlt)).le
      · intro p hp
        exact pairDensity_local_le (hprime p hp) (hodd p hp)
    _ = (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ^ 2 *
        ∏ p ∈ P, if p ∣ h then oneFactor p else 1 := by
      rw [prod_mul_distrib, prod_pow]

theorem oddPrimes_pairDensity_bound (z h : ℕ) :
    pairDensity (oddPrimesLE z) h ≤ oneDensity (oddPrimesLE z) ^ 2 *
      divisorCorrection (oddPrimesLE z) h :=
  pairDensity_le_oneDensity_sq_mul_correction _ _
    (fun _ hp => prime_of_mem_oddPrimesLE hp)
    (fun _ hp => ne_two_of_mem_oddPrimesLE hp)

lemma pairFactor_le_oneFactor_cube {h p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) : pairFactor h p ≤ oneFactor p ^ 3 := by
  let x : ℝ := (p : ℝ)⁻¹
  have hp3 : (3 : ℝ) ≤ p := by
    exact_mod_cast ((hp.two_le.eq_or_lt).resolve_left hp2.symm)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx3 : x ≤ 1 / 3 := by
    dsimp [x]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3
  have hnu : pairNu h p / (p : ℝ) ≤ 2 * x := by
    dsimp [x]
    rw [inv_eq_one_div, ← mul_div_assoc]
    apply (div_le_div_iff₀ hp0 hp0).2
    nlinarith [pairNu_le_two h p]
  have hpair : 0 < 1 - pairNu h p / (p : ℝ) :=
    sub_pos.2 ((div_lt_one hp0).2 (pairNu_lt (h := h) hp hp2))
  have htwo : 0 < 1 - 2 * x := by linarith
  have hbase : 0 < 1 - x := by linarith
  have hcubic : (1 - x) ^ 3 ≤ 1 - 2 * x := by
    have hpoly : 0 ≤ 1 - 3 * x + x ^ 2 := by nlinarith [sq_nonneg x]
    have haux : 0 ≤ x * (1 - 3 * x + x ^ 2) := mul_nonneg hx0.le hpoly
    nlinarith [haux]
  rw [pairFactor, oneFactor]
  change (1 - pairNu h p / (p : ℝ))⁻¹ ≤ (1 - x)⁻¹ ^ 3
  rw [inv_pow]
  exact (inv_le_inv₀ hpair (pow_pos hbase 3)).2
    (hcubic.trans (by linarith))

/-- A polynomial Mertens upper bound controls the unsigned Bonferroni
product: six powers suffice uniformly for every shift. -/
theorem simpleUnsignedProduct_le_mertensProduct_six (P : Finset ℕ) (h : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) :
    simpleUnsignedProduct P h ≤ mertensProduct P ^ 6 := by
  have hprod : pairProduct P h ≤ mertensProduct P ^ 3 := by
    rw [pairProduct, mertensProduct, ← prod_pow]
    apply prod_le_prod
    · intro p hp
      exact (pairFactor_pos (hprime p hp) (hodd p hp)).le
    · intro p hp
      exact pairFactor_le_oneFactor_cube (hprime p hp) (hodd p hp)
  have hpair0 : 0 ≤ pairProduct P h := by
    rw [pairProduct]
    exact prod_nonneg fun p hp => (pairFactor_pos (hprime p hp) (hodd p hp)).le
  calc
    simpleUnsignedProduct P h ≤ pairProduct P h ^ 2 :=
      simpleUnsignedProduct_le_pairProduct_sq P h hprime hodd
    _ ≤ (mertensProduct P ^ 3) ^ 2 := pow_le_pow_left₀ hpair0 hprod 2
    _ = mertensProduct P ^ 6 := by ring

end

end OddPair.EulerBounds

namespace OddPair.Mertens

open scoped BigOperators

/-- The completely multiplicative real power, bundled for the Euler-product API. -/
noncomputable def natRpowHom (a : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ a
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow] <;> positivity

@[simp] lemma natRpowHom_apply (a : ℝ) (n : ℕ) :
    natRpowHom a n = (n : ℝ) ^ a := rfl

lemma natRpowHom_summable {a : ℝ} (ha : a < -1) :
    Summable (natRpowHom a) := by
  change Summable (fun n : ℕ => (n : ℝ) ^ a)
  exact Real.summable_nat_rpow.mpr ha

lemma finite_euler_eq_smooth_tsum {a : ℝ} (ha : a < -1) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ a)⁻¹ =
      ∑' m : N.smoothNumbers, (m : ℝ) ^ a := by
  simpa only [natRpowHom_apply] using
    EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers
      (natRpowHom_summable ha) N

/-- Every term up to `z` retains at least an `e⁻¹` fraction of its harmonic
term when the exponent is moved to `-1 - 1/log(z+1)`. -/
lemma exp_inv_mul_inv_le_rpow (z n : ℕ) (hz : 1 ≤ z)
    (hn : 1 ≤ n) (hnz : n ≤ z) :
    (Real.exp 1)⁻¹ * (n : ℝ)⁻¹ ≤
      (n : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by exact_mod_cast Nat.lt_add_one_iff.mpr hz
  have hlog : 0 < Real.log (z + 1 : ℕ) := Real.log_pos hz1
  have hcast : (n : ℝ) ≤ (z + 1 : ℕ) := by
    exact_mod_cast hnz.trans (Nat.le_add_right z 1)
  have hpow : (n : ℝ) ^ (Real.log (z + 1 : ℕ))⁻¹ ≤ Real.exp 1 := by
    calc
      (n : ℝ) ^ (Real.log (z + 1 : ℕ))⁻¹ ≤
          (z + 1 : ℕ) ^ (Real.log (z + 1 : ℕ))⁻¹ :=
        Real.rpow_le_rpow hnpos.le hcast (inv_nonneg.mpr hlog.le)
      _ = Real.exp 1 := Real.rpow_inv_log (by positivity) (ne_of_gt hz1)
  have hinv : (Real.exp 1)⁻¹ ≤
      ((n : ℝ) ^ (Real.log (z + 1 : ℕ))⁻¹)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos 1) (Real.rpow_pos_of_pos hnpos _)).2 hpow
  calc
    (Real.exp 1)⁻¹ * (n : ℝ)⁻¹ ≤
        ((n : ℝ) ^ (Real.log (z + 1 : ℕ))⁻¹)⁻¹ * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr hnpos.le)
    _ = (n : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)) := by
      rw [← Real.rpow_neg hnpos.le]
      calc
        (n : ℝ) ^ (-(Real.log (z + 1 : ℕ))⁻¹) * (n : ℝ)⁻¹ =
            (n : ℝ) ^ (-(Real.log (z + 1 : ℕ))⁻¹) *
              (n : ℝ) ^ (-1 : ℝ) := by
              congr 1
              exact (Real.rpow_neg_one (n : ℝ)).symm
        _ = (n : ℝ) ^ (-(Real.log (z + 1 : ℕ))⁻¹ + (-1 : ℝ)) :=
              (Real.rpow_add hnpos _ _).symm
        _ = (n : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)) := by
          congr 1
          simp only [Nat.cast_add, Nat.cast_one]
          ring

/-- A finite Euler product just to the right of the pole already dominates a
fixed fraction of the harmonic sum.  This is the smooth-number core of the
elementary Mertens lower bound. -/
lemma exp_inv_mul_harmonic_le_euler (z : ℕ) (hz : 1 ≤ z) :
    (Real.exp 1)⁻¹ * (harmonic z : ℝ) ≤
      ∏ p ∈ (z + 1).primesBelow,
        (1 - (p : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)))⁻¹ := by
  let a : ℝ := -(1 + (Real.log (z + 1))⁻¹)
  have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by exact_mod_cast Nat.lt_add_one_iff.mpr hz
  have hlog : 0 < Real.log (z + 1 : ℕ) := Real.log_pos hz1
  have ha : a < -1 := by
    dsimp [a]
    have : 0 < (Real.log (z + 1 : ℕ))⁻¹ := inv_pos.mpr hlog
    simp only [Nat.cast_add, Nat.cast_one] at this ⊢
    linarith only [this]
  let I := ↥(Finset.Icc 1 z)
  let e : I ↪ (z + 1).smoothNumbers :=
    { toFun := fun n =>
        ⟨n, Nat.mem_smoothNumbers_of_lt
          (Finset.mem_Icc.mp n.property).1
          (Nat.lt_succ_of_le (Finset.mem_Icc.mp n.property).2)⟩
      inj' := fun x y h => by
        apply Subtype.ext
        exact congrArg (fun q : (z + 1).smoothNumbers => (q : ℕ)) h }
  have hsumm : Summable (fun m : (z + 1).smoothNumbers => (m : ℝ) ^ a) := by
    change Summable (fun m : (z + 1).smoothNumbers =>
      natRpowHom a (m : ℕ))
    exact (natRpowHom_summable ha).subtype (fun n => n ∈ (z + 1).smoothNumbers)
  calc
    (Real.exp 1)⁻¹ * (harmonic z : ℝ) =
        ∑ n : I, (Real.exp 1)⁻¹ * (n : ℝ)⁻¹ := by
      simp [I, harmonic_eq_sum_Icc, Finset.mul_sum]
      exact (Finset.sum_attach (Finset.Icc 1 z)
        (fun i => (Real.exp 1)⁻¹ * (i : ℝ)⁻¹)).symm
    _ ≤ ∑ n : I, (n : ℝ) ^ a := by
      apply Finset.sum_le_sum
      intro n _
      exact exp_inv_mul_inv_le_rpow z n hz
        (Finset.mem_Icc.mp n.property).1 (Finset.mem_Icc.mp n.property).2
    _ = ∑ m ∈ Finset.univ.map e, (m : ℝ) ^ a := by
      symm
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro x _
      rfl
    _ ≤ ∑' m : (z + 1).smoothNumbers, (m : ℝ) ^ a := by
      apply Summable.sum_le_tsum (Finset.univ.map e)
      · intro m _
        positivity
      · exact hsumm
    _ = ∏ p ∈ (z + 1).primesBelow, (1 - (p : ℝ) ^ a)⁻¹ := by
      rw [← finite_euler_eq_smooth_tsum ha]
    _ = ∏ p ∈ (z + 1).primesBelow,
        (1 - (p : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)))⁻¹ := by rfl

lemma shiftedFactor_le_oneFactor {p : ℕ} (hp : p.Prime) {a : ℝ}
    (ha : a ≤ -1) :
    (1 - (p : ℝ) ^ a)⁻¹ ≤ EulerBounds.oneFactor p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp1
  have hpow : (p : ℝ) ^ a ≤ (p : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le ha
  have hinv : (p : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one₀ hp0]
    exact hp1
  have hden1 : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hinv
  have hdena : 0 < 1 - (p : ℝ) ^ a := lt_of_lt_of_le hden1 (sub_le_sub_left hpow 1)
  rw [EulerBounds.oneFactor]
  exact (inv_le_inv₀ hdena hden1).2 (sub_le_sub_left hpow 1)

/-- The ordinary finite Mertens product dominates an explicit constant times
`log(z+1)`. -/
theorem exp_inv_mul_harmonic_le_mertens_all (z : ℕ) (hz : 1 ≤ z) :
    (Real.exp 1)⁻¹ * (harmonic z : ℝ) ≤
      EulerBounds.mertensProduct (Nat.primesLE z) := by
  calc
    (Real.exp 1)⁻¹ * (harmonic z : ℝ) ≤
        ∏ p ∈ (z + 1).primesBelow,
          (1 - (p : ℝ) ^ (-(1 + (Real.log (z + 1))⁻¹)))⁻¹ :=
      exp_inv_mul_harmonic_le_euler z hz
    _ ≤ ∏ p ∈ (z + 1).primesBelow, EulerBounds.oneFactor p := by
      apply Finset.prod_le_prod
      · intro p hp
        have hprime := Nat.prime_of_mem_primesBelow hp
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
        have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by
          exact_mod_cast Nat.lt_add_one_iff.mpr hz
        have ha : -(1 + (Real.log (z + 1 : ℕ))⁻¹) ≤ (-1 : ℝ) := by
          have : 0 < (Real.log (z + 1 : ℕ))⁻¹ := inv_pos.mpr (Real.log_pos hz1)
          linarith
        have hpow : (p : ℝ) ^ (-(1 + (Real.log (z + 1 : ℕ))⁻¹)) ≤
            (p : ℝ)⁻¹ := by
          have hr : (p : ℝ) ^ (-(1 + (Real.log (z + 1 : ℕ))⁻¹)) ≤
              (p : ℝ) ^ (-1 : ℝ) := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              Real.rpow_le_rpow_of_exponent_le hp1.le ha
          exact hr.trans_eq (Real.rpow_neg_one (p : ℝ))
        have hinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (lt_trans zero_lt_one hp1)).2 hp1
        simpa only [Nat.cast_add, Nat.cast_one] using
          (inv_pos.mpr (sub_pos.mpr (hpow.trans_lt hinv))).le
      · intro p hp
        apply shiftedFactor_le_oneFactor (Nat.prime_of_mem_primesBelow hp)
        have hz1 : (1 : ℝ) < (z + 1 : ℕ) := by
          exact_mod_cast Nat.lt_add_one_iff.mpr hz
        have : 0 < (Real.log (z + 1 : ℕ))⁻¹ := inv_pos.mpr (Real.log_pos hz1)
        simp only [Nat.cast_add, Nat.cast_one] at this ⊢
        linarith
    _ = EulerBounds.mertensProduct (Nat.primesLE z) := by
      simp [EulerBounds.mertensProduct, Nat.primesBelow, Nat.primesLE]

lemma mertens_all_eq_two_mul_odd (z : ℕ) (hz : 2 ≤ z) :
    EulerBounds.mertensProduct (Nat.primesLE z) =
      2 * EulerBounds.mertensProduct (EulerBounds.oddPrimesLE z) := by
  have htwo : 2 ∈ Nat.primesLE z := Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩
  rw [EulerBounds.mertensProduct, EulerBounds.oddPrimesLE]
  symm
  calc
    2 * ∏ p ∈ (Nat.primesLE z).erase 2, EulerBounds.oneFactor p =
        EulerBounds.oneFactor 2 *
          ∏ p ∈ (Nat.primesLE z).erase 2, EulerBounds.oneFactor p := by
      norm_num [EulerBounds.oneFactor]
    _ = ∏ p ∈ Nat.primesLE z, EulerBounds.oneFactor p :=
      Finset.mul_prod_erase (Nat.primesLE z) EulerBounds.oneFactor htwo

/-- Explicit lower Mertens bound for the odd-prime product.  The constant `6`
is deliberately generous, keeping the proof elementary. -/
theorem log_div_six_le_mertens_odd (z : ℕ) (hz : 2 ≤ z) :
    Real.log (z + 1) / 6 ≤
      EulerBounds.mertensProduct (EulerBounds.oddPrimesLE z) := by
  have hz1 : (1 : ℝ) ≤ (z + 1 : ℕ) := by
    exact_mod_cast (show 1 ≤ z + 1 by omega)
  have hlog0 : 0 ≤ Real.log (z + 1 : ℕ) := Real.log_nonneg hz1
  have hthird : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    simpa only [one_div] using
      (inv_le_inv₀ (show (0 : ℝ) < 3 by norm_num) (Real.exp_pos 1)).2
        Real.exp_one_lt_three.le
  have hharm : Real.log (z + 1 : ℕ) ≤ (harmonic z : ℝ) :=
    log_add_one_le_harmonic z
  have hcore : Real.log (z + 1 : ℕ) / 3 ≤
      (Real.exp 1)⁻¹ * (harmonic z : ℝ) := by
    calc
      Real.log (z + 1 : ℕ) / 3 = (1 / 3 : ℝ) * Real.log (z + 1 : ℕ) := by ring
      _ ≤ (Real.exp 1)⁻¹ * (harmonic z : ℝ) :=
        mul_le_mul hthird hharm hlog0 (inv_nonneg.mpr (Real.exp_pos 1).le)
  have hall := exp_inv_mul_harmonic_le_mertens_all z (le_trans (by omega) hz)
  rw [mertens_all_eq_two_mul_odd z hz] at hall
  have : Real.log (z + 1 : ℕ) / 3 ≤
      2 * EulerBounds.mertensProduct (EulerBounds.oddPrimesLE z) := hcore.trans hall
  simp only [Nat.cast_add, Nat.cast_one] at this ⊢
  linarith

/-- Quantitative integral-test bound for the real `p`-series, in the exponent
convention convenient for Euler products. -/
lemma tsum_nat_rpow_le (a : ℝ) (ha : a < -1) :
    (∑' n : ℕ, (n : ℝ) ^ a) ≤ 1 + (-1) / (a + 1) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ a) :=
    Real.summable_nat_rpow.mpr ha
  have hanti : AntitoneOn (fun x : ℝ => x ^ a) (Set.Ici 1) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : a ≤ 0)).mono
      (by intro x hx; exact lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx))
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ a) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt ha zero_lt_one
  have hnonneg : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ x ^ a := by
    intro x hx
    exact Real.rpow_nonneg (le_trans zero_le_one hx.le) a
  have htail : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ a) ≤ (-1) / (a + 1) := by
    calc
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ a) ≤
          ∫ x in Set.Ioi (1 : ℝ), x ^ a := by
        simpa [Nat.cast_add, Nat.add_assoc] using
          AntitoneOn.tsum_comp_add_le_integral
            (f := fun x : ℝ => x ^ a) 1
            (by simpa using hanti) (by simpa using hint) (by simpa using hnonneg)
      _ = (-1) / (a + 1) := by
        rw [integral_Ioi_rpow_of_lt ha zero_lt_one]
        norm_num
  rw [← hsum.sum_add_tsum_nat_add 2]
  have hhead : ∑ i ∈ Finset.range 2, (i : ℝ) ^ a = 1 := by
    norm_num [Finset.sum_range_succ, Real.zero_rpow (by linarith : a ≠ 0)]
  rw [hhead]
  simpa only [Nat.cast_add, Nat.cast_ofNat, add_comm] using add_le_add_left htail 1

/-- The shifted finite Euler product is bounded by the elementary integral
estimate for the zeta series. -/
lemma shiftedEuler_le_one_add_log (z : ℕ) (hz : 2 ≤ z) :
    (∏ p ∈ Nat.primesLE z,
      (1 - (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)))⁻¹) ≤
        1 + Real.log z := by
  let a : ℝ := -(1 + (Real.log z)⁻¹)
  have hzreal : (1 : ℝ) < z := by exact_mod_cast hz
  have hlog : 0 < Real.log z := Real.log_pos hzreal
  have ha : a < -1 := by
    dsimp [a]
    have : 0 < (Real.log (z : ℝ))⁻¹ := inv_pos.mpr hlog
    linarith
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ a) :=
    Real.summable_nat_rpow.mpr ha
  calc
    (∏ p ∈ Nat.primesLE z,
      (1 - (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)))⁻¹) =
        ∑' m : (z + 1).smoothNumbers, (m : ℝ) ^ a := by
      rw [← finite_euler_eq_smooth_tsum ha]
      simp [a, Nat.primesBelow, Nat.primesLE]
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ a := by
      exact hsum.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ a)
        ((z + 1).smoothNumbers) (fun _ => by positivity)
    _ ≤ 1 + (-1) / (a + 1) := tsum_nat_rpow_le a ha
    _ = 1 + Real.log z := by
      dsimp [a]
      rw [show -(1 + (Real.log (z : ℝ))⁻¹) + 1 =
        -(Real.log (z : ℝ))⁻¹ by ring]
      field_simp [hlog.ne']

/-- A robust local comparison.  The hypotheses are tailored to `x = 1/p`
and `y = p^(-1-1/log z)` for primes `p ≥ 5`. -/
lemma localFactor_le_shifted_pow_six {x y : ℝ}
    (_hx0 : 0 ≤ x) (hxy : x ≤ 3 * y) (hy0 : 0 ≤ y) (hy5 : y ≤ 1 / 5) :
    (1 - x)⁻¹ ≤ ((1 - y)⁻¹) ^ 6 := by
  have hx1 : x < 1 := by linarith
  have hy1 : y < 1 := by linarith
  have hq1 : 0 ≤ 3 - 15 * y := by linarith
  have hq2 : 0 ≤ y ^ 2 * (20 - 15 * y) :=
    mul_nonneg (sq_nonneg y) (by linarith)
  have hq3 : 0 ≤ y ^ 4 * (6 - y) :=
    mul_nonneg (by positivity) (by linarith)
  have hpoly : (1 - y) ^ 6 ≤ 1 - 3 * y := by
    rw [← sub_nonneg]
    have hid : 1 - 3 * y - (1 - y) ^ 6 =
        y * ((3 - 15 * y) + y ^ 2 * (20 - 15 * y) + y ^ 4 * (6 - y)) := by ring
    rw [hid]
    exact mul_nonneg hy0 (add_nonneg (add_nonneg hq1 hq2) hq3)
  have hden : (1 - y) ^ 6 ≤ 1 - x :=
    hpoly.trans (sub_le_sub_left hxy 1)
  rw [inv_pow]
  exact (inv_le_inv₀ (sub_pos.mpr hx1) (pow_pos (sub_pos.mpr hy1) 6)).2 hden

lemma oneFactor_le_shifted_pow_six (z p : ℕ) (hz : 3 ≤ z)
    (hp : p ∈ EulerBounds.oddPrimesLE z) (hp3 : p ≠ 3) :
    EulerBounds.oneFactor p ≤
      ((1 - (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)))⁻¹) ^ 6 := by
  have hprime := EulerBounds.prime_of_mem_oddPrimesLE hp
  have hp2 := EulerBounds.ne_two_of_mem_oddPrimesLE hp
  have hptwo : 2 ≤ p := hprime.two_le
  have hpz : p ≤ z := by
    simp only [EulerBounds.oddPrimesLE, Finset.mem_erase, Nat.mem_primesLE] at hp
    exact hp.2.1
  have hp4 : p ≠ 4 := by
    intro h
    subst p
    norm_num at hprime
  have hp5 : 5 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_le
  have hz1 : (1 : ℝ) < z := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 3) hz)
  have hlog : 0 < Real.log z := Real.log_pos hz1
  let d : ℝ := (Real.log z)⁻¹
  let x : ℝ := (p : ℝ)⁻¹
  let y : ℝ := (p : ℝ) ^ (-(1 + d))
  have hd0 : 0 ≤ d := (inv_pos.mpr hlog).le
  have hpd : (p : ℝ) ^ d < 3 := by
    calc
      (p : ℝ) ^ d ≤ (z : ℝ) ^ d :=
        Real.rpow_le_rpow hp0.le (by exact_mod_cast hpz) hd0
      _ = Real.exp 1 := by
        dsimp [d]
        exact Real.rpow_inv_log (by positivity) (ne_of_gt hz1)
      _ < 3 := Real.exp_one_lt_three
  have hpinv : (1 / 3 : ℝ) < ((p : ℝ) ^ d)⁻¹ := by
    simpa only [one_div] using
      (inv_lt_inv₀ (show (0 : ℝ) < 3 by norm_num)
        (Real.rpow_pos_of_pos hp0 d)).2 hpd
  have hy_eq : y = x * (p : ℝ) ^ (-d) := by
    dsimp [x, y]
    rw [show -(1 + d) = (-1 : ℝ) + (-d) by ring, Real.rpow_add hp0,
      Real.rpow_neg_one]
  have hxy : x ≤ 3 * y := by
    have hi : (1 / 3 : ℝ) ≤ (p : ℝ) ^ (-d) := by
      rw [Real.rpow_neg hp0.le]
      exact hpinv.le
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hm := mul_le_mul_of_nonneg_left hi hx0
    rw [hy_eq]
    nlinarith
  have ha : -(1 + d) ≤ (-1 : ℝ) := by
    dsimp [d]
    linarith [inv_pos.mpr hlog]
  have hypinv : (p : ℝ)⁻¹ ≤ (1 / 5 : ℝ) := by
    simpa only [one_div] using
      (inv_le_inv₀ hp0 (show (0 : ℝ) < 5 by norm_num)).2 (by exact_mod_cast hp5)
  have hy5 : y ≤ 1 / 5 := by
    dsimp [y]
    exact (Real.rpow_le_rpow_of_exponent_le hp1 ha).trans_eq
      (Real.rpow_neg_one (p : ℝ)) |>.trans hypinv
  rw [EulerBounds.oneFactor]
  exact localFactor_le_shifted_pow_six
    (by positivity) hxy (by positivity) hy5

/-- Polynomial upper Mertens estimate.  The isolated factor at `p = 3`
accounts for the harmless leading constant `2`. -/
theorem mertens_odd_le_two_mul_log_pow_six (z : ℕ) (hz : 3 ≤ z) :
    EulerBounds.mertensProduct (EulerBounds.oddPrimesLE z) ≤
      2 * (1 + Real.log z) ^ 6 := by
  let F : ℕ → ℝ := fun p =>
    (1 - (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)))⁻¹
  have hthree : 3 ∈ EulerBounds.oddPrimesLE z := by
    exact Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primesLE.mpr ⟨hz, by norm_num⟩⟩
  have hlocal : ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3,
      EulerBounds.oneFactor p ≤
        (∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, F p) ^ 6 := by
    calc
      ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, EulerBounds.oneFactor p ≤
          ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, (F p) ^ 6 := by
        apply Finset.prod_le_prod
        · intro p hp
          exact (EulerBounds.oneFactor_pos
            (EulerBounds.prime_of_mem_oddPrimesLE (Finset.mem_of_mem_erase hp)).one_lt).le
        · intro p hp
          exact oneFactor_le_shifted_pow_six z p hz
            (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      _ = (∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, F p) ^ 6 := by
        rw [Finset.prod_pow]
  have hsubset : (EulerBounds.oddPrimesLE z).erase 3 ⊆ Nat.primesLE z := by
    intro p hp
    have hp' := Finset.mem_of_mem_erase hp
    exact (Finset.mem_erase.mp hp').2
  have hFone : ∀ p ∈ Nat.primesLE z, 1 ≤ F p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hz1 : (1 : ℝ) < z := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 < 3) hz)
    have hlog : 0 < Real.log z := Real.log_pos hz1
    have ha : -(1 + (Real.log z)⁻¹) ≤ (-1 : ℝ) := by
      linarith [inv_pos.mpr hlog]
    have hpow : (p : ℝ) ^ (-(1 + (Real.log z)⁻¹)) ≤ (p : ℝ)⁻¹ := by
      have hr := Real.rpow_le_rpow_of_exponent_le hp1.le ha
      exact hr.trans_eq (Real.rpow_neg_one (p : ℝ))
    have hinv : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (lt_trans zero_lt_one hp1)).2 hp1
    dsimp [F]
    exact (one_le_inv₀ (sub_pos.mpr (hpow.trans_lt hinv))).2
      (by have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ p) (-(1 + (Real.log z)⁻¹)); linarith)
  have hFprod : ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, F p ≤
      ∏ p ∈ Nat.primesLE z, F p :=
    Finset.prod_le_prod_of_subset_of_one_le hsubset
      (fun p hp => (zero_le_one.trans (hFone p (hsubset hp))))
      (fun p hp _ => hFone p hp)
  have hshift : ∏ p ∈ Nat.primesLE z, F p ≤ 1 + Real.log z := by
    exact shiftedEuler_le_one_add_log z (le_trans (by omega) hz)
  have hlognonneg : 0 ≤ 1 + Real.log z := by
    have : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
    linarith
  have hFprod0 : 0 ≤ ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3, F p := by
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (hFone p (hsubset hp))
  have hrest : ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3,
      EulerBounds.oneFactor p ≤ (1 + Real.log z) ^ 6 :=
    hlocal.trans (pow_le_pow_left₀ hFprod0 (hFprod.trans hshift) 6)
  rw [EulerBounds.mertensProduct]
  rw [← Finset.mul_prod_erase (EulerBounds.oddPrimesLE z) EulerBounds.oneFactor hthree]
  have hfactor : EulerBounds.oneFactor 3 ≤ 2 := EulerBounds.oneFactor_le_two (by norm_num)
  have hrest0 : 0 ≤ ∏ p ∈ (EulerBounds.oddPrimesLE z).erase 3,
      EulerBounds.oneFactor p := by
    apply Finset.prod_nonneg
    intro p hp
    exact (EulerBounds.oneFactor_pos
      (EulerBounds.prime_of_mem_oddPrimesLE (Finset.mem_of_mem_erase hp)).one_lt).le
  exact mul_le_mul hfactor hrest hrest0 (by positivity)

end OddPair.Mertens
/-! Even truncations of inclusion–exclusion, for a finite weighted
sample in which each observation carries a set of marked conditions. -/

namespace OddPair.TruncatedSieve

open Finset

def term (m n : ℕ) : ℤ := ∑ j ∈ range (m+1), (-1:ℤ)^j * n.choose j

private theorem zero_term (m : ℕ) : term m 0 = 1 := by
  unfold term
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < j)]
    simp
  · simp

theorem term_even (k n : ℕ) : (if n=0 then (1:ℤ) else 0) ≤ term (2*k) n := by
  cases n with
  | zero => simp [zero_term]
  | succ n =>
    unfold term
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [pow_mul]

variable {α β : Type*} [DecidableEq β]

noncomputable def moment (sample : Finset α) (all : Finset β) (marks : α → Finset β)
    (weight : α → ℝ) (j : ℕ) :=
  ∑ subset ∈ all.powersetCard j, ∑ x ∈ sample, if subset ⊆ marks x then weight x else 0

theorem moment_eq (sample : Finset α) (all : Finset β) (marks : α → Finset β)
    (weight : α → ℝ) (sub : ∀ x∈sample, marks x ⊆ all) (j : ℕ) :
    moment sample all marks weight j = ∑ x ∈ sample, weight x * ((marks x).card.choose j) := by
  classical
  unfold moment
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have hfilter : (all.powersetCard j).filter (fun s => s ⊆ marks x) =
      (marks x).powersetCard j := by
    ext s
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨_,hsize⟩,hs⟩
      exact ⟨hs,hsize⟩
    · rintro ⟨hs,hsize⟩
      exact ⟨⟨hs.trans (sub x hx),hsize⟩,hs⟩
  rw [← sum_filter,hfilter]
  simp [card_powersetCard,mul_comm]

private theorem alternating_moments (sample : Finset α) (all : Finset β)
    (marks : α → Finset β) (weight : α → ℝ) (sub : ∀ x∈sample, marks x ⊆ all) (m : ℕ) :
    (∑ j ∈ range (m+1), (-1:ℝ)^j*moment sample all marks weight j) =
      ∑ x ∈ sample, weight x*(term m (marks x).card : ℤ) := by
  simp_rw [moment_eq sample all marks weight sub,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  unfold term
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem upper (sample : Finset α) (all : Finset β) (marks : α → Finset β)
    (weight : α → ℝ) (hw : ∀ x∈sample, 0≤weight x) (sub : ∀ x∈sample, marks x ⊆ all)
    (k : ℕ) :
    (∑ x ∈ sample, if marks x=∅ then weight x else 0) ≤
      ∑ j ∈ range (2*k+1), (-1:ℝ)^j*moment sample all marks weight j := by
  rw [alternating_moments _ _ _ _ sub]
  refine sum_le_sum fun x hx => ?_
  by_cases h : marks x=∅
  · simp [h,zero_term]
  · have hn : (marks x).card ≠ 0 := by simpa using h
    have hz := term_even k (marks x).card
    rw [if_neg hn] at hz
    have hz' : (0:ℝ) ≤ ((term (2*k) (marks x).card:ℤ):ℝ) := by exact_mod_cast hz
    simpa [h] using mul_nonneg (hw x hx) hz'

end OddPair.TruncatedSieve

/-! An exponential bound for truncating the formal inclusion–exclusion
product. It uses the product at twice the absolute weights and avoids
factorial estimates. -/

namespace OddPair.TruncatedSieve

open Finset

theorem truncated_product_bound {α : Type*} [DecidableEq α] (P : Finset α)
    (d : α → ℝ) (hd : ∀ p, 0 ≤ d p) (k : ℕ) :
    (∑ s ∈ P.powerset, if s.card ≤ k then ∏ p ∈ s, -(d p) else 0) ≤
      (P.prod (fun p => (1:ℝ) - d p)) + (1/(2:ℝ)^k) * P.prod (fun p => (1:ℝ)+2*d p) := by
  have hsum : (∑ s ∈ P.powerset, ∏ p ∈ s, -(d p)) = P.prod (fun p => (1:ℝ) - d p) := by
    simpa [sub_eq_add_neg] using (prod_one_add (f:=fun p => -d p) P).symm
  have hsum' : (∑ s ∈ P.powerset, ∏ p ∈ s, ((2 : ℝ)*d p)) = P.prod (fun p => (1:ℝ)+2*d p) :=
    (prod_one_add P).symm
  rw [← hsum,← hsum',mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  have hprod : 0 ≤ ∏ p ∈ s, d p := prod_nonneg (fun p _ => hd p)
  simp only [prod_mul_distrib,prod_const]
  by_cases h : s.card ≤ k
  · rw [if_pos h]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (by positivity) hprod))
  · rw [if_neg h]
    have hmag : |∏ p ∈ s, -(d p)| = ∏ p ∈ s, d p := by
      simp [Finset.abs_prod,abs_of_nonneg (hd _)]
    have hneg := neg_abs_le (∏ p ∈ s, -(d p))
    rw [hmag] at hneg
    have hk : (2:ℝ)^k ≤ 2^s.card := pow_le_pow_right₀ (by norm_num) (by omega)
    have hratio : (1:ℝ) ≤ 1/(2:ℝ)^k * (2:ℝ)^s.card := by
      rw [one_div,← div_eq_inv_mul]
      exact (one_le_div (by positivity)).mpr hk
    linarith [mul_le_mul_of_nonneg_right hratio hprod,
      mul_assoc (1/(2:ℝ)^k) ((2:ℝ)^s.card) (∏ p ∈ s, d p)]

end OddPair.TruncatedSieve

namespace OddPair.TruncatedSieve

open Finset

private theorem stratify {β : Type*} [DecidableEq β] (P : Finset β) (k : ℕ)
    (f : Finset β → ℝ) :
    (∑ j ∈ range (k+1), ∑ s ∈ P.powersetCard j, f s) =
    ∑ s ∈ P.powerset, if s.card ≤ k then f s else 0 := by
  classical
  have eqf (j : ℕ) : P.powersetCard j=P.powerset.filter (fun s => s.card=j) := by
    ext s
    simp [mem_powersetCard]
  simp_rw [eqf,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : s.card ≤ k
  · simp [h,mem_range]
  · simp [h,mem_range]

/-- The observed count on each subset is approximated with error at most
two to the number of local conditions. The loss after truncation is uniform
in the local densities, the ambient sample, and its location. -/
theorem sift_with_two_residues {α β : Type*} [DecidableEq β]
    (sample : Finset α) (P : Finset β) (mark : α → Finset β)
    (sub : ∀ x ∈ sample, mark x ⊆ P) (d : β → ℝ) (hd : ∀ p, 0 ≤ d p)
    (X : ℝ) (hX : 0 ≤ X) (k : ℕ)
    (approx : ∀ s ∈ P.powerset,
      |(∑ x ∈ sample, if s ⊆ mark x then (1:ℝ) else 0) -
        X*(∏ p ∈ s, d p)| ≤ 2^s.card) :
    (∑ x ∈ sample, if mark x=∅ then (1:ℝ) else 0) ≤
      X*((P.prod fun p => (1:ℝ)-d p) + 1/(2:ℝ)^(2*k)*∏ p ∈ P, (1+2*d p)) +
      (2*k+1:ℕ)*((2:ℝ)*(P.card+1))^(2*k) := by
  classical
  let L := 2*k
  let obs := fun s : Finset β => ∑ x ∈ sample, if s ⊆ mark x then (1:ℝ) else 0
  let W := fun s : Finset β => ∏ p ∈ s, -d p
  let base : ℝ := 2*(P.card+1)
  have base1 : 1 ≤ base := by dsimp [base]; linarith [Nat.cast_nonneg (α:=ℝ) P.card]
  have hlocal {j : ℕ} (s : Finset β) (hs : s ∈ P.powersetCard j) :
      (-1:ℝ)^j*obs s ≤ X*W s + 2^j := by
    have ht := mem_powersetCard.mp hs
    have h := approx s (mem_powerset.mpr ht.1)
    change |obs s-X*(∏ p ∈ s, d p)| ≤ _ at h
    rw [ht.2] at h
    have habs : |(-1:ℝ)^j * (obs s-X*(∏ p ∈ s, d p))| ≤ 2^j := by simpa using h
    have hu := (le_abs_self _).trans habs
    have hW : W s=(-1:ℝ)^j*(∏ p ∈ s, d p) := by
      dsimp [W]
      simp only [← neg_one_mul (d _),prod_mul_distrib,prod_const,ht.2]
    rw [hW]
    linarith
  have hlevel {j : ℕ} (hj : j ≤ L) :
      (-1:ℝ)^j*moment sample P mark (fun _ => 1) j ≤
        X*(∑ s ∈ P.powersetCard j, W s) + base^L := by
    unfold moment
    rw [mul_sum]
    calc
      _ ≤ ∑ s ∈ P.powersetCard j, (X*W s + 2^j) := sum_le_sum (fun s hs => hlocal s hs)
      _ = X*(∑ s ∈ P.powersetCard j, W s) + ((P.card.choose j:ℕ):ℝ)*2^j := by
        simp [sum_add_distrib,mul_sum,card_powersetCard]
      _ ≤ _ := by
        apply add_le_add_right
        have hc : ((P.card.choose j:ℕ):ℝ) ≤ (P.card:ℝ)^j := by exact_mod_cast Nat.choose_le_pow P.card j
        calc
          _ ≤ (P.card:ℝ)^j*2^j := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = ((P.card:ℝ)*2)^j := (mul_pow ..).symm
          _ ≤ base^j := by gcongr; dsimp [base]; linarith
          _ ≤ base^L := pow_le_pow_right₀ base1 hj
  have hmain := upper sample P mark (fun _ => 1) (fun _ _ => zero_le_one) sub k
  have he := sum_le_sum (s:=range (L+1)) (fun j hj => hlevel (Nat.le_of_lt_succ (mem_range.mp hj)))
  have hsum := (hmain.trans he)
  rw [sum_add_distrib,← mul_sum,stratify, sum_const,card_range,nsmul_eq_mul] at hsum
  exact hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left (truncated_product_bound P d hd L) hX) _)

end OddPair.TruncatedSieve

/-! The exact local densities of n(n+h), including primes dividing h. -/

namespace OddPair.Residues

open Finset

def isRoot (h : ℕ) {R : Type*} [Ring R] (x : R) := x*(x+h)=0

noncomputable def rootCount (m h : ℕ) := Nat.card {x : ZMod m // isRoot h x}

def localCount (h p : ℕ) : ℕ := if p ∣ h then 1 else 2

theorem mul_rootCount {a b : ℕ} (hcop : a.Coprime b) (h : ℕ) :
    rootCount (a*b) h = rootCount a h * rootCount b h := by
  let e := ZMod.chineseRemainder hcop
  have equiv (x : ZMod (a*b)) :
      isRoot h x ↔ isRoot h (e x).1 ∧ isRoot h (e x).2 := by
    change x*(x+h)=0 ↔ _
    rw [← e.injective.eq_iff, map_zero, map_mul, map_add, map_natCast]
    exact Prod.ext_iff
  let f := e.toEquiv.subtypeEquiv (p:=isRoot h)
    (q:=fun x => isRoot h x.1 ∧ isRoot h x.2) equiv
  change Nat.card _ = Nat.card _ * Nat.card _
  rw [← Nat.card_prod]
  exact Nat.card_congr (f.trans Equiv.subtypeProdEquivProd)

theorem prime_rootCount {p : ℕ} (hp : p.Prime) (h : ℕ) :
    rootCount p h = localCount h p := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  classical
  have e : {x : ZMod p // isRoot h x} ≃ {x : ZMod p // x=0 ∨ x= -(h:ZMod p)} :=
    Equiv.subtypeEquivRight fun x => by simp [isRoot,mul_eq_zero,eq_neg_iff_add_eq_zero]
  rw [rootCount,Nat.card_congr e,Nat.card_eq_fintype_card,localCount]
  split_ifs with hd
  · have hz := (ZMod.natCast_eq_zero_iff h p).mpr hd
    simp [hz]
  · apply Fintype.card_subtype_eq_or_eq_of_ne
    simpa [ZMod.natCast_eq_zero_iff,eq_comm] using hd

theorem one_rootCount (h : ℕ) : rootCount 1 h=1 := by
  let : Unique {x:ZMod 1 // isRoot h x} :=
    { default := ⟨0,by simp [isRoot]⟩, uniq := fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

theorem prod_rootCount (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (h : ℕ) :
    rootCount (∏ p ∈ S, p) h = ∏ p ∈ S, localCount h p := by
  induction S using Finset.induction_on with
  | empty => simp [one_rootCount]
  | @insert p S hp ih =>
    have hprime := hs p (mem_insert_self ..)
    have hrest : ∀ q ∈ S, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hprime (hrest q hq)).mpr (fun e => hp (e ▸ hq))
    simp only [prod_insert hp,mul_rootCount hcop,prime_rootCount hprime,ih hrest]

end OddPair.Residues

namespace OddPair.Residues

open Finset

def tally (m h X : ℕ) : ℕ := ((range X).filter fun x => m ∣ x*(x+h)).card

theorem full_period {m : ℕ} (hm : 0 < m) (h : ℕ) : tally m h m = rootCount m h := by
  let : NeZero m := ⟨hm.ne'⟩
  let f : ↥((range m).filter fun x => m ∣ x*(x+h)) ≃ {x:ZMod m // isRoot h x} :=
    { toFun := fun x => ⟨(x.val:ZMod m), by
        have hd := (ZMod.natCast_eq_zero_iff _ m).mpr (mem_filter.mp x.property).2
        simpa [isRoot] using hd⟩
      invFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
        (ZMod.natCast_eq_zero_iff _ m).mp (by simpa [isRoot] using x.property)⟩⟩
      left_inv := fun x => Subtype.ext (ZMod.val_natCast_of_lt
        (mem_range.mp (mem_filter.mp x.property).1))
      right_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.val) }
  exact (Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm.trans (Nat.card_congr f)

theorem tally_mono (m h : ℕ) : Monotone (tally m h) := by
  intro a b hab
  apply card_le_card
  exact filter_subset_filter _ (range_mono hab)

theorem tally_sum (m h X : ℕ) :
    tally m h X = ∑ x ∈ range X, if m ∣ x*(x+h) then 1 else 0 := by
  simp [tally]

theorem tally_multiple (m h q : ℕ) : tally m h (q*m) = q*tally m h m := by
  induction q with
  | zero => simp [tally]
  | succ q ih =>
    have hper (x : ℕ) : m ∣ (q*m+x)*(q*m+x+h) ↔ m ∣ x*(x+h) := by
      rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
      simp [Nat.cast_mul,Nat.cast_add]
    rw [Nat.succ_mul,tally_sum,sum_range_add,← tally_sum]
    simp_rw [hper]
    rw [← tally_sum,ih,Nat.succ_mul]

/-- Every complete period has the exact root count. The two endpoints
of the period containing X bound both the count and its linear model. -/
theorem tally_error {m : ℕ} (hm : 0 < m) (h X : ℕ) :
    |(tally m h X:ℝ) - (X:ℝ)*(rootCount m h:ℝ)/m| ≤ rootCount m h := by
  let q := X/m
  have hlo : q*m ≤ X := Nat.div_mul_le_self .. 
  have hhi : X ≤ (q+1)*m := by
    have := Nat.mod_lt X hm
    have := Nat.mod_add_div X m
    dsimp [q]
    rw [Nat.add_mul,one_mul,mul_comm (X/m) m]
    omega
  have hL := tally_mono m h hlo
  have hU := tally_mono m h hhi
  rw [tally_multiple,full_period hm] at hL hU
  have a : (q:ℝ)*rootCount m h ≤ tally m h X := by exact_mod_cast hL
  have b : (tally m h X:ℝ) ≤ ((q:ℝ)+1)*rootCount m h := by exact_mod_cast hU
  have c : (q:ℝ)*(m:ℝ) ≤ X := by exact_mod_cast hlo
  have d : (X:ℝ) ≤ ((q:ℝ)+1)*m := by exact_mod_cast hhi
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have bp : (0:ℝ) ≤ rootCount m h := by positivity
  have lo : (q:ℝ)*rootCount m h ≤ (X:ℝ)*rootCount m h/m := by
    rw [le_div_iff₀ mp]
    nlinarith [mul_le_mul_of_nonneg_right c bp]
  have hi : (X:ℝ)*rootCount m h/m ≤ ((q:ℝ)+1)*rootCount m h := by
    rw [div_le_iff₀ mp]
    nlinarith [mul_le_mul_of_nonneg_right d bp]
  rw [abs_le]
  constructor <;> linarith

end OddPair.Residues

namespace OddPair.Sieve

open Finset Residues

def oddPrimes (z : ℕ) := (Nat.primesLE z).erase 2

def pairMarks (P : Finset ℕ) (h x : ℕ) := P.filter fun p => p ∣ x*(x+h)

noncomputable def pairDensity (h p : ℕ) : ℝ := (localCount h p:ℝ)/p

theorem prod_dvd_iff_each (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) (n : ℕ) :
    (∏ p ∈ s, p) ∣ n ↔ ∀ p ∈ s, p ∣ n := by
  constructor
  · intro hd p h
    exact (dvd_prod_of_mem _ h).trans hd
  · intro h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hn ih =>
      have hrest : ∀ q ∈ s, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
      have hprime := hp p (mem_insert_self ..)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact (Nat.coprime_primes hprime (hrest q hq)).mpr (fun eq => hn (eq ▸ hq))
      rw [prod_insert hn]
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self ..))
        (ih hrest (fun q hq => h q (mem_insert_of_mem hq)))

private theorem marks_iff {s P : Finset ℕ} (hs : s ⊆ P) (hp : ∀ p ∈ P, p.Prime) (h x : ℕ) :
    s ⊆ pairMarks P h x ↔ (∏ p ∈ s, p) ∣ x*(x+h) := by
  rw [prod_dvd_iff_each s (fun p h => hp p (hs h))]
  constructor
  · exact fun h p hp => (mem_filter.mp (h hp)).2
  · exact fun h p hp => mem_filter.mpr ⟨hs hp,h p hp⟩

theorem subset_approx {s P : Finset ℕ} (hs : s ⊆ P) (hp : ∀ p ∈ P, p.Prime)
    (X h : ℕ) :
    |(∑ x ∈ range X, if s ⊆ pairMarks P h x then (1:ℝ) else 0) -
      (X:ℝ)*(∏ p ∈ s, pairDensity h p)| ≤ 2^s.card := by
  let m := ∏ p ∈ s, p
  have hps : ∀ p ∈ s, p.Prime := fun p h => hp p (hs h)
  have hm : 0 < m := Finset.prod_pos (fun p h => (hps p h).pos)
  have he := tally_error hm h X
  have hf := prod_rootCount s hps h
  change rootCount m h=_ at hf
  have hproduct : (∏ p ∈ s, pairDensity h p)=(rootCount m h:ℝ)/m := by
    rw [hf]
    simp [pairDensity,m,prod_div_distrib]
  have hcap : rootCount m h ≤ 2^s.card := by
    rw [hf,← prod_const (s:=s) (b:=(2:ℕ))]
    exact prod_le_prod' (fun p _ => by simp [localCount]; split <;> omega)
  rw [hproduct,mul_div_assoc']
  simp only [marks_iff hs hp]
  rw [sum_boole]
  exact he.trans (by exact_mod_cast hcap)

end OddPair.Sieve

/-! Dyadic bands for the elementary two-prime sieve. All powers in the
band endpoints and the truncation remainder have integer exponents. -/

namespace OddPair.Bands

open Filter

def endpoint (t : ℕ) := 2^(t^8)
def level (t : ℕ) := 2^(t^6)

theorem endpoint_mono : Monotone endpoint := fun _ _ h =>
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h _)

theorem exists_band (T X : ℕ) (h : endpoint T ≤ X) :
    ∃ t ≥ T, endpoint t ≤ X ∧ X < endpoint (t+1) := by
  have ex : ∃ t : ℕ, X < endpoint (t+1) := by
    refine ⟨X, (Nat.lt_pow_self (a:=2) (n:=X) (by decide)).trans_le ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    have := Nat.le_self_pow (a:=X+1) (n:=8) (by decide)
    omega
  let n := Nat.find ex
  have hu : X < endpoint (n+1) := Nat.find_spec ex
  have hn : T ≤ n := by
    by_contra! ht
    exact (not_lt_of_ge ((endpoint_mono ht).trans h)) hu
  refine ⟨n,hn,?_,hu⟩
  by_cases hz : n=0
  · rw [hz]
    exact (endpoint_mono (Nat.zero_le T)).trans h
  · have hpred : n-1 < Nat.find ex := by change n-1 < n; omega
    simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)] using le_of_not_gt (Nat.find_min ex hpred)

theorem log_le_band {t X : ℕ} (ht : 1 ≤ t) (hl : endpoint t ≤ X)
    (hu : X < endpoint (t+1)) : Real.log (X:ℝ) ≤ 256*(t:ℝ)^8 := by
  have xp : 0 < X := (Nat.pow_pos (by decide : 0 < 2) : 0 < endpoint t).trans_le hl
  have hh := Real.log_le_log (by exact_mod_cast xp : 0 < (X:ℝ))
    (by exact_mod_cast hu.le : (X:ℝ) ≤ (endpoint (t+1):ℝ))
  simp only [endpoint,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
  have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have powle : ((t:ℝ)+1)^8 ≤ (2*(t:ℝ))^8 := by gcongr; linarith
  calc
    _ ≤ ((t:ℝ)+1)^8*Real.log 2 := hh
    _ ≤ ((t:ℝ)+1)^8*1 := mul_le_mul_of_nonneg_left htwo (by positivity)
    _ ≤ _ := by nlinarith [powle]

theorem remainder_bound {t X p : ℕ} (ht : 8 ≤ t) (hx : endpoint t ≤ X)
    (hp : p ≤ level t+1) :
    (2*t+1)*(2*(p+1))^(2*t)*2^t ≤ X := by
  have hb : 2*(p+1) ≤ 2^(t^6+3) := by
    rw [pow_add]
    change p ≤ 2^(t^6)+1 at hp
    have hpos := Nat.pow_pos (n:=t^6) (by decide : 0<2)
    omega
  have he : (2*t+1)+(t^6+3)*(2*t)+t ≤ t^8 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    ring_nf
    omega
  calc
    _ ≤ 2^(2*t+1)*(2^(t^6+3))^(2*t)*2^t := by
      gcongr
      exact (Nat.lt_pow_self (by decide : 1<2)).le
    _ = 2^((2*t+1)+(t^6+3)*(2*t)+t) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ endpoint t := Nat.pow_le_pow_right (by decide) he
    _ ≤ X := hx

theorem small_prime_bound {t X : ℕ} (ht : 8 ≤ t) (hx : endpoint t ≤ X) :
    level t * 2^t ≤ X := by
  have he : t^6+t ≤ t^8 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    ring_nf
    omega
  change 2^(t^6)*2^t ≤ X
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hx

end OddPair.Bands

namespace OddPair.MertensBandBounds

open Finset Filter
open scoped Topology BigOperators
open OddPair.EulerBounds

noncomputable section

def bandZ (t : ℕ) : ℕ := 2 ^ (t ^ 6)

theorem eventual_lower_of_log_mertens
    (hlower : ∀ z : ℕ, 2 ≤ z →
      Real.log (z + 1) / 6 ≤ mertensProduct (oddPrimesLE z)) :
    ∀ᶠ t : ℕ in atTop,
      oneDensity (oddPrimesLE (bandZ t)) ≤ 9 / (t : ℝ) ^ 6 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hz : 2 ≤ bandZ t := by
    rw [bandZ]
    exact Nat.one_lt_pow (by
      have : 0 < t ^ 6 := pow_pos (by omega) 6
      omega) (by norm_num)
  have hzpos : (0 : ℝ) < bandZ t := by positivity
  have hlogpos : 0 < Real.log ((bandZ t : ℝ) + 1) :=
    Real.log_pos (by linarith [hzpos])
  have hlogmono : Real.log (bandZ t : ℝ) ≤
      Real.log ((bandZ t : ℝ) + 1) := by
    apply Real.log_le_log hzpos
    linarith
  have hlogeq : Real.log (bandZ t : ℝ) =
      (t : ℝ) ^ 6 * Real.log 2 := by
    simp [bandZ, Real.log_pow]
  have hl2 : (2 / 3 : ℝ) < Real.log 2 :=
    (by norm_num : (2 / 3 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hnatural := oneDensity_le_six_div_log_of_lower (bandZ t)
    hlogpos (hlower _ hz)
  calc
    oneDensity (oddPrimesLE (bandZ t)) ≤
        6 / Real.log ((bandZ t : ℝ) + 1) := hnatural
    _ ≤ 6 / ((t : ℝ) ^ 6 * Real.log 2) := by
      apply div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (pow_pos htR 6) (Real.log_pos (by norm_num)))
      linarith [hlogmono, hlogeq]
    _ ≤ 9 / (t : ℝ) ^ 6 := by
      have ht6 : 0 < (t : ℝ) ^ 6 := pow_pos htR 6
      have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      field_simp
      nlinarith

theorem eventual_upper_of_poly_mertens
    (hupper : ∀ z : ℕ, 3 ≤ z →
      mertensProduct (oddPrimesLE z) ≤ 2 * (1 + Real.log z) ^ 6) :
    (∀ᶠ t : ℕ in atTop,
      mertensProduct (oddPrimesLE (bandZ t)) ^ 6 ≤ (2 : ℝ) ^ t) := by
  have hexpO := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 216
    (show (1 : ℝ) < 2 by norm_num)
  have hexpBound := hexpO.bound (show (0 : ℝ) < 1 / 128 ^ 6 by positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hexpBound] with t ht hsmall
    have ht0 : (0 : ℝ) < t := by positivity
    have hsmall' : (t : ℝ) ^ 216 ≤ (1 / 128 ^ 6) * (2 : ℝ) ^ t := by
      simpa [Real.norm_eq_abs, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)] using hsmall
    have hz : 3 ≤ bandZ t := by
      rw [bandZ]
      have he : 2 ≤ t ^ 6 := ht.trans
        (Nat.le_self_pow (a := t) (n := 6) (by norm_num))
      have : 2 ^ 2 ≤ 2 ^ (t ^ 6) := Nat.pow_le_pow_right (by norm_num) he
      omega
    have hu := hupper (bandZ t) hz
    have hlogz : Real.log (bandZ t : ℝ) =
        (t : ℝ) ^ 6 * Real.log 2 := by simp [bandZ, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hM0 : 0 ≤ mertensProduct (oddPrimesLE (bandZ t)) := by
      rw [mertensProduct]
      exact prod_nonneg fun p hp =>
        (oneFactor_pos (prime_of_mem_oddPrimesLE hp).one_lt).le
    have hM : mertensProduct (oddPrimesLE (bandZ t)) ≤
        2 * (2 * (t : ℝ) ^ 6) ^ 6 := by
      calc
        mertensProduct (oddPrimesLE (bandZ t)) ≤
            2 * (1 + Real.log (bandZ t)) ^ 6 := hu
        _ ≤ 2 * (2 * (t : ℝ) ^ 6) ^ 6 := by
          gcongr
          rw [hlogz]
          have ht6 : (1 : ℝ) ≤ t ^ 6 := by
            exact_mod_cast (Nat.one_le_pow 6 t (by omega))
          nlinarith [mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ t ^ 6)]
    calc
      mertensProduct (oddPrimesLE (bandZ t)) ^ 6 ≤
          (2 * (2 * (t : ℝ) ^ 6) ^ 6) ^ 6 := pow_le_pow_left₀ hM0 hM 6
      _ = 128 ^ 6 * (t : ℝ) ^ 216 := by ring
      _ ≤ (2 : ℝ) ^ t := by
        nlinarith [show (0 : ℝ) < 128 ^ 6 by positivity]

end

end OddPair.MertensBandBounds

namespace OddPair.Sieve

open Finset Filter Bands

theorem local_nu (h p : ℕ) : (Residues.localCount h p:ℝ)=EulerBounds.pairNu h p := by
  unfold Residues.localCount EulerBounds.pairNu
  split <;> norm_num

theorem population_bound (z : ℕ) : (oddPrimes z).card ≤ z+1 := by
  calc
    _ ≤ (range (z+1)).card := by
      apply card_le_card
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).1)
    _ = _ := card_range _

theorem eventually_dyadic_errors (eps : ℝ) (he : 0 < eps) :
    ∀ᶠ t : ℕ in atTop,
      (2/(t:ℝ)^9 + 4/(2:ℝ)^t) * (256*(t:ℝ)^8) ≤ eps := by
  have h₁ : Tendsto (fun t:ℕ => 1/(t:ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h₂ := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1:ℝ)<2)
  have h₃ := (h₁.const_mul 512).add (h₂.const_mul 1024)
  have hsmall := h₃.eventually_lt_const (by simpa using he)
  filter_upwards [hsmall,eventually_ge_atTop (1:ℕ)] with t h ht
  have hp : (t:ℝ) ≠ 0 := by exact_mod_cast (show t≠0 by omega)
  have eq : (2/(t:ℝ)^9 + 4/(2:ℝ)^t) * (256*(t:ℝ)^8) =
      512*(1/(t:ℝ))+1024*((t:ℝ)^8/2^t) := by field_simp; ring
  rw [eq]
  exact h.le

end OddPair.Sieve

namespace OddPair.Sieve
open Finset Filter Bands

def selected (X : ℕ) :=
  (range (X+1)).filter (fun p => p.Prime ∧ ((p+1)/2).Prime)

def survivors (X z : ℕ) :=
  (range (X+1)).filter (fun p => pairMarks (oddPrimes z) 1 p = ∅)

/-- A prime p counted here has to be odd, so p+1 has no prime divisor
other than 2 and (p+1)/2. -/
lemma factorization {p X : ℕ} (h : p ∈ selected X) :
    p + 1 = 2 * ((p+1)/2) := by
  obtain ⟨_, hp, hq⟩ := mem_filter.mp h
  have := hq.two_le
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  omega

/-- Count the exceptions by their *smaller* prime. This keeps the
exceptional term at z even though p may be almost twice as large. -/
lemma count_split (X z : ℕ) :
    (selected X).card ≤ z + (survivors X z).card := by
  let A := selected X
  let small (p : ℕ) := (p+1)/2 ≤ z
  have he : (A.filter small).card ≤ (Icc 1 z).card := by
    apply card_le_card_of_injOn (fun p : ℕ => (p+1)/2)
    · intro p hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp ha).2.2.pos,hb⟩
    · intro p hp q hq heq
      have ep := factorization (mem_filter.mp hp).1
      have eq := factorization (mem_filter.mp hq).1
      dsimp at heq
      omega
  have hs : A.filter (fun p => ¬small p) ⊆ survivors X z := by
    intro p hp
    obtain ⟨ha,hl⟩ := mem_filter.mp hp
    obtain ⟨hX, hpr, hq⟩ := mem_filter.mp ha
    have hfac := factorization ha
    unfold small at hl
    refine mem_filter.mpr ⟨hX, eq_empty_iff_forall_notMem.mpr ?_⟩
    intro r hr
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    obtain ⟨hz,hr⟩ := Nat.mem_primesLE.mp hr
    rcases hr.dvd_mul.mp hd with hd|hd
    · have := (Nat.prime_dvd_prime_iff_eq hr hpr).mp hd
      omega
    rw [hfac] at hd
    rcases hr.dvd_mul.mp hd with hd|hd
    · exact hne ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd)
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
      omega
  rw [Nat.card_Icc] at he
  change A.card ≤ _
  rw [← card_filter_add_card_filter_not small]
  exact Nat.add_le_add (by omega) (card_le_card hs)

lemma sieve_estimate (X z k : ℕ) :
    ((survivors X z).card:ℝ) ≤
      (X+1:ℕ)*((∏ p ∈ oddPrimes z, (1-pairDensity 1 p)) +
        1/(2:ℝ)^(2*k)*(∏ p ∈ oddPrimes z, (1+2*pairDensity 1 p))) +
      (2*k+1:ℕ)*((2:ℝ)*((oddPrimes z).card+1))^(2*k) := by
  let P := oddPrimes z
  have primeP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).2
  have hu := TruncatedSieve.sift_with_two_residues (range (X+1)) P (pairMarks P 1)
    (fun x _ => filter_subset ..) (pairDensity 1) (fun p => by unfold pairDensity; positivity)
    (X+1:ℕ) (by positivity) k (fun s hs => subset_approx (mem_powerset.mp hs) primeP (X+1) 1)
  rw [sum_boole] at hu
  exact hu

open MertensBandBounds in
lemma bounds :
    ∀ᶠ t : ℕ in atTop,
      ((oddPrimes (level t)).prod (fun p => (1:ℝ)-pairDensity 1 p)) ≤ 1/(t:ℝ)^9 ∧
      ((oddPrimes (level t)).prod (fun p => (1:ℝ)+2*pairDensity 1 p)) ≤ 2^t := by
  filter_upwards [eventually_ge_atTop 81,
    eventual_lower_of_log_mertens Mertens.log_div_six_le_mertens_odd,
    eventual_upper_of_poly_mertens Mertens.mertens_odd_le_two_mul_log_pow_six]
    with t ht hd hu
  let P := EulerBounds.oddPrimesLE (bandZ t)
  have hc : EulerBounds.divisorCorrection P 1 = 1 := by
    rw [EulerBounds.divisorCorrection_eq_product_ite]
    apply prod_eq_one
    intro p hp
    exact if_neg (EulerBounds.prime_of_mem_oddPrimesLE hp).not_dvd_one
  have hp := EulerBounds.oddPrimes_pairDensity_bound (bandZ t) 1
  rw [hc, mul_one] at hp
  have hn : 0 ≤ EulerBounds.oneDensity P := by
    rw [EulerBounds.oneDensity_eq_mertensProduct_inv _
      (fun _ hx => EulerBounds.prime_of_mem_oddPrimesLE hx)]
    exact inv_nonneg.mpr (prod_nonneg fun p hx =>
      (EulerBounds.oneFactor_pos (EulerBounds.prime_of_mem_oddPrimesLE hx).one_lt).le)
  have h : EulerBounds.pairDensity P 1 ≤ 1/(t:ℝ)^9 := by
    refine hp.trans ((pow_le_pow_left₀ hn hd 2).trans ?_)
    have htR : (81:ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : (0:ℝ) < t := by positivity
    have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 81) htR 3
    field_simp
    linarith
  have ha := (EulerBounds.simpleUnsignedProduct_le_mertensProduct_six P 1
      (fun _ hx => EulerBounds.prime_of_mem_oddPrimesLE hx)
      (fun _ hx => EulerBounds.ne_two_of_mem_oddPrimesLE hx)).trans hu
  simpa only [EulerBounds.pairDensity,EulerBounds.simpleUnsignedProduct,P,
    pairDensity,local_nu,mul_div_assoc,EulerBounds.oddPrimesLE,bandZ,oddPrimes,level] using And.intro h ha

end OddPair.Sieve

namespace OddPair.Sieve
open Finset Filter Bands

/-- After multiplying by log X, the upper density is still zero. -/
theorem negligibility (eps : ℝ) (he : 0 < eps) :
    ∀ᶠ X : ℕ in atTop, ((selected X).card:ℝ) * Real.log X ≤ eps * X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (bounds.and (eventually_dyadic_errors eps he))
  filter_upwards [eventually_ge_atTop (endpoint (max T 8))] with X hX
  obtain ⟨t,ht,hlo,hhi⟩ := exists_band _ _ hX
  have ht8 : 8 ≤ t := by omega
  have htt := hT t (by omega)
  obtain ⟨hsign,habs⟩ := htt.1
  let z := level t
  let p := (oddPrimes z).card
  let err : ℝ := (2*t+1:ℕ)*((2:ℝ)*(p+1))^(2*t)
  have h2 : (0:ℝ) < 2^t := by positivity
  have hz : (z:ℝ) ≤ (X:ℝ)/2^t := by
    rw [le_div_iff₀ h2]
    exact_mod_cast small_prime_bound ht8 hlo
  have herr : err ≤ (X:ℝ)/2^t := by
    rw [le_div_iff₀ h2]
    dsimp [err]
    exact_mod_cast remainder_bound ht8 hlo (population_bound z)
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hx1 : 2 ≤ X := by
    have hb := endpoint_mono (show 1 ≤ t by omega)
    change 2 ≤ endpoint t at hb
    exact hb.trans hlo
  have hx2 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hre : (1/(2:ℝ)^(2*t)) * (2:ℝ)^t = 1/(2:ℝ)^t := by
    rw [show 2*t=t+t by omega,pow_add]; field_simp
  have hprod := mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 1/(2:ℝ)^(2*t))
  rw [hre] at hprod
  have hsift := sieve_estimate X z t
  have hpair : ((selected X).card:ℝ) ≤ z + ((survivors X z).card:ℝ) := by
    exact_mod_cast count_split X z
  have htot : ((selected X).card:ℝ) ≤ (X:ℝ)*(2/(t:ℝ)^9+4/(2:ℝ)^t) := by
    have ha := add_le_add hsign hprod
    have hu := mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ (X+1:ℕ))
    have hc : (X+1:ℕ) ≤ 2*(X:ℝ) := by push_cast; linarith
    have hv := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(t:ℝ)^9+1/(2:ℝ)^t)
    change _ ≤ (X+1:ℕ)*_ + err at hsift
    calc
      _ ≤ (z:ℝ) + ((survivors X z).card:ℝ) := hpair
      _ ≤ ((X:ℝ)/2^t) + (((X+1:ℕ):ℝ)*_ + err) := add_le_add hz hsift
      _ ≤ ((X:ℝ)/2^t) + (2*(X:ℝ)*(1/(t:ℝ)^9+1/(2:ℝ)^t) + ((X:ℝ)/2^t)) :=
        add_le_add_right (add_le_add (hu.trans hv) herr) _
      _ = _ := by ring
  have hp := Real.log_pos (by exact_mod_cast (show 1 < X by omega) : (1:ℝ)<X)
  have hlog := log_le_band (by omega : 1 ≤ t) hlo hhi
  have ha := (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2/(t:ℝ)^9+4/(2:ℝ)^t)).trans htt.2
  nlinarith only [mul_le_mul_of_nonneg_right htot hp.le,
    mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ X)]

lemma denominator :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)/10 ≤
      (((range (n+1)).filter Nat.Prime).card : ℝ) * Real.log n := by
  have h := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (max 10 N)] with n hn
  have hl : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by simp)
  have he : Real.log ((n:ℝ)+1) ≤ ((n:ℝ)+1) / 2 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1),
      div_eq_mul_inv, mul_comm] using hN (n+1) (by omega)
  have hp := Real.log_pos (by exact_mod_cast (show 1<n by omega) : (1:ℝ)<n)
  have hc := (div_le_iff₀ hp).mp (Chebyshev.pi_ge n)
  simp only [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range] at hc
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
  nlinarith only [hc,he,hn',mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) n)]

theorem density : Tendsto (fun n : ℕ =>
    ((selected n).card : ℝ) / (((range (n+1)).filter Nat.Prime).card : ℝ))
    atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [negligibility (ε/20) (by positivity), denominator, eventually_ge_atTop 2]
    with n hs hd hn
  have hl := Real.log_pos (by exact_mod_cast (show 1<n by omega) : (1:ℝ)<n)
  have hp : (0:ℝ) < n := by positivity
  have hc : (0:ℝ) < (((range (n+1)).filter Nat.Prime).card : ℝ) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hd) hl.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hc]
  apply lt_of_mul_lt_mul_right _ hl.le
  nlinarith only [hs,mul_le_mul_of_nonneg_left hd hε.le,mul_pos hε hp]

end OddPair.Sieve

theorem OMA.solution : OMA.R_oeis_a338929_R1.H1 := by
  exact OddPair.Sieve.density
