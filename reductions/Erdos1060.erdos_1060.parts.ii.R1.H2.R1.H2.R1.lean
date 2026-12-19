import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1
import Mathlib

-- Reduction target: https://lefttosolve.com/p/Erdos1060.erdos_1060.parts.ii.R1.H2.R1.H2

-- Credit: @TheBeems
/-!
# Prime-square rigidity in unitary fibers

The merged parent by @andrewleber reduces the polylogarithmic bound to
exceptional unitary fibers. Within a unitary fiber, a prime's exponent is
fixed by the target whenever that prime occurs. We show that the support of
the prime powers of exponent two is determined by the other prime powers.

After canceling the common factors of two putative equal prime-square
products, every remaining prime divides a cyclotomic factor from the other
product, so it is 3 or is 1 modulo 3. The largest remaining prime would need
two distinct sources for its square. Two smaller roots of the cyclotomic
polynomial would sum to one less than that prime, in conflict with their
residues modulo 3. The remaining support therefore determines the solution.
For odd targets all exponents of every solution are even, so only the
support of the fourth and higher powers needs to be recorded.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

private def cyclo (p : ℕ) : ℕ := p ^ 2 + p + 1

private def squareBlock (p : ℕ) : ℕ := p ^ 2 * cyclo p

private theorem sigma_square {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = cyclo p := by
  rw [sigma_one_apply_prime_pow hp]
  simp [cyclo, Finset.sum_range_succ, add_assoc, add_left_comm, add_comm]

private theorem cyclo_cast {p q : ℕ} (h : p ∣ cyclo q) :
    (q : ZMod p) ^ 2 + (q : ZMod p) + 1 = 0 := by
  simpa [cyclo] using (ZMod.natCast_eq_zero_iff (cyclo q) p).mpr h

private theorem cyclo_prime_residue {p q : ℕ} (hp : p.Prime) (h : p ∣ cyclo q) :
    p = 3 ∨ p % 3 = 1 := by
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  right
  letI : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := q
  have hx : x ^ 2 + x + 1 = 0 := cyclo_cast h
  have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hx
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz] at hx3
    simp at hx3
  have hx1 : x ≠ 1 := by
    intro hone
    have hzero : (↑(3 : ℕ) : ZMod p) = 0 := calc
      _ = x ^ 2 + x + 1 := by rw [hone]; ring
      _ = _ := hx
    have hdiv := (ZMod.natCast_eq_zero_iff 3 p).mp hzero
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv)
  have hord : orderOf x = 3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx3)).resolve_left
      (fun he => hx1 (orderOf_eq_one_iff.mp he))
  have hd := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  have hp2 := hp.two_le
  omega

private theorem cyclo_unique_small_root {p q r : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1)
    (hq : q < p) (hr : r < p) (hq2 : 2 ≤ q) (hr2 : 2 ≤ r)
    (hq3 : q = 3 ∨ q % 3 = 1) (hr3 : r = 3 ∨ r % 3 = 1)
    (hqD : p ∣ cyclo q) (hrD : p ∣ cyclo r) : q = r := by
  by_contra hne
  letI : Fact p.Prime := ⟨hp⟩
  have hcast : (q : ZMod p) ≠ (r : ZMod p) := by
    intro he
    apply hne
    simpa [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hr] using
      (ZMod.natCast_eq_natCast_iff' q r p).mp he
  have hsum : (↑(q + r + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hcast)
    linear_combination (cyclo_cast hqD) - (cyclo_cast hrD)
  obtain ⟨d, hd⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hsum
  have hd1 : d = 1 := by
    have hd0 : d ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hd
      omega
    by_contra h
    have hlarge := Nat.mul_le_mul_left p (show 2 ≤ d by omega)
    rw [← hd] at hlarge
    omega
  rw [hd1, mul_one] at hd
  rcases hq3 with rfl | hq3 <;> rcases hr3 with rfl | hr3 <;> omega

private theorem cyclo_prime_hit {s t : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime) (hd : Disjoint s t)
    (he : (∏ p ∈ s, squareBlock p) = ∏ q ∈ t, squareBlock q) {p : ℕ} (hp : p ∈ s) :
    ∃ q ∈ t, p ∣ cyclo q := by
  have hdiv : p ∣ ∏ q ∈ t, squareBlock q := by
    rw [← he]
    exact ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)).trans
      (Finset.dvd_prod_of_mem squareBlock hp)
  obtain ⟨q, hq, hhit⟩ := ((hs p hp).prime.dvd_finsetProd_iff squareBlock).mp hdiv
  refine ⟨q, hq, ?_⟩
  rcases (hs p hp).dvd_mul.mp (show p ∣ q ^ 2 * cyclo q from hhit) with hpow | hgood
  · have hpq := (Nat.prime_dvd_prime_iff_eq (hs p hp) (ht q hq)).mp
      ((hs p hp).dvd_of_dvd_pow hpow)
    subst q
    exact (Finset.disjoint_left.mp hd hp hq).elim
  · exact hgood

private theorem no_maximum_on_one_side {s t : Finset ℕ} {p : ℕ}
    (hs : ∀ q ∈ s, q.Prime) (ht : ∀ q ∈ t, q.Prime) (hd : Disjoint s t)
    (he : (∏ q ∈ s, squareBlock q) = ∏ q ∈ t, squareBlock q)
    (hp : p ∈ s) (hmax : ∀ q ∈ t, q < p) : False := by
  have hprime := hs p hp
  have residue (q : ℕ) (hq : q ∈ t) : q = 3 ∨ q % 3 = 1 := by
    obtain ⟨r, _, hhit⟩ := cyclo_prime_hit ht hs hd.symm he.symm hq
    exact cyclo_prime_residue (ht q hq) hhit
  obtain ⟨q, hq, hhit⟩ := cyclo_prime_hit hs ht hd he hp
  have hq2 := (ht q hq).two_le
  have hq3 := residue q hq
  have hp1 : p % 3 = 1 := (cyclo_prime_residue hprime hhit).resolve_left (by
    have hb := hmax q hq
    omega)
  have hrest : ¬ p ∣ ∏ r ∈ t.erase q, squareBlock r := by
    intro hbad
    obtain ⟨r, hr, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff squareBlock).mp hbad
    obtain ⟨hrq, hrt⟩ := Finset.mem_erase.mp hr
    have hrp := hmax r hrt
    have hrHit : p ∣ cyclo r := by
      apply (hprime.dvd_mul.mp (show p ∣ r ^ 2 * cyclo r from hdiv)).resolve_left
      intro hpow
      have := (Nat.prime_dvd_prime_iff_eq hprime (ht r hrt)).mp (hprime.dvd_of_dvd_pow hpow)
      omega
    exact hrq (cyclo_unique_small_root hprime hp1 hrp (hmax q hq)
      (ht r hrt).two_le hq2 (residue r hrt) hq3 hrHit hhit)
  have hdiv : p ^ 2 ∣ ∏ r ∈ t, squareBlock r := by
    rw [← he]
    exact (dvd_mul_right (p ^ 2) (cyclo p)).trans (Finset.dvd_prod_of_mem squareBlock hp)
  rw [← Finset.mul_prod_erase t squareBlock hq] at hdiv
  have hblock := ((hprime.coprime_iff_not_dvd.mpr hrest).pow_left 2).dvd_of_dvd_mul_right hdiv
  have hqLt := hmax q hq
  have hc : (p ^ 2).Coprime (q ^ 2) :=
    ((Nat.coprime_primes hprime (ht q hq)).mpr (by omega)).pow 2 2
  have hcyclo : p ^ 2 ∣ cyclo q := hc.dvd_of_dvd_mul_left hblock
  have hle := Nat.le_of_dvd (show 0 < cyclo q by simp [cyclo]) hcyclo
  have hpq := Nat.pow_le_pow_left (show q + 1 ≤ p by omega) 2
  unfold cyclo at hle
  nlinarith only [hle, hpq, hq2]

private theorem disjoint_square_blocks {s t : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime) (ht : ∀ q ∈ t, q.Prime) (hd : Disjoint s t)
    (he : (∏ q ∈ s, squareBlock q) = ∏ q ∈ t, squareBlock q) : s = t := by
  by_contra hne
  have hne' : (s ∪ t).Nonempty := by
    by_contra h
    apply hne
    ext q
    constructor
    · intro hq
      exact (h ⟨q, Finset.mem_union_left t hq⟩).elim
    · intro hq
      exact (h ⟨q, Finset.mem_union_right s hq⟩).elim
  let p := (s ∪ t).max' hne'
  have hp : p ∈ s ∪ t := Finset.max'_mem _ _
  have hmax (q : ℕ) (hq : q ∈ s ∪ t) : q ≤ p := Finset.le_max' _ _ hq
  rcases Finset.mem_union.mp hp with hpS | hpT
  · exact no_maximum_on_one_side hs ht hd he hpS (fun q hq =>
      lt_of_le_of_ne (hmax q (Finset.mem_union_right s hq))
        (fun h => Finset.disjoint_left.mp hd hpS (h ▸ hq)))
  · exact no_maximum_on_one_side ht hs hd.symm he.symm hpT (fun q hq =>
      lt_of_le_of_ne (hmax q (Finset.mem_union_left t hq))
        (fun h => Finset.disjoint_left.mp hd (h ▸ hq) hpT))

private theorem sigma_factor_blocks (u : ℕ) (hu : u ≠ 0) :
    σ 1 u = ∏ p ∈ u.primeFactors, σ 1 (p ^ u.factorization p) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hu]
  refine Finset.prod_congr rfl fun p hp => ?_
  simp [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]

private theorem even_exponent_of_odd_value {u p : ℕ} (hu : u ≠ 0)
    (hodd : Odd (u * σ 1 u)) (hp : p ∈ u.primeFactors) : Even (u.factorization p) := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mem_primeFactors hp
  have huo := Nat.Odd.of_mul_left hodd
  rw [ha] at huo
  have hpCast : (p : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr (Nat.Odd.of_mul_left huo)
  have hD : σ 1 (p ^ u.factorization p) ∣ σ 1 u := by
    rw [sigma_factor_blocks u hu]
    exact Finset.dvd_prod_of_mem (fun q => σ 1 (q ^ u.factorization q)) hp
  obtain ⟨b, hb⟩ := hD
  have hs := Nat.Odd.of_mul_right hodd
  rw [hb] at hs
  have hcast := ZMod.natCast_eq_one_iff_odd.mpr (Nat.Odd.of_mul_left hs)
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.cast_sum] at hcast
  have hc : (↑(u.factorization p) : ZMod 2) + 1 = 0 + 1 := by
    simpa [Nat.cast_pow, Nat.cast_add, hpCast] using hcast
  exact ZMod.natCast_eq_zero_iff_even.mp (add_right_cancel hc)

private def fiber (t : ℕ) : Finset ℕ :=
  t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)

private def weightedBlock (t p : ℕ) : ℕ :=
  p ^ t.factorization p * σ 1 (p ^ t.factorization p)

private theorem unitary_exponent {t u p : ℕ} (hu : u ∈ fiber t) (hp : p ∈ u.primeFactors) :
    t.factorization p = u.factorization p := by
  obtain ⟨_, he, hc⟩ := Finset.mem_filter.mp hu
  rw [← he]
  exact Nat.factorization_eq_of_coprime_left hc
    (by simpa only [Nat.primeFactors, List.mem_toFinset] using hp)

private theorem unitary_product {t u : ℕ} (hu : u ∈ fiber t) :
    u = (∏ p ∈ u.primeFactors, p ^ t.factorization p) ∧
      u * σ 1 u = ∏ p ∈ u.primeFactors, weightedBlock t p := by
  have hu0 : u ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hu).1).ne'
  constructor
  · calc
      u = ∏ p ∈ u.primeFactors, p ^ u.factorization p :=
        Nat.prod_primeFactors_pow_factorization hu0
      _ = _ := Finset.prod_congr rfl fun p hp => by rw [unitary_exponent hu hp]
  · calc
      u * σ 1 u = (∏ p ∈ u.primeFactors, p ^ u.factorization p) *
          (∏ p ∈ u.primeFactors, σ 1 (p ^ u.factorization p)) :=
        congrArg₂ (· * ·) (Nat.prod_primeFactors_pow_factorization hu0) (sigma_factor_blocks u hu0)
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p hp => by simp [weightedBlock, unitary_exponent hu hp]

private theorem support_bound (t : ℕ) (E : Finset ℕ)
    (hE : ∀ u ∈ fiber t, ∀ p ∈ u.primeFactors, p ∉ E → t.factorization p = 2) :
    (fiber t).card ≤ 2 ^ E.card := by
  classical
  rw [← Finset.card_powerset E]
  apply Finset.card_le_card_of_injOn (fun u : ℕ => u.primeFactors ∩ E)
  · intro u hu
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro u hu v hv hsame
    obtain ⟨hU, hUp⟩ := unitary_product hu
    obtain ⟨hV, hVp⟩ := unitary_product hv
    have huE := (Finset.mem_filter.mp hu).2.1
    have hvE := (Finset.mem_filter.mp hv).2.1
    have he : (∏ p ∈ u.primeFactors, weightedBlock t p) =
        ∏ p ∈ v.primeFactors, weightedBlock t p := hUp.symm.trans (huE.trans (hvE.symm.trans hVp))
    rw [← Finset.prod_inter_mul_prod_sdiff u.primeFactors v.primeFactors (weightedBlock t),
      ← Finset.prod_inter_mul_prod_sdiff v.primeFactors u.primeFactors (weightedBlock t),
      Finset.inter_comm v.primeFactors u.primeFactors] at he
    have hpos : 0 < ∏ p ∈ u.primeFactors ∩ v.primeFactors, weightedBlock t p := by
      apply Finset.prod_pos
      intro p hp
      have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
      exact Nat.mul_pos (pow_pos hp0 _) (sigma_pos_iff.mpr (pow_pos hp0 _))
    have hd := Nat.eq_of_mul_eq_mul_left hpos he
    have small {a b : ℕ} (ha : a ∈ fiber t)
        (hab : a.primeFactors ∩ E = b.primeFactors ∩ E) :
        ∀ p ∈ a.primeFactors \ b.primeFactors, weightedBlock t p = squareBlock p := by
      intro p hp
      obtain ⟨hpA, hpB⟩ := Finset.mem_sdiff.mp hp
      have hpE : p ∉ E := by
        intro h
        have hi : p ∈ a.primeFactors ∩ E := Finset.mem_inter.mpr ⟨hpA, h⟩
        rw [hab] at hi
        exact hpB (Finset.mem_inter.mp hi).1
      simp [weightedBlock, hE a ha p hpA hpE, sigma_square (Nat.prime_of_mem_primeFactors hpA),
        squareBlock]
    have hs : (∏ p ∈ u.primeFactors \ v.primeFactors, squareBlock p) =
        ∏ p ∈ v.primeFactors \ u.primeFactors, squareBlock p :=
      (Finset.prod_congr rfl (small hu hsame)).symm.trans
        (hd.trans (Finset.prod_congr rfl (small hv hsame.symm)))
    have hdis : Disjoint (u.primeFactors \ v.primeFactors) (v.primeFactors \ u.primeFactors) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hq).1
    have hsameDiff := disjoint_square_blocks
      (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
      (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1) hdis hs
    have hsets : u.primeFactors = v.primeFactors := by
      ext p
      by_cases hpU : p ∈ u.primeFactors <;> by_cases hpV : p ∈ v.primeFactors
      · simp [hpU, hpV]
      · have hh : p ∈ u.primeFactors \ v.primeFactors := Finset.mem_sdiff.mpr ⟨hpU, hpV⟩
        rw [hsameDiff] at hh
        exact ((Finset.mem_sdiff.mp hh).2 hpU).elim
      · have hh : p ∈ v.primeFactors \ u.primeFactors := Finset.mem_sdiff.mpr ⟨hpV, hpU⟩
        rw [← hsameDiff] at hh
        exact ((Finset.mem_sdiff.mp hh).2 hpV).elim
      · simp [hpU, hpV]
    exact hU.trans ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p ^ t.factorization p) hsets).trans hV.symm)

private def otherExponents (t : ℕ) : Finset ℕ :=
  t.primeFactors.filter fun p => t.factorization p ≠ 2

private def highExponents (t : ℕ) : Finset ℕ :=
  t.primeFactors.filter fun p => 4 ≤ t.factorization p

private theorem other_exponent_bound {t : ℕ} (ht : 0 < t) :
    (fiber t).card ≤ 2 ^ (otherExponents t).card := by
  apply support_bound t (otherExponents t)
  intro u hu p hp hnE
  have hUt := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hu).1
  have hpt := Nat.primeFactors_mono hUt ht.ne' hp
  by_contra hne
  exact hnE (Finset.mem_filter.mpr ⟨hpt, hne⟩)

private theorem high_exponent_bound {t : ℕ} (ht : 0 < t) (ho : Odd t) :
    (fiber t).card ≤ 2 ^ (highExponents t).card := by
  apply support_bound t (highExponents t)
  intro u hu p hp hnE
  obtain ⟨huD, he, _⟩ := Finset.mem_filter.mp hu
  have hpt := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors huD) ht.ne' hp
  have hsmall : t.factorization p < 4 := by
    by_contra h
    exact hnE (Finset.mem_filter.mpr ⟨hpt, by omega⟩)
  have hu0 := (Nat.pos_of_mem_divisors huD).ne'
  have huv : Odd (u * σ 1 u) := by simpa only [he] using ho
  obtain ⟨k, hk⟩ := even_exponent_of_odd_value hu0 huv hp
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hu0
    (Nat.dvd_of_mem_primeFactors hp)
  rw [unitary_exponent hu hp] at hsmall ⊢
  omega

private def squareAbundancies (t : ℕ) : Set ℕ :=
  {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ t ∧ r.Coprime (t/r) ∧ m ∣ t/r ∧
    Odd r ∧ σ 1 r = r*m^2}

/-- Even exceptional targets whose exponents other than two are too numerous for
the support bound to be at most `2 + log t`. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ t : ℕ, 0 < t → Even t → (squareAbundancies t).Nontrivial →
    2 + Real.log t < (2 : ℝ) ^ (otherExponents t).card →
    ((fiber t).card : ℝ) ≤ (2 + Real.log t) ^ b

/-- Odd exceptional targets with too many fourth or higher prime powers for
the support bound to be at most `2 + log t`. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ t : ℕ, 0 < t → Odd t → (squareAbundancies t).Nontrivial →
    2 + Real.log t < (2 : ℝ) ^ (highExponents t).card →
    ((fiber t).card : ℝ) ≤ (2 + Real.log t) ^ b

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  let c := max 1 (max a b)
  refine ⟨c, ?_⟩
  intro t ht hex
  change (squareAbundancies t).Nontrivial at hex
  change ((fiber t).card : ℝ) ≤ (2 + Real.log t) ^ c
  have hbase : 1 ≤ 2 + Real.log t := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
    linarith [Real.log_nonneg ht1]
  have hca : a ≤ c := (le_max_left a b).trans (le_max_right 1 (max a b))
  have hcb : b ≤ c := (le_max_right a b).trans (le_max_right 1 (max a b))
  have hlinear : 2 + Real.log t ≤ (2 + Real.log t) ^ c := by
    simpa only [pow_one] using (pow_le_pow_right₀ hbase (le_max_left 1 (max a b)))
  rcases Nat.even_or_odd t with he | ho
  · by_cases h : 2 + Real.log t < (2 : ℝ) ^ (otherExponents t).card
    · exact (ha t ht he hex h).trans (pow_le_pow_right₀ hbase hca)
    · have hcard : ((fiber t).card : ℝ) ≤ (2 : ℝ) ^ (otherExponents t).card := by
        exact_mod_cast other_exponent_bound ht
      exact hcard.trans ((le_of_not_gt h).trans hlinear)
  · by_cases h : 2 + Real.log t < (2 : ℝ) ^ (highExponents t).card
    · exact (hb t ht ho hex h).trans (pow_le_pow_right₀ hbase hcb)
    · have hcard : ((fiber t).card : ℝ) ≤ (2 : ℝ) ^ (highExponents t).card := by
        exact_mod_cast high_exponent_bound ht ho
      exact hcard.trans ((le_of_not_gt h).trans hlinear)

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H2_R1
