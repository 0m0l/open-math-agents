import OMAReductions.R_oeis_a255679_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.ChineseRemainder

open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

namespace OMA.SieveA255679

def IsOddSqf (r : ℕ) : Prop := Odd r ∧ Squarefree r

lemma isOddSqf_one : IsOddSqf 1 := ⟨odd_one, squarefree_one⟩

lemma isOddSqf_pos {r : ℕ} (hr : IsOddSqf r) : 0 < r :=
  Nat.pos_of_ne_zero (by rintro rfl; exact Nat.not_odd_zero hr.1)

lemma isOddSqf_ne_zero {r : ℕ} (hr : IsOddSqf r) : r ≠ 0 :=
  (isOddSqf_pos hr).ne'

lemma isOddSqf_of_dvd {a b : ℕ} (hb : IsOddSqf b) (hab : a ∣ b) : IsOddSqf a :=
  ⟨hb.1.of_dvd_nat hab, hb.2.squarefree_of_dvd hab⟩

lemma isOddSqf_mul {a b : ℕ} (ha : IsOddSqf a) (hb : IsOddSqf b) (hcop : Nat.Coprime a b) :
    IsOddSqf (a * b) :=
  ⟨ha.1.mul hb.1, (Nat.squarefree_mul hcop).mpr ⟨ha.2, hb.2⟩⟩

lemma sqf_fac_le_one {r : ℕ} (hr : Squarefree r) (p : ℕ) : r.factorization p ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ r.factorization p := by omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors
    (Nat.support_factorization r ▸ Finsupp.mem_support_iff.mpr (by omega))
  have hd : p ^ 2 ∣ r := (hp.pow_dvd_iff_le_factorization (by rintro rfl; simp at h2)).mpr h2
  have hsq : p * p ∣ r := by simpa [sq] using hd
  exact hp.ne_one (Nat.isUnit_iff.mp (hr p hsq))

lemma isOddSqf_lcm {a b : ℕ} (ha : IsOddSqf a) (hb : IsOddSqf b) : IsOddSqf (Nat.lcm a b) := by
  have hdvd : Nat.lcm a b ∣ a * b := by
    rw [← Nat.gcd_mul_lcm a b]
    exact dvd_mul_left _ _
  refine ⟨(ha.1.mul hb.1).of_dvd_nat hdvd, ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpsq
  have h1 : p ^ 2 ∣ Nat.lcm a b := by simpa [sq] using hpsq
  have hmax : (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) :=
    Nat.factorization_lcm (isOddSqf_ne_zero ha) (isOddSqf_ne_zero hb) ▸ rfl
  have h2 : 2 ≤ (Nat.lcm a b).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero (isOddSqf_ne_zero ha) (isOddSqf_ne_zero hb))).mp h1
  have ha1 := sqf_fac_le_one ha.2 p
  have hb1 := sqf_fac_le_one hb.2 p
  omega

lemma three_le_of_mem_primeFactors {r q : ℕ} (hr : IsOddSqf r) (hq : q ∈ r.primeFactors) :
    3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ r := Nat.dvd_of_mem_primeFactors hq
  have hne2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hr.1 (even_iff_two_dvd.mpr hqd)
  have := hqp.two_le
  omega

lemma prod_primeFactors_eq_self {r : ℕ} (hr : IsOddSqf r) : ∏ q ∈ r.primeFactors, q = r := by
  have h := Nat.prod_factorization_pow_eq_self (isOddSqf_ne_zero hr)
  rw [Finsupp.prod] at h
  have hsupp : r.factorization.support = r.primeFactors := Nat.support_factorization r
  rw [hsupp] at h
  calc ∏ q ∈ r.primeFactors, q
      = ∏ q ∈ r.primeFactors, q ^ (r.factorization q) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hle := sqf_fac_le_one hr.2 q
        have hpos : 0 < r.factorization q :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp ▸ hq))
        rw [show r.factorization q = 1 by omega, pow_one]
    _ = r := h

def ω (d r : ℕ) : ℕ :=
  ∏ q ∈ r.primeFactors, if q ∣ d then 1 else 2

noncomputable def g (d r : ℕ) : ℝ :=
  ∏ q ∈ r.primeFactors,
    ((if q ∣ d then (1 : ℝ) else 2) / ((q : ℝ) - (if q ∣ d then 1 else 2)))

noncomputable def h (d r : ℕ) : ℝ :=
  ∏ q ∈ r.primeFactors,
    (((q : ℝ) - (if q ∣ d then 1 else 2)) / (if q ∣ d then 1 else 2))

lemma ω_one (d : ℕ) : ω d 1 = 1 := by simp [ω]
lemma g_one (d : ℕ) : g d 1 = 1 := by simp [g]
lemma h_one (d : ℕ) : h d 1 = 1 := by simp [h]

lemma ω_pos (d r : ℕ) : 0 < ω d r := by
  unfold ω
  refine Finset.prod_pos fun q _ => ?_
  split_ifs <;> omega

lemma ω_le_self {d r : ℕ} (hr : IsOddSqf r) : ω d r ≤ r := by
  calc ω d r = ∏ q ∈ r.primeFactors, if q ∣ d then 1 else 2 := rfl
    _ ≤ ∏ q ∈ r.primeFactors, q := by
      refine Finset.prod_le_prod' fun q hq => ?_
      have h3 := three_le_of_mem_primeFactors hr hq
      split_ifs <;> omega
    _ = r := prod_primeFactors_eq_self hr

lemma g_pos {d r : ℕ} (hr : IsOddSqf r) : 0 < g d r := by
  unfold g
  refine Finset.prod_pos fun q hq => ?_
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast three_le_of_mem_primeFactors hr hq
  split_ifs <;> exact div_pos (by norm_num) (by linarith)

lemma h_eq_inv_g {d r : ℕ} : h d r = (g d r)⁻¹ := by
  unfold h g
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [inv_div]

lemma ω_mul {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    ω d (a * b) = ω d a * ω d b := by
  unfold ω
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma g_mul {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    g d (a * b) = g d a * g d b := by
  unfold g
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma h_mul {d a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    h d (a * b) = h d a * h d b := by
  unfold h
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, Nat.lcm_ne_zero ha hb, ne_eq, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hp, hd⟩
    rcases hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))) with h1 | h2
    · exact Or.inl ⟨hp, h1, ha⟩
    · exact Or.inr ⟨hp, h2, hb⟩
  · rintro (⟨hp, h1, _⟩ | ⟨hp, h2, _⟩)
    · exact ⟨hp, h1.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, h2.trans (Nat.dvd_lcm_right a b)⟩

lemma primeFactors_gcd_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, Nat.gcd_ne_zero_left ha, ne_eq,
    not_false_eq_true, and_true, Nat.dvd_gcd_iff]
  tauto

lemma ω_div_lcm {d a b : ℕ} (ha : IsOddSqf a) (hb : IsOddSqf b) :
    (ω d (Nat.lcm a b) : ℝ) / (Nat.lcm a b : ℝ) =
      ((ω d a : ℝ) / a) * ((ω d b : ℝ) / b) * ((Nat.gcd a b : ℝ) / (ω d (Nat.gcd a b) : ℝ)) := by
  have hlcm := isOddSqf_lcm ha hb
  have hgcd : IsOddSqf (Nat.gcd a b) := isOddSqf_of_dvd ha (Nat.gcd_dvd_left a b)
  have hprod : ∀ r, IsOddSqf r → (ω d r : ℝ) / (r : ℝ) =
      ∏ q ∈ r.primeFactors, (if q ∣ d then (1 : ℝ) else 2) / (q : ℝ) := fun r hr => by
    unfold ω
    conv_lhs => arg 2; rw [← prod_primeFactors_eq_self hr]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have hui := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)
    (f := fun q : ℕ => (if q ∣ d then (1 : ℝ) else 2) / (q : ℝ))
  rw [← primeFactors_lcm_eq (isOddSqf_ne_zero ha) (isOddSqf_ne_zero hb),
    ← primeFactors_gcd_eq (isOddSqf_ne_zero ha) (isOddSqf_ne_zero hb)] at hui
  rw [← hprod _ hlcm, ← hprod _ hgcd, ← hprod _ ha, ← hprod _ hb] at hui
  have hgcd_pos : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast isOddSqf_pos hgcd
  have hωgcd_pos : (0 : ℝ) < ω d (Nat.gcd a b) := by exact_mod_cast ω_pos d (Nat.gcd a b)
  field_simp at hui ⊢
  linarith

-- Part 2: Divisor sum identities for `h` and `g`
lemma sum_divisors_h {d k : ℕ} (hk : IsOddSqf k) :
    ∑ u ∈ k.divisors, h d u = (k : ℝ) / (ω d k : ℝ) := by
  have hprod : (k : ℝ) / (ω d k : ℝ) =
      ∏ q ∈ k.primeFactors, (1 + ((q : ℝ) - (if q ∣ d then 1 else 2)) / (if q ∣ d then 1 else 2)) := by
    unfold ω
    conv_lhs => arg 1; rw [← prod_primeFactors_eq_self hk]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    split_ifs <;> field_simp <;> ring
  rw [hprod, Finset.prod_one_add]
  symm
  refine Finset.sum_nbij (fun s => ∏ q ∈ s, q) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub : s ⊆ k.primeFactors := Finset.mem_powerset.mp hs
    refine Nat.mem_divisors.mpr ⟨?_, isOddSqf_ne_zero hk⟩
    rw [← prod_primeFactors_eq_self hk]
    exact Finset.prod_dvd_prod_of_subset s k.primeFactors id hsub
  · intro s1 hs1 s2 hs2 heq
    have hsub1 := Finset.mem_powerset.mp hs1
    have hsub2 := Finset.mem_powerset.mp hs2
    have hpf : ∀ s ⊆ k.primeFactors, (∏ q ∈ s, q).primeFactors = s := fun s hsub => by
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hqs, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hsub hqs)
        rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
      · intro hps
        have hp : p.Prime := Nat.prime_of_mem_primeFactors (hsub hps)
        refine ⟨hp, Finset.dvd_prod_of_mem id hps, Finset.prod_ne_zero_iff.mpr fun q hq =>
          (Nat.prime_of_mem_primeFactors (hsub hq)).ne_zero⟩
    dsimp only at heq
    rw [← hpf s1 hsub1, ← hpf s2 hsub2, heq]
  · intro u hu
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hu
    have hu_sqf := isOddSqf_of_dvd hk hdvd
    refine ⟨u.primeFactors, Finset.mem_powerset.mpr ?_, prod_primeFactors_eq_self hu_sqf⟩
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans hdvd, isOddSqf_ne_zero hk⟩
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hpf : (∏ q ∈ s, q).primeFactors = s := by
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, _⟩
        obtain ⟨q, hqs, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
        rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hsub hqs))).mp hpq]
      · intro hps
        exact ⟨Nat.prime_of_mem_primeFactors (hsub hps), Finset.dvd_prod_of_mem id hps,
          Finset.prod_ne_zero_iff.mpr fun q hq =>
            (Nat.prime_of_mem_primeFactors (hsub hq)).ne_zero⟩
    unfold h
    rw [hpf]

lemma div_ω_mul_g_eq_sum_divisors {d r : ℕ} (hr : IsOddSqf r) :
    ((r : ℝ) / (ω d r : ℝ)) * g d r = ∑ b ∈ r.divisors, g d b := by
  rw [← sum_divisors_h hr, Finset.sum_mul]
  refine Finset.sum_nbij (fun u => r / u) ?_ ?_ ?_ ?_
  · intro u hu
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hu), isOddSqf_ne_zero hr⟩
  · intro u1 hu1 u2 hu2 heq
    have hd1 := Nat.dvd_of_mem_divisors hu1
    have hd2 := Nat.dvd_of_mem_divisors hu2
    have h1 := Nat.div_mul_cancel hd1
    have h2 := Nat.div_mul_cancel hd2
    have hpos : 0 < r / u1 := Nat.div_pos (Nat.le_of_dvd (isOddSqf_pos hr) hd1)
      (isOddSqf_pos (isOddSqf_of_dvd hr hd1))
    dsimp only at heq
    rw [heq] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.trans h2.symm)
  · intro b hb
    have hdb := Nat.dvd_of_mem_divisors hb
    refine ⟨r / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdb, isOddSqf_ne_zero hr⟩,
      Nat.div_div_self hdb (isOddSqf_ne_zero hr)⟩
  · intro u hu
    have hdu := Nat.dvd_of_mem_divisors hu
    have hu_sqf := isOddSqf_of_dvd hr hdu
    have hb_sqf := isOddSqf_of_dvd hr (Nat.div_dvd_of_dvd hdu)
    have hmul : u * (r / u) = r := Nat.mul_div_cancel' hdu
    have hcop : Nat.Coprime u (r / u) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr.2)).1
    rw [h_eq_inv_g]
    conv_lhs => rw [← hmul, g_mul (isOddSqf_ne_zero hu_sqf) (isOddSqf_ne_zero hb_sqf) hcop]
    have hgu : g d u ≠ 0 := (g_pos hu_sqf).ne'
    field_simp

-- Part 3: CRT residue counting bound
def roots (d L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun r => L ∣ r * (r + d))

lemma card_roots_prime {d q : ℕ} (hq : q.Prime) :
    (roots d q).card = if q ∣ d then 1 else 2 := by
  by_cases hqd : q ∣ d
  · rw [if_pos hqd]
    have hset : roots d q = {0} := by
      ext r
      simp only [roots, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hdvd⟩
        rcases hq.dvd_mul.mp hdvd with h1 | h2
        · exact Nat.eq_zero_of_dvd_of_lt h1 hr
        · have h1 : q ∣ r := (Nat.dvd_add_left hqd).mp h2
          exact Nat.eq_zero_of_dvd_of_lt h1 hr
      · rintro rfl
        exact ⟨hq.pos, by simp⟩
    rw [hset, Finset.card_singleton]
  · rw [if_neg hqd]
    have hmod_pos : 0 < d % q := Nat.pos_of_ne_zero fun h0 => hqd (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : d % q < q := Nat.mod_lt d hq.pos
    have hset : roots d q = {0, q - d % q} := by
      ext r
      simp only [roots, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hdvd⟩
        rcases hq.dvd_mul.mp hdvd with h1 | h2
        · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h1 hr)
        · right
          have hm : (r + d) % q = 0 := Nat.mod_eq_zero_of_dvd h2
          rw [Nat.add_mod, Nat.mod_eq_of_lt hr] at hm
          have hsum_lt : r + d % q < 2 * q := by omega
          have hdvd2 : q ∣ r + d % q := Nat.dvd_of_mod_eq_zero hm
          obtain ⟨c, hc⟩ := hdvd2
          have hc1 : c = 1 := by nlinarith
          subst hc1; omega
      · rintro (rfl | rfl)
        · exact ⟨hq.pos, by simp⟩
        · refine ⟨by omega, dvd_mul_of_dvd_right ?_ _⟩
          have h1 : q - d % q + d = q * (d / q + 1) := by
            have := Nat.div_add_mod d q
            rw [Nat.mul_add, mul_one]; omega
          rw [h1]
          exact dvd_mul_right q _
    rw [hset, Finset.card_pair (by omega)]

lemma card_roots_mul {d a b : ℕ} (hcop : Nat.Coprime a b) :
    (roots d (a * b)).card = (roots d a).card * (roots d b).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % a, r % b)) ?_ ?_ ?_
  · intro r hr
    simp only [roots, Finset.mem_filter, Finset.mem_range] at hr
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
    simp only [Finset.mem_product, roots, Finset.mem_filter, Finset.mem_range]
    have hd1 : a ∣ r * (r + d) := (dvd_mul_right a b).trans hr.2
    have hd2 : b ∣ r * (r + d) := (dvd_mul_left b a).trans hr.2
    refine ⟨⟨Nat.mod_lt r ha, ?_⟩, ⟨Nat.mod_lt r hb, ?_⟩⟩
    · have hmod : (r % a) * (r % a + d) ≡ r * (r + d) [MOD a] :=
        (Nat.mod_modEq r a).mul ((Nat.mod_modEq r a).add_right d)
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl a)).mpr hd1
    · have hmod : (r % b) * (r % b + d) ≡ r * (r + d) [MOD b] :=
        (Nat.mod_modEq r b).mul ((Nat.mod_modEq r b).add_right d)
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl b)).mpr hd2
  · intro r1 hr1 r2 hr2 heq
    simp only [roots, Finset.mem_filter, Finset.mem_range] at hr1 hr2
    simp only [Prod.mk.injEq] at heq
    have h1 : r1 ≡ r2 [MOD a] := heq.1
    have h2 : r1 ≡ r2 [MOD b] := heq.2
    have h12 : r1 ≡ r2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] using h12
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, roots, Finset.mem_filter, Finset.mem_range] at hxy
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    let cr := Nat.chineseRemainder hcop x y
    let r := cr.val % (a * b)
    have hr_lt : r < a * b := Nat.mod_lt _ (Nat.mul_pos ha hb)
    have hra : r % a = x := by
      have h1 : r ≡ cr.val [MOD a] := (Nat.mod_modEq cr.val (a * b)).of_dvd (dvd_mul_right a b)
      have h2 : r ≡ x [MOD a] := h1.trans cr.property.1
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hxy.1.1] using h2
    have hrb : r % b = y := by
      have h1 : r ≡ cr.val [MOD b] := (Nat.mod_modEq cr.val (a * b)).of_dvd (dvd_mul_left b a)
      have h2 : r ≡ y [MOD b] := h1.trans cr.property.2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hxy.2.1] using h2
    refine ⟨r, ?_, Prod.ext hra hrb⟩
    simp only [roots, Finset.mem_filter, Finset.mem_range]
    refine ⟨hr_lt, hcop.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · have hmod : r * (r + d) ≡ x * (x + d) [MOD a] := by
        have hx : r ≡ x [MOD a] := by rw [Nat.ModEq, hra, Nat.mod_eq_of_lt hxy.1.1]
        exact hx.mul (hx.add_right d)
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl a)).mpr hxy.1.2
    · have hmod : r * (r + d) ≡ y * (y + d) [MOD b] := by
        have hy : r ≡ y [MOD b] := by rw [Nat.ModEq, hrb, Nat.mod_eq_of_lt hxy.2.1]
        exact hy.mul (hy.add_right d)
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl b)).mpr hxy.2.2

lemma card_roots_eq_ω {d L : ℕ} (hL : IsOddSqf L) : (roots d L).card = ω d L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases h1 : L = 1
    · subst h1; simp [roots, ω]
    · have hgt : 1 < L := by have := isOddSqf_pos hL; omega
      obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : L ≠ 1)
      let L' := L / q
      have hmul : q * L' = L := Nat.mul_div_cancel' hqd
      have hcop : Nat.Coprime q L' := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hL.2)).1
      have hL' : IsOddSqf L' := isOddSqf_of_dvd hL (Nat.div_dvd_of_dvd hqd)
      have hL'_lt : L' < L := Nat.div_lt_self (isOddSqf_pos hL) hqp.one_lt
      rw [← hmul, card_roots_mul hcop, card_roots_prime hqp, ih L' hL'_lt hL',
        ω_mul hqp.ne_zero (isOddSqf_ne_zero hL') hcop]
      congr 1
      unfold ω
      rw [hqp.primeFactors, Finset.prod_singleton]

def badSet (d X L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m => L ∣ m * (m + d))

lemma card_mod_fiber_bounds {X L r : ℕ} (hL : 0 < L) (hr : r < L) :
    X / L ≤ ((Finset.Icc 1 X).filter (fun m => m % L = r)).card ∧
      ((Finset.Icc 1 X).filter (fun m => m % L = r)).card ≤ X / L + 1 := by
  let S := (Finset.Icc 1 X).filter (fun m => m % L = r)
  by_cases hr0 : r = 0
  · subst hr0
    have hcard : S.card = X / L := by
      rw [show X / L = (Finset.Icc 1 (X / L)).card by simp]
      refine Finset.card_bij (fun m _ => m / L) ?_ ?_ ?_
      · intro m hm
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
        have hdvd : L ∣ m := Nat.dvd_of_mod_eq_zero hm.2
        simp only [Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hL, Nat.div_le_div_right hm.1.2⟩
      · intro m1 hm1 m2 hm2 heq
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
        have h1 := Nat.div_add_mod m1 L
        have h2 := Nat.div_add_mod m2 L
        rw [heq] at h1
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨L * k, ?_, Nat.mul_div_cancel_left k hL⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by nlinarith, (Nat.mul_le_mul_left L hk.2).trans (Nat.mul_div_le X L)⟩,
          Nat.mul_mod_right L k⟩
    exact ⟨hcard.ge, hcard.le.trans (Nat.le_succ _)⟩
  · constructor
    · rw [show X / L = (Finset.range (X / L)).card by simp]
      refine Finset.card_le_card_of_injOn (fun k => L * k + r) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have hle : L * k + r ≤ X := by
          have : L * (k + 1) ≤ L * (X / L) := Nat.mul_le_mul_left L hk
          have := Nat.mul_div_le X L
          nlinarith
        exact ⟨⟨by omega, hle⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
      · intro k1 _ k2 _ heq
        dsimp only at heq
        have : L * k1 = L * k2 := by omega
        exact Nat.eq_of_mul_eq_mul_left hL this
    · rw [show X / L + 1 = (Finset.range (X / L + 1)).card by simp]
      refine Finset.card_le_card_of_injOn (fun m => m / L) ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        simp only [Finset.mem_coe, Finset.mem_range]
        have := Nat.div_le_div_right (c := L) hm.1.2
        omega
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm1 hm2
        have h1 := Nat.div_add_mod m1 L
        have h2 := Nat.div_add_mod m2 L
        dsimp only at heq
        rw [heq] at h1
        omega

lemma badSet_card_approx {d X L : ℕ} (hL : IsOddSqf L) :
    |((badSet d X L).card : ℝ) - (ω d L : ℝ) / (L : ℝ) * (X : ℝ)| ≤ (ω d L : ℝ) := by
  have hLpos : 0 < L := isOddSqf_pos hL
  have hLposR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hpart : (badSet d X L).card =
      ∑ r ∈ roots d L, ((Finset.Icc 1 X).filter (fun m => m % L = r)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun m => m % L) (t := roots d L)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      congr 1
      ext m
      simp only [badSet, Finset.mem_filter, roots, Finset.mem_range] at hr ⊢
      constructor
      · rintro ⟨⟨hm, _⟩, hmr⟩; exact ⟨hm, hmr⟩
      · rintro ⟨hm, hmr⟩
        refine ⟨⟨hm, ?_⟩, hmr⟩
        have hmod : m * (m + d) ≡ r * (r + d) [MOD L] := by
          have hm' : m ≡ r [MOD L] := by rw [Nat.ModEq, hmr, Nat.mod_eq_of_lt hr.1]
          exact hm'.mul (hm'.add_right d)
        exact (Nat.ModEq.dvd_iff hmod (dvd_refl L)).mpr hr.2
    · intro m hm
      simp only [Finset.mem_coe, badSet, Finset.mem_filter] at hm
      simp only [Finset.mem_coe, roots, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt m hLpos, ?_⟩
      have hmod : (m % L) * (m % L + d) ≡ m * (m + d) [MOD L] :=
        (Nat.mod_modEq m L).mul ((Nat.mod_modEq m L).add_right d)
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl L)).mpr hm.2
  rw [hpart, Nat.cast_sum]
  have hsum_main : (ω d L : ℝ) / (L : ℝ) * (X : ℝ) = ∑ _r ∈ roots d L, ((X : ℝ) / (L : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_roots_eq_ω hL]
    ring
  rw [hsum_main, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ roots d L, ((((Finset.Icc 1 X).filter (fun m => m % L = r)).card : ℝ) - (X : ℝ) / L)|
      ≤ ∑ r ∈ roots d L, |((((Finset.Icc 1 X).filter (fun m => m % L = r)).card : ℝ) - (X : ℝ) / L)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ roots d L, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr_lt : r < L := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
        obtain ⟨hlo, hhi⟩ := card_mod_fiber_bounds (X := X) hLpos hr_lt
        have hloR : ((X / L : ℕ) : ℝ) ≤ (((Finset.Icc 1 X).filter (fun m => m % L = r)).card : ℝ) := by
          exact_mod_cast hlo
        have hhiR : (((Finset.Icc 1 X).filter (fun m => m % L = r)).card : ℝ) ≤ (X / L : ℕ) + 1 := by
          exact_mod_cast hhi
        have hdiv1 : ((X / L : ℕ) : ℝ) * L ≤ (X : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self X L
        have hdiv2 : (X : ℝ) < (((X / L : ℕ) : ℝ) + 1) * L := by
          have : X < (X / L + 1) * L := by
            have := Nat.div_add_mod X L
            have := Nat.mod_lt X hLpos
            nlinarith
          exact_mod_cast this
        have hq1 : ((X / L : ℕ) : ℝ) ≤ (X : ℝ) / L := (le_div_iff₀ hLposR).mpr hdiv1
        have hq2 : (X : ℝ) / L < ((X / L : ℕ) : ℝ) + 1 := (div_lt_iff₀ hLposR).mpr hdiv2
        rw [abs_le]
        constructor <;> linarith
    _ = (ω d L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_roots_eq_ω hL]

-- Part 4: Selberg Λ² sieve upper bound
noncomputable def oddSqfSet (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter IsOddSqf

lemma one_mem_oddSqfSet {z : ℕ} (hz : 1 ≤ z) : 1 ∈ oddSqfSet z :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, isOddSqf_one⟩

lemma mem_oddSqfSet {z r : ℕ} : r ∈ oddSqfSet z ↔ 1 ≤ r ∧ r ≤ z ∧ IsOddSqf r := by
  simp [oddSqfSet, and_assoc]

noncomputable def selbergS (d z : ℕ) : ℝ :=
  ∑ u ∈ oddSqfSet z, g d u

lemma one_le_selbergS {d z : ℕ} (hz : 1 ≤ z) : 1 ≤ selbergS d z := by
  calc (1 : ℝ) = g d 1 := (g_one d).symm
    _ ≤ ∑ u ∈ oddSqfSet z, g d u :=
      Finset.single_le_sum (fun u hu => (g_pos (mem_oddSqfSet.mp hu).2.2).le) (one_mem_oddSqfSet hz)

lemma selbergS_pos {d z : ℕ} (hz : 1 ≤ z) : 0 < selbergS d z :=
  lt_of_lt_of_le zero_lt_one (one_le_selbergS hz)

noncomputable def lam (d z r : ℕ) : ℝ :=
  (μ r : ℝ) * ((r : ℝ) / (ω d r : ℝ)) * (g d r / selbergS d z) *
    ∑ m ∈ (oddSqfSet z).filter (fun m => r * m ≤ z ∧ Nat.Coprime r m), g d m

lemma lam_one {d z : ℕ} (hz : 1 ≤ z) : lam d z 1 = 1 := by
  unfold lam
  have hfilt : (oddSqfSet z).filter (fun m => 1 * m ≤ z ∧ Nat.Coprime 1 m) = oddSqfSet z := by
    ext m
    simp only [Finset.mem_filter, one_mul, Nat.coprime_one_left_eq_true, and_true, and_iff_left_iff_imp]
    intro hm; exact (mem_oddSqfSet.mp hm).2.1
  rw [hfilt, moebius_apply_one, ω_one, g_one]
  have hS : selbergS d z ≠ 0 := (selbergS_pos hz).ne'
  rw [show ∑ m ∈ oddSqfSet z, g d m = selbergS d z from rfl]
  push_cast
  field_simp

lemma abs_lam_le_one {d z r : ℕ} (hz : 1 ≤ z) (hr : r ∈ oddSqfSet z) : |lam d z r| ≤ 1 := by
  have hr_sqf : IsOddSqf r := (mem_oddSqfSet.mp hr).2.2
  have hSpos : 0 < selbergS d z := selbergS_pos hz
  have hμ : |(μ r : ℝ)| = 1 := by exact_mod_cast abs_moebius_eq_one_of_squarefree hr_sqf.2
  have hsum_nonneg : 0 ≤ ∑ m ∈ (oddSqfSet z).filter (fun m => r * m ≤ z ∧ Nat.Coprime r m), g d m :=
    Finset.sum_nonneg fun m hm => (g_pos (mem_oddSqfSet.mp (Finset.mem_filter.mp hm).1).2.2).le
  have hprod_le : (∑ b ∈ r.divisors, g d b) *
      (∑ m ∈ (oddSqfSet z).filter (fun m => r * m ≤ z ∧ Nat.Coprime r m), g d m) ≤ selbergS d z := by
    rw [Finset.sum_mul_sum]
    let T := r.divisors ×ˢ (oddSqfSet z).filter (fun m => r * m ≤ z ∧ Nat.Coprime r m)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (T : Set (ℕ × ℕ)) := by
      rintro ⟨b1, m1⟩ h1 ⟨b2, m2⟩ h2 heq
      simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at h1 h2
      have hb1 := Nat.dvd_of_mem_divisors h1.1
      have hb2 := Nat.dvd_of_mem_divisors h2.1
      have hm1_cop : Nat.Coprime r m1 := h1.2.2.2
      have hm2_cop : Nat.Coprime r m2 := h2.2.2.2
      have hgcd1 : Nat.gcd (b1 * m1) r = b1 := by
        rw [hm1_cop.symm.gcd_mul_right_cancel b1, Nat.gcd_eq_left hb1]
      have hgcd2 : Nat.gcd (b2 * m2) r = b2 := by
        rw [hm2_cop.symm.gcd_mul_right_cancel b2, Nat.gcd_eq_left hb2]
      have hb_eq : b1 = b2 := by dsimp only at heq; rw [← hgcd1, ← hgcd2, heq]
      subst hb_eq
      have hb1_pos : 0 < b1 := isOddSqf_pos (isOddSqf_of_dvd hr_sqf hb1)
      have hm_eq : m1 = m2 := Nat.eq_of_mul_eq_mul_left hb1_pos heq
      exact Prod.ext rfl hm_eq
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.1 * p.2) (T : Set (ℕ × ℕ)) (oddSqfSet z : Set ℕ) := by
      rintro ⟨b, m⟩ hbm
      simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hbm
      have hbd : b ∣ r := Nat.dvd_of_mem_divisors hbm.1
      have hb_sqf := isOddSqf_of_dvd hr_sqf hbd
      have hm_sqf := (mem_oddSqfSet.mp hbm.2.1).2.2
      have hcop : Nat.Coprime b m := hbm.2.2.2.coprime_dvd_left hbd
      have hbm_sqf := isOddSqf_mul hb_sqf hm_sqf hcop
      have hble : b ≤ r := Nat.le_of_dvd (isOddSqf_pos hr_sqf) hbd
      simp only [Finset.mem_coe, mem_oddSqfSet]
      exact ⟨isOddSqf_pos hbm_sqf, (Nat.mul_le_mul_right m hble).trans hbm.2.2.1, hbm_sqf⟩
    have hsum_eq : ∑ p ∈ T, g d p.1 * g d p.2 = ∑ u ∈ T.image (fun p => p.1 * p.2), g d u := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ⟨b, m⟩ hbm => ?_
      simp only [T, Finset.mem_product, Finset.mem_filter] at hbm
      have hbd : b ∣ r := Nat.dvd_of_mem_divisors hbm.1
      have hb_sqf := isOddSqf_of_dvd hr_sqf hbd
      have hm_sqf := (mem_oddSqfSet.mp hbm.2.1).2.2
      exact (g_mul (isOddSqf_ne_zero hb_sqf) (isOddSqf_ne_zero hm_sqf)
        (hbm.2.2.2.coprime_dvd_left hbd)).symm
    rw [← Finset.sum_product']
    change ∑ p ∈ T, g d p.1 * g d p.2 ≤ selbergS d z
    rw [hsum_eq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u hu _ => (g_pos (mem_oddSqfSet.mp hu).2.2).le)
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact hmaps hp
  have hlam_eq : lam d z r = (μ r : ℝ) *
      (((∑ b ∈ r.divisors, g d b) *
        (∑ m ∈ (oddSqfSet z).filter (fun m => r * m ≤ z ∧ Nat.Coprime r m), g d m)) / selbergS d z) := by
    unfold lam
    rw [← div_ω_mul_g_eq_sum_divisors hr_sqf]
    ring
  rw [hlam_eq, abs_mul, hμ, one_mul, abs_of_nonneg (div_nonneg (mul_nonneg
    (Finset.sum_nonneg fun b hb => (g_pos (isOddSqf_of_dvd hr_sqf (Nat.dvd_of_mem_divisors hb))).le)
    hsum_nonneg) hSpos.le)]
  exact (div_le_one hSpos).mpr hprod_le

lemma selberg_Y {d z u : ℕ} (hz : 1 ≤ z) (hu : u ∈ oddSqfSet z) :
    ∑ r ∈ (oddSqfSet z).filter (fun r => u ∣ r), lam d z r * ((ω d r : ℝ) / (r : ℝ)) =
      (μ u : ℝ) * g d u / selbergS d z := by
  have hu_sqf : IsOddSqf u := (mem_oddSqfSet.mp hu).2.2
  have hu_pos : 0 < u := isOddSqf_pos hu_sqf
  -- Rewrite inner term: lam d z r * (ω d r / r) = (μ r * g d r / S) * ∑_{m} g d m
  have hterm : ∀ r ∈ (oddSqfSet z).filter (fun r => u ∣ r),
      lam d z r * ((ω d r : ℝ) / (r : ℝ)) =
        ∑ m ∈ (oddSqfSet z).filter (fun m => r * m ≤ z ∧ Nat.Coprime r m),
          ((μ r : ℝ) * g d r * g d m) / selbergS d z := fun r hr => by
    have hr_sqf := (mem_oddSqfSet.mp (Finset.mem_filter.mp hr).1).2.2
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast isOddSqf_ne_zero hr_sqf
    have hωR : (ω d r : ℝ) ≠ 0 := by exact_mod_cast (ω_pos d r).ne'
    unfold lam
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    field_simp
  rw [Finset.sum_congr rfl hterm]
  -- Swap to sum over k = (r / u) * m in K := (oddSqfSet z).filter (fun k => u * k ≤ z ∧ Nat.Coprime u k)
  let K := (oddSqfSet z).filter (fun k => u * k ≤ z ∧ Nat.Coprime u k)
  let P := ((oddSqfSet z).filter (fun r => u ∣ r)).sigma
    (fun r => (oddSqfSet z).filter (fun m => r * m ≤ z ∧ Nat.Coprime r m))
  let Q := K.sigma (fun k => k.divisors)
  rw [Finset.sum_sigma']
  have hbij : ∑ x ∈ P, ((μ x.1 : ℝ) * g d x.1 * g d x.2) / selbergS d z =
      ∑ y ∈ Q, ((μ u : ℝ) * g d u * g d y.1 * (μ y.2 : ℝ)) / selbergS d z := by
    refine Finset.sum_nbij (fun x => ⟨(x.1 / u) * x.2, x.1 / u⟩) ?_ ?_ ?_ ?_
    · rintro ⟨r, m⟩ hrm
      simp only [P, Finset.mem_sigma, Finset.mem_filter, mem_oddSqfSet] at hrm
      obtain ⟨⟨⟨hr1, hrz, hr_sqf⟩, hur⟩, ⟨hm1, hmz, hm_sqf⟩, hrm_le, hrm_cop⟩ := hrm
      have hv_sqf : IsOddSqf (r / u) := isOddSqf_of_dvd hr_sqf (Nat.div_dvd_of_dvd hur)
      have hmul : u * (r / u) = r := Nat.mul_div_cancel' hur
      have huv_cop : Nat.Coprime u (r / u) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr_sqf.2)).1
      have hvm_cop : Nat.Coprime (r / u) m := hrm_cop.coprime_dvd_left (Nat.div_dvd_of_dvd hur)
      have hum_cop : Nat.Coprime u m := hrm_cop.coprime_dvd_left hur
      have hk_sqf : IsOddSqf ((r / u) * m) := isOddSqf_mul hv_sqf hm_sqf hvm_cop
      have huk_le : u * ((r / u) * m) ≤ z := by rw [← mul_assoc, hmul]; exact hrm_le
      have hk_le : (r / u) * m ≤ z := (Nat.le_mul_of_pos_left _ hu_pos).trans huk_le
      simp only [Q, K, Finset.mem_sigma, Finset.mem_filter, mem_oddSqfSet, Nat.mem_divisors]
      exact ⟨⟨⟨isOddSqf_pos hk_sqf, hk_le, hk_sqf⟩, huk_le, huv_cop.mul_right hum_cop⟩,
        dvd_mul_right _ _, isOddSqf_ne_zero hk_sqf⟩
    · rintro ⟨r1, m1⟩ h1 ⟨r2, m2⟩ h2 heq
      simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_oddSqfSet] at h1 h2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      have hr_eq : r1 = r2 := by
        rw [← Nat.mul_div_cancel' h1.1.2, ← Nat.mul_div_cancel' h2.1.2, heq.2]
      subst hr_eq
      have hv_pos : 0 < r1 / u := isOddSqf_pos (isOddSqf_of_dvd h1.1.1.2.2 (Nat.div_dvd_of_dvd h1.1.2))
      have hm_eq : m1 = m2 := Nat.eq_of_mul_eq_mul_left hv_pos heq.1
      subst hm_eq; rfl
    · rintro ⟨k, v⟩ hkv
      simp only [Q, K, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_oddSqfSet,
        Nat.mem_divisors] at hkv
      obtain ⟨⟨⟨hk1, hkz, hk_sqf⟩, huk_le, huk_cop⟩, hvk, _⟩ := hkv
      have hv_sqf := isOddSqf_of_dvd hk_sqf hvk
      have hm_sqf := isOddSqf_of_dvd hk_sqf (Nat.div_dvd_of_dvd hvk)
      have hvm : v * (k / v) = k := Nat.mul_div_cancel' hvk
      have hvm_cop : Nat.Coprime v (k / v) := (Nat.squarefree_mul_iff.mp (hvm.symm ▸ hk_sqf.2)).1
      have huv_cop : Nat.Coprime u v := huk_cop.coprime_dvd_right hvk
      have hum_cop : Nat.Coprime u (k / v) := huk_cop.coprime_dvd_right (Nat.div_dvd_of_dvd hvk)
      have hr_sqf := isOddSqf_mul hu_sqf hv_sqf huv_cop
      have hrm_le : (u * v) * (k / v) ≤ z := by rw [mul_assoc, hvm]; exact huk_le
      have hr_le : u * v ≤ z := (Nat.le_mul_of_pos_right _ (isOddSqf_pos hm_sqf)).trans hrm_le
      have hm_le : k / v ≤ z := (Nat.div_le_self k v).trans hkz
      refine ⟨⟨u * v, k / v⟩, ?_, ?_⟩
      · simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, mem_oddSqfSet]
        exact ⟨⟨⟨isOddSqf_pos hr_sqf, hr_le, hr_sqf⟩, dvd_mul_right u v⟩,
          ⟨isOddSqf_pos hm_sqf, hm_le, hm_sqf⟩, hrm_le, hum_cop.mul_left hvm_cop⟩
      · simp [Nat.mul_div_cancel_left v hu_pos, hvm]
    · rintro ⟨r, m⟩ hrm
      simp only [P, Finset.mem_sigma, Finset.mem_filter, mem_oddSqfSet] at hrm
      obtain ⟨⟨⟨_, _, hr_sqf⟩, hur⟩, ⟨_, _, hm_sqf⟩, _, hrm_cop⟩ := hrm
      have hv_sqf := isOddSqf_of_dvd hr_sqf (Nat.div_dvd_of_dvd hur)
      have hmul : u * (r / u) = r := Nat.mul_div_cancel' hur
      have huv_cop : Nat.Coprime u (r / u) := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hr_sqf.2)).1
      have hvm_cop : Nat.Coprime (r / u) m := hrm_cop.coprime_dvd_left (Nat.div_dvd_of_dvd hur)
      have hμ_mul : μ r = μ u * μ (r / u) := by
        conv_lhs => rw [← hmul]
        exact ArithmeticFunction.IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius huv_cop
      have hg_mul1 : g d r = g d u * g d (r / u) := by
        conv_lhs => rw [← hmul]
        exact g_mul (isOddSqf_ne_zero hu_sqf) (isOddSqf_ne_zero hv_sqf) huv_cop
      have hg_mul2 : g d ((r / u) * m) = g d (r / u) * g d m :=
        g_mul (isOddSqf_ne_zero hv_sqf) (isOddSqf_ne_zero hm_sqf) hvm_cop
      dsimp only
      rw [hμ_mul, Int.cast_mul, hg_mul1, hg_mul2]
      ring
  change ∑ x ∈ P, ((μ x.1 : ℝ) * g d x.1 * g d x.2) / selbergS d z = _
  rw [hbij, Finset.sum_sigma]
  have h1K : 1 ∈ K := by
    simp only [K, Finset.mem_filter, mul_one, Nat.coprime_one_right_eq_true, and_true]
    exact ⟨one_mem_oddSqfSet hz, (mem_oddSqfSet.mp hu).2.1⟩
  rw [Finset.sum_eq_single 1]
  · simp [g_one]
  · intro k hk hk1
    have hpull : ∑ v ∈ k.divisors, ((μ u : ℝ) * g d u * g d k * (μ v : ℝ)) / selbergS d z =
        (((μ u : ℝ) * g d u * g d k) / selbergS d z) * ∑ v ∈ k.divisors, (μ v : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hpull]
    have hmob : ∑ v ∈ k.divisors, (μ v : ℤ) = 0 := by
      have hk0 : k ≠ 0 := isOddSqf_ne_zero (mem_oddSqfSet.mp (Finset.mem_filter.mp hk).1).2.2
      have hmz := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) k
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, if_neg hk1] at hmz
      rw [← hmz, Nat.sum_divisorsAntidiagonal (fun x y => μ x * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : k / v ≠ 0 := by
        have hvd := Nat.dvd_of_mem_divisors hv
        have hpos : 0 < k / v := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hvd)
          (Nat.pos_of_dvd_of_pos hvd (Nat.pos_of_ne_zero hk0))
        omega
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hv0]
    have hmobR : ∑ v ∈ k.divisors, (μ v : ℝ) = 0 := by exact_mod_cast hmob
    rw [hmobR, mul_zero]
  · intro hnot; exact (hnot h1K).elim

lemma selberg_quad_form {d z : ℕ} (hz : 1 ≤ z) :
    ∑ r1 ∈ oddSqfSet z, ∑ r2 ∈ oddSqfSet z,
      lam d z r1 * lam d z r2 * ((ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ)) =
      (selbergS d z)⁻¹ := by
  let U := oddSqfSet z
  have h1 : ∀ r1 ∈ U, ∀ r2 ∈ U,
      lam d z r1 * lam d z r2 * ((ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ)) =
        ∑ u ∈ U, if u ∣ r1 ∧ u ∣ r2 then
          h d u * (lam d z r1 * ((ω d r1 : ℝ) / r1)) * (lam d z r2 * ((ω d r2 : ℝ) / r2))
        else 0 := fun r1 hr1 r2 hr2 => by
    have h1s := (mem_oddSqfSet.mp hr1).2.2
    have h2s := (mem_oddSqfSet.mp hr2).2.2
    have hg_sqf := isOddSqf_of_dvd h1s (Nat.gcd_dvd_left r1 r2)
    rw [ω_div_lcm h1s h2s, ← sum_divisors_h hg_sqf, Finset.mul_sum, Finset.mul_sum]
    have hfilt : U.filter (fun u => u ∣ r1 ∧ u ∣ r2) = (Nat.gcd r1 r2).divisors := by
      ext u
      have hgne : Nat.gcd r1 r2 ≠ 0 := Nat.gcd_ne_zero_left (isOddSqf_ne_zero h1s)
      simp only [U, Finset.mem_filter, mem_oddSqfSet, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, hgne⟩
      · rintro ⟨⟨hu1, hu2⟩, _⟩
        have hu_sqf := isOddSqf_of_dvd h1s hu1
        exact ⟨⟨isOddSqf_pos hu_sqf, (Nat.le_of_dvd (isOddSqf_pos h1s) hu1).trans (mem_oddSqfSet.mp hr1).2.1,
          hu_sqf⟩, hu1, hu2⟩
    rw [← Finset.sum_filter, hfilt]
    refine Finset.sum_congr rfl fun u _ => by ring
  calc ∑ r1 ∈ U, ∑ r2 ∈ U,
        lam d z r1 * lam d z r2 * ((ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ))
      = ∑ r1 ∈ U, ∑ r2 ∈ U, ∑ u ∈ U,
          if u ∣ r1 ∧ u ∣ r2 then
            h d u * (lam d z r1 * ((ω d r1 : ℝ) / r1)) * (lam d z r2 * ((ω d r2 : ℝ) / r2))
          else 0 := Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun r2 hr2 => h1 r1 hr1 r2 hr2
    _ = ∑ u ∈ U, h d u *
          (∑ r ∈ U.filter (fun r => u ∣ r), lam d z r * ((ω d r : ℝ) / r)) ^ 2 := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext r2
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        by_cases h2 : u ∣ r2
        · rw [if_pos h2]
          refine Finset.sum_congr rfl fun r1 _ => ?_
          by_cases h1 : u ∣ r1
          · rw [if_pos ⟨h1, h2⟩, if_pos h1]; ring
          · rw [if_neg (fun h => h1 h.1), if_neg h1]
        · rw [if_neg h2, Finset.sum_eq_zero]
          intro r1 _
          rw [if_neg (fun h => h2 h.2)]
    _ = (selbergS d z)⁻¹ := by
        have hSpos : 0 < selbergS d z := selbergS_pos hz
        have hterm2 : ∀ u ∈ U,
            h d u * (∑ r ∈ U.filter (fun r => u ∣ r), lam d z r * ((ω d r : ℝ) / r)) ^ 2 =
              g d u / (selbergS d z) ^ 2 := fun u hu => by
          have hu_sqf := (mem_oddSqfSet.mp hu).2.2
          have hμ2 : (μ u : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hu_sqf.2
          have hgu : g d u ≠ 0 := (g_pos hu_sqf).ne'
          rw [selberg_Y hz hu, h_eq_inv_g]
          field_simp
          nlinarith [hμ2]
        rw [Finset.sum_congr rfl hterm2, ← Finset.sum_div]
        change selbergS d z / (selbergS d z) ^ 2 = (selbergS d z)⁻¹
        have hS : selbergS d z ≠ 0 := hSpos.ne'
        field_simp

def twins (d X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m => m.Prime ∧ (m + d).Prime)

lemma selberg_twins_le {d X z : ℕ} (hz : 1 ≤ z) :
    ((twins d X).card : ℝ) ≤ (z : ℝ) + (X : ℝ) / selbergS d z + (z : ℝ) ^ 4 := by
  let U := oddSqfSet z
  let w (m : ℕ) : ℝ := ∑ r ∈ U.filter (fun r => r ∣ m * (m + d)), lam d z r
  -- Step 1: twins count ≤ z + ∑_{m=1}^X w(m)^2
  have hcount : ((twins d X).card : ℝ) ≤ (z : ℝ) + ∑ m ∈ Finset.Icc 1 X, w m ^ 2 := by
    have hsplit : (twins d X).card ≤ z + ((twins d X).filter (fun m => z < m)).card := by
      have hsub : twins d X ⊆ Finset.Icc 1 z ∪ (twins d X).filter (fun m => z < m) := fun m hm => by
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter]
        by_cases hmz : m ≤ z
        · exact Or.inl ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, hmz⟩
        · exact Or.inr ⟨hm, by omega⟩
      have hc := Finset.card_le_card hsub
      have hu := Finset.card_union_le (Finset.Icc 1 z) ((twins d X).filter (fun m => z < m))
      simp only [Nat.card_Icc] at hu
      omega
    have hcast : ((twins d X).card : ℝ) ≤ (z : ℝ) + (((twins d X).filter (fun m => z < m)).card : ℝ) := by
      exact_mod_cast hsplit
    refine hcast.trans (add_le_add le_rfl ?_)
    have hsub2 : (twins d X).filter (fun m => z < m) ⊆ Finset.Icc 1 X := fun m hm =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    calc (((twins d X).filter (fun m => z < m)).card : ℝ)
        = ∑ _m ∈ (twins d X).filter (fun m => z < m), (1 : ℝ) := by simp
      _ = ∑ m ∈ (twins d X).filter (fun m => z < m), w m ^ 2 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [Finset.mem_filter, twins] at hm
          obtain ⟨⟨_, hmp, hmdp⟩, hzm⟩ := hm
          have hfilt1 : U.filter (fun r => r ∣ m * (m + d)) = {1} := by
            ext r
            simp only [U, Finset.mem_filter, mem_oddSqfSet, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hr1, hrz, _⟩, hrd⟩
              by_contra hr_ne1
              obtain ⟨q, hqp, hqr⟩ := Nat.exists_prime_and_dvd hr_ne1
              have hqle : q ≤ z := (Nat.le_of_dvd (by omega) hqr).trans hrz
              rcases hqp.dvd_mul.mp (hqr.trans hrd) with hqm | hqmd
              · have := (Nat.prime_dvd_prime_iff_eq hqp hmp).mp hqm; omega
              · have := (Nat.prime_dvd_prime_iff_eq hqp hmdp).mp hqmd; omega
            · rintro rfl
              exact ⟨⟨le_rfl, hz, isOddSqf_one⟩, one_dvd _⟩
          change (1 : ℝ) = (∑ r ∈ U.filter (fun r => r ∣ m * (m + d)), lam d z r) ^ 2
          rw [hfilt1, Finset.sum_singleton, lam_one hz, one_pow]
      _ ≤ ∑ m ∈ Finset.Icc 1 X, w m ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => sq_nonneg _)
  -- Step 2: Expand ∑ w(m)^2 = ∑_{r1, r2 ∈ U} lam r1 * lam r2 * (badSet d X (lcm r1 r2)).card
  have hexp : ∑ m ∈ Finset.Icc 1 X, w m ^ 2 =
      ∑ r1 ∈ U, ∑ r2 ∈ U, lam d z r1 * lam d z r2 * ((badSet d X (Nat.lcm r1 r2)).card : ℝ) := by
    have hsq : ∀ m, w m ^ 2 =
        ∑ r1 ∈ U, ∑ r2 ∈ U, if Nat.lcm r1 r2 ∣ m * (m + d) then lam d z r1 * lam d z r2 else 0 := fun m => by
      dsimp only [w]
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      by_cases h1 : r1 ∣ m * (m + d)
      · rw [if_pos h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r2 _ => ?_
        by_cases h2 : r2 ∣ m * (m + d)
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun hl => h2 ((Nat.dvd_lcm_right r1 r2).trans hl))]
      · rw [if_neg h1, Finset.sum_eq_zero]
        intro r2 _
        rw [if_neg (fun hl => h1 ((Nat.dvd_lcm_left r1 r2).trans hl))]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  -- Step 3: Split into main term X / S and error term ≤ z^4
  have herr : ∑ r1 ∈ U, ∑ r2 ∈ U,
        lam d z r1 * lam d z r2 * ((badSet d X (Nat.lcm r1 r2)).card : ℝ) -
      (X : ℝ) / selbergS d z ≤ (z : ℝ) ^ 4 := by
    have hmain : (X : ℝ) / selbergS d z =
        ∑ r1 ∈ U, ∑ r2 ∈ U,
          lam d z r1 * lam d z r2 * ((ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ) * (X : ℝ)) := by
      rw [div_eq_mul_inv, ← selberg_quad_form (d := d) hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r2 _ => by ring
    rw [hmain, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    have hbound : ∀ r1 ∈ U, ∀ r2 ∈ U,
        lam d z r1 * lam d z r2 * ((badSet d X (Nat.lcm r1 r2)).card : ℝ) -
          lam d z r1 * lam d z r2 * ((ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ) * (X : ℝ)) ≤
          (z : ℝ) * (z : ℝ) := fun r1 hr1 r2 hr2 => by
      have h1s := (mem_oddSqfSet.mp hr1).2.2
      have h2s := (mem_oddSqfSet.mp hr2).2.2
      have hlcm := isOddSqf_lcm h1s h2s
      have hdiff_eq : lam d z r1 * lam d z r2 * ((badSet d X (Nat.lcm r1 r2)).card : ℝ) -
          lam d z r1 * lam d z r2 * ((ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ) * (X : ℝ)) =
          lam d z r1 * lam d z r2 *
            (((badSet d X (Nat.lcm r1 r2)).card : ℝ) - (ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ) * (X : ℝ)) := by ring
      rw [hdiff_eq]
      have habs : |lam d z r1 * lam d z r2 *
          (((badSet d X (Nat.lcm r1 r2)).card : ℝ) - (ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ) * (X : ℝ))| ≤
          (ω d (Nat.lcm r1 r2) : ℝ) := by
        rw [abs_mul, abs_mul]
        have hl1 := abs_lam_le_one (d := d) hz hr1
        have hl2 := abs_lam_le_one (d := d) hz hr2
        have hba := badSet_card_approx (d := d) (X := X) hlcm
        have hprod1 : |lam d z r1| * |lam d z r2| ≤ 1 := by nlinarith [abs_nonneg (lam d z r1), abs_nonneg (lam d z r2)]
        calc |lam d z r1| * |lam d z r2| *
              |((badSet d X (Nat.lcm r1 r2)).card : ℝ) - (ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ) * (X : ℝ)|
            ≤ 1 * (ω d (Nat.lcm r1 r2) : ℝ) := mul_le_mul hprod1 hba (abs_nonneg _) zero_le_one
          _ = (ω d (Nat.lcm r1 r2) : ℝ) := one_mul _
      have hω_le : (ω d (Nat.lcm r1 r2) : ℝ) ≤ (z : ℝ) * (z : ℝ) := by
        have hle1 : Nat.lcm r1 r2 ≤ r1 * r2 := by
          have := Nat.gcd_mul_lcm r1 r2
          have hgpos : 0 < Nat.gcd r1 r2 := Nat.gcd_pos_of_pos_left r2 (isOddSqf_pos h1s)
          nlinarith
        have hle2 : ω d (Nat.lcm r1 r2) ≤ z * z :=
          (ω_le_self hlcm).trans (hle1.trans (Nat.mul_le_mul (mem_oddSqfSet.mp hr1).2.1 (mem_oddSqfSet.mp hr2).2.1))
        exact_mod_cast hle2
      exact (le_abs_self _).trans (habs.trans hω_le)
    calc ∑ r1 ∈ U, ∑ r2 ∈ U,
          (lam d z r1 * lam d z r2 * ((badSet d X (Nat.lcm r1 r2)).card : ℝ) -
            lam d z r1 * lam d z r2 * ((ω d (Nat.lcm r1 r2) : ℝ) / (Nat.lcm r1 r2 : ℝ) * (X : ℝ)))
        ≤ ∑ _r1 ∈ U, ∑ _r2 ∈ U, ((z : ℝ) * (z : ℝ)) :=
          Finset.sum_le_sum fun r1 hr1 => Finset.sum_le_sum fun r2 hr2 => hbound r1 hr1 r2 hr2
      _ = (U.card : ℝ) * ((U.card : ℝ) * ((z : ℝ) * (z : ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ (z : ℝ) * ((z : ℝ) * ((z : ℝ) * (z : ℝ))) := by
          have hUcard : (U.card : ℝ) ≤ (z : ℝ) := by
            have : U.card ≤ z := (Finset.card_filter_le _ _).trans (by simp)
            exact_mod_cast this
          have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
          have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
          have hU2 : (U.card : ℝ) * (U.card : ℝ) ≤ (z : ℝ) * (z : ℝ) :=
            mul_le_mul hUcard hUcard hU0 hz0
          have hz2 : (0 : ℝ) ≤ (z : ℝ) * (z : ℝ) := mul_nonneg hz0 hz0
          nlinarith
      _ = (z : ℝ) ^ 4 := by ring
  linarith [hcount, hexp, herr]

-- Part 5a: Lower bound on selbergS d z
lemma harmonic_two_pow_ge (r : ℕ) :
    (1 : ℝ) + (r : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / ((k : ℝ) + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.range (2 ^ (r + 1)) =
        Finset.range (2 ^ r) ∪ Finset.Ico (2 ^ r) (2 ^ (r + 1)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (2 ^ r)) (Finset.Ico (2 ^ r) (2 ^ (r + 1))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((k : ℝ) + 1) := by
      have hterm : ∀ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)),
          (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((k : ℝ) + 1) := fun k hk => by
        rw [Finset.mem_Ico] at hk
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (show k + 1 ≤ 2 ^ (r + 1) by omega)
      calc (1 : ℝ) / 2
          = ((Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1))).card : ℝ) * ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
            rw [Nat.card_Ico, show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ]; omega]
            push_cast [pow_succ]; field_simp
        _ = ∑ _k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1)), (1 : ℝ) / ((k : ℝ) + 1) :=
            Finset.sum_le_sum hterm
    push_cast; linarith

lemma geom_pair_bound {q : ℕ} (hq : 3 ≤ q) (B : ℕ) :
    ∑ e ∈ ((Finset.range (B + 1)) ×ˢ (Finset.range (B + 1))).erase (0, 0),
      ((1 : ℝ) / (q : ℝ)) ^ (e.1 + e.2) ≤ 2 / ((q : ℝ) - 2) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  let S := Finset.range (B + 1)
  have hmem0 : (0, 0) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have herase : ∑ e ∈ (S ×ˢ S).erase (0, 0), ((1 : ℝ) / (q : ℝ)) ^ (e.1 + e.2) =
      (∑ e ∈ S ×ˢ S, ((1 : ℝ) / (q : ℝ)) ^ (e.1 + e.2)) - 1 := by
    have hadd := Finset.add_sum_erase (S ×ˢ S) (fun e : ℕ × ℕ => ((1 : ℝ) / (q : ℝ)) ^ (e.1 + e.2)) hmem0
    simp only [add_zero, pow_zero] at hadd; linarith
  have hprod : ∑ e ∈ S ×ˢ S, ((1 : ℝ) / (q : ℝ)) ^ (e.1 + e.2) =
      (∑ i ∈ S, ((1 : ℝ) / (q : ℝ)) ^ i) ^ 2 := by
    rw [Finset.sum_product, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
  have hgeom : ∑ i ∈ S, ((1 : ℝ) / (q : ℝ)) ^ i ≤ (q : ℝ) / ((q : ℝ) - 1) := by
    have hne : (1 : ℝ) / (q : ℝ) ≠ 1 := by
      intro h; have : (1 : ℝ) = q := (div_eq_one_iff_eq (by linarith)).mp h; linarith
    rw [geom_sum_eq hne]
    have hpow : (0 : ℝ) ≤ ((1 : ℝ) / (q : ℝ)) ^ (B + 1) := by positivity
    have hden : (1 : ℝ) / (q : ℝ) - 1 = -(((q : ℝ) - 1) / (q : ℝ)) := by field_simp; ring
    have hnum : ((1 : ℝ) / (q : ℝ)) ^ (B + 1) - 1 = -(1 - ((1 : ℝ) / (q : ℝ)) ^ (B + 1)) := by ring
    rw [hnum, hden, neg_div_neg_eq]
    have h1 : 1 - ((1 : ℝ) / (q : ℝ)) ^ (B + 1) ≤ 1 := by linarith
    have hpos : (0 : ℝ) < ((q : ℝ) - 1) / (q : ℝ) := div_pos (by linarith) (by linarith)
    calc (1 - ((1 : ℝ) / (q : ℝ)) ^ (B + 1)) / (((q : ℝ) - 1) / (q : ℝ))
        ≤ 1 / (((q : ℝ) - 1) / (q : ℝ)) := div_le_div_of_nonneg_right h1 hpos.le
      _ = (q : ℝ) / ((q : ℝ) - 1) := by field_simp
  have hsum_nn : 0 ≤ ∑ i ∈ S, ((1 : ℝ) / (q : ℝ)) ^ i := Finset.sum_nonneg fun _ _ => by positivity
  have hsq : (∑ i ∈ S, ((1 : ℝ) / (q : ℝ)) ^ i) ^ 2 ≤ ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 :=
    sq_le_sq' (by linarith [div_pos (show (0 : ℝ) < q by linarith) (show (0 : ℝ) < q - 1 by linarith)]) hgeom
  have halg : ((q : ℝ) / ((q : ℝ) - 1)) ^ 2 - 1 ≤ 2 / ((q : ℝ) - 2) := by
    have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
    rw [div_pow, ← sub_nonneg]
    have heq : 2 / ((q : ℝ) - 2) - ((q : ℝ) ^ 2 / ((q : ℝ) - 1) ^ 2 - 1) =
        ((q : ℝ) - 2) * 0 + (q : ℝ) / (((q : ℝ) - 1) ^ 2 * ((q : ℝ) - 2)) := by
      field_simp; ring
    rw [heq]; positivity
  linarith

def rad (n : ℕ) : ℕ := ∏ q ∈ n.primeFactors, q

lemma rad_dvd {n : ℕ} (hn : n ≠ 0) : rad n ∣ n := by
  unfold rad
  have h := Nat.prod_factorization_pow_eq_self hn
  conv_rhs => rw [← h, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_dvd_prod_of_dvd (fun q => q) (fun q => q ^ n.factorization q) fun q hq => ?_
  have hpos : 0 < n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq))
  exact dvd_pow_self q (by omega)

lemma rad_primeFactors {n : ℕ} (hn : n ≠ 0) : (rad n).primeFactors = n.primeFactors := by
  ext q
  simp only [Nat.mem_primeFactors, ne_eq]
  have hrad0 : rad n ≠ 0 := by
    intro h0; exact hn (eq_zero_of_zero_dvd (h0 ▸ rad_dvd hn))
  constructor
  · rintro ⟨hq, hqd, _⟩
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqd
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
    exact ⟨hq, heq ▸ Nat.dvd_of_mem_primeFactors hp, hn⟩
  · rintro ⟨hq, hqn, _⟩
    exact ⟨hq, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩), hrad0⟩

lemma rad_isOddSqf {n : ℕ} (hn : n ≠ 0) (hodd : Odd n) : IsOddSqf (rad n) := by
  refine ⟨hodd.of_dvd_nat (rad_dvd hn), Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_⟩
  have hpd : p ∣ rad n := dvd_trans (dvd_mul_right p p) hpp
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
  subst hpeq
  have hmul : rad n = p * ∏ r ∈ n.primeFactors.erase p, r := (Finset.mul_prod_erase _ _ hq).symm
  rw [hmul] at hpp
  have hrest : p ∣ ∏ r ∈ n.primeFactors.erase p, r := (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
  obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hrest
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
  exact (Finset.ne_of_mem_erase hr) ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm

lemma fac_le_self {a q : ℕ} (ha : a ≠ 0) : a.factorization q ≤ a := by
  by_cases hq : q ∈ a.primeFactors
  · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpow : q ^ a.factorization q ∣ a := Nat.ordProj_dvd a q
    have hle1 : a.factorization q < 2 ^ a.factorization q := Nat.lt_two_pow_self
    have hle2 : 2 ^ a.factorization q ≤ q ^ a.factorization q := Nat.pow_le_pow_left hqp.two_le _
    have hle3 : q ^ a.factorization q ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hpow
    omega
  · have : a.factorization q = 0 := by
      by_contra h0
      exact hq (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr h0)
    omega

lemma selbergS_ge_sq_sum {d M z : ℕ} (hM : M * M ≤ z) :
    (∑ a ∈ (Finset.Icc 1 M).filter (fun a => Nat.Coprime a (2 * d)), (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      selbergS d z := by
  let A := (Finset.Icc 1 M).filter (fun a => Nat.Coprime a (2 * d))
  have hsq : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 =
      ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
    rw [sq, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by push_cast; ring
  rw [hsq]
  have hmaps : ∀ x ∈ A ×ˢ A, rad (x.1 * x.2) ∈ oddSqfSet z := fun x hx => by
    simp only [A, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨⟨⟨ha1, haM⟩, ha_cop⟩, ⟨hb1, hbM⟩, hb_cop⟩ := hx
    have hab_pos : 0 < x.1 * x.2 := Nat.mul_pos (by omega) (by omega)
    have hodd : Odd (x.1 * x.2) := by
      have hc2 : Nat.Coprime (x.1 * x.2) 2 := (ha_cop.mul_left hb_cop).coprime_dvd_right (dvd_mul_right 2 d)
      exact Nat.odd_iff.mpr (by have := Nat.coprime_two_right.mp hc2; exact Nat.odd_iff.mp this)
    have hrad_sqf := rad_isOddSqf hab_pos.ne' hodd
    have hrad_le : rad (x.1 * x.2) ≤ z :=
      (Nat.le_of_dvd hab_pos (rad_dvd hab_pos.ne')).trans ((Nat.mul_le_mul haM hbM).trans hM)
    exact mem_oddSqfSet.mpr ⟨isOddSqf_pos hrad_sqf, hrad_le, hrad_sqf⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu_sqf := (mem_oddSqfSet.mp hu).2.2
  by_cases hcop_ud : Nat.Coprime u d
  · let F := (A ×ˢ A).filter (fun x => rad (x.1 * x.2) = u)
    let E := ((Finset.range (z + 1)) ×ˢ (Finset.range (z + 1))).erase (0, 0)
    let φ : ℕ × ℕ → (q : u.primeFactors) → ℕ × ℕ := fun x q => (x.1.factorization q.1, x.2.factorization q.1)
    have hφ_mem : ∀ x ∈ F, φ x ∈ Fintype.piFinset (fun _ : u.primeFactors => E) := fun x hx => by
      simp only [F, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨⟨⟨⟨ha1, haM⟩, _⟩, ⟨hb1, hbM⟩, _⟩, hrad⟩ := hx
      have ha_le : x.1 ≤ z := by nlinarith
      have hb_le : x.2 ≤ z := by nlinarith
      rw [Fintype.mem_piFinset]
      intro ⟨q, hq⟩
      simp only [E, Finset.mem_erase, Finset.mem_product, Finset.mem_range, ne_eq]
      have hqab : q ∈ (x.1 * x.2).primeFactors := by
        rw [← rad_primeFactors (by positivity), hrad]; exact hq
      have hne0 : (x.1 * x.2).factorization q ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hqab)
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply] at hne0
      exact ⟨fun h => by dsimp only [φ] at h; rw [Prod.mk.injEq] at h; omega,
        Nat.lt_succ_of_le ((fac_le_self (by omega)).trans ha_le),
        Nat.lt_succ_of_le ((fac_le_self (by omega)).trans hb_le)⟩
    have hφ_inj : Set.InjOn φ F := by
      intro x hx y hy heq
      simp only [Finset.mem_coe, F, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx hy
      have hx10 : x.1 ≠ 0 := by omega
      have hx20 : x.2 ≠ 0 := by omega
      have hy10 : y.1 ≠ 0 := by omega
      have hy20 : y.2 ≠ 0 := by omega
      have hx_pf : (x.1 * x.2).primeFactors = u.primeFactors := by
        rw [← rad_primeFactors (Nat.mul_ne_zero hx10 hx20), hx.2]
      have hy_pf : (y.1 * y.2).primeFactors = u.primeFactors := by
        rw [← rad_primeFactors (Nat.mul_ne_zero hy10 hy20), hy.2]
      have hfac1 : x.1.factorization = y.1.factorization := by
        ext q
        by_cases hq : q ∈ u.primeFactors
        · exact congrArg Prod.fst (congrFun heq ⟨q, hq⟩)
        · have hx0 : (x.1 * x.2).factorization q = 0 := by
            by_contra h; exact hq (hx_pf ▸ Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr h)
          have hy0 : (y.1 * y.2).factorization q = 0 := by
            by_contra h; exact hq (hy_pf ▸ Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr h)
          rw [Nat.factorization_mul hx10 hx20, Finsupp.add_apply] at hx0
          rw [Nat.factorization_mul hy10 hy20, Finsupp.add_apply] at hy0; omega
      have hfac2 : x.2.factorization = y.2.factorization := by
        ext q
        by_cases hq : q ∈ u.primeFactors
        · exact congrArg Prod.snd (congrFun heq ⟨q, hq⟩)
        · have hx0 : (x.1 * x.2).factorization q = 0 := by
            by_contra h; exact hq (hx_pf ▸ Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr h)
          have hy0 : (y.1 * y.2).factorization q = 0 := by
            by_contra h; exact hq (hy_pf ▸ Nat.support_factorization _ ▸ Finsupp.mem_support_iff.mpr h)
          rw [Nat.factorization_mul hx10 hx20, Finsupp.add_apply] at hx0
          rw [Nat.factorization_mul hy10 hy20, Finsupp.add_apply] at hy0; omega
      exact Prod.ext (Nat.eq_of_factorization_eq hx10 hy10 (fun q => congrFun (congrArg DFunLike.coe hfac1) q))
        (Nat.eq_of_factorization_eq hx20 hy20 (fun q => congrFun (congrArg DFunLike.coe hfac2) q))
    have hterm : ∀ x ∈ F, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) =
        ∏ q : u.primeFactors, ((1 : ℝ) / (q.1 : ℝ)) ^ ((φ x q).1 + (φ x q).2) := fun x hx => by
      simp only [F, A, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      have hx10 : x.1 ≠ 0 := by omega
      have hx20 : x.2 ≠ 0 := by omega
      have hab0 : x.1 * x.2 ≠ 0 := Nat.mul_ne_zero hx10 hx20
      have hpf : (x.1 * x.2).primeFactors = u.primeFactors := by
        rw [← rad_primeFactors hab0, hx.2]
      have hprod_nat : x.1 * x.2 = ∏ q : u.primeFactors, q.1 ^ ((φ x q).1 + (φ x q).2) := by
        have h := (Nat.prod_factorization_pow_eq_self hab0).symm
        rw [Finsupp.prod, Nat.support_factorization, hpf] at h
        rw [h, ← Finset.prod_attach u.primeFactors]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [Nat.factorization_mul hx10 hx20, Finsupp.add_apply]
      rw [hprod_nat, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [Nat.cast_pow, ← inv_pow, one_div]
    calc ∑ x ∈ F, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)
        = ∑ x ∈ F, ∏ q : u.primeFactors, ((1 : ℝ) / (q.1 : ℝ)) ^ ((φ x q).1 + (φ x q).2) :=
          Finset.sum_congr rfl hterm
      _ = ∑ f ∈ F.image φ, ∏ q : u.primeFactors, ((1 : ℝ) / (q.1 : ℝ)) ^ ((f q).1 + (f q).2) :=
          (Finset.sum_image (f := fun f : (q : u.primeFactors) → ℕ × ℕ =>
            ∏ q : u.primeFactors, ((1 : ℝ) / (q.1 : ℝ)) ^ ((f q).1 + (f q).2)) hφ_inj).symm
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : u.primeFactors => E),
            ∏ q : u.primeFactors, ((1 : ℝ) / (q.1 : ℝ)) ^ ((f q).1 + (f q).2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
          intro f hf; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf; exact hφ_mem x hx
      _ = ∏ q : u.primeFactors, ∑ e ∈ E, ((1 : ℝ) / (q.1 : ℝ)) ^ (e.1 + e.2) := by
          rw [Finset.prod_univ_sum]
      _ ≤ ∏ q : u.primeFactors, (2 : ℝ) / ((q.1 : ℝ) - 2) := by
          refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun q _ => ?_
          exact geom_pair_bound (three_le_of_mem_primeFactors hu_sqf q.2) z
      _ = g d u := by
          unfold g
          rw [← Finset.prod_attach u.primeFactors]
          refine Finset.prod_congr rfl fun q _ => ?_
          have hndvd : ¬ q.1 ∣ d := by
            intro hdvd
            have hq_dvd_u := Nat.dvd_of_mem_primeFactors q.2
            have h1 : q.1 ∣ 1 := hcop_ud.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_u hdvd
            exact (Nat.prime_of_mem_primeFactors q.2).not_dvd_one h1
          simp [hndvd]
  · rw [Finset.sum_eq_zero]
    · exact (g_pos hu_sqf).le
    · intro x hx
      simp only [A, Finset.mem_filter, Finset.mem_product] at hx
      exfalso; apply hcop_ud
      have hcop_ab : Nat.Coprime (x.1 * x.2) d :=
        (hx.1.1.2.mul_left hx.1.2.2).coprime_dvd_right (dvd_mul_left d 2)
      rw [← hx.2]
      exact hcop_ab.coprime_dvd_left (rad_dvd (by
        have h1 := (Finset.mem_Icc.mp hx.1.1.1).1
        have h2 := (Finset.mem_Icc.mp hx.1.2.1).1
        positivity))

lemma selbergS_lower_bound {d r M z : ℕ} (hd : 1 ≤ d) (hrM : 2 * d * 2 ^ r ≤ M) (hMz : M * M ≤ z) :
    (r : ℝ) ^ 2 / (16 * (d : ℝ) ^ 2) ≤ selbergS d z := by
  let A := (Finset.Icc 1 M).filter (fun a => Nat.Coprime a (2 * d))
  let f : ℕ → ℕ := fun k => 2 * d * k + 1
  have hfinj : Set.InjOn f (Finset.range (2 ^ r)) := by
    intro k1 _ k2 _ h; dsimp only [f] at h; nlinarith
  have hfsub : (Finset.range (2 ^ r)).image f ⊆ A := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_range] at hk
    simp only [A, Finset.mem_filter, Finset.mem_Icc, f]
    refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd1 : Nat.gcd (2 * d * k + 1) (2 * d) ∣ 1 := by
      have h1 : Nat.gcd (2 * d * k + 1) (2 * d) ∣ 2 * d * k + 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (2 * d * k + 1) (2 * d) ∣ 2 * d * k := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) k
      exact (Nat.dvd_add_right h2).mp h1
    exact Nat.dvd_one.mp hdvd1
  have hsum_ge : ((r : ℝ) / 2) / (2 * (d : ℝ)) ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdR : (0 : ℝ) < d := by linarith
    calc ((r : ℝ) / 2) / (2 * (d : ℝ))
        ≤ (1 + (r : ℝ) / 2) / (2 * (d : ℝ)) := by gcongr; linarith
      _ ≤ (∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / ((k : ℝ) + 1)) / (2 * (d : ℝ)) :=
          div_le_div_of_nonneg_right (harmonic_two_pow_ge r) (by positivity)
      _ = ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / (2 * (d : ℝ) * ((k : ℝ) + 1)) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by field_simp
      _ ≤ ∑ k ∈ Finset.range (2 ^ r), (1 : ℝ) / ((f k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine one_div_le_one_div_of_le (by simp [f]; positivity) ?_
          simp only [f]; push_cast; nlinarith
      _ = ∑ a ∈ (Finset.range (2 ^ r)).image f, (1 : ℝ) / (a : ℝ) :=
          (Finset.sum_image (f := fun a : ℕ => (1 : ℝ) / (a : ℝ)) hfinj).symm
      _ ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hfsub (fun _ _ _ => by positivity)
  have hsq : (((r : ℝ) / 2) / (2 * (d : ℝ))) ^ 2 ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    have hnn : 0 ≤ ((r : ℝ) / 2) / (2 * (d : ℝ)) := by positivity
    exact sq_le_sq' (by linarith) hsum_ge
  calc (r : ℝ) ^ 2 / (16 * (d : ℝ) ^ 2)
      = (((r : ℝ) / 2) / (2 * (d : ℝ))) ^ 2 := by ring
    _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 := hsq
    _ ≤ selbergS d z := selbergS_ge_sq_sum hMz

-- Part 5b: Chebyshev lower bound + final assembly
lemma primeCounting_lower_of_pow {r X : ℕ} (hr : 1 ≤ r) (hX2 : 2 ≤ X)
    (hXpow : X ≤ 2 ^ (20 * r)) (hXbig : 40 * r + 2 ≤ X) :
    (X : ℝ) / (40 * (r : ℝ)) ≤ (Nat.primeCounting X : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXR1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hXR1
  have hrR_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hlogX_le : Real.log (X : ℝ) ≤ (20 * (r : ℝ)) * Real.log 2 := by
    calc Real.log (X : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (20 * r)) := by
          refine Real.log_le_log (by linarith) ?_
          exact_mod_cast hXpow
      _ = (20 * (r : ℝ)) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hlogX1_le : Real.log ((X : ℝ) + 1) ≤ (X : ℝ) / 2 * Real.log 2 := by
    have hX1pow : X + 1 ≤ 2 ^ (20 * r + 1) := by
      have h1 : 1 ≤ 2 ^ (20 * r) := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have h1 : Real.log ((X : ℝ) + 1) ≤ ((20 * r + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log ((X : ℝ) + 1)
          ≤ Real.log ((2 : ℝ) ^ (20 * r + 1)) := by
            refine Real.log_le_log (by linarith) ?_
            exact_mod_cast hX1pow
        _ = ((20 * r + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have h2 : ((20 * r + 1 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
      have : ((40 * r + 2 : ℕ) : ℝ) ≤ X := by exact_mod_cast hXbig
      push_cast at this ⊢; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hlog2.le)
  have hcheb : ((X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) ≤
      (Nat.primeCounting X : ℝ) := Chebyshev.pi_ge X
  have hnum : (X : ℝ) / 2 * Real.log 2 ≤ (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) := by linarith
  have hstep : (X : ℝ) / (40 * (r : ℝ)) ≤
      ((X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) := by
    calc (X : ℝ) / (40 * (r : ℝ))
        = ((X : ℝ) / 2 * Real.log 2) / ((20 * (r : ℝ)) * Real.log 2) := by field_simp; ring
      _ ≤ ((X : ℝ) / 2 * Real.log 2) / Real.log (X : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogX_pos hlogX_le
      _ ≤ ((X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1)) / Real.log (X : ℝ) :=
          div_le_div_of_nonneg_right hnum hlogX_pos.le
  exact hstep.trans hcheb

lemma card_small_gaps_le {n X N : ℕ} (hN : 30 * N < Nat.primeCounting X) :
    ((Finset.Icc 1 (30 * N)).filter
      (fun i => Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) < n)).card ≤
      ∑ d ∈ Finset.Ico 1 n, (twins d X).card := by
  let S := (Finset.Icc 1 (30 * N)).filter
    (fun i => Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) < n)
  let T := (Finset.Ico 1 n).sigma (fun d => twins d X)
  let φ : ℕ → (_ : ℕ) × ℕ :=
    fun i => ⟨Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1), Nat.nth Nat.Prime (i - 1)⟩
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hmaps : Set.MapsTo φ S T := by
    intro i hi
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hi1, hi30⟩, hgap⟩ := hi
    have hlt_cnt : i < Nat.count Nat.Prime (X + 1) := by
      simpa [Nat.primeCounting, Nat.primeCounting'] using lt_of_le_of_lt hi30 hN
    have hpi_le : Nat.nth Nat.Prime i ≤ X :=
      Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hlt_cnt)
    have hlt_p : Nat.nth Nat.Prime (i - 1) < Nat.nth Nat.Prime i := hmono (by omega)
    have hp1 : Nat.Prime (Nat.nth Nat.Prime (i - 1)) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i - 1)
    have hp2 : Nat.Prime (Nat.nth Nat.Prime i) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hadd : Nat.nth Nat.Prime (i - 1) + (Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1)) =
        Nat.nth Nat.Prime i := by omega
    simp only [Finset.mem_coe, T, φ, Finset.mem_sigma, Finset.mem_Ico, twins, Finset.mem_filter,
      Finset.mem_Icc]
    exact ⟨⟨by omega, hgap⟩, ⟨⟨hp1.one_le, by omega⟩, hp1, hadd.symm ▸ hp2⟩⟩
  have hinj : Set.InjOn φ S := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hi hj
    have hsnd : Nat.nth Nat.Prime (i - 1) = Nat.nth Nat.Prime (j - 1) := by
      have := congrArg Sigma.snd heq; exact this
    have hsub : i - 1 = j - 1 := hmono.injective hsnd
    omega
  calc S.card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
    _ = ∑ d ∈ Finset.Ico 1 n, (twins d X).card := Finset.card_sigma _ _

end OMA.SieveA255679

theorem OMA.solution : OMA.R_oeis_a255679_R1.H1 := by
  intro n hn
  obtain ⟨r, hr_def⟩ : ∃ r, r = 25000 * n ^ 3 + 20 := ⟨_, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M, M = 2 * n * 2 ^ r := ⟨_, rfl⟩
  obtain ⟨z, hz_def⟩ : ∃ z, z = M ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, hX_def⟩ : ∃ X, X = z ^ 5 := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N, N = (Nat.primeCounting X - 1) / 30 := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := hn
  have hr_ge : 25000 ≤ r := by
    have : 1 ≤ n ^ 3 := one_le_pow₀ hn1
    omega
  have hr_pow : r < 2 ^ r := Nat.lt_two_pow_self
  have h2n_le : 2 * n ≤ 2 ^ r := by
    have h1 : 2 * n ≤ r := by
      have : n ≤ n ^ 3 := Nat.le_self_pow (by omega) n
      omega
    omega
  have hM_ge : 2 * n * r ≤ M := by
    rw [hM_def]; exact Nat.mul_le_mul_left (2 * n) hr_pow.le
  have hM_le : M ≤ 2 ^ (2 * r) := by
    calc M = 2 * n * 2 ^ r := hM_def
      _ ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) h2n_le
      _ = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
  have hz_ge_nr : 100000 * n * r ≤ z := by
    have h1 : (2 * n * r) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hM_ge 2
    have h2 : 100000 * n * r ≤ (2 * n * r) ^ 2 := by
      have : 25000 ≤ n * r := by nlinarith
      nlinarith
    rw [hz_def]; exact h2.trans h1
  have hz1 : 1 ≤ z := by nlinarith
  have hz_le : z ≤ 2 ^ (4 * r) := by
    calc z = M ^ 2 := hz_def
      _ ≤ (2 ^ (2 * r)) ^ 2 := Nat.pow_le_pow_left hM_le 2
      _ = 2 ^ (4 * r) := by rw [← pow_mul]; ring_nf
  have hX_pow : X ≤ 2 ^ (20 * r) := by
    calc X = z ^ 5 := hX_def
      _ ≤ (2 ^ (4 * r)) ^ 5 := Nat.pow_le_pow_left hz_le 5
      _ = 2 ^ (20 * r) := by rw [← pow_mul]; ring_nf
  have hX_big : 1240 * r ≤ X := by
    have h1 : z ≤ X := hX_def ▸ Nat.le_self_pow (by omega) z
    nlinarith
  have hpi : (X : ℝ) / (40 * (r : ℝ)) ≤ (Nat.primeCounting X : ℝ) :=
    OMA.SieveA255679.primeCounting_lower_of_pow (by omega) (by omega) hX_pow (by omega)
  have hpi31 : 31 ≤ Nat.primeCounting X := by
    have hR : (31 : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have h1 : (31 : ℝ) ≤ (X : ℝ) / (40 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hXR : (1240 * (r : ℝ)) ≤ (X : ℝ) := by exact_mod_cast hX_big
        linarith
      exact h1.trans hpi
    exact_mod_cast hR
  have hN_pos : 0 < N := by omega
  have h30N_lt : 30 * N < Nat.primeCounting X := by omega
  have hN_lower : (X : ℝ) / (1200 * (r : ℝ)) - 1 ≤ (N : ℝ) := by
    have hdiv : Nat.primeCounting X ≤ 30 * N + 30 := by omega
    have hdivR : (Nat.primeCounting X : ℝ) ≤ 30 * (N : ℝ) + 30 := by exact_mod_cast hdiv
    have h1 : (X : ℝ) / (40 * (r : ℝ)) ≤ 30 * (N : ℝ) + 30 := hpi.trans hdivR
    have h2 : (X : ℝ) / (1200 * (r : ℝ)) = ((X : ℝ) / (40 * (r : ℝ))) / 30 := by ring
    linarith
  refine ⟨N, hN_pos, ?_⟩
  have hcard_nat := OMA.SieveA255679.card_small_gaps_le (n := n) (X := X) (N := N) h30N_lt
  suffices hR : (((Finset.Icc 1 (30 * N)).filter
      (fun i => Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) < n)).card : ℝ) < (N : ℝ) by
    exact_mod_cast hR
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have hsum_le : (∑ d ∈ Finset.Ico 1 n, ((OMA.SieveA255679.twins d X).card : ℝ)) ≤
      (n : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4 + 16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2) := by
    have hterm : ∀ d ∈ Finset.Ico 1 n,
        ((OMA.SieveA255679.twins d X).card : ℝ) ≤
          (z : ℝ) + (z : ℝ) ^ 4 + 16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2 := fun d hd => by
      rw [Finset.mem_Ico] at hd
      have hS_lb : (r : ℝ) ^ 2 / (16 * (n : ℝ) ^ 2) ≤ OMA.SieveA255679.selbergS d z := by
        have h1 := OMA.SieveA255679.selbergS_lower_bound (d := d) (r := r) (M := M) (z := z)
          hd.1 (by rw [hM_def]; exact Nat.mul_le_mul_right (2 ^ r) (by omega)) (by rw [hz_def, sq])
        have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        have hd_le : (d : ℝ) ≤ n := by exact_mod_cast hd.2.le
        have h2 : (r : ℝ) ^ 2 / (16 * (n : ℝ) ^ 2) ≤ (r : ℝ) ^ 2 / (16 * (d : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        exact h2.trans h1
      have htw := OMA.SieveA255679.selberg_twins_le (d := d) (X := X) (z := z) hz1
      have hdiv_le : (X : ℝ) / OMA.SieveA255679.selbergS d z ≤
          16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2 := by
        calc (X : ℝ) / OMA.SieveA255679.selbergS d z
            ≤ (X : ℝ) / ((r : ℝ) ^ 2 / (16 * (n : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg X) (by positivity) hS_lb
          _ = 16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2 := by field_simp
      linarith
    calc ∑ d ∈ Finset.Ico 1 n, ((OMA.SieveA255679.twins d X).card : ℝ)
        ≤ ∑ _d ∈ Finset.Ico 1 n, ((z : ℝ) + (z : ℝ) ^ 4 + 16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Ico 1 n).card : ℝ) *
            ((z : ℝ) + (z : ℝ) ^ 4 + 16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4 + 16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Ico]; exact_mod_cast (show n - 1 ≤ n by omega)
  have hmain1 : (n : ℝ) * (16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2) ≤ (X : ℝ) / (1500 * (r : ℝ)) := by
    have hcoeff : 24000 * (n : ℝ) ^ 3 ≤ (r : ℝ) := by
      have : 24000 * n ^ 3 ≤ r := by omega
      exact_mod_cast this
    rw [show (n : ℝ) * (16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2) =
      (16 * (n : ℝ) ^ 3 * (X : ℝ)) / (r : ℝ) ^ 2 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hXnn : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have hmul : 24000 * (n : ℝ) ^ 3 * ((X : ℝ) * (r : ℝ)) ≤ (r : ℝ) * ((X : ℝ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    linarith
  have hmain2 : (n : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) + 1 < (X : ℝ) / (6000 * (r : ℝ)) := by
    have hXeq : (X : ℝ) = (z : ℝ) ^ 5 := by rw [hX_def]; push_cast; rfl
    have hz_gt : 24000 * (n : ℝ) * (r : ℝ) < (z : ℝ) := by
      have : 24000 * n * r < z := by nlinarith
      exact_mod_cast this
    have hz4_pos : (0 : ℝ) < (z : ℝ) ^ 4 := by positivity
    have hsmall : (n : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) + 1 ≤ 4 * (n : ℝ) * (z : ℝ) ^ 4 := by
      have hz_le4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by exact_mod_cast Nat.le_self_pow (by omega : 4 ≠ 0) z
      have h1_le : (1 : ℝ) ≤ (n : ℝ) * (z : ℝ) ^ 4 := by
        have : 1 ≤ n * z ^ 4 := Nat.mul_pos hn1 (pow_pos (by omega) 4)
        exact_mod_cast this
      have hnz : (n : ℝ) * (z : ℝ) ≤ (n : ℝ) * (z : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hz_le4 (by linarith)
      linarith
    have hbig : 4 * (n : ℝ) * (z : ℝ) ^ 4 < (X : ℝ) / (6000 * (r : ℝ)) := by
      rw [lt_div_iff₀ (by positivity), hXeq]
      have h1 : 4 * (n : ℝ) * (z : ℝ) ^ 4 * (6000 * (r : ℝ)) = (24000 * (n : ℝ) * (r : ℝ)) * (z : ℝ) ^ 4 := by ring
      have h2 : (z : ℝ) ^ 5 = (z : ℝ) * (z : ℝ) ^ 4 := by ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_right hz_gt hz4_pos
    linarith
  have hcardR : (((Finset.Icc 1 (30 * N)).filter
      (fun i => Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) < n)).card : ℝ) ≤
      ∑ d ∈ Finset.Ico 1 n, ((OMA.SieveA255679.twins d X).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hsplit : (X : ℝ) / (1500 * (r : ℝ)) + (X : ℝ) / (6000 * (r : ℝ)) =
      (X : ℝ) / (1200 * (r : ℝ)) := by ring
  have hdist : (n : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4 + 16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2) =
      (n : ℝ) * ((z : ℝ) + (z : ℝ) ^ 4) + (n : ℝ) * (16 * (n : ℝ) ^ 2 * (X : ℝ) / (r : ℝ) ^ 2) := by ring
  linarith
