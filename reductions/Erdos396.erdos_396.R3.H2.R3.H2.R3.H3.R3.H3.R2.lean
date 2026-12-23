import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

/-!
For Erdős 396, earlier reductions compare Kummer carries of the stripped
cofactor and align endpoints at small primes (including PR 55198).
Here the large-prime condition only tests moduli up to the square of the
exact prime power in a block entry. The small-prime condition specifies
the least exponent that suffices uniformly in the residue class of minus one.
-/

-- Credit: @HBreitkreutz

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2

open Finset

/-- For large primes the tests use only the first a digits of the cofactor
after removing its exact prime power. For small primes the exponent in the
alignment condition depends only on the length of the block. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      p ^ max (Nat.log p (k + 1) + 1) (padicValNat p (k + 1).factorial) ∣ n + 1) ∧
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p → ∀ a u : ℕ, 0 < a →
      n - i = p ^ a * u → ¬ p ∣ u →
      ∀ s : ℕ, 0 < s → s ≤ a → p ^ s ≤ 2 * (u % p ^ s)

/-- Exactly which powers of p make the residue class of -1 work uniformly
for this prime and block length. -/
def H2 : Prop :=
  ∀ k p e : ℕ, p.Prime →
    ((∀ n : ℕ, k < n → p ^ e ∣ n + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p n.centralBinom) ↔
      k + 1 < p ^ e ∧ padicValNat p (k + 1).factorial ≤ e)

lemma central_carry_count (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    padicValNat p n.centralBinom =
      ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.centralBinom, two_mul] using padicValNat_choose' (p := p) (n := n) (k := n) (b := b)
    (by simpa only [two_mul] using hb)

lemma valuation_eq_floor_sum (n p b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    padicValNat p n.centralBinom =
      ∑ j ∈ Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  rw [central_carry_count n p b hp hb]
  simp only [two_mul, Nat.add_div (pow_pos hp.pos _), Nat.add_sub_cancel_left, sum_boole,
    Nat.cast_id]

lemma scaled_remainder (A u D i : ℕ) (hD : 0 < D) (hi : i < A) :
    (A * u + i) % (A * D) = A * (u % D) + i := by
  have hr := Nat.mod_lt u hD
  have hlt : A * (u % D) + i < A * D := calc
    _ < A * (u % D) + A := Nat.add_lt_add_left hi _
    _ = A * (u % D + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ A * D := Nat.mul_le_mul_left _ hr
  have heq : A * u + i = (A * D) * (u / D) + (A * (u % D) + i) := by
    conv_lhs => arg 1; arg 2; rw [← Nat.mod_add_div u D]
    ring
  rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Appending the low digit block i gives carries at positions a+1 through
2a when all the listed residues of u occupy the upper half. -/
lemma cofactor_carries {p a u i n : ℕ} (hp : p.Prime) (hi : i < p ^ a)
    (hn : n = p ^ a * u + i)
    (high : ∀ s : ℕ, 0 < s → s ≤ a → p ^ s ≤ 2 * (u % p ^ s)) :
    a ≤ padicValNat p n.centralBinom := by
  let b := 2 * n + 2 * a + 1
  have hb : Nat.log p (2 * n) < b := by
    have := Nat.log_le_self p (2 * n)
    dsimp [b]
    omega
  rw [central_carry_count n p b hp hb]
  calc
    a = (Ico (a + 1) (2 * a + 1)).card := by rw [Nat.card_Ico]; omega
    _ ≤ _ := by
      apply card_le_card
      intro j hj
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
      let s := j - a
      have hs : 0 < s := by dsimp [s]; omega
      have hsa : s ≤ a := by dsimp [s]; omega
      have hjs : j = a + s := by dsimp [s]; omega
      rw [hjs, pow_add, hn, scaled_remainder _ _ _ _ (pow_pos hp.pos s) hi]
      have h := Nat.mul_le_mul_left (p ^ a) (high s hs hsa)
      nlinarith only [h, Nat.zero_le i]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3.H3 := by
  intro witnesses localCriterion _ _ boundSum _ k
  obtain ⟨n, hkn, smallPrimes, largePrimes⟩ := witnesses k
  refine ⟨n, hkn, ?_⟩
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [← valuation_eq_floor_sum n p _ hp (Nat.lt_succ_of_le (Nat.log_le_self _ _))]
  by_cases small : p ≤ k + 1
  · let e := max (Nat.log p (k + 1) + 1) (padicValNat p (k + 1).factorial)
    have he : k + 1 < p ^ e := Nat.lt_pow_of_log_lt hp.one_lt
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    exact (localCriterion k p e hp).mpr ⟨he, le_max_right _ _⟩ n hkn (smallPrimes p hp small)
  · have big : k + 1 < p := by omega
    apply boundSum k n p _ hp hkn big
    intro i hi
    let a := padicValNat p (n - i)
    change a ≤ _
    rcases Nat.eq_zero_or_pos a with ha | ha
    · omega
    obtain ⟨u, hu⟩ : p ^ a ∣ n - i := pow_padicValNat_dvd
    have hunit : ¬ p ∣ u := by
      intro h
      apply pow_succ_padicValNat_not_dvd (p := p) (n := n - i) (by omega)
      change p ^ (a + 1) ∣ n - i
      rw [hu, pow_succ]
      exact Nat.mul_dvd_mul_left _ h
    have hpa : p ≤ p ^ a := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos ha : p ^ 1 ≤ p ^ a)
    apply cofactor_carries hp (lt_of_lt_of_le (by omega : i < p) hpa)
      (show n = p ^ a * u + i by rw [← hu]; omega)
    exact largePrimes i hi p hp big a u ha hu hunit

/-
For every length and any H, a fixed polynomial gives aligned blocks
whose full prime-power factors q satisfy q^H ≤ n. Section CarrySieve
counts parameters at which primes below a power of n pass the valuation test. The construction adapts Balog and Wooley, On strings
of consecutive integers with no large prime factors (1998). Each large
prime occurs in just one cyclotomic factor, which bounds its entire power.
-/

namespace SmoothBlocks

open Finset Polynomial

lemma value_pos {z : ℕ} (hz : 1 < z) (d : ℕ) :
    0 < ((cyclotomic d ℤ).eval (z : ℤ)).natAbs := by
  apply Int.natAbs_pos.mpr
  exact (cyclotomic_pos' d (show (1 : ℤ) < z by exact_mod_cast hz)).ne'

lemma values_product {z D : ℕ} (hz : 1 < z) (hD : 0 < D) :
    ∏ d ∈ D.divisors, ((cyclotomic d ℤ).eval (z : ℤ)).natAbs = z ^ D - 1 := by
  have h := congrArg (eval (z : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hD ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
  have habs := congrArg Int.natAbsHom h
  have hpos : 1 ≤ z ^ D := Nat.one_le_pow _ _ (by omega)
  simpa only [map_prod, Int.natAbsHom_apply, ← Int.natCast_pow, ← Int.natCast_one,
    ← Int.natCast_sub hpos, Int.natAbs_natCast] using habs

lemma index_of_prime {p D z d : ℕ} (hp : p.Prime) (hlarge : D < p)
    (hm : d ∈ D.divisors) (h : p ∣ ((cyclotomic d ℤ).eval (z : ℤ)).natAbs) :
    d = orderOf (z : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hDpos := (Nat.mem_divisors.mp hm).2
  have hdpos := Nat.pos_of_mem_divisors hm
  have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero hDpos) (Nat.dvd_of_mem_divisors hm)
  let : NeZero (d : ZMod p) := ⟨by
    intro zero
    have hdiv := (ZMod.natCast_eq_zero_iff d p).mp zero
    have := Nat.le_of_dvd hdpos hdiv
    omega⟩
  have hint : (p : ℤ) ∣ (cyclotomic d ℤ).eval (z : ℤ) :=
    Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using h)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hint
  have heval := cyclotomic.eval_apply (z : ℤ) d (Int.castRingHom (ZMod p))
  have hroot : (cyclotomic d (ZMod p)).IsRoot (z : ZMod p) := by
    simpa using heval.trans zero
  exact (isRoot_cyclotomic_iff.mp hroot).eq_orderOf

lemma value_upper {z : ℕ} (hz : 1 < z) (d : ℕ) :
    ((cyclotomic d ℤ).eval (z : ℤ)).natAbs ≤ (z + 1) ^ d.totient := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hc := cyclotomic.eval_apply (z : ℤ) d (algebraMap ℤ ℝ)
  have hpos := cyclotomic_pos' d (show (1 : ℤ) < z by exact_mod_cast hz)
  have hreal : (((cyclotomic d ℤ).eval (z : ℤ)).natAbs : ℝ) = (cyclotomic d ℝ).eval (z : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast hpos.le)]
    simpa using hc.symm
  have h := hreal.le.trans (cyclotomic_eval_le_add_one_pow_totient hz' d)
  exact_mod_cast h

/-- Every exact p-primary factor is bounded by the size of a single
cyclotomic polynomial of degree at most phi(D). -/
lemma prime_power_bound {p z D : ℕ} (hp : p.Prime) (hz : 1 < z) (hD : 0 < D)
    (hlarge : D < p) : p ^ padicValNat p (z ^ D - 1) ≤ (z + 1) ^ D.totient := by
  let : Fact p.Prime := ⟨hp⟩
  let F (i : ℕ) := ((cyclotomic i ℤ).eval (z : ℤ)).natAbs
  by_cases hd : p ∣ z ^ D - 1
  swap
  · rw [padicValNat.eq_zero_of_not_dvd hd, pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  rw [← values_product hz hD] at hd
  change p ∣ ∏ j ∈ D.divisors, F j at hd
  obtain ⟨d, hm, hpd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  have alone : ¬ p ∣ ∏ j ∈ D.divisors.erase d, F j := by
    intro hr
    obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hr
    obtain ⟨hne, hin⟩ := mem_erase.mp hj
    exact hne ((index_of_prime hp hlarge hin hpj).trans (index_of_prime hp hlarge hm hpd).symm)
  have rest : (∏ j ∈ D.divisors.erase d, F j) ≠ 0 := by
    intro h
    exact alone (h.symm ▸ dvd_zero p)
  have eqval : padicValNat p (z ^ D - 1) = padicValNat p (F d) := by
    rw [← values_product hz hD]
    change padicValNat p (∏ j ∈ D.divisors, F j) = padicValNat p (F d)
    rw [← mul_prod_erase D.divisors F hm,
      padicValNat.mul (value_pos hz d).ne' rest, padicValNat.eq_zero_of_not_dvd alone, Nat.add_zero]
  rw [eqval]
  have hexp := Nat.le_of_dvd (Nat.totient_pos.mpr hD) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hm))
  exact (Nat.le_of_dvd (value_pos hz d) pow_padicValNat_dvd).trans
    ((value_upper hz d).trans (Nat.pow_le_pow_right (by omega) hexp))

/-- Finite sets of primes beyond any fixed cutoff have arbitrarily large
reciprocal sums. -/
lemma large_prime_sum (M H : ℕ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ M < p) ∧ (H : ℝ) < ∑ p ∈ s, (1 : ℝ) / p := by
  classical
  let f : ℕ → ℝ := fun p => if p.Prime then 1 / p else 0
  have nonneg : 0 ≤ f := by intro p; dsimp [f]; split <;> positivity
  have diverges : ¬ Summable f := by
    intro h
    apply Nat.Primes.not_summable_one_div
    exact (Nat.Primes.summable_iff_summable_ite (fun n : ℕ => (1 : ℝ) / n)).mpr h
  let a := range (M + 1)
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, (H : ℝ) + ∑ p ∈ a, f p < ∑ p ∈ s, f p := by
    by_contra! bound
    exact diverges (summable_of_sum_le nonneg bound)
  let t := (s \ a).filter Nat.Prime
  refine ⟨t, ?_, ?_⟩
  · intro p hp
    obtain ⟨hsa, hprime⟩ := mem_filter.mp hp
    have hlow := (mem_sdiff.mp hsa).2
    exact ⟨hprime, by simpa [a, Nat.succ_le_iff] using hlow⟩
  · have hlow := sum_le_sum_of_subset_of_nonneg (inter_subset_right : s ∩ a ⊆ a)
        (fun p _ _ => nonneg p)
    have split : (∑ p ∈ s ∩ a, f p) + ∑ p ∈ s \ a, f p = ∑ p ∈ s, f p :=
      sum_inter_add_sum_sdiff s a f
    have same : (∑ p ∈ t, (1 : ℝ) / p) = ∑ p ∈ s \ a, f p := by
      simp only [t, sum_filter, f]
    rw [same]
    linarith

/-- An exponent with small relative totient and coprime to a prescribed
product of previously chosen exponents. -/
lemma sparse_exponent (M H : ℕ) (hM : 0 < M) :
    ∃ D : ℕ, 0 < D ∧ M.Coprime D ∧ H * D.totient < D := by
  classical
  obtain ⟨s, hpr, hsum⟩ := large_prime_sum M H
  let L := ∏ p ∈ s, p
  let D := L * L
  have hL : 0 < L := prod_pos fun p hp => (hpr p hp).1.pos
  have hD : 0 < D := Nat.mul_pos hL hL
  have cop : M.Coprime L := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply ((hpr p hp).1.coprime_iff_not_dvd.mpr ?_).symm
    intro dvd
    exact (hpr p hp).2.not_ge (Nat.le_of_dvd hM dvd)
  refine ⟨D, hD, cop.mul_right cop, ?_⟩
  have pdL (p : ℕ) (hp : p ∈ s) : p ∣ L := dvd_prod_of_mem (fun q : ℕ => q) hp
  have pdD (p : ℕ) (hp : p ∈ s) : p ∣ D := (pdL p hp).trans (dvd_mul_right L L)
  have contribution (p : ℕ) (hp : p ∈ s) :
      (1 / (p : ℝ)) * D.totient = ((D / p).totient : ℝ) := by
    obtain ⟨v, hv⟩ := pdL p hp
    have hppos := (hpr p hp).1.pos
    have hprod : D = p * (v * L) := calc
      D = (p * v) * L := congrArg (fun x => x * L) hv
      _ = _ := Nat.mul_assoc _ _ _
    have hquot : D / p = v * L := by rw [hprod, Nat.mul_div_cancel_left _ hppos]
    have hdvd : p ∣ v * L := dvd_mul_of_dvd_right (pdL p hp) _
    have hm : D.totient = p * (D / p).totient := by
      rw [hquot, hprod, Nat.totient_mul_of_prime_of_dvd (hpr p hp).1 hdvd]
    have hreal : (D.totient : ℝ) = p * ((D / p).totient : ℝ) := by exact_mod_cast hm
    have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hppos.ne'
    rw [hreal]
    field_simp
  have sub : s ⊆ D.divisors := fun p hp => Nat.mem_divisors.mpr ⟨pdD p hp, hD.ne'⟩
  have bound : (∑ p ∈ s, (D / p).totient) ≤ D := calc
    _ ≤ ∑ p ∈ D.divisors, (D / p).totient := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = D := by rw [Nat.sum_div_divisors, Nat.sum_totient]
  have hposReal : 0 < (D.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hD
  have hlt := mul_lt_mul_of_pos_right hsum hposReal
  rw [sum_mul] at hlt
  have eqsum := sum_congr (s₁ := s) (s₂ := s) rfl contribution
  rw [eqsum] at hlt
  have boundReal : (∑ p ∈ s, ((D / p).totient : ℝ)) ≤ D := by exact_mod_cast bound
  exact_mod_cast hlt.trans_le boundReal

lemma successor_multiple {D d : ℕ} (hD : 0 < D) (hd : 0 < d) (cop : D.Coprime d) :
    ∃ a b : ℕ, 1 + D * a = d * b := by
  let r := Nat.chineseRemainder cop 1 0
  let v := r.val + D * d
  have hv : 0 < v := by
    have := Nat.mul_pos hD hd
    dsimp [v]
    omega
  have modD : Nat.ModEq D 1 v := by
    have h := r.property.1.add (dvd_mul_right D d).modEq_zero_nat
    simpa only [Nat.add_zero] using h.symm
  have dd : d ∣ v := dvd_add (Nat.modEq_zero_iff_dvd.mp r.property.2) (dvd_mul_left d D)
  obtain ⟨a, ha⟩ := (Nat.modEq_iff_dvd' hv).mp modD
  obtain ⟨b, hb⟩ := dd
  exact ⟨a, b, by omega⟩

lemma extend_family {C j D d : ℕ} (hC : 0 < C) (hj : 0 < j) (hD : 0 < D) (hd : 0 < d)
    (cop : D.Coprime d) :
    ∃ L z : ℕ, 0 < L ∧ 0 < z ∧ C * L ^ D = j * z ^ d := by
  obtain ⟨a, b, hab⟩ := successor_multiple hD hd cop
  obtain ⟨c, g, hcg⟩ := successor_multiple hd hD cop.symm
  refine ⟨C ^ a * j ^ g, C ^ b * j ^ c,
    Nat.mul_pos (pow_pos hC _) (pow_pos hj _), Nat.mul_pos (pow_pos hC _) (pow_pos hj _), ?_⟩
  calc
    C * (C ^ a * j ^ g) ^ D = C ^ (1 + D * a) * j ^ (D * g) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_one,
        Nat.mul_comm a D, Nat.mul_comm g D, Nat.mul_assoc]
    _ = C ^ (d * b) * j ^ (1 + d * c) := by rw [hab, hcg]
    _ = j * (C ^ b * j ^ c) ^ d := by
      rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_one, Nat.mul_comm b d, Nat.mul_comm c d]
      ring

/-- A fixed coefficient C and overall degree D make each shifted form a
difference of powers with a small relative cyclotomic degree. -/
lemma polynomial_family (t H M : ℕ) (hM : 0 < M) :
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ M ∣ C ∧
      ∀ j : ℕ, 0 < j → j ≤ t → ∃ d z : ℕ,
        0 < d ∧ 0 < z ∧ d ∣ D ∧ H * d.totient < d ∧ C = j * z ^ d := by
  induction t with
  | zero => exact ⟨M, 1, hM, by decide, dvd_refl _, by intros; omega⟩
  | succ t ih =>
    obtain ⟨C, D, hC, hD, hMC, previous⟩ := ih
    obtain ⟨d, hd, cop, hthin⟩ := sparse_exponent D H hD
    obtain ⟨L, z, hL, hz, hnew⟩ := extend_family hC (Nat.succ_pos t) hD hd cop
    refine ⟨C * L ^ D, D * d, Nat.mul_pos hC (pow_pos hL _), Nat.mul_pos hD hd,
      hMC.trans (dvd_mul_right _ _), ?_⟩
    intro j hj ht
    rcases eq_or_lt_of_le ht with rfl | hprev
    · exact ⟨d, z, hd, hz, dvd_mul_left _ _, hthin, hnew⟩
    · obtain ⟨b, u, hb, hu, hbd, hsmall, hfactor⟩ := previous j hj (by omega)
      obtain ⟨v, hv⟩ := hbd
      refine ⟨b, u * L ^ v, hb, Nat.mul_pos hu (pow_pos hL _),
        (show b ∣ D from ⟨v, hv⟩).trans (dvd_mul_right _ _), hsmall, ?_⟩
      rw [hfactor, hv, mul_pow, ← pow_mul, Nat.mul_comm v b, Nat.mul_assoc]

lemma aligned_factor {N j p : ℕ} (hp : p.Prime) (hj : 0 < j) (hN : 0 < N)
    (halign : j * p ∣ N) : padicValNat p (N - j) = padicValNat p j := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := halign
  have hwpos : 0 < w := by
    by_contra! h
    have : w = 0 := by omega
    simp [this] at hw
    omega
  have hpwm : p ≤ p * w := by simpa using (Nat.mul_le_mul_left p hwpos)
  have hdiff : p * w - (p * w - 1) = 1 := by have := hp.two_le; omega
  have notdiv : ¬ p ∣ p * w - 1 := by
    intro h
    have hh := Nat.dvd_sub (dvd_mul_right p w) h
    rw [hdiff] at hh
    exact hp.not_dvd_one hh
  have fac : N - j = j * (p * w - 1) := by rw [hw, Nat.mul_sub, Nat.mul_one, Nat.mul_assoc]
  rw [fac, padicValNat.mul hj.ne' (by have := hp.two_le; omega),
    padicValNat.eq_zero_of_not_dvd notdiv, Nat.add_zero]

lemma degree_gap {z a d : ℕ} (hz : 0 < z) (ha : a < d) (hlarge : 2 ^ a < z) :
    (z + 1) ^ a < z ^ d := calc
  _ ≤ (2 * z) ^ a := Nat.pow_le_pow_left (by omega) _
  _ = 2 ^ a * z ^ a := mul_pow _ _ _
  _ < z * z ^ a := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hz a)
  _ = z ^ (a + 1) := (pow_succ' _ _).symm
  _ ≤ z ^ d := Nat.pow_le_pow_right hz ha

/-- A fixed polynomial gives a power-smooth block at every positive input. -/
lemma smooth_polynomial_family (t H M : ℕ) (hM : 0 < M) :
    ∃ C D : ℕ, 0 < C ∧ 0 < D ∧ M ∣ C ∧
      ∀ y : ℕ, 0 < y → t < C * y ^ D ∧
        ∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
          (p ^ padicValNat p (C * y ^ D - j)) ^ H < C * y ^ D := by
  obtain ⟨C, D, hC, hD, hMC, family⟩ := polynomial_family t H M hM
  let K := max t D
  let A := K.factorial
  let base := max t (max (t ^ H) (2 ^ D)) + 4
  let scale := base * (A * A)
  have hA : 0 < A := Nat.factorial_pos _
  have hb : 0 < base := by dsimp [base]; omega
  have hscale : 0 < scale := Nat.mul_pos hb (Nat.mul_pos hA hA)
  refine ⟨C * scale ^ D, D, Nat.mul_pos hC (pow_pos hscale D), hD,
    hMC.trans (dvd_mul_right _ _), ?_⟩
  intro y hy
  let Y := scale * y
  let N := C * Y ^ D
  have rep : N = C * scale ^ D * y ^ D := by dsimp [N, Y]; rw [mul_pow, Nat.mul_assoc]
  rw [← rep]
  have hbaseY : base ≤ Y := calc
    base ≤ scale := by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left base (Nat.mul_pos hA hA))
    _ ≤ Y := by simpa only [Nat.mul_one] using (Nat.mul_le_mul_left scale hy)
  have pastT : t + 4 ≤ base := Nat.add_le_add_right (le_max_left _ _) 4
  have pastPower : t ^ H + 4 ≤ base := Nat.add_le_add_right
    ((le_max_left (t ^ H) (2 ^ D)).trans (le_max_right _ _)) 4
  have pastTwo : 2 ^ D + 4 ≤ base := Nat.add_le_add_right
    ((le_max_right (t ^ H) (2 ^ D)).trans (le_max_right _ _)) 4
  have hY : 0 < Y := hb.trans_le hbaseY
  have hYN : Y ≤ N := calc
    Y ≤ Y ^ D := by simpa only [pow_one] using (Nat.pow_le_pow_right hY hD : Y ^ 1 ≤ Y ^ D)
    _ ≤ N := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (Y ^ D) hC)
  have hN : 0 < N := hY.trans_le hYN
  have hAY : A * A ∣ Y := (dvd_mul_left (A * A) base).trans (dvd_mul_right scale y)
  have hYNdiv : Y ∣ N := (dvd_pow_self Y hD.ne').trans (dvd_mul_left _ _)
  refine ⟨by omega, ?_⟩
  intro j hj hjt p hp
  let : Fact p.Prime := ⟨hp⟩
  by_cases small : p ≤ K
  · have halign : j * p ∣ N :=
      (Nat.mul_dvd_mul (Nat.dvd_factorial hj (hjt.trans (le_max_left _ _)))
        (Nat.dvd_factorial hp.pos small)).trans (hAY.trans hYNdiv)
    rw [aligned_factor hp hj hN halign]
    have hpower : p ^ padicValNat p j ≤ j := Nat.le_of_dvd hj pow_padicValNat_dvd
    exact (Nat.pow_le_pow_left (hpower.trans hjt) H).trans_lt (by omega)
  · obtain ⟨d, z, hd, hz, hdD, hthin, hfactor⟩ := family j hj hjt
    have hdle := Nat.le_of_dvd hD hdD
    obtain ⟨v, hv⟩ := hdD
    have hvpos : 0 < v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this] at hv
      omega
    let Z := z * Y ^ v
    have hYZ : Y ≤ Z := calc
      Y ≤ Y ^ v := by simpa only [pow_one] using (Nat.pow_le_pow_right hY hvpos : Y ^ 1 ≤ Y ^ v)
      _ ≤ Z := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (Y ^ v) hz)
    have hZ : 1 < Z := by omega
    have heq : N = j * Z ^ d := by
      change C * Y ^ D = j * (z * Y ^ v) ^ d
      rw [hfactor, hv, mul_pow z (Y ^ v) d, ← pow_mul Y v d, Nat.mul_comm v d, Nat.mul_assoc]
    have hlarge : D < p := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_not_ge small)
    have hnot : ¬ p ∣ j := by
      intro h
      exact (lt_of_le_of_lt (hjt.trans (le_max_left _ _)) (Nat.lt_of_not_ge small)).not_ge
        (Nat.le_of_dvd hj h)
    have hZd : Z ≤ Z ^ d := by
      simpa only [pow_one] using (Nat.pow_le_pow_right hZ.le hd : Z ^ 1 ≤ Z ^ d)
    have hfac : N - j = j * (Z ^ d - 1) := by rw [heq, Nat.mul_sub, Nat.mul_one]
    rw [hfac, padicValNat.mul hj.ne' (by omega), padicValNat.eq_zero_of_not_dvd hnot, Nat.zero_add]
    have bound := Nat.pow_le_pow_left (prime_power_bound hp hZ hd (hdle.trans_lt hlarge)) H
    rw [← pow_mul (Z + 1) d.totient H] at bound
    let a := d.totient * H
    have had : a < d := by simpa only [a, Nat.mul_comm H] using hthin
    have ha2 := Nat.pow_le_pow_right (by decide : 0 < 2) (had.le.trans hdle)
    have gap := degree_gap hZ.le had (show 2 ^ a < Z by omega)
    have hlim : Z ^ d ≤ N := by
      rw [heq]
      simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (Z ^ d) hj)
    have final := (bound.trans_lt gap).trans_le hlim
    omega

lemma factorial_valuation_sum (p t : ℕ) [Fact p.Prime] :
    ∑ i ∈ range t, padicValNat p (i + 1) = padicValNat p t.factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), add_comm]

end SmoothBlocks

namespace CarrySieve

open Finset
open scoped Polynomial

/-- A uniform bound for the reciprocal mass of the primes between z and z².
Every such prime occurs at least floor(z²/p) times in (z²)!. -/
lemma prime_shell (z : ℕ) (hz : 1 < z) :
    ∑ p ∈ (Ioc z (z ^ 2)).filter Nat.Prime, (1 : ℝ) / p ≤ 4 := by
  classical
  let N := z ^ 2
  let S := (Ioc z N).filter Nat.Prime
  change ∑ p ∈ S, (1 : ℝ) / p ≤ 4
  have hN : 0 < N := pow_pos (by omega) _
  have hzlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hpos : 0 < (N : ℝ) * Real.log z := mul_pos (by exact_mod_cast hN) hzlog
  have term (p : ℕ) (hpS : p ∈ S) :
      (N : ℝ) * Real.log z * (1 / p) ≤ 2 * ((N.factorial.factorization p : ℝ) * Real.log p) := by
    obtain ⟨hmem, hp⟩ := mem_filter.mp hpS
    obtain ⟨hzp, hpN⟩ := mem_Ioc.mp hmem
    let : Fact p.Prime := ⟨hp⟩
    have hd : N / p ≤ N.factorial.factorization p := by
      rw [Nat.factorization_def _ hp, padicValNat_factorial (b := Nat.log p N + 2) (by omega)]
      simpa only [pow_one] using
        (single_le_sum (f := fun j => N / p ^ j) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp))
    have hq : 0 < N / p := Nat.div_pos hpN hp.pos
    have hbound : N ≤ (2 * (N / p)) * p := by
      have rem := Nat.mod_lt N hp.pos
      have recover := Nat.mod_add_div N p
      have ge : p ≤ p * (N / p) := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hq
      nlinarith
    have hd' : (N : ℝ) / p ≤ 2 * (N.factorial.factorization p : ℝ) := by
      apply (div_le_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)).mpr
      exact_mod_cast hbound.trans (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hd))
    have hlog : Real.log z ≤ Real.log p := Real.log_le_log (by positivity) (by exact_mod_cast hzp.le)
    calc
      _ = (N / (p : ℝ)) * Real.log z := by ring
      _ ≤ (2 * (N.factorial.factorization p : ℝ)) * Real.log z := mul_le_mul_of_nonneg_right hd' hzlog.le
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have sub : S ⊆ N.factorial.factorization.support := by
    intro p hpS
    obtain ⟨hmem, hp⟩ := mem_filter.mp hpS
    exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_factorial hp.pos (mem_Ioc.mp hmem).2, Nat.factorial_ne_zero _⟩
  have logs : ∑ p ∈ S, (N.factorial.factorization p : ℝ) * Real.log p ≤ Real.log N.factorial := by
    rw [Real.log_nat_eq_sum_factorization]
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hpin _
    have hp := Nat.prime_of_mem_primeFactors (n := N.factorial) hpin
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  have hflog : Real.log (N.factorial : ℝ) ≤ N * (2 * Real.log z) := by
    have h := Real.log_le_log (by exact_mod_cast (Nat.factorial_pos N))
      (show (N.factorial : ℝ) ≤ (N : ℝ) ^ N by exact_mod_cast N.factorial_le_pow)
    rw [Real.log_pow] at h
    have eqLog : Real.log (N : ℝ) = 2 * Real.log z := by simp [N, Real.log_pow]
    rwa [eqLog] at h
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2 * ((N.factorial.factorization p : ℝ) * Real.log p) := sum_le_sum term
    _ = 2 * ∑ p ∈ S, (N.factorial.factorization p : ℝ) * Real.log p := (mul_sum ..).symm
    _ ≤ 2 * Real.log N.factorial := by linarith only [logs]
    _ ≤ _ := by linarith only [hflog]

/-- All residues whose first m digits are below p/2 fit in a set of
size at most ((p+1)/2)^m. -/
lemma digit_sets (p m : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ ((p + 1) / 2) ^ m ∧ ∀ n : ℕ,
      (∀ j < m, 2 * ((n / p ^ j) % p) < p) → n % p ^ m ∈ S := by
  induction m with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro n _
    simp [Nat.mod_one]
  | succ m ih =>
    obtain ⟨T, hcard, htail⟩ := ih
    let S := (T ×ˢ range ((p + 1) / 2)).image (fun pair => pair.2 + p * pair.1)
    refine ⟨S, ?_, ?_⟩
    · apply card_image_le.trans
      rw [card_product, card_range, pow_succ]
      exact Nat.mul_le_mul_right _ hcard
    · intro n small
      have low : n % p < (p + 1) / 2 := by
        have h := small 0 (Nat.succ_pos m)
        simp only [pow_zero, Nat.div_one] at h
        omega
      have tail : ∀ j < m, 2 * ((n / p / p ^ j) % p) < p := by
        intro j hj
        simpa only [Nat.div_div_eq_div_mul, pow_succ'] using small (j + 1) (by omega)
      rw [pow_succ', Nat.mod_mul]
      exact mem_image.mpr ⟨(n / p % p ^ m, n % p), mem_product.mpr
        ⟨htail (n / p) tail, mem_range.mpr low⟩, rfl⟩

lemma digit_low_of_no_carry (n p j : ℕ) (hp : p.Prime) (h : ¬ p ∣ n.centralBinom) :
    2 * ((n / p ^ j) % p) < p := by
  let : Fact p.Prime := ⟨hp⟩
  let b := 2 * n + j + 4
  have hb : Nat.log p (2 * n) < b := by
    have := Nat.log_le_self p (2 * n)
    dsimp [b]
    omega
  have hc : padicValNat p n.centralBinom =
      ((Ico 1 b).filter fun a => p ^ a ≤ 2 * (n % p ^ a)).card := by
    simpa only [Nat.centralBinom, two_mul] using
      (padicValNat_choose' (p := p) (n := n) (k := n) (b := b) (by simpa only [two_mul] using hb))
  have empty := card_eq_zero.mp (hc.symm.trans (padicValNat.eq_zero_of_not_dvd h))
  by_contra! high
  have hd : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
    rw [Nat.mod_pow_succ, pow_succ]
    have hmul := Nat.mul_le_mul_left (p ^ j) high
    nlinarith only [hmul, Nat.zero_le (n % p ^ j)]
  have member : j + 1 ∈ (Ico 1 b).filter fun a => p ^ a ≤ 2 * (n % p ^ a) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, hd⟩
  simp [empty] at member

/-- Among residues with a fixed low digit, at most ((p+1)/2)^m lifts can
occur for an endpoint at which p fails to divide the central coefficient. -/
lemma possible_no_carry_residues (p m i : ℕ) (hp : p.Prime) :
    ∃ S : Finset ℕ, S.card ≤ ((p + 1) / 2) ^ m ∧ ∀ n : ℕ,
      n % p = i → ¬ p ∣ n.centralBinom → n % p ^ (m + 1) ∈ S := by
  obtain ⟨T, hcard, hdigits⟩ := digit_sets p m
  refine ⟨T.image (fun q => i + p * q), card_image_le.trans hcard, ?_⟩
  intro n hi hn
  rw [pow_succ', Nat.mod_mul, hi]
  apply mem_image_of_mem
  apply hdigits
  intro j _
  simpa only [Nat.div_div_eq_div_mul, pow_succ'] using digit_low_of_no_carry n p (j + 1) hp hn

/-- Two units in a common residue class modulo p have distinct D-th
powers at every lift, when p does not divide D. -/
lemma power_lift_injective {p C D a x y : ℕ} (hp : p.Prime) (hC : ¬ p ∣ C)
    (hD : ¬ p ∣ D) (hx : ¬ p ∣ x) (same : Nat.ModEq p x y)
    (images : Nat.ModEq (p ^ a) (C * x ^ D) (C * y ^ D)) : Nat.ModEq (p ^ a) x y := by
  have powers := Nat.ModEq.cancel_left_of_coprime
    ((hp.coprime_iff_not_dvd.mpr hC).pow_left a) images
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have div : (p : ℤ) ^ a ∣ (x : ℤ) ^ D - (y : ℤ) ^ D := by
    simpa only [Nat.cast_pow] using powers.symm.dvd
  have val := emultiplicity_pow_sub_pow_of_prime hprime same.symm.dvd
    (by exact_mod_cast hx : ¬ (p : ℤ) ∣ (x : ℤ)) (by exact_mod_cast hD : ¬ (p : ℤ) ∣ (D : ℤ))
  rw [pow_dvd_iff_le_emultiplicity, val, ← pow_dvd_iff_le_emultiplicity] at div
  apply Nat.ModEq.symm
  apply Nat.modEq_of_dvd
  simpa only [Nat.cast_pow] using div

/-- A unit output of C*x^D has at most D preimages modulo any power
of a prime coprime to C and D. -/
lemma unit_fiber_card (C D p a w : ℕ) (hp : p.Prime) (hC : ¬ p ∣ C)
    (hD : ¬ p ∣ D) (hw : ¬ p ∣ w) (ha : 0 < a) :
    ((range (p ^ a)).filter (fun x => Nat.ModEq (p ^ a) (C * x ^ D) w)).card ≤ D := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hDpos : 0 < D := by by_contra! h; exact hD (by simp [show D = 0 by omega])
  have hdvd : p ∣ p ^ a := dvd_pow_self p ha.ne'
  let value : ZMod p := (w : ZMod p) / (C : ZMod p)
  let f := (Polynomial.X : (ZMod p)[X]) ^ D - Polynomial.C value
  have nonzero : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hDpos value
  have cunit : (C : ZMod p) ≠ 0 := by simpa only [Ne, ZMod.natCast_eq_zero_iff] using hC
  have unit (x : ℕ) (eqn : Nat.ModEq (p ^ a) (C * x ^ D) w) : ¬ p ∣ x := by
    intro h
    have hw0 : Nat.ModEq p w 0 := (eqn.of_dvd hdvd).symm.trans
      (dvd_mul_of_dvd_right (h.trans (dvd_pow_self x hDpos.ne')) C).modEq_zero_nat
    exact hw (Nat.modEq_zero_iff_dvd.mp hw0)
  calc
    _ ≤ f.roots.toFinset.card := by
      apply card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
      · intro x hx
        obtain ⟨_, eqn⟩ := mem_filter.mp hx
        have equation := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (eqn.of_dvd hdvd)
        push_cast at equation
        have root : (x : ZMod p) ^ D = value := by
          apply (eq_div_iff cunit).mpr
          simpa only [mul_comm] using equation
        apply Multiset.mem_toFinset.mpr
        apply (Polynomial.mem_roots nonzero).mpr
        simp [Polynomial.IsRoot, f, root]
      · intro x hx y hy same
        obtain ⟨hxr, eqx⟩ := mem_filter.mp hx
        obtain ⟨hyr, eqy⟩ := mem_filter.mp hy
        have lifted := power_lift_injective hp hC hD (unit x eqx)
          ((ZMod.natCast_eq_natCast_iff _ _ _).mp same) (eqx.trans eqy.symm)
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hxr),
          Nat.mod_eq_of_lt (mem_range.mp hyr)] using lifted
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ D := Polynomial.card_roots_X_pow_sub_C hDpos value

lemma count_unit_preimages (C D p a X : ℕ) (hp : p.Prime) (hC : ¬ p ∣ C)
    (hD : ¬ p ∣ D) (ha : 0 < a) (hsmall : p ^ a ≤ X)
    (S Y : Finset ℕ) (interval : ∀ y ∈ Y, y < 2 * X)
    (cover : ∀ y ∈ Y, ∃ w ∈ S, ¬ p ∣ w ∧ Nat.ModEq (p ^ a) (C * y ^ D) w) :
    (Y.card : ℝ) ≤ 3 * X / (p : ℝ) ^ a * D * S.card := by
  classical
  let q := p ^ a
  let T := S.filter fun w => ¬ p ∣ w
  let full (w : ℕ) := (range (2 * X)).filter fun y => Nat.ModEq q (C * y ^ D) w
  have sub : Y ⊆ T.biUnion full := by
    intro y hy
    obtain ⟨w, hw, hunit, eqn⟩ := cover y hy
    exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hw, hunit⟩, mem_filter.mpr ⟨mem_range.mpr (interval y hy), eqn⟩⟩
  let bound := 2 * X / q + 1
  have one (w : ℕ) (hw : w ∈ T) : (full w).card ≤ bound * D := by
    let F := (range q).filter fun x => Nat.ModEq q (C * x ^ D) w
    have mapped : (full w).card ≤ ((range bound) ×ˢ F).card := by
      apply card_le_card_of_injOn (fun y : ℕ => (y / q, y % q))
      · intro y hy
        obtain ⟨hyr, eqn⟩ := mem_filter.mp hy
        have hlt := mem_range.mp hyr
        apply mem_product.mpr
        refine ⟨mem_range.mpr ((Nat.div_le_div_right hlt.le).trans_lt (Nat.lt_succ_self _)),
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩⟩
        exact (((Nat.mod_modEq y q).pow D).mul_left C).trans eqn
      · intro x hx y hy eqn
        exact Nat.ext_div_mod (congrArg Prod.fst eqn) (congrArg Prod.snd eqn)
    rw [card_product, card_range] at mapped
    exact mapped.trans (Nat.mul_le_mul_left bound (unit_fiber_card C D p a w hp hC hD (mem_filter.mp hw).2 ha))
  have card : Y.card ≤ S.card * (bound * D) := calc
    _ ≤ (T.biUnion full).card := card_le_card sub
    _ ≤ ∑ w ∈ T, (full w).card := card_biUnion_le
    _ ≤ ∑ _ ∈ T, bound * D := sum_le_sum one
    _ = T.card * (bound * D) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hb : bound * q ≤ 3 * X := by
    have h := Nat.div_mul_le_self (2 * X) q
    change q ≤ X at hsmall
    dsimp [bound]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hbreal : (bound : ℝ) ≤ 3 * X / (p : ℝ) ^ a := by
    apply (le_div_iff₀ (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) _)).mpr
    exact_mod_cast hb
  calc
    (Y.card : ℝ) ≤ (S.card : ℝ) * (bound * D) := by exact_mod_cast card
    _ = (bound : ℝ) * D * S.card := by ring
    _ ≤ _ := by gcongr

/-- Parameters whose block entry has a repeated prime divisor have a
uniform quadratic-density bound. -/
lemma square_count (C D p j X : ℕ) (hp : p.Prime) (hC : ¬ p ∣ C)
    (hD : ¬ p ∣ D) (hj : ¬ p ∣ j) (hsmall : p ^ 2 ≤ X) :
    (((range (2 * X)).filter (fun y => Nat.ModEq (p ^ 2) (C * y ^ D) j)).card : ℝ)
      ≤ 3 * X / (p : ℝ) ^ 2 * D := by
  let Y := (range (2 * X)).filter (fun y => Nat.ModEq (p ^ 2) (C * y ^ D) j)
  have res := count_unit_preimages C D p 2 X hp hC hD (by decide) hsmall {j} Y
    (fun y hy => mem_range.mp (mem_filter.mp hy).1)
    (fun y hy => ⟨j, mem_singleton_self _, hj, (mem_filter.mp hy).2⟩)
  simpa only [card_singleton, Nat.cast_one, mul_one] using res

/-- Parameters whose block entry has prime p and whose endpoint has no
base-p carry occupy an exponentially small part of the residue classes. -/
lemma no_carry_count (C D p m i X : ℕ) (hp : p.Prime) (hC : ¬ p ∣ C)
    (hD : ¬ p ∣ D) (hCpos : 0 < C) (hi : i + 1 < p) (hsmall : p ^ (m + 1) ≤ X) :
    (((Ico X (2 * X)).filter (fun y =>
      (C * y ^ D - 1) % p = i ∧ ¬ p ∣ (C * y ^ D - 1).centralBinom)).card : ℝ)
      ≤ 3 * X * D / p * ((2 : ℝ) / 3) ^ m := by
  classical
  let Y := (Ico X (2 * X)).filter (fun y =>
    (C * y ^ D - 1) % p = i ∧ ¬ p ∣ (C * y ^ D - 1).centralBinom)
  obtain ⟨S, hScard, hS⟩ := possible_no_carry_residues p m i hp
  let T := S.image Nat.succ
  have hfull := count_unit_preimages C D p (m + 1) X hp hC hD (Nat.succ_pos _) hsmall T Y
    (fun y hy => (mem_Ico.mp (mem_filter.mp hy).1).2) (by
      intro y hy
      obtain ⟨yr, hlo, hnone⟩ := mem_filter.mp hy
      let n := C * y ^ D - 1
      let q := p ^ (m + 1)
      have y0 := (pow_pos hp.pos (m + 1)).trans_le (hsmall.trans (mem_Ico.mp yr).1)
      have hypos := Nat.mul_pos hCpos (pow_pos y0 D)
      have hs : n + 1 = C * y ^ D := Nat.sub_add_cancel hypos
      have hm : Nat.ModEq q (n % q + 1) (C * y ^ D) := by
        rw [← hs]; exact (Nat.mod_modEq n q).add_right 1
      refine ⟨n % q + 1, mem_image.mpr ⟨n % q, hS _ hlo hnone, rfl⟩, ?_, hm.symm⟩
      intro hd
      have congr : Nat.ModEq p (n % q) i := (Nat.mod_modEq n q).of_dvd (dvd_pow_self p (Nat.succ_ne_zero m)) |>.trans
        (show Nat.ModEq p n i by rw [Nat.ModEq, Nat.mod_eq_of_lt (show i < p by omega)]; exact hlo)
      have hdi : p ∣ i + 1 := Nat.modEq_zero_iff_dvd.mp ((congr.add_right 1).symm.trans hd.modEq_zero_nat)
      exact hi.not_ge (Nat.le_of_dvd (Nat.succ_pos i) hdi))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hratio : (((p + 1) / 2 : ℕ) : ℝ) ≤ (p : ℝ) * (2 / 3) := by
    have hh := Nat.div_mul_le_self (p + 1) 2
    rcases eq_or_lt_of_le hp.two_le with two | big
    · subst p; norm_num
    · have hr : (((p + 1) / 2 : ℕ) : ℝ) * 2 ≤ (p : ℝ) + 1 := by exact_mod_cast hh
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast big
      linarith
  have cardT : (T.card : ℝ) ≤ ((p : ℝ) * (2 / 3)) ^ m := by
    calc
      (T.card : ℝ) ≤ ((((p + 1) / 2) : ℕ) : ℝ) ^ m := by exact_mod_cast (card_image_le.trans hScard : T.card ≤ _)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hratio m
  calc
    (Y.card : ℝ) ≤ _ := hfull
    _ ≤ 3 * X / (p : ℝ) ^ (m + 1) * D * ((p : ℝ) * (2 / 3)) ^ m := by gcongr
    _ = _ := by rw [mul_pow, pow_succ]; field_simp

lemma collision_bound (C D X i p z m : ℕ) (hp : p.Prime) (hC : ¬ p ∣ C)
    (hD : ¬ p ∣ D) (hc : 0 < C) (hi : i + 1 < p) (hz : 0 < z) (hzp : z ≤ p)
    (hm : 1 ≤ m) (hsmall : p ^ (m + 1) ≤ X) :
    let collisions (C D X i p : ℕ) := (Ico X (2 * X)).filter fun y =>
      Nat.ModEq (p ^ 2) (C * y ^ D) (i + 1) ∨
        (C * y ^ D - 1) % p = i ∧ ¬ p ∣ (C * y ^ D - 1).centralBinom
    ((collisions C D X i p).card : ℝ) ≤
      (3 * X * D) * (1 / z + ((2 : ℝ) / 3) ^ m) * (1 / p) := by
  intro collisions
  classical
  have hj : ¬ p ∣ i + 1 := fun h => hi.not_ge (Nat.le_of_dvd (Nat.succ_pos i) h)
  have sq := square_count C D p (i + 1) X hp hC hD hj
    ((Nat.pow_le_pow_right hp.pos (show 2 ≤ m + 1 by omega)).trans hsmall)
  have nc := no_carry_count C D p m i X hp hC hD hc hi hsmall
  let A := (range (2 * X)).filter fun y => Nat.ModEq (p ^ 2) (C * y ^ D) (i + 1)
  let B := (Ico X (2 * X)).filter fun y =>
    (C * y ^ D - 1) % p = i ∧ ¬ p ∣ (C * y ^ D - 1).centralBinom
  have sub : collisions C D X i p ⊆ A ∪ B := by
    intro y hy
    obtain ⟨hyr, sq | low⟩ := mem_filter.mp hy
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hyr).2, sq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hyr, low⟩)
  have cards : ((collisions C D X i p).card : ℝ) ≤ A.card + B.card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le A B)
  have inv : (1 : ℝ) / p ≤ 1 / z := one_div_le_one_div_of_le (by exact_mod_cast hz)
    (by exact_mod_cast hzp)
  have ppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  calc
    _ ≤ (3 * X / (p : ℝ) ^ 2 * D) + (3 * X * D / p * ((2 : ℝ) / 3) ^ m) :=
      cards.trans (add_le_add sq nc)
    _ = (3 * X * D) * (1 / p + ((2 : ℝ) / 3) ^ m) * (1 / p) := by ring
    _ ≤ _ := by gcongr

/-- Sum the exceptional parameter counts over every prime in one shell. -/
lemma shell_bound (C D t X z m : ℕ) (hc : 0 < C) (hd : 0 < D)
    (hz : 1 < z) (htz : t ≤ z) (hdz : D ≤ z) (hm : 1 ≤ m)
    (hsize : (z ^ 2) ^ (m + 1) ≤ X) :
    let collisions (C D X i p : ℕ) := (Ico X (2 * X)).filter fun y =>
      Nat.ModEq (p ^ 2) (C * y ^ D) (i + 1) ∨
        (C * y ^ D - 1) % p = i ∧ ¬ p ∣ (C * y ^ D - 1).centralBinom
    let shellPrimes (C z : ℕ) := ((Ioc z (z ^ 2)).filter Nat.Prime).filter fun p => ¬ p ∣ C
    let shellExceptions (C D t X z : ℕ) := (shellPrimes C z).biUnion fun p =>
      (range t).biUnion fun i => collisions C D X i p
    ((shellExceptions C D t X z).card : ℝ) ≤
      12 * X * D * t * (1 / z + ((2 : ℝ) / 3) ^ m) := by
  intro collisions shellPrimes shellExceptions
  classical
  let S := shellPrimes C z
  let loss : ℝ := (3 * X * D) * (1 / z + ((2 : ℝ) / 3) ^ m)
  have hsub : S ⊆ (Ioc z (z ^ 2)).filter Nat.Prime := filter_subset _ _
  have recips : ∑ p ∈ S, (1 : ℝ) / p ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (prime_shell z hz)
  have forPrime (p : ℕ) (hps : p ∈ S) :
      (((range t).biUnion (fun i => collisions C D X i p)).card : ℝ) ≤ t * (loss * (1 / p)) := by
    obtain ⟨mem, hu⟩ := mem_filter.mp hps
    obtain ⟨rangeP, hp⟩ := mem_filter.mp mem
    obtain ⟨hzp, hpz⟩ := mem_Ioc.mp rangeP
    have hnD : ¬ p ∣ D := fun h => (hdz.trans_lt hzp).not_ge (Nat.le_of_dvd hd h)
    calc
      _ ≤ ∑ i ∈ range t, ((collisions C D X i p).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range t) (t := fun i => collisions C D X i p))
      _ ≤ ∑ _ ∈ range t, loss * (1 / p) := by
        apply sum_le_sum
        intro i hi
        exact collision_bound C D X i p z m hp hu hnD hc (by have := mem_range.mp hi; omega)
          (by omega) hzp.le hm ((Nat.pow_le_pow_left hpz _).trans hsize)
      _ = _ := by simp
  calc
    _ ≤ ∑ p ∈ S, (((range t).biUnion (fun i => collisions C D X i p)).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := S) (t := fun p => (range t).biUnion (fun i => collisions C D X i p)))
    _ ≤ ∑ p ∈ S, t * (loss * ((1 : ℝ) / p)) := sum_le_sum forPrime
    _ = (t * loss) * ∑ p ∈ S, ((1 : ℝ) / p) := by simp_rw [← mul_assoc]; rw [mul_sum]
    _ ≤ (t * loss) * 4 := by
      apply mul_le_mul_of_nonneg_left recips
      dsimp [loss]
      positivity
    _ = _ := by dsimp [loss]; ring

lemma tower_step (L h : ℕ) : (L ^ (2 ^ (h + 1))) = ((L ^ (2 ^ h))) ^ 2 := by
  simp only [pow_succ 2 h, pow_mul]

lemma tower_grows (L h : ℕ) (hL : 2 ≤ L) : L * 2 ^ h ≤ (L ^ (2 ^ h)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [tower_step, pow_succ 2 h, ← Nat.mul_assoc, sq]
    have ht : 2 ≤ (L ^ (2 ^ h)) :=
      (show 2 ≤ L * 2 ^ h by
        exact hL.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left L (pow_pos (by decide : 0 < 2) h))).trans ih
    exact Nat.mul_le_mul ih ht

lemma tower_covers (L s u h : ℕ) (hL : 2 ≤ L) (hh : h < s) :
    (((L ^ (2 ^ h))) ^ 2) ^ (u + (s - 1 - h) + 1) ≤ ((L ^ (2 ^ s))) ^ (u + 1) := by
  let v := s - 1 - h
  have hs : s = h + 1 + v := by dsimp [v]; omega
  have hrad : ((L ^ (2 ^ h))) ^ 2 = (L ^ (2 ^ (h + 1))) := (tower_step L h).symm
  have hpower : (L ^ (2 ^ s)) = ((L ^ (2 ^ (h + 1)))) ^ (2 ^ v) := by
    rw [hs, pow_add, pow_mul]
  have hv : v + 1 ≤ 2 ^ v := Nat.lt_two_pow_self
  have hu : u ≤ u * 2 ^ v := by
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left u (pow_pos (by decide : 0 < 2) v))
  rw [hrad, hpower, ← pow_mul (L ^ (2 ^ (h + 1))) (2 ^ v) (u + 1)]
  apply Nat.pow_le_pow_right (pow_pos (by omega : 0 < L) _)
  change u + v + 1 ≤ 2 ^ v * (u + 1)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ v) u]
  omega

lemma geometric_bound (x : ℝ) (hx : 0 ≤ x) (hy : x < 1) (s : ℕ) :
    ∑ h ∈ range s, x ^ h ≤ 1 / (1 - x) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 - x)).mpr
  have eqn : (∑ h ∈ range s, x ^ h) * (1 - x) = 1 - x ^ s := by
    induction s with
    | zero => simp
    | succ s ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [eqn]
  linarith [pow_nonneg hx s]

lemma inverse_tower_sum (L s : ℕ) (hL : 2 ≤ L) :
    ∑ h ∈ range s, (1 : ℝ) / (L ^ (2 ^ h)) ≤ 2 / L := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  calc
    _ ≤ ∑ h ∈ range s, (1 / (L : ℝ)) * ((1 : ℝ) / 2) ^ h := by
      apply sum_le_sum
      intro h _
      have bound : (L : ℝ) * 2 ^ h ≤ ((L ^ (2 ^ h)) : ℝ) := by exact_mod_cast tower_grows L h hL
      calc
        _ ≤ 1 / ((L : ℝ) * 2 ^ h) := one_div_le_one_div_of_le (by positivity) bound
        _ = _ := by rw [div_pow]; simp [div_eq_mul_inv, mul_comm]
    _ = (1 / (L : ℝ)) * ∑ h ∈ range s, ((1 : ℝ) / 2) ^ h := (mul_sum ..).symm
    _ ≤ (1 / (L : ℝ)) * (1 / (1 - (1 : ℝ) / 2)) := by
      exact mul_le_mul_of_nonneg_left (geometric_bound _ (by norm_num) (by norm_num) s) (by positivity)
    _ = _ := by ring

lemma reflected_decay_sum (s u : ℕ) :
    ∑ h ∈ range s, ((2 : ℝ) / 3) ^ (u + (s - 1 - h)) ≤ 3 * ((2 : ℝ) / 3) ^ u := by
  rw [sum_range_reflect (fun j => ((2 : ℝ) / 3) ^ (u + j)) s]
  simp_rw [pow_add]
  rw [← mul_sum]
  have h := geometric_bound ((2 : ℝ) / 3) (by norm_num) (by norm_num) s
  norm_num at h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- A positive fraction of the parameter interval survives all the shells
once the fixed bottom threshold and the number of digits are large enough. -/
lemma all_shells_bound (C D t L s u : ℕ) (hc : 0 < C) (hd : 0 < D)
    (hL : 2 ≤ L) (htL : t ≤ L) (hdL : D ≤ L) (hu : 1 ≤ u) :
    let collisions (C D X i p : ℕ) := (Ico X (2 * X)).filter fun y =>
      Nat.ModEq (p ^ 2) (C * y ^ D) (i + 1) ∨
        (C * y ^ D - 1) % p = i ∧ ¬ p ∣ (C * y ^ D - 1).centralBinom
    let shellPrimes (C z : ℕ) := ((Ioc z (z ^ 2)).filter Nat.Prime).filter fun p => ¬ p ∣ C
    let shellExceptions (C D t X z : ℕ) := (shellPrimes C z).biUnion fun p =>
      (range t).biUnion fun i => collisions C D X i p
    let X := ((L ^ (2 ^ s))) ^ (u + 1)
    (((range s).biUnion (fun h => shellExceptions C D t X ((L ^ (2 ^ h))))).card : ℝ) ≤
      12 * X * D * t * (2 / L + 3 * ((2 : ℝ) / 3) ^ u) := by
  intro collisions shellPrimes shellExceptions
  classical
  dsimp only
  let X := ((L ^ (2 ^ s))) ^ (u + 1)
  let mass : ℝ := 12 * X * D * t
  have hmass : 0 ≤ mass := by dsimp [mass]; positivity
  calc
    _ ≤ ∑ h ∈ range s, ((shellExceptions C D t X ((L ^ (2 ^ h)))).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := range s) (t := fun h => shellExceptions C D t X ((L ^ (2 ^ h)))))
    _ ≤ ∑ h ∈ range s, mass * (1 / (L ^ (2 ^ h)) + ((2 : ℝ) / 3) ^ (u + (s - 1 - h))) := by
      apply sum_le_sum
      intro h hh
      have wz : L ≤ (L ^ (2 ^ h)) := by
        apply le_trans _ (tower_grows L h hL)
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left L (pow_pos (by decide : 0 < 2) h)
      simpa only [Nat.cast_pow] using
        shell_bound C D t X (L ^ (2 ^ h)) (u + (s - 1 - h)) hc hd (by omega) (htL.trans wz)
          (hdL.trans wz) (by omega) (tower_covers L s u h hL (mem_range.mp hh))
    _ = mass * ((∑ h ∈ range s, (1 : ℝ) / (L ^ (2 ^ h))) +
        ∑ h ∈ range s, ((2 : ℝ) / 3) ^ (u + (s - 1 - h))) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (inverse_tower_sum L s hL) (reflected_decay_sum s u)) hmass

lemma covered_by_shell (L s p : ℕ) (hL : L < p) (hW : p ≤ (L ^ (2 ^ s))) :
    ∃ h < s, (L ^ (2 ^ h)) < p ∧ p ≤ ((L ^ (2 ^ h))) ^ 2 := by
  induction s with
  | zero => simp at hW; omega
  | succ s ih =>
    by_cases old : p ≤ (L ^ (2 ^ s))
    · obtain ⟨h, hs, hp⟩ := ih old
      exact ⟨h, by omega, hp⟩
    · exact ⟨s, Nat.lt_succ_self _, Nat.lt_of_not_ge old, (tower_step L s) ▸ hW⟩

lemma sieve_constants (D t : ℕ) :
    ∃ L u : ℕ, 2 ≤ L ∧ t ≤ L ∧ D ≤ L ∧ 1 ≤ u ∧
      (12 : ℝ) * D * t * (2 / L + 3 * ((2 : ℝ) / 3) ^ u) < 1 := by
  let A := 12 * (D + 1) * (t + 1)
  let L := 8 * A + t + D + 2
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hL : 0 < L := by dsimp [L]; omega
  have hAR : 0 < (A : ℝ) := by exact_mod_cast hA
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  have hmass : (12 : ℝ) * D * t ≤ A := by dsimp [A]; push_cast; nlinarith
  obtain ⟨u, small⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (12 * A) by positivity) (show (2 : ℝ) / 3 < 1 by norm_num)
  have decay : ((2 : ℝ) / 3) ^ (u + 1) < 1 / (12 * A) := by
    rw [pow_succ]
    apply lt_of_le_of_lt _ small
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) u]
  have hterm : (A : ℝ) * (2 / L) < 1 / 2 := by
    have hl : 4 * (A : ℝ) < L := by exact_mod_cast (show 4 * A < L by dsimp [L]; omega)
    field_simp
    linarith
  have hdec : (A : ℝ) * (3 * ((2 : ℝ) / 3) ^ (u + 1)) < 1 / 4 := by
    have h := (lt_div_iff₀ (show 0 < (12 : ℝ) * A by positivity)).mp decay
    linarith
  refine ⟨L, u + 1, by dsimp [L]; omega, by dsimp [L]; omega, by dsimp [L]; omega,
    Nat.succ_pos _, ?_⟩
  calc
    _ ≤ (A : ℝ) * (2 / L + 3 * ((2 : ℝ) / 3) ^ (u + 1)) :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ < 1 := by rw [mul_add]; linarith

lemma surviving_parameter (C D t L s u : ℕ) (hc : 0 < C) (hd : 0 < D)
    (hL : 2 ≤ L) (htL : t ≤ L) (hdL : D ≤ L) (hu : 1 ≤ u)
    (density : (12 : ℝ) * D * t * (2 / L + 3 * ((2 : ℝ) / 3) ^ u) < 1) :
    let X := ((L ^ (2 ^ s))) ^ (u + 1)
    ∃ y ∈ Ico X (2 * X), ∀ p : ℕ, p.Prime → L < p → p ≤ (L ^ (2 ^ s)) → ¬ p ∣ C →
      ∀ i < t, ¬ Nat.ModEq (p ^ 2) (C * y ^ D) (i + 1) ∧
        ((C * y ^ D - 1) % p = i → p ∣ (C * y ^ D - 1).centralBinom) := by
  classical
  dsimp only
  let collisions (C D X i p : ℕ) := (Ico X (2 * X)).filter fun y =>
    Nat.ModEq (p ^ 2) (C * y ^ D) (i + 1) ∨
      (C * y ^ D - 1) % p = i ∧ ¬ p ∣ (C * y ^ D - 1).centralBinom
  let shellPrimes (C z : ℕ) := ((Ioc z (z ^ 2)).filter Nat.Prime).filter fun p => ¬ p ∣ C
  let shellExceptions (C D t X z : ℕ) := (shellPrimes C z).biUnion fun p =>
    (range t).biUnion fun i => collisions C D X i p
  let X := ((L ^ (2 ^ s))) ^ (u + 1)
  let E := (range s).biUnion fun h => shellExceptions C D t X ((L ^ (2 ^ h)))
  have hX : 0 < X := pow_pos (pow_pos (by omega : 0 < L) _) _
  have bound := all_shells_bound C D t L s u hc hd hL htL hdL hu
  have hltR : (E.card : ℝ) < X := calc
    _ ≤ 12 * X * D * t * (2 / L + 3 * ((2 : ℝ) / 3) ^ u) := bound
    _ = (X : ℝ) * (12 * D * t * (2 / L + 3 * ((2 : ℝ) / 3) ^ u)) := by ring
    _ < (X : ℝ) * 1 := mul_lt_mul_of_pos_left density (by exact_mod_cast hX)
    _ = _ := mul_one _
  have hlt : E.card < (Ico X (2 * X)).card := by
    rw [Nat.card_Ico, show 2 * X - X = X by omega]
    exact_mod_cast hltR
  obtain ⟨y, hy, hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨y, hy, ?_⟩
  intro p hp hlow htop hcop i hit
  obtain ⟨h, hhs, hz, hpz⟩ := covered_by_shell L s p hlow htop
  have inS : p ∈ shellPrimes C ((L ^ (2 ^ h))) := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz, hpz⟩, hp⟩, hcop⟩
  have clean : y ∉ collisions C D X i p := by
    intro col
    exact hnot (mem_biUnion.mpr ⟨h, mem_range.mpr hhs, mem_biUnion.mpr
      ⟨p, inS, mem_biUnion.mpr ⟨i, mem_range.mpr hit, col⟩⟩⟩)
  constructor
  · intro hsq
    exact clean (mem_filter.mpr ⟨hy, Or.inl hsq⟩)
  · intro low
    by_contra noCarry
    exact clean (mem_filter.mpr ⟨hy, Or.inr ⟨low, noCarry⟩⟩)

lemma residue_of_entry {n i p : ℕ} (hin : i ≤ n) (hip : i < p) (h : p ∣ n - i) :
    n % p = i := by
  have heq := ((Nat.modEq_iff_dvd' hin).mpr h).symm
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hip] using heq

lemma valuation_from_simple_factors {n t p : ℕ} (hp : p.Prime) (ht : t ≤ n) (big : t < p)
    (good : ∀ i < t, p ∣ n - i → ¬ p ^ 2 ∣ n - i ∧ p ∣ n.centralBinom) :
    ∑ i ∈ range t, padicValNat p (n - i) ≤ padicValNat p n.centralBinom := by
  classical
  by_cases present : ∃ i < t, p ∣ n - i
  · obtain ⟨i, hi, hdiv⟩ := present
    obtain ⟨hnosq, hcarry⟩ := good i hi hdiv
    have hval : padicValNat p (n - i) ≤ 1 := by
      by_contra! larger
      exact hnosq ((padicValNat_dvd_iff_le_of_ne_one hp.ne_one (by omega : n - i ≠ 0)).mpr larger)
    have hc : 1 ≤ padicValNat p n.centralBinom :=
      (padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Nat.centralBinom_ne_zero n)).mp (by simpa using hcarry)
    calc
      _ = padicValNat p (n - i) := by
        apply sum_eq_single i
        · intro j hj hne
          have hjt := mem_range.mp hj
          apply padicValNat.eq_zero_of_not_dvd
          intro hother
          exact hne ((residue_of_entry (by omega) (by omega) hother).symm.trans
            (residue_of_entry (by omega) (by omega) hdiv))
        · intro h
          exact (h (mem_range.mpr hi)).elim
      _ ≤ _ := hval.trans hc
  · push Not at present
    have hz : ∑ i ∈ range t, padicValNat p (n - i) = 0 :=
      sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (present i (mem_range.mp hi))
    rw [hz]
    exact Nat.zero_le _

open SmoothBlocks

/-- Every block member is power-smooth. At the same arbitrarily large
aligned endpoints the required valuation inequality holds for every prime
with p^K ≤ n, for one fixed K, and for every prime with n < p^H. -/
lemma valuations_outside_power_window (t H M : ℕ) (hM : 0 < M) :
    ∃ K : ℕ, 0 < K ∧ ∀ lower : ℕ, ∃ n : ℕ, lower < n ∧ t ≤ n ∧ M ∣ n + 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
        (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n) ∧
      ∀ p : ℕ, p.Prime → (p ^ K ≤ n ∨ n < p ^ H) →
        ∑ i ∈ range t, padicValNat p (n - i) ≤ padicValNat p n.centralBinom := by
  classical
  obtain ⟨C₀, D, hc₀, hd, hm₀, family⟩ := smooth_polynomial_family t H M hM
  obtain ⟨L, u, hL, htL, hdL, hu, density⟩ := sieve_constants D t
  let K := (2 * D + 1) * (u + 1)
  refine ⟨K, Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), ?_⟩
  intro lower
  let A := t.factorial * L.factorial
  let C := C₀ * A ^ D
  let s := lower + C + 2
  let W := (L ^ (2 ^ s))
  let X := W ^ (u + 1)
  have hA : 0 < A := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hc : 0 < C := Nat.mul_pos hc₀ (pow_pos hA D)
  have grow : s < W := calc
    s < 2 ^ s := Nat.lt_two_pow_self
    _ ≤ L * 2 ^ s := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (2 ^ s) (show 1 ≤ L by omega))
    _ ≤ W := tower_grows L s hL
  have hW : 0 < W := by omega
  have hWX : W ≤ X := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hW (Nat.succ_pos u) : W ^ 1 ≤ X)
  obtain ⟨y, hyr, survives⟩ := surviving_parameter C D t L s u hc hd hL htL hdL hu density
  obtain ⟨hXy, hyX⟩ := mem_Ico.mp hyr
  change X ≤ y at hXy
  change y < 2 * X at hyX
  have hcx : C ≤ X := by dsimp [s] at grow; omega
  have hx2 : 2 ≤ X := by dsimp [s] at grow; omega
  have hy : 0 < y := by omega
  let N := C * y ^ D
  let n := N - 1
  have hyN : y ≤ N := calc
    y ≤ y ^ D := by simpa only [pow_one] using (Nat.pow_le_pow_right hy hd : y ^ 1 ≤ y ^ D)
    _ ≤ N := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (y ^ D) hc)
  have hN : 0 < N := hy.trans_le hyN
  have hs : n + 1 = N := Nat.sub_add_cancel hN
  have repr : C₀ * (A * y) ^ D = N := by dsimp [N, C]; rw [mul_pow, Nat.mul_assoc]
  obtain ⟨htN, sm⟩ := family (A * y) (Nat.mul_pos hA hy)
  rw [repr] at htN sm
  have halign : A ∣ N := ((dvd_pow_self A hd.ne').trans (dvd_mul_left _ _)).trans (dvd_mul_right C (y ^ D))
  have hmod : M ∣ n + 1 := by
    rw [hs]; exact (hm₀.trans (dvd_mul_right _ _)).trans (dvd_mul_right C (y ^ D))
  have smooth (j : ℕ) (hj : 0 < j) (htj : j ≤ t) (p : ℕ) (hp : p.Prime) :
      (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n := by
    rw [hs]; have hv := sm j hj htj p hp; omega
  have bound : n < W ^ K := by
    have hy2 : y ≤ X ^ 2 := by
      rw [sq]
      exact hyX.le.trans (Nat.mul_le_mul_right X hx2)
    have hNX : N ≤ X ^ (2 * D + 1) := calc
      N ≤ X * (X ^ 2) ^ D := Nat.mul_le_mul hcx (Nat.pow_le_pow_left hy2 D)
      _ = X ^ (2 * D + 1) := by rw [← pow_mul, pow_succ']
    have hrepr : W ^ K = X ^ (2 * D + 1) := by
      change W ^ ((2 * D + 1) * (u + 1)) = (W ^ (u + 1)) ^ (2 * D + 1)
      rw [← pow_mul W (u + 1) (2 * D + 1), Nat.mul_comm (u + 1) (2 * D + 1)]
    rw [hrepr]
    exact lt_of_lt_of_le (by dsimp [n]; omega : n < N) hNX
  refine ⟨n, by dsimp [s] at grow; omega, by omega, hmod, smooth, ?_⟩
  intro p hp either
  let : Fact p.Prime := ⟨hp⟩
  rcases either with small | large
  · have below : p ≤ W := by
      by_contra! greater
      exact bound.not_ge ((Nat.pow_le_pow_left greater.le K).trans small)
    by_cases fixed : p ≤ L
    · have equal : ∑ i ∈ range t, padicValNat p (n - i) = ∑ i ∈ range t, padicValNat p (i + 1) := by
        apply sum_congr rfl
        intro i hi
        have align : (i + 1) * p ∣ n + 1 := by
          rw [hs]
          exact (Nat.mul_dvd_mul (Nat.dvd_factorial (Nat.succ_pos i) (mem_range.mp hi))
            (Nat.dvd_factorial hp.pos fixed)).trans halign
        simpa only [Nat.succ_eq_add_one, Nat.add_sub_add_right] using
          aligned_factor hp (Nat.succ_pos i) (Nat.succ_pos n) align
      rw [equal, factorial_valuation_sum]
      have facN : t.factorial ∣ n + 1 := by rw [hs]; exact (dvd_mul_right _ _).trans halign
      exact (padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Nat.centralBinom_ne_zero _)).mp
        (pow_padicValNat_dvd.trans (facN.trans (Nat.succ_dvd_centralBinom _)))
    · apply valuation_from_simple_factors hp (by omega) (by omega)
      intro i hit entry
      have lo : n % p = i := residue_of_entry (by omega) (by omega) entry
      have modEq : Nat.ModEq p (i + 1) N := by
        rw [← hs]
        exact ((Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr entry).add_right 1
      have unit : ¬ p ∣ C := by
        intro h
        have di : p ∣ i + 1 := Nat.modEq_zero_iff_dvd.mp (modEq.trans (h.trans (dvd_mul_right C (y ^ D))).modEq_zero_nat)
        have := Nat.le_of_dvd (Nat.succ_pos i) di
        omega
      obtain ⟨simple, carries⟩ := survives p hp (by omega) below unit i hit
      refine ⟨?_, carries lo⟩
      intro sqdiv
      apply simple
      change Nat.ModEq (p ^ 2) N (i + 1)
      rw [← hs]
      exact (((Nat.modEq_iff_dvd' (show i ≤ n by omega)).mpr sqdiv).add_right 1).symm
  · have hz : ∑ i ∈ range t, padicValNat p (n - i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have limit := smooth (i + 1) (Nat.succ_pos _) (mem_range.mp hi) p hp
      rw [Nat.add_sub_add_right] at limit
      by_contra! positive
      have pp : p ≤ p ^ padicValNat p (n - i) := by
        simpa only [pow_one] using (Nat.pow_le_pow_right hp.pos
          (show 1 ≤ padicValNat p (n - i) by omega))
      exact large.not_ge ((Nat.pow_le_pow_left pp H).trans limit)
    rw [hz]
    exact Nat.zero_le _

/-- The number of block primes still requiring a test is bounded independently
of the endpoint once all primes with p^K ≤ n have been settled. -/
lemma remaining_prime_count (n t K : ℕ) (hn : 1 < n) (ht : t ≤ n) :
    ((n.descFactorial t).primeFactors.filter fun p => n < p ^ K).card ≤ t * K := by
  let m := n.descFactorial t
  let S := m.primeFactors.filter fun p => n < p ^ K
  have factors : ∏ p ∈ S, p ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have bound : (∏ p ∈ S, p) ≤ n ^ t :=
    (Nat.le_of_dvd (Nat.descFactorial_pos.mpr ht) factors).trans (Nat.descFactorial_le_pow n t)
  apply (Nat.pow_le_pow_iff_right hn).mp
  calc
    n ^ S.card = ∏ _ ∈ S, n := by simp
    _ ≤ ∏ p ∈ S, p ^ K := Finset.prod_le_prod' (fun p hp => (mem_filter.mp hp).2.le)
    _ = (∏ p ∈ S, p) ^ K := by rw [Finset.prod_pow]
    _ ≤ (n ^ t) ^ K := Nat.pow_le_pow_left bound K
    _ = n ^ (t * K) := (pow_mul n t K).symm

end CarrySieve

namespace SmoothBlocks

/-- One positive constant works for all lower bounds and finite prime cutoffs.
At the selected endpoints the valuation test holds for every prime below a
fixed positive multiple of log n, and for every prime with n < p^H. -/
lemma valuations_outside_logarithmic_window (t H M : ℕ) (hM : 0 < M) :
    ∃ K : ℕ, 0 < K ∧ ∀ B lower : ℕ, ∃ n : ℕ, lower < n ∧ t ≤ n ∧ M ∣ n + 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
        (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n) ∧
      ∀ p : ℕ, p.Prime → (p ≤ B ∨ 4 ^ (K * p) ≤ n ∨ n < p ^ H) →
        ∑ i ∈ range t, padicValNat p (n - i) ≤ padicValNat p n.centralBinom := by
  obtain ⟨K, hK, witnesses⟩ := CarrySieve.valuations_outside_power_window t H M hM
  refine ⟨K, hK, ?_⟩
  intro B lower
  obtain ⟨n, hn, ht, align, smooth, checked⟩ := witnesses (max lower (B ^ K))
  refine ⟨n, lt_of_le_of_lt (le_max_left _ _) hn, ht, align, smooth, ?_⟩
  intro p hp conditions
  apply checked p hp
  rcases conditions with fixed | logarithmic | large
  · exact Or.inl ((Nat.pow_le_pow_left fixed K).trans ((le_max_right _ _).trans hn.le))
  · have hbase : p ≤ 4 ^ p :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) p)
    have hpower := Nat.pow_le_pow_left hbase K
    rw [← pow_mul, Nat.mul_comm p K] at hpower
    exact Or.inl (hpower.trans logarithmic)
  · exact Or.inr large

/-- For any block length, any alignment modulus, and any positive reciprocal
smoothness exponent H, there are arbitrarily large aligned endpoints where
every full prime-power factor in the block has H-th power at most n. -/
lemma aligned_power_smooth_blocks (t H M lower : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, lower < n ∧ t ≤ n ∧ M ∣ n + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
        (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n := by
  obtain ⟨_, _, result⟩ := valuations_outside_logarithmic_window t H M hM
  obtain ⟨n, hn, ht, ha, hs, _⟩ := result 0 lower
  exact ⟨n, hn, ht, ha, hs⟩

/-- At arbitrarily large aligned endpoints, every full prime-power factor is
small and the desired central-binomial inequality holds outside the interval
B < p ≤ n^(1/H). -/
lemma valuations_outside_middle (t H B M lower : ℕ) (hM : 0 < M) :
    ∃ n : ℕ, lower < n ∧ t ≤ n ∧ M ∣ n + 1 ∧
      (∀ j : ℕ, 0 < j → j ≤ t → ∀ p : ℕ, p.Prime →
        (p ^ padicValNat p (n + 1 - j)) ^ H ≤ n) ∧
      ∀ p : ℕ, p.Prime → (p ≤ B ∨ n < p ^ H) →
        ∑ i ∈ range t, padicValNat p (n - i) ≤ padicValNat p n.centralBinom := by
  obtain ⟨_, _, result⟩ := valuations_outside_logarithmic_window t H M hM
  obtain ⟨n, hn, ht, ha, hs, checks⟩ := result B lower
  refine ⟨n, hn, ht, ha, hs, ?_⟩
  intro p hp h
  exact checks p hp (h.imp_right Or.inr)

end SmoothBlocks

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R2
