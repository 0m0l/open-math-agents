import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Standalone lemmas for a weak shifted-prime divisor theorem. -/

section

/-! Auxiliary finite counting lemmas for the shifted prime construction. -/

open Finset Filter
open scoped BigOperators

namespace ShiftedPrime

/-- Distinct prime divisors can be collected into a single divisor. -/
theorem prod_dvd_of_primes {s : Finset ℕ} {n : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hn : ∀ p ∈ s, p ∣ n) : (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hsub : s ⊆ insert p s := subset_insert _ _
    have hc : p.Coprime (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q (hsub hq))).2 (fun h => hps (h ▸ hq))
    rw [prod_insert hps]
    exact hc.mul_dvd_of_dvd_of_dvd (hn p (mem_insert_self _ _))
      (ih (fun q hq => hs q (hsub hq)) fun q hq => hn q (hsub hq))

/-- Choosing the cofactor of the largest available divisor gives a common shifted-prime modulus. -/
theorem cofactorFiber {P : Finset ℕ} {X B D C : ℕ} (hP : P.Nonempty)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ X) (hB : 0 < B) (hD : 0 < D)
    (hd : ∀ p ∈ P, ∃ d, D ≤ d ∧ d ∣ B ∧ d ∣ p - 1)
    (hcard : X / D * C ≤ P.card) :
    ∃ (Q : Finset ℕ) (W : ℕ), Q ⊆ P ∧ Q.card = C ∧ 0 < W ∧ W ≤ X * B ∧
      ∀ p ∈ Q, (p - 1) ∣ W := by
  let g (p : ℕ) := B.gcd (p - 1)
  let f (p : ℕ) := (p - 1) / g p
  have hg (p : ℕ) (h : p ∈ P) : D ≤ g p := by
    obtain ⟨d, hD', hdB, hdp⟩ := hd p h
    exact hD'.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hB) (Nat.dvd_gcd hdB hdp))
  have heq (p : ℕ) : f p * g p = p - 1 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hf (p : ℕ) (h : p ∈ P) : f p ∈ Icc 1 (X / D) := by
    refine mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hD).2 ?_⟩
    · have hpos : 0 < p - 1 := by have := (hp p h).1.two_le; omega
      have hin : 0 < f p * g p := (heq p).symm ▸ hpos
      exact Nat.pos_of_mul_pos_right hin
    · calc
        f p * D ≤ f p * g p := Nat.mul_le_mul_left _ (hg p h)
        _ = p - 1 := heq p
        _ ≤ X := (Nat.sub_le _ _).trans (hp p h).2
  have ht : (Icc 1 (X / D)).Nonempty := by
    obtain ⟨p, hp⟩ := hP
    exact ⟨f p, hf p hp⟩
  have hb : (Icc 1 (X / D)).card • C ≤ (P.card : ℕ) := by
    simpa [Nat.card_Icc, nsmul_eq_mul] using hcard
  obtain ⟨r, hr, hrc⟩ :=
    exists_le_card_fiber_of_nsmul_le_card_of_maps_to hf ht hb
  obtain ⟨Q, hQ, hQC⟩ := exists_subset_card_eq (by simpa using hrc)
  have hrf := mem_Icc.mp hr
  refine ⟨Q, r * B, fun p hp => (mem_filter.mp (hQ hp)).1, hQC,
    Nat.mul_pos hrf.1 hB,
    Nat.mul_le_mul_right B (hrf.2.trans (Nat.div_le_self _ _)), ?_⟩
  intro p hp
  have hfr : f p = r := (mem_filter.mp (hQ hp)).2
  rw [← heq p, hfr]
  exact Nat.mul_dvd_mul_left r (Nat.gcd_dvd_left _ _)

end ShiftedPrime

end

section

/-! Complete and incomplete averages for products of local functions. -/

open Finset

namespace ShiftedPrime

theorem sum_range_zmod {m : ℕ} [NeZero m] (f : ZMod m → ℝ) :
    ∑ x ∈ range m, f (x : ZMod m) = ∑ x : ZMod m, f x := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv m).toEquiv
  intro x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact congrArg f (Fin.cast_val_eq_self x)

theorem sum_twomod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (f g : ℕ → ℝ) :
    ∑ n ∈ range (a * b), f (n % a) * g (n % b) =
      (∑ n ∈ range a, f n) * ∑ n ∈ range b, g n := by
  let : NeZero a := ⟨ha.ne'⟩
  let : NeZero b := ⟨hb.ne'⟩
  let : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  let F : ZMod a × ZMod b → ℝ := fun p => f p.1.val * g p.2.val
  calc
    _ = ∑ n ∈ range (a * b), F (ZMod.chineseRemainder hc (n : ZMod (a * b))) := by
      simp [F, map_natCast, ZMod.val_natCast]
    _ = ∑ n : ZMod (a * b), F (ZMod.chineseRemainder hc n) :=
      sum_range_zmod (fun n : ZMod (a * b) => F (ZMod.chineseRemainder hc n))
    _ = ∑ p : ZMod a × ZMod b, F p := (ZMod.chineseRemainder hc).toEquiv.sum_comp _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [F, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← sum_range_zmod (fun p : ZMod a => f p.val), ← sum_range_zmod (fun p : ZMod b => g p.val)]
      refine congrArg₂ (· * ·) ?_ ?_ <;> apply Finset.sum_congr rfl
      · intro x hx
        rw [ZMod.val_natCast_of_lt (mem_range.mp hx)]
      · intro x hx
        rw [ZMod.val_natCast_of_lt (mem_range.mp hx)]

theorem sum_prime_mods {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ range (∏ p ∈ s, p), (∏ p ∈ s, f p (n % p)) =
      ∏ p ∈ s, (∑ n ∈ range p, f p n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsub : s ⊆ insert a s := subset_insert _ _
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (hsub hp)
    have hap := hs a (mem_insert_self _ _)
    have hac : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hap (hs' q hq)).2 (fun h => ha (h ▸ hq))
    simp only [prod_insert ha]
    rw [← ih hs', ← sum_twomod hap.pos (prod_pos fun p hp => (hs' p hp).pos) hac]
    refine sum_congr rfl fun n hn => congrArg (f a (n % a) * ·) ?_
    refine prod_congr rfl fun p hp => congrArg (f p) ?_
    exact (Nat.mod_mod_of_dvd n (dvd_prod_of_mem id hp)).symm

noncomputable def localMean (p : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ range p, f n) / p

theorem complete_mean {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ range (∏ p ∈ s, p), (∏ p ∈ s, f p (n % p)) =
      (↑(∏ p ∈ s, p) : ℝ) * ∏ p ∈ s, localMean p (f p) := by
  rw [sum_prime_mods hs, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hs p hp).ne_zero
  unfold localMean
  field_simp

theorem incomplete_mean {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ s, ∀ n < p, |f p n| ≤ 1) (X : ℕ) :
    |(∑ n ∈ range X, ∏ p ∈ s, f p (n % p)) - (X : ℝ) * ∏ p ∈ s, localMean p (f p)| ≤
      2 * (↑(∏ p ∈ s, p) : ℝ) := by
  let A := ∏ p ∈ s, p
  let F (n : ℕ) := ∏ p ∈ s, f p (n % p)
  let u := ∏ p ∈ s, localMean p (f p)
  have hA : 0 < A := prod_pos fun p hp => (hs p hp).pos
  have hF (n : ℕ) : |F n| ≤ 1 := by
    unfold F
    rw [Finset.abs_prod]
    simpa using prod_le_prod (fun _ _ => abs_nonneg _) fun p hp =>
      hf p hp _ (Nat.mod_lt _ (hs p hp).pos)
  have hμ : |u| ≤ 1 := by
    unfold u
    rw [Finset.abs_prod]
    refine (prod_le_prod (g := fun _ => 1) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
    intro p hp
    have hpp : (0 : ℝ) < p := by exact_mod_cast (hs p hp).pos
    rw [localMean, abs_div, abs_of_pos hpp, div_le_iff₀ hpp, one_mul]
    calc
      _ ≤ ∑ n ∈ range p, |f p n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ range p, (1 : ℝ) := sum_le_sum fun n hn => hf p hp n (mem_range.mp hn)
      _ = _ := by simp
  have hper (k n : ℕ) : F (k * A + n) = F n := by
    refine prod_congr rfl fun p hp => congrArg (f p) ?_
    rcases dvd_prod_of_mem id hp with ⟨v, hv⟩
    rw [show A = p * v from hv, ← Nat.mul_assoc, Nat.mul_comm k p, Nat.mul_assoc, Nat.mul_add_mod]
  have hfull : ∑ n ∈ range A, F n = (A : ℝ) * u := complete_mean hs f
  have hmul (k : ℕ) : ∑ n ∈ range (k * A), F n = ((k * A : ℕ) : ℝ) * u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_add, add_mul, ← hfull]
      congr 1
      exact sum_congr rfl fun n _ => hper k n
  have hX : X / A * A + X % A = X := by simpa [Nat.mul_comm] using Nat.div_add_mod X A
  change |(∑ n ∈ range X, F n) - (X : ℝ) * u| ≤ 2 * (A : ℝ)
  rw [← hX, sum_range_add, hmul, Nat.cast_add, add_mul, add_sub_add_left_eq_sub]
  simp_rw [hper]
  have hr : (↑(X % A) : ℝ) ≤ (A : ℝ) := by exact_mod_cast (Nat.mod_lt X hA).le
  have hb : |∑ n ∈ range (X % A), F n| ≤ (X % A : ℕ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := range (X % A)) (g := fun _ => (1 : ℝ)) fun n _ => hF n
  calc
    _ ≤ |∑ n ∈ range (X % A), F n| + |(↑(X % A) : ℝ) * u| := abs_sub _ _
    _ ≤ (↑(X % A) : ℝ) + (↑(X % A) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (↑(X % A) : ℝ) from Nat.cast_nonneg _)]
      exact add_le_add hb (mul_le_of_le_one_right (Nat.cast_nonneg _) hμ)
    _ ≤ 2 * (A : ℝ) := by linarith

end ShiftedPrime

end

section

/-! An upper sieve from orthogonal products of centered congruence indicators. -/

open Finset
open scoped BigOperators

namespace ShiftedPrime

def primeProd (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

noncomputable def w (p : ℕ) : ℝ := ((p : ℝ) - 1)⁻¹

noncomputable def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, w p

noncomputable def density (s : Finset ℕ) : ℝ := ∏ p ∈ s, (p : ℝ)⁻¹

theorem weight_nonneg {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 ≤ weight s :=
  prod_nonneg fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (hs p hp).one_le))

theorem density_nonneg (s : Finset ℕ) : 0 ≤ density s :=
  prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

theorem primeProd_mono {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, p.Prime) :
    primeProd s ≤ primeProd t := by
  unfold primeProd
  exact prod_le_prod_of_subset_of_one_le' hst fun p hp _ => (ht p hp).one_le

def shortSets (R : ℕ) : Finset (Finset ℕ) :=
  (Nat.primesLE R).powerset.filter fun s => primeProd s ≤ R

theorem short_mem {R : ℕ} {s : Finset ℕ} :
    s ∈ shortSets R ↔ (∀ p ∈ s, p ≤ R ∧ p.Prime) ∧ primeProd s ≤ R := by
  simp [shortSets, Nat.mem_primesLE, Finset.subset_iff]

theorem short_down {R : ℕ} {s t : Finset ℕ} (hs : s ∈ shortSets R) (ht : t ⊆ s) :
    t ∈ shortSets R := by
  obtain ⟨hprime, hle⟩ := short_mem.mp hs
  exact short_mem.mpr ⟨fun p hp => hprime p (ht hp),
    (primeProd_mono ht fun p hp => (hprime p hp).2).trans hle⟩

theorem short_primes {R : ℕ} {s : Finset ℕ} (hs : s ∈ shortSets R) :
    ∀ p ∈ s, p.Prime := fun p hp => ((short_mem.mp hs).1 p hp).2

theorem short_card (R : ℕ) : (shortSets R).card ≤ R := by
  calc
    _ ≤ (Icc 1 R).card := card_le_card_of_injOn primeProd
      (fun s hs => mem_Icc.mpr ⟨prod_pos fun p hp => (short_primes hs p hp).pos, (short_mem.mp hs).2⟩)
      (fun s hs t ht h => by
        simpa [primeProd, Nat.primeFactors_prod (short_primes hs),
          Nat.primeFactors_prod (short_primes ht)] using congrArg Nat.primeFactors h)
    _ = R := by simp [Nat.card_Icc]

noncomputable def sieveMass (R : ℕ) : ℝ := ∑ s ∈ shortSets R, weight s

theorem sieveMass_one_le {R : ℕ} (hR : 1 ≤ R) : 1 ≤ sieveMass R := by
  have hmem : ∅ ∈ shortSets R := short_mem.mpr ⟨by simp, by simpa [primeProd] using hR⟩
  simpa [sieveMass, weight] using single_le_sum (f := weight)
    (fun _ h => weight_nonneg (short_primes h)) hmem

noncomputable def localSieve (p r : ℕ) : ℝ := if r = 0 then -1 else w p

noncomputable def localHit (r : ℕ) : ℝ := if r = 1 then 1 else 0

noncomputable def hit (s : Finset ℕ) (n : ℕ) : ℝ :=
  ∏ p ∈ s, localHit (n % p)

noncomputable def sieve (R n : ℕ) : ℝ :=
  ((∑ s ∈ shortSets R, ∏ p ∈ s, localSieve p (n % p)) / sieveMass R) ^ 2

theorem sieve_prime {R n : ℕ} (hR : 1 ≤ R) (hn : n.Prime) (h : R < n) : sieve R n = 1 := by
  unfold sieve
  have hne : ∀ s ∈ shortSets R, ∏ p ∈ s, localSieve p (n % p) = weight s := by
    intro s hs
    apply prod_congr rfl
    intro p hp
    have hlt := (((short_mem.mp hs).1 p hp).1).trans_lt h
    have hndvd : ¬ p ∣ n := fun h' =>
      hlt.ne ((Nat.prime_dvd_prime_iff_eq (short_primes hs p hp) hn).mp h')
    simp [localSieve, Nat.dvd_iff_mod_eq_zero.not.mp hndvd]
  rw [sum_congr rfl hne]
  change (sieveMass R / sieveMass R) ^ 2 = 1
  rw [div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (sieveMass_one_le hR))), one_pow]

theorem localSieve_abs {p : ℕ} (hp : p.Prime) (r : ℕ) : |localSieve p r| ≤ 1 := by
  have hreal : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hr : r = 0
  · simp [localSieve, hr]
  · simp only [localSieve, hr, if_false, w]
    rw [abs_inv, abs_of_nonneg (by linarith : 0 ≤ (p : ℝ) - 1)]
    exact inv_le_one_of_one_le₀ (by linarith)

theorem localHit_abs (r : ℕ) : |localHit r| ≤ 1 := by
  unfold localHit
  split <;> norm_num

theorem localMean_01 {p : ℕ} (hp : 0 < p) (a b : ℝ) :
    localMean p (fun n => if n = 0 then a else b) = (a + ((p : ℝ) - 1) * b) / p := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simp [localMean, Finset.sum_range_succ', Nat.cast_succ, nsmul_eq_mul, add_comm]

theorem localMean_sieve {p : ℕ} (hp : p.Prime) : localMean p (localSieve p) = 0 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold localSieve
  rw [localMean_01 hp.pos]
  simp [w, ne_of_gt (sub_pos.mpr hp')]

theorem localMean_sieve_sq {p : ℕ} (hp : p.Prime) :
    localMean p (fun n => localSieve p n * localSieve p n) = w p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hF : (fun n => localSieve p n * localSieve p n) =
      (fun n => if n = 0 then (1 : ℝ) else w p * w p) := by
    funext n
    by_cases h : n = 0 <;> simp [localSieve, h]
  rw [hF, localMean_01 hp.pos]
  dsimp [w]
  field_simp [ne_of_gt (sub_pos.mpr hp')]
  ring

theorem localMean_hit {p : ℕ} (hp : p.Prime) (f : ℕ → ℝ) :
    localMean p (fun n => f n * localHit n) = f 1 / p := by
  unfold localMean localHit
  simp [mul_ite, mem_range.mpr hp.one_lt]

noncomputable def localTerm (s t a : Finset ℕ) (p r : ℕ) : ℝ :=
  ((if p ∈ s then localSieve p r else 1) * (if p ∈ t then localSieve p r else 1)) *
    (if p ∈ a then localHit r else 1)

theorem localTerm_abs {s t a : Finset ℕ} {p : ℕ} (hp : p.Prime) (r : ℕ) :
    |localTerm s t a p r| ≤ 1 := by
  unfold localTerm
  simp only [abs_mul]
  have hs : |if p ∈ s then localSieve p r else 1| ≤ 1 := by
    split <;> simp [localSieve_abs hp r]
  have ht : |if p ∈ t then localSieve p r else 1| ≤ 1 := by
    split <;> simp [localSieve_abs hp r]
  have ha : |if p ∈ a then localHit r else 1| ≤ 1 := by
    split <;> simp [localHit_abs r]
  simpa only [one_mul] using mul_le_mul (mul_le_mul hs ht (abs_nonneg _) zero_le_one)
    ha (abs_nonneg _) (by norm_num)

theorem prod_ite_mem {s t : Finset ℕ} (h : t ⊆ s) (f : ℕ → ℝ) :
    (∏ p ∈ s, if p ∈ t then f p else 1) = ∏ p ∈ t, f p := by
  rw [← prod_filter]
  congr 1
  ext p
  simp only [mem_filter]
  exact ⟨And.right, fun hp => ⟨h hp, hp⟩⟩

theorem localTerm_prod (s t a : Finset ℕ) (n : ℕ) :
    (∏ p ∈ (s ∪ t) ∪ a, localTerm s t a p (n % p)) =
      (∏ p ∈ s, localSieve p (n % p)) * (∏ p ∈ t, localSieve p (n % p)) * hit a n := by
  simp only [localTerm, prod_mul_distrib, hit]
  rw [prod_ite_mem (subset_union_left.trans subset_union_left),
      prod_ite_mem (subset_union_right.trans subset_union_left), prod_ite_mem subset_union_right]

theorem localTerm_mean {p : ℕ} (hp : p.Prime) (s t a : Finset ℕ) :
    localMean p (localTerm s t a p) =
      if p ∈ a then (p : ℝ)⁻¹ * (if p ∈ s then w p else 1) * (if p ∈ t then w p else 1)
      else if p ∈ s ∩ t then w p else if p ∈ s ∪ t then 0 else 1 := by
  unfold localTerm
  by_cases ha : p ∈ a
  · simp only [ha, if_true]
    rw [localMean_hit hp]
    by_cases hs : p ∈ s <;> by_cases ht : p ∈ t <;>
      simp [hs, ht, localSieve, div_eq_mul_inv] <;> ring
  · by_cases hs : p ∈ s <;> by_cases ht : p ∈ t <;>
      simp only [ha, hs, ht, if_true, if_false, mul_one, one_mul, mem_inter, mem_union,
        true_and, false_and, and_false, or_false, true_or, false_or,
        localMean_sieve_sq hp, localMean_sieve hp]
    simp [localMean, hp.ne_zero]

theorem term_main {s t a : Finset ℕ} (hp : ∀ p ∈ (s ∪ t) ∪ a, p.Prime) :
    (∏ p ∈ (s ∪ t) ∪ a, localMean p (localTerm s t a p)) =
      density a * (if s \ a = t \ a then weight s * weight (t ∩ a) else 0) := by
  classical
  set b := (s ∪ t) ∪ a
  have hab : a ⊆ b := subset_union_right
  rw [← prod_sdiff (f := fun p => localMean p (localTerm s t a p)) hab]
  have hA : (∏ p ∈ a, localMean p (localTerm s t a p)) =
      density a * weight (s ∩ a) * weight (t ∩ a) := by
    calc
      _ = ∏ p ∈ a, (p : ℝ)⁻¹ * (if p ∈ s ∩ a then w p else 1) *
          (if p ∈ t ∩ a then w p else 1) := by
        refine prod_congr rfl fun p hpa => ?_
        simp [localTerm_mean (hp p (hab hpa)), Finset.mem_inter, hpa]
      _ = _ := by
        simp only [prod_mul_distrib, density, weight]
        rw [prod_ite_mem inter_subset_right, prod_ite_mem inter_subset_right]
  rw [hA]
  by_cases h : s \ a = t \ a
  · rw [if_pos h]
    have hb : b \ a = s \ a := by
      ext p
      have hh : p ∈ s \ a ↔ p ∈ t \ a := by rw [h]
      simp [b] at hh ⊢
      tauto
    rw [hb]
    have hf : (∏ p ∈ s \ a, localMean p (localTerm s t a p)) = weight (s \ a) := by
      refine prod_congr rfl fun p hp' => ?_
      have hpt : p ∈ t \ a := h ▸ hp'
      simp [localTerm_mean (hp p (by simp [b, (mem_sdiff.mp hp').1])) s t a,
        (mem_sdiff.mp hp').1, (mem_sdiff.mp hp').2, (mem_sdiff.mp hpt).1]
    rw [hf]
    simp only [weight]
    rw [← prod_inter_mul_prod_sdiff s a w]
    ring
  · rw [if_neg h, mul_zero]
    suffices hex : ∃ p ∈ b \ a, localMean p (localTerm s t a p) = 0 by
      obtain ⟨p, hp, he⟩ := hex
      rw [prod_eq_zero hp he, zero_mul]
    obtain ⟨p, hdiff⟩ : ∃ p, ¬ (p ∈ s \ a ↔ p ∈ t \ a) := by
      by_contra! hn
      exact h (Finset.ext hn)
    have hpa : p ∉ a := by
      intro hin
      simp [hin] at hdiff
    have hpt : p ∈ s ∪ t := by
      by_contra! hn
      simp only [mem_union, not_or] at hn
      simp [hn.1, hn.2] at hdiff
    have hpn : p ∉ s ∩ t := by
      intro hin
      obtain ⟨hps,hpt'⟩ := mem_inter.mp hin
      simp [hps,hpt'] at hdiff
    have hpb : p ∈ b := mem_union_left _ hpt
    exact ⟨p, mem_sdiff.mpr ⟨hpb, hpa⟩, by simp [localTerm_mean (hp p hpb), hpa, hpt, hpn]⟩

noncomputable def sieveSum (R X : ℕ) (a : Finset ℕ) : ℝ :=
  ∑ n ∈ range X, sieve R n * hit a n

noncomputable def mainCoeff (R : ℕ) (a : Finset ℕ) : ℝ :=
  ∑ s ∈ shortSets R, ∑ t ∈ shortSets R,
    if s \ a = t \ a then weight s * weight (t ∩ a) else 0

theorem coeff_bounds (R : ℕ) {a : Finset ℕ} (ha : ∀ p ∈ a, p.Prime) :
    sieveMass R ≤ mainCoeff R a ∧
      mainCoeff R a ≤ sieveMass R * (∏ p ∈ a, (1 + w p)) := by
  classical
  have hw (s : Finset ℕ) (hs : s ∈ shortSets R) :
      weight s ≤ (∑ t ∈ shortSets R, if s \ a = t \ a then weight s * weight (t ∩ a) else 0) := by
    have hmem := short_down hs (sdiff_subset (t := a))
    have hempty : (s \ a) ∩ a = ∅ := by ext p; simp
    have heq : (s \ a) \ a = s \ a := by ext p; simp
    have hle := single_le_sum (a := s \ a) (s := shortSets R)
      (f := fun t => if s \ a = t \ a then weight s * weight (t ∩ a) else 0)
      (fun t ht => by
        split
        · exact mul_nonneg (weight_nonneg (short_primes hs))
            (weight_nonneg fun p hp => ha p (mem_inter.mp hp).2)
        · exact le_rfl) hmem
    simpa [hempty, heq, weight] using hle
  refine ⟨sum_le_sum hw, ?_⟩
  unfold mainCoeff sieveMass
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  rw [← sum_filter, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg (short_primes hs))
  let S := (shortSets R).filter fun t => s \ a = t \ a
  have hinj : Set.InjOn (fun t : Finset ℕ => t ∩ a) S := by
    intro t ht u hu h
    have h' := (mem_filter.mp ht).2.symm.trans (mem_filter.mp hu).2
    ext p
    have h₁ := Finset.ext_iff.mp h p
    have h₂ := Finset.ext_iff.mp h' p
    simp only [mem_inter, mem_sdiff] at h₁ h₂
    by_cases hp : p ∈ a
    · simpa [hp] using h₁
    · simpa [hp] using h₂
  have hs' : S.image (fun t => t ∩ a) ⊆ a.powerset := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr inter_subset_right
  change (∑ t ∈ S, weight (t ∩ a)) ≤ _
  rw [← sum_image hinj]
  refine (sum_le_sum_of_subset_of_nonneg hs' (fun t ht _ =>
    weight_nonneg fun p hp => ha p (mem_powerset.mp ht hp))).trans_eq ?_
  simpa only [weight, prod_const_one, mul_one, add_comm] using (prod_add w (fun _ => (1 : ℝ)) a).symm

theorem prod_union_le (s t : Finset ℕ) (h : ∀ p ∈ s ∪ t, p.Prime) :
    primeProd (s ∪ t) ≤ primeProd s * primeProd t := by
  have hd : Disjoint s (t \ s) := disjoint_left.mpr fun p hp h => (mem_sdiff.mp h).2 hp
  have hu : s ∪ (t \ s) = s ∪ t := by ext p; simp
  have hm := primeProd_mono (sdiff_subset (t := s)) (fun p hp => h p (mem_union_right _ hp))
  rw [← hu]
  change (∏ p ∈ s ∪ (t \ s), p) ≤ _
  rw [prod_union hd]
  exact Nat.mul_le_mul_left _ hm

theorem sieve_approx {R X : ℕ} (hR : 1 ≤ R) {a : Finset ℕ} (ha : ∀ p ∈ a, p.Prime) :
    |sieveSum R X a - (X : ℝ) * (density a * mainCoeff R a) / sieveMass R ^ 2| ≤
      2 * (R : ℝ) ^ 4 * (primeProd a : ℝ) := by
  classical
  let C := sieveMass R
  let S := shortSets R
  have hC : 1 ≤ C := sieveMass_one_le hR
  have hnear (s : Finset ℕ) (hs : s ∈ S) (t : Finset ℕ) (ht : t ∈ S) :
      |(∑ n ∈ range X, (∏ p ∈ s, localSieve p (n % p)) *
          (∏ p ∈ t, localSieve p (n % p)) * hit a n) -
        (X : ℝ) * (density a * (if s \ a = t \ a then weight s * weight (t ∩ a) else 0))| ≤
        2 * (R : ℝ) ^ 2 * (primeProd a : ℝ) := by
    have hU : ∀ p ∈ (s ∪ t) ∪ a, p.Prime := by
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · rcases mem_union.mp hp with hp | hp
        · exact short_primes hs p hp
        · exact short_primes ht p hp
      · exact ha p hp
    have hD : primeProd ((s ∪ t) ∪ a) ≤ R ^ 2 * primeProd a := by
      calc
        _ ≤ primeProd (s ∪ t) * primeProd a := prod_union_le _ _ hU
        _ ≤ (primeProd s * primeProd t) * primeProd a :=
          Nat.mul_le_mul_right _ (prod_union_le _ _ (fun p hp => hU p (mem_union_left _ hp)))
        _ ≤ _ := by
          rw [pow_two]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (short_mem.mp hs).2 (short_mem.mp ht).2)
    have hE := incomplete_mean hU (localTerm s t a)
      (fun p hp n _ => localTerm_abs (s := s) (t := t) (a := a) (hU p hp) n) X
    simp_rw [localTerm_prod, term_main hU] at hE
    refine hE.trans ?_
    have hDr : (primeProd ((s ∪ t) ∪ a) : ℝ) ≤ (R : ℝ) ^ 2 * (primeProd a : ℝ) := by exact_mod_cast hD
    change 2 * (primeProd ((s ∪ t) ∪ a) : ℝ) ≤ _
    linarith
  have hsieve : sieveSum R X a =
      (∑ s ∈ S, ∑ t ∈ S, ∑ n ∈ range X, (∏ p ∈ s, localSieve p (n % p)) *
          (∏ p ∈ t, localSieve p (n % p)) * hit a n) / C ^ 2 := by
    unfold sieveSum sieve
    change (∑ n ∈ range X, ((∑ s ∈ S, ∏ p ∈ s, localSieve p (n % p)) / C) ^ 2 * hit a n) = _
    simp_rw [div_pow, pow_two (∑ s ∈ S, _), sum_mul_sum, ← mul_div_right_comm, ← sum_div,
      sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_comm
  have hsum : (X : ℝ) * (density a * mainCoeff R a) =
     ∑ s ∈ S, ∑ t ∈ S, (X : ℝ) * (density a * (if s \ a = t \ a then weight s * weight (t ∩ a) else 0)) := by
    unfold mainCoeff
    simp only [mul_sum, S]
  rw [hsieve, hsum, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg C)]
  refine (div_le_self (abs_nonneg _) (by nlinarith)).trans ?_
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ (∑ s ∈ S, ∑ t ∈ S, 2 * (R : ℝ) ^ 2 * (primeProd a : ℝ)) := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun s hs => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => hnear s hs t ht)
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      have hSr : (S.card : ℝ) ≤ R := by exact_mod_cast short_card R
      calc
        _ = (S.card : ℝ) ^ 2 * (2 * (R : ℝ) ^ 2 * (primeProd a : ℝ)) := by ring
        _ ≤ (R : ℝ) ^ 2 * (2 * (R : ℝ) ^ 2 * (primeProd a : ℝ)) := by gcongr
        _ = _ := by ring

end ShiftedPrime

end

section

/-! A harmonic lower bound on the normalizing mass of the upper sieve. -/

open Finset

namespace ShiftedPrime

theorem squarefree_decomp (n : ℕ) (hn : 0 < n) :
    ∃ d m : ℕ, Squarefree d ∧ 0 < m ∧ n = d * m ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : Squarefree n
    · exact ⟨n, 1, h, by decide, by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at h
      push Not at h
      obtain ⟨p, hp, k, hak⟩ := h
      have hk : 0 < k := by
        by_contra! hk
        simp [Nat.eq_zero_of_le_zero hk] at hak
        omega
      have hpk : 1 < p * p := hp.one_lt.trans_le (by simpa using Nat.mul_le_mul_left p hp.one_le)
      have hlt : k < n := by
        rw [hak]
        simpa using Nat.mul_lt_mul_of_pos_right hpk hk
      obtain ⟨d, m, hd, hm, rfl⟩ := ih k hlt hk
      exact ⟨d, p * m, hd, Nat.mul_pos hp.pos hm, by rw [hak]; ring⟩

theorem square_sum_le (R : ℕ) : (∑ m ∈ Icc 1 R, ((m : ℝ) ^ 2)⁻¹) ≤ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hgen (r : ℕ) (hr : 1 ≤ r) :
        (∑ m ∈ Icc 1 r, ((m : ℝ) ^ 2)⁻¹) ≤ 2 - (r : ℝ)⁻¹ := by
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr'
        · norm_num
        have heq : Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) := by
          ext m
          simp only [mem_Icc, mem_insert]
          omega
        rw [heq, sum_insert (by simp)]
        have hpos : (0 : ℝ) < r := by positivity
        have hterm : (((r : ℝ) + 1) ^ 2)⁻¹ ≤ (r : ℝ)⁻¹ - ((r : ℝ) + 1)⁻¹ := by
          apply (le_sub_iff_add_le).mpr
          field_simp
          nlinarith
        push_cast
        linarith [ih hr']
    exact (hgen _ (by omega)).trans (sub_le_self _ (by positivity))

theorem density_le_weight {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    density s ≤ weight s := by
  apply prod_le_prod (fun _ _ => by positivity)
  intro p hp
  apply inv_anti₀
  · have hpp : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
    linarith
  · linarith

theorem log_le_sieveMass {R : ℕ} (hR : 1 ≤ R) : Real.log (R : ℝ) ≤ 2 * sieveMass R := by
  classical
  let S := (shortSets R) ×ˢ (Icc 1 R)
  let F : Finset ℕ × ℕ → ℝ := fun a => density a.1 * ((a.2 : ℝ) ^ 2)⁻¹
  have hchoose : ∀ n : ℕ, n ∈ Icc 1 R → ∃ a : Finset ℕ × ℕ,
      a ∈ S ∧ n = primeProd a.1 * a.2 ^ 2 := by
    intro n hn
    have hn' := mem_Icc.mp hn
    obtain ⟨d, m, hd, hm, he⟩ := squarefree_decomp n hn'.1
    have hdp : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
    have hdvd : d ∣ n := ⟨m ^ 2, he⟩
    have hdR : d ≤ R := (Nat.le_of_dvd hn'.1 hdvd).trans hn'.2
    have hmR : m ≤ R := by
      have hm' : m ≤ d * m ^ 2 := by
        have hp : m ≤ m ^ 2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < m) (show 1 ≤ (2 : ℕ) by decide)
        exact hp.trans (by simpa using Nat.mul_le_mul_right (m ^ 2) hdp)
      omega
    have hid : primeProd d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hd
    refine ⟨(d.primeFactors, m), mem_product.mpr ⟨?_, mem_Icc.mpr ⟨hm, hmR⟩⟩, ?_⟩
    · exact short_mem.mpr ⟨fun p hp => ⟨(Nat.le_of_dvd hdp (Nat.dvd_of_mem_primeFactors hp)).trans hdR,
        Nat.prime_of_mem_primeFactors hp⟩, hid.trans_le hdR⟩
    · simpa [hid] using he
  let g (n : ℕ) : Finset ℕ × ℕ := if h : n ∈ Icc 1 R then (hchoose n h).choose else (∅, 1)
  have hg (n : ℕ) (hn : n ∈ Icc 1 R) : g n ∈ S ∧ n = primeProd (g n).1 * (g n).2 ^ 2 := by
    dsimp only [g]
    rw [dif_pos hn]
    exact (hchoose n hn).choose_spec
  have hinj : Set.InjOn g (Icc 1 R : Finset ℕ) := by
    intro n hn m hm heq
    change n ∈ Icc 1 R at hn
    change m ∈ Icc 1 R at hm
    exact (hg n hn).2.trans (heq ▸ (hg m hm).2.symm)
  have hle : (∑ n ∈ Icc 1 R, (n : ℝ)⁻¹) ≤ ∑ a ∈ S, F a := by
    calc
      _ = ∑ a ∈ (Icc 1 R).image g, F a := by
        rw [sum_image hinj]
        apply sum_congr rfl
        intro n hn
        unfold F density
        rw [Finset.prod_inv_distrib]
        simpa only [primeProd, Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, mul_inv] using
          congrArg (fun x : ℕ => (x : ℝ)⁻¹) (hg n hn).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun a ha => by obtain ⟨n, hn, rfl⟩ := mem_image.mp ha; exact (hg n hn).1)
        (fun a _ _ => mul_nonneg (density_nonneg a.1) (by positivity))
  have hl : Real.log (R : ℝ) ≤ (∑ n ∈ Icc 1 R, (n : ℝ)⁻¹) := by
    have h := log_add_one_le_harmonic R
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact (Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ R))).trans h
  refine hl.trans (hle.trans ?_)
  change (∑ a ∈ (shortSets R) ×ˢ (Icc 1 R), F a) ≤ 2 * sieveMass R
  rw [show 2 * sieveMass R = ∑ i ∈ shortSets R, 2 * weight i by rw [sieveMass, Finset.mul_sum]]
  rw [sum_product]
  simp only [F]
  refine sum_le_sum (s := shortSets R) (fun s hs => ?_)
  rw [← Finset.mul_sum]
  calc
    _ ≤ weight s * 2 := mul_le_mul (density_le_weight (short_primes hs)) (square_sum_le R)
        (sum_nonneg fun _ _ => by positivity) (weight_nonneg (short_primes hs))
    _ = 2 * weight s := by ring
  

end ShiftedPrime

end

section

/-! A uniform supply of reciprocal prime mass in fixed-power bands. -/

open Finset Filter
open scoped Topology

namespace ShiftedPrime

theorem prime_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ x : ℕ in atTop, a * x / Real.log x ≤ (x.primeCounting : ℝ) ∧
        (x.primeCounting : ℝ) ≤ b * x / Real.log x := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a := Real.log 2 / 2
  let b := Real.log 4 + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨a, b, ha, hb, ?_⟩
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsmall := hlim.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < a / 2 by positivity))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  filter_upwards [eventually_ge_atTop 2, hsmall, hu] with x hx hl hu'
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hl' : Real.log ((x : ℝ) + 1) ≤ a * x := by
    change ‖Real.log (↑(x + 1 : ℕ) : ℝ)‖ ≤ a / 2 * ‖(↑(x + 1 : ℕ) : ℝ)‖ at hl
    have hnx : (0 : ℝ) ≤ ↑(x + 1 : ℕ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
      abs_of_nonneg hnx, Nat.cast_add, Nat.cast_one] at hl
    exact hl.trans (by nlinarith)
  constructor
  · refine le_trans ?_ (Chebyshev.pi_ge x)
    apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg _)
    dsimp [a] at *
    linarith
  · simpa [b] using hu'

def band (lower upper : ℕ) : Finset ℕ :=
  (Nat.primesLE upper).filter (fun p => lower < p)

theorem mem_band {p lower upper : ℕ} :
    p ∈ band lower upper ↔ lower < p ∧ p ≤ upper ∧ p.Prime := by
  simp [band, Nat.mem_primesLE, and_comm, and_left_comm]

theorem band_sum_eq_sub {l u : ℕ} (hlu : l ≤ u) (f : ℕ → ℝ) :
    ∑ p ∈ band l u, f p = (∑ p ∈ Nat.primesLE u, f p) - ∑ p ∈ Nat.primesLE l, f p := by
  have hsub : Nat.primesLE l ⊆ Nat.primesLE u := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hlu, (Nat.mem_primesLE.mp hp).2⟩
  have hset : band l u = Nat.primesLE u \ Nat.primesLE l := by
    ext p
    simp only [mem_band, Finset.mem_sdiff, Nat.mem_primesLE, not_and_or, not_le]
    tauto
  rw [hset, sum_sdiff_eq_sub hsub]

theorem band_card_eq {l u : ℕ} (hlu : l ≤ u) :
    ((band l u).card : ℝ) = (u.primeCounting : ℝ) - (l.primeCounting : ℝ) := by
  simpa [Nat.primesLE_card_eq_primeCounting] using band_sum_eq_sub hlu (fun _ => 1)

theorem geom_band_recip :
    ∃ (b : ℕ) (c : ℝ) (I : ℕ), 1 < b ∧ 0 < c ∧ 0 < I ∧
      ∀ i ≥ I, c / ((i : ℝ) + 1) ≤ ∑ p ∈ band (b ^ i) (b ^ (i + 1)), (p : ℝ)⁻¹ := by
  obtain ⟨a, B, ha, hB, hprime⟩ := prime_bounds
  obtain ⟨b : ℕ, hb⟩ := exists_nat_gt (max (1 : ℝ) (4 * B / a))
  have hb1 : 1 < b := by exact_mod_cast (le_max_left _ _).trans_lt hb
  have hbal : 4 * B ≤ (b : ℝ) * a :=
    (div_lt_iff₀ ha).mp ((le_max_right _ _).trans_lt hb) |>.le
  have hbLog : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb1)
  let c := a / (2 * Real.log (b : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  have hblim : Tendsto (fun i : ℕ => b ^ i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb1
  obtain ⟨I, hI⟩ := eventually_atTop.mp
    ((hblim.eventually hprime).and (eventually_ge_atTop 1))
  refine ⟨b, c, max I 1, hb1, hc, by omega, ?_⟩
  intro i hi
  have hiI : I ≤ i := (le_max_left _ _).trans hi
  obtain ⟨hiLow, hiUp⟩ := (hI i hiI).1
  have hi' : 0 < i := (hI i hiI).2
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi'
  have hiR0 : (0 : ℝ) < i := by linarith
  have hiR1 : 0 < (i : ℝ) + 1 := by positivity
  have hnext := (hI (i + 1) (by omega)).1.1
  have hpow : b ^ i ≤ b ^ (i + 1) := pow_le_pow_right₀ hb1.le (by omega)
  have hnext' : a * ((b : ℝ) ^ i * b) / (((i : ℝ) + 1) * Real.log (b : ℝ)) ≤
      ((b ^ (i + 1)).primeCounting : ℝ) := by
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hnext
    simpa only [pow_succ (b : ℝ)] using hnext
  simp only [Nat.cast_pow, Real.log_pow] at hiUp
  have hCompare : B * (b : ℝ) ^ i / ((i : ℝ) * Real.log (b : ℝ)) ≤
      a / 2 * ((b : ℝ) ^ i * b) / (((i : ℝ) + 1) * Real.log (b : ℝ)) := by
    have hprod : B * ((i : ℝ) + 1) ≤ (a / 2 * b) * i := by
      calc
        _ ≤ B * (2 * (i : ℝ)) := by gcongr; linarith
        _ = (2 * B) * i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [hbal]) hiR0.le
    rw [div_le_div_iff₀ (mul_pos hiR0 hbLog) (mul_pos hiR1 hbLog)]
    convert mul_le_mul_of_nonneg_right hprod
      (show 0 ≤ (b : ℝ) ^ i * Real.log (b : ℝ) by positivity) using 1 <;> ring
  have hs : (a / 2) * (↑(b ^ (i + 1) : ℕ) : ℝ) / (((i : ℝ) + 1) * Real.log (b : ℝ)) ≤
      ((band (b ^ i) (b ^ (i + 1))).card : ℝ) := by
    rw [band_card_eq hpow]
    simp only [Nat.cast_pow, pow_succ (b : ℝ)]
    simp only [div_eq_mul_inv] at hnext' hiUp hCompare ⊢
    nlinarith only [hiUp, hnext', hCompare]
  have hBp : (0 : ℝ) < (↑(b ^ (i + 1) : ℕ) : ℝ) := by positivity
  calc
    _ = ((a / 2) * (↑(b ^ (i + 1) : ℕ) : ℝ) / (((i : ℝ) + 1) * Real.log (b : ℝ))) /
        (↑(b ^ (i + 1) : ℕ) : ℝ) := by
          dsimp [c]
          field_simp
    _ ≤ ((band (b ^ i) (b ^ (i + 1))).card : ℝ) / (↑(b ^ (i + 1) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hs hBp.le
    _ = ∑ _p ∈ band (b ^ i) (b ^ (i + 1)), (↑(b ^ (i + 1) : ℕ) : ℝ)⁻¹ := by
      simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := sum_le_sum fun p hp => inv_anti₀ (by have := (mem_band.mp hp).2.2.pos; positivity)
      (by exact_mod_cast (mem_band.mp hp).2.1)

theorem wide_band_recip {b I : ℕ} {c : ℝ} (hb : 1 < b) (hc : 0 < c)
    (h : ∀ i ≥ I, c / ((i : ℝ) + 1) ≤ ∑ p ∈ band (b ^ i) (b ^ (i + 1)), (p : ℝ)⁻¹)
    {m s : ℕ} (hm : I ≤ m) (hm0 : 0 < m) (hs : 0 < s) :
    c / ((s : ℝ) + 1) ≤ ∑ p ∈ band ((b ^ m) ^ s) ((b ^ m) ^ (s + 1)), (p : ℝ)⁻¹ := by
  let g (i : ℕ) := ∑ p ∈ Nat.primesLE (b ^ i), (p : ℝ)⁻¹
  have he : m * s ≤ m * (s + 1) := by gcongr; omega
  have hz : (0 : ℝ) < (m : ℝ) * ((s : ℝ) + 1) := by positivity
  have heach : ∀ i ∈ Ico (m * s) (m * (s + 1)),
      c / ((m : ℝ) * ((s : ℝ) + 1)) ≤ g (i + 1) - g i := by
    intro i hi
    rcases mem_Ico.mp hi with ⟨hil, hiu⟩
    have hil' : I ≤ i := hm.trans ((by simpa using Nat.mul_le_mul_left m hs : m ≤ m * s).trans hil)
    have hiu' : (i : ℝ) + 1 ≤ (m : ℝ) * ((s : ℝ) + 1) := by
      exact_mod_cast hiu
    refine le_trans (div_le_div_of_nonneg_left hc.le (by positivity) hiu') ?_
    exact (h i hil').trans_eq (band_sum_eq_sub (pow_le_pow_right₀ hb.le (by omega)) _)
  rw [← pow_mul, ← pow_mul, band_sum_eq_sub (pow_le_pow_right₀ hb.le he)]
  change _ ≤ g (m * (s + 1)) - g (m * s)
  rw [← sum_Ico_sub _ he]
  refine le_trans ?_ (sum_le_sum heach)
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.mul_succ, Nat.add_sub_cancel_left]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp
  rfl

end ShiftedPrime

end

section

/-! Transfer of a second-moment calculation to an upper bound for sifted integers. -/

open Finset

namespace ShiftedPrime

theorem hit_nonneg (a : Finset ℕ) (n : ℕ) : 0 ≤ hit a n :=
  prod_nonneg fun p _ => by unfold localHit; split <;> norm_num

theorem hit_union (s t : Finset ℕ) (n : ℕ) : hit s n * hit t n = hit (s ∪ t) n := by
  classical
  let f (p : ℕ) := localHit (n % p)
  have hf (p : ℕ) : f p * f p = f p := by unfold f localHit; split <;> norm_num
  have h (t : Finset ℕ) : (∏ p ∈ t, f p) * (∏ p ∈ t, f p) = ∏ p ∈ t, f p := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p _ => hf p
  change (∏ p ∈ s, f p) * (∏ p ∈ t, f p) = ∏ p ∈ s ∪ t, f p
  rw [← prod_union_inter]
  have hsub : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
  nth_rw 1 [← prod_sdiff (f := f) hsub]
  rw [mul_assoc, h, prod_sdiff hsub]

theorem hit_eq_zero_of_not {s : Finset ℕ} {n : ℕ} (h : ¬ ∀ p ∈ s, n % p = 1) :
    hit s n = 0 := by
  push Not at h
  obtain ⟨p, hp, hn⟩ := h
  exact prod_eq_zero hp (by simp [localHit, hn])

theorem density_union (s t : Finset ℕ) :
    density (s ∪ t) = density s * ∏ p ∈ t, (if p ∈ s then 1 else (p : ℝ)⁻¹) := by
  have he : s ∪ (t \ s) = s ∪ t := by ext p; simp
  have hd : Disjoint s (t \ s) :=
    disjoint_left.mpr fun p hp h => (mem_sdiff.mp h).2 hp
  unfold density
  rw [← he, prod_union hd]
  congr 1
  have hfilter : t \ s = t.filter (fun p => p ∉ s) := by ext p; simp
  rw [hfilter, prod_filter]
  exact prod_congr rfl fun p _ => by split <;> simp_all

theorem moment_bound {α : Type*} (I : Finset α) (P : α → Finset ℕ) (a : α → ℝ)
    {R X U : ℕ} (hR : 1 ≤ R) (hU : 1 ≤ U) {e : ℝ} (he : 0 ≤ e)
    (ha : ∀ i ∈ I, 0 ≤ a i) (hP : ∀ i ∈ I, ∀ p ∈ P i, p.Prime)
    (hProd : ∀ i ∈ I, ∀ j ∈ I, primeProd (P i ∪ P j) ≤ U)
    (hCoeff : ∀ i ∈ I, ∀ j ∈ I, (∏ p ∈ P i ∪ P j, (1 + w p)) ≤ 1 + e)
    (hOne : ∑ i ∈ I, a i * density (P i) = 1)
    (hTwo : (∑ i ∈ I, ∑ j ∈ I, (a i * a j) * density (P i ∪ P j)) ≤ 1 + e) :
    (∑ n ∈ range X, sieve R n * (1 - ∑ i ∈ I, a i * hit (P i) n) ^ 2) ≤
      ((X : ℝ) / sieveMass R) * ((1 + e) ^ 2 - 1) +
        2 * (R : ℝ) ^ 4 * (U : ℝ) * (1 + ∑ i ∈ I, a i) ^ 2 := by
  classical
  let S := sieveMass R
  let E := 2 * (R : ℝ) ^ 4 * (U : ℝ)
  let A := ∑ i ∈ I, a i
  let B := (X : ℝ) / S
  have hS : 0 < S := zero_lt_one.trans_le (sieveMass_one_le hR)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnear (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hsU : primeProd s ≤ U) :
      |sieveSum R X s - (X : ℝ) * (density s * mainCoeff R s) / S ^ 2| ≤ E :=
    (sieve_approx hR hs).trans (by
      dsimp [E]
      gcongr)
  have hupper (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hsU : primeProd s ≤ U)
      (c : ℝ) (hc : (∏ p ∈ s, (1 + w p)) ≤ c) :
      sieveSum R X s ≤ B * (density s * c) + E := by
    have hcf : mainCoeff R s ≤ S * c :=
      (coeff_bounds R hs).2.trans (mul_le_mul_of_nonneg_left hc hS.le)
    have hmain : (X : ℝ) * (density s * mainCoeff R s) / S ^ 2 ≤ B * (density s * c) := by
      calc
       _ ≤ (X : ℝ) * (density s * (S * c)) / S ^ 2 := by gcongr; exact density_nonneg s
       _ = _ := by dsimp [B]; field_simp
    linarith [(abs_le.mp (hnear s hs hsU)).2]
  have hlower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (hsU : primeProd s ≤ U) :
      B * density s - E ≤ sieveSum R X s := by
    have hmain : B * density s ≤ (X : ℝ) * (density s * mainCoeff R s) / S ^ 2 := by
      calc
        _ = (X : ℝ) * (density s * S) / S ^ 2 := by dsimp [B]; field_simp
        _ ≤ _ := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coeff_bounds R hs).1
              (density_nonneg s)) (Nat.cast_nonneg _)) (sq_nonneg _)
    linarith [(abs_le.mp (hnear s hs hsU)).1]
  have hbase : (∑ n ∈ range X, sieve R n) ≤ B + E := by
    simpa [sieveSum, hit, density] using hupper ∅ (by simp) (by simpa [primeProd] using hU) 1 (by simp)
  have hs1 : B - E * A ≤ ∑ i ∈ I, a i * sieveSum R X (P i) := by
    calc
      _ = ∑ i ∈ I, a i * (B * density (P i) - E) := by
        simp only [mul_sub, sum_sub_distrib]
        simp_rw [mul_left_comm _ B, ← mul_sum, hOne, mul_one, mul_comm _ E, ← mul_sum, A]
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hlower (P i) (hP i hi) (by simpa using hProd i hi i hi)) (ha i hi)
  have hsp (i) (hi : i ∈ I) (j) (hj : j ∈ I) : ∀ p ∈ P i ∪ P j, p.Prime := by
    intro p hp
    exact (mem_union.mp hp).elim (hP i hi p) (hP j hj p)
  have hs2 : (∑ i ∈ I, ∑ j ∈ I, (a i * a j) * sieveSum R X (P i ∪ P j)) ≤
      B * (1 + e) ^ 2 + E * A ^ 2 := by
    have hh : (∑ i ∈ I, ∑ j ∈ I, (a i * a j) * density (P i ∪ P j)) * (B * (1 + e)) ≤
        (1 + e) * (B * (1 + e)) :=
      mul_le_mul_of_nonneg_right hTwo (mul_nonneg hB (by linarith))
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hupper _ (hsp i hi j hj) (hProd i hi j hj) _ (hCoeff i hi j hj))
      (mul_nonneg (ha i hi) (ha j hj))).trans ?_
    have hperm (i j : α) :
        (a i * a j) * (B * (density (P i ∪ P j) * (1 + e)) + E) =
          ((a i * a j) * density (P i ∪ P j)) * (B * (1 + e)) + (a i * a j) * E := by ring
    simp_rw [hperm, sum_add_distrib, ← sum_mul]
    have hA : ∑ i ∈ I, ∑ j ∈ I, a i * a j = A ^ 2 := by
      simp only [A, pow_two, sum_mul_sum]
    rw [hA]
    nlinarith only [hh]
  have hlinear :
      (∑ n ∈ range X, sieve R n * (∑ i ∈ I, a i * hit (P i) n)) =
        ∑ i ∈ I, a i * sieveSum R X (P i) := by
    simp_rw [sieveSum, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    exact sum_congr rfl fun n hn => by ring
  have hquad :
      (∑ n ∈ range X, sieve R n * (∑ i ∈ I, a i * hit (P i) n) ^ 2) =
        ∑ i ∈ I, ∑ j ∈ I, (a i * a j) * sieveSum R X (P i ∪ P j) := by
    simp_rw [sieveSum, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj => sum_congr rfl fun n hn => ?_
    rw [← hit_union]
    ring
  have hexpand (n : ℕ) :
      sieve R n * (1 - ∑ i ∈ I, a i * hit (P i) n) ^ 2 =
        sieve R n - 2 * (sieve R n * (∑ i ∈ I, a i * hit (P i) n)) +
        sieve R n * (∑ i ∈ I, a i * hit (P i) n) ^ 2 := by ring
  simp_rw [hexpand, sum_add_distrib, sum_sub_distrib, ← mul_sum, hlinear, hquad]
  change _ ≤ B * ((1 + e) ^ 2 - 1) + E * (1 + A) ^ 2
  nlinarith only [hbase, hs1, hs2]

end ShiftedPrime

end

section

/-! Counting the primes that meet at least one prescribed family of congruences. -/

open Finset Filter
open scoped Topology

namespace ShiftedPrime

def largePrimes (R X : ℕ) : Finset ℕ :=
  (range X).filter fun p => R < p ∧ p.Prime

theorem largePrimes_card (R X : ℕ) : X.primeCounting ≤ (largePrimes R X).card + R + 2 := by
  have hs : Nat.primesLE X ⊆ insert X (largePrimes R X ∪ range (R + 1)) := by
    intro p hp
    obtain ⟨hpx, hpp⟩ := Nat.mem_primesLE.mp hp
    by_cases he : p = X
    · simp [he]
    by_cases hr : R < p
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr
        (lt_of_le_of_ne hpx he), hr, hpp⟩))
    · exact mem_insert_of_mem (mem_union_right _ (by simp; omega))
  calc
    _ = (Nat.primesLE X).card := (Nat.primesLE_card_eq_primeCounting X).symm
    _ ≤ (insert X (largePrimes R X ∪ range (R + 1))).card := card_le_card hs
    _ ≤ (largePrimes R X ∪ range (R + 1)).card + 1 := card_insert_le _ _
    _ ≤ _ := by
      have h := card_union_le (largePrimes R X) (range (R + 1))
      simp only [card_range] at h
      omega

noncomputable def goodPrimes {α : Type*} (I : Finset α) (P : α → Finset ℕ) (R X : ℕ) : Finset ℕ := by
  classical
  exact (largePrimes R X).filter fun n => ∃ i ∈ I, ∀ p ∈ P i, n % p = 1

theorem mem_goodPrimes {α : Type*} {I : Finset α} {P : α → Finset ℕ} {R X n : ℕ} :
    n ∈ goodPrimes I P R X ↔ n ∈ largePrimes R X ∧ ∃ i ∈ I, ∀ p ∈ P i, n % p = 1 := by
  classical
  simp [goodPrimes]

theorem goodPrimes_card {α : Type*} (I : Finset α) (P : α → Finset ℕ) (a : α → ℝ)
    {R X : ℕ} (hR : 1 ≤ R) :
    ((largePrimes R X).card : ℝ) ≤ (goodPrimes I P R X).card +
      ∑ n ∈ range X, sieve R n * (1 - ∑ i ∈ I, a i * hit (P i) n) ^ 2 := by
  classical
  let F (n : ℕ) := sieve R n * (1 - ∑ i ∈ I, a i * hit (P i) n) ^ 2
  let A := largePrimes R X
  let D := A \ goodPrimes I P R X
  have hg : goodPrimes I P R X ⊆ A := fun n hn => (mem_goodPrimes.mp hn).1
  have hcard := card_sdiff_add_card_eq_card hg
  have hd : D ⊆ range X := fun n hn => (mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
  have hf (n) (hn : n ∈ D) : F n = 1 := by
    obtain ⟨hp, hb⟩ := Finset.mem_sdiff.mp hn
    have hp' := (mem_filter.mp hp).2
    have hz : ∑ i ∈ I, a i * hit (P i) n = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [hit_eq_zero_of_not (fun h => hb (mem_goodPrimes.mpr ⟨hp, i, hi, h⟩)), mul_zero]
    simp [F, hz, sieve_prime hR hp'.2 hp'.1]
  have hnon (n : ℕ) : 0 ≤ F n := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hle : (D.card : ℝ) ≤ ∑ n ∈ range X, F n := by
    calc
      _ = ∑ n ∈ D, F n := by rw [sum_congr rfl hf]; simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hd fun n _ _ => hnon n
  have hh : (D.card : ℝ) + (goodPrimes I P R X).card = A.card := by exact_mod_cast hcard
  change (A.card : ℝ) ≤ (goodPrimes I P R X).card + ∑ n ∈ range X, F n
  linarith

theorem choose_group {α : Type*} {P : Finset α} {K : ℕ}
    (G : Fin K → α → Prop) [∀ j a, Decidable (G j a)] {b : ℝ}
    (hK : 0 < K) (hG : ∀ a ∈ P, ∃ j, G j a)
    (hb : (K : ℝ) * b ≤ P.card) :
    ∃ j, b ≤ ((P.filter (G j)).card : ℝ) := by
  classical
  let f (a : α) : Fin K := if h : a ∈ P then (hG a h).choose else ⟨0, hK⟩
  obtain ⟨j, _, hj⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (f := f) (t := univ) (fun _ (_ : _ ∈ P) => mem_univ _) (univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    (by simpa [nsmul_eq_mul] using hb)
  refine ⟨j, hj.trans ?_⟩
  exact_mod_cast card_le_card (fun a ha => by
    obtain ⟨haP, haJ⟩ := mem_filter.mp ha
    have hh : G (f a) a := by
      dsimp [f]
      rw [dif_pos haP]
      exact (hG a haP).choose_spec
    exact mem_filter.mpr ⟨haP, haJ ▸ hh⟩)

theorem small_product {e : ℝ} (he : 0 < e) :
    ∃ L : ℕ, ∀ s : Finset ℕ, s.card ≤ 20 → (∀ p ∈ s, L < p) →
      (∏ p ∈ s, (1 + w p)) ≤ 1 + e := by
  have hcont : ContinuousAt (fun x : ℝ => (1 + x) ^ (20 : ℕ)) 0 := by fun_prop
  have hv : (1 + (0 : ℝ)) ^ (20 : ℕ) < 1 + e := by simpa using he
  have hevt : ∀ᶠ x : ℝ in 𝓝 0, (1 + x) ^ (20 : ℕ) < 1 + e := hcont.eventually (gt_mem_nhds hv)
  obtain ⟨d, hd, hk⟩ := Metric.eventually_nhds_iff.mp hevt
  have hds : (1 + d / 2) ^ (20 : ℕ) < 1 + e := by
    apply hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (1 + (d / 2)⁻¹)
  refine ⟨L, fun s hs hp => ?_⟩
  have h1 (p : ℕ) (h : p ∈ s) : (d / 2)⁻¹ < (p : ℝ) - 1 := by
    have hlp : (L : ℝ) < p := by exact_mod_cast hp p h
    linarith
  calc
    _ ≤ ∏ _p ∈ s, (1 + d / 2) := by
      refine prod_le_prod (fun p h => ?_) (fun p h => ?_)
      · have hpos : (0 : ℝ) < (p : ℝ) - 1 :=
          lt_trans (by positivity) (h1 p h)
        have : 0 ≤ w p := inv_nonneg.mpr hpos.le
        linarith
      · rw [add_le_add_iff_left]
        exact (inv_anti₀ (by positivity) (h1 p h).le).trans_eq (inv_inv _)
    _ = (1 + d / 2) ^ s.card := prod_const _
    _ ≤ (1 + d / 2) ^ (20 : ℕ) := pow_le_pow_right₀ (by linarith) hs
    _ ≤ _ := hds.le

end ShiftedPrime

end

section

/-! Independent choices of one prime from each of a fixed number of disjoint bands. -/

open Finset

namespace ShiftedPrime

def sampleSet {k : ℕ} (f : Fin k → ℕ) : Finset ℕ := univ.image f

def choices {K k : ℕ} (B : Fin K → Fin k → Finset ℕ) (j : Fin K) :
    Finset (Fin k → ℕ) := Fintype.piFinset (B j)

def allChoices {K k : ℕ} (B : Fin K → Fin k → Finset ℕ) :
    Finset (Σ _ : Fin K, Fin k → ℕ) :=
  univ.sigma (choices B)

noncomputable def bandMass (B : Finset ℕ) : ℝ := ∑ p ∈ B, (p : ℝ)⁻¹

noncomputable def blockMass {K k : ℕ} (B : Fin K → Fin k → Finset ℕ) (j : Fin K) : ℝ :=
  ∏ i : Fin k, bandMass (B j i)

noncomputable def sampleCoeff {K k : ℕ} (B : Fin K → Fin k → Finset ℕ) (j : Fin K) : ℝ :=
  ((K : ℝ) * blockMass B j)⁻¹

theorem sample_card {k : ℕ} (f : Fin k → ℕ) : (sampleSet f).card ≤ k :=
  card_image_le.trans_eq (by simp)

section

variable {K k : ℕ} {B : Fin K → Fin k → Finset ℕ}
variable (hdis : ∀ j l i u, (j, i) ≠ (l, u) → Disjoint (B j i) (B l u))

include hdis in
theorem sample_inj {j : Fin K} {f : Fin k → ℕ} (hf : f ∈ choices B j) :
    Function.Injective f := by
  intro i u he
  by_contra h
  have hd := hdis j j i u (by simpa using h)
  exact (disjoint_left.mp hd) (Fintype.mem_piFinset.mp hf i) (he.symm ▸ Fintype.mem_piFinset.mp hf u)

include hdis in
theorem sample_inter_only {j l : Fin K} {f : Fin k → ℕ} (hf : f ∈ choices B j)
    {i : Fin k} {p : ℕ} (hp : p ∈ B l i) (hp' : p ∈ sampleSet f) :
    j = l ∧ p = f i := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hp'
  have h : (j, u) = (l, i) := by
    by_contra hn
    exact (disjoint_left.mp (hdis j l u i hn)) (Fintype.mem_piFinset.mp hf u) hp
  exact ⟨congrArg Prod.fst h, congrArg f (congrArg Prod.snd h)⟩

include hdis in
theorem sample_sum (j : Fin K) :
    ∑ f ∈ choices B j, density (sampleSet f) = blockMass B j := by
  unfold blockMass bandMass
  rw [prod_univ_sum]
  refine sum_congr rfl fun f hf => ?_
  exact prod_image (sample_inj hdis hf).injOn

include hdis in
theorem sample_sum_fixed {j : Fin K} (l : Fin K) {f : Fin k → ℕ} (_hf : f ∈ choices B j) :
    (∑ g ∈ choices B l, density (sampleSet f ∪ sampleSet g)) =
      density (sampleSet f) * ∏ i, (∑ p ∈ B l i, if p ∈ sampleSet f then 1 else (p : ℝ)⁻¹) := by
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun g hg => ?_
  rw [density_union]
  change density (sampleSet f) * (∏ p ∈ univ.image g, _) = _
  rw [prod_image (sample_inj hdis hg).injOn]

include hdis in
theorem sample_pair_bound {c : ℝ} (hc : 0 < c)
    (hB : ∀ j i, c ≤ bandMass (B j i)) (j l : Fin K) :
    (∑ f ∈ choices B j, ∑ g ∈ choices B l, density (sampleSet f ∪ sampleSet g)) ≤
      (if j = l then (1 + c⁻¹) ^ k else 1) * (blockMass B j * blockMass B l) := by
  let z := if j = l then 1 + c⁻¹ else 1
  have zpos : 0 ≤ z := by unfold z; split <;> positivity
  have hsum {f : Fin k → ℕ} (hf : f ∈ choices B j) (i : Fin k) :
      (∑ p ∈ B l i, if p ∈ sampleSet f then (1 : ℝ) else (p : ℝ)⁻¹) ≤
        z * bandMass (B l i) := by
    have haux (p : ℕ) (hp : p ∈ B l i) :
        (if p ∈ sampleSet f then (1 : ℝ) else (p : ℝ)⁻¹) ≤
        (p : ℝ)⁻¹ + if j = l ∧ p = f i then 1 else 0 := by
      by_cases h : p ∈ sampleSet f
      · obtain ⟨h₁, h₂⟩ := sample_inter_only hdis hf hp h
        simp only [if_pos h, if_pos (And.intro h₁ h₂), le_add_iff_nonneg_left]
        positivity
      · simp [h]
        split <;> linarith
    refine (sum_le_sum haux).trans ?_
    rw [sum_add_distrib]
    change bandMass (B l i) + (∑ p ∈ B l i, if j = l ∧ p = f i then (1 : ℝ) else 0) ≤ _
    by_cases hjl : j = l
    · have sf : (∑ p ∈ B l i, if p = f i then (1 : ℝ) else 0) ≤ 1 := by
        rw [sum_ite_eq']
        split <;> norm_num
      simp only [hjl, true_and, z, if_true]
      have hm : 1 ≤ c⁻¹ * bandMass (B l i) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc, one_mul]
        exact hB l i
      rw [add_mul, one_mul]
      linarith
    · simp [hjl, z]
  have hproduct {f : Fin k → ℕ} (hf : f ∈ choices B j) :
      (∏ i, (∑ p ∈ B l i, if p ∈ sampleSet f then (1 : ℝ) else (p : ℝ)⁻¹)) ≤
        z ^ k * blockMass B l := by
    calc
      _ ≤ ∏ i : Fin k, z * bandMass (B l i) :=
        prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by split <;> positivity) (fun i _ => hsum hf i)
      _ = _ := by simp [prod_mul_distrib, blockMass]
  have hh :
      (∑ f ∈ choices B j, ∑ g ∈ choices B l, density (sampleSet f ∪ sampleSet g)) ≤
        ∑ f ∈ choices B j, density (sampleSet f) * (z ^ k * blockMass B l) := by
    refine sum_le_sum fun f hf => ?_
    rw [sample_sum_fixed hdis l hf]
    exact mul_le_mul_of_nonneg_left (hproduct hf) (density_nonneg _)
  refine hh.trans_eq ?_
  rw [← sum_mul, sample_sum hdis j]
  have hz : z ^ k = if j = l then (1 + c⁻¹) ^ k else 1 := by
    by_cases h : j = l <;> simp [z, h]
  rw [← hz]
  ring

variable {c : ℝ} (hc : 0 < c) (hB : ∀ j i, c ≤ bandMass (B j i))

include hc hB in
theorem blockMass_lower (j : Fin K) : c ^ k ≤ blockMass B j := by
  unfold blockMass
  calc
    _ = ∏ _ : Fin k, c := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => hc.le) fun i _ => hB j i

include hc hB in
theorem blockMass_pos (j : Fin K) : 0 < blockMass B j :=
  (pow_pos hc k).trans_le (blockMass_lower hc hB j)

include hc hB in
theorem sampleCoeff_nonneg (j : Fin K) : 0 ≤ sampleCoeff B j := by
  unfold sampleCoeff
  exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (blockMass_pos hc hB j).le)

include hdis hc hB in
theorem sample_first (hK : 0 < K) :
    ∑ f ∈ allChoices B, sampleCoeff B f.1 * density (sampleSet f.2) = 1 := by
  have hKR : (K : ℝ) ≠ 0 := by positivity
  unfold allChoices
  rw [sum_sigma]
  simp only [← mul_sum]
  simp_rw [sample_sum hdis]
  have hcancel (j : Fin K) : sampleCoeff B j * blockMass B j = (K : ℝ)⁻¹ := by
    have hM := (blockMass_pos hc hB j).ne'
    unfold sampleCoeff
    field_simp
  simp [hcancel, nsmul_eq_mul, hKR]

include hdis hc hB in
theorem sample_second (hK : 0 < K) :
    (∑ f ∈ allChoices B, ∑ g ∈ allChoices B, (sampleCoeff B f.1 * sampleCoeff B g.1) *
      density (sampleSet f.2 ∪ sampleSet g.2)) ≤ 1 + (1 + c⁻¹) ^ k / K := by
  let C := (1 + c⁻¹) ^ k
  have hKR : (0 : ℝ) < K := by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  unfold allChoices
  rw [sum_sigma]
  simp_rw [sum_sigma]
  rw [show (∑ j : Fin K, ∑ f ∈ choices B j, ∑ l : Fin K, ∑ g ∈ choices B l,
      (sampleCoeff B j * sampleCoeff B l) * density (sampleSet f ∪ sampleSet g)) =
      (∑ j : Fin K, ∑ l : Fin K, ∑ f ∈ choices B j, ∑ g ∈ choices B l,
      (sampleCoeff B j * sampleCoeff B l) * density (sampleSet f ∪ sampleSet g)) by
    exact sum_congr rfl fun j _ => sum_comm]
  have hpair (j l : Fin K) :
      (∑ f ∈ choices B j, ∑ g ∈ choices B l, (sampleCoeff B j * sampleCoeff B l) *
          density (sampleSet f ∪ sampleSet g)) ≤
        (1 + if j = l then C else 0) / (K : ℝ) ^ 2 := by
    let r := if j = l then C else 1
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sample_pair_bound hdis hc hB j l)
      (mul_nonneg (sampleCoeff_nonneg hc hB j) (sampleCoeff_nonneg hc hB l))).trans ?_
    change (sampleCoeff B j * sampleCoeff B l) * (r * (blockMass B j * blockMass B l)) ≤ _
    have hM := (blockMass_pos hc hB j).ne'
    have hM' := (blockMass_pos hc hB l).ne'
    have heq : (sampleCoeff B j * sampleCoeff B l) * (r * (blockMass B j * blockMass B l)) =
        r / (K : ℝ) ^ 2 := by
      unfold sampleCoeff
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (by dsimp [r]; split <;> linarith) (sq_nonneg _)
  refine (sum_le_sum fun j _ => sum_le_sum fun l _ => hpair j l).trans_eq ?_
  simp only [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hh (j : Fin K) : (∑ l : Fin K, if j = l then C else 0) = C := by simp
  simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have halg (v : ℝ) : ((K : ℝ) * ((K : ℝ) + v)) / (K : ℝ) ^ 2 = 1 + v / (K : ℝ) := by
    field_simp
  simpa only [mul_add] using halg C

include hc hB in
theorem sample_total {Y : ℕ} (hK : 0 < K) (hY : ∀ j i, (B j i).card ≤ Y) :
    (∑ f ∈ allChoices B, sampleCoeff B f.1) ≤ (c⁻¹) ^ k * (Y : ℝ) ^ k := by
  have hKR : (0 : ℝ) < K := by positivity
  have hcard (j : Fin K) : (choices B j).card ≤ Y ^ k := by
    unfold choices
    rw [Fintype.card_piFinset]
    exact (prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => hY j i).trans_eq (by simp)
  have hcb (j : Fin K) : sampleCoeff B j ≤ (c⁻¹) ^ k / (K : ℝ) := by
    have hp := blockMass_lower hc hB j
    unfold sampleCoeff
    rw [inv_pow, div_eq_mul_inv, ← mul_inv, mul_comm (c ^ k)]
    exact inv_anti₀ (mul_pos hKR (pow_pos hc k)) (mul_le_mul_of_nonneg_left hp hKR.le)
  unfold allChoices
  rw [sum_sigma]
  simp only [sum_const, nsmul_eq_mul]
  have hu (j : Fin K) : ((choices B j).card : ℝ) * sampleCoeff B j ≤
      (Y : ℝ) ^ k * ((c⁻¹) ^ k / (K : ℝ)) :=
    mul_le_mul (by exact_mod_cast hcard j) (hcb j) (sampleCoeff_nonneg hc hB j) (by positivity)
  refine (sum_le_sum fun j _ => hu j).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end

end ShiftedPrime

end

section

/-! Parameter choices and size bounds for the shifted-prime construction. -/

open Finset Filter

namespace ShiftedPrime

theorem sieve_budget {a e A C : ℝ} {R X : ℕ} (hR : 1 < R) (hX : X = R ^ 10)
    (ha : 0 < a) (he : 0 ≤ e) (he1 : e ≤ 1) (hea : e ≤ a / 1000)
    (hA0 : 0 ≤ A) (hA : A ≤ C * R) (hC : 0 ≤ C)
    (hReq : 160 * (1 + C) ^ 2 ≤ a * R) :
    ((X : ℝ) / sieveMass R) * ((1 + e) ^ 2 - 1) +
        2 * (R : ℝ) ^ 4 * (R : ℝ) ^ 2 * (1 + A) ^ 2 ≤
      (a / 4) * (X : ℝ) / Real.log (X : ℝ) := by
  have hRr : (1 : ℝ) < R := by exact_mod_cast hR
  have hRlog : 0 < Real.log (R : ℝ) := Real.log_pos hRr
  have hXlog : Real.log (X : ℝ) = 10 * Real.log (R : ℝ) := by
    simp [hX, Real.log_pow]
  have hlog : 0 < Real.log (X : ℝ) := by rw [hXlog]; positivity
  have hlogUp : Real.log (X : ℝ) ≤ 10 * (R : ℝ) := by
    rw [hXlog]
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (R : ℝ))
    linarith
  have hL := log_le_sieveMass hR.le
  have hB : (X : ℝ) / sieveMass R ≤ 20 * ((X : ℝ) / Real.log (X : ℝ)) := by
    calc
      _ ≤ (X : ℝ) / (Real.log (R : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      _ = _ := by rw [hXlog]; field_simp; ring
  have hbase : 0 ≤ (X : ℝ) / Real.log (X : ℝ) := by positivity
  have he2 : (1 + e) ^ 2 - 1 ≤ 3 * e := by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]
  have he2' : 0 ≤ (1 + e) ^ 2 - 1 := by nlinarith
  have hm : ((X : ℝ) / sieveMass R) * ((1 + e) ^ 2 - 1) ≤
      (a / 8) * ((X : ℝ) / Real.log (X : ℝ)) := by
    calc
      _ ≤ (20 * ((X : ℝ) / Real.log (X : ℝ))) * (3 * e) :=
        mul_le_mul hB he2 he2' (mul_nonneg (by norm_num) hbase)
      _ = (60 * e) * ((X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hbase
  have hAE : 1 + A ≤ (1 + C) * (R : ℝ) := by linarith
  have herror : 2 * (R : ℝ) ^ 4 * (R : ℝ) ^ 2 * (1 + A) ^ 2 ≤
      (a / 8) * (X : ℝ) / Real.log (X : ℝ) := by
    rw [le_div_iff₀ hlog]
    calc
      _ ≤ 2 * (R : ℝ) ^ 4 * (R : ℝ) ^ 2 * ((1 + C) * (R : ℝ)) ^ 2 * (10 * (R : ℝ)) := by
        gcongr
      _ = (20 * (1 + C) ^ 2) * (R : ℝ) ^ 9 := by ring
      _ ≤ ((a / 8) * (R : ℝ)) * (R : ℝ) ^ 9 :=
        mul_le_mul_of_nonneg_right (by linarith only [hReq]) (by positivity)
      _ = _ := by rw [hX, Nat.cast_pow]; ring
  calc
    _ ≤ (a / 8) * ((X : ℝ) / Real.log (X : ℝ)) + (a / 8) * (X : ℝ) / Real.log (X : ℝ) :=
      add_le_add hm herror
    _ = _ := by ring

theorem small_loss {a : ℝ} {R X : ℕ} (hR : 1 < R) (hX : X = R ^ 10)
    (ha : 0 < a) (hRequirement : 240 ≤ a * R) :
    (R : ℝ) + 2 ≤ (a / 8) * (X : ℝ) / Real.log (X : ℝ) := by
  have hRr : (1 : ℝ) < R := by exact_mod_cast hR
  have hlog : Real.log (X : ℝ) = 10 * Real.log (R : ℝ) := by simp [hX, Real.log_pow]
  have hlogpos : 0 < Real.log (X : ℝ) := by
    have := Real.log_pos hRr
    rw [hlog]
    positivity
  rw [le_div_iff₀ hlogpos]
  calc
    _ ≤ (3 * (R : ℝ)) * (10 * (R : ℝ)) := by
      apply mul_le_mul (by linarith) _ hlogpos.le (by positivity)
      have := Real.log_le_sub_one_of_pos (show 0 < (R : ℝ) by positivity)
      linarith
    _ = 30 * (R : ℝ) ^ 2 := by ring
    _ ≤ ((a / 8) * (R : ℝ)) * (R : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hRequirement]) (by positivity)
    _ = (a / 8) * (R : ℝ) ^ 3 := by ring
    _ ≤ _ := by
      rw [hX, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRr.le (by decide)) (by positivity)

def blockBase (t j : ℕ) : ℕ := t ^ (2 ^ j)

def blocks (K t : ℕ) (j : Fin K) (i : Fin 10) : Finset ℕ :=
  band (blockBase t j ^ (10 + (i : ℕ))) (blockBase t j ^ (11 + (i : ℕ)))

theorem base_self {t : ℕ} (ht : 0 < t) (j : ℕ) : t ≤ blockBase t j := by
  unfold blockBase
  have hj : 1 ≤ (2 : ℕ) ^ j := pow_pos (by decide : 0 < (2 : ℕ)) _
  simpa using Nat.pow_le_pow_right ht hj

theorem base_mono {t : ℕ} (ht : 0 < t) {i j : ℕ} (hij : i ≤ j) :
    blockBase t i ≤ blockBase t j :=
  Nat.pow_le_pow_right ht (Nat.pow_le_pow_right (by decide) hij)

theorem block_mem_bounds {K t : ℕ} (ht : 0 < t) {j : Fin K} {i : Fin 10} {p : ℕ}
    (hp : p ∈ blocks K t j i) :
    p.Prime ∧ t < p ∧ blockBase t j ^ 10 ≤ p ∧ p ≤ blockBase t j ^ 20 := by
  obtain ⟨hl, hu, hP⟩ := mem_band.mp hp
  have hz := base_self ht j
  have hpos := ht.trans_le hz
  have h1 : blockBase t j ≤ blockBase t j ^ (10 + (i : ℕ)) := by
    simpa using Nat.pow_le_pow_right hpos (show 1 ≤ 10 + (i : ℕ) by omega)
  refine ⟨hP, (hz.trans h1).trans_lt hl, ?_, ?_⟩
  · exact (Nat.pow_le_pow_right hpos (by omega : 10 ≤ 10 + (i : ℕ))).trans hl.le
  · exact hu.trans (Nat.pow_le_pow_right hpos (by have := i.isLt; omega))

theorem block_disjoint {K t : ℕ} (ht : 0 < t) (j l : Fin K) (i u : Fin 10)
    (h : (j, i) ≠ (l, u)) : Disjoint (blocks K t j i) (blocks K t l u) := by
  have hd {j l : Fin K} (hj : j < l) (i u : Fin 10) :
      Disjoint (blocks K t j i) (blocks K t l u) := by
    have hl : (2 : ℕ) ^ ((j : ℕ) + 1) ≤ 2 ^ (l : ℕ) :=
      Nat.pow_le_pow_right (by decide) (by exact hj)
    rw [pow_succ] at hl
    have hr : blockBase t j ^ 20 ≤ blockBase t l ^ 10 := by
      unfold blockBase
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right ht (by omega)
    refine disjoint_left.mpr fun p hp hpu => ?_
    have hp' := (block_mem_bounds ht hp).2.2.2
    have hpu' : blockBase t l ^ 10 < p :=
      (Nat.pow_le_pow_right (ht.trans_le (base_self ht l)) (by omega : 10 ≤ 10 + (u : ℕ))).trans_lt
        (mem_band.mp hpu).1
    exact (not_le_of_gt hpu') (hp'.trans hr)
  have hs (j : Fin K) {i u : Fin 10} (hi : i < u) :
      Disjoint (blocks K t j i) (blocks K t j u) := by
    refine disjoint_left.mpr fun p hpi hpu => ?_
    have hi' : (i : ℕ) < (u : ℕ) := hi
    have he := Nat.pow_le_pow_right (ht.trans_le (base_self ht j))
      (show 11 + (i : ℕ) ≤ 10 + (u : ℕ) by omega)
    exact (not_le_of_gt (mem_band.mp hpu).1) ((mem_band.mp hpi).2.1.trans he)
  rcases lt_trichotomy j l with hlt | rfl | hgt
  · exact hd hlt i u
  · rcases lt_trichotomy i u with hlt | rfl | hgt
    · exact hs j hlt
    · contradiction
    · exact (hs j hgt).symm
  · exact (hd hgt u i).symm

theorem block_card_bound {K t : ℕ} (ht : 0 < t) (j : Fin K) (i : Fin 10) :
    (blocks K t j i).card ≤ blockBase t K ^ 20 := by
  have hs : blocks K t j i ⊆ Icc 1 (blockBase t K ^ 20) := by
    intro p hp
    obtain ⟨hP, _, _, hu⟩ := block_mem_bounds ht hp
    exact mem_Icc.mpr ⟨hP.one_le, hu.trans (Nat.pow_le_pow_left (base_mono ht j.isLt.le) _)⟩
  exact (card_le_card hs).trans_eq (by simp [Nat.card_Icc])

theorem block_recip {b I m K : ℕ} {c : ℝ} (hb : 1 < b) (hc : 0 < c)
    (h : ∀ i ≥ I, c / ((i : ℝ) + 1) ≤ ∑ p ∈ band (b ^ i) (b ^ (i + 1)), (p : ℝ)⁻¹)
    (hm : I ≤ m) (hm0 : 0 < m) (j : Fin K) (i : Fin 10) :
    c / 20 ≤ ∑ p ∈ blocks K (b ^ m) j i, (p : ℝ)⁻¹ := by
  have hle : 1 ≤ (2 : ℕ) ^ (j : ℕ) := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hm' : m ≤ m * 2 ^ (j : ℕ) := by simpa using Nat.mul_le_mul_left m hle
  have hi : (i : ℕ) < 10 := i.isLt
  have hi' : (↑(10 + (i : ℕ)) : ℝ) + 1 ≤ 20 := by
    have hh : 10 + (i : ℕ) + 1 ≤ 20 := by omega
    exact_mod_cast hh
  refine (div_le_div_of_nonneg_left hc.le (by positivity) hi').trans ?_
  have hwide := wide_band_recip hb hc h (hm.trans hm') (hm0.trans_le hm')
    (show 0 < 10 + (i : ℕ) by omega)
  have he : 11 + (i : ℕ) = 10 + (i : ℕ) + 1 := by omega
  simpa only [blocks, blockBase, ← pow_mul, he] using hwide

theorem log_factorial_bound {z : ℕ} (hz : 0 < z) :
    Real.log (↑((z ^ 20).factorial) : ℝ) ≤ 20 * (z : ℝ) ^ 21 := by
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  calc
    _ ≤ Real.log (↑((z ^ 20) ^ (z ^ 20) : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos (z ^ 20))
        (by exact_mod_cast Nat.factorial_le_pow (z ^ 20))
    _ = (z : ℝ) ^ 20 * (20 * Real.log (z : ℝ)) := by
      simp [Real.log_pow]
    _ ≤ (z : ℝ) ^ 20 * (20 * (z : ℝ)) := by
      gcongr
      exact (Real.log_le_sub_one_of_pos hz').trans (sub_le_self _ (by norm_num))
    _ = _ := by ring

end ShiftedPrime

end

/-!
A weak form of the shifted-prime divisor theorem of Prachar. The final
cofactor pigeonhole follows the idea in Alford, Granville and Pomerance,
Annals of Mathematics 139 (1994), Section 3. The prime supply here uses a
second moment over several disjoint bands and an elementary upper sieve.
-/

open Finset Filter
open ShiftedPrime

-- Step Erdos1057.erdos_1057.variants.agp_infinite.R3.H1
-- Credit: @apullin
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R3.H1 := by
  classical
  intro M N
  obtain ⟨b, c₀, I, hb, hc₀, hI, hband⟩ := geom_band_recip
  obtain ⟨a, b₀, ha, _, hpi⟩ := prime_bounds
  obtain ⟨X₀, hpi₀⟩ := eventually_atTop.mp hpi
  let c := c₀ / 20
  have hc : 0 < c := by dsimp [c]; positivity
  let e := min 1 (a / 1000)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have hea : e ≤ a / 1000 := min_le_right _ _
  obtain ⟨L, hL⟩ := small_product he
  obtain ⟨K : ℕ, hK⟩ := exists_nat_gt (max 1 ((1 + c⁻¹) ^ (10 : ℕ) / e))
  have hKr : (0 : ℝ) < K := zero_lt_one.trans ((le_max_left _ _).trans_lt hK)
  have hKp : 0 < K := by exact_mod_cast hKr
  have hsecond : (1 + c⁻¹) ^ (10 : ℕ) / (K : ℝ) ≤ e := by
    have hh := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hK)
    exact (div_le_iff₀ hKr).mpr (by linarith)
  let C := (c⁻¹) ^ (10 : ℕ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let J : ℝ := ↑((2 : ℕ) ^ K * 2000)
  have hJ : 0 ≤ J := Nat.cast_nonneg _
  let a' := (a / 2) / (K : ℝ)
  have ha' : 0 < a' := by dsimp [a']; positivity
  let s₁ := 160 * (1 + C) ^ 2 / a
  let s₂ := 240 / a
  let s₃ := (J + 21) ^ 3
  let s₄ := J / a'
  let Smax := max (max s₁ s₂) (max s₃ s₄)
  obtain ⟨T, hT⟩ := exists_nat_gt Smax
  have hbLim : Tendsto (fun m : ℕ => b ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb
  obtain ⟨m, hm, htLarge⟩ := ((eventually_ge_atTop I).and
    (hbLim.eventually (eventually_ge_atTop (T + L + X₀ + M + N + 2)))).exists
  let t := b ^ m
  have ht₂ : 2 ≤ t := by change T + L + X₀ + M + N + 2 ≤ t at htLarge; omega
  have htP : 0 < t := by omega
  have htT : T ≤ t := by change T + L + X₀ + M + N + 2 ≤ t at htLarge; omega
  have htL : L ≤ t := by change T + L + X₀ + M + N + 2 ≤ t at htLarge; omega
  have htN : N ≤ t := by change T + L + X₀ + M + N + 2 ≤ t at htLarge; omega
  have htM : M ≤ t := by change T + L + X₀ + M + N + 2 ≤ t at htLarge; omega
  have htX : X₀ ≤ t := by change T + L + X₀ + M + N + 2 ≤ t at htLarge; omega
  have htTr : (T : ℝ) ≤ t := by exact_mod_cast htT
  have hSmax : Smax < (t : ℝ) := hT.trans_le htTr
  have hLim1 : 160 * (1 + C) ^ 2 ≤ a * (t : ℝ) := by
    have h1 : s₁ ≤ Smax := (le_max_left _ _).trans (le_max_left _ _)
    simpa [mul_comm] using ((div_lt_iff₀ ha).mp (h1.trans_lt hSmax)).le
  have hLim2 : 240 ≤ a * (t : ℝ) := by
    have h2 : s₂ ≤ Smax := (le_max_right _ _).trans (le_max_left _ _)
    simpa [mul_comm] using ((div_lt_iff₀ ha).mp (h2.trans_lt hSmax)).le
  have hLim3 : (J + 21) ^ 3 ≤ (t : ℝ) :=
    ((show s₃ ≤ Smax from (le_max_left _ _).trans (le_max_right _ _)).trans_lt hSmax).le
  have hLim4 : J ≤ a' * (t : ℝ) := by
    have h4 : s₄ ≤ Smax := (le_max_right _ _).trans (le_max_right _ _)
    simpa [mul_comm] using ((div_lt_iff₀ ha').mp (h4.trans_lt hSmax)).le
  let Z := blockBase t K
  let Y := Z ^ 20
  let R := Y ^ 10
  let X := R ^ 10
  have hZ : t ≤ Z := base_self htP K
  have hZp : 0 < Z := htP.trans_le hZ
  have hZY : Z ≤ Y := by
    simpa only [pow_one] using Nat.pow_le_pow_right hZp (show 1 ≤ (20 : ℕ) by decide)
  have hYR : Y ≤ R := by
    simpa only [pow_one] using Nat.pow_le_pow_right (hZp.trans_le hZY) (show 1 ≤ (10 : ℕ) by decide)
  have htR : t ≤ R := hZ.trans (hZY.trans hYR)
  have hR : 1 < R := lt_of_lt_of_le (by decide : 1 < 2) (ht₂.trans htR)
  have hRX : R ≤ X := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < R) (show 1 ≤ (10 : ℕ) by decide)
  have hRR : (t : ℝ) ≤ R := by exact_mod_cast htR
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hR.trans_le hRX)
  have hXrw : X = t ^ (2 ^ K * 2000) := by
    dsimp [X, R, Y, Z, blockBase]
    simp only [← pow_mul, Nat.mul_assoc]
  have hLogBound : Real.log (X : ℝ) ≤ J * (t : ℝ) := by
    simp only [hXrw, Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (by exact_mod_cast htP)).trans (sub_le_self _ (by norm_num))) hJ
  -- A test is the choice of one prime in each of ten bands of one block.
  let B := blocks K t
  let H := allChoices B
  let P (f : Σ _ : Fin K, Fin 10 → ℕ) := sampleSet f.2
  let cf (f : Σ _ : Fin K, Fin 10 → ℕ) := sampleCoeff B f.1
  have hdis : ∀ j l i u, (j, i) ≠ (l, u) → Disjoint (B j i) (B l u) := block_disjoint htP
  have hBM : ∀ j i, c ≤ bandMass (B j i) :=
    block_recip hb hc₀ hband hm (hI.trans_le hm)
  have hcpos : ∀ f ∈ H, 0 ≤ cf f := fun f _ => sampleCoeff_nonneg hc hBM f.1
  have hchoices (f) (hf : f ∈ H) : f.2 ∈ choices B f.1 := (mem_sigma.mp hf).2
  have hPr (f) (hf : f ∈ H) (p) (hp : p ∈ P f) :
      p.Prime ∧ L < p ∧ p ≤ Y := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    have hi := Fintype.mem_piFinset.mp (hchoices f hf) i
    obtain ⟨hp, htp, _, hB⟩ := block_mem_bounds htP hi
    exact ⟨hp, htL.trans_lt htp, hB.trans (Nat.pow_le_pow_left (base_mono htP f.1.isLt.le) _)⟩
  have hpairs (f) (hf : f ∈ H) (g) (hg : g ∈ H) (p) (hp : p ∈ P f ∪ P g) :
      p.Prime ∧ L < p ∧ p ≤ Y := (mem_union.mp hp).elim (hPr f hf p) (hPr g hg p)
  have hsize (f g : Σ _ : Fin K, Fin 10 → ℕ) : (P f ∪ P g).card ≤ 20 := by
    have h := card_union_le (P f) (P g)
    have h1 := sample_card f.2
    have h2 := sample_card g.2
    change (P f).card ≤ 10 at h1
    change (P g).card ≤ 10 at h2
    omega
  have hprod (f) (hf : f ∈ H) (g) (hg : g ∈ H) : primeProd (P f ∪ P g) ≤ R ^ 2 := by
    have hY0 : 0 < Y := hZp.trans_le hZY
    calc
      _ ≤ ∏ _p ∈ P f ∪ P g, Y :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (hpairs f hf g hg p hp).2.2
      _ ≤ Y ^ 20 := by rw [prod_const]; exact Nat.pow_le_pow_right hY0 (hsize f g)
      _ = _ := by simp [R, ← pow_mul]
  have h1 : ∑ f ∈ H, cf f * density (P f) = 1 := sample_first hdis hc hBM hKp
  have h2 : (∑ f ∈ H, ∑ g ∈ H, (cf f * cf g) * density (P f ∪ P g)) ≤ 1 + e :=
    (sample_second hdis hc hBM hKp).trans (add_le_add (le_refl (1 : ℝ)) hsecond)
  have hcf : (∑ f ∈ H, cf f) ≤ C * R := by
    simpa only [C, R, Nat.cast_pow] using sample_total (Y := Y) hc hBM hKp (block_card_bound htP)
  have hS := moment_bound H P cf hR.le (show 1 ≤ R ^ 2 from pow_pos (by omega : 0 < R) _) he.le hcpos
    (fun f hf p hp => (hPr f hf p hp).1) hprod
    (fun f hf g hg => hL _ (hsize f g) fun p hp => (hpairs f hf g hg p hp).2.1)
    h1 h2 (X := X)
  rw [show (↑(R ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 from Nat.cast_pow R 2] at hS
  have hS' := hS.trans (sieve_budget (X := X) hR rfl ha he.le he1 hea (sum_nonneg hcpos) hcf hC
    (hLim1.trans (mul_le_mul_of_nonneg_left hRR ha.le)))
  have hGood := goodPrimes_card H P cf (X := X) hR.le
  let F := goodPrimes H P R X
  have hbigPr : a * (X : ℝ) / Real.log (X : ℝ) ≤ ((largePrimes R X).card : ℝ) + R + 2 :=
    ((hpi₀ X (htX.trans (htR.trans hRX))).1).trans (by exact_mod_cast largePrimes_card R X)
  have hLoss := small_loss hR (X := X) rfl ha
    (hLim2.trans (mul_le_mul_of_nonneg_left hRR ha.le))
  have hbase : 0 ≤ (X : ℝ) / Real.log (X : ℝ) := by positivity
  have hF : (a / 2) * (X : ℝ) / Real.log (X : ℝ) ≤ (F.card : ℝ) := by
    have hg := hGood.trans (add_le_add (le_refl _) hS')
    change _ ≤ (F.card : ℝ) + _ at hg
    simp only [mul_div_assoc] at hg hbigPr hLoss ⊢
    nlinarith only [hg, hbigPr, hLoss, mul_nonneg ha.le hbase]
  -- Fix a block hit by many of the good primes.
  let G (j : Fin K) (n : ℕ) : Prop := ∃ f ∈ choices B j, ∀ p ∈ sampleSet f, n % p = 1
  have hFG (n) (hn : n ∈ F) : ∃ j, G j n := by
    obtain ⟨_, f, hf, hp⟩ := mem_goodPrimes.mp hn
    exact ⟨f.1, f.2, hchoices f hf, hp⟩
  have hKbound : (K : ℝ) * (a' * (X : ℝ) / Real.log (X : ℝ)) ≤ (F.card : ℝ) := by
    convert hF using 1
    dsimp [a']
    field_simp
  obtain ⟨j, hj⟩ := choose_group G hKp hFG hKbound
  let E := F.filter (G j)
  let z := blockBase t j
  have htz : t ≤ z := base_self htP j
  have hzP : 0 < z := htP.trans_le htz
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hzP
  have htzr : (t : ℝ) ≤ z := by exact_mod_cast htz
  let W₀ := (z ^ 20).factorial
  let D := z ^ 100
  let n := z ^ 65
  have hE (q) (hq : q ∈ E) : R < q ∧ q.Prime ∧ q ≤ X := by
    have qF := (mem_filter.mp hq).1
    obtain ⟨hrange, hgt, hP⟩ := mem_filter.mp (mem_goodPrimes.mp qF).1
    exact ⟨hgt, hP, (mem_range.mp hrange).le⟩
  have hDiv (q) (hq : q ∈ E) : ∃ d, D ≤ d ∧ d ∣ W₀ ∧ d ∣ q - 1 := by
    obtain ⟨f, hf, hHit⟩ := (mem_filter.mp hq).2
    let S := sampleSet f
    have hfmem (p) (hp : p ∈ S) : p.Prime ∧ z ^ 10 ≤ p ∧ p ≤ z ^ 20 := by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      have hbnd := block_mem_bounds htP (Fintype.mem_piFinset.mp hf i)
      exact ⟨hbnd.1, hbnd.2.2⟩
    have hScard : S.card = 10 := by
      dsimp [S, sampleSet]
      rw [card_image_of_injective _ (sample_inj hdis hf)]
      simp
    refine ⟨primeProd S, ?_, prod_dvd_of_primes (fun p hp => (hfmem p hp).1) ?_,
      prod_dvd_of_primes (fun p hp => (hfmem p hp).1) ?_⟩
    · calc
        D = ∏ _p ∈ S, z ^ 10 := by rw [prod_const, hScard, ← pow_mul]
        _ ≤ primeProd S := prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (hfmem p hp).2.1
    · exact fun p hp => (Nat.Prime.dvd_factorial (hfmem p hp).1).2 (hfmem p hp).2.2
    · intro p hp
      apply (Nat.modEq_iff_dvd' (hE q hq).2.1.one_le).mp
      exact (Nat.mod_eq_of_lt (hfmem p hp).1.one_lt).trans (hHit p hp).symm
  have hEne : E.Nonempty := by
    have hh : 0 < (E.card : ℝ) := (by positivity : 0 < a' * (X : ℝ) / Real.log (X : ℝ)).trans_le hj
    exact card_pos.mp (by exact_mod_cast hh)
  have hNSize : N ≤ n := htN.trans (htz.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hzP (show 1 ≤ (65 : ℕ) by decide)))
  have hDPos : 0 < D := pow_pos hzP _
  have hcardE : X / D * n ≤ E.card := by
    have hLimN : (n : ℝ) * Real.log (X : ℝ) ≤ a' * (D : ℝ) := by
      have hz2 : (t : ℝ) * (t : ℝ) ≤ (z : ℝ) ^ 2 := by rw [pow_two]; gcongr
      calc
        _ ≤ (n : ℝ) * (J * (t : ℝ)) := mul_le_mul_of_nonneg_left hLogBound (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) * ((a' * (t : ℝ)) * (t : ℝ)) := by gcongr
        _ = (n : ℝ) * (a' * ((t : ℝ) * (t : ℝ))) := by ring
        _ ≤ (n : ℝ) * (a' * (z : ℝ) ^ 2) := by gcongr
        _ = a' * (z : ℝ) ^ 67 := by simp only [n, Nat.cast_pow]; ring
        _ ≤ _ := by
          simp only [D, Nat.cast_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hzr (by decide)) ha'.le
    have hdiv : (↑(X / D) : ℝ) * (D : ℝ) ≤ X := by exact_mod_cast Nat.div_mul_le_self X D
    have hbound : (↑(X / D) : ℝ) * (n : ℝ) ≤ a' * (X : ℝ) / Real.log (X : ℝ) := by
      rw [le_div_iff₀ hlogX, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hLimN (Nat.cast_nonneg _)).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hdiv ha'.le)
    exact_mod_cast hbound.trans hj
  obtain ⟨Q, W, hQ, hn, hWp, hW, hDv⟩ :=
    cofactorFiber hEne (fun q hq => (hE q hq).2) (Nat.factorial_pos _) hDPos hDiv hcardE
  have hP : ∀ q ∈ Q, q.Prime := fun q hq => (hE q (hQ hq)).2.1
  refine ⟨Q, W, hP, ?_, hn ▸ hNSize, hWp, hDv, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := card_pos.mp (show 0 < Q.card by rw [hn]; exact pow_pos hzP _)
    exact (htM.trans htR).trans_lt ((hE q (hQ hq)).1.trans_le
      (Nat.le_of_dvd (prod_pos fun p hp => (hP p hp).pos) (dvd_prod_of_mem id hq)))
  · have hz1 : (1 : ℝ) ≤ (z : ℝ) ^ 21 := one_le_pow₀ hzr
    have ht21 : (t : ℝ) ≤ (z : ℝ) ^ 21 := htzr.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hzr (show 1 ≤ (21 : ℕ) by decide))
    have hWLog : Real.log (W : ℝ) ≤ J * (t : ℝ) + 20 * (z : ℝ) ^ 21 := by
      calc
        _ ≤ Real.log (↑(X * W₀) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hWp) (by exact_mod_cast hW)
        _ = Real.log (X : ℝ) + Real.log (W₀ : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul (by positivity) (by have := Nat.factorial_pos (z ^ 20); positivity)]
        _ ≤ _ := add_le_add hLogBound (log_factorial_bound hzP)
    have hsum : 1 + Real.log (W : ℝ) ≤ (J + 21) * (z : ℝ) ^ 21 := by
      nlinarith only [hWLog, hz1, mul_le_mul_of_nonneg_left ht21 hJ]
    rw [hn]
    calc
      _ ≤ ((J + 21) * (z : ℝ) ^ 21) ^ 3 :=
        pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg W]) hsum _
      _ = (J + 21) ^ 3 * (z : ℝ) ^ 63 := by ring
      _ ≤ (z : ℝ) * (z : ℝ) ^ 63 :=
        mul_le_mul_of_nonneg_right (hLim3.trans htzr) (by positivity)
      _ = (z : ℝ) ^ 64 := by ring
      _ ≤ (n : ℝ) := by simpa [n] using pow_le_pow_right₀ hzr (show 64 ≤ (65 : ℕ) by decide)
  · intro q hq
    rw [hn, show n ^ 2 = z ^ 130 by simp [n, ← pow_mul]]
    have hzZ : z ≤ Z := base_mono htP j.isLt.le
    calc
      _ ≤ Z ^ 130 := Nat.pow_le_pow_left hzZ _
      _ ≤ Z ^ 200 := Nat.pow_le_pow_right hZp (by decide)
      _ = R := by simp [R, Y, ← pow_mul]
      _ ≤ q := (hE q (hQ hq)).1.le
