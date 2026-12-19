import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Squarefree fixed points with 209 or 221 prime factors

The prime cycle gives multipliers of product `2^r + 1`. For both lengths
this product has six prime factors, so one of seven consecutive blocks of
19 positions contains no nonunit multiplier. A nonzero modular walk of
19 unit steps must start that block at minus one in each of four moduli.

From that state, track the unused multiplier product and the four residues.
The tables record 994 reachable pairs for length 209 and 2148 for length 221.
The kernel checks every feasible transition and verifies that the required
return to minus one with unused product one is absent.

The cycle extraction is adapted from the sibling reduction `.H4.R2`.
The prime allocation, Lucas certificate verifier and modular-walk argument
are adapted from the published 119-position proof `.H4.R2.H1` by @n1stal (PR #175486). The factor certificates and state tables here cover 209 and 221.
-/

namespace Counts209221

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

-- Cycle extraction follows the length-independent argument of reduction
-- OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R2.
section FiniteProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No nonempty proper subset can be closed under a prime-divisibility map:
its integer product quotient is already too large. -/
private theorem closed_subset_is_all (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i)
    (f : ι → ι) (hf : ∀ i, p i ∣ 2 * p (f i) + 1)
    (S : Finset ι) (hS : S.Nonempty) (hclosed : ∀ i ∈ S, f i ∈ S) :
    S = univ := by
  have hdiv : (∏ i ∈ S, p i) ∣ ∏ i ∈ S, (2 * p i + 1) := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      apply Nat.coprime_iff_isRelPrime.mp
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))
    · intro i him
      exact (hf i).trans (dvd_prod_of_mem _ (hclosed i him))
  obtain ⟨k, hk⟩ := hdiv
  have hSpos : 0 < ∏ i ∈ S, p i := prod_pos fun i _ => (hp i).pos
  have hkmin : 2 ^ S.card + 1 ≤ k := by
    have hstrict := baseProduct_lt p S hS hp
    rw [hk, mul_comm (∏ i ∈ S, p i) k] at hstrict
    exact Nat.succ_le_of_lt ((Nat.mul_lt_mul_right hSpos).mp hstrict)

  let T : Finset ι := univ \ S
  have hdisj : Disjoint T S := disjoint_sdiff_self_left
  have hcover : T ∪ S = univ := sdiff_union_of_subset (subset_univ S)
  have hcard : Fintype.card ι = T.card + S.card := by
    rw [← card_union_of_disjoint hdisj, hcover, card_univ]
  have hremaining : k * (∏ i ∈ T, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i ∈ T, p i := by
    have htotal := hbalance
    rw [← hcover, prod_union hdisj, prod_union hdisj, hk] at htotal
    apply Nat.eq_of_mul_eq_mul_right hSpos
    nlinarith only [htotal]
  by_contra hproper
  have hT : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hempty
    apply hproper
    simpa only [hempty, empty_union] using hcover
  have hTpos : 0 < ∏ i ∈ T, p i := prod_pos fun i _ => (hp i).pos
  have hTbound : 2 ^ T.card * (∏ i ∈ T, p i) ≤
      ∏ i ∈ T, (2 * p i + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' fun _ _ => Nat.le_succ _
  have hineq := Nat.mul_le_mul hkmin hTbound
  rw [hremaining, hcard, pow_add, ← mul_assoc] at hineq
  have hcancel : (2 ^ S.card + 1) * 2 ^ T.card ≤
      2 ^ T.card * 2 ^ S.card + 1 := le_of_mul_le_mul_right hineq hTpos
  have htwo : 2 ≤ 2 ^ T.card := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (card_pos.mpr hT)
  rw [add_mul, one_mul, mul_comm (2 ^ S.card)] at hcancel
  omega

/-- A finite function with no nonempty proper closed subset has an enumeration
in which it is exactly cyclic successor. -/
private theorem enumerate_cycle [Nonempty ι] (f : ι → ι)
    (hfull : ∀ S : Finset ι, S.Nonempty →
      (∀ i ∈ S, f i ∈ S) → S = univ) :
    Bijective f ∧ ∃ e : Fin (Fintype.card ι) ≃ ι,
      ∀ i, e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) = f (e i) := by
  have hsurj : Surjective f := by
    have himage : univ.image f = univ := by
      apply hfull _ (univ_nonempty.image f)
      intro i _
      exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    intro y
    have hy : y ∈ univ.image f := by rw [himage]; exact mem_univ y
    obtain ⟨x, _, hxy⟩ := mem_image.mp hy
    exact ⟨x, hxy⟩
  have hinj : Injective f := Finite.injective_iff_surjective.mpr hsurj
  classical
  let x : ι := Classical.choice inferInstance
  let period : ℕ := minimalPeriod f x
  have hperiodpos : 0 < period :=
    minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts x)
  let orbit : Finset ι := (range period).image (fun j => f^[j] x)
  have horbit : orbit = univ := by
    apply hfull
    · exact ⟨x, mem_image.mpr ⟨0, mem_range.mpr hperiodpos, rfl⟩⟩
    · intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨(j + 1) % period,
        mem_range.mpr (Nat.mod_lt _ hperiodpos), ?_⟩
      dsimp only [period]
      rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have horbitcard : orbit.card = period := by
    dsimp only [orbit]
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hi) (mem_range.mp hj)).mp hij
  have hperiod : minimalPeriod f x = Fintype.card ι := by
    rw [horbit, card_univ] at horbitcard
    exact horbitcard.symm
  let enumerate : Fin (Fintype.card ι) → ι := fun i => f^[i.val] x
  have heinj : Injective enumerate := by
    intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by rw [hperiod]; exact i.isLt)
      (by rw [hperiod]; exact j.isLt)).mp hij
  have hesurj : Surjective enumerate := by
    intro y
    have hy : y ∈ orbit := by rw [horbit]; exact mem_univ y
    obtain ⟨j, hj, hjy⟩ := mem_image.mp hy
    refine ⟨⟨j, ?_⟩, hjy⟩
    have hjlt : j < minimalPeriod f x := mem_range.mp hj
    rwa [hperiod] at hjlt
  refine ⟨⟨hinj, hsurj⟩, Equiv.ofBijective enumerate ⟨heinj, hesurj⟩, ?_⟩
  intro i
  change f^[((i.val + 1) % Fintype.card ι)] x = f (f^[i.val] x)
  have hindex : (i.val + 1) % Fintype.card ι =
      (i.val + 1) % minimalPeriod f x :=
    congrArg (fun k : ℕ => (i.val + 1) % k) hperiod.symm
  rw [hindex, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem prime_product_cycle [Nonempty ι] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Injective p)
    (hsize : 2 ≤ Fintype.card ι)
    (hbalance : (∏ i, (2 * p i + 1)) =
      (2 ^ Fintype.card ι + 1) * ∏ i, p i) :
    ∃ P d : Fin (Fintype.card ι) → ℕ,
      (∀ i, (P i).Prime ∧ 2 ^ (Fintype.card ι - 1) < P i) ∧
      (∀ i, 2 * P ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * P i) ∧
      (∏ i, d i) = 2 ^ Fintype.card ι + 1 := by
  classical
  have hfactor (i : ι) : ∃ j, p i ∣ 2 * p j + 1 := by
    have hdiv : p i ∣ ∏ j, (2 * p j + 1) := by
      rw [hbalance]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem p (mem_univ i)) _
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff
      (fun j => 2 * p j + 1)).mp hdiv
    exact ⟨j, hj⟩
  choose f hf using hfactor
  obtain ⟨hbij, e, he⟩ := enumerate_cycle f
    (closed_subset_is_all p hp hi hbalance f hf)
  choose coefficient hc using hf
  have hcoeff : (∏ i, coefficient i) = 2 ^ Fintype.card ι + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < ∏ i, p i from prod_pos fun i _ => (hp i).pos)
    calc
      (∏ i, p i) * (∏ i, coefficient i) = ∏ i, (2 * p (f i) + 1) := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hc i).symm
      _ = ∏ i, (2 * p i + 1) :=
        Fintype.prod_equiv (Equiv.ofBijective f hbij) _ _ (fun _ => rfl)
      _ = (∏ i, p i) * (2 ^ Fintype.card ι + 1) := by rw [hbalance]; ring
  refine ⟨fun i => p (e i), fun i => coefficient (e i), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hp _, large_prime p hp hsize hbalance _⟩
  · intro i
    change 2 * p (e ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))) + 1 = coefficient (e i) * p (e i)
    rw [he i, hc (e i), mul_comm]
  · calc
      (∏ i, coefficient (e i)) = ∏ i, coefficient i :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = 2 ^ Fintype.card ι + 1 := hcoeff

end FiniteProducts

/-- Every squarefree fixed point with at least three distinct prime factors
produces one complete cycle of large primes with the prescribed multiplier
product.  The recurrence has a unique next residue modulo every odd modulus. -/
theorem squarefree_cycle {n r : ℕ} (hs : Squarefree n)
    (ha : OeisA245211.a n = n) (hr : n.primeFactors.card = r) (hr3 : 3 ≤ r) :
    ∃ p d : Fin r → ℕ,
      (∀ i, (p i).Prime ∧ 2 ^ (r - 1) < p i) ∧
      (∀ i, 2 * p ((⟨(i.val + 1) % _, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) + 1 = d i * p i) ∧
      (∏ i, d i) = 2 ^ r + 1 := by
  classical
  let S := n.primeFactors
  have hcard : Fintype.card S = r := by simpa [S] using hr
  have hnonempty : S.Nonempty := card_pos.mp (by dsimp [S]; omega)
  let inst : Nonempty S := hnonempty.to_subtype
  have hbalance : (∏ i : S, (2 * (i : ℕ) + 1)) =
      (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
    calc
      (∏ i : S, (2 * (i : ℕ) + 1)) = ∏ p ∈ S, (2 * p + 1) :=
        prod_coe_sort S (fun p => 2 * p + 1)
      _ = (2 ^ S.card + 1) * ∏ p ∈ S, p := squarefree_fixed_point_product hs ha
      _ = (2 ^ Fintype.card S + 1) * ∏ i : S, (i : ℕ) := by
        rw [Fintype.card_coe]
        exact congrArg (fun v : ℕ => (2 ^ S.card + 1) * v)
          (prod_coe_sort S (fun p => p)).symm
  have hcycle := prime_product_cycle (fun i : S => (i : ℕ))
    (fun i => Nat.prime_of_mem_primeFactors i.property) Subtype.val_injective
    (by omega) hbalance
  cases hcard
  exact hcycle

/-- A fixed point forces a nonzero cyclic walk modulo each of the five primes. -/
def MultiplierTest (r : ℕ) [NeZero r] : Prop :=
  ∀ d : Fin r → ℕ, (∏ i, d i) = 2 ^ r + 1 →
    (∀ q ∈ ({3, 5, 11, 13, 19} : Finset ℕ), ∃ x : Fin r → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i + 1) + 1 = (d i : ZMod q) * x i)) → False

private theorem fixed_point_impossible {n r : ℕ} [NeZero r] (hr : 6 ≤ r)
    (test : MultiplierTest r) (hs : Squarefree n) (hcard : n.primeFactors.card = r) :
    OeisA245211.a n ≠ n := by
  intro ha
  obtain ⟨p, d, hp, hrec, hd⟩ := squarefree_cycle hs ha hcard (by omega)
  apply test d hd
  intro q hq
  have casesQ : q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 13 ∨ q = 19 := by
    simpa only [mem_insert, mem_singleton] using hq
  have primeQ : q.Prime := by
    rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
  have boundQ : q < 2 ^ (r-1) := by
    calc
      q < 2 ^ 5 := by rcases casesQ with rfl | rfl | rfl | rfl | rfl <;> decide
      _ ≤ 2 ^ (r-1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fun i => (p i : ZMod q), ?_, ?_⟩
  · intro i h
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq primeQ (hp i).1).mp hdiv
    exact (boundQ.trans (hp i).2).ne heq
  · intro i
    have he := congrArg (Nat.cast : ℕ → ZMod q) (hrec i)
    push_cast at he
    have idx : i + 1 = ⟨(i.val + 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by
      apply Fin.ext
      change (i.val + (1 % r)) % r = (i.val + 1) % r
      rw [Nat.mod_eq_of_lt (by omega : 1 < r)]
    simpa only [idx] using he

theorem join (h209 : MultiplierTest 209) (h221 : MultiplierTest 221) :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hs hcard
  rcases hcard with hcard | hcard
  · exact fixed_point_impossible (by decide) h209 hs hcard
  · exact fixed_point_impossible (by decide) h221 hs hcard

end Counts209221

namespace Counts209221

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨174763, 17, [2, 3, 3, 7, 19, 73]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨3331, 3, [2, 3, 3, 5, 37]⟩,
  ⟨9901, 2, [2, 2, 3, 3, 5, 5, 11]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨911, 17, [2, 5, 7, 13]⟩,
  ⟨1823, 5, [2, 911]⟩,
  ⟨25523, 2, [2, 7, 1823]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨4049, 3, [2, 2, 2, 2, 11, 23]⟩,
  ⟨3231103, 3, [2, 3, 7, 19, 4049]⟩,
  ⟨3410623284654639440707, 5, [2, 3, 11, 19, 3331, 9901, 25523, 3231103]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨1567, 3, [2, 3, 3, 3, 29]⟩,
  ⟨1203457, 10, [2, 2, 2, 2, 2, 2, 2, 2, 3, 1567]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨479, 13, [2, 239]⟩,
  ⟨89683171, 2, [2, 3, 5, 79, 79, 479]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨8669, 2, [2, 2, 11, 197]⟩,
  ⟨20828694217, 10, [2, 2, 2, 3, 11, 19, 479, 8669]⟩,
  ⟨1607792018780394024095514317003, 7, [2, 11, 19, 29, 59, 1203457, 89683171, 20828694217]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨43691, 6, [2, 5, 17, 257]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨787, 2, [2, 3, 131]⟩,
  ⟨4714692062809, 23, [2, 2, 2, 3, 7, 13, 17, 317, 509, 787]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨10529, 3, [2, 2, 2, 2, 2, 7, 47]⟩,
  ⟨19604999, 13, [2, 7, 7, 19, 10529]⟩,
  ⟨33093238313, 3, [2, 2, 2, 211, 19604999]⟩,
  ⟨198559429879, 3, [2, 3, 33093238313]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨2797, 2, [2, 2, 3, 233]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨27064603, 2, [2, 3, 3, 61, 157, 157]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨91291, 2, [2, 3, 5, 17, 179]⟩,
  ⟨547747, 2, [2, 3, 91291]⟩,
  ⟨30517710531268447073, 3, [2, 2, 2, 2, 2, 23, 2797, 547747, 27064603]⟩,
  ⟨224915526615448454928011, 2, [2, 5, 11, 67, 30517710531268447073]⟩,
  ⟨100312324870490010897892907, 2, [2, 223, 224915526615448454928011]⟩,
  ⟨4507513575406446515845401458366741487526913, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 17, 198559429879, 100312324870490010897892907]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)


end Counts209221

namespace Counts209221
open Finset

/-- The product of all prime tokens assigned to one position. -/
def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

/-- Every factorization of a finite product of prime occurrences allocates
each occurrence to exactly one factor.  Repeated primes remain distinct
because the allocation is indexed by positions in the list. -/
theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod
  revert d
  revert hL
  induction L with
  | nil =>
      intro hL d hprod
      refine ⟨Fin.elim0, ?_⟩
      intro i
      have hdiv : d i ∣ 1 := by
        simpa only [hprod, List.prod_nil] using
          (dvd_prod_of_mem d (mem_univ i))
      simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
      intro hL d hprod
      have hq : q.Prime := hL q (by simp)
      have htailprime : ∀ t ∈ L, t.Prime := by
        intro t ht
        exact hL t (by simp [ht])
      have hqdiv : q ∣ ∏ i, d i := by
        rw [hprod, List.prod_cons]
        exact dvd_mul_right q L.prod
      obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
      obtain ⟨c, hc⟩ := ha
      let rest : ι → ℕ := fun i => if a = i then c else d i
      have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
        by_cases hai : a = i
        · subst i
          simpa [rest] using hc
        · simp [rest, hai]
      have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
        calc
          (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) :=
            prod_congr rfl fun i _ => hpoint i
          _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i :=
            prod_mul_distrib
          _ = q * ∏ i, rest i := by simp
      have hrest : (∏ i, rest i) = L.prod := by
        apply Nat.eq_of_mul_eq_mul_left hq.pos
        rw [← hsplit, hprod, List.prod_cons]
      obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
      refine ⟨Fin.cons a pos, ?_⟩
      intro i
      rw [hpoint i, hpos i]
      simp [tokenMultiplier, Fin.prod_univ_succ]

namespace Case209

private abbrev primes : List ℕ := [3, 419, 683, 174763, 3410623284654639440707, 1607792018780394024095514317003]
private abbrev total : ℕ := 2^209+1
private abbrev State := ZMod 3 × ZMod 5 × ZMod 11 × ZMod 19
private def advance (d : ℕ) (s : State) : State :=
  ((d*s.1-1)*2, (d*s.2.1-1)*3, (d*s.2.2.1-1)*6, (d*s.2.2.2-1)*10)
private def live (s : State) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2 != 0
private abbrev base : State := (2,4,10,18)

private def divisors : List ℕ := [1, 3, 419, 683, 1257, 2049, 174763, 286177, 524289, 858531, 73225697, 119363129, 219677091, 358089387, 50013151051, 150039453153, 3410623284654639440707, 10231869853963918322121, 1429051156270293925656233, 2329455703419118738002881, 4287153468810881776968699, 6988367110257356214008643, 596050757096098752576277441, 976041939732610751223207139, 1788152271288296257728832323, 2928125819197832253669621417, 249745267223265377329460247779, 407102667096635448009597492203, 749235801669796131988380743337, 1221308001289906344028792476609, 1607792018780394024095514317003, 4823376056341182072286542951009, 170576017513490252716021349233057, 511728052540470758148064047699171, 673664855868985096096020498824257, 1098121948827009118457236278513049, 2020994567606955288288061496472771, 3294365846481027355371708835539147, 280982556578118000833004368582395289, 460113096558516820633582000696967531, 842947669734354002499013105747185867, 1380339289675550461900746002090902593, 117731691206231442349028830436023626091, 191911086142854594568941983741775982387, 353195073618694327047086491308070878273, 575733258428563783706825951225327947161, 80410745093856075124386691187804136620153, 241232235281568225373160073563412409860459, 5483572896134301209222193753716761471882355020441121, 16450718688402903627666581261150284415647065061323363, 2297617043480272206664099182807323056718706753564829699, 3745280288059727725898758333788548085295648478961285643, 6892851130440816619992297548421969170156120260694489097, 11235840864179183177696275001365644255886945436883856929, 958325650047118882227298246980802385110576010437351629323, 1569272440697025917151579741857401647738876712684778684417, 2874976950141356646681894740942407155331728031312054887969, 4707817322091077751454739225572204943216630138054336053251, 401538447369742811653237965484956199361331348373250332686337, 654536418982182196561244702687888029030523415128711162827609, 1204615342109228434959713896454868598083994045119750998059011, 1963609256946546589683734108063664087091570245386133488482827, 274250759553534340359161530426225084163789310938929977224768171, 822752278660603021077484591278675252491367932816789931674304513]

private def states0 : List State := [
  (2,3,8,8), (2,4,3,14), (2,1,4,7), (2,4,7,10), (2,1,8,3), (2,3,9,15), (2,1,1,18),
  (1,3,3,1), (2,4,4,2), (2,1,9,10), (2,4,1,13), (2,3,10,3), (2,3,3,18), (2,1,10,17),
  (2,1,3,13), (2,4,10,12), (2,4,3,8), (2,3,1,17), (2,1,8,16), (2,1,1,12), (2,4,4,15),
  (2,4,1,7), (2,1,10,11), (2,1,3,7), (2,4,6,10), (2,1,7,3), (2,4,10,6), (1,3,2,1),
  (2,1,4,14), (2,4,7,17), (2,1,8,10), (2,1,1,6), (2,3,6,14), (2,1,9,17), (2,4,1,1),
  (2,3,10,10), (2,4,9,12), (2,1,10,5), (2,1,7,16), (2,4,3,15), (1,4,8,1), (2,3,1,5),
  (2,1,4,8), (2,4,7,11), (2,4,4,3), (2,1,9,11), (2,4,1,14), (2,4,9,6), (2,3,7,15),
  (2,1,10,18), (1,3,1,1), (2,1,3,14), (2,1,7,10), (2,4,10,13), (2,3,8,3), (2,1,4,2),
  (2,3,9,10), (2,1,1,13), (2,4,4,16), (2,4,8,12), (2,1,9,5), (2,4,1,8), (2,1,10,12),
  (1,4,7,1), (2,1,3,8), (2,3,4,1), (2,4,10,7), (2,3,8,16), (2,4,3,3), (2,1,4,15),
  (2,1,1,7), (2,4,1,2), (2,3,3,7), (2,1,6,10), (2,4,9,13), (2,1,10,6), (2,3,4,14),
  (2,1,7,17), (2,4,10,1), (2,3,8,10), (2,4,7,12), (2,1,8,5), (2,1,1,1), (2,1,9,12),
  (1,4,6,1), (2,3,10,5), (2,1,3,15), (1,1,8,1), (2,1,7,11), (2,4,10,14), (2,4,3,10),
  (2,1,4,3), (1,3,10,1), (2,3,9,11), (2,1,1,14), (2,4,4,17), (2,1,9,6), (2,3,7,10),
  (2,1,10,13), (2,3,4,2), (2,4,10,8), (2,1,4,16), (2,1,8,12), (2,3,9,5), (2,1,1,8),
  (2,4,8,7), (2,4,1,3), (2,4,9,14), (2,1,10,7), (2,1,3,3), (2,4,10,2), (2,4,3,17),
  (2,3,1,7), (2,4,7,13), (2,1,1,2), (2,4,4,5), (2,3,6,10), (2,1,9,13), (2,4,1,16),
  (2,1,6,5), (2,3,7,17), (2,1,10,1), (2,1,7,12), (2,4,10,15), (1,4,4,1), (2,3,8,5),
  (2,4,7,7), (2,1,1,15), (2,4,8,14), (2,4,1,10), (2,3,3,15), (1,3,8,1), (2,3,7,11),
  (2,1,10,14), (2,1,3,10), (2,3,4,3), (2,1,7,6), (2,4,3,5), (2,3,1,14), (2,1,4,17),
  (2,4,7,1), (2,3,9,6), (2,4,4,12), (2,4,8,8), (2,1,9,1), (2,4,9,15), (1,4,3,1),
  (2,1,10,8), (2,3,4,16), (2,4,10,3), (2,3,8,12), (2,3,1,8), (2,1,8,7), (2,1,1,3),
  (2,4,4,6), (1,3,7,1), (2,1,9,14), (2,4,1,17), (2,3,10,7), (2,3,3,3), (2,1,10,2),
  (2,1,3,17), (2,1,7,13), (2,4,10,16), (2,1,4,5), (2,4,7,8), (2,3,9,13), (2,1,1,16),
  (1,4,2,1), (2,3,6,5), (2,4,1,11), (2,4,9,3), (2,1,10,15), (2,1,3,11), (2,4,6,14),
  (2,4,10,10), (2,4,3,6), (1,3,6,1), (2,4,7,2), (2,1,8,14), (2,1,1,10), (2,1,9,2),
  (2,3,10,14), (2,3,3,10), (2,4,9,16), (2,3,7,6), (2,1,3,5), (2,1,7,1), (2,1,4,12),
  (2,4,7,15), (1,4,1,1), (2,1,8,8), (2,4,4,7), (2,1,9,15), (2,3,10,8), (2,4,9,10),
  (2,1,10,3), (2,1,3,18), (2,4,10,17), (2,4,3,13), (2,3,1,3), (2,1,4,6), (2,1,8,2),
  (2,1,1,17), (2,4,4,1), (2,4,8,16), (2,4,1,12), (2,3,3,17), (2,3,7,13), (2,1,10,16),
  (2,1,3,12), (2,3,4,5), (2,1,7,8), (2,4,3,7), (2,4,7,3), (1,1,2,1), (2,1,1,11),
  (2,4,4,14), (2,4,8,10), (2,4,1,6), (1,3,4,1), (2,1,6,14), (2,4,9,17), (2,1,10,10),
  (2,1,3,6), (2,1,7,2), (2,4,10,5), (2,3,8,14), (2,4,3,1), (2,3,1,10), (2,4,7,16),
  (2,1,1,5), (2,4,4,8), (2,1,9,16), (1,4,10,1), (2,3,3,5), (2,4,9,11), (2,3,4,12),
  (2,1,7,15)]

private def states2 : List State := [
  (1,1,1,1), (2,3,8,8), (2,1,9,10), (2,4,1,13), (2,4,3,8), (2,1,8,16), (1,3,2,1),
  (2,1,4,14), (2,4,7,17), (2,3,6,14), (2,3,10,10), (2,1,7,16), (1,1,10,1), (2,4,1,14),
  (2,3,9,10), (2,4,4,16), (2,1,7,17), (1,1,8,1), (2,4,3,10), (2,1,4,16), (2,1,1,8),
  (1,1,7,1), (2,4,9,14), (2,4,7,13), (2,3,6,10), (2,1,9,13), (1,1,6,1), (2,4,1,10),
  (1,3,8,1), (2,1,10,14), (2,3,1,14), (1,4,3,1), (2,3,4,16), (2,1,3,17), (1,1,4,1),
  (2,4,6,14), (2,4,3,6), (2,1,8,14), (2,1,1,10), (1,1,3,1), (2,4,8,16), (2,4,1,12),
  (2,3,3,17), (1,1,2,1), (2,4,8,10), (2,4,9,17), (2,4,4,8)]

private def states3 : List State := [
  (2,3,8,8), (2,4,1,13), (2,3,4,6), (1,4,4,17), (2,4,3,8), (2,4,4,15), (1,1,6,17),
  (2,4,1,7), (2,3,3,12), (1,3,8,17), (2,3,8,15), (2,4,1,1), (2,4,9,12), (1,4,3,17),
  (2,4,3,15), (1,3,7,17), (2,4,9,6), (2,1,1,13), (1,4,2,17), (2,4,1,8), (2,1,10,12),
  (1,1,4,17), (2,1,3,8), (2,4,3,3), (1,3,6,17), (2,4,8,6), (2,1,10,6), (2,4,7,12),
  (1,4,1,17), (2,1,9,12), (2,4,1,15), (1,1,3,17), (2,4,7,6), (2,4,8,13), (2,1,10,13),
  (1,1,2,17), (2,1,1,8), (2,4,1,3), (1,3,4,17), (2,3,3,8), (2,1,10,7), (2,1,8,6),
  (2,1,9,13), (1,4,10,17), (2,4,9,8), (2,1,10,1), (2,1,7,12), (1,1,1,17), (2,4,7,7),
  (2,1,1,15), (1,3,3,17), (2,1,9,7), (2,4,6,13), (2,4,4,12), (2,1,10,8), (1,3,2,17),
  (2,3,1,8), (2,4,4,6), (2,3,8,6), (2,4,3,12), (1,4,8,17), (1,1,10,17), (2,1,9,8),
  (2,1,10,15), (1,3,1,17), (2,4,4,13), (2,3,7,6), (1,4,7,17), (2,4,6,8), (2,4,7,15),
  (2,1,8,8), (2,3,10,8), (2,1,10,3), (2,1,4,6), (1,4,6,17), (2,1,3,12), (1,1,8,17),
  (2,1,7,8), (2,4,3,7), (1,3,10,17), (2,3,6,13), (1,1,7,17), (2,1,6,8)]

private def states5 : List State := [
  (2,1,1,18), (2,4,9,18), (2,4,8,18), (2,4,7,18), (2,1,9,18), (2,4,6,18), (2,1,8,18),
  (2,1,7,18), (2,4,4,18), (2,1,6,18), (2,4,3,18), (2,4,2,18), (2,1,4,18), (2,3,6,18),
  (2,4,1,18), (2,1,3,18), (2,1,2,18), (2,3,4,18)]

private def states6 : List State := [
  (2,3,7,14), (2,3,1,17), (1,4,9,1), (2,3,3,12), (2,4,3,2), (2,4,7,5), (1,1,9,1),
  (2,4,4,10), (2,1,3,2), (2,4,3,16), (2,3,1,6), (1,3,9,1), (2,1,4,10), (2,3,3,2),
  (2,1,3,16), (2,1,1,15), (2,4,1,10), (2,3,7,5), (2,4,7,14), (2,4,1,17), (2,3,4,10),
  (2,3,3,16), (2,3,1,15), (2,1,1,10), (2,1,7,14), (2,1,1,17), (2,1,3,12), (2,3,1,10)]

private def states7 : List State := [
  (2,3,8,8), (2,4,1,13), (2,4,10,12), (2,4,3,8), (2,4,4,15), (2,4,1,7), (2,4,10,6),
  (2,4,1,1), (2,4,9,12), (2,4,3,15), (2,4,4,3), (1,3,7,17), (2,4,9,6), (2,4,10,13),
  (2,1,1,13), (1,4,2,17), (2,4,1,8), (2,1,10,12), (2,4,10,7), (2,4,3,3), (2,1,4,15),
  (1,3,6,17), (2,1,1,7), (2,4,8,6), (2,4,9,13), (2,4,10,1), (2,4,7,12), (2,4,1,15),
  (1,1,3,17), (2,4,9,7), (2,4,7,6), (2,4,8,13), (2,4,10,8), (2,4,1,3), (2,3,3,8),
  (2,1,9,13), (2,3,10,6), (2,4,9,8), (2,4,10,15), (2,4,7,7), (2,3,9,12), (2,3,3,15),
  (2,4,6,13), (2,3,4,3), (2,4,7,1), (2,4,4,12), (2,4,8,8), (2,4,10,3), (2,4,4,6),
  (2,4,3,12), (1,4,8,17), (2,4,7,8), (2,4,8,15), (2,1,9,8), (2,4,4,13), (2,1,6,13),
  (2,3,7,6), (2,4,6,8), (2,1,7,1), (2,4,7,15), (2,4,3,13), (2,1,4,6), (2,1,3,12),
  (2,4,3,7), (2,1,8,15), (2,4,1,6), (2,1,6,8)]

private def states10 : List State := [
  (2,4,4,10), (2,4,3,16), (1,3,9,1), (2,4,7,14), (2,4,1,17), (2,3,4,10), (2,1,7,14)]

private def states11 : List State := [
  (2,3,4,8), (2,4,7,13), (1,4,9,17), (2,1,7,13), (2,4,3,6), (1,1,9,17), (2,4,1,12),
  (2,3,7,13), (2,1,3,6), (2,4,4,8)]

private def states13 : List State := [
  (2,1,10,18), (2,3,10,18)]

private def states14 : List State := [
  (2,1,1,12), (2,1,4,8), (2,3,4,8), (1,4,9,17), (2,1,7,13), (2,1,3,6), (1,3,9,17)]

private def states16 : List State := [
  (2,4,3,14), (2,4,7,10), (2,4,4,2), (2,1,9,10), (2,4,1,13), (2,1,10,17), (2,3,4,6),
  (2,4,10,12), (2,4,3,8), (2,4,1,7), (2,3,10,16), (2,4,6,10), (2,4,10,6), (2,4,7,17),
  (2,4,3,15), (1,4,8,1), (2,1,4,8), (2,4,1,14), (2,4,10,13), (2,1,4,2), (2,1,1,13),
  (2,4,4,16), (2,4,1,8), (2,4,10,7), (2,1,1,7), (2,1,6,10), (2,4,9,13), (2,4,6,5),
  (2,4,10,1), (2,3,8,10), (2,4,7,12), (2,3,9,17), (2,1,1,1), (2,4,1,15), (2,3,7,16),
  (2,1,3,15), (2,4,10,14), (2,4,3,10), (2,4,7,6), (2,1,1,14), (2,4,4,17), (2,4,9,1),
  (2,4,10,8), (2,1,4,16), (2,1,8,12), (2,4,1,3), (2,3,10,12), (2,3,3,8), (2,4,9,14),
  (2,3,4,15), (2,4,3,17), (2,4,7,13), (2,4,1,16), (2,1,7,12), (2,4,10,15), (2,4,8,14),
  (2,4,1,10), (2,3,3,15), (2,1,3,10), (2,3,9,6), (2,4,4,12), (2,4,8,8), (2,4,10,3),
  (2,4,4,6), (1,3,7,1), (2,4,8,2), (2,1,9,14), (2,3,3,3), (2,1,3,17), (2,4,10,16),
  (2,4,3,12), (2,4,7,8), (1,4,2,1), (2,3,7,12), (2,1,10,15), (2,4,6,14), (2,1,7,7),
  (2,4,10,10), (2,4,3,6), (1,3,6,1), (2,3,3,10), (2,4,9,16), (2,1,4,12), (2,4,7,15),
  (2,1,8,8), (2,4,8,3), (1,1,3,1), (2,4,9,10), (2,4,10,17), (2,3,8,7), (2,4,3,13),
  (2,4,8,16), (2,4,1,12), (2,4,3,7), (2,4,4,14), (2,4,8,10), (2,1,9,3), (2,4,1,6),
  (2,1,6,14), (2,4,9,17), (2,4,7,16), (2,4,4,8), (2,3,4,12), (2,1,7,15)]

private def states18 : List State := [
  (1,3,3,1), (2,4,1,8), (1,4,7,1), (2,4,3,17), (2,1,3,10), (2,4,9,10), (2,4,4,14),
  (2,3,1,10), (2,4,7,16)]

private def states19 : List State := [
  (2,4,1,13), (2,4,10,12), (2,4,3,8), (1,3,8,17), (2,4,10,6), (1,3,7,17), (2,4,10,13),
  (2,1,1,13), (2,4,1,8), (2,4,10,7), (1,3,6,17), (2,4,10,1), (2,4,10,8), (1,1,2,17),
  (1,3,4,17), (2,3,3,8), (2,4,10,15), (1,3,3,17), (2,4,10,3), (1,3,2,17), (1,3,1,17),
  (2,1,6,13), (1,4,7,17), (1,4,6,17), (1,1,8,17), (1,3,10,17), (2,3,9,8), (2,1,4,13)]

private def states21 : List State := [
  (2,4,9,18), (2,4,8,18), (2,4,7,18), (2,1,9,18), (2,4,6,18), (2,4,4,18), (2,3,8,18),
  (2,4,3,18), (2,4,2,18), (2,4,1,18), (2,1,2,18)]

private def states22 : List State := [
  (1,4,9,1), (2,1,1,6), (2,1,3,2), (2,4,1,15), (2,1,7,5), (1,3,9,1), (2,1,4,10),
  (2,1,3,16), (2,3,7,5), (2,3,4,10), (2,4,3,12), (2,1,7,14), (2,1,1,17), (2,1,3,12)]

private def states23 : List State := [
  (2,3,4,6), (2,3,3,12), (1,3,8,17), (2,3,8,15), (1,4,3,17), (2,1,10,13), (2,1,1,8),
  (2,1,8,6), (2,1,7,12), (2,1,1,15), (2,1,9,7), (2,3,10,8), (2,3,9,8), (2,1,4,13),
  (2,3,6,13), (1,1,7,17)]

private def states26 : List State := [
  (1,1,9,1)]

private def states27 : List State := [
  (2,1,4,8), (1,4,9,17), (1,1,9,17)]

private def states29 : List State := [
  (2,1,10,18)]

private def states30 : List State := [
  (2,3,8,8), (1,3,3,1), (2,1,9,10), (2,4,1,13), (2,1,10,17), (2,4,3,8), (2,1,8,16),
  (2,4,6,10), (2,4,7,17), (2,1,8,10), (2,3,6,14), (2,1,9,17), (2,3,10,10), (1,4,8,1),
  (2,4,1,14), (2,1,7,10), (2,4,4,16), (2,4,1,8), (2,1,10,12), (1,4,7,1), (2,3,8,16),
  (2,1,6,10), (2,1,10,6), (2,1,7,17), (1,4,6,1), (2,4,3,10), (2,4,4,17), (2,1,10,13),
  (2,1,1,8), (1,1,7,1), (2,1,10,7), (2,4,3,17), (2,1,9,13), (2,1,10,1), (1,4,4,1),
  (1,1,6,1), (2,4,8,14), (2,1,10,14), (2,1,3,10), (1,4,3,1), (2,1,10,8), (2,3,4,16),
  (2,1,3,17), (2,4,7,8), (1,4,2,1), (2,1,10,15), (2,1,1,10), (2,4,9,16), (1,4,1,1),
  (2,4,9,10), (2,1,10,3), (2,4,3,13), (2,3,3,17), (2,1,10,16), (2,4,4,14), (2,4,1,6),
  (2,1,10,10), (2,3,1,10), (2,4,7,16), (1,4,10,1)]

private def states32 : List State := [
  (2,4,7,13), (2,4,3,6), (2,4,1,12), (2,4,4,8)]

private def states34 : List State := [
  (2,4,3,14), (2,4,7,10), (2,1,9,10), (2,4,1,13), (2,1,10,17), (2,3,4,6), (2,4,10,12),
  (2,4,3,8), (2,4,1,7), (2,3,10,16), (2,4,6,10), (2,4,10,6), (2,4,7,17), (2,4,3,15),
  (1,4,8,1), (2,1,4,8), (2,4,1,14), (2,4,10,13), (2,1,1,13), (2,4,4,16), (2,4,1,8),
  (2,4,10,7), (2,1,6,10), (2,4,9,13), (2,4,10,1), (2,3,8,10), (2,4,7,12), (2,3,9,17),
  (2,3,7,16), (2,4,10,14), (2,4,3,10), (2,1,1,14), (2,4,4,17), (2,4,10,8), (2,1,4,16),
  (2,3,3,8), (2,4,9,14), (2,4,3,17), (2,4,7,13), (2,4,1,16), (2,1,7,12), (2,4,10,15),
  (2,4,8,14), (2,4,1,10), (2,4,8,8), (2,4,10,3), (2,4,4,6), (1,3,7,1), (2,1,9,14),
  (2,1,3,17), (2,4,10,16), (2,4,7,8), (1,4,2,1), (2,4,6,14), (2,4,10,10), (2,4,3,6),
  (1,3,6,1), (2,3,3,10), (2,4,9,16), (2,1,8,8), (1,1,3,1), (2,4,9,10), (2,4,10,17),
  (2,4,3,13), (2,4,8,16), (2,4,1,12), (2,4,4,14), (2,4,8,10), (2,4,1,6), (2,1,6,14),
  (2,4,9,17), (2,4,7,16), (2,4,4,8)]

private def states35 : List State := [
  (2,3,8,8), (2,1,3,13), (2,3,4,6), (1,1,6,17), (2,3,3,12), (1,3,8,17), (2,3,7,8),
  (2,3,8,15), (1,4,3,17), (2,3,6,8), (2,4,9,6), (2,1,1,13), (1,1,4,17), (2,1,4,15),
  (2,1,1,1), (2,1,9,12), (2,4,1,15), (1,1,3,17), (2,1,3,15), (2,4,7,6), (2,4,8,13),
  (2,1,10,13), (1,1,2,17), (2,1,1,8), (2,4,1,3), (2,3,3,8), (2,1,3,3), (2,1,8,6),
  (2,1,9,13), (2,4,9,8), (2,1,7,12), (1,1,1,17), (2,1,1,15), (2,1,9,7), (2,1,8,13),
  (2,4,4,12), (2,1,10,8), (1,3,2,17), (2,3,1,8), (2,4,3,12), (1,1,10,17), (2,3,7,12),
  (2,1,7,7), (2,4,4,13), (2,1,6,13), (2,4,6,8), (2,4,7,15), (2,3,10,8), (1,1,8,17),
  (2,4,3,7), (2,1,8,15), (2,3,9,8), (2,1,4,13), (2,3,6,13), (1,1,7,17)]

private def states38 : List State := [
  (2,3,7,14), (1,1,9,1), (2,4,4,10), (2,4,3,16), (2,1,3,16), (2,4,7,14), (2,4,1,17)]

private def states39 : List State := [
  (1,3,8,17), (1,3,7,17), (1,3,6,17), (1,1,2,17), (1,3,4,17), (1,3,3,17), (1,3,2,17),
  (1,3,1,17), (1,4,7,17), (1,4,6,17), (1,1,8,17), (1,3,10,17)]

private def states41 : List State := [
  (2,4,9,18), (2,4,8,18), (2,4,7,18), (2,1,9,18), (2,4,6,18), (2,4,4,18), (2,3,8,18),
  (2,4,3,18), (2,4,2,18), (2,4,1,18), (2,1,2,18)]

private def states42 : List State := [
  (1,4,9,1), (1,3,9,1), (2,1,4,10), (2,1,3,16), (2,3,4,10), (2,1,7,14), (2,1,1,17)]

private def states43 : List State := [
  (2,1,1,12), (2,3,3,6), (2,4,7,13), (2,4,3,6), (2,4,1,12), (2,4,4,8), (1,3,9,17)]

private def states46 : List State := [
  (1,4,9,17), (1,1,9,17)]

private def states47 : List State := [
  (2,1,10,18)]

private def states48 : List State := [
  (2,4,10,12), (2,4,10,6), (2,4,10,13), (2,4,10,7), (2,4,10,1), (1,1,8,1), (2,4,10,14),
  (2,1,1,14), (2,4,10,8), (2,4,10,15), (2,4,1,10), (2,4,10,3), (1,3,7,1), (2,4,10,16),
  (2,4,10,10), (2,3,3,10), (2,4,10,17), (2,1,6,14)]

private def states50 : List State := [
  (2,3,8,8), (2,1,8,16), (2,1,4,14), (2,3,6,14), (2,3,10,10), (2,3,9,10), (2,1,7,17),
  (2,1,1,8), (1,1,7,1), (2,1,9,13), (1,3,8,1), (2,1,10,14), (1,4,3,1), (2,3,4,16),
  (2,1,1,10), (2,3,3,17)]

private def states51 : List State := [
  (2,4,4,15), (2,4,1,1), (2,4,9,12), (2,4,1,8), (2,4,3,3), (2,4,8,6), (2,4,7,7),
  (1,3,3,17), (2,4,6,13), (1,4,7,17), (2,1,4,6)]

private def states54 : List State := [
  (1,4,9,1), (2,1,4,10)]

private def states55 : List State := [
  (1,1,3,17), (1,4,8,17)]

private def states57 : List State := [
  (2,3,2,18), (2,1,6,18)]

private def states58 : List State := [
  (2,4,4,10), (2,4,3,16), (2,4,7,14), (2,4,1,17)]

private def states59 : List State := [
  (2,3,4,8), (2,1,7,13), (1,1,9,17)]

private def states62 : List State := [
  (1,3,9,17)]

private def states63 : List State := [
  (2,4,10,18)]

private def states (r : ℕ) : List State :=
  if r < 170576017513490252716021349233057 then
    if r < 3410623284654639440707 then
      if r < 524289 then
        if r < 1257 then
          if r < 419 then
            if r < 3 then
              states0
            else
              []
          else
            if r < 683 then
              states2
            else
              states3
        else
          if r < 174763 then
            if r < 2049 then
              []
            else
              states5
          else
            if r < 286177 then
              states6
            else
              states7
      else
        if r < 219677091 then
          if r < 73225697 then
            if r < 858531 then
              []
            else
              []
          else
            if r < 119363129 then
              states10
            else
              states11
        else
          if r < 50013151051 then
            if r < 358089387 then
              []
            else
              states13
          else
            if r < 150039453153 then
              states14
            else
              []
    else
      if r < 1788152271288296257728832323 then
        if r < 4287153468810881776968699 then
          if r < 1429051156270293925656233 then
            if r < 10231869853963918322121 then
              states16
            else
              []
          else
            if r < 2329455703419118738002881 then
              states18
            else
              states19
        else
          if r < 596050757096098752576277441 then
            if r < 6988367110257356214008643 then
              []
            else
              states21
          else
            if r < 976041939732610751223207139 then
              states22
            else
              states23
      else
        if r < 749235801669796131988380743337 then
          if r < 249745267223265377329460247779 then
            if r < 2928125819197832253669621417 then
              []
            else
              []
          else
            if r < 407102667096635448009597492203 then
              states26
            else
              states27
        else
          if r < 1607792018780394024095514317003 then
            if r < 1221308001289906344028792476609 then
              []
            else
              states29
          else
            if r < 4823376056341182072286542951009 then
              states30
            else
              []
  else
    if r < 5483572896134301209222193753716761471882355020441121 then
      if r < 842947669734354002499013105747185867 then
        if r < 2020994567606955288288061496472771 then
          if r < 673664855868985096096020498824257 then
            if r < 511728052540470758148064047699171 then
              states32
            else
              []
          else
            if r < 1098121948827009118457236278513049 then
              states34
            else
              states35
        else
          if r < 280982556578118000833004368582395289 then
            if r < 3294365846481027355371708835539147 then
              []
            else
              []
          else
            if r < 460113096558516820633582000696967531 then
              states38
            else
              states39
      else
        if r < 353195073618694327047086491308070878273 then
          if r < 117731691206231442349028830436023626091 then
            if r < 1380339289675550461900746002090902593 then
              []
            else
              states41
          else
            if r < 191911086142854594568941983741775982387 then
              states42
            else
              states43
        else
          if r < 80410745093856075124386691187804136620153 then
            if r < 575733258428563783706825951225327947161 then
              []
            else
              []
          else
            if r < 241232235281568225373160073563412409860459 then
              states46
            else
              states47
    else
      if r < 2874976950141356646681894740942407155331728031312054887969 then
        if r < 6892851130440816619992297548421969170156120260694489097 then
          if r < 2297617043480272206664099182807323056718706753564829699 then
            if r < 16450718688402903627666581261150284415647065061323363 then
              states48
            else
              []
          else
            if r < 3745280288059727725898758333788548085295648478961285643 then
              states50
            else
              states51
        else
          if r < 958325650047118882227298246980802385110576010437351629323 then
            if r < 11235840864179183177696275001365644255886945436883856929 then
              []
            else
              []
          else
            if r < 1569272440697025917151579741857401647738876712684778684417 then
              states54
            else
              states55
      else
        if r < 1204615342109228434959713896454868598083994045119750998059011 then
          if r < 401538447369742811653237965484956199361331348373250332686337 then
            if r < 4707817322091077751454739225572204943216630138054336053251 then
              []
            else
              states57
          else
            if r < 654536418982182196561244702687888029030523415128711162827609 then
              states58
            else
              states59
        else
          if r < 274250759553534340359161530426225084163789310938929977224768171 then
            if r < 1963609256946546589683734108063664087091570245386133488482827 then
              []
            else
              []
          else
            if r < 822752278660603021077484591278675252491367932816789931674304513 then
              states62
            else
              states63
private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide
  simpa [tokenMultiplier, flags] using enumerated flags


private def allowed (r : ℕ) (s : State) : Prop := r ∈ divisors ∧ s ∈ states r

private def closedRow (r : ℕ) (s : State) : Bool :=
  divisors.all fun d =>
    !(decide (d ∣ r) && live (advance d s)) ||
      (divisors.contains (r / d) && (states (r / d)).contains (advance d s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s0 : (states 1).all (closedRow 1) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : (states 3).all (closedRow 3) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (states 419).all (closedRow 419) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : (states 683).all (closedRow 683) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (states 1257).all (closedRow 1257) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : (states 2049).all (closedRow 2049) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (states 174763).all (closedRow 174763) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : (states 286177).all (closedRow 286177) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (states 524289).all (closedRow 524289) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : (states 858531).all (closedRow 858531) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (states 73225697).all (closedRow 73225697) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : (states 119363129).all (closedRow 119363129) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (states 219677091).all (closedRow 219677091) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : (states 358089387).all (closedRow 358089387) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (states 50013151051).all (closedRow 50013151051) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : (states 150039453153).all (closedRow 150039453153) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (states 3410623284654639440707).all (closedRow 3410623284654639440707) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : (states 10231869853963918322121).all (closedRow 10231869853963918322121) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (states 1429051156270293925656233).all (closedRow 1429051156270293925656233) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : (states 2329455703419118738002881).all (closedRow 2329455703419118738002881) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (states 4287153468810881776968699).all (closedRow 4287153468810881776968699) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : (states 6988367110257356214008643).all (closedRow 6988367110257356214008643) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (states 596050757096098752576277441).all (closedRow 596050757096098752576277441) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : (states 976041939732610751223207139).all (closedRow 976041939732610751223207139) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (states 1788152271288296257728832323).all (closedRow 1788152271288296257728832323) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : (states 2928125819197832253669621417).all (closedRow 2928125819197832253669621417) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (states 249745267223265377329460247779).all (closedRow 249745267223265377329460247779) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : (states 407102667096635448009597492203).all (closedRow 407102667096635448009597492203) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (states 749235801669796131988380743337).all (closedRow 749235801669796131988380743337) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : (states 1221308001289906344028792476609).all (closedRow 1221308001289906344028792476609) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : (states 1607792018780394024095514317003).all (closedRow 1607792018780394024095514317003) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : (states 4823376056341182072286542951009).all (closedRow 4823376056341182072286542951009) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : (states 170576017513490252716021349233057).all (closedRow 170576017513490252716021349233057) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : (states 511728052540470758148064047699171).all (closedRow 511728052540470758148064047699171) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : (states 673664855868985096096020498824257).all (closedRow 673664855868985096096020498824257) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : (states 1098121948827009118457236278513049).all (closedRow 1098121948827009118457236278513049) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : (states 2020994567606955288288061496472771).all (closedRow 2020994567606955288288061496472771) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : (states 3294365846481027355371708835539147).all (closedRow 3294365846481027355371708835539147) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : (states 280982556578118000833004368582395289).all (closedRow 280982556578118000833004368582395289) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : (states 460113096558516820633582000696967531).all (closedRow 460113096558516820633582000696967531) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : (states 842947669734354002499013105747185867).all (closedRow 842947669734354002499013105747185867) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : (states 1380339289675550461900746002090902593).all (closedRow 1380339289675550461900746002090902593) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : (states 117731691206231442349028830436023626091).all (closedRow 117731691206231442349028830436023626091) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : (states 191911086142854594568941983741775982387).all (closedRow 191911086142854594568941983741775982387) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : (states 353195073618694327047086491308070878273).all (closedRow 353195073618694327047086491308070878273) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : (states 575733258428563783706825951225327947161).all (closedRow 575733258428563783706825951225327947161) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : (states 80410745093856075124386691187804136620153).all (closedRow 80410745093856075124386691187804136620153) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : (states 241232235281568225373160073563412409860459).all (closedRow 241232235281568225373160073563412409860459) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : (states 5483572896134301209222193753716761471882355020441121).all (closedRow 5483572896134301209222193753716761471882355020441121) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : (states 16450718688402903627666581261150284415647065061323363).all (closedRow 16450718688402903627666581261150284415647065061323363) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : (states 2297617043480272206664099182807323056718706753564829699).all (closedRow 2297617043480272206664099182807323056718706753564829699) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : (states 3745280288059727725898758333788548085295648478961285643).all (closedRow 3745280288059727725898758333788548085295648478961285643) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : (states 6892851130440816619992297548421969170156120260694489097).all (closedRow 6892851130440816619992297548421969170156120260694489097) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : (states 11235840864179183177696275001365644255886945436883856929).all (closedRow 11235840864179183177696275001365644255886945436883856929) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : (states 958325650047118882227298246980802385110576010437351629323).all (closedRow 958325650047118882227298246980802385110576010437351629323) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : (states 1569272440697025917151579741857401647738876712684778684417).all (closedRow 1569272440697025917151579741857401647738876712684778684417) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : (states 2874976950141356646681894740942407155331728031312054887969).all (closedRow 2874976950141356646681894740942407155331728031312054887969) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : (states 4707817322091077751454739225572204943216630138054336053251).all (closedRow 4707817322091077751454739225572204943216630138054336053251) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : (states 401538447369742811653237965484956199361331348373250332686337).all (closedRow 401538447369742811653237965484956199361331348373250332686337) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : (states 654536418982182196561244702687888029030523415128711162827609).all (closedRow 654536418982182196561244702687888029030523415128711162827609) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : (states 1204615342109228434959713896454868598083994045119750998059011).all (closedRow 1204615342109228434959713896454868598083994045119750998059011) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s61 : (states 1963609256946546589683734108063664087091570245386133488482827).all (closedRow 1963609256946546589683734108063664087091570245386133488482827) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : (states 274250759553534340359161530426225084163789310938929977224768171).all (closedRow 274250759553534340359161530426225084163789310938929977224768171) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : (states 822752278660603021077484591278675252491367932816789931674304513).all (closedRow 822752278660603021077484591278675252491367932816789931674304513) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) : (states r).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · exact s16
  · exact s17
  · exact s18
  · exact s19
  · exact s20
  · exact s21
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · exact s26
  · exact s27
  · exact s28
  · exact s29
  · exact s30
  · exact s31
  · exact s32
  · exact s33
  · exact s34
  · exact s35
  · exact s36
  · exact s37
  · exact s38
  · exact s39
  · exact s40
  · exact s41
  · exact s42
  · exact s43
  · exact s44
  · exact s45
  · exact s46
  · exact s47
  · exact s48
  · exact s49
  · exact s50
  · exact s51
  · exact s52
  · exact s53
  · exact s54
  · exact s55
  · exact s56
  · exact s57
  · exact s58
  · exact s59
  · exact s60
  · exact s61
  · exact s62
  · exact s63

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp (closed h.1) s h.2) d hd
  simpa [hl,hdiv,allowed] using H

private theorem initial : allowed total base := by unfold allowed; decide
set_option maxRecDepth 8192 in
private theorem final_bad : ¬ allowed 1 base := by unfold allowed; decide

private def unitRun (k : ℕ) (s : State) : Bool :=
  match k with
  | 0 => true
  | k+1 => live s && unitRun k (advance 1 s)

private theorem unitRun_sound (f : ℕ → State) (k : ℕ)
    (hl : ∀ i, live (f i) = true) (h : ∀ j < k, f (j+1) = advance 1 (f j)) :
    unitRun k (f 0) = true := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [unitRun, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i+1)) (fun i => hl _) (fun j hj => h (j+1) (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem unitRun_base : ∀ s : State, unitRun 19 s = true → s = base := by
  have explicit : ∀ a : ZMod 3, ∀ b : ZMod 5, ∀ c : ZMod 11, ∀ e : ZMod 19,
      unitRun 19 (a,b,c,e) = true → (a,b,c,e) = base := by decide
  rintro ⟨a,b,c,e⟩ h
  exact explicit a b c e h

private theorem quietBlock (pos : Fin primes.length → Fin 209) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 19 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 19)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 209 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 209 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 209 := ⟨19*t, by omega⟩
  let idx (j : ℕ) : Fin 209 := ⟨(19*t+j)%209, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 19) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 19*t+j := by
        change ((19*t+j)%209) = _
        omega
      rw [v] at hh
      omega
    simp [ne]
  rcases xs 3 (by decide) with ⟨a, ha, ea⟩
  rcases xs 5 (by decide) with ⟨b, hb, eb⟩
  rcases xs 11 (by decide) with ⟨c, hc, ec⟩
  rcases xs 19 (by decide) with ⟨e, he, ee⟩
  let X (i : ℕ) : State := (a (idx i), b (idx i), c (idx i), e (idx i))
  have hl (i : ℕ) : live (X i) = true := by simp [live,X,ha,hb,hc,he]
  have step (i : ℕ) : X (i+1) = advance (d (idx i)) (X i) := by
    have succ_idx : idx (i+1) = idx i + 1 := by
      apply Fin.ext
      change (19*t+(i+1))%209 = ((19*t+i)%209+1)%209
      omega
    simp only [X, advance, succ_idx, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩
    · rw [← ea]; ring_nf; rw [show (4 : ZMod 3) = 1 by decide, mul_one]
    · rw [← eb]; ring_nf; rw [show (6 : ZMod 5) = 1 by decide, mul_one]
    · rw [← ec]; ring_nf; rw [show (12 : ZMod 11) = 1 by decide, mul_one]
    · rw [← ee]; ring_nf; rw [show (20 : ZMod 19) = 1 by decide, mul_one]
  have seed : X 0 = base := unitRun_base _ (unitRun_sound X 19 hl (by
    intro j hj
    rw [step j,quiet j hj]))
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 209, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 209, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 209, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 209) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 209 := by omega
      have eq : rem k = d (idx k) * rem (k+1) := Finset.prod_eq_prod_Ico_succ_bot hk' _
      have dpos : 0 < d (idx k) := by
        by_contra! hz
        have hzero := Finset.prod_eq_zero (Finset.mem_univ (idx k)) (Nat.eq_zero_of_le_zero hz)
        rw [hprod] at hzero
        exact (by decide : total ≠ 0) hzero
      have hm : d (idx k) ∈ divisors := by rw [alloc]; exact mem_divisors pos (idx k)
      have hd : d (idx k) ∣ rem k := ⟨_,eq⟩
      have hl' : live (advance (d (idx k)) (X k)) = true := by rw [← step k]; exact hl _
      have h := next_mem (ih (by omega)) hm hd hl' 
      rwa [eq, Nat.mul_div_cancel_left _ dpos, ← step k] at h
  have last := trace 209 (by omega)
  have endx : X 209 = X 0 := by simp [X,idx]
  have endr : rem 209 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case209

namespace Case221

private abbrev primes : List ℕ := [3, 443, 2731, 43691, 4714692062809, 4507513575406446515845401458366741487526913]
private abbrev total : ℕ := 2^221+1
private abbrev State := ZMod 3 × ZMod 5 × ZMod 13 × ZMod 19
private def advance (d : ℕ) (s : State) : State :=
  ((d*s.1-1)*2, (d*s.2.1-1)*3, (d*s.2.2.1-1)*7, (d*s.2.2.2-1)*10)
private def live (s : State) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2 != 0
private abbrev base : State := (2,4,12,18)

private def divisors : List ℕ := [1, 3, 443, 1329, 2731, 8193, 43691, 131073, 1209833, 3629499, 19355113, 58065339, 119320121, 357960363, 52858813603, 158576440809, 4714692062809, 14144076188427, 2088608583824387, 6265825751473161, 12875824023531379, 38627472070594137, 205989610916188019, 617968832748564057, 5703990042424400897, 17111970127273202691, 91253397635871292417, 273760192907613877251, 562557627412109479889, 1687672882236328439667, 249213028943564499590827, 747639086830693498772481, 4507513575406446515845401458366741487526913, 13522540726219339547536204375100224462580739, 1996828513905055806519512846056466478974422459, 5990485541715167419558538538169399436923267377, 12310019574435005434773791382799571002435999403, 36930058723305016304321374148398713007307998209, 196937775623083054723801435117501302331538355883, 590813326869249164171404305352503906994615067649, 5453338671474707407604789582580209954079147735529, 16360016014424122222814368747740629862237443206587, 87243434601025793242644035757053076932871491656169, 261730303803077379727932107271159230798614474968507, 537837065226639822450701719305896056667431249916473, 1613511195679919467352105157917688170002293749749419, 238261819895401441345660861652511953103672043712997539, 714785459686204324036982584957535859311016131138992617, 21251538476972590294387686706283829355867902595873878617, 63754615430917770883163060118851488067603707787621635851, 9414431545298857500413745210883736404649480849972128227331, 28243294635896572501241235632651209213948442549916384681993, 58037951580612144093972772394861137970875241989331562503027, 174113854741836432281918317184583413912625725967994687509081, 928500967597409442552092419884246788387224532316325630655347, 2785502902792228327656277259652740365161673596948976891966041, 25710812550211179833629938170923484121097732201273882188840961, 77132437650633539500889814512770452363293196603821646566522883, 411325928645652383050576942008721327255540467816132254380318721, 1233977785936957149151730826026163981766621403448396763140956163, 2535736142508525187609764398703877979085510197755885297319752657, 7607208427525575562829293196111633937256530593267655891959257971, 1123331111131276658111125628625817944734881017605857186712650427051, 3369993333393829974333376885877453834204643052817571560137951281153]

private def states0 : List State := [
  (2,3,8,8), (2,1,11,11), (2,4,1,14), (2,3,10,4), (2,4,3,10), (2,1,2,3), (2,4,5,6),
  (1,4,10,11), (2,4,7,2), (1,4,1,3), (2,3,5,7), (2,1,8,10), (2,4,11,13), (2,1,10,6),
  (2,1,12,2), (2,4,2,5), (2,1,1,17), (2,1,3,13), (2,3,2,6), (2,4,8,12), (1,1,10,14),
  (2,3,4,2), (1,3,9,7), (2,4,10,8), (2,4,12,4), (2,3,8,13), (2,1,11,16), (2,4,3,15),
  (2,1,2,8), (1,3,4,10), (2,4,5,11), (1,4,10,16), (2,3,1,1), (2,1,4,4), (2,4,7,7),
  (1,4,1,8), (2,3,5,12), (2,1,8,15), (2,4,11,18), (2,1,10,11), (2,1,12,7), (2,4,2,10),
  (2,1,1,3), (2,1,3,18), (2,1,5,14), (2,4,8,17), (2,3,4,7), (2,1,7,10), (1,3,9,12),
  (2,4,10,13), (2,3,8,18), (2,1,11,2), (2,4,1,5), (2,3,10,14), (2,4,3,1), (2,3,12,10),
  (2,1,2,13), (1,3,4,15), (2,4,5,16), (1,4,10,2), (2,3,1,6), (2,4,7,12), (1,4,1,13),
  (2,3,5,17), (2,1,8,1), (2,4,11,4), (2,1,10,16), (2,1,12,12), (2,4,2,15), (2,1,1,8),
  (2,1,3,4), (2,3,2,16), (2,4,8,3), (1,1,10,5), (2,1,7,15), (1,3,9,17), (2,4,10,18),
  (2,4,12,14), (2,3,8,4), (2,1,11,7), (2,4,1,10), (2,4,3,6), (2,3,12,15), (2,1,2,18),
  (1,3,4,1), (2,4,5,2), (1,4,10,7), (2,1,4,14), (2,4,7,17), (2,1,8,6), (2,1,10,2),
  (2,1,12,17), (2,4,2,1), (2,1,1,13), (2,3,2,2), (2,1,5,5), (2,4,8,8), (1,1,10,10),
  (2,3,4,17), (1,3,9,3), (2,4,10,4), (2,1,11,12), (2,4,1,15), (2,3,10,5), (2,4,3,11),
  (1,3,4,6), (2,4,5,7), (1,4,10,12), (2,4,7,3), (1,4,1,4), (2,3,5,8), (2,1,8,11),
  (2,4,11,14), (2,1,10,7), (2,1,12,3), (2,4,2,6), (2,1,1,18), (2,3,2,7), (2,1,5,10),
  (2,4,8,13), (2,3,4,3), (2,1,7,6), (1,3,9,8), (2,4,12,5), (2,3,8,14), (2,1,11,17),
  (2,4,1,1), (2,3,10,10), (2,4,3,16), (2,3,12,6), (2,4,5,12), (1,4,10,17), (2,3,1,2),
  (2,1,4,5), (2,4,7,8), (2,3,5,13), (2,1,8,16), (2,1,10,12), (2,1,12,8), (2,4,2,11),
  (2,1,1,4), (2,3,2,12), (2,1,5,15), (2,4,8,18), (1,1,10,1), (2,3,4,8), (2,1,7,11),
  (1,3,9,13), (2,4,10,14), (2,4,12,10), (2,1,11,3), (2,4,1,6), (2,3,10,15), (2,4,3,2),
  (2,3,12,11), (2,1,2,14), (1,3,4,16), (2,4,5,17), (1,4,10,3), (2,3,1,7), (2,4,7,13),
  (1,4,1,14), (2,3,5,18), (2,1,8,2), (2,4,11,5), (2,1,10,17), (2,1,12,13), (2,4,2,16),
  (2,1,3,5), (2,3,2,17), (2,1,5,1), (2,4,8,4), (1,1,10,6), (2,3,4,13), (2,1,7,16),
  (1,3,9,18), (2,4,12,15), (2,3,8,5), (2,1,11,8), (2,3,10,1), (2,4,3,7), (2,3,12,16),
  (1,3,4,2), (2,4,5,3), (1,4,10,8), (2,3,1,12), (2,1,4,15), (2,4,7,18), (2,3,5,4),
  (2,1,8,7), (2,4,11,10), (2,1,10,3), (2,1,12,18), (2,4,2,2), (2,1,1,14), (2,1,3,10),
  (1,1,10,11), (1,3,9,4), (2,4,10,5), (2,4,12,1), (2,3,8,10), (2,1,11,13), (2,4,1,16),
  (2,3,10,6), (2,4,3,12), (2,3,12,2), (2,1,2,5), (1,3,4,7), (2,4,5,8), (1,4,10,13),
  (2,3,1,17), (2,1,4,1), (2,4,7,4), (1,4,1,5), (2,1,8,12), (2,4,11,15), (2,1,10,8),
  (2,1,12,4), (2,4,2,7), (2,1,3,15), (2,3,2,8), (2,1,5,11), (2,4,8,14), (1,1,10,16),
  (2,3,4,4), (2,1,7,7), (2,4,10,10), (2,4,12,6), (2,3,8,15), (2,1,11,18), (2,4,1,2),
  (2,3,10,11), (2,4,3,17), (2,3,12,7), (2,1,2,10), (1,3,4,12), (2,4,5,13), (1,4,10,18),
  (2,1,4,6), (1,4,1,10), (2,3,5,14), (2,1,8,17), (2,4,11,1), (2,1,10,13), (2,4,2,12),
  (2,1,1,5), (2,1,3,1), (2,3,2,13), (2,1,5,16), (1,1,10,2), (2,1,7,12), (1,3,9,14),
  (2,4,10,15), (2,4,12,11), (2,3,8,1), (2,1,11,4), (2,4,1,7), (2,3,10,16), (2,4,3,3),
  (2,3,12,12), (2,1,2,15), (1,3,4,17), (2,4,5,18), (1,4,10,4), (2,3,1,8), (2,1,4,11),
  (2,4,7,14), (2,1,8,3), (2,4,11,6), (2,1,10,18), (2,1,12,14), (2,4,2,17), (2,3,2,18),
  (2,1,5,2), (2,4,8,5), (1,1,10,7), (2,3,4,14), (2,1,7,17), (2,4,10,1), (2,4,12,16),
  (2,3,8,6), (2,4,1,12), (2,3,10,2), (2,4,3,8), (2,3,12,17), (1,3,4,3), (2,3,1,13),
  (2,1,4,16), (1,4,1,1), (2,3,5,5), (2,1,8,8), (2,4,11,11), (2,4,2,3), (2,1,1,15),
  (2,1,3,11), (2,3,2,4), (2,1,5,7), (2,4,8,10), (1,1,10,12), (2,1,7,3), (1,3,9,5),
  (2,4,10,6), (2,4,12,2), (2,3,8,11), (2,1,11,14), (2,4,1,17), (2,3,10,7), (2,4,3,13),
  (2,1,2,6), (1,3,4,8), (1,4,10,14), (2,3,1,18), (2,1,4,2), (2,4,7,5), (1,4,1,6),
  (2,3,5,10), (2,1,8,13), (2,4,11,16), (2,1,12,5), (2,4,2,8), (2,1,1,1), (2,1,5,12),
  (2,4,8,15), (1,1,10,17), (2,3,4,5), (2,1,7,8), (1,3,9,10), (2,4,10,11), (2,4,12,7),
  (2,3,8,16), (2,4,1,3), (2,3,10,12), (2,4,3,18), (2,3,12,8), (2,1,2,11), (1,3,4,13),
  (2,4,5,14), (2,3,1,4), (2,1,4,7), (2,4,7,10), (1,4,1,11), (2,1,8,18), (2,4,11,2),
  (2,1,10,14), (2,1,12,10), (2,4,2,13), (2,1,1,6), (2,1,3,2), (2,3,2,14), (2,1,5,17),
  (2,4,8,1), (1,1,10,3), (2,3,4,10), (2,1,7,13), (1,3,9,15), (2,4,10,16), (2,4,12,12),
  (2,3,8,2), (2,1,11,5), (2,4,1,8), (2,3,12,13), (2,1,2,16), (1,3,4,18), (1,4,10,5),
  (2,1,4,12), (2,4,7,15), (1,4,1,16), (2,3,5,1), (2,1,8,4), (2,4,11,7), (2,1,12,15),
  (2,4,2,18), (2,1,1,11), (2,1,3,7), (2,4,8,6), (1,1,10,8), (2,3,4,15), (2,1,7,18),
  (1,3,9,1), (2,4,10,2), (2,4,12,17), (2,3,8,7), (2,1,11,10), (2,4,1,13), (2,3,10,3),
  (2,3,12,18), (2,1,2,2), (1,3,4,4), (2,4,5,5), (1,4,10,10), (2,3,1,14), (2,1,4,17),
  (2,4,7,1), (1,4,1,2), (2,3,5,6), (2,4,11,12), (2,1,10,5), (2,1,12,1), (2,4,2,4),
  (2,1,1,16), (2,1,3,12), (2,1,5,8), (2,4,8,11), (1,1,10,13), (2,3,4,1), (1,3,9,6),
  (2,4,10,7), (2,4,12,3), (2,3,8,12), (2,1,11,15), (2,4,1,18), (2,3,10,8), (2,4,3,14),
  (2,3,12,4), (2,4,5,10), (2,1,4,3), (2,4,7,6), (1,4,1,7), (2,3,5,11), (2,1,8,14),
  (2,4,11,17), (2,1,10,10), (2,1,12,6), (2,1,1,2), (2,1,3,17), (2,3,2,10), (2,4,8,16),
  (1,1,10,18), (2,3,4,6), (2,4,10,12), (2,4,12,8), (2,3,8,17), (2,1,11,1), (2,3,10,13),
  (2,1,2,12), (1,3,4,14), (2,4,5,15), (1,4,10,1), (2,3,1,5), (2,1,4,8), (2,4,7,11),
  (1,4,1,12), (2,3,5,16), (2,4,11,3), (2,1,10,15), (2,1,12,11), (2,4,2,14), (2,1,1,7),
  (2,1,3,3), (2,3,2,15), (2,1,5,18), (2,4,8,2), (1,1,10,4), (2,3,4,11), (2,1,7,14),
  (1,3,9,16), (2,4,10,17), (2,4,12,13), (2,3,8,3), (2,1,11,6), (2,3,10,18), (2,4,3,5),
  (2,3,12,14), (2,1,2,17), (2,4,5,1), (1,4,10,6), (2,3,1,10), (2,1,4,13), (2,4,7,16),
  (1,4,1,17), (2,3,5,2), (2,1,8,5), (2,4,11,8), (2,1,10,1), (2,1,12,16), (2,1,1,12),
  (2,1,3,8), (2,3,2,1), (2,1,5,4), (2,4,8,7), (2,3,4,16), (1,3,9,2), (2,4,10,3)]

private def states2 : List State := [
  (1,3,4,5), (2,4,5,6), (2,1,4,18), (2,4,11,13), (1,4,9,6), (1,1,10,14), (2,4,10,8),
  (1,1,1,6), (2,4,3,15), (2,1,4,4), (2,4,7,7), (2,4,11,18), (2,4,2,10), (1,4,9,11),
  (2,4,8,17), (2,4,10,13), (1,1,1,11), (1,4,4,14), (2,4,3,1), (1,3,4,15), (2,4,5,16),
  (2,4,7,12), (1,3,1,14), (2,4,2,15), (1,4,9,16), (1,1,10,5), (2,4,10,18), (1,1,1,16),
  (2,4,1,10), (2,4,3,6), (2,4,5,2), (2,1,4,14), (2,4,7,17), (2,4,8,8), (1,1,1,2),
  (1,4,4,5), (1,3,4,6), (2,4,5,7), (2,4,7,3), (2,4,11,14), (1,3,1,5), (2,4,2,6),
  (1,4,9,7), (2,4,8,13), (1,1,10,15), (1,1,1,7), (1,4,4,10), (2,4,1,1), (2,4,3,16),
  (1,3,4,11), (2,4,5,12), (2,1,4,5), (2,4,7,8), (1,3,1,10), (2,4,2,11), (1,4,9,12),
  (2,4,8,18), (1,1,10,1), (2,4,10,14), (1,4,4,15), (2,4,1,6), (2,4,3,2), (1,3,4,16),
  (2,4,5,17), (2,1,4,10), (2,4,7,13), (2,4,11,5), (1,3,1,15), (2,4,2,16), (1,4,9,17),
  (2,4,8,4), (1,1,10,6), (1,1,1,17), (1,4,4,1), (2,4,3,7), (1,3,4,2), (2,1,4,15),
  (2,4,7,18), (2,4,11,10), (2,4,10,5), (1,1,1,3), (1,4,4,6), (1,3,4,7), (2,1,4,1),
  (2,4,11,15), (1,3,1,6), (2,4,2,7), (1,4,9,8), (1,1,10,16), (2,4,10,10), (1,1,1,8),
  (1,4,4,11), (2,4,3,17), (1,3,4,12), (2,4,5,13), (2,1,4,6), (2,4,11,1), (1,3,1,11),
  (2,4,2,12), (1,4,9,13), (1,1,10,2), (1,4,4,16), (2,4,1,7), (2,4,3,3), (1,3,4,17),
  (2,4,5,18), (2,4,7,14), (2,4,11,6), (1,3,1,16), (2,4,2,17), (1,4,9,18), (2,4,8,5),
  (1,1,10,7), (1,1,1,18), (2,4,1,12), (2,4,3,8), (1,3,4,3), (2,1,4,16), (1,3,1,2),
  (2,4,2,3), (1,4,9,4), (2,4,8,10), (1,1,10,12), (2,4,10,6), (1,1,1,4), (2,4,1,17),
  (2,4,3,13), (1,3,4,8), (2,1,4,2), (2,4,7,5), (2,4,11,16), (1,3,1,7), (2,4,2,8),
  (2,4,8,15), (1,1,10,17), (2,4,10,11), (2,4,1,3), (2,4,3,18), (1,3,4,13), (2,4,5,14),
  (2,4,11,2), (1,3,1,12), (1,4,9,14), (2,4,8,1), (1,1,10,3), (1,1,1,14), (1,4,4,17),
  (2,4,1,8), (2,1,4,12), (2,4,7,15), (1,3,1,17), (2,4,2,18), (2,4,8,6), (1,1,10,8),
  (2,4,10,2), (2,4,1,13), (2,4,7,1), (2,4,11,12), (1,3,1,3), (2,4,8,11), (2,4,10,7),
  (1,4,4,8), (2,4,1,18), (2,4,5,10), (2,1,4,3), (1,4,9,10), (1,1,10,18), (2,4,10,12),
  (1,3,4,14), (2,4,5,15), (2,4,11,3), (2,4,2,14), (1,4,9,15), (2,4,8,2), (1,1,10,4),
  (2,4,10,17), (1,4,4,18), (2,4,5,1), (2,1,4,13), (2,4,7,16), (2,4,11,8), (2,4,8,7),
  (2,4,10,3)]

private def states3 : List State := [
  (2,4,1,14), (2,3,3,11), (2,1,1,17), (2,1,7,5), (2,3,3,16), (2,1,1,3), (2,1,7,10),
  (2,4,1,5), (2,1,1,8), (2,1,7,15), (2,4,1,10), (2,3,3,7), (2,1,7,1), (2,4,1,15),
  (2,3,3,12), (2,1,1,18), (2,1,7,6), (2,3,3,17), (2,1,7,11), (2,1,7,16), (2,4,1,11),
  (2,1,1,14), (2,1,7,2), (2,4,1,16), (2,3,3,13), (2,4,1,2), (2,3,3,18), (2,1,1,5),
  (2,1,7,12), (2,4,1,7), (2,3,3,4), (2,1,7,17), (2,1,1,15), (2,1,7,3), (2,4,1,17),
  (2,3,3,14), (2,1,7,8), (2,1,1,6), (2,4,1,8), (2,1,1,11), (2,1,7,18), (2,4,1,13),
  (2,3,3,10), (2,1,1,16), (2,1,7,4), (2,4,1,18), (2,4,1,4), (2,3,3,1), (2,3,3,6),
  (2,1,1,12)]

private def states4 : List State := [
  (1,3,4,5), (2,4,5,6), (2,1,4,18), (2,1,8,10), (2,4,11,13), (2,1,12,2), (2,1,1,17),
  (2,4,10,8), (2,1,8,15), (2,4,11,18), (2,1,11,2), (2,1,10,16), (2,3,4,12), (2,4,10,18),
  (2,4,3,6), (2,4,7,17), (2,4,2,1), (2,1,1,13), (1,1,10,10), (2,1,11,12), (2,3,10,5),
  (2,4,5,7), (2,3,1,16), (2,1,8,11), (2,1,10,7), (1,1,10,15), (2,3,8,14), (2,1,10,12),
  (2,1,1,4), (2,4,8,18), (2,4,10,14), (2,1,11,3), (2,4,5,17), (2,4,7,13), (2,1,8,2),
  (2,4,2,16), (1,3,9,18), (2,4,3,7), (2,4,5,3), (2,4,7,18), (2,4,11,10), (2,1,10,3),
  (2,4,2,2), (2,4,1,16), (2,3,10,6), (2,1,8,12), (2,4,11,15), (2,1,10,8), (2,3,8,15),
  (1,4,1,10), (2,4,2,12), (2,4,10,15), (2,4,5,18), (2,3,8,6), (2,4,1,12), (2,4,3,8),
  (2,4,11,11), (2,4,2,3), (2,4,8,10), (1,3,9,5), (2,4,11,16), (2,4,2,8), (2,1,1,1),
  (2,1,3,16), (2,4,1,3), (2,4,3,18), (2,4,5,14), (2,4,7,10), (2,4,8,1), (1,3,4,18),
  (2,1,4,12), (2,4,7,15), (2,4,11,7), (2,4,2,18), (2,4,8,6), (2,4,10,2), (2,3,8,7),
  (2,4,1,13), (2,4,5,5), (1,4,10,10), (2,4,7,1), (1,3,9,6), (2,4,10,7), (2,4,1,18),
  (2,4,3,14), (2,1,8,14), (2,3,2,10), (2,3,4,6), (2,4,10,12), (2,3,8,17), (1,4,1,12),
  (2,4,11,3), (2,1,7,14), (1,3,9,16), (2,4,5,1), (2,1,8,5), (2,1,5,4)]

private def states6 : List State := [
  (1,3,11,3), (2,1,2,8), (2,3,5,12), (1,3,11,8), (2,1,2,13), (2,3,5,17), (2,1,2,18),
  (2,3,5,3), (1,3,11,18), (2,3,5,8), (1,3,11,4), (2,1,2,14), (2,3,5,18), (1,3,11,14),
  (2,3,5,4), (2,1,2,5), (1,3,11,5), (2,1,2,10), (2,3,5,14), (1,3,11,10), (2,1,2,15),
  (1,3,11,15), (2,1,2,1), (2,3,5,5), (1,3,11,1), (2,3,5,10), (1,3,11,6), (2,1,2,11),
  (2,3,5,15), (1,3,11,11), (2,1,2,16), (2,3,5,1), (1,3,11,16), (2,1,2,2), (2,3,5,6),
  (1,3,11,2), (2,1,2,7), (2,3,5,11), (1,3,11,7), (2,1,2,12), (2,3,5,16), (1,3,11,12),
  (2,1,2,17), (2,3,5,2), (1,3,11,17)]

private def states7 : List State := [
  (2,4,12,14), (2,4,12,5), (2,4,12,10), (2,4,12,15), (2,4,12,1), (2,4,12,6), (2,4,12,11),
  (2,4,12,16), (2,4,12,2), (2,4,12,7), (2,4,12,12), (2,4,12,17), (2,4,12,3), (2,4,12,8),
  (2,4,12,13), (2,4,12,18)]

private def states8 : List State := [
  (2,4,8,12), (2,4,2,1), (2,4,5,3), (2,4,10,15), (1,4,4,2), (2,1,4,7), (1,3,4,18),
  (2,4,11,7), (1,3,1,8), (1,4,9,1)]

private def states9 : List State := [
  (2,1,1,13), (2,3,3,8), (2,4,1,12)]

private def states10 : List State := [
  (1,4,11,2), (1,4,11,7), (2,1,5,14), (1,4,11,17), (1,4,11,3), (2,1,5,10), (1,4,11,8),
  (2,1,5,15), (1,4,11,13), (2,1,5,1), (1,4,11,18), (2,1,5,6), (1,4,11,4), (2,1,5,16),
  (2,1,5,2), (1,4,11,5), (2,1,5,12), (1,4,11,10), (2,1,5,17), (1,4,11,15), (2,1,5,8),
  (1,4,11,6), (2,1,5,13), (1,4,11,11), (2,1,5,18)]

private def states12 : List State := [
  (2,1,2,3), (2,3,5,7), (1,3,11,3), (1,3,11,8), (1,3,11,4), (1,3,11,10), (1,3,11,1),
  (2,3,5,1)]

private def states13 : List State := [
  (2,4,12,15), (2,4,12,1), (2,4,12,7), (2,4,12,3)]

private def states14 : List State := [
  (1,4,11,12), (2,1,5,3)]

private def states16 : List State := [
  (1,4,4,4), (2,3,8,8), (2,1,2,3), (2,4,5,6), (2,3,1,15), (1,1,9,4), (2,3,3,11),
  (2,3,5,7), (2,1,8,10), (1,3,10,12), (2,4,11,13), (2,1,10,6), (2,1,12,2), (2,3,11,14),
  (2,3,4,2), (2,4,10,8), (2,3,8,13), (2,4,3,15), (2,3,12,5), (2,1,2,8), (2,3,1,1),
  (2,4,7,7), (2,3,5,12), (2,1,8,15), (1,3,10,17), (2,4,11,18), (2,1,10,11), (2,1,12,7),
  (2,4,2,10), (2,1,1,3), (2,4,10,13), (1,4,4,14), (2,3,8,18), (2,4,3,1), (2,3,12,10),
  (2,1,2,13), (2,4,5,16), (2,3,1,6), (2,4,7,12), (1,1,9,14), (2,3,3,2), (2,3,5,17),
  (2,1,8,1), (1,3,10,3), (2,4,2,15), (2,3,11,5), (2,1,1,8), (2,3,4,12), (2,4,10,18),
  (2,3,8,4), (2,3,12,15), (2,1,2,18), (2,4,5,2), (2,3,1,11), (2,3,3,7), (2,3,5,3),
  (2,1,8,6), (1,3,10,8), (2,1,12,17), (2,4,2,1), (2,1,1,13), (2,1,5,5), (2,3,4,17),
  (2,4,10,4), (1,4,4,5), (2,4,1,15), (2,3,12,1), (2,4,5,7), (2,3,1,16), (2,4,7,3),
  (1,1,9,5), (2,3,3,12), (2,3,5,8), (2,1,8,11), (1,3,10,13), (2,4,11,14), (2,1,12,3),
  (2,4,2,6), (2,3,11,15), (2,1,5,10), (2,3,4,3), (1,4,4,10), (2,4,1,1), (2,4,3,16),
  (2,4,5,12), (2,3,1,2), (2,4,7,8), (1,1,9,10), (2,3,3,17), (2,3,5,13), (2,1,8,16),
  (1,3,10,18), (2,1,10,12), (2,1,12,8), (2,3,11,1), (2,1,5,15), (2,3,4,8), (1,4,4,15),
  (2,4,1,6), (2,3,12,11), (2,1,2,14), (2,3,1,7), (1,1,9,15), (2,3,3,3), (2,3,5,18),
  (2,1,8,2), (1,3,10,4), (2,4,11,5), (2,1,10,17), (2,1,12,13), (2,3,11,6), (2,1,5,1),
  (1,4,4,1), (2,4,3,7), (2,3,12,16), (2,4,5,3), (2,3,1,12), (2,4,7,18), (1,1,9,1),
  (2,3,3,8), (2,1,8,7), (2,1,12,18), (2,4,2,2), (2,3,11,11), (2,1,5,6), (2,3,4,18),
  (1,4,4,6), (2,3,8,10), (2,4,1,16), (2,4,3,12), (2,3,12,2), (2,1,2,5), (2,4,5,8),
  (2,3,1,17), (1,1,9,6), (2,3,3,13), (2,1,8,12), (2,4,11,15), (2,1,10,8), (2,4,2,7),
  (2,3,11,16), (2,1,5,11), (2,3,4,4), (2,4,10,10), (1,4,4,11), (2,4,1,2), (2,4,3,17),
  (2,3,12,7), (2,1,2,10), (2,4,5,13), (2,3,1,3), (1,1,9,11), (2,3,5,14), (2,1,8,17),
  (2,4,11,1), (2,1,10,13), (2,4,2,12), (2,3,11,2), (2,1,1,5), (2,1,5,16), (2,4,10,15),
  (1,4,4,16), (2,3,8,1), (2,4,1,7), (2,4,3,3), (2,1,2,15), (2,4,5,18), (2,3,1,8),
  (2,4,7,14), (1,1,9,16), (2,3,3,4), (2,1,8,3), (1,3,10,5), (2,4,11,6), (2,1,10,18),
  (2,1,12,14), (2,4,2,17), (2,3,11,7), (2,1,1,10), (2,1,5,2), (2,3,4,14), (1,4,4,2),
  (2,3,8,6), (2,3,12,17), (2,1,2,1), (1,1,9,2), (2,3,5,5), (2,1,8,8), (1,3,10,10),
  (2,4,11,11), (2,4,2,3), (2,3,11,12), (2,1,1,15), (2,1,5,7), (2,4,10,6), (1,4,4,7),
  (2,3,8,11), (2,4,1,17), (2,4,3,13), (2,3,12,3), (2,1,2,6), (2,3,1,18), (2,3,3,14),
  (2,3,5,10), (2,1,8,13), (1,3,10,15), (2,1,12,5), (2,3,11,17), (2,1,1,1), (2,1,5,12),
  (2,3,4,5), (2,4,10,11), (1,4,4,12), (2,3,8,16), (2,4,1,3), (2,4,3,18), (2,3,12,8),
  (2,3,1,4), (2,4,7,10), (2,3,5,15), (2,1,8,18), (1,3,10,1), (2,1,10,14), (2,1,12,10),
  (2,4,2,13), (2,3,11,3), (2,1,1,6), (2,1,5,17), (2,3,4,10), (2,4,10,16), (1,4,4,17),
  (2,3,8,2), (2,4,1,8), (2,3,12,13), (2,1,2,16), (2,4,7,15), (2,3,3,5), (2,3,5,1),
  (2,1,8,4), (1,3,10,6), (2,4,11,7), (2,4,2,18), (2,3,11,8), (2,1,1,11), (2,1,5,3),
  (2,3,4,15), (1,4,4,3), (2,4,1,13), (2,3,12,18), (2,1,2,2), (2,4,5,5), (2,3,1,14),
  (2,4,7,1), (1,1,9,3), (1,3,10,11), (2,4,11,12), (2,1,10,5), (2,1,12,1), (2,3,11,13),
  (2,1,1,16), (2,1,5,8), (2,3,4,1), (1,4,4,8), (2,3,8,12), (2,4,1,18), (2,4,3,14),
  (2,3,12,4), (2,1,2,7), (2,4,7,6), (2,3,3,15), (2,3,5,11), (2,1,8,14), (1,3,10,16),
  (2,4,11,17), (2,1,10,10), (2,1,12,6), (2,3,11,18), (2,1,1,2), (2,1,5,13), (2,3,4,6),
  (2,4,10,12), (1,4,4,13), (2,3,8,17), (2,4,5,15), (2,3,1,5), (1,1,9,13), (2,3,3,1),
  (1,3,10,2), (2,1,10,15), (2,1,12,11), (2,4,2,14), (2,3,11,4), (2,1,1,7), (2,1,5,18),
  (2,3,4,11), (2,4,10,17), (1,4,4,18), (2,3,8,3), (2,4,3,5), (2,3,12,14), (2,3,1,10),
  (2,4,7,16), (1,1,9,18), (2,3,3,6), (2,3,5,2), (2,1,8,5), (1,3,10,7), (2,4,11,8),
  (2,1,10,1), (2,1,12,16), (2,1,1,12), (2,3,4,16), (2,4,10,3)]

private def states18 : List State := [
  (2,4,1,14), (2,4,3,10), (1,4,10,11), (2,4,7,2), (2,4,2,5), (2,4,4,1), (2,4,8,12),
  (2,4,7,7), (1,1,4,12), (2,4,4,6), (2,4,10,13), (2,4,3,1), (2,4,5,16), (1,4,10,2),
  (2,4,2,15), (1,1,4,17), (2,4,8,3), (2,4,3,6), (1,4,10,7), (2,4,2,1), (1,1,4,3),
  (2,4,8,8), (2,4,1,15), (2,4,5,7), (1,4,10,12), (2,4,7,3), (2,4,11,14), (2,4,4,2),
  (2,4,8,13), (2,4,1,1), (2,4,5,12), (1,4,10,17), (2,4,7,8), (2,4,4,7), (2,4,10,14),
  (2,4,1,6), (2,4,5,17), (1,4,10,3), (2,4,7,13), (1,1,4,18), (2,4,4,12), (2,4,5,3),
  (1,4,10,8), (1,1,4,4), (2,4,4,17), (2,4,10,5), (2,4,3,12), (2,4,5,8), (2,4,11,15),
  (2,4,2,7), (2,4,4,3), (2,4,8,14), (2,4,10,10), (2,4,3,17), (2,4,11,1), (1,1,4,14),
  (2,4,4,8), (2,4,10,15), (2,4,3,3), (1,4,10,4), (2,4,11,6), (2,4,2,17), (2,4,4,13),
  (2,4,10,1), (2,4,1,12), (2,4,2,3), (1,1,4,5), (2,4,8,10), (2,4,10,6), (2,4,3,13),
  (1,4,10,14), (2,4,11,16), (2,4,2,8), (1,1,4,10), (2,4,4,4), (2,4,8,15), (2,4,11,2),
  (2,4,2,13), (2,4,8,1), (2,4,10,16), (2,4,1,8), (2,4,11,7), (1,1,4,1), (2,4,8,6),
  (1,4,10,10), (2,4,7,1), (2,4,11,12), (1,1,4,6), (2,4,8,11), (2,4,10,7), (2,4,5,10),
  (1,4,10,15), (2,4,7,6), (2,4,11,17), (2,4,4,5), (2,4,10,12), (2,4,5,15), (2,4,11,3),
  (2,4,2,14), (1,1,4,16), (2,4,4,10), (2,4,8,2), (2,4,5,1), (1,4,10,6), (2,4,7,16),
  (1,1,4,2), (2,4,4,15), (2,4,8,7), (2,4,10,3)]

private def states19 : List State := [
  (2,3,7,3), (2,1,3,13), (2,3,7,8), (2,1,3,18), (2,3,7,13), (2,3,7,18), (2,3,7,4),
  (2,3,7,14), (2,1,3,10), (2,3,7,5), (2,1,3,15), (2,1,3,1), (2,3,7,15), (2,1,3,6),
  (2,1,3,11), (2,1,3,16), (2,1,3,2), (2,3,7,16), (2,1,3,7), (2,3,7,2), (2,3,7,7),
  (2,1,3,17), (2,3,7,12), (2,1,3,3), (2,3,7,17), (2,1,3,8)]

private def states20 : List State := [
  (2,1,8,10), (2,3,4,2), (2,3,4,7), (2,1,2,13), (2,3,1,6), (2,1,8,1), (2,1,10,16),
  (2,4,3,6), (2,3,5,8), (2,1,8,11), (1,3,10,13), (2,1,1,18), (2,3,8,14), (2,4,10,14),
  (2,4,5,17), (2,4,7,13), (1,3,10,14), (2,1,5,11), (2,3,1,3), (2,3,3,18), (1,4,4,16),
  (2,1,8,3), (2,4,1,12), (1,1,9,7), (2,4,11,16), (2,4,2,8), (1,4,4,8), (2,3,11,4)]

private def states22 : List State := [
  (1,1,11,10), (1,1,11,1), (1,1,11,11), (1,1,11,16), (1,1,11,2), (1,1,11,12), (1,1,11,17),
  (1,1,11,3), (1,1,11,8), (1,1,11,13), (1,1,11,18), (1,1,11,4), (1,1,11,14)]

private def states24 : List State := [
  (1,1,4,7), (2,4,3,15), (1,4,10,16), (2,4,7,12), (2,4,2,6), (2,4,5,13), (2,4,1,7),
  (2,4,4,14), (2,4,8,16), (2,4,10,17), (2,4,11,8)]

private def states25 : List State := [
  (2,1,3,5), (2,3,7,11)]

private def states26 : List State := [
  (2,4,3,15), (2,4,7,7), (2,4,3,1), (2,4,5,16), (2,4,7,12), (2,4,2,15), (2,4,1,10),
  (2,4,2,1), (2,4,1,15), (2,4,5,7), (2,4,7,3), (2,4,2,6), (2,4,1,1), (2,4,5,12),
  (2,4,7,8), (2,4,2,11), (2,4,1,6), (2,4,3,2), (2,4,5,3), (2,4,7,18), (2,4,2,2),
  (2,4,1,16), (2,4,3,12), (2,4,5,8), (2,4,2,7), (2,4,1,2), (2,4,3,17), (2,4,5,13),
  (2,4,1,7), (2,4,3,3), (2,4,5,18), (2,4,2,17), (2,4,5,4), (2,4,2,3), (2,4,3,13),
  (2,4,7,5), (2,4,3,18), (2,4,7,10), (2,4,2,13), (2,4,1,8), (2,4,2,18), (2,4,1,13),
  (2,4,5,5), (2,4,7,1), (2,4,1,18), (2,4,3,14), (2,4,5,10), (2,4,7,6), (2,4,5,15),
  (2,4,2,14), (2,4,3,5), (2,4,5,1), (2,4,7,16)]

private def states28 : List State := [
  (1,1,11,5)]

private def states30 : List State := [
  (2,4,3,6), (2,4,5,17), (2,4,7,13), (2,4,1,12), (2,4,2,8)]

private def states32 : List State := [
  (1,3,4,5), (2,4,5,6), (2,1,4,18), (2,4,11,13), (1,4,9,6), (2,4,8,12), (1,1,10,14),
  (2,4,10,8), (1,1,1,6), (2,4,3,15), (2,1,4,4), (2,4,11,18), (1,4,9,11), (2,4,8,17),
  (1,1,1,11), (1,4,4,14), (2,4,3,1), (1,3,4,15), (2,4,7,12), (1,3,1,14), (1,4,9,16),
  (2,4,8,3), (2,4,10,18), (2,4,3,6), (2,1,4,14), (2,4,7,17), (2,4,2,1), (1,4,9,2),
  (1,1,10,10), (1,1,1,2), (1,4,4,5), (2,4,1,15), (1,3,4,6), (2,4,5,7), (2,4,7,3),
  (2,4,2,6), (1,4,9,7), (2,4,8,13), (1,1,10,15), (1,4,4,10), (1,3,4,11), (1,3,1,10),
  (2,4,8,18), (2,4,10,14), (1,1,1,12), (2,4,5,17), (2,1,4,10), (2,4,7,13), (1,3,1,15),
  (2,4,2,16), (1,4,9,17), (1,1,10,6), (1,1,1,17), (1,4,4,1), (2,4,3,7), (1,3,4,2),
  (2,4,5,3), (2,1,4,15), (2,4,7,18), (2,4,11,10), (1,3,1,1), (1,4,9,3), (1,1,10,11),
  (2,4,10,5), (1,1,1,3), (1,4,4,6), (2,4,3,12), (1,3,4,7), (2,4,5,8), (2,4,11,15),
  (2,4,2,7), (1,4,9,8), (2,4,8,14), (1,1,1,8), (1,4,4,11), (2,4,3,17), (2,4,5,13),
  (2,1,4,6), (2,4,11,1), (1,3,1,11), (2,4,2,12), (1,4,9,13), (1,1,10,2), (2,4,10,15),
  (2,4,1,7), (1,3,4,17), (2,4,5,18), (2,1,4,11), (1,3,1,16), (1,4,9,18), (2,4,8,5),
  (1,1,10,7), (2,4,10,1), (1,4,4,2), (2,4,1,12), (2,4,3,8), (1,3,4,3), (2,1,4,16),
  (1,3,1,2), (2,4,2,3), (2,4,8,10), (1,1,10,12), (2,4,10,6), (1,1,1,4), (1,4,4,7),
  (1,3,4,8), (2,1,4,2), (2,4,11,16), (2,4,2,8), (2,4,8,15), (1,1,10,17), (1,4,4,12),
  (2,4,1,3), (2,4,3,18), (1,3,4,13), (2,4,5,14), (2,1,4,7), (2,4,11,2), (1,3,1,12),
  (2,4,2,13), (1,4,9,14), (2,4,8,1), (1,1,10,3), (2,4,10,16), (1,1,1,14), (1,4,4,17),
  (2,4,1,8), (1,3,4,18), (2,1,4,12), (2,4,7,15), (2,4,11,7), (1,3,1,17), (2,4,2,18),
  (2,4,8,6), (1,1,10,8), (2,4,10,2), (1,4,4,3), (2,4,1,13), (1,3,4,4), (2,4,7,1),
  (2,4,11,12), (1,3,1,3), (1,4,9,5), (2,4,8,11), (2,4,10,7), (1,1,1,5), (1,4,4,8),
  (2,4,1,18), (2,4,5,10), (2,4,7,6), (2,4,11,17), (1,3,1,8), (1,4,9,10), (2,4,8,16),
  (2,4,10,12), (1,1,1,10), (2,4,5,15), (2,1,4,8), (2,4,11,3), (2,4,2,14), (1,1,10,4),
  (2,4,10,17), (1,4,4,18), (2,4,5,1), (2,1,4,13), (2,4,7,16), (2,4,11,8), (1,3,1,18),
  (1,4,9,1), (2,4,8,7), (2,4,10,3)]

private def states33 : List State := [
  (2,4,1,14), (2,1,1,17), (2,1,7,5), (2,3,3,16), (2,1,1,3), (2,3,3,2), (2,1,1,8),
  (2,1,7,15), (2,3,3,7), (2,1,1,13), (2,4,1,15), (2,3,3,12), (2,1,1,18), (2,4,1,1),
  (2,3,3,17), (2,4,1,6), (2,1,7,16), (2,4,1,11), (2,3,3,8), (2,1,1,14), (2,1,7,2),
  (2,4,1,16), (2,1,7,7), (2,4,1,2), (2,1,7,12), (2,4,1,7), (2,1,1,10), (2,1,7,17),
  (2,4,1,12), (2,1,1,15), (2,1,7,3), (2,3,3,14), (2,1,7,8), (2,1,7,13), (2,4,1,8),
  (2,3,3,5), (2,1,7,18), (2,4,1,13), (2,3,3,10), (2,1,1,16), (2,1,7,4), (2,4,1,18),
  (2,3,3,15), (2,1,1,2), (2,4,1,4), (2,3,3,1), (2,1,1,7), (2,1,7,14), (2,3,3,6),
  (2,1,1,12)]

private def states34 : List State := [
  (2,3,8,8), (2,4,5,6), (1,1,9,4), (2,4,11,13), (2,1,10,6), (2,4,10,8), (2,3,8,13),
  (2,4,3,15), (2,4,11,18), (2,3,8,18), (2,4,3,1), (2,4,7,12), (1,1,9,14), (2,1,10,16),
  (2,4,10,18), (2,4,1,10), (2,4,3,6), (2,4,7,17), (2,1,10,2), (2,4,2,1), (2,4,5,7),
  (2,4,7,3), (2,1,10,7), (2,4,2,6), (2,3,8,14), (2,4,10,14), (2,4,1,6), (2,4,3,2),
  (2,4,5,17), (2,4,7,13), (1,1,9,15), (2,4,2,16), (2,3,8,5), (2,4,3,7), (2,4,5,3),
  (2,4,7,18), (1,1,9,1), (2,4,11,10), (2,1,10,3), (2,4,10,5), (1,1,9,6), (2,4,11,15),
  (2,1,10,8), (2,4,2,7), (2,3,8,15), (2,4,3,17), (2,4,5,13), (1,1,9,11), (2,1,10,13),
  (2,4,2,12), (2,4,10,15), (2,3,8,1), (2,4,1,7), (2,4,5,18), (1,1,9,16), (2,1,10,18),
  (2,4,10,1), (2,4,1,12), (2,4,3,8), (1,1,9,2), (2,4,2,3), (2,4,10,6), (2,4,1,17),
  (2,4,3,13), (2,4,7,5), (1,1,9,7), (2,4,11,16), (2,4,2,8), (2,4,1,3), (2,4,3,18),
  (2,4,5,14), (1,1,9,12), (2,4,11,2), (2,3,8,2), (2,4,1,8), (2,4,7,15), (2,4,11,7),
  (2,4,2,18), (2,4,10,2), (2,3,8,7), (2,4,1,13), (2,4,7,1), (1,1,9,3), (2,4,11,12),
  (2,4,10,7), (2,3,8,12), (2,4,1,18), (2,4,5,10), (1,1,9,8), (2,1,10,10), (2,4,10,12),
  (2,3,8,17), (2,4,5,15), (1,1,9,13), (2,4,11,3), (2,1,10,15), (2,4,2,14), (2,4,10,17),
  (2,3,8,3), (2,4,5,1), (2,4,7,16), (1,1,9,18), (2,4,11,8), (2,1,10,1)]

private def states36 : List State := [
  (1,1,1,16), (1,3,1,5), (1,4,4,15), (2,1,4,1), (1,1,10,16), (1,3,4,12), (1,4,9,15)]

private def states37 : List State := [
  (2,4,1,10), (2,1,7,11), (2,3,3,4), (2,1,1,11)]

private def states38 : List State := [
  (1,4,11,7), (2,1,5,14), (1,4,11,12), (1,4,11,17), (2,1,5,5), (1,4,11,3), (2,1,5,10),
  (1,4,11,8), (2,1,5,15), (1,4,11,13), (2,1,5,6), (1,4,11,4), (2,1,5,11), (2,1,5,16),
  (1,4,11,14), (2,1,5,2), (2,1,5,7), (1,4,11,5), (2,1,5,3), (1,4,11,1), (1,4,11,6),
  (2,1,5,13), (1,4,11,11), (2,1,5,18), (1,4,11,16)]

private def states40 : List State := [
  (2,4,1,15), (1,1,9,10), (2,1,10,17), (2,4,3,12), (2,4,5,8), (2,3,8,16), (2,4,2,13),
  (2,4,10,16), (2,4,7,6), (2,4,11,17)]

private def states42 : List State := [
  (1,1,11,5), (1,1,11,15), (1,1,11,16), (1,1,11,2), (1,1,11,7), (1,1,11,12), (1,1,11,17),
  (1,1,11,3), (1,1,11,8), (1,1,11,13), (1,1,11,18), (1,1,11,4), (1,1,11,14)]

private def states44 : List State := [
  (1,4,11,2), (2,1,5,4)]

private def states46 : List State := [
  (1,1,11,11)]

private def states48 : List State := [
  (2,4,5,6), (1,4,10,11), (2,4,11,13), (1,1,4,7), (2,4,4,1), (2,4,8,12), (2,4,10,8),
  (2,4,3,15), (1,4,10,16), (1,1,4,12), (2,4,4,6), (2,4,8,17), (2,4,3,1), (2,4,5,16),
  (1,4,10,2), (2,4,7,12), (1,1,4,17), (2,4,4,11), (2,4,8,3), (2,4,1,10), (2,4,3,6),
  (1,4,10,7), (2,4,7,17), (2,4,2,1), (1,1,4,3), (2,4,4,16), (2,4,5,7), (1,4,10,12),
  (2,4,7,3), (2,4,11,14), (2,4,2,6), (1,1,4,8), (2,4,4,2), (2,4,8,13), (1,4,10,17),
  (2,4,7,8), (2,4,10,14), (2,4,1,6), (2,4,3,2), (2,4,5,17), (2,4,7,13), (2,4,2,16),
  (2,4,4,12), (2,4,3,7), (2,4,5,3), (1,4,10,8), (2,4,11,10), (1,1,4,4), (2,4,10,5),
  (2,4,11,15), (2,4,2,7), (2,4,4,3), (2,4,10,10), (2,4,3,17), (2,4,5,13), (1,4,10,18),
  (2,4,11,1), (2,4,2,12), (1,1,4,14), (2,4,4,8), (2,4,10,15), (2,4,1,7), (1,4,10,4),
  (2,4,2,17), (2,4,4,13), (2,4,8,5), (2,4,10,1), (2,4,1,12), (2,4,3,8), (2,4,2,3),
  (1,1,4,5), (2,4,8,10), (2,4,10,6), (2,4,1,17), (2,4,3,13), (2,4,7,5), (2,4,11,16),
  (2,4,2,8), (2,4,4,4), (2,4,8,15), (2,4,1,3), (2,4,5,14), (2,4,11,2), (2,4,8,1),
  (2,4,1,8), (1,4,10,5), (2,4,7,15), (2,4,11,7), (1,1,4,1), (2,4,4,14), (2,4,8,6),
  (2,4,10,2), (2,4,1,13), (1,4,10,10), (2,4,7,1), (2,4,11,12), (1,1,4,6), (2,4,8,11),
  (2,4,10,7), (2,4,5,10), (1,4,10,15), (1,1,4,11), (2,4,4,5), (2,4,8,16), (2,4,10,12),
  (2,4,5,15), (1,4,10,1), (2,4,11,3), (2,4,2,14), (1,1,4,16), (2,4,8,2), (2,4,10,17),
  (2,4,5,1), (2,4,7,16), (2,4,11,8), (2,4,4,15), (2,4,8,7), (2,4,10,3)]

private def states49 : List State := [
  (2,3,7,3), (2,1,3,13), (2,3,7,8), (2,1,3,18), (2,3,7,18), (2,3,7,4), (2,1,3,14),
  (2,3,7,14), (2,1,3,5), (2,1,3,10), (2,3,7,5), (2,1,3,15), (2,3,7,10), (2,1,3,1),
  (2,3,7,1), (2,1,3,11), (2,3,7,6), (2,1,3,16), (2,3,7,11), (2,1,3,2), (2,3,7,2),
  (2,1,3,12), (2,3,7,7), (2,3,7,12), (2,1,3,3)]

private def states50 : List State := [
  (2,1,8,10), (1,3,9,7), (2,1,8,15), (2,1,8,1), (1,3,9,17), (2,1,8,6), (2,1,8,11),
  (1,3,9,8), (2,1,8,2), (1,3,9,18), (2,1,8,7), (1,3,9,4), (2,1,8,12), (1,3,9,14),
  (2,1,8,3), (1,3,9,5), (1,3,9,10), (1,3,9,15), (2,1,8,4), (1,3,9,1), (1,3,9,6),
  (2,1,8,14), (1,3,9,16), (2,1,8,5), (1,3,9,2)]

private def states52 : List State := [
  (2,4,1,15), (2,4,3,12), (2,4,5,8), (2,4,8,14), (2,4,2,13), (2,4,10,16), (2,4,7,6),
  (2,4,11,17), (2,4,4,10), (1,4,10,6), (1,1,4,2)]

private def states53 : List State := [
  (2,3,7,17), (2,1,3,8)]

private def states54 : List State := [
  (2,4,1,14), (2,4,3,10), (2,4,5,6), (2,4,7,2), (2,4,2,5), (2,4,3,15), (2,4,5,11),
  (2,4,7,7), (2,4,2,10), (2,4,3,1), (2,4,7,12), (2,4,2,15), (2,4,1,10), (2,4,5,2),
  (2,4,7,17), (2,4,1,15), (2,4,5,7), (2,4,7,3), (2,4,2,6), (2,4,1,1), (2,4,3,16),
  (2,4,5,12), (2,4,2,11), (2,4,3,2), (2,4,2,16), (2,4,3,7), (2,4,7,18), (2,4,2,2),
  (2,4,1,16), (2,4,3,12), (2,4,5,8), (2,4,2,7), (2,4,3,17), (2,4,5,13), (2,4,2,12),
  (2,4,1,7), (2,4,3,3), (2,4,5,18), (2,4,7,14), (2,4,3,8), (2,4,5,4), (2,4,2,3),
  (2,4,1,17), (2,4,7,5), (2,4,1,3), (2,4,3,18), (2,4,5,14), (2,4,7,10), (2,4,2,13),
  (2,4,1,8), (2,4,7,15), (2,4,2,18), (2,4,1,13), (2,4,5,5), (2,4,7,1), (2,4,1,18),
  (2,4,3,14), (2,4,7,6), (2,4,5,15), (2,4,5,1), (2,4,7,16)]

private def states56 : List State := [
  (1,3,9,13), (2,1,8,18)]

private def states58 : List State := [
  (1,3,11,3), (1,3,11,8), (1,3,11,18), (1,3,11,4), (1,3,11,14), (1,3,11,5), (1,3,11,10),
  (1,3,11,1), (1,3,11,6), (1,3,11,11), (1,3,11,2), (1,3,11,7), (1,3,11,12)]

private def states59 : List State := [
  (2,4,12,14), (2,4,12,10), (2,4,12,15), (2,4,12,1), (2,4,12,6), (2,4,12,16), (2,4,12,2),
  (2,4,12,7), (2,4,12,12), (2,4,12,17), (2,4,12,3), (2,4,12,8), (2,4,12,13)]

private def states60 : List State := [
  (2,4,2,1), (2,4,5,3)]

private def states62 : List State := [
  (1,3,11,17)]

private def states63 : List State := [
  (2,4,12,18)]

private def states (r : ℕ) : List State :=
  if r < 4507513575406446515845401458366741487526913 then
    if r < 4714692062809 then
      if r < 1209833 then
        if r < 2731 then
          if r < 443 then
            if r < 3 then
              states0
            else
              []
          else
            if r < 1329 then
              states2
            else
              states3
        else
          if r < 43691 then
            if r < 8193 then
              states4
            else
              []
          else
            if r < 131073 then
              states6
            else
              states7
      else
        if r < 119320121 then
          if r < 19355113 then
            if r < 3629499 then
              states8
            else
              states9
          else
            if r < 58065339 then
              states10
            else
              []
        else
          if r < 52858813603 then
            if r < 357960363 then
              states12
            else
              states13
          else
            if r < 158576440809 then
              states14
            else
              []
    else
      if r < 5703990042424400897 then
        if r < 12875824023531379 then
          if r < 2088608583824387 then
            if r < 14144076188427 then
              states16
            else
              []
          else
            if r < 6265825751473161 then
              states18
            else
              states19
        else
          if r < 205989610916188019 then
            if r < 38627472070594137 then
              states20
            else
              []
          else
            if r < 617968832748564057 then
              states22
            else
              []
      else
        if r < 562557627412109479889 then
          if r < 91253397635871292417 then
            if r < 17111970127273202691 then
              states24
            else
              states25
          else
            if r < 273760192907613877251 then
              states26
            else
              []
        else
          if r < 249213028943564499590827 then
            if r < 1687672882236328439667 then
              states28
            else
              []
          else
            if r < 747639086830693498772481 then
              states30
            else
              []
  else
    if r < 21251538476972590294387686706283829355867902595873878617 then
      if r < 5453338671474707407604789582580209954079147735529 then
        if r < 12310019574435005434773791382799571002435999403 then
          if r < 1996828513905055806519512846056466478974422459 then
            if r < 13522540726219339547536204375100224462580739 then
              states32
            else
              states33
          else
            if r < 5990485541715167419558538538169399436923267377 then
              states34
            else
              []
        else
          if r < 196937775623083054723801435117501302331538355883 then
            if r < 36930058723305016304321374148398713007307998209 then
              states36
            else
              states37
          else
            if r < 590813326869249164171404305352503906994615067649 then
              states38
            else
              []
      else
        if r < 537837065226639822450701719305896056667431249916473 then
          if r < 87243434601025793242644035757053076932871491656169 then
            if r < 16360016014424122222814368747740629862237443206587 then
              states40
            else
              []
          else
            if r < 261730303803077379727932107271159230798614474968507 then
              states42
            else
              []
        else
          if r < 238261819895401441345660861652511953103672043712997539 then
            if r < 1613511195679919467352105157917688170002293749749419 then
              states44
            else
              []
          else
            if r < 714785459686204324036982584957535859311016131138992617 then
              states46
            else
              []
    else
      if r < 25710812550211179833629938170923484121097732201273882188840961 then
        if r < 58037951580612144093972772394861137970875241989331562503027 then
          if r < 9414431545298857500413745210883736404649480849972128227331 then
            if r < 63754615430917770883163060118851488067603707787621635851 then
              states48
            else
              states49
          else
            if r < 28243294635896572501241235632651209213948442549916384681993 then
              states50
            else
              []
        else
          if r < 928500967597409442552092419884246788387224532316325630655347 then
            if r < 174113854741836432281918317184583413912625725967994687509081 then
              states52
            else
              states53
          else
            if r < 2785502902792228327656277259652740365161673596948976891966041 then
              states54
            else
              []
      else
        if r < 2535736142508525187609764398703877979085510197755885297319752657 then
          if r < 411325928645652383050576942008721327255540467816132254380318721 then
            if r < 77132437650633539500889814512770452363293196603821646566522883 then
              states56
            else
              []
          else
            if r < 1233977785936957149151730826026163981766621403448396763140956163 then
              states58
            else
              states59
        else
          if r < 1123331111131276658111125628625817944734881017605857186712650427051 then
            if r < 7607208427525575562829293196111633937256530593267655891959257971 then
              states60
            else
              []
          else
            if r < 3369993333393829974333376885877453834204643052817571560137951281153 then
              states62
            else
              states63
private theorem mem_divisors {ι : Type*} [DecidableEq ι] (pos : Fin primes.length → ι) (i : ι) :
    tokenMultiplier primes pos i ∈ divisors := by
  let flags : Fin 6 → Bool := fun j => decide (pos j = i)
  have enumerated : ∀ b : Fin 6 → Bool,
      (∏ j : Fin 6, if b j then primes[j] else 1) ∈ divisors := by decide
  simpa [tokenMultiplier, flags] using enumerated flags


private def allowed (r : ℕ) (s : State) : Prop := r ∈ divisors ∧ s ∈ states r

private def closedRow (r : ℕ) (s : State) : Bool :=
  divisors.all fun d =>
    !(decide (d ∣ r) && live (advance d s)) ||
      (divisors.contains (r / d) && (states (r / d)).contains (advance d s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s0 : (states 1).all (closedRow 1) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s1 : (states 3).all (closedRow 3) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s2 : (states 443).all (closedRow 443) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s3 : (states 1329).all (closedRow 1329) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s4 : (states 2731).all (closedRow 2731) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s5 : (states 8193).all (closedRow 8193) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s6 : (states 43691).all (closedRow 43691) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s7 : (states 131073).all (closedRow 131073) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s8 : (states 1209833).all (closedRow 1209833) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s9 : (states 3629499).all (closedRow 3629499) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s10 : (states 19355113).all (closedRow 19355113) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s11 : (states 58065339).all (closedRow 58065339) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s12 : (states 119320121).all (closedRow 119320121) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s13 : (states 357960363).all (closedRow 357960363) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s14 : (states 52858813603).all (closedRow 52858813603) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s15 : (states 158576440809).all (closedRow 158576440809) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s16 : (states 4714692062809).all (closedRow 4714692062809) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s17 : (states 14144076188427).all (closedRow 14144076188427) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s18 : (states 2088608583824387).all (closedRow 2088608583824387) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s19 : (states 6265825751473161).all (closedRow 6265825751473161) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s20 : (states 12875824023531379).all (closedRow 12875824023531379) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s21 : (states 38627472070594137).all (closedRow 38627472070594137) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s22 : (states 205989610916188019).all (closedRow 205989610916188019) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s23 : (states 617968832748564057).all (closedRow 617968832748564057) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s24 : (states 5703990042424400897).all (closedRow 5703990042424400897) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s25 : (states 17111970127273202691).all (closedRow 17111970127273202691) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s26 : (states 91253397635871292417).all (closedRow 91253397635871292417) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s27 : (states 273760192907613877251).all (closedRow 273760192907613877251) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s28 : (states 562557627412109479889).all (closedRow 562557627412109479889) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s29 : (states 1687672882236328439667).all (closedRow 1687672882236328439667) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s30 : (states 249213028943564499590827).all (closedRow 249213028943564499590827) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s31 : (states 747639086830693498772481).all (closedRow 747639086830693498772481) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s32 : (states 4507513575406446515845401458366741487526913).all (closedRow 4507513575406446515845401458366741487526913) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s33 : (states 13522540726219339547536204375100224462580739).all (closedRow 13522540726219339547536204375100224462580739) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s34 : (states 1996828513905055806519512846056466478974422459).all (closedRow 1996828513905055806519512846056466478974422459) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s35 : (states 5990485541715167419558538538169399436923267377).all (closedRow 5990485541715167419558538538169399436923267377) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s36 : (states 12310019574435005434773791382799571002435999403).all (closedRow 12310019574435005434773791382799571002435999403) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s37 : (states 36930058723305016304321374148398713007307998209).all (closedRow 36930058723305016304321374148398713007307998209) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s38 : (states 196937775623083054723801435117501302331538355883).all (closedRow 196937775623083054723801435117501302331538355883) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s39 : (states 590813326869249164171404305352503906994615067649).all (closedRow 590813326869249164171404305352503906994615067649) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s40 : (states 5453338671474707407604789582580209954079147735529).all (closedRow 5453338671474707407604789582580209954079147735529) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s41 : (states 16360016014424122222814368747740629862237443206587).all (closedRow 16360016014424122222814368747740629862237443206587) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s42 : (states 87243434601025793242644035757053076932871491656169).all (closedRow 87243434601025793242644035757053076932871491656169) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s43 : (states 261730303803077379727932107271159230798614474968507).all (closedRow 261730303803077379727932107271159230798614474968507) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s44 : (states 537837065226639822450701719305896056667431249916473).all (closedRow 537837065226639822450701719305896056667431249916473) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s45 : (states 1613511195679919467352105157917688170002293749749419).all (closedRow 1613511195679919467352105157917688170002293749749419) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s46 : (states 238261819895401441345660861652511953103672043712997539).all (closedRow 238261819895401441345660861652511953103672043712997539) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s47 : (states 714785459686204324036982584957535859311016131138992617).all (closedRow 714785459686204324036982584957535859311016131138992617) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s48 : (states 21251538476972590294387686706283829355867902595873878617).all (closedRow 21251538476972590294387686706283829355867902595873878617) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s49 : (states 63754615430917770883163060118851488067603707787621635851).all (closedRow 63754615430917770883163060118851488067603707787621635851) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s50 : (states 9414431545298857500413745210883736404649480849972128227331).all (closedRow 9414431545298857500413745210883736404649480849972128227331) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s51 : (states 28243294635896572501241235632651209213948442549916384681993).all (closedRow 28243294635896572501241235632651209213948442549916384681993) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s52 : (states 58037951580612144093972772394861137970875241989331562503027).all (closedRow 58037951580612144093972772394861137970875241989331562503027) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s53 : (states 174113854741836432281918317184583413912625725967994687509081).all (closedRow 174113854741836432281918317184583413912625725967994687509081) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s54 : (states 928500967597409442552092419884246788387224532316325630655347).all (closedRow 928500967597409442552092419884246788387224532316325630655347) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s55 : (states 2785502902792228327656277259652740365161673596948976891966041).all (closedRow 2785502902792228327656277259652740365161673596948976891966041) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s56 : (states 25710812550211179833629938170923484121097732201273882188840961).all (closedRow 25710812550211179833629938170923484121097732201273882188840961) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s57 : (states 77132437650633539500889814512770452363293196603821646566522883).all (closedRow 77132437650633539500889814512770452363293196603821646566522883) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s58 : (states 411325928645652383050576942008721327255540467816132254380318721).all (closedRow 411325928645652383050576942008721327255540467816132254380318721) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s59 : (states 1233977785936957149151730826026163981766621403448396763140956163).all (closedRow 1233977785936957149151730826026163981766621403448396763140956163) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s60 : (states 2535736142508525187609764398703877979085510197755885297319752657).all (closedRow 2535736142508525187609764398703877979085510197755885297319752657) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s61 : (states 7607208427525575562829293196111633937256530593267655891959257971).all (closedRow 7607208427525575562829293196111633937256530593267655891959257971) = true := by rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s62 : (states 1123331111131276658111125628625817944734881017605857186712650427051).all (closedRow 1123331111131276658111125628625817944734881017605857186712650427051) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem s63 : (states 3369993333393829974333376885877453834204643052817571560137951281153).all (closedRow 3369993333393829974333376885877453834204643052817571560137951281153) = true := by decide +kernel

private theorem closed {r : ℕ} (hr : r ∈ divisors) : (states r).all (closedRow r) = true := by
  simp only [divisors, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · exact s16
  · exact s17
  · exact s18
  · exact s19
  · exact s20
  · exact s21
  · exact s22
  · exact s23
  · exact s24
  · exact s25
  · exact s26
  · exact s27
  · exact s28
  · exact s29
  · exact s30
  · exact s31
  · exact s32
  · exact s33
  · exact s34
  · exact s35
  · exact s36
  · exact s37
  · exact s38
  · exact s39
  · exact s40
  · exact s41
  · exact s42
  · exact s43
  · exact s44
  · exact s45
  · exact s46
  · exact s47
  · exact s48
  · exact s49
  · exact s50
  · exact s51
  · exact s52
  · exact s53
  · exact s54
  · exact s55
  · exact s56
  · exact s57
  · exact s58
  · exact s59
  · exact s60
  · exact s61
  · exact s62
  · exact s63

private theorem next_mem {r d : ℕ} {s : State} (h : allowed r s)
    (hd : d ∈ divisors) (hdiv : d ∣ r) (hl : live (advance d s) = true) :
    allowed (r / d) (advance d s) := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp (closed h.1) s h.2) d hd
  simpa [hl,hdiv,allowed] using H

private theorem initial : allowed total base := by unfold allowed; decide
set_option maxRecDepth 8192 in
private theorem final_bad : ¬ allowed 1 base := by unfold allowed; decide

private def unitRun (k : ℕ) (s : State) : Bool :=
  match k with
  | 0 => true
  | k+1 => live s && unitRun k (advance 1 s)

private theorem unitRun_sound (f : ℕ → State) (k : ℕ)
    (hl : ∀ i, live (f i) = true) (h : ∀ j < k, f (j+1) = advance 1 (f j)) :
    unitRun k (f 0) = true := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [unitRun, hl, Bool.true_and]
    rw [← h 0 (by omega)]
    exact ih (fun i => f (i+1)) (fun i => hl _) (fun j hj => h (j+1) (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem unitRun_base : ∀ s : State, unitRun 19 s = true → s = base := by
  have explicit : ∀ a : ZMod 3, ∀ b : ZMod 5, ∀ c : ZMod 13, ∀ e : ZMod 19,
      unitRun 19 (a,b,c,e) = true → (a,b,c,e) = base := by decide
  rintro ⟨a,b,c,e⟩ h
  exact explicit a b c e h

private theorem quietBlock (pos : Fin primes.length → Fin 221) :
    ∃ t : ℕ, t < 7 ∧ ∀ j : Fin primes.length, (pos j).val / 19 ≠ t := by
  let used := Finset.univ.image (fun i : Fin primes.length => (pos i).val / 19)
  have size : used.card ≤ 6 := (Finset.card_image_le.trans (by decide))
  by_contra! h
  have sub : Finset.range 7 ⊆ used := by
    intro t ht
    obtain ⟨j,hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have := Finset.card_le_card sub
  simp at this
  omega

theorem obstruction (primes_prime : ∀ p ∈ primes, Nat.Prime p) (d : Fin 221 → ℕ) (hprod : (∏ i, d i) = total)
    (xs : ∀ q ∈ ({3,5,11,13,19} : Finset ℕ), ∃ x : Fin 221 → ZMod q,
      (∀ i, x i ≠ 0) ∧ (∀ i, 2 * x (i+1) + 1 = (d i : ZMod q) * x i)) : False := by
  obtain ⟨pos, alloc⟩ := allocate_prime_tokens primes primes_prime d (hprod.trans (by decide))
  obtain ⟨t, ht, hquiet⟩ := quietBlock pos
  let s : Fin 221 := ⟨19*t, by omega⟩
  let idx (j : ℕ) : Fin 221 := ⟨(19*t+j)%221, Nat.mod_lt _ (by decide)⟩
  have quiet (j : ℕ) (hj : j < 19) : d (idx j) = 1 := by
    rw [alloc]
    apply Finset.prod_eq_one
    intro l _
    have ne : pos l ≠ idx j := by
      intro he
      have hh := hquiet l
      rw [he] at hh
      have v : (idx j).val = 19*t+j := by
        change ((19*t+j)%221) = _
        omega
      rw [v] at hh
      omega
    simp [ne]
  rcases xs 3 (by decide) with ⟨a, ha, ea⟩
  rcases xs 5 (by decide) with ⟨b, hb, eb⟩
  rcases xs 13 (by decide) with ⟨c, hc, ec⟩
  rcases xs 19 (by decide) with ⟨e, he, ee⟩
  let X (i : ℕ) : State := (a (idx i), b (idx i), c (idx i), e (idx i))
  have hl (i : ℕ) : live (X i) = true := by simp [live,X,ha,hb,hc,he]
  have step (i : ℕ) : X (i+1) = advance (d (idx i)) (X i) := by
    have succ_idx : idx (i+1) = idx i + 1 := by
      apply Fin.ext
      change (19*t+(i+1))%221 = ((19*t+i)%221+1)%221
      omega
    simp only [X, advance, succ_idx, Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_⟩
    · rw [← ea]; ring_nf; rw [show (4 : ZMod 3) = 1 by decide, mul_one]
    · rw [← eb]; ring_nf; rw [show (6 : ZMod 5) = 1 by decide, mul_one]
    · rw [← ec]; ring_nf; rw [show (14 : ZMod 13) = 1 by decide, mul_one]
    · rw [← ee]; ring_nf; rw [show (20 : ZMod 19) = 1 by decide, mul_one]
  have seed : X 0 = base := unitRun_base _ (unitRun_sound X 19 hl (by
    intro j hj
    rw [step j,quiet j hj]))
  let rem (k : ℕ) := ∏ j ∈ Finset.Ico k 221, d (idx j)
  have rzero : rem 0 = total := by
    change (∏ j ∈ Finset.Ico 0 221, d (idx j)) = _
    rw [Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin 221, d (s+j) := by rfl
      _ = _ := (Fintype.prod_equiv (Equiv.addLeft s) _ d (fun _ => rfl)).trans hprod
  have trace (k : ℕ) (hk : k ≤ 221) : allowed (rem k) (X k) := by
    induction k with
    | zero => simpa [rzero,seed] using initial
    | succ k ih =>
      have hk' : k < 221 := by omega
      have eq : rem k = d (idx k) * rem (k+1) := Finset.prod_eq_prod_Ico_succ_bot hk' _
      have dpos : 0 < d (idx k) := by
        by_contra! hz
        have hzero := Finset.prod_eq_zero (Finset.mem_univ (idx k)) (Nat.eq_zero_of_le_zero hz)
        rw [hprod] at hzero
        exact (by decide : total ≠ 0) hzero
      have hm : d (idx k) ∈ divisors := by rw [alloc]; exact mem_divisors pos (idx k)
      have hd : d (idx k) ∣ rem k := ⟨_,eq⟩
      have hl' : live (advance (d (idx k)) (X k)) = true := by rw [← step k]; exact hl _
      have h := next_mem (ih (by omega)) hm hd hl' 
      rwa [eq, Nat.mul_div_cancel_left _ dpos, ← step k] at h
  have last := trace 221 (by omega)
  have endx : X 221 = X 0 := by simp [X,idx]
  have endr : rem 221 = 1 := by simp [rem]
  rw [endx,seed,endr] at last
  exact final_bad last

end Case221

end Counts209221


theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 :=
  Counts209221.join
    (Counts209221.Case209.obstruction (Counts209221.certified (by decide)))
    (Counts209221.Case221.obstruction (Counts209221.certified (by decide)))
