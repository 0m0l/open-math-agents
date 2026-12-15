import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2
import Mathlib
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# An ordered factorization test for squarefree A245211, 99 through 199 factors

Write 2 p(i+1) + 1 = d(i) p(i).  After one turn the linear coefficient
is the product of the d(i), exactly one more than 2^r.  Thus the accumulated
constant term recovers p(i) itself.  Neither hypothesis needs an integer n,
a starting prime, or any guessed residues.  Both are finite searches over
ordered factorizations of 2^r+1, allowing factors equal to one.

Modulo 3 one can start at a multiple of 3 immediately followed by a factor
congruent to 2.  In the five counts prime to 3 every other factor must be 1
modulo 3.  For multiples of 3 the local transition rule below applies also
across the end of the word.

The cycle extraction up to `squarefree_cycle` is from the merged sibling
`reductions/OeisA245211.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R2.lean`
at fc41e28b8cffe5f67274676f2d09926de452f477, itself adapted from the 77-factor proof.
-/

-- Credit: @para1lel
namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1

open Finset Function
open OMA.R_OeisA245211_conjecture_R2
  (baseProduct_lt large_prime squarefree_fixed_point_product)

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
  let _ : Nonempty S := hnonempty.to_subtype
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

open scoped Fin.CommRing

/-- After k steps, the right side is the starting value times the partial product. -/
private theorem unroll {r : ℕ} [NeZero r] (p d : Fin r → ℕ)
    (h : ∀ i, 2 * p (i+1) + 1 = d i * p i) (i : Fin r) (k : ℕ) :
    2^k * p (i + (Nat.cast k : Fin r)) +
        (List.range k).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2^j) 0 =
      (∏ j ∈ range k, d (i + (Nat.cast j : Fin r))) * p i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      prod_range_succ, Nat.cast_succ, ← add_assoc i, pow_succ]
    linear_combination (2:ℕ)^k * h (i + (Nat.cast k : Fin r)) + d (i + (Nat.cast k : Fin r)) * ih

private theorem recover {r : ℕ} [NeZero r] (p d : Fin r → ℕ)
    (h : ∀ i, 2 * p (i+1) + 1 = d i * p i) (hd : (∏ i, d i) = 2^r+1)
    (i : Fin r) : (List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2^j) 0 = p i := by
  have full : (∏ j ∈ range r, d (i + (Nat.cast j : Fin r))) = 2^r+1 := by
    rw [← Fin.prod_univ_eq_prod_range (fun (j : ℕ) => d (i + (Nat.cast j : Fin r))) r]
    simp only [Fin.cast_val_eq_self]
    exact (Fintype.prod_equiv (Equiv.addLeft i) _ d (fun _ => rfl)).trans hd
  have u := unroll p d h i r
  rw [full, Fin.natCast_self, add_zero, add_mul, one_mul] at u
  exact Nat.add_left_cancel u

/-- A factor 0 modulo 3 forces the next prime to be 1 modulo 3.
At a nonzero multiplier the next prime is always 2 modulo 3. -/
private theorem local_rule {r : ℕ} [NeZero r] (p d : Fin r → ℕ)
    (hp : ∀ i, ¬ 3 ∣ p i) (h : ∀ i, 2 * p (i+1) + 1 = d i * p i)
    (i : Fin r) : d (i+1) % 3 = 0 ∨ d (i+1) % 3 = (if d i % 3 = 0 then 2 else 1) := by
  have h1 := congrArg (· % 3) (h i)
  have h2 := congrArg (· % 3) (h (i+1))
  rw [Nat.mul_mod (d i)] at h1
  rw [Nat.mul_mod (d (i+1))] at h2
  have hi := hp i
  have hj := hp (i+1)
  have hk := hp (i+1+1)
  rcases show p (i+1) % 3 = 1 ∨ p (i+1) % 3 = 2 by omega with b | b <;>
    rcases show p i % 3 = 1 ∨ p i % 3 = 2 by omega with a | a <;>
    rw [a] at h1 <;> rw [b] at h2 <;> split <;> omega

/-- A proper nonempty set of positions divisible by 3 has a final position. -/
private theorem boundary {r : ℕ} [NeZero r] (d : Fin r → ℕ)
    (hd : (∏ i, d i) = 2^r+1) (h3 : 3 ∣ 2^r+1) (hlt : 2^r+1 < 3^r) :
    ∃ i, d i % 3 = 0 ∧ d (i+1) % 3 ≠ 0 := by
  classical
  rw [← hd] at h3 hlt
  obtain ⟨i, _, hi⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff d).mp h3
  by_contra! hc
  have reaches (j : ℕ) : d (i + (Nat.cast j : Fin r)) % 3 = 0 := by
    induction j with
    | zero => simpa using Nat.mod_eq_zero_of_dvd hi
    | succ j ih => rw [Nat.cast_succ, ← add_assoc]; exact hc _ ih
  have every (j : Fin r) : 3 ≤ d j := by
    have h := reaches (j-i).val
    rw [Fin.cast_val_eq_self, add_sub_cancel] at h
    have nz : d j ≠ 0 := by
      intro hz
      have zero : (∏ k, d k) = 0 := prod_eq_zero (mem_univ j) hz
      exact Nat.succ_ne_zero _ (hd.symm.trans zero)
    omega
  have hb : (∏ _i : Fin r, (3:ℕ)) ≤ ∏ i, d i := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => every i)
  simp only [prod_const, card_univ, Fintype.card_fin] at hb
  exact hlt.not_ge hb

private theorem counts (r : ℕ) (lo : 99 ≤ r) (hi : r ≤ 199) (ho : Odd r)
    (hnp : ∀ q k : ℕ, q.Prime → 0 < k → r ≠ q ^ k)
    (h115 : r ≠ 115) (h133 : r ≠ 133) (h161 : r ≠ 161) (h185 : r ≠ 185)
    (h187 : r ≠ 187) (h141 : r ≠ 141) :
    3 ∣ 2^r+1 ∧ 2^r+1 < 3^r ∧
      ((r ∈ ({119,143,145,155,175} : Finset ℕ) ∧ ¬ 9 ∣ 2^r+1) ∨ r ∈ ({99,105,111,117,123,129,135,147,153,159,165,171,177,183,189,195} : Finset ℕ)) := by
  have hp : ¬ r.Prime := fun h => hnp r 1 h (by decide) (pow_one r).symm
  have h121 := hnp 11 2 (by decide) (by decide)
  have h125 := hnp 5 3 (by decide) (by decide)
  have h169 := hnp 13 2 (by decide) (by decide)
  have cert : ∀ j : Fin 200, let t := j.val
      99 ≤ t ∧ t%2 = 1 ∧ ¬ t.Prime ∧ t ∉ ({121,125,169,115,133,161,185,187,141} : Finset ℕ) →
      3 ∣ 2^t+1 ∧ 2^t+1 < 3^t ∧
        ((t ∈ ({119,143,145,155,175} : Finset ℕ) ∧ ¬ 9 ∣ 2^t+1) ∨ t ∈ ({99,105,111,117,123,129,135,147,153,159,165,171,177,183,189,195} : Finset ℕ)) := by
    decide +kernel
  refine cert ⟨r, by omega⟩ ⟨lo, Nat.odd_iff.mp ho, hp, ?_⟩
  simp only [mem_insert, mem_singleton]
  norm_num at h121 h125 h169
  omega

/-- The five counts for which 3 occurs once in the factorization. -/
def H1 : Prop :=
  ∀ (r : ℕ) [NeZero r], r ∈ ({119,143,145,155,175} : Finset ℕ) →
    ∀ d : Fin r → ℕ, (∏ i, d i) = 2^r+1 → d 0 % 3 = 0 → d 1 % 3 = 2 →
    (∀ i : Fin r, i ≠ 0 → i ≠ 1 → d i % 3 = 1) →
    ∃ i : Fin r, ¬ ((List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2^j) 0).Prime

/-- The counts divisible by 3, with the local rule on nonzero residues. -/
def H2 : Prop :=
  ∀ (r : ℕ) [NeZero r], r ∈ ({99,105,111,117,123,129,135,147,153,159,165,171,177,183,189,195} : Finset ℕ) →
    ∀ d : Fin r → ℕ, (∏ i, d i) = 2^r+1 → d 0 % 3 = 0 → d 1 % 3 = 2 →
    (∀ i : Fin r, d (i+1) % 3 = 0 ∨ d (i+1) % 3 = (if d i % 3 = 0 then 2 else 1)) →
    ∃ i : Fin r, ¬ ((List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2^j) 0).Prime

private theorem single_three {r : ℕ} [NeZero r] (d : Fin r → ℕ)
    (h : ¬ 9 ∣ ∏ i, d i) (h0 : d 0 % 3 = 0)
    (hl : ∀ i, d (i+1) % 3 = 0 ∨ d (i+1) % 3 = (if d i % 3 = 0 then 2 else 1)) :
    ∀ i, i ≠ 0 → i ≠ 1 → d i % 3 = 1 := by
  classical
  have nz (j : Fin r) (hj : j ≠ 0) : d j % 3 ≠ 0 := by
    intro hz
    have hc : d j * d 0 ∣ ∏ i, d i := by
      have ha := prod_dvd_prod_of_subset ({j, 0} : Finset (Fin r)) univ d (subset_univ _)
      simpa [hj] using ha
    exact h ((Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero hz) (Nat.dvd_of_mod_eq_zero h0)).trans hc)
  intro i hi hi1
  have hprev : i-1 ≠ 0 := sub_ne_zero.mpr hi1
  have hh := hl (i-1)
  rw [sub_add_cancel, if_neg (nz _ hprev)] at hh
  exact hh.resolve_left (nz _ hi)

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2.H1 := by
  intro h1 h2 n hs lo ho hnp _ h115 h133 h161 h185 h187 _ _ h141 _ hi ha
  let r := n.primeFactors.card
  have hr : 99 ≤ r := lo
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨h3, hlt, cases_r⟩ := counts r lo hi ho hnp h115 h133 h161 h185 h187 h141
  obtain ⟨p, d, hp, hstep, hd⟩ := squarefree_cycle (r := r) hs ha rfl (by omega)
  have he (i : Fin r) : 2 * p (i+1) + 1 = d i * p i := by
    have hx : i+1 = (⟨(i.val+1)%r, Nat.mod_lt _ (by omega)⟩ : Fin r) := by
      apply Fin.ext
      simp [Fin.val_add, Nat.add_mod]
    rw [hx]
    exact hstep i
  have hlarge (i : Fin r) : ¬ 3 ∣ p i := by
    have h4 : 2^2 ≤ 2^(r-1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact fun h => (show 3 < p i by have := (hp i).2; omega).ne
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp i).1).mp h)
  obtain ⟨a, ha0, ha1⟩ := boundary d hd h3 hlt
  let f (i : Fin r) := d (a+i)
  let q (i : Fin r) := p (a+i)
  have hf : (∏ i, f i) = 2^r+1 :=
    (Fintype.prod_equiv (Equiv.addLeft a) f d (fun _ => rfl)).trans hd
  have hq (i : Fin r) : 2 * q (i+1) + 1 = f i * q i := by
    dsimp only [f, q]
    rw [← add_assoc]
    exact he _
  have hlocal := local_rule q f (fun i => hlarge (a+i)) hq
  have h0 : f 0 % 3 = 0 := by simpa [f] using ha0
  have htwo := (hlocal 0)
  rw [zero_add, if_pos h0] at htwo
  have h1' : f 1 % 3 = 2 := htwo.resolve_left ha1
  have pr (i : Fin r) : ((List.range r).foldl (fun s (j : ℕ) => f (i + (Nat.cast j : Fin r)) * s + 2^j) 0).Prime := by
    rw [recover q f hq hf i]
    exact (hp _).1
  rcases cases_r with ⟨mem, h9⟩ | mem
  · rw [← hf] at h9
    obtain ⟨i, hc⟩ := h1 r mem f hf h0 h1' (single_three f h9 h0 hlocal)
    exact hc (pr i)
  · obtain ⟨i, hc⟩ := h2 r mem f hf h0 h1' hlocal
    exact hc (pr i)

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1
