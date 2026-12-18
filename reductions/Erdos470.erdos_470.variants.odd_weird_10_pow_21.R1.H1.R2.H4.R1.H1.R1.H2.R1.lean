import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import Mathlib.Analysis.MeanInequalities

/-!
The ten-prime branch with three squared reduces to second primes five, seven,
and eleven. A prime-floor comparison excludes second primes at least seventeen.
The branch starting with thirteen uses three squarefree-core coverage certificates.
The coverage lemmas are adapted from the accepted nine-prime H4 proof.
-/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1
/- Divisor coverage, sorted factorization, and certificates. -/

open Finset ArithmeticFunction
open scoped BigOperators

private def LIMIT : ℕ := 10 ^ 21

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

private lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

private lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]


private lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hsu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hu0)) ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]
    ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]; ring
  omega


-- Stage 2: subset-sum coverage.

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

/-- Lift a covered divisor set `D` of `m` through `p^k` using an auxiliary `p`-free covered set `A`
dividing `m`. Every element stays a proper divisor of `m * p^k`, and the sum grows by at least `p^k`. -/
private lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero =>
    exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        refine ⟨dvd_mul_of_dvd_left hd1 _, ?_⟩
        exact lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · rw [pow_succ']
      calc p * p ^ k * S = p * (p ^ k * S) := by ring
        _ ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
        _ ≤ SA + p * SE := Nat.le_add_left _ _
    · exact covered_mul_add hp.two_le hC hdisj hSA hSE hcovA hcovE hstepA hSE_ge2C

private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

private def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

-- Keep a greedy insertion ordering from the short interval found by the bitset.
-- This ordering lets us insert scaled divisors even when the two layers overlap.
private inductive Grow (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow P P
  | insert {D : Finset ℕ} {d : ℕ} : Grow P D → d ∉ D →
      132 + d ≤ (∑ x ∈ D, x) + 1 → Grow P (insert d D)

private lemma Grow.covered {P D : Finset ℕ} (h : Grow P D)
    (hP : Covered P 66 ((∑ x ∈ P, x) - 66)) :
    Covered D 66 ((∑ x ∈ D, x) - 66) := by
  induction h with
  | start => exact hP
  | @insert D d hD hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - 66 = (∑ x ∈ D, x) - 66 + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

private lemma checkGreedy_grow {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy 66 (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow P D → Grow P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy 66 (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.insert hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [heq] at hg

private def baseNumber (a : ℕ) (xs : List ℕ) : ℕ := 3 ^ a * xs.prod

private def baseDivs (a : ℕ) (xs : List ℕ) : List ℕ :=
  let seed := (List.range (a + 1)).map (3 ^ ·)
  let ds := xs.foldl (fun acc p => acc.flatMap fun x => [x, x * p]) seed
  insSort (ds.filter (· < baseNumber a xs))

private def checkBase (a : ℕ) (xs : List ℕ) (k : ℕ) : Bool :=
  let ds := baseDivs a xs
  let pref := ds.take k
  let S := ds.sum
  strictlyInc ds &&
  ds.all (fun d => baseNumber a xs % d == 0 && decide (d < baseNumber a xs)) &&
  pref.all (fun d => decide (d ≤ 200)) &&
  decide (10000 ≤ S) &&
  decide (2 * baseNumber a xs + 198 ≤ 3 * S) &&
  decide (132 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 66 (pref.sum - 66) &&
  checkGreedy 66 pref.sum (ds.drop k)

private def Extendable (P : Finset ℕ) (m : ℕ) : Prop :=

  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow P D ∧
    10000 ≤ ∑ d ∈ D, d ∧ 2 * m + 198 ≤ 3 * ∑ d ∈ D, d

private lemma baseSeed {a k : ℕ} {xs : List ℕ} (hchk : checkBase a xs k = true) :
    ∃ P : Finset ℕ, (∀ d ∈ P, d ≤ 200) ∧
      Covered P 66 ((∑ d ∈ P, d) - 66) ∧ Extendable P (baseNumber a xs) := by
  set ds := baseDivs a xs with hds
  set pref := ds.take k with hpref
  set rest := ds.drop k with hrest
  simp only [checkBase, ← hds, ← hpref, ← hrest, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsmall⟩, hsum⟩, hratio⟩, _⟩, hbits⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop k ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hsumP : ∑ d ∈ pref.toFinset, d = pref.sum := by simpa using List.sum_toFinset id hpnd
  have hsumD : ∑ d ∈ ds.toFinset, d = ds.sum := by simpa using List.sum_toFinset id hnd
  refine ⟨pref.toFinset, fun d hd => hsmall d (List.mem_toFinset.mp hd), ?_, ds.toFinset,
    ?_, ?_, hsumD.symm ▸ hsum, hsumD.symm ▸ hratio⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_grow (by rwa [hsumP]) hrnd hdisj .start

private lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

private lemma grow_union_of_small {P D E : Finset ℕ} (hD : Grow P D)
    (hsmall : ∀ d ∈ E, 132 + d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E) := by
  induction E using Finset.induction_on with
  | empty => simpa using hD
  | @insert d E _ ih =>
    have hg := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx))
    have hd := hsmall d (Finset.mem_insert_self d E)
    have hsum := Finset.sum_le_sum_of_subset (f := id) (Finset.subset_union_left (s₁ := D) (s₂ := E))
    change (∑ x ∈ D, x) ≤ ∑ x ∈ D ∪ E, x at hsum
    rw [Finset.union_insert]
    by_cases hm : d ∈ D ∪ E
    · simpa [Finset.insert_eq_of_mem hm] using hg
    · exact hg.insert hm (by omega)

private lemma grow_union_image {P D E : Finset ℕ} {p : ℕ} (hp : 0 < p) (hD : Grow P D)
    (hE : Grow P E) (hsmall : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply grow_union_of_small hD
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hsmall x hx
  | @insert E d _ _ hstep ih =>
    rw [Finset.image_insert, Finset.union_insert]
    by_cases hd : p * d ∈ D ∪ E.image (p * ·)
    · simpa [Finset.insert_eq_of_mem hd] using ih
    · apply ih.insert hd
      have hsum := Finset.sum_le_sum_of_subset (f := id)
        (Finset.subset_union_right (s₁ := D) (s₂ := E.image (p * ·)))
      change (∑ x ∈ E.image (p * ·), x) ≤ ∑ x ∈ D ∪ E.image (p * ·), x at hsum
      rw [scale_sum hp] at hsum
      have hb := Nat.mul_le_mul_left p hstep
      linarith only [hb, hsum, hp]

private lemma extend_once {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp43 : p ≤ 43)
    (hP : ∀ d ∈ P, d ≤ 200) (hm : Extendable P m) : Extendable P (m * p) := by
  obtain ⟨D, hD, hg, hS, hmass⟩ := hm
  have hs : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have hpd := Nat.mul_le_mul hp43 (hP d hd)
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id) (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, grow_union_image hp hg hg hs, hS.trans hSE0, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hd)
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_mul_of_dvd_left h1 _, h2.trans_le (Nat.le_mul_of_pos_right m hp)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hx)
      rw [mul_comm p x]
      exact Nat.mem_properDivisors.mpr
        ⟨mul_dvd_mul h1 dvd_rfl, Nat.mul_lt_mul_of_pos_right h2 hp⟩
  · have hpm := Nat.mul_le_mul_left p hmass
    nlinarith only [hpm, hSE, hp]

private lemma extend_pow {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp43 : p ≤ 43)
    (hP : ∀ d ∈ P, d ≤ 200) (hm : Extendable P m) (k : ℕ) :
    Extendable P (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend_once hp hp43 hP ih



private lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

private lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']



private def oddNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => p * oddNum k (p + 2)

private def oddDen : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => (p - 1) * oddDen k (p + 2)


private def oddAtLeast (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p

private def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d = 0 then false
    else trial p fuel (d + 2)


private def isPrimeB (p : ℕ) : Bool := trial p 12 3

private def sizeCovered : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, lo, m =>
    let b := (2 * m) / 198
    decide (2 ≤ b) && decide (LIMIT ≤ m * oddNum (k + 1) b) &&
      sizeCovered k (lo + 2) (m * lo)


private def Dense (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
    2 * m + 198 ≤ 3 * ∑ d ∈ D, d ∧
    Covered D 66 ((∑ d ∈ D, d) - 66)

private lemma Extendable.dense {P : Finset ℕ} {m : ℕ} (h : Extendable P m)
    (hP : Covered P 66 ((∑ d ∈ P, d) - 66)) : Dense m := by
  obtain ⟨D, hD, hGrow, _, hmass⟩ := h
  exact ⟨D, hD, hmass, hGrow.covered hP⟩

private lemma dense_arith {m p S : ℕ} (hstep : (p + 1) * 198 ≤ 2 * m)
    (hmass : 2 * m + 198 ≤ 3 * S) :
    (p + 2) * 66 ≤ S + 1 ∧ 2 * 66 ≤ S := by
  have h : 3 * ((p + 2) * 66) ≤ 3 * S := calc
    3 * ((p + 2) * 66) = (p + 1) * 198 + 198 := by ring
    _ ≤ 2 * m + 198 := Nat.add_le_add_right hstep _
    _ ≤ _ := hmass
  have hS := Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  exact ⟨hS.trans (Nat.le_succ _), (Nat.mul_le_mul_right 66 (Nat.le_add_left 2 p)).trans hS⟩

private lemma Dense.liftPow {m p e : ℕ} (hm : Dense m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hstep : (p + 1) * 198 ≤ 2 * m) : Dense (m * p ^ e) := by
  obtain ⟨D, hD, hmass, hcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 198 ≤ 3 * S at hmass
  obtain ⟨hstep', hS⟩ := dense_arith hstep hmass
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ p ∣ d := by
    intro d hd
    obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hh => hfree (hh.trans h1)⟩
  obtain ⟨E, T, hE, hsum, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hp (by decide : 1 ≤ 66)
    hdvd rfl hcov hS haux rfl hcov hstep' e
  refine ⟨E, fun d hd => Nat.mem_properDivisors.mpr (hE d hd), ?_, by rwa [hsum]⟩
  rw [hsum]
  have hmul := Nat.mul_le_mul_left (p ^ e) (show 2 * m + 198 ≤ 3 * S from hmass)
  have hpos := Nat.one_le_pow e p hp.pos
  nlinarith only [hmul, hT, hpos]

private structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

private lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant

private lemma Dense.toPseudo {n : ℕ} (hd : Dense n) (h : Problem n) (h3 : 1 ≤ n.factorization 3)
    (hex : 66 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨D, hD, hmass, hcov⟩ := hd
  let u := ordCompl[3] n
  have heq : n = 3 ^ n.factorization 3 * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu : 0 < u := by
    have hn := h.abundant.pos
    rw [heq] at hn
    exact Nat.pos_of_mul_pos_left hn
  have hup : 3 ≤ 3 ^ n.factorization 3 := Nat.le_self_pow (by omega) 3
  have hge : 3 * u ≤ n := heq ▸ Nat.mul_le_mul_right u hup
  have hdef := sigma_deficient h.primitive (heq ▸ dvd_mul_left u (3 ^ n.factorization 3))
    (show u < n by omega)
  have hlt := excess_lt_sigma_ordCompl3 h.abundant.pos.ne' h3 h.primitive
  change sigma 1 n - 2 * n < sigma 1 u at hlt
  obtain ⟨E, hE, hsum⟩ := hcov _ hex (by omega)
  exact pseudoperfect_of_excess_subset h.abundant (hE.trans hD) hsum

private abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
private abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

private structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

private lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

private lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos
  rw [h.eq_mul] at hh
  exact Nat.pos_of_mul_pos_right hh

private lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

private lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : m < n := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := h.prime p (by simp)
    have he := h.exp p (by simp)
    have hpos : 0 < numProd n ps := numProd_pos (fun q hq => h.prime q (by simp [hq]))
    have htwo : 2 ≤ p ^ n.factorization p * numProd n ps :=
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans (Nat.le_mul_of_pos_right _ hpos)
    calc m < m * (p ^ n.factorization p * numProd n ps) := by
           simpa using Nat.mul_lt_mul_of_pos_left (show 1 < _ by omega) (h.m_pos P)
         _ = n := h.eq_mul.symm

private lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

private lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

private lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

private lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

private lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

private lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

private lemma Rest.tailBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    oddNum ps.length lo ≤ numProd n ps ∧
      sigProd n ps * oddDen ps.length lo ≤ numProd n ps * oddNum ps.length lo := by
  induction ps generalizing lo m with
  | nil => simp [oddNum, oddDen, numProd, sigProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle : lo ≤ p := hlo p (by simp)
    obtain ⟨hN, hR⟩ := ih h.push (by omega : 1 ≤ lo + 2) (h.lower_next hle)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    have hratio := (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
      zify [hlo0, show 1 ≤ p by omega]
      nlinarith only [show (lo : ℤ) ≤ p by exact_mod_cast hle]
    have hs : sigma 1 (p ^ n.factorization p) * (lo - 1) ≤ p ^ n.factorization p * lo := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc sigma 1 (p ^ n.factorization p) * (lo - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (lo - 1) := by ring
        _ ≤ (p ^ n.factorization p * p) * (lo - 1) := Nat.mul_le_mul_right _ hratio
        _ ≤ p ^ n.factorization p * lo * (p - 1) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
    refine ⟨Nat.mul_le_mul (hle.trans hpow) hN, ?_⟩
    simp only [List.length_cons, oddNum, oddDen]
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps *
          ((lo - 1) * oddDen ps.length (lo + 2)) =
        (sigma 1 (p ^ n.factorization p) * (lo - 1)) * (sigProd n ps * oddDen ps.length (lo + 2)) := by ring
      _ ≤ (p ^ n.factorization p * lo) * (numProd n ps * oddNum ps.length (lo + 2)) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps * (lo * oddNum ps.length (lo + 2)) := by ring


private lemma trial_of_prime {p : ℕ} (hp : p.Prime) (fuel d : ℕ) (hd : 2 ≤ d) :
    trial p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [trial]
    split
    · rfl
    · rename_i h
      rw [if_neg]
      · exact ih (d + 2) (by omega)
      · intro hmod
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · omega
        · subst d
          have := hp.two_le
          nlinarith


private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true :=
  trial_of_prime hp _ _ (by decide)

private lemma oddAtLeast_ge (x : ℕ) : x ≤ oddAtLeast x := by
  unfold oddAtLeast
  split <;> omega

private lemma oddAtLeast_le {x p : ℕ} (hle : x ≤ p) (hp : Odd p) : oddAtLeast x ≤ p := by
  obtain ⟨a, ha⟩ := hp
  unfold oddAtLeast
  split <;> omega

private lemma oddAtLeast_odd (x : ℕ) : Odd (oddAtLeast x) := by
  refine ⟨x / 2, ?_⟩
  unfold oddAtLeast
  split <;> omega


private lemma Rest.all_ge_head {n m p b : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hb : b ≤ p) : ∀ q ∈ p :: ps, b ≤ q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hb
  · exact hb.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le

private lemma Rest.floor_push {n m m₀ p lo : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hm : m₀ ≤ m) (hlo : lo ≤ p) : m₀ * lo ≤ m * p ^ n.factorization p := by
  have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by
    have := h.exp p (by simp); omega) p
  exact Nat.mul_le_mul hm (hlo.trans hpow)

private lemma cap_lift {b m p : ℕ} (hb : b = 2 * m / 198) (hp : p < b) :
    (p + 1) * 198 ≤ 2 * m := by
  have hdiv := Nat.mul_div_le (2 * m) 198
  omega

private lemma sizeCovered_sound {n m m₀ lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hm : Dense m) (hm₀ : m₀ ≤ m) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : sizeCovered ps.length lo m₀ = true) : Dense n := by
  induction ps generalizing m m₀ lo with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    rwa [he]
  | cons p ps ih =>
    simp only [List.length_cons, sizeCovered, Bool.and_eq_true, decide_eq_true_eq] at hc
    set b := 2 * m₀ / 198 with hb
    have hplo := hlo p (by simp)
    have hpb : p < b := by
      by_contra! hle
      have hb0 : 1 ≤ b := by have := hc.1.1; omega
      obtain ⟨hN, _⟩ := h.tailBounds hb0 (h.all_ge_head hle)
      exact (not_le_of_gt P.size) (hc.1.2.trans
        (h.eq_mul ▸ Nat.mul_le_mul hm₀ hN))
    have hstep := (cap_lift hb hpb).trans (Nat.mul_le_mul_left 2 hm₀)
    exact ih h.push (hm.liftPow (h.prime p (by simp)) (h.free p (by simp)) hstep)
      (h.floor_push hm₀ hplo) (h.lower_next hplo) hc.2


private lemma initialRest {n : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (hs : n.primeFactors.sort = 3 :: ps) :
    Rest n (3 ^ n.factorization 3) ps := by
  have hsort : (3 :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hpair := List.pairwise_cons.mp hsort
  have hmem (p : ℕ) (hp : p ∈ ps) : p ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
    exact List.mem_cons_of_mem _ hp
  refine ⟨hpair.2, fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp),
    fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem p hp)), ?_, ?_, ?_⟩
  · intro p hp
    have hq := hmem p hp
    exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      P.abundant.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  · intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors (hmem p hp)
    have h' := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hd)
    exact (hpair.1 p hp).ne h'.symm
  · have he := Nat.prod_primeFactors_pow_factorization P.abundant.pos.ne'
    rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
      List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hs] at he
    exact he


-- Passing a block of fixed prime powers leaves a sorted residual tail.
private lemma Rest.pushList {n m : ℕ} {xs ps : List ℕ} (h : Rest n m (xs ++ ps)) :
    Rest n (m * numProd n xs) ps := by
  induction xs generalizing m with
  | nil => simpa [numProd] using h
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using ih h.push

private lemma prod_dvd_numProd (n : ℕ) {xs : List ℕ}
    (he : ∀ p ∈ xs, 1 ≤ n.factorization p) : xs.prod ∣ numProd n xs := by
  induction xs with
  | nil => simp [numProd]
  | cons p xs ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_dvd_mul
      (by simpa only [pow_one] using pow_dvd_pow p (he p (by simp)))
      (ih fun q hq => he q (by simp [hq]))


-- The seed already has one copy of every fixed prime. Extra copies
-- preserve the greedy coverage even when the scaled sets overlap.
private lemma extendFixed {n m : ℕ} {A : Finset ℕ} {xs ps : List ℕ}
    (h : Rest n m (xs ++ ps)) (hsmall : ∀ d ∈ A, d ≤ 200)
    (hbound : ∀ p ∈ xs, p ≤ 43) (hm : Extendable A (m * xs.prod)) :
    Extendable A (m * numProd n xs) := by
  induction xs generalizing m with
  | nil => simpa [numProd] using hm
  | cons p xs ih =>
    change Rest n m (p :: (xs ++ ps)) at h
    have he := h.exp p (by simp)
    have hg := extend_pow (h.prime p (by simp)).pos (hbound p (by simp)) hsmall hm
      (n.factorization p - 1)
    have heq : m * (p :: xs).prod * p ^ (n.factorization p - 1) =
        (m * p ^ n.factorization p) * xs.prod := by
      rw [List.prod_cons, pow_eq_one_mul he]
      ac_rfl
    rw [heq] at hg
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using
      ih h.push (fun q hq => hbound q (by simp [hq])) hg


-- Skip composites in the small-prime range, using a conservative
-- odd-integer floor when the bounded scan stops.
private def advanceFloor : ℕ → ℕ → ℕ
  | 0, p => p
  | k + 1, p =>
    if p < 197 && !isPrimeB p then advanceFloor k (p + 2) else p

private lemma advanceFloor_ge (k p : ℕ) : p ≤ advanceFloor k p := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    rw [advanceFloor]
    split
    · exact (Nat.le_add_right p 2).trans (ih _)
    · exact le_rfl

private lemma advanceFloor_le (k : ℕ) {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hP : q.Prime) (hle : p ≤ q) : advanceFloor k p ≤ q := by
  induction k generalizing p with
  | zero => exact hle
  | succ k ih =>
    rw [advanceFloor]
    split
    · rename_i ht
      have hn : p ≠ q := by
        intro he
        subst q
        simp [isPrimeB_of_prime hP] at ht
      have hodd : Odd (p + 2) := by
        obtain ⟨a, ha⟩ := hp
        exact ⟨a + 1, by omega⟩
      exact ih hodd (oddGap hp hq (lt_of_le_of_ne hle hn))
    · exact hle

private def primeFloor (p : ℕ) : ℕ := advanceFloor 12 (oddAtLeast p)

private lemma primeFloor_ge (p : ℕ) : p ≤ primeFloor p :=
  (oddAtLeast_ge p).trans (advanceFloor_ge _ _)

private lemma primeFloor_le {p q : ℕ} (hq : q.Prime) (ho : Odd q) (hle : p ≤ q) :
    primeFloor p ≤ q :=
  advanceFloor_le _ (oddAtLeast_odd _) ho hq (oddAtLeast_le hle ho)

private def sharpBounds : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | k + 1, lo =>
    let p := primeFloor lo
    let t := sharpBounds k (p + 2)
    (p * t.1, (p - 1) * t.2)

private lemma sharpDen_pos (k : ℕ) {lo : ℕ} (hlo : 2 ≤ lo) :
    0 < (sharpBounds k lo).2 := by
  induction k generalizing lo with
  | zero => simp [sharpBounds]
  | succ k ih =>
    have hh := hlo.trans (primeFloor_ge lo)
    exact Nat.mul_pos (by omega) (ih (by omega))

private def sharpDead (k lo m T : ℕ) : Bool :=
  let B := sharpBounds k lo
  decide (LIMIT ≤ m * B.1) || decide (T * B.1 ≤ 2 * m * B.2)

private lemma Rest.sharpBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds ps.length lo).1 ≤ numProd n ps ∧
      sigProd n ps * (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds ps.length lo).2 ≤ numProd n ps * (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds ps.length lo).1 := by
  induction ps generalizing lo m with
  | nil => simp [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds, numProd, sigProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    let b := primeFloor lo
    have hb₀ : 1 ≤ b := hlo0.trans (primeFloor_ge lo)
    have hle : b ≤ p := primeFloor_le hp (h.odd p (by simp)) (hlo p (by simp))
    obtain ⟨hN, hR⟩ := ih h.push (by omega : 1 ≤ b + 2) (h.lower_next hle)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    have hratio := (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hcross : p * (b - 1) ≤ b * (p - 1) := by
      zify [hb₀, show 1 ≤ p by omega]
      nlinarith only [show (b : ℤ) ≤ p by exact_mod_cast hle]
    have hs : sigma 1 (p ^ n.factorization p) * (b - 1) ≤ p ^ n.factorization p * b := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc sigma 1 (p ^ n.factorization p) * (b - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (b - 1) := by ring
        _ ≤ (p ^ n.factorization p * p) * (b - 1) := Nat.mul_le_mul_right _ hratio
        _ ≤ p ^ n.factorization p * b * (p - 1) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
    refine ⟨Nat.mul_le_mul (hle.trans hpow) hN, ?_⟩
    simp only [List.length_cons, OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds]
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps *
          ((b - 1) * (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds ps.length (b + 2)).2) =
        (sigma 1 (p ^ n.factorization p) * (b - 1)) * (sigProd n ps * (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds ps.length (b + 2)).2) := by ring
      _ ≤ (p ^ n.factorization p * b) * (numProd n ps * (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds ps.length (b + 2)).1) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps * (b * (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1.sharpBounds ps.length (b + 2)).1) := by ring

private lemma sharpDead_sound {n m lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hlo0 : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (htest : sharpDead ps.length lo m (sigma 1 m) = true) : False := by
  obtain ⟨hn, hr⟩ := h.sharpBounds (by omega) hlo
  simp only [sharpDead, Bool.or_eq_true, decide_eq_true_eq] at htest
  rcases htest with hsz | hratio
  · have hl := hsz.trans (Nat.mul_le_mul_left m hn)
    exact (not_le_of_gt P.size) (h.eq_mul ▸ hl)
  · have hab := P.abund
    rw [h.sigma_eq] at hab
    nth_rw 1 [h.eq_mul] at hab
    have hx := Nat.mul_lt_mul_of_pos_right hab (sharpDen_pos ps.length hlo0)
    have hy := Nat.mul_le_mul_left (sigma 1 m) hr
    have hz := Nat.mul_le_mul_right (numProd n ps) hratio
    linarith only [hx, hy, hz]


private lemma sigma_nine : sigma 1 9 = 13 := by
  have h := (powSum_eq_sigma Nat.prime_three 2).symm
  exact h

private lemma firstDense9 {n : ℕ} {xs ps : List ℕ} (h : Rest n 9 (xs ++ ps))
    (hbound : ∀ p ∈ xs, p ≤ 43) (hc : checkBase 2 xs 10 = true) :
    Dense (9 * numProd n xs) := by
  obtain ⟨A, hsmall, hcover, hbase⟩ := baseSeed hc
  change Extendable A (9 * xs.prod) at hbase
  exact (extendFixed h hsmall hbound hbase).dense hcover

private def small13Divs : List ℕ := [1, 3, 9, 13, 39]

private lemma small13Pseudo {n : ℕ} (P : Problem n) (hd : 117 ∣ n)
    (hσ : 13 ∣ sigma 1 n) (he : sigma 1 n - 2 * n < 66) : n.Pseudoperfect := by
  let e := sigma 1 n - 2 * n
  have hE : 13 ∣ e := Nat.dvd_sub hσ (dvd_mul_of_dvd_right
    ((show 13 ∣ 117 by decide).trans hd) 2)
  have he₀ : 1 ≤ e := by have := P.abund; omega
  have htab : (List.range' 1 65).all (fun x =>
      decide (x % 13 ≠ 0) || (subsetMask small13Divs).testBit x) = true := by decide +kernel
  have her : e ∈ List.range' 1 65 := List.mem_range'_1.mpr ⟨he₀, he⟩
  have hb := List.all_eq_true.mp htab e her
  simp only [Nat.mod_eq_zero_of_dvd hE, ne_eq, not_true_eq_false, decide_false,
    Bool.false_or] at hb
  have hnd : small13Divs.Nodup := by decide
  have hdivs : small13Divs.all (fun d => decide (d ∣ 117 ∧ d < 117)) = true := by decide +kernel
  obtain ⟨A, hA, hsum⟩ := subsetSum_of_testBit hnd hb
  refine pseudoperfect_of_excess_subset P.abundant (t := A) ?_ hsum
  intro d h
  have hy := of_decide_eq_true (List.all_eq_true.mp hdivs d (List.mem_toFinset.mp (hA h)))
  exact Nat.mem_properDivisors.mpr ⟨hy.1.trans hd, hy.2.trans_le (Nat.le_of_dvd P.abundant.pos hd)⟩

private lemma pseudo_of_13_dense {n : ℕ} (P : Problem n) (h3 : n.factorization 3 = 2)
    {ps : List ℕ} (h : Rest n 9 ps) (h13 : 13 ∣ n) (hD : Dense n) : n.Pseudoperfect := by
  by_cases hs : 66 ≤ sigma 1 n - 2 * n
  · exact hD.toPseudo P (by omega) hs
  have hd : 117 ∣ n := (show Nat.Coprime 9 13 by decide).mul_dvd_of_dvd_of_dvd h.m_dvd h13
  have hsig : 13 ∣ sigma 1 n := by rw [h.sigma_eq, sigma_nine]; exact dvd_mul_right 13 _
  exact small13Pseudo P hd hsig (by omega)

-- An upper bound on abundancy that is valid for every exponent of a fixed prime.
private def Ratio (m a b : ℕ) : Prop := sigma 1 m * b ≤ m * a

private lemma Ratio.push {n m p a b : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hr : Ratio m a b) : Ratio (m * p ^ n.factorization p) (a * p) (b * (p - 1)) := by
  unfold Ratio at hr ⊢
  rw [h.sigma_mul_head, powSum_eq_sigma (h.prime p (by simp))]
  have hh := Nat.mul_le_mul hr
    (sigma_prime_pow_mul_pred_lt (h.prime p (by simp)) (n.factorization p)).le
  convert hh using 1 <;> ring

private lemma Ratio.excludes {n m a b lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hr : Ratio m a b) (hb : 0 < b) (hlo₀ : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : a * (sharpBounds ps.length lo).1 ≤ 2 * b * (sharpBounds ps.length lo).2) :
    False := by
  have hTail := (h.sharpBounds (by omega : 1 ≤ lo) hlo).2
  have h1 := Nat.mul_le_mul (show sigma 1 m * b ≤ m * a from hr) hTail
  have hw : sigma 1 n * (b * (sharpBounds ps.length lo).2) ≤
      n * (a * (sharpBounds ps.length lo).1) := by
    rw [h.sigma_eq]
    conv_rhs => rw [h.eq_mul]
    convert h1 using 1 <;> ring
  have h2 := Nat.mul_le_mul_left n hc
  have ht := Nat.mul_lt_mul_of_pos_right P.abund (Nat.mul_pos hb (sharpDen_pos ps.length hlo₀))
  have h2' : n * (2 * b * (sharpBounds ps.length lo).2) =
      2 * n * (b * (sharpBounds ps.length lo).2) := by ring
  rw [h2'] at h2
  exact (not_lt_of_ge (hw.trans h2)) ht

private lemma cover_finished13 {n r s : ℕ} {ps : List ℕ} (P : Problem n)
    (h3 : n.factorization 3 = 2) (h : Rest n 9 (13 :: r :: s :: ps))
    (hlen : ps.length = 6) (hr : 17 ≤ r) (hs : 19 ≤ s)
    (hbnd : ∀ p ∈ [13, r, s], p ≤ 43) (hbase : checkBase 2 [13, r, s] 10 = true)
    (hb : 0 < 9 * (13 - 1) * (r - 1) * (s - 1))
    (htest : (13 * 13 * r * s) * (sharpBounds 6 101).1 ≤
      2 * (9 * (13 - 1) * (r - 1) * (s - 1)) * (sharpBounds 6 101).2) :
    n.Pseudoperfect := by
  let m := 9 * 13 ^ n.factorization 13 * r ^ n.factorization r * s ^ n.factorization s
  have hRest : Rest n m ps := h.push.push.push
  have hFull : Rest n 9 ([13, r, s] ++ ps) := h
  have hmD := firstDense9 hFull hbnd hbase
  have hm' : 9 * numProd n [13, r, s] = m := by
    simp only [numProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, m,
      mul_assoc]
  have hmD' : Dense m := hm' ▸ hmD
  have hm : 37791 ≤ m := by
    have hq₁ : 13 ≤ 13 ^ n.factorization 13 := Nat.le_self_pow (by have := h.exp 13 (by simp); omega) 13
    have hq₂ : r ≤ r ^ n.factorization r := Nat.le_self_pow (by have := h.exp r (by simp); omega) r
    have hq₃ : s ≤ s ^ n.factorization s := Nat.le_self_pow (by have := h.exp s (by simp); omega) s
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 9) hq₁)
      (hr.trans hq₂)) (hs.trans hq₃)
  have hR₀ : Ratio 9 13 9 := by simp [Ratio, sigma_nine]
  have hR := (hR₀.push h).push h.push |>.push h.push.push
  have hlow := h.push.push.lower_next hs
  have h13 : 13 ∣ n := by
    have hd : 13 ∣ 13 ^ n.factorization 13 := by
      simpa only [pow_one] using (pow_dvd_pow 13 (h.exp 13 (by simp)))
    rw [h.eq_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd (numProd n (r :: s :: ps))) 9
  obtain _ | ⟨p, qs⟩ := ps
  · simp at hlen
  have hp₁ : p < 101 := by
    by_contra! hx
    exact hR.excludes P hRest hb (by decide : 2 ≤ 101) (hRest.all_ge_head hx)
      (by simpa only [hlen] using htest)
  have hp₂ : 21 ≤ p := hlow p (by simp)
  have hstep : (p + 1) * 198 ≤ 2 * m := by omega
  have hD' := hmD'.liftPow (e := n.factorization p) (hRest.prime p (by simp)) (hRest.free p (by simp)) hstep
  have hq : qs.length = 5 := by simp only [List.length_cons] at hlen; omega
  have hcheck : sizeCovered qs.length 23 (37791 * 21) = true := by
    rw [hq]
    decide +kernel
  exact pseudo_of_13_dense P h3 h h13
    (sizeCovered_sound P hRest.push hD' (hRest.floor_push hm hp₂) (hRest.lower_next hp₂) hcheck)

private lemma cover_13 {n : ℕ} (P : Problem n) (h3 : n.factorization 3 = 2)
    {ps : List ℕ} (h : Rest n 9 (13 :: ps)) (hlen : ps.length = 8) : n.Pseudoperfect := by
  obtain _ | ⟨r, ps⟩ := ps
  · simp at hlen
  obtain _ | ⟨s, qs⟩ := ps
  · simp at hlen
  have hq : qs.length = 6 := by simp only [List.length_cons] at hlen; omega
  have hrLen : (r :: s :: qs).length = 8 := hlen
  have hsLen : (s :: qs).length = 7 := by simp [hq]
  have hR₀ : Ratio 9 13 9 := by simp [Ratio, sigma_nine]
  have hR := hR₀.push h
  have hrcap : r < 23 := by
    by_contra! hge
    apply Ratio.excludes P h.push hR (by decide) (by decide : 2 ≤ 23) (h.push.all_ge_head hge)
    rw [hrLen]
    decide +kernel
  have hrlo := h.lower_next (lo := 13) le_rfl r (by simp)
  have hrp := h.prime r (by simp)
  obtain ⟨v, hv⟩ := h.odd r (by simp)
  have hr : r = 17 ∨ r = 19 := by
    have hx : r = 15 ∨ r = 17 ∨ r = 19 ∨ r = 21 := by omega
    rcases hx with rfl | rfl | rfl | rfl
    · exact ((by decide : ¬ Nat.Prime 15) hrp).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ((by decide : ¬ Nat.Prime 21) hrp).elim
  have hscap : s < 29 := by
    by_contra! hge
    apply Ratio.excludes P h.push.push (hR.push h.push) (by omega)
      (by decide : 2 ≤ 29) (h.push.push.all_ge_head hge)
    rw [hsLen]
    rcases hr with rfl | rfl <;> decide +kernel
  have hss := (List.pairwise_cons.mp h.push.sorted).1 s (by simp)
  have hsp := h.prime s (by simp)
  obtain ⟨w, hw⟩ := h.odd s (by simp)
  have hr' : 17 ≤ r := by rcases hr with rfl | rfl <;> decide
  have hst : (r = 17 ∧ s = 19) ∨ (r = 17 ∧ s = 23) ∨ (r = 19 ∧ s = 23) := by
    have hx : s = 19 ∨ s = 21 ∨ s = 23 ∨ s = 25 ∨ s = 27 := by omega
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · omega
    · exact ((by decide : ¬ Nat.Prime 21) hsp).elim
    · omega
    · exact ((by decide : ¬ Nat.Prime 25) hsp).elim
    · exact ((by decide : ¬ Nat.Prime 27) hsp).elim
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact cover_finished13 P h3 h hq (by decide) (by decide) (by simp)
      (by decide +kernel) (by decide) (by decide +kernel)

-- If 315 divides n, the prefix made with the six smaller remaining primes
-- is deficient. Its harmonic bound, followed by AM-GM, rules out the size.
private lemma prod_pos_nat {xs : List ℕ} (h : ∀ p ∈ xs, 0 < p) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons p xs ih =>
    exact Nat.mul_pos (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

private lemma one_add_sum_inv_le_prod (xs : List ℕ) :
    1 + (xs.map fun (p : ℕ) => (p : ℝ)⁻¹).sum ≤ (xs.map fun (p : ℕ) => 1 + (p : ℝ)⁻¹).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hp : 0 ≤ (p : ℝ)⁻¹ := by positivity
    have hs : 0 ≤ (xs.map fun (p : ℕ) => (p : ℝ)⁻¹).sum := by
      apply List.sum_nonneg
      intro x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      positivity
    calc
      _ ≤ (1 + (p : ℝ)⁻¹) * (1 + (xs.map fun (p : ℕ) => (p : ℝ)⁻¹).sum) := by
        nlinarith only [mul_nonneg hp hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

private lemma prod_inv_ratio {xs : List ℕ} (hx : ∀ p ∈ xs, 0 < p) :
    (xs.map fun (p : ℕ) => 1 + (p : ℝ)⁻¹).prod * (xs.prod : ℝ) =
      (((xs.map (· + 1)).prod : ℕ) : ℝ) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp : (0 : ℝ) < p := by exact_mod_cast hx p (by simp)
    have hq := ih (fun q hq => hx q (by simp [hq]))
    have hm : (1 + (p : ℝ)⁻¹) * p = (p : ℝ) + 1 := by
      rw [add_mul, one_mul, inv_mul_cancel₀ hp.ne']
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((1 + (p : ℝ)⁻¹) * p) * ((xs.map fun (p : ℕ) => 1 + (p : ℝ)⁻¹).prod * (xs.prod : ℝ)) := by ring
      _ = _ := by rw [hm, hq]

private lemma sigma_315 : sigma 1 315 = 624 := by
  change sigma 1 (9 * 5 ^ 1 * 7 ^ 1) = 624
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : (9 * 5 ^ 1).Coprime (7 ^ 1)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (9 : ℕ).Coprime (5 ^ 1)),
    sigma_nine, ← powSum_eq_sigma (by decide : Nat.Prime 5),
    ← powSum_eq_sigma (by decide : Nat.Prime 7)]
  rfl

private lemma squarefree_sigma {xs : List ℕ} (hnd : xs.Nodup)
    (hp : ∀ p ∈ xs, p.Prime) : sigma 1 xs.prod = (xs.map (· + 1)).prod := by
  have hh := sigma_list_prod hnd hp (fun _ => 1)
  have hmap : (xs.map (fun p : ℕ => p ^ 1)) = xs := by simp
  rw [hmap] at hh
  simp only [pow_one] at hh
  rw [hh]
  congr 1
  apply List.map_congr_left
  intro p hp'
  simpa [powSum] using (powSum_eq_sigma (hp p hp') 1).symm

private lemma large_prod_of_inv_sum {xs : List ℕ} (hnd : xs.Nodup) (hsize : xs.length = 7)
    (hx : ∀ p ∈ xs, 0 < p) (hsum : (xs.map fun (p : ℕ) => (p : ℝ)⁻¹).sum < (7 : ℝ) / 624) :
    624 ^ 7 < xs.prod := by
  let D := xs.toFinset
  let f : ℕ → ℝ := fun (p : ℕ) => (p : ℝ)⁻¹
  have hd : D.card = 7 := (List.toFinset_card_of_nodup hnd).trans hsize
  have hf : ∀ p ∈ D, 0 ≤ f p := by intro p _; dsimp [f]; positivity
  have hw : (∑ _p ∈ D, (1 / 7 : ℝ)) = 1 := by
    rw [Finset.sum_const, hd]
    norm_num
  have h := Real.geom_mean_le_arith_mean_weighted (s := D) (fun _ => (1 / 7 : ℝ)) f
    (by intro p _; norm_num) hw hf
  rw [← Finset.mul_sum, List.sum_toFinset f hnd] at h
  have hmean : (∏ p ∈ D, f p ^ (1 / 7 : ℝ)) < (1 / 624 : ℝ) :=
    h.trans_lt (by dsimp [f]; linarith only [hsum])
  rw [Real.finsetProd_rpow D f hf] at hmean
  have h0 := Finset.prod_nonneg hf
  have hh := Real.rpow_lt_rpow (Real.rpow_nonneg h0 _) hmean (by norm_num : 0 < (7 : ℝ))
  rw [← Real.rpow_mul h0, show (1 / 7 : ℝ) * 7 = 1 by norm_num, Real.rpow_one] at hh
  have hp : ∏ p ∈ D, f p = (xs.prod : ℝ)⁻¹ := by
    dsimp [D, f]
    rw [Finset.prod_inv_distrib, ← Nat.cast_prod]
    exact congrArg (fun a : ℕ => (a : ℝ)⁻¹) (by simpa using List.prod_toFinset id hnd)
  have hh' : (xs.prod : ℝ)⁻¹ < (1 / 624 : ℝ) ^ (7 : ℕ) := by
    simpa only [hp, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hh
  rw [one_div, inv_pow] at hh'
  have hxp : (0 : ℝ) < xs.prod := by exact_mod_cast prod_pos_nat hx
  have hlt := (inv_lt_inv₀ hxp (by positivity : 0 < (624 : ℝ) ^ (7 : ℕ))).mp hh'
  exact_mod_cast hlt

set_option maxHeartbeats 800000 in
private lemma false_57 {n : ℕ} (P : Problem n) {ps : List ℕ}
    (h : Rest n 9 (5 :: 7 :: ps)) (hlen : ps.length = 7) : False := by
  have hn : ps ≠ [] := by intro h0; simp [h0] at hlen
  set ys := ps.dropLast
  set q := ps.getLast hn
  have hsplit : ps = ys ++ [q] := (List.dropLast_append_getLast hn).symm
  have hl : ys.length = 6 := by rw [hsplit, List.length_append] at hlen; simp at hlen; omega
  let m := 9 * 5 ^ n.factorization 5 * 7 ^ n.factorization 7
  have hr : Rest n m (ys ++ [q]) := hsplit ▸ h.push.push
  have hpr (p : ℕ) (hp : p ∈ ys) : p.Prime := hr.prime p (List.mem_append_left _ hp)
  have hnd := hr.sorted.imp Nat.ne_of_lt
  have hnd' := (List.nodup_append.mp hnd).1
  have h315 : 315 ∣ m := by
    have h5 : 5 ∣ 5 ^ n.factorization 5 := by
      simpa only [pow_one] using pow_dvd_pow 5 (h.exp 5 (by simp))
    have h7 : 7 ∣ 7 ^ n.factorization 7 := by
      simpa only [pow_one] using pow_dvd_pow 7 (h.exp 7 (by simp))
    exact Nat.mul_dvd_mul (mul_dvd_mul_left 9 h5) h7
  have hcop : (315 : ℕ).Coprime ys.prod := by
    apply Nat.coprime_list_prod_right_iff.mpr
    intro p hp
    exact ((hpr p hp).coprime_iff_not_dvd.mpr (fun hd =>
      hr.free p (List.mem_append_left _ hp) (hd.trans h315))).symm
  have hdy : 315 * ys.prod ∣ m * numProd n ys :=
    Nat.mul_dvd_mul h315 (prod_dvd_numProd n (fun p hp => hr.exp p (List.mem_append_left _ hp)))
  have heq : n = (m * numProd n ys) * q ^ n.factorization q := by
    simpa only [numProd, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hr.eq_mul
  have hm : 0 < m * numProd n ys := Nat.mul_pos (hr.m_pos P) (numProd_pos hpr)
  have hqP := hr.prime q (by simp)
  have hqE := hr.exp q (by simp)
  have hq : 1 < q ^ n.factorization q :=
    hqP.one_lt.trans_le (Nat.le_self_pow (by omega) q)
  have hlt : 315 * ys.prod < n := (Nat.le_of_dvd hm hdy).trans_lt (by
    conv_rhs => rw [heq]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq hm)
  have hdn : m * numProd n ys ∣ n := by
    conv_rhs => rw [heq]
    exact dvd_mul_right _ _
  have hdef := sigma_deficient P.primitive (hdy.trans hdn) hlt
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_315, squarefree_sigma hnd' hpr] at hdef
  have hdef' : (624 : ℝ) * (((ys.map (· + 1)).prod : ℕ) : ℝ) < 630 * (ys.prod : ℝ) := by
    have hd' : (624 : ℕ) * (ys.map (· + 1)).prod < 630 * ys.prod := by
      simpa only [← mul_assoc, show (2 : ℕ) * 315 = 630 by decide] using hdef
    exact_mod_cast hd'
  have hpos (p : ℕ) (hp : p ∈ ys) : 0 < p := (hpr p hp).pos
  have hpos' : (0 : ℝ) < ys.prod := by exact_mod_cast prod_pos_nat hpos
  have hrat : (ys.map fun (p : ℕ) => 1 + (p : ℝ)⁻¹).prod < (105 : ℝ) / 104 := by
    apply (mul_lt_mul_iff_of_pos_right hpos').mp
    rw [prod_inv_ratio hpos]
    linarith only [hdef']
  have hsum : (ys.map fun (p : ℕ) => (p : ℝ)⁻¹).sum < (1 : ℝ) / 104 := by
    linarith only [hrat, one_add_sum_inv_le_prod ys]
  have htop : (6 : ℝ) * (q : ℝ)⁻¹ ≤ (ys.map fun (p : ℕ) => (p : ℝ)⁻¹).sum := by
    have hc : ys.toFinset.card = 6 := (List.toFinset_card_of_nodup hnd').trans hl
    have hle : (∑ _p ∈ ys.toFinset, (q : ℝ)⁻¹) ≤ ∑ p ∈ ys.toFinset, (p : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      have hm := List.mem_toFinset.mp hp
      exact inv_anti₀ (by exact_mod_cast hpos p hm) (by
        exact_mod_cast ((List.pairwise_append.mp hr.sorted).2.2 p hm q (by simp)).le)
    have hce : (∑ _p ∈ ys.toFinset, (q : ℝ)⁻¹) = (6 : ℝ) * (q : ℝ)⁻¹ := by
      rw [Finset.sum_const, hc, nsmul_eq_mul]
      rfl
    rw [hce, List.sum_toFinset _ hnd'] at hle
    exact hle
  have hsum' : ((ys ++ [q]).map fun (p : ℕ) => (p : ℝ)⁻¹).sum < (7 : ℝ) / 624 := by
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    linarith only [hsum, htop]
  have hp := large_prod_of_inv_sum hnd (hsplit ▸ hlen) (fun p hp => (hr.prime p hp).pos) hsum'
  have hmul : 315 * (ys ++ [q]).prod ∣ n := by
    conv_rhs => rw [hr.eq_mul]
    exact Nat.mul_dvd_mul h315 (prod_dvd_numProd n hr.exp)
  have hz := Nat.le_of_dvd P.abundant.pos hmul
  have hc : LIMIT ≤ 315 * 624 ^ 7 := by decide +kernel
  exact (not_le_of_gt P.size) (hc.trans ((Nat.mul_le_mul_left 315 hp.le).trans hz))

private lemma sorted_three {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (h3 : 3 ∣ n) :
    ∃ ps, n.primeFactors.sort = 3 :: ps := by
  have hmem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  have hmem' : 3 ∈ n.primeFactors.sort := (Finset.mem_sort (r := (· ≤ ·))).mpr hmem
  cases hs : n.primeFactors.sort with
  | nil => simp [hs] at hmem'
  | cons p ps =>
    refine ⟨ps, ?_⟩
    have hP : p ∈ n.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs])
    have hp := Nat.prime_of_mem_primeFactors hP
    have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hP)
    have hlt : (p :: ps).Pairwise (· < ·) :=
      hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
    have hle : p ≤ 3 := by
      rw [hs] at hmem'
      rcases List.mem_cons.mp hmem' with he | hm
      · omega
      · exact ((List.pairwise_cons.mp hlt).1 3 hm).le
    obtain ⟨a, ha⟩ := hpo
    have he : p = 3 := by have := hp.two_le; omega
    simp [he]

private lemma second_cases {n p : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n 9 (p :: ps))
    (hk : (p :: ps).length = 9) (hp3 : 3 < p) :
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have hlt : p < 17 := by
    by_contra! ht
    apply sharpDead_sound P h (by decide : 2 ≤ 17) (h.all_ge_head ht)
    rw [hk, sigma_nine]
    decide +kernel
  obtain ⟨a, ha⟩ := h.odd p (by simp)
  have hh : p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 ∨ p = 13 ∨ p = 15 := by omega
  have hp := h.prime p (by simp)
  rcases hh with e | e | e | e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · rw [e] at hp
    exact ((by decide : ¬ Nat.Prime 9) hp).elim
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr e))
  · rw [e] at hp
    exact ((by decide : ¬ Nat.Prime 15) hp).elim

private lemma no_seven_with_five {n : ℕ} {ps : List ℕ} (P : Problem n)
    (h : Rest n 9 (5 :: ps)) (hs : n.primeFactors.sort = 3 :: 5 :: ps)
    (hlen : ps.length = 8) : ¬ 7 ∣ n := by
  intro hd
  have hm : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, P.abundant.pos.ne'⟩
  have h7 : 7 ∈ ps := by
    have hh := (Finset.mem_sort (r := (· ≤ ·))).mpr hm
    simpa [hs] using hh
  obtain _ | ⟨r, rs⟩ := ps
  · simp at hlen
  have hbound : r ≤ 7 := by
    rcases List.mem_cons.mp h7 with he | ht
    · omega
    · exact ((List.pairwise_cons.mp h.push.sorted).1 7 ht).le
  have hb := h.lower_next (lo := 5) le_rfl r (by simp)
  have he : r = 7 := by omega
  subst r
  exact false_57 P h (by simp at hlen; omega)


-- Each remaining hypothesis fixes the second prime; H1 also excludes seven.
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 10 → n.factorization 3 = 2 →
    5 ∣ n → ¬ 7 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 10 → n.factorization 3 = 2 →
    ¬ 5 ∣ n → 7 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 10 → n.factorization 3 = 2 →
    ¬ 5 ∣ n → ¬ 7 ∣ n → 11 ∣ n → n.Pseudoperfect

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn ho ha hprim hthree hcard he
  have P : Problem n := ⟨hn, ha, hprim⟩
  obtain ⟨ps, hs⟩ := sorted_three ho ha.pos.ne' hthree
  have hl : n.primeFactors.sort.length = 10 := by simpa using hcard
  rw [hs] at hl
  obtain _ | ⟨p, ps⟩ := ps
  · simp at hl
  have hk : (p :: ps).length = 9 := by simp only [List.length_cons] at hl ⊢; omega
  have hlen : ps.length = 8 := by simp only [List.length_cons] at hk; omega
  have h : Rest n 9 (p :: ps) := by simpa [he] using initialRest P ho hs
  have hsort : (3 :: p :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hp : 3 < p := (List.pairwise_cons.mp hsort).1 p (by simp)
  have hDiv : p ∣ n := Nat.dvd_of_mem_primeFactors
    ((Finset.mem_sort (r := (· ≤ ·))).mp (by simp [hs]))
  have hNo (q : ℕ) (hq : q.Prime) (hqp : q < p) (hq3 : q ≠ 3) : ¬ q ∣ n := by
    intro hd
    have hm := (Finset.mem_sort (r := (· ≤ ·))).mpr
      (Nat.mem_primeFactors.mpr ⟨hq, hd, ha.pos.ne'⟩)
    rw [hs] at hm
    rcases List.mem_cons.mp hm with hh | hh
    · exact hq3 hh
    · exact (not_lt_of_ge (h.all_ge_head le_rfl q hh)) hqp
  rcases second_cases P h hk hp with rfl | rfl | rfl | rfl
  · exact h1 n hn ho ha hprim hcard he hDiv (no_seven_with_five P h hs hlen)
  · exact h2 n hn ho ha hprim hcard he (hNo 5 (by decide) (by decide) (by decide)) hDiv
  · exact h3 n hn ho ha hprim hcard he (hNo 5 (by decide) (by decide) (by decide))
      (hNo 7 (by decide) (by decide) (by decide)) hDiv
  · exact cover_13 P he h hlen

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H2_R1
