import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

/-!
A table-driven reduction to small excesses. The coverage and sorted
factorization lemmas are adapted from the adjacent ten-prime reduction
and its Open Math Agents contributors. The arithmetic certificates are
checked independently of the generator.
-/
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1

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
private inductive Grow (C : ℕ) (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow C P P
  | insert {D : Finset ℕ} {d : ℕ} : Grow C P D → d ∉ D →
      C + C + d ≤ (∑ x ∈ D, x) + 1 → Grow C P (insert d D)

private lemma Grow.covered {C : ℕ} {P D : Finset ℕ} (h : Grow C P D)
    (hP : Covered P C ((∑ x ∈ P, x) - C)) :
    Covered D C ((∑ x ∈ D, x) - C) := by
  induction h with
  | start => exact hP
  | @insert D d hD hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - C = (∑ x ∈ D, x) - C + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

private lemma checkGreedy_grow {C : ℕ} {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy C (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow C P D → Grow C P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy C (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.insert hd (by have := hchk.1; omega))
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [heq] at hg

private lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

private lemma grow_union_of_small {C : ℕ} {P D E : Finset ℕ} (hD : Grow C P D)
    (hsmall : ∀ d ∈ E, C + C + d ≤ (∑ x ∈ D, x) + 1) :
    Grow C P (D ∪ E) := by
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

private lemma grow_union_image {C : ℕ} {P D E : Finset ℕ} {p : ℕ} (hp : 0 < p) (hD : Grow C P D)
    (hE : Grow C P E) (hC : 1 ≤ C) (hsmall : ∀ d ∈ P, C + C + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow C P (D ∪ E.image (p * ·)) := by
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
      have hCp : 1 ≤ C + C := by omega
      have hCp' : p - 1 ≤ (p - 1) * (C + C) := by
        simpa using Nat.mul_le_mul_left (p-1) hCp
      have hpe : (p - 1) + 1 = p := by omega
      have hmul := congrArg (fun x : ℕ => x * (C+C)) hpe
      nlinarith only [hb, hsum, hCp', hpe, hmul]

private def Dense (C m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
    2 * m + 3 * C ≤ 3 * ∑ d ∈ D, d ∧
    Covered D C ((∑ d ∈ D, d) - C)

private lemma dense_arith {C m p S : ℕ} (hstep : (p + 1) * (3 * C) ≤ 2 * m)
    (hmass : 2 * m + 3 * C ≤ 3 * S) :
    (p + 2) * C ≤ S + 1 ∧ 2 * C ≤ S := by
  have h : 3 * ((p + 2) * C) ≤ 3 * S := calc
    3 * ((p + 2) * C) = (p + 1) * (3 * C) + 3 * C := by ring
    _ ≤ 2 * m + 3 * C := Nat.add_le_add_right hstep _
    _ ≤ _ := hmass
  have hS := Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  exact ⟨hS.trans (Nat.le_succ _), (Nat.mul_le_mul_right C (Nat.le_add_left 2 p)).trans hS⟩

private lemma Dense.liftPow {C m p e : ℕ} (hm : Dense C m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hC : 1 ≤ C) (hstep : (p + 1) * (3 * C) ≤ 2 * m) : Dense C (m * p ^ e) := by
  obtain ⟨D, hD, hmass, hcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 3 * C ≤ 3 * S at hmass
  obtain ⟨hstep', hS⟩ := dense_arith hstep hmass
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ p ∣ d := by
    intro d hd
    obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hh => hfree (hh.trans h1)⟩
  obtain ⟨E, T, hE, hsum, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hp hC
    hdvd rfl hcov hS haux rfl hcov hstep' e
  refine ⟨E, fun d hd => Nat.mem_properDivisors.mpr (hE d hd), ?_, by rwa [hsum]⟩
  rw [hsum]
  have hmul := Nat.mul_le_mul_left (p ^ e) (show 2 * m + 3 * C ≤ 3 * S from hmass)
  have hpos := Nat.one_le_pow e p hp.pos
  have hc : 3 * C ≤ (p ^ e) * (3 * C) := by
    simpa using Nat.mul_le_mul_right (3 * C) hpos
  nlinarith only [hmul, hT, hc]

private structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

private lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant

private lemma Dense.toPseudo {C n : ℕ} (hd : Dense C n) (h : Problem n) (h3 : 1 ≤ n.factorization 3)
    (hex : C ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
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


private def oddAtLeast (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p

private lemma oddAtLeast_ge (x : ℕ) : x ≤ oddAtLeast x := by
  unfold oddAtLeast
  split <;> omega

private lemma oddAtLeast_le {x p : ℕ} (hle : x ≤ p) (hp : Odd p) : oddAtLeast x ≤ p := by
  obtain ⟨a, ha⟩ := hp
  unfold oddAtLeast
  split <;> omega

private lemma oddAtLeast_odd (x : ℕ) : Odd (oddAtLeast x) := by
  unfold oddAtLeast
  split <;> exact ⟨x / 2, by omega⟩

private def sieveFactors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def sieveProduct : ℕ := 200560490130

private lemma sieveProduct_eq : sieveProduct = sieveFactors.prod := by decide +kernel

private def primeLike (p : ℕ) : Bool :=
  if p ≤ 31 then decide (p ∈ sieveFactors) else Nat.gcd p sieveProduct == 1

private lemma prime_not_dvd_prod_of_lt {p : ℕ} (hp : p.Prime) (xs : List ℕ)
    (hsmall : ∀ x ∈ xs, 0 < x ∧ x < p) : ¬ p ∣ xs.prod := by
  induction xs with
  | nil => simpa using hp.not_dvd_one
  | cons q qs ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hd | hd
    · exact (not_le_of_gt (hsmall q (by simp)).2) (Nat.le_of_dvd (hsmall q (by simp)).1 hd)
    · exact ih (fun x hx => hsmall x (by simp [hx])) hd

private lemma primeLike_of_prime {p : ℕ} (hp : p.Prime) : primeLike p = true := by
  unfold primeLike
  split
  · rename_i h
    have ht : (List.range 32).all
        (fun q => !decide q.Prime || decide (q ∈ sieveFactors)) = true := by decide +kernel
    have hv := List.all_eq_true.mp ht p (List.mem_range.mpr (by omega))
    simpa [hp] using hv
  · rename_i h
    have hsmall : ∀ x ∈ sieveFactors, 0 < x ∧ x ≤ 31 := by
      have hx : sieveFactors.all (fun x => decide (0 < x ∧ x ≤ 31)) = true := by decide
      simpa only [List.all_eq_true, decide_eq_true_eq] using hx
    apply beq_iff_eq.mpr
    change p.Coprime sieveProduct
    rw [sieveProduct_eq]
    exact hp.coprime_iff_not_dvd.mpr (prime_not_dvd_prod_of_lt hp _ fun x hx =>
      ⟨(hsmall x hx).1, (hsmall x hx).2.trans_lt (by omega)⟩)

private def advanceFloor : ℕ → ℕ → ℕ
  | 0, p => p
  | j + 1, p =>
    if p < 1001 && !primeLike p then advanceFloor j (p + 2) else p

private lemma advanceFloor_ge (j p : ℕ) : p ≤ advanceFloor j p := by
  induction j generalizing p with
  | zero => exact le_rfl
  | succ j ih =>
    rw [advanceFloor]
    split
    · exact (Nat.le_add_right p 2).trans (ih _)
    · exact le_rfl

private lemma advanceFloor_le (j : ℕ) {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hP : q.Prime) (hle : p ≤ q) : advanceFloor j p ≤ q := by
  induction j generalizing p with
  | zero => exact hle
  | succ j ih =>
    rw [advanceFloor]
    split
    · rename_i ht
      have hn : p ≠ q := by
        intro he
        subst q
        simp [primeLike_of_prime hP] at ht
      have hodd : Odd (p + 2) := by
        obtain ⟨a, ha⟩ := hp
        exact ⟨a + 1, by omega⟩
      exact ih hodd (oddGap hp hq (lt_of_le_of_ne hle hn))
    · exact hle

private lemma advanceFloor_odd (j : ℕ) {p : ℕ} (hp : Odd p) :
    Odd (advanceFloor j p) := by
  induction j generalizing p with
  | zero => exact hp
  | succ j ih =>
    rw [advanceFloor]
    split
    · apply ih
      obtain ⟨a, ha⟩ := hp
      exact ⟨a+1, by omega⟩
    · exact hp

private def primeFloor (p : ℕ) : ℕ := advanceFloor 16 (oddAtLeast p)

private lemma primeFloor_ge (p : ℕ) : p ≤ primeFloor p :=
  (oddAtLeast_ge p).trans (advanceFloor_ge _ _)

private lemma primeFloor_le {p q : ℕ} (hq : q.Prime) (ho : Odd q) (hle : p ≤ q) :
    primeFloor p ≤ q :=
  advanceFloor_le _ (oddAtLeast_odd _) ho hq (oddAtLeast_le hle ho)

private lemma primeFloor_odd (p : ℕ) : Odd (primeFloor p) :=
  advanceFloor_odd _ (oddAtLeast_odd _)

private def tailFloor : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | k + 1, lo =>
    let p := primeFloor lo
    let t := tailFloor k (p + 2)
    (p * t.1, (p - 1) * t.2)

private lemma sharpDen_pos (k : ℕ) {lo : ℕ} (hlo : 2 ≤ lo) :
    0 < (tailFloor k lo).2 := by
  induction k generalizing lo with
  | zero => simp [tailFloor]
  | succ k ih =>
    have hh := hlo.trans (primeFloor_ge lo)
    exact Nat.mul_pos (by omega) (ih (by omega))

private def sharpDead (k lo m T : ℕ) : Bool :=
  let B := tailFloor k lo
  decide (LIMIT ≤ m * B.1) || decide (T * B.1 ≤ 2 * m * B.2)

private lemma Rest.sharpBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    (tailFloor ps.length lo).1 ≤ numProd n ps ∧
      sigProd n ps * (tailFloor ps.length lo).2 ≤ numProd n ps * (tailFloor ps.length lo).1 := by
  induction ps generalizing lo m with
  | nil => simp [tailFloor, numProd, sigProd]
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
    simp only [List.length_cons, tailFloor]
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps *
          ((b - 1) * (tailFloor ps.length (b + 2)).2) =
        (sigma 1 (p ^ n.factorization p) * (b - 1)) * (sigProd n ps * (tailFloor ps.length (b + 2)).2) := by ring
      _ ≤ (p ^ n.factorization p * b) * (numProd n ps * (tailFloor ps.length (b + 2)).1) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps * (b * (tailFloor ps.length (b + 2)).1) := by ring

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
    (hc : a * (tailFloor ps.length lo).1 ≤ 2 * b * (tailFloor ps.length lo).2) :
    False := by
  have hTail := (h.sharpBounds (by omega : 1 ≤ lo) hlo).2
  have h1 := Nat.mul_le_mul (show sigma 1 m * b ≤ m * a from hr) hTail
  have hw : sigma 1 n * (b * (tailFloor ps.length lo).2) ≤
      n * (a * (tailFloor ps.length lo).1) := by
    rw [h.sigma_eq]
    conv_rhs => rw [h.eq_mul]
    convert h1 using 1 <;> ring
  have h2 := Nat.mul_le_mul_left n hc
  have ht := Nat.mul_lt_mul_of_pos_right P.abund (Nat.mul_pos hb (sharpDen_pos ps.length hlo₀))
  have h2' : n * (2 * b * (tailFloor ps.length lo).2) =
      2 * n * (b * (tailFloor ps.length lo).2) := by ring
  rw [h2'] at h2
  exact (not_lt_of_ge (hw.trans h2)) ht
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


-- The minimum factorization at a table row. The actual exponents are kept
-- separate so that a single interval certificate covers every larger exponent.
private def baseNumber (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun t => t.1 ^ t.2).prod

private def baseSigma (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun t => powSum t.1 t.2).prod

private inductive FactorFloor : List (ℕ × ℕ) → ℕ → Prop
  | nil : FactorFloor [] 1
  | push {fs : List (ℕ × ℕ)} {m p e a : ℕ} :
      FactorFloor fs m → p.Prime → ¬ p ∣ m → a ≤ e →
      FactorFloor ((p, a) :: fs) (m * p ^ e)

private lemma FactorFloor.min_dvd {fs : List (ℕ × ℕ)} {m : ℕ} (h : FactorFloor fs m) :
    baseNumber fs ∣ m := by
  induction h with
  | nil => exact dvd_rfl
  | @push fs m p e a _ _ _ he ih =>
    simpa [baseNumber, mul_comm] using Nat.mul_dvd_mul ih (pow_dvd_pow p he)

private lemma FactorFloor.min_sigma {fs : List (ℕ × ℕ)} {m : ℕ} (h : FactorFloor fs m) :
    sigma 1 (baseNumber fs) = baseSigma fs := by
  induction h with
  | nil => simp [baseNumber, baseSigma, isMultiplicative_sigma.map_one]
  | @push fs m p e a hf hp hfree _ ih =>
    have hc := (hp.coprime_iff_not_dvd.mpr
      (fun hd => hfree (hd.trans hf.min_dvd))).pow_left a
    change sigma 1 (p ^ a * baseNumber fs) = powSum p a * baseSigma fs
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ← powSum_eq_sigma hp, ih]

private lemma FactorFloor.three {n a : ℕ} (h : a ≤ n.factorization 3) :
    FactorFloor [(3,a)] (3 ^ n.factorization 3) := by
  simpa only [one_mul] using FactorFloor.push FactorFloor.nil Nat.prime_three
    (by decide : ¬ 3 ∣ (1 : ℕ)) h

private lemma Rest.saturated {n m : ℕ} {ps : List ℕ} {fs : List (ℕ × ℕ)}
    (P : Problem n) (h : Rest n m ps) (hf : FactorFloor fs m) (hk : 0 < ps.length)
    (ht : 2 * baseNumber fs ≤ baseSigma fs) : False := by
  have hd := hf.min_dvd.trans h.m_dvd
  have hne : ps ≠ [] := by intro he; simp [he] at hk
  have hlt := (Nat.le_of_dvd (h.m_pos P) hf.min_dvd).trans_lt (h.m_lt P hne)
  have hσ := sigma_deficient P.primitive hd hlt
  rw [hf.min_sigma] at hσ
  omega

private def baseDivs (fs : List (ℕ × ℕ)) : List ℕ :=
  let ds := fs.foldl (fun acc t =>
    acc.flatMap fun x => (List.range (t.2 + 1)).map (fun e => x * t.1 ^ e)) [1]
  insSort (ds.filter (· < baseNumber fs))

private def checkBase (fs : List (ℕ × ℕ)) (C k B : ℕ) : Bool :=
  let ds := baseDivs fs
  let ss := ds.take k
  let S := ds.sum
  strictlyInc ds &&
  ds.all (fun d => baseNumber fs % d == 0 && decide (d < baseNumber fs)) &&
  ss.all (fun d => decide (d ≤ B)) &&
  decide (2 * baseNumber fs + 3 * C ≤ 3 * S) &&
  decide (C + C ≤ ss.sum) &&
  checkBitsRange (subsetMask ss) C (ss.sum - C) &&
  checkGreedy C ss.sum (ds.drop k)

private def Extendable (C : ℕ) (A : Finset ℕ) (S₀ m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow C A D ∧
      S₀ ≤ ∑ d ∈ D, d ∧ 2 * m + 3 * C ≤ 3 * ∑ d ∈ D, d

private lemma baseSeed {fs : List (ℕ × ℕ)} {C k B : ℕ} (hchk : checkBase fs C k B = true) :
    ∃ A : Finset ℕ, (∀ d ∈ A, d ≤ B) ∧
      Covered A C ((∑ d ∈ A, d) - C) ∧ Extendable C A (baseDivs fs).sum (baseNumber fs) := by
  set ds := baseDivs fs with hds
  set ss := ds.take k with hss
  set ts := ds.drop k with hts
  simp only [checkBase, ← hds, ← hss, ← hts, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsmall⟩, hratio⟩, _⟩, hbits⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : ss ++ ts = ds := List.take_append_drop k ds
  have happ : (ss ++ ts).Nodup := hsplit.symm ▸ hnd
  have hsnd := (List.nodup_append.mp happ).1
  have htnd := (List.nodup_append.mp happ).2.1
  have hdisj : ∀ d ∈ ts, d ∉ ss.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp happ).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hsumA : ∑ d ∈ ss.toFinset, d = ss.sum := by simpa using List.sum_toFinset id hsnd
  have hsumD : ∑ d ∈ ds.toFinset, d = ds.sum := by simpa using List.sum_toFinset id hnd
  refine ⟨ss.toFinset, fun d hd => hsmall d (List.mem_toFinset.mp hd), ?_, ds.toFinset,
    ?_, ?_, hsumD.symm.le, hsumD.symm ▸ hratio⟩
  · rw [hsumA]
    intro x hlo hhi
    exact subsetSum_of_testBit hsnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_grow (by rwa [hsumA]) htnd hdisj .start

private lemma Extendable.step {C B S₀ m p : ℕ} {A : Finset ℕ}
    (hp : 0 < p) (hC : 1 ≤ C) (hbound : C + C + p * B ≤ S₀ + 1)
    (hA : ∀ d ∈ A, d ≤ B) (hm : Extendable C A S₀ m) : Extendable C A S₀ (m * p) := by
  obtain ⟨D, hD, hg, hS, hmass⟩ := hm
  have hs : ∀ d ∈ A, C + C + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have hpd := Nat.mul_le_mul_left p (hA d hd)
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id) (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, grow_union_image hp hg hg hC hs, hS.trans hSE0, ?_⟩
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
    have hc : 3 * C ≤ p * (3 * C) := by
      simpa using Nat.mul_le_mul_right (3 * C) (Nat.succ_le_of_lt hp)
    nlinarith only [hpm, hSE, hc]

private lemma Extendable.pow {C B S₀ m p : ℕ} {A : Finset ℕ}
    (hp : 0 < p) (hC : 1 ≤ C) (hbound : C + C + p * B ≤ S₀ + 1)
    (hA : ∀ d ∈ A, d ≤ B) (hm : Extendable C A S₀ m) (e : ℕ) :
    Extendable C A S₀ (m * p ^ e) := by
  induction e with
  | zero => simpa using hm
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact Extendable.step hp hC hbound hA ih

private lemma FactorFloor.grow {C B S₀ m u : ℕ} {fs : List (ℕ × ℕ)} {A : Finset ℕ}
    (h : FactorFloor fs m) (hC : 1 ≤ C) (hA : ∀ d ∈ A, d ≤ B)
    (hb : ∀ t ∈ fs, C + C + t.1 * B ≤ S₀ + 1)
    (hm : Extendable C A S₀ (baseNumber fs * u)) : Extendable C A S₀ (m * u) := by
  induction h generalizing u with
  | nil => exact hm
  | @push fs m p e a hf hp _ he ih =>
    have hbound := hb (p,a) (by simp)
    have hext := Extendable.pow hp.pos hC hbound hA hm (e - a)
    have hprod :
        baseNumber ((p,a) :: fs) * u * p ^ (e - a) = baseNumber fs * (p ^ e * u) := by
      simp only [baseNumber, List.map_cons, List.prod_cons]
      calc
        p ^ a * (List.map (fun t : ℕ × ℕ => t.1 ^ t.2) fs).prod * u * p ^ (e - a)
          = (List.map (fun t : ℕ × ℕ => t.1 ^ t.2) fs).prod * ((p ^ a * p ^ (e-a)) * u) := by ac_rfl
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le he]
    rw [hprod] at hext
    simpa only [mul_assoc] using ih (fun t ht => hb t (by simp [ht])) hext

private lemma FactorFloor.dense {C B k m : ℕ} {fs : List (ℕ × ℕ)} (h : FactorFloor fs m)
    (hC : 1 ≤ C) (hchk : checkBase fs C k B = true)
    (hb : fs.all (fun t => decide (C + C + t.1 * B ≤ (baseDivs fs).sum + 1)) = true) :
    Dense C m := by
  obtain ⟨A, hA, hcov, hext⟩ := baseSeed hchk
  have hbound : ∀ t ∈ fs, C + C + t.1 * B ≤ (baseDivs fs).sum + 1 :=
    fun t ht => of_decide_eq_true (List.all_eq_true.mp hb t ht)
  have hext' := h.grow (u := 1) hC hA hbound (by simpa only [mul_one] using hext)
  rw [mul_one] at hext'
  obtain ⟨D, hD, hg, _, hmass⟩ := hext'
  exact ⟨D, hD, hmass, hg.covered hcov⟩

private lemma Ratio.push_floor {n m p a b q : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hr : Ratio m a b) (hq : 2 ≤ q) (hle : q ≤ p) :
    Ratio (m * p ^ n.factorization p) (a * q) (b * (q - 1)) := by
  have hp := h.prime p (by simp)
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hcross : p * (q - 1) ≤ q * (p - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ p by omega]
    nlinarith only [show (q : ℤ) ≤ p by exact_mod_cast hle]
  have hs : sigma 1 (p ^ n.factorization p) * (q - 1) ≤ p ^ n.factorization p * q := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      sigma 1 (p ^ n.factorization p) * (q - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (q - 1) := by ring
      _ ≤ (p ^ n.factorization p * p) * (q - 1) :=
        Nat.mul_le_mul_right _ (sigma_prime_pow_mul_pred_lt hp _).le
      _ ≤ p ^ n.factorization p * q * (p - 1) := by
        simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
  unfold Ratio at hr ⊢
  rw [h.sigma_mul_head, powSum_eq_sigma hp]
  convert Nat.mul_le_mul hr hs using 1 <;> ring

private def barrier (k lo m a b : ℕ) : Bool :=
  let z := tailFloor k lo
  decide (LIMIT ≤ m * z.1) || decide (a * z.1 ≤ 2 * b * z.2)

private lemma barrier_sound {n m m₀ lo a b : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hr : Ratio m a b) (hb : 0 < b) (hlo₀ : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hm : m₀ ≤ m) (hc : barrier ps.length lo m₀ a b = true) : False := by
  simp only [barrier, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with hc | hc
  · have hn := (h.sharpBounds (by omega : 1 ≤ lo) hlo).1
    exact (not_le_of_gt P.size) (hc.trans (h.eq_mul ▸ Nat.mul_le_mul hm hn))
  · exact hr.excludes P h hb hlo₀ hlo hc

private def coverTest (C : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k+1, lo, m, a, b =>
    let stop := 2 * m / (3 * C)
    let p := primeFloor lo
    decide (2 ≤ stop) && barrier (k+1) stop m a b &&
      coverTest C k (p+2) (m*p) (a*p) (b*(p-1))

private lemma coverTest_sound {C n m m₀ a b lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hC : 1 ≤ C) (hd : Dense C m) (hr : Ratio m a b) (hb : 0 < b)
    (hm : m₀ ≤ m) (hl : 2 ≤ lo) (hlow : ∀ p ∈ ps, lo ≤ p)
    (hc : coverTest C ps.length lo m₀ a b = true) : Dense C n := by
  induction ps generalizing m m₀ a b lo with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    rwa [he]
  | cons p ps ih =>
    set q := primeFloor lo
    set stop := 2 * m₀ / (3 * C)
    simp only [List.length_cons, coverTest, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hp := h.prime p (by simp)
    have hodd := h.odd p (by simp)
    have hq : 2 ≤ q := hl.trans (primeFloor_ge lo)
    have hqp : q ≤ p := primeFloor_le hp hodd (hlow p (by simp))
    have hpLt : p < stop := by
      by_contra! hge
      apply barrier_sound P h hr hb hc.1.1 ?_ hm hc.1.2
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hge
      · exact hge.trans ((List.pairwise_cons.mp h.sorted).1 u hu).le
    have hstep : (p+1) * (3*C) ≤ 2*m := by
      have hp' : p + 1 ≤ 2 * m₀ / (3 * C) := by omega
      have hpos : 0 < 3 * C := by omega
      exact ((Nat.le_div_iff_mul_le hpos).mp hp').trans (Nat.mul_le_mul_left 2 hm)
    have hpPow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    exact ih h.push (hd.liftPow hp (h.free p (by simp)) hC hstep)
      (hr.push_floor h hq hqp) (Nat.mul_pos hb (by omega))
      (Nat.mul_le_mul hm (hqp.trans hpPow)) (by omega) (h.lower_next hqp) hc.2


private def minProdOne : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, lo =>
    let p := primeFloor lo
    min (p * (tailFloor k (p+2)).1 ^ 2) (p ^ 2 * minProdOne k (p+2))

private lemma Rest.sigma_head_even {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (he : n.factorization p = 1) : 2 ∣ sigma 1 (p ^ n.factorization p) := by
  rw [he, ← powSum_eq_sigma (h.prime p (by simp))]
  obtain ⟨u, hu⟩ := h.odd p (by simp)
  exact ⟨u+1, by simp [powSum]; omega⟩

private lemma Rest.squareLower {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hl : ∀ p ∈ ps, lo ≤ p) (hs : ¬ 2 ∣ sigProd n ps) :
    (tailFloor ps.length lo).1 ^ 2 ≤ numProd n ps := by
  induction ps generalizing m lo with
  | nil => simp [tailFloor, numProd]
  | cons p ps ih =>
    let q := primeFloor lo
    have hqp : q ≤ p := primeFloor_le (h.prime p (by simp)) (h.odd p (by simp)) (hl p (by simp))
    have ht : ¬ 2 ∣ sigProd n ps := by
      intro hx
      apply hs
      exact dvd_mul_of_dvd_right hx _
    have he : 2 ≤ n.factorization p := by
      have hpos := h.exp p (by simp)
      by_contra! hx
      apply hs
      exact dvd_mul_of_dvd_left (h.sigma_head_even (by omega)) _
    have hp := Nat.pow_le_pow_right (h.prime p (by simp)).pos he
    have hq := Nat.pow_le_pow_left hqp 2
    have htail := ih h.push (h.lower_next hqp) ht
    simp only [List.length_cons, tailFloor, numProd, List.map_cons, List.prod_cons, mul_pow]
    exact Nat.mul_le_mul (hq.trans hp) htail

private lemma Rest.oneLower {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hl : ∀ p ∈ ps, lo ≤ p) (hs : ¬ 4 ∣ sigProd n ps) :
    minProdOne ps.length lo ≤ numProd n ps := by
  induction ps generalizing m lo with
  | nil => simp [minProdOne, numProd]
  | cons p ps ih =>
    let q := primeFloor lo
    have hqp : q ≤ p := primeFloor_le (h.prime p (by simp)) (h.odd p (by simp)) (hl p (by simp))
    simp only [List.length_cons, minProdOne, numProd, List.map_cons, List.prod_cons]
    by_cases he : n.factorization p = 1
    · have ht : ¬ 2 ∣ sigProd n ps := by
        intro ht
        exact hs (Nat.mul_dvd_mul (h.sigma_head_even he) ht)
      have hlo := h.push.squareLower (h.lower_next hqp) ht
      rw [he, pow_one]
      exact (min_le_left _ _).trans (Nat.mul_le_mul hqp hlo)
    · have ht : ¬ 4 ∣ sigProd n ps := by
        intro hd
        exact hs (dvd_mul_of_dvd_right hd _)
      have hpos := h.exp p (by simp)
      have hp := Nat.pow_le_pow_right (h.prime p (by simp)).pos
        (show 2 ≤ n.factorization p by omega)
      have hq := Nat.pow_le_pow_left hqp 2
      exact (min_le_right _ _).trans (Nat.mul_le_mul (hq.trans hp)
        (ih h.push (h.lower_next hqp) ht))

private lemma sigma_three_cube : sigma 1 (3 ^ 3) = 40 := by
  rw [← powSum_eq_sigma Nat.prime_three]
  rfl

private lemma sigma_four_dvd {n : ℕ} {ps : List ℕ} (P : Problem n)
    (h : Rest n (3 ^ n.factorization 3) ps) (hlen : ps.length = 9)
    (hlo : ∀ p ∈ ps, 5 ≤ p) (hval : 3 ≤ n.factorization 3) : 4 ∣ sigma 1 n := by
  by_cases ha : n.factorization 3 = 3
  · rw [h.sigma_eq, ha, sigma_three_cube]
    exact dvd_mul_of_dvd_left (by decide : 4 ∣ 40) _
  · by_contra hbad
    have ht : ¬ 4 ∣ sigProd n ps := by
      intro h4
      rw [h.sigma_eq] at hbad
      exact hbad (dvd_mul_of_dvd_right h4 _)
    have hm : 81 ≤ 3 ^ n.factorization 3 :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (show 4 ≤ n.factorization 3 by omega)
    have hsize : LIMIT ≤ 81 * minProdOne 9 5 := by decide +kernel
    rw [← hlen] at hsize
    exact (not_le_of_gt P.size) (hsize.trans (h.eq_mul ▸ Nat.mul_le_mul hm (h.oneLower hlo ht)))

private def excess (n : ℕ) : ℕ := sigma 1 n - 2 * n

-- Mode zero is prime to five, mode one has exact three-adic exponent three
-- and includes five, and mode two includes five and has valuation at least four.
private def holes (mode : ℕ) : List ℕ :=
  if mode = 0 then [2, 6, 14, 18, 22, 26, 34, 38, 42, 46, 54, 58, 62]
  else if mode = 1 then [] else [2, 22, 26, 34, 38]

private def goodMod (mode E : ℕ) : Bool :=
  if mode = 1 then E % 20 == 10 else E % 4 == 2

private lemma goodMod_four {mode n : ℕ} (hn : mode ≠ 1) (P : Problem n) (ho : Odd n)
    (hc : 4 ∣ sigma 1 n) : goodMod mode (excess n) = true := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨v, hv⟩ := ho
  have ha := P.abund
  simp only [goodMod, if_neg hn, beq_iff_eq, excess]
  omega

private lemma goodMod_twenty {n : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (h : Rest n (3 ^ n.factorization 3) ps) (hk : n.factorization 3 = 3)
    (h5 : 5 ∣ n) : goodMod 1 (excess n) = true := by
  have h20 : 20 ∣ sigma 1 n := by
    rw [h.sigma_eq, hk, sigma_three_cube]
    exact dvd_mul_of_dvd_left (by decide : 20 ∣ 40) _
  obtain ⟨u, hu⟩ := h20
  obtain ⟨v, hv⟩ := h5
  obtain ⟨w, hw⟩ := ho
  have ha := P.abund
  change (excess n % 20 == 10) = true
  apply beq_iff_eq.mpr
  unfold excess
  omega

private def checkSmall (fs : List (ℕ × ℕ)) (C mode : ℕ) : Bool :=
  let bits := subsetMask ((baseDivs fs).filter (fun d => decide (d < C)))
  (List.range C).all (fun E => !goodMod mode E || decide (E ∈ holes mode) || bits.testBit E)

private lemma checkSmall_sound {n C k B mode : ℕ} {fs : List (ℕ × ℕ)}
    (P : Problem n) (hbase : baseNumber fs ∣ n)
    (hchk : checkBase fs C k B = true) (hsm : checkSmall fs C mode = true)
    (hmod : goodMod mode (excess n) = true) (hlt : excess n < C) :
    n.Pseudoperfect ∨ excess n ∈ holes mode := by
  by_cases hm : excess n ∈ holes mode
  · exact Or.inr hm
  apply Or.inl
  have hb := List.all_eq_true.mp hsm (excess n) (List.mem_range.mpr hlt)
  simp only [hmod, Bool.not_true, hm, decide_false, Bool.false_or] at hb
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hinc, hdiv⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hchk
  have hnd := (strictlyInc_nodup hinc).filter (fun d => decide (d < C))
  obtain ⟨D, hD, hsum⟩ := subsetSum_of_testBit hnd hb
  apply pseudoperfect_of_excess_subset P.abundant (t := D) ?_ hsum
  intro d hd
  have hrow := hdiv d (List.mem_filter.mp (List.mem_toFinset.mp (hD hd))).1
  exact Nat.mem_properDivisors.mpr
    ⟨(Nat.dvd_of_mod_eq_zero hrow.1).trans hbase, hrow.2.trans_le (Nat.le_of_dvd P.abundant.pos hbase)⟩

private lemma Ratio.three_exact {e : ℕ} (he : e = 3) : Ratio (3 ^ e) 40 27 := by
  subst e
  unfold Ratio
  rw [sigma_three_cube]
  decide

private lemma Ratio.three_cap (e : ℕ) : Ratio (3 ^ e) 3 2 :=
  (sigma_prime_pow_mul_pred_lt Nat.prime_three e).le

private lemma Ratio.push_one {n m p a b : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hr : Ratio m a b) (he : n.factorization p = 1) :
    Ratio (m * p ^ n.factorization p) (a * (p+1)) (b*p) := by
  unfold Ratio at hr ⊢
  rw [h.sigma_mul_head, he, pow_one]
  simp only [powSum, one_mul]
  convert Nat.mul_le_mul_right (p * (p+1)) hr using 1 <;> ring


-- Split rows have a checked pivot. The first child fixes the pivot as the
-- next prime. The second child treats larger next primes with the same
-- prefix. Stop rows use a size or abundancy bound, not a prime enumeration.
private inductive Cert
  | stop
  | sat
  | seed (C k B : ℕ)
  | split (p : ℕ) (here later : Cert)

private def verify : Cert → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .stop, fs, k, lo, a, b, _ => barrier k lo (baseNumber fs) a b
  | .sat, fs, k, _, _, _, _ => decide (0 < k) && decide (2 * baseNumber fs ≤ baseSigma fs)
  | .seed C cnt B, fs, k, lo, a, b, mode =>
    decide (1 ≤ C) && checkBase fs C cnt B &&
      fs.all (fun t => decide (C + C + t.1 * B ≤ (baseDivs fs).sum + 1)) &&
      coverTest C k lo (baseNumber fs) a b && checkSmall fs C mode
  | .split p c1 c2, fs, k+1, lo, a, b, mode =>
    (p == primeFloor lo) && verify c1 ((p,1)::fs) k (p+2) (a*p) (b*(p-1)) mode &&
      verify c2 fs (k+1) (p+2) a b mode
  | .split _ _ _, _, 0, _, _, _, _ => false

private lemma verify_sound {n m a b lo mode : ℕ} {fs : List (ℕ × ℕ)} {ps : List ℕ}
    (P : Problem n) (h : Rest n m ps) (hf : FactorFloor fs m)
    (hr : Ratio m a b) (hb : 0 < b) (hl : 2 ≤ lo) (hlo : ∀ q ∈ ps, lo ≤ q)
    (ha : 1 ≤ n.factorization 3) (hmod : goodMod mode (excess n) = true)
    (c : Cert) (hc : verify c fs ps.length lo a b mode = true) :
    n.Pseudoperfect ∨ excess n ∈ holes mode := by
  induction c generalizing m a b lo fs ps with
  | stop =>
    exact (barrier_sound P h hr hb hl hlo (Nat.le_of_dvd (h.m_pos P) hf.min_dvd) hc).elim
  | sat =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact (h.saturated P hf hc.1 hc.2).elim
  | seed C k B =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hC, hs⟩, hg⟩, ht⟩, hsm⟩ := hc
    by_cases hex : C ≤ excess n
    · exact Or.inl ((coverTest_sound P h hC (hf.dense hC hs hg) hr hb
        (Nat.le_of_dvd (h.m_pos P) hf.min_dvd) hl hlo ht).toPseudo P ha hex)
    · exact checkSmall_sound P (hf.min_dvd.trans h.m_dvd) hs hsm hmod (by omega)
  | split p c1 c2 ih1 ih2 =>
    cases ps with
    | nil => simp [verify] at hc
    | cons q qs =>
      simp only [List.length_cons, verify, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hp, hhere⟩, hlater⟩ := hc
      have hprime := h.prime q (by simp)
      have hodd := h.odd q (by simp)
      have hpq : p ≤ q := hp ▸ primeFloor_le hprime hodd (hlo q (by simp))
      have hpl : 2 ≤ p := hp ▸ hl.trans (primeFloor_ge lo)
      by_cases he : q = p
      · subst q
        exact ih1 h.push (.push hf hprime (h.free p (by simp)) (h.exp p (by simp)))
          (hr.push h) (Nat.mul_pos hb (by omega)) (by omega) (h.lower_next le_rfl) hhere
      · have hnext : p+2 ≤ q := oddGap (hp ▸ primeFloor_odd lo) hodd (by omega)
        refine ih2 h hf hr hb (by omega) ?_ hlater
        intro r hmem
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact hnext
        · exact hnext.trans ((List.pairwise_cons.mp h.sorted).1 r hm).le


private def row1 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row1_ok : verify row1 [(7,1), (5,1), (3,3)] 7 9 1680 810 1 = true := by
  decide +kernel

private def row3 : Cert :=
  .split 13 (.sat) (.split 17 (.sat) (.split 19 (.sat) (.split 23 (.sat) (.split 29 (.sat) (.split 31 (.sat) (.split 37 (.seed 66 10 45) (.split 41 (.seed 66 10 45) (.split 43 (.seed 66 10 45) (.split 47 (.seed 66 10 47) (.split 53 (.seed 66 10 53) (.split 59 (.seed 66 10 55) (.split 61 (.seed 66 10 55) (.split 67 (.seed 66 10 55) (.split 71 (.seed 66 10 55) (.split 73 (.seed 66 10 55) (.split 79 (.seed 66 11 79) (.split 83 (.seed 66 11 83) (.split 89 (.seed 66 11 89) (.split 97 (.seed 66 11 97) (.split 101 (.seed 66 11 99) (.split 103 (.seed 66 11 99) (.split 107 (.seed 66 11 99) (.split 109 (.seed 66 11 99) (.split 113 (.seed 66 11 99) (.split 127 (.seed 66 11 99) (.split 131 (.seed 66 11 99) (.split 137 (.seed 66 11 99) (.split 139 (.seed 66 11 99) (.split 149 (.seed 66 11 99) (.split 151 (.seed 66 11 99) (.split 157 (.seed 66 11 99) (.split 163 (.seed 66 11 99) (.split 167 (.seed 66 11 99) (.split 173 (.seed 66 11 99) (.split 179 (.seed 66 11 99) (.split 181 (.seed 66 11 99) (.split 191 (.seed 66 11 99) (.split 193 (.seed 66 11 99) (.split 197 (.seed 66 11 99) (.split 199 (.seed 66 11 99) (.split 211 (.seed 66 11 99) (.split 223 (.seed 66 11 99) (.split 227 (.seed 66 11 99) (.split 229 (.seed 66 11 99) (.split 233 (.seed 66 11 99) (.split 239 (.seed 66 11 99) (.split 241 (.seed 66 11 99) (.split 251 (.seed 66 11 99) (.split 257 (.seed 66 11 99) (.split 263 (.seed 66 11 99) (.split 269 (.seed 66 11 99) (.split 271 (.seed 66 11 99) (.split 277 (.seed 66 11 99) (.split 281 (.seed 66 11 99) (.split 283 (.seed 66 11 99) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row3_ok : verify row3 [(11,1), (5,1), (3,3)] 7 13 2640 1350 1 = true := by
  decide +kernel

private def row5 : Cert :=
  .split 17 (.sat) (.split 19 (.sat) (.split 23 (.split 29 (.sat) (.split 31 (.sat) (.split 37 (.sat) (.split 41 (.sat) (.split 43 (.sat) (.split 47 (.sat) (.split 53 (.sat) (.split 59 (.sat) (.split 61 (.sat) (.split 67 (.sat) (.split 71 (.sat) (.split 73 (.sat) (.split 79 (.sat) (.split 83 (.sat) (.split 89 (.sat) (.split 97 (.sat) (.split 101 (.sat) (.split 103 (.sat) (.split 107 (.sat) (.split 109 (.sat) (.split 113 (.sat) (.split 127 (.sat) (.split 131 (.sat) (.split 137 (.sat) (.split 139 (.sat) (.split 149 (.sat) (.split 151 (.sat) (.split 157 (.sat) (.split 163 (.sat) (.split 167 (.sat) (.split 173 (.sat) (.split 179 (.sat) (.split 181 (.sat) (.split 191 (.sat) (.split 193 (.sat) (.split 197 (.sat) (.split 199 (.sat) (.split 211 (.sat) (.split 223 (.sat) (.split 227 (.sat) (.split 229 (.sat) (.split 233 (.sat) (.split 239 (.sat) (.split 241 (.sat) (.split 251 (.sat) (.split 257 (.sat) (.split 263 (.sat) (.split 269 (.sat) (.split 271 (.sat) (.split 277 (.sat) (.split 281 (.sat) (.split 283 (.sat) (.split 293 (.sat) (.split 307 (.sat) (.split 311 (.sat) (.split 313 (.sat) (.split 317 (.sat) (.split 331 (.sat) (.split 337 (.sat) (.split 347 (.sat) (.split 349 (.sat) (.split 353 (.sat) (.split 359 (.sat) (.split 367 (.sat) (.split 373 (.sat) (.split 379 (.sat) (.split 383 (.sat) (.split 389 (.sat) (.split 397 (.sat) (.split 401 (.sat) (.split 409 (.sat) (.split 419 (.sat) (.split 421 (.sat) (.split 431 (.sat) (.split 433 (.sat) (.split 439 (.sat) (.split 443 (.sat) (.split 449 (.sat) (.split 457 (.sat) (.split 461 (.sat) (.split 463 (.sat) (.split 467 (.sat) (.split 479 (.sat) (.split 487 (.sat) (.split 491 (.sat) (.split 499 (.sat) (.split 503 (.sat) (.split 509 (.sat) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (.split 29 (.seed 66 11 65) (.split 31 (.seed 66 11 65) (.split 37 (.seed 66 11 65) (.split 41 (.seed 66 10 45) (.split 43 (.seed 66 10 45) (.split 47 (.seed 66 10 47) (.split 53 (.seed 66 10 53) (.split 59 (.seed 66 10 59) (.split 61 (.seed 66 10 61) (.split 67 (.seed 66 10 65) (.split 71 (.seed 66 10 65) (.split 73 (.seed 66 10 65) (.split 79 (.seed 66 10 65) (.split 83 (.seed 66 10 65) (.split 89 (.seed 66 10 65) (.split 97 (.seed 66 11 97) (.split 101 (.seed 66 11 101) (.split 103 (.seed 66 11 103) (.split 107 (.seed 66 11 107) (.split 109 (.seed 66 11 109) (.split 113 (.seed 66 11 113) (.split 127 (.seed 66 11 117) (.split 131 (.seed 66 11 117) (.split 137 (.seed 66 11 117) (.split 139 (.seed 66 11 117) (.split 149 (.seed 66 11 117) (.split 151 (.seed 66 11 117) (.split 157 (.seed 66 11 117) (.split 163 (.seed 66 11 117) (.split 167 (.seed 66 11 117) (.stop)))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row5_ok : verify row5 [(13,1), (5,1), (3,3)] 7 15 3120 1620 1 = true := by
  decide +kernel

private def row9 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row9_ok : verify row9 [(23,1), (19,1), (17,1), (5,1), (3,3)] 5 25 1782960 855360 1 = true := by
  decide +kernel

private def row11 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row11_ok : verify row11 [(29,1), (19,1), (17,1), (5,1), (3,3)] 5 31 2248080 1088640 1 = true := by
  decide +kernel

private def row13 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row13_ok : verify row13 [(31,1), (19,1), (17,1), (5,1), (3,3)] 5 33 2403120 1166400 1 = true := by
  decide +kernel

private def row15 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row15_ok : verify row15 [(37,1), (19,1), (17,1), (5,1), (3,3)] 5 39 2868240 1399680 1 = true := by
  decide +kernel

private def row17 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row17_ok : verify row17 [(41,1), (19,1), (17,1), (5,1), (3,3)] 5 43 3178320 1555200 1 = true := by
  decide +kernel

private def row19 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row19_ok : verify row19 [(43,1), (19,1), (17,1), (5,1), (3,3)] 5 45 3333360 1632960 1 = true := by
  decide +kernel

private def row21 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row21_ok : verify row21 [(47,1), (19,1), (17,1), (5,1), (3,3)] 5 49 3643440 1788480 1 = true := by
  decide +kernel

private def row23 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row23_ok : verify row23 [(53,1), (19,1), (17,1), (5,1), (3,3)] 5 55 4108560 2021760 1 = true := by
  decide +kernel

private def row25 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row25_ok : verify row25 [(59,1), (19,1), (17,1), (5,1), (3,3)] 5 61 4573680 2255040 1 = true := by
  decide +kernel

private def row27 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row27_ok : verify row27 [(61,1), (19,1), (17,1), (5,1), (3,3)] 5 63 4728720 2332800 1 = true := by
  decide +kernel

private def row29 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row29_ok : verify row29 [(67,1), (19,1), (17,1), (5,1), (3,3)] 5 69 5193840 2566080 1 = true := by
  decide +kernel

private def row31 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row31_ok : verify row31 [(71,1), (19,1), (17,1), (5,1), (3,3)] 5 73 5503920 2721600 1 = true := by
  decide +kernel

private def row33 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row33_ok : verify row33 [(73,1), (19,1), (17,1), (5,1), (3,3)] 5 75 5658960 2799360 1 = true := by
  decide +kernel

private def row35 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row35_ok : verify row35 [(79,1), (19,1), (17,1), (5,1), (3,3)] 5 81 6124080 3032640 1 = true := by
  decide +kernel

private def row37 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row37_ok : verify row37 [(83,1), (19,1), (17,1), (5,1), (3,3)] 5 85 6434160 3188160 1 = true := by
  decide +kernel

private def row39 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row39_ok : verify row39 [(89,1), (19,1), (17,1), (5,1), (3,3)] 5 91 6899280 3421440 1 = true := by
  decide +kernel

private def row41 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row41_ok : verify row41 [(97,1), (19,1), (17,1), (5,1), (3,3)] 5 99 7519440 3732480 1 = true := by
  decide +kernel

private def row43 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row43_ok : verify row43 [(101,1), (19,1), (17,1), (5,1), (3,3)] 5 103 7829520 3888000 1 = true := by
  decide +kernel

private def row45 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row45_ok : verify row45 [(103,1), (19,1), (17,1), (5,1), (3,3)] 5 105 7984560 3965760 1 = true := by
  decide +kernel

private def row47 : Cert :=
  .seed 66 10 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row47_ok : verify row47 [(107,1), (19,1), (17,1), (5,1), (3,3)] 5 109 8294640 4121280 1 = true := by
  decide +kernel

private def row49 : Cert :=
  .seed 66 10 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row49_ok : verify row49 [(109,1), (19,1), (17,1), (5,1), (3,3)] 5 111 8449680 4199040 1 = true := by
  decide +kernel

private def row51 : Cert :=
  .seed 66 10 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row51_ok : verify row51 [(113,1), (19,1), (17,1), (5,1), (3,3)] 5 115 8759760 4354560 1 = true := by
  decide +kernel

private def row53 : Cert :=
  .seed 66 10 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row53_ok : verify row53 [(127,1), (19,1), (17,1), (5,1), (3,3)] 5 129 9845040 4898880 1 = true := by
  decide +kernel

private def row55 : Cert :=
  .seed 66 10 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row55_ok : verify row55 [(131,1), (19,1), (17,1), (5,1), (3,3)] 5 133 10155120 5054400 1 = true := by
  decide +kernel

private def row57 : Cert :=
  .seed 66 10 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row57_ok : verify row57 [(137,1), (19,1), (17,1), (5,1), (3,3)] 5 139 10620240 5287680 1 = true := by
  decide +kernel

private def row58 : Cert :=
  .split 139 (.seed 66 10 51) (.split 149 (.seed 66 10 51) (.split 151 (.seed 66 10 51) (.split 157 (.seed 66 10 51) (.split 163 (.seed 66 10 51) (.split 167 (.seed 66 10 51) (.split 173 (.seed 66 10 51) (.split 179 (.seed 66 10 51) (.split 181 (.seed 66 10 51) (.split 191 (.seed 66 10 51) (.split 193 (.seed 66 10 51) (.split 197 (.seed 66 10 51) (.split 199 (.seed 66 10 51) (.split 211 (.seed 66 10 51) (.split 223 (.seed 66 10 51) (.split 227 (.seed 66 10 51) (.split 229 (.seed 66 10 51) (.split 233 (.seed 66 10 51) (.split 239 (.seed 66 10 51) (.split 241 (.seed 66 10 51) (.split 251 (.seed 66 10 51) (.split 257 (.seed 66 10 51) (.split 263 (.seed 66 10 51) (.split 269 (.seed 66 10 51) (.split 271 (.seed 66 10 51) (.split 277 (.seed 66 10 51) (.split 281 (.seed 66 10 51) (.split 283 (.seed 66 10 51) (.split 293 (.seed 66 10 51) (.split 307 (.seed 66 10 51) (.split 311 (.seed 66 10 51) (.split 313 (.seed 66 10 51) (.split 317 (.seed 66 10 51) (.split 331 (.seed 66 10 51) (.split 337 (.seed 66 10 51) (.split 347 (.seed 66 10 51) (.split 349 (.seed 66 10 51) (.split 353 (.seed 66 10 51) (.split 359 (.seed 66 10 51) (.split 367 (.seed 66 10 51) (.split 373 (.seed 66 10 51) (.split 379 (.seed 66 10 51) (.split 383 (.seed 66 10 51) (.split 389 (.seed 66 10 51) (.split 397 (.seed 66 10 51) (.split 401 (.seed 66 10 51) (.split 409 (.seed 66 10 51) (.split 419 (.seed 66 10 51) (.split 421 (.seed 66 10 51) (.split 431 (.seed 66 10 51) (.split 433 (.seed 66 10 51) (.split 439 (.seed 66 10 51) (.split 443 (.seed 66 10 51) (.split 449 (.seed 66 10 51) (.split 457 (.seed 66 10 51) (.split 461 (.seed 66 10 51) (.split 463 (.seed 66 10 51) (.split 467 (.seed 66 10 51) (.split 479 (.seed 66 10 51) (.split 487 (.seed 66 10 51) (.split 491 (.seed 66 10 51) (.split 499 (.seed 66 10 51) (.split 503 (.seed 66 10 51) (.split 509 (.seed 66 10 51) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row58_ok : verify row58 [(19,1), (17,1), (5,1), (3,3)] 6 139 77520 38880 1 = true := by
  decide +kernel

private def row56 : Cert := .split 137 row57 row58

private lemma row56_ok : verify row56 [(19,1), (17,1), (5,1), (3,3)] 6 133 77520 38880 1 = true := by
  change ((137 == primeFloor 133) && verify row57 [(137,1), (19,1), (17,1), (5,1), (3,3)] 5 139 10620240 5287680 1 &&
    verify row58 [(19,1), (17,1), (5,1), (3,3)] 6 139 77520 38880 1) = true
  rw [row57_ok, row58_ok]
  rfl

private def row54 : Cert := .split 131 row55 row56

private lemma row54_ok : verify row54 [(19,1), (17,1), (5,1), (3,3)] 6 129 77520 38880 1 = true := by
  change ((131 == primeFloor 129) && verify row55 [(131,1), (19,1), (17,1), (5,1), (3,3)] 5 133 10155120 5054400 1 &&
    verify row56 [(19,1), (17,1), (5,1), (3,3)] 6 133 77520 38880 1) = true
  rw [row55_ok, row56_ok]
  rfl

private def row52 : Cert := .split 127 row53 row54

private lemma row52_ok : verify row52 [(19,1), (17,1), (5,1), (3,3)] 6 115 77520 38880 1 = true := by
  change ((127 == primeFloor 115) && verify row53 [(127,1), (19,1), (17,1), (5,1), (3,3)] 5 129 9845040 4898880 1 &&
    verify row54 [(19,1), (17,1), (5,1), (3,3)] 6 129 77520 38880 1) = true
  rw [row53_ok, row54_ok]
  rfl

private def row50 : Cert := .split 113 row51 row52

private lemma row50_ok : verify row50 [(19,1), (17,1), (5,1), (3,3)] 6 111 77520 38880 1 = true := by
  change ((113 == primeFloor 111) && verify row51 [(113,1), (19,1), (17,1), (5,1), (3,3)] 5 115 8759760 4354560 1 &&
    verify row52 [(19,1), (17,1), (5,1), (3,3)] 6 115 77520 38880 1) = true
  rw [row51_ok, row52_ok]
  rfl

private def row48 : Cert := .split 109 row49 row50

private lemma row48_ok : verify row48 [(19,1), (17,1), (5,1), (3,3)] 6 109 77520 38880 1 = true := by
  change ((109 == primeFloor 109) && verify row49 [(109,1), (19,1), (17,1), (5,1), (3,3)] 5 111 8449680 4199040 1 &&
    verify row50 [(19,1), (17,1), (5,1), (3,3)] 6 111 77520 38880 1) = true
  rw [row49_ok, row50_ok]
  rfl

private def row46 : Cert := .split 107 row47 row48

private lemma row46_ok : verify row46 [(19,1), (17,1), (5,1), (3,3)] 6 105 77520 38880 1 = true := by
  change ((107 == primeFloor 105) && verify row47 [(107,1), (19,1), (17,1), (5,1), (3,3)] 5 109 8294640 4121280 1 &&
    verify row48 [(19,1), (17,1), (5,1), (3,3)] 6 109 77520 38880 1) = true
  rw [row47_ok, row48_ok]
  rfl

private def row44 : Cert := .split 103 row45 row46

private lemma row44_ok : verify row44 [(19,1), (17,1), (5,1), (3,3)] 6 103 77520 38880 1 = true := by
  change ((103 == primeFloor 103) && verify row45 [(103,1), (19,1), (17,1), (5,1), (3,3)] 5 105 7984560 3965760 1 &&
    verify row46 [(19,1), (17,1), (5,1), (3,3)] 6 105 77520 38880 1) = true
  rw [row45_ok, row46_ok]
  rfl

private def row42 : Cert := .split 101 row43 row44

private lemma row42_ok : verify row42 [(19,1), (17,1), (5,1), (3,3)] 6 99 77520 38880 1 = true := by
  change ((101 == primeFloor 99) && verify row43 [(101,1), (19,1), (17,1), (5,1), (3,3)] 5 103 7829520 3888000 1 &&
    verify row44 [(19,1), (17,1), (5,1), (3,3)] 6 103 77520 38880 1) = true
  rw [row43_ok, row44_ok]
  rfl

private def row40 : Cert := .split 97 row41 row42

private lemma row40_ok : verify row40 [(19,1), (17,1), (5,1), (3,3)] 6 91 77520 38880 1 = true := by
  change ((97 == primeFloor 91) && verify row41 [(97,1), (19,1), (17,1), (5,1), (3,3)] 5 99 7519440 3732480 1 &&
    verify row42 [(19,1), (17,1), (5,1), (3,3)] 6 99 77520 38880 1) = true
  rw [row41_ok, row42_ok]
  rfl

private def row38 : Cert := .split 89 row39 row40

private lemma row38_ok : verify row38 [(19,1), (17,1), (5,1), (3,3)] 6 85 77520 38880 1 = true := by
  change ((89 == primeFloor 85) && verify row39 [(89,1), (19,1), (17,1), (5,1), (3,3)] 5 91 6899280 3421440 1 &&
    verify row40 [(19,1), (17,1), (5,1), (3,3)] 6 91 77520 38880 1) = true
  rw [row39_ok, row40_ok]
  rfl

private def row36 : Cert := .split 83 row37 row38

private lemma row36_ok : verify row36 [(19,1), (17,1), (5,1), (3,3)] 6 81 77520 38880 1 = true := by
  change ((83 == primeFloor 81) && verify row37 [(83,1), (19,1), (17,1), (5,1), (3,3)] 5 85 6434160 3188160 1 &&
    verify row38 [(19,1), (17,1), (5,1), (3,3)] 6 85 77520 38880 1) = true
  rw [row37_ok, row38_ok]
  rfl

private def row34 : Cert := .split 79 row35 row36

private lemma row34_ok : verify row34 [(19,1), (17,1), (5,1), (3,3)] 6 75 77520 38880 1 = true := by
  change ((79 == primeFloor 75) && verify row35 [(79,1), (19,1), (17,1), (5,1), (3,3)] 5 81 6124080 3032640 1 &&
    verify row36 [(19,1), (17,1), (5,1), (3,3)] 6 81 77520 38880 1) = true
  rw [row35_ok, row36_ok]
  rfl

private def row32 : Cert := .split 73 row33 row34

private lemma row32_ok : verify row32 [(19,1), (17,1), (5,1), (3,3)] 6 73 77520 38880 1 = true := by
  change ((73 == primeFloor 73) && verify row33 [(73,1), (19,1), (17,1), (5,1), (3,3)] 5 75 5658960 2799360 1 &&
    verify row34 [(19,1), (17,1), (5,1), (3,3)] 6 75 77520 38880 1) = true
  rw [row33_ok, row34_ok]
  rfl

private def row30 : Cert := .split 71 row31 row32

private lemma row30_ok : verify row30 [(19,1), (17,1), (5,1), (3,3)] 6 69 77520 38880 1 = true := by
  change ((71 == primeFloor 69) && verify row31 [(71,1), (19,1), (17,1), (5,1), (3,3)] 5 73 5503920 2721600 1 &&
    verify row32 [(19,1), (17,1), (5,1), (3,3)] 6 73 77520 38880 1) = true
  rw [row31_ok, row32_ok]
  rfl

private def row28 : Cert := .split 67 row29 row30

private lemma row28_ok : verify row28 [(19,1), (17,1), (5,1), (3,3)] 6 63 77520 38880 1 = true := by
  change ((67 == primeFloor 63) && verify row29 [(67,1), (19,1), (17,1), (5,1), (3,3)] 5 69 5193840 2566080 1 &&
    verify row30 [(19,1), (17,1), (5,1), (3,3)] 6 69 77520 38880 1) = true
  rw [row29_ok, row30_ok]
  rfl

private def row26 : Cert := .split 61 row27 row28

private lemma row26_ok : verify row26 [(19,1), (17,1), (5,1), (3,3)] 6 61 77520 38880 1 = true := by
  change ((61 == primeFloor 61) && verify row27 [(61,1), (19,1), (17,1), (5,1), (3,3)] 5 63 4728720 2332800 1 &&
    verify row28 [(19,1), (17,1), (5,1), (3,3)] 6 63 77520 38880 1) = true
  rw [row27_ok, row28_ok]
  rfl

private def row24 : Cert := .split 59 row25 row26

private lemma row24_ok : verify row24 [(19,1), (17,1), (5,1), (3,3)] 6 55 77520 38880 1 = true := by
  change ((59 == primeFloor 55) && verify row25 [(59,1), (19,1), (17,1), (5,1), (3,3)] 5 61 4573680 2255040 1 &&
    verify row26 [(19,1), (17,1), (5,1), (3,3)] 6 61 77520 38880 1) = true
  rw [row25_ok, row26_ok]
  rfl

private def row22 : Cert := .split 53 row23 row24

private lemma row22_ok : verify row22 [(19,1), (17,1), (5,1), (3,3)] 6 49 77520 38880 1 = true := by
  change ((53 == primeFloor 49) && verify row23 [(53,1), (19,1), (17,1), (5,1), (3,3)] 5 55 4108560 2021760 1 &&
    verify row24 [(19,1), (17,1), (5,1), (3,3)] 6 55 77520 38880 1) = true
  rw [row23_ok, row24_ok]
  rfl

private def row20 : Cert := .split 47 row21 row22

private lemma row20_ok : verify row20 [(19,1), (17,1), (5,1), (3,3)] 6 45 77520 38880 1 = true := by
  change ((47 == primeFloor 45) && verify row21 [(47,1), (19,1), (17,1), (5,1), (3,3)] 5 49 3643440 1788480 1 &&
    verify row22 [(19,1), (17,1), (5,1), (3,3)] 6 49 77520 38880 1) = true
  rw [row21_ok, row22_ok]
  rfl

private def row18 : Cert := .split 43 row19 row20

private lemma row18_ok : verify row18 [(19,1), (17,1), (5,1), (3,3)] 6 43 77520 38880 1 = true := by
  change ((43 == primeFloor 43) && verify row19 [(43,1), (19,1), (17,1), (5,1), (3,3)] 5 45 3333360 1632960 1 &&
    verify row20 [(19,1), (17,1), (5,1), (3,3)] 6 45 77520 38880 1) = true
  rw [row19_ok, row20_ok]
  rfl

private def row16 : Cert := .split 41 row17 row18

private lemma row16_ok : verify row16 [(19,1), (17,1), (5,1), (3,3)] 6 39 77520 38880 1 = true := by
  change ((41 == primeFloor 39) && verify row17 [(41,1), (19,1), (17,1), (5,1), (3,3)] 5 43 3178320 1555200 1 &&
    verify row18 [(19,1), (17,1), (5,1), (3,3)] 6 43 77520 38880 1) = true
  rw [row17_ok, row18_ok]
  rfl

private def row14 : Cert := .split 37 row15 row16

private lemma row14_ok : verify row14 [(19,1), (17,1), (5,1), (3,3)] 6 33 77520 38880 1 = true := by
  change ((37 == primeFloor 33) && verify row15 [(37,1), (19,1), (17,1), (5,1), (3,3)] 5 39 2868240 1399680 1 &&
    verify row16 [(19,1), (17,1), (5,1), (3,3)] 6 39 77520 38880 1) = true
  rw [row15_ok, row16_ok]
  rfl

private def row12 : Cert := .split 31 row13 row14

private lemma row12_ok : verify row12 [(19,1), (17,1), (5,1), (3,3)] 6 31 77520 38880 1 = true := by
  change ((31 == primeFloor 31) && verify row13 [(31,1), (19,1), (17,1), (5,1), (3,3)] 5 33 2403120 1166400 1 &&
    verify row14 [(19,1), (17,1), (5,1), (3,3)] 6 33 77520 38880 1) = true
  rw [row13_ok, row14_ok]
  rfl

private def row10 : Cert := .split 29 row11 row12

private lemma row10_ok : verify row10 [(19,1), (17,1), (5,1), (3,3)] 6 25 77520 38880 1 = true := by
  change ((29 == primeFloor 25) && verify row11 [(29,1), (19,1), (17,1), (5,1), (3,3)] 5 31 2248080 1088640 1 &&
    verify row12 [(19,1), (17,1), (5,1), (3,3)] 6 31 77520 38880 1) = true
  rw [row11_ok, row12_ok]
  rfl

private def row8 : Cert := .split 23 row9 row10

private lemma row8_ok : verify row8 [(19,1), (17,1), (5,1), (3,3)] 6 21 77520 38880 1 = true := by
  change ((23 == primeFloor 21) && verify row9 [(23,1), (19,1), (17,1), (5,1), (3,3)] 5 25 1782960 855360 1 &&
    verify row10 [(19,1), (17,1), (5,1), (3,3)] 6 25 77520 38880 1) = true
  rw [row9_ok, row10_ok]
  rfl

private def row59 : Cert :=
  .split 23 (.seed 66 11 69) (.split 29 (.seed 66 11 85) (.split 31 (.seed 66 11 85) (.split 37 (.seed 66 11 85) (.split 41 (.seed 66 11 85) (.split 43 (.seed 66 10 51) (.split 47 (.seed 66 10 51) (.split 53 (.seed 66 10 53) (.split 59 (.seed 66 10 59) (.split 61 (.seed 66 10 61) (.split 67 (.seed 66 10 67) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 79) (.split 83 (.seed 66 10 83) (.split 89 (.seed 66 10 85) (.split 97 (.seed 66 10 85) (.split 101 (.seed 66 10 85) (.split 103 (.seed 66 10 85) (.split 107 (.seed 66 10 85) (.stop))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row59_ok : verify row59 [(17,1), (5,1), (3,3)] 7 21 4080 2160 1 = true := by
  decide +kernel

private def row7 : Cert := .split 19 row8 row59

private lemma row7_ok : verify row7 [(17,1), (5,1), (3,3)] 7 19 4080 2160 1 = true := by
  change ((19 == primeFloor 19) && verify row8 [(19,1), (17,1), (5,1), (3,3)] 6 21 77520 38880 1 &&
    verify row59 [(17,1), (5,1), (3,3)] 7 21 4080 2160 1) = true
  rw [row8_ok, row59_ok]
  rfl

private def row61 : Cert :=
  .split 23 (.seed 66 10 57) (.split 29 (.seed 66 11 87) (.split 31 (.seed 66 11 93) (.split 37 (.seed 66 11 95) (.split 41 (.seed 66 11 95) (.split 43 (.seed 66 11 95) (.split 47 (.seed 66 10 57) (.split 53 (.seed 66 10 57) (.split 59 (.seed 66 10 59) (.split 61 (.seed 66 10 61) (.split 67 (.seed 66 10 67) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 79) (.split 83 (.seed 66 10 83) (.split 89 (.seed 66 10 89) (.split 97 (.seed 66 10 95) (.stop)))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row61_ok : verify row61 [(19,1), (5,1), (3,3)] 7 21 4560 2430 1 = true := by
  decide +kernel

private def row62 : Cert :=
  .split 23 (.split 29 (.seed 66 10 69) (.split 31 (.seed 66 10 69) (.split 37 (.seed 66 11 111) (.split 41 (.seed 66 11 115) (.split 43 (.seed 66 11 115) (.split 47 (.seed 66 11 115) (.split 53 (.seed 66 10 69) (.split 59 (.seed 66 10 69) (.split 61 (.seed 66 10 69) (.split 67 (.seed 66 10 69) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 79) (.stop)))))))))))))) (.split 29 (.split 31 (.seed 66 10 87) (.split 37 (.seed 66 10 87) (.split 41 (.seed 95 11 123) (.split 43 (.seed 66 10 87) (.split 47 (.seed 66 10 87) (.split 53 (.seed 66 10 87) (.split 59 (.seed 66 10 87) (.split 61 (.seed 66 10 87) (.split 67 (.seed 66 10 87) (.split 71 (.seed 95 11 135) (.stop))))))))))) (.split 31 (.split 37 (.seed 66 10 93) (.split 41 (.seed 66 10 93) (.split 43 (.seed 66 10 93) (.split 47 (.seed 66 10 93) (.split 53 (.seed 66 10 93) (.split 59 (.seed 66 10 93) (.split 61 (.seed 66 10 93) (.split 67 (.seed 66 10 93) (.stop))))))))) (.split 37 (.split 41 (.seed 66 10 111) (.split 43 (.seed 66 10 111) (.split 47 (.seed 66 10 111) (.split 53 (.seed 66 10 111) (.split 59 (.seed 66 10 111) (.split 61 (.seed 66 10 111) (.stop))))))) (.split 41 (.split 43 (.seed 66 10 123) (.split 47 (.seed 66 10 123) (.split 53 (.seed 170 12 159) (.split 59 (.seed 66 10 123) (.split 61 (.seed 66 10 123) (.stop)))))) (.split 43 (.split 47 (.seed 66 10 129) (.split 53 (.seed 66 11 135) (.split 59 (.seed 66 10 129) (.split 61 (.seed 66 10 129) (.stop))))) (.split 47 (.split 53 (.seed 66 10 135) (.split 59 (.seed 66 11 141) (.stop))) (.split 53 (.split 59 (.seed 66 10 135) (.stop)) (.stop))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row62_ok : verify row62 [(5,1), (3,3)] 8 21 240 135 1 = true := by
  decide +kernel

private def row60 : Cert := .split 19 row61 row62

private lemma row60_ok : verify row60 [(5,1), (3,3)] 8 19 240 135 1 = true := by
  change ((19 == primeFloor 19) && verify row61 [(19,1), (5,1), (3,3)] 7 21 4560 2430 1 &&
    verify row62 [(5,1), (3,3)] 8 21 240 135 1) = true
  rw [row61_ok, row62_ok]
  rfl

private def row6 : Cert := .split 17 row7 row60

private lemma row6_ok : verify row6 [(5,1), (3,3)] 8 15 240 135 1 = true := by
  change ((17 == primeFloor 15) && verify row7 [(17,1), (5,1), (3,3)] 7 19 4080 2160 1 &&
    verify row60 [(5,1), (3,3)] 8 19 240 135 1) = true
  rw [row7_ok, row60_ok]
  rfl

private def row4 : Cert := .split 13 row5 row6

private lemma row4_ok : verify row4 [(5,1), (3,3)] 8 13 240 135 1 = true := by
  change ((13 == primeFloor 13) && verify row5 [(13,1), (5,1), (3,3)] 7 15 3120 1620 1 &&
    verify row6 [(5,1), (3,3)] 8 15 240 135 1) = true
  rw [row5_ok, row6_ok]
  rfl

private def row2 : Cert := .split 11 row3 row4

private lemma row2_ok : verify row2 [(5,1), (3,3)] 8 9 240 135 1 = true := by
  change ((11 == primeFloor 9) && verify row3 [(11,1), (5,1), (3,3)] 7 13 2640 1350 1 &&
    verify row4 [(5,1), (3,3)] 8 13 240 135 1) = true
  rw [row3_ok, row4_ok]
  rfl

private def tab31 : Cert := .split 7 row1 row2

private lemma tab31_ok : verify tab31 [(5,1), (3,3)] 8 7 240 135 1 = true := by
  change ((7 == primeFloor 7) && verify row1 [(7,1), (5,1), (3,3)] 7 9 1680 810 1 &&
    verify row2 [(5,1), (3,3)] 8 9 240 135 1) = true
  rw [row1_ok, row2_ok]
  rfl

private def row63 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row63_ok : verify row63 [(7,1), (5,2), (3,3)] 7 9 1400 648 1 = true := by
  decide +kernel

private def row65 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row65_ok : verify row65 [(11,1), (5,2), (3,3)] 7 13 2200 1080 1 = true := by
  decide +kernel

private def row67 : Cert :=
  .split 17 (.sat) (.split 19 (.sat) (.split 23 (.sat) (.split 29 (.sat) (.split 31 (.sat) (.split 37 (.sat) (.split 41 (.sat) (.split 43 (.sat) (.split 47 (.sat) (.split 53 (.sat) (.split 59 (.sat) (.split 61 (.sat) (.split 67 (.sat) (.split 71 (.sat) (.split 73 (.sat) (.split 79 (.sat) (.split 83 (.sat) (.split 89 (.sat) (.split 97 (.seed 66 11 65) (.split 101 (.seed 66 11 65) (.split 103 (.seed 66 11 65) (.split 107 (.seed 66 11 65) (.split 109 (.seed 66 11 65) (.split 113 (.seed 66 11 65) (.split 127 (.seed 66 11 65) (.split 131 (.seed 66 11 65) (.split 137 (.seed 66 11 65) (.split 139 (.seed 66 11 65) (.split 149 (.seed 66 11 65) (.split 151 (.seed 66 11 65) (.split 157 (.seed 66 11 65) (.split 163 (.seed 66 11 65) (.split 167 (.seed 66 11 65) (.split 173 (.seed 66 11 65) (.split 179 (.seed 66 11 65) (.split 181 (.seed 66 11 65) (.split 191 (.seed 66 11 65) (.split 193 (.seed 66 11 65) (.split 197 (.seed 66 11 65) (.split 199 (.seed 66 11 65) (.split 211 (.seed 66 11 65) (.split 223 (.seed 66 11 65) (.split 227 (.seed 66 11 65) (.split 229 (.seed 66 11 65) (.split 233 (.seed 66 11 65) (.split 239 (.seed 66 11 65) (.split 241 (.seed 66 11 65) (.split 251 (.seed 66 11 65) (.split 257 (.seed 66 11 65) (.stop)))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row67_ok : verify row67 [(13,1), (5,2), (3,3)] 7 15 2600 1296 1 = true := by
  decide +kernel

private def row69 : Cert :=
  .split 19 (.sat) (.split 23 (.sat) (.split 29 (.sat) (.split 31 (.sat) (.split 37 (.seed 66 10 45) (.split 41 (.seed 66 10 45) (.split 43 (.seed 66 10 45) (.split 47 (.seed 66 10 47) (.split 53 (.seed 66 10 51) (.split 59 (.seed 66 10 51) (.split 61 (.seed 66 10 51) (.split 67 (.seed 66 10 51) (.split 71 (.seed 66 11 71) (.split 73 (.seed 66 11 73) (.split 79 (.seed 66 11 75) (.split 83 (.seed 66 11 75) (.split 89 (.seed 66 11 75) (.split 97 (.seed 66 11 75) (.split 101 (.seed 66 11 75) (.split 103 (.seed 66 11 75) (.split 107 (.seed 66 11 75) (.split 109 (.seed 66 11 75) (.split 113 (.seed 66 11 75) (.split 127 (.seed 66 11 75) (.split 131 (.seed 66 11 75) (.split 137 (.seed 66 11 75) (.split 139 (.seed 66 11 75) (.split 149 (.seed 66 11 75) (.split 151 (.seed 66 11 75) (.split 157 (.seed 66 11 75) (.split 163 (.seed 66 11 75) (.split 167 (.seed 66 11 75) (.split 173 (.seed 66 11 75) (.split 179 (.seed 66 11 75) (.split 181 (.seed 66 11 75) (.split 191 (.seed 66 11 75) (.split 193 (.seed 66 11 75) (.split 197 (.seed 66 11 75) (.split 199 (.seed 66 11 75) (.split 211 (.seed 66 11 75) (.split 223 (.seed 66 11 75) (.split 227 (.seed 66 11 75) (.split 229 (.seed 66 11 75) (.split 233 (.seed 66 11 75) (.split 239 (.seed 66 11 75) (.split 241 (.seed 66 11 75) (.stop))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row69_ok : verify row69 [(17,1), (5,2), (3,3)] 7 19 3400 1728 1 = true := by
  decide +kernel

private def row71 : Cert :=
  .split 23 (.sat) (.split 29 (.sat) (.split 31 (.seed 66 11 57) (.split 37 (.seed 66 11 57) (.split 41 (.seed 66 10 45) (.split 43 (.seed 66 10 45) (.split 47 (.seed 66 10 47) (.split 53 (.seed 66 10 53) (.split 59 (.seed 66 10 57) (.split 61 (.seed 66 10 57) (.split 67 (.seed 66 10 57) (.split 71 (.seed 66 10 57) (.split 73 (.seed 66 10 57) (.split 79 (.seed 66 10 57) (.split 83 (.seed 66 10 57) (.split 89 (.seed 66 10 57) (.split 97 (.seed 66 10 57) (.split 101 (.seed 66 10 57) (.split 103 (.seed 66 10 57) (.split 107 (.seed 66 10 57) (.split 109 (.seed 66 10 57) (.split 113 (.seed 66 10 57) (.split 127 (.seed 66 10 57) (.split 131 (.seed 66 10 57) (.split 137 (.seed 66 10 57) (.split 139 (.seed 66 10 57) (.split 149 (.seed 66 10 57) (.split 151 (.seed 66 10 57) (.split 157 (.seed 66 10 57) (.split 163 (.seed 66 10 57) (.split 167 (.seed 66 10 57) (.split 173 (.seed 66 10 57) (.split 179 (.seed 66 10 57) (.split 181 (.seed 66 10 57) (.split 191 (.seed 66 10 57) (.split 193 (.seed 66 10 57) (.split 197 (.seed 66 10 57) (.split 199 (.seed 66 10 57) (.split 211 (.seed 66 10 57) (.split 223 (.seed 66 10 57) (.split 227 (.seed 66 10 57) (.split 229 (.seed 66 10 57) (.split 233 (.seed 66 10 57) (.split 239 (.seed 66 10 57) (.stop))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row71_ok : verify row71 [(19,1), (5,2), (3,3)] 7 21 3800 1944 1 = true := by
  decide +kernel

private def row72 : Cert :=
  .split 23 (.split 29 (.seed 66 11 69) (.split 31 (.seed 66 11 69) (.split 37 (.seed 66 11 69) (.split 41 (.seed 66 11 69) (.split 43 (.seed 66 11 69) (.split 47 (.seed 66 10 47) (.split 53 (.seed 66 10 53) (.split 59 (.seed 66 10 59) (.split 61 (.seed 66 10 61) (.split 67 (.seed 66 10 67) (.split 71 (.seed 66 10 69) (.split 73 (.seed 66 10 69) (.split 79 (.seed 66 10 69) (.split 83 (.seed 66 10 69) (.split 89 (.seed 66 10 69) (.split 97 (.seed 66 10 69) (.split 101 (.seed 66 10 69) (.split 103 (.seed 66 10 69) (.split 107 (.seed 66 10 69) (.split 109 (.seed 66 10 69) (.split 113 (.seed 66 10 69) (.split 127 (.seed 66 10 69) (.split 131 (.seed 66 10 69) (.split 137 (.seed 66 10 69) (.split 139 (.seed 66 10 69) (.split 149 (.seed 66 10 69) (.split 151 (.seed 66 10 69) (.split 157 (.seed 66 10 69) (.split 163 (.seed 66 10 69) (.split 167 (.seed 66 10 69) (.split 173 (.seed 66 10 69) (.split 179 (.seed 66 10 69) (.split 181 (.seed 66 10 69) (.split 191 (.seed 66 10 69) (.split 193 (.seed 66 10 69) (.stop)))))))))))))))))))))))))))))))))))) (.split 29 (.seed 66 10 75) (.split 31 (.seed 66 10 75) (.split 37 (.seed 66 10 75) (.split 41 (.seed 66 11 123) (.split 43 (.seed 66 11 129) (.split 47 (.seed 66 11 135) (.split 53 (.seed 66 11 135) (.split 59 (.seed 66 11 135) (.split 61 (.seed 66 10 75) (.split 67 (.seed 66 10 75) (.split 71 (.seed 66 10 75) (.split 73 (.seed 66 10 75) (.split 79 (.seed 66 10 79) (.split 83 (.seed 66 10 83) (.stop)))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row72_ok : verify row72 [(5,2), (3,3)] 8 21 200 108 1 = true := by
  decide +kernel

private def row70 : Cert := .split 19 row71 row72

private lemma row70_ok : verify row70 [(5,2), (3,3)] 8 19 200 108 1 = true := by
  change ((19 == primeFloor 19) && verify row71 [(19,1), (5,2), (3,3)] 7 21 3800 1944 1 &&
    verify row72 [(5,2), (3,3)] 8 21 200 108 1) = true
  rw [row71_ok, row72_ok]
  rfl

private def row68 : Cert := .split 17 row69 row70

private lemma row68_ok : verify row68 [(5,2), (3,3)] 8 15 200 108 1 = true := by
  change ((17 == primeFloor 15) && verify row69 [(17,1), (5,2), (3,3)] 7 19 3400 1728 1 &&
    verify row70 [(5,2), (3,3)] 8 19 200 108 1) = true
  rw [row69_ok, row70_ok]
  rfl

private def row66 : Cert := .split 13 row67 row68

private lemma row66_ok : verify row66 [(5,2), (3,3)] 8 13 200 108 1 = true := by
  change ((13 == primeFloor 13) && verify row67 [(13,1), (5,2), (3,3)] 7 15 2600 1296 1 &&
    verify row68 [(5,2), (3,3)] 8 15 200 108 1) = true
  rw [row67_ok, row68_ok]
  rfl

private def row64 : Cert := .split 11 row65 row66

private lemma row64_ok : verify row64 [(5,2), (3,3)] 8 9 200 108 1 = true := by
  change ((11 == primeFloor 9) && verify row65 [(11,1), (5,2), (3,3)] 7 13 2200 1080 1 &&
    verify row66 [(5,2), (3,3)] 8 13 200 108 1) = true
  rw [row65_ok, row66_ok]
  rfl

private def tab32 : Cert := .split 7 row63 row64

private lemma tab32_ok : verify tab32 [(5,2), (3,3)] 8 7 200 108 1 = true := by
  change ((7 == primeFloor 7) && verify row63 [(7,1), (5,2), (3,3)] 7 9 1400 648 1 &&
    verify row64 [(5,2), (3,3)] 8 9 200 108 1) = true
  rw [row63_ok, row64_ok]
  rfl

private def row73 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row73_ok : verify row73 [(7,1), (5,1), (3,4)] 7 9 126 60 2 = true := by
  decide +kernel

private def row75 : Cert :=
  .split 13 (.sat) (.split 17 (.sat) (.split 19 (.sat) (.split 23 (.sat) (.split 29 (.sat) (.split 31 (.sat) (.split 37 (.sat) (.split 41 (.sat) (.split 43 (.sat) (.split 47 (.seed 66 10 47) (.split 53 (.seed 66 10 53) (.split 59 (.seed 66 10 55) (.split 61 (.seed 66 10 55) (.split 67 (.seed 66 10 55) (.split 71 (.seed 66 10 55) (.split 73 (.seed 66 10 55) (.split 79 (.seed 66 11 79) (.split 83 (.seed 66 11 81) (.split 89 (.seed 66 11 81) (.split 97 (.seed 66 11 81) (.split 101 (.seed 66 11 81) (.split 103 (.seed 66 11 81) (.split 107 (.seed 66 11 81) (.split 109 (.seed 66 11 81) (.split 113 (.seed 66 11 81) (.split 127 (.seed 66 11 81) (.split 131 (.seed 66 11 81) (.split 137 (.seed 66 11 81) (.split 139 (.seed 66 11 81) (.split 149 (.seed 66 11 81) (.split 151 (.seed 66 11 81) (.split 157 (.seed 66 11 81) (.split 163 (.seed 66 11 81) (.split 167 (.seed 66 11 81) (.split 173 (.seed 66 11 81) (.split 179 (.seed 66 11 81) (.split 181 (.seed 66 11 81) (.split 191 (.seed 66 11 81) (.split 193 (.seed 66 11 81) (.split 197 (.seed 66 11 81) (.split 199 (.seed 66 11 81) (.split 211 (.seed 66 11 81) (.split 223 (.seed 66 11 81) (.split 227 (.seed 66 11 81) (.split 229 (.seed 66 11 81) (.split 233 (.seed 66 11 81) (.split 239 (.seed 66 11 81) (.split 241 (.seed 66 11 81) (.split 251 (.seed 66 11 81) (.split 257 (.seed 66 11 81) (.split 263 (.seed 66 11 81) (.split 269 (.seed 66 11 81) (.split 271 (.seed 66 11 81) (.split 277 (.seed 66 11 81) (.split 281 (.seed 66 11 81) (.stop)))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row75_ok : verify row75 [(11,1), (5,1), (3,4)] 7 13 198 100 2 = true := by
  decide +kernel

private def row77 : Cert :=
  .split 17 (.sat) (.split 19 (.sat) (.split 23 (.sat) (.split 29 (.seed 66 11 65) (.split 31 (.seed 66 11 65) (.split 37 (.seed 66 11 65) (.split 41 (.seed 66 10 45) (.split 43 (.seed 66 10 45) (.split 47 (.seed 66 10 47) (.split 53 (.seed 66 10 53) (.split 59 (.seed 66 10 59) (.split 61 (.seed 66 10 61) (.split 67 (.seed 66 10 65) (.split 71 (.seed 66 10 65) (.split 73 (.seed 66 10 65) (.split 79 (.seed 66 10 65) (.split 83 (.seed 66 10 65) (.split 89 (.seed 66 10 65) (.split 97 (.seed 66 10 65) (.split 101 (.seed 66 10 65) (.split 103 (.seed 66 10 65) (.split 107 (.seed 66 10 65) (.split 109 (.seed 66 10 65) (.split 113 (.seed 66 10 65) (.split 127 (.seed 66 10 65) (.split 131 (.seed 66 10 65) (.split 137 (.seed 66 10 65) (.split 139 (.seed 66 10 65) (.split 149 (.seed 66 10 65) (.split 151 (.seed 66 10 65) (.split 157 (.seed 66 10 65) (.split 163 (.seed 66 10 65) (.split 167 (.seed 66 10 65) (.split 173 (.seed 66 10 65) (.split 179 (.seed 66 10 65) (.split 181 (.seed 66 10 65) (.split 191 (.seed 66 10 65) (.split 193 (.seed 66 10 65) (.split 197 (.seed 66 10 65) (.split 199 (.seed 66 10 65) (.split 211 (.seed 66 10 65) (.split 223 (.seed 66 10 65) (.split 227 (.seed 66 10 65) (.split 229 (.seed 66 10 65) (.split 233 (.seed 66 10 65) (.split 239 (.seed 66 10 65) (.split 241 (.seed 66 10 65) (.split 251 (.seed 66 10 65) (.split 257 (.seed 66 10 65) (.split 263 (.seed 66 10 65) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row77_ok : verify row77 [(13,1), (5,1), (3,4)] 7 15 234 120 2 = true := by
  decide +kernel

private def row79 : Cert :=
  .split 19 (.seed 66 10 51) (.split 23 (.seed 66 11 69) (.split 29 (.seed 66 11 81) (.split 31 (.seed 66 11 81) (.split 37 (.seed 66 11 81) (.split 41 (.seed 66 10 51) (.split 43 (.seed 66 10 51) (.split 47 (.seed 66 10 51) (.split 53 (.seed 66 10 53) (.split 59 (.seed 66 10 59) (.split 61 (.seed 66 10 61) (.split 67 (.seed 66 10 67) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 79) (.split 83 (.seed 66 10 81) (.split 89 (.seed 66 10 81) (.split 97 (.seed 66 10 81) (.split 101 (.seed 66 10 81) (.split 103 (.seed 66 10 81) (.split 107 (.seed 66 10 81) (.split 109 (.seed 66 10 81) (.split 113 (.seed 66 10 81) (.split 127 (.seed 66 10 81) (.split 131 (.seed 66 10 81) (.split 137 (.seed 66 10 81) (.split 139 (.seed 66 10 81) (.stop)))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row79_ok : verify row79 [(17,1), (5,1), (3,4)] 7 19 306 160 2 = true := by
  decide +kernel

private def row80 : Cert :=
  .split 19 (.split 23 (.seed 66 10 57) (.split 29 (.seed 66 11 81) (.split 31 (.seed 66 10 57) (.split 37 (.seed 66 10 57) (.split 41 (.seed 66 10 57) (.split 43 (.seed 66 10 57) (.split 47 (.seed 66 10 57) (.split 53 (.seed 66 10 57) (.split 59 (.seed 66 10 59) (.split 61 (.seed 66 10 61) (.split 67 (.seed 66 10 67) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 79) (.split 83 (.seed 66 10 81) (.split 89 (.seed 66 10 81) (.split 97 (.seed 66 10 81) (.split 101 (.seed 66 10 81) (.split 103 (.seed 66 10 81) (.split 107 (.seed 66 10 81) (.split 109 (.seed 66 10 81) (.split 113 (.seed 66 10 81) (.stop))))))))))))))))))))))) (.split 23 (.split 29 (.seed 66 10 69) (.split 31 (.seed 66 10 69) (.split 37 (.seed 66 10 69) (.split 41 (.seed 66 10 69) (.split 43 (.seed 66 10 69) (.split 47 (.seed 66 10 69) (.split 53 (.seed 66 10 69) (.split 59 (.seed 66 10 69) (.split 61 (.seed 66 10 69) (.split 67 (.seed 66 10 69) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 79) (.split 83 (.seed 66 10 81) (.split 89 (.seed 66 10 81) (.split 97 (.seed 66 10 81) (.split 101 (.seed 66 10 81) (.stop)))))))))))))))))) (.split 29 (.split 31 (.seed 66 10 81) (.split 37 (.seed 66 10 81) (.split 41 (.seed 95 11 87) (.split 43 (.seed 66 10 81) (.split 47 (.seed 66 10 81) (.split 53 (.seed 66 10 81) (.split 59 (.seed 66 10 81) (.split 61 (.seed 66 10 81) (.split 67 (.seed 66 10 81) (.split 71 (.seed 95 10 81) (.split 73 (.seed 95 10 81) (.split 79 (.seed 95 10 81) (.split 83 (.seed 95 10 83) (.stop)))))))))))))) (.split 31 (.seed 66 10 93) (.split 37 (.seed 95 10 111) (.split 41 (.seed 95 10 123) (.split 43 (.seed 66 10 129) (.split 47 (.seed 66 10 135) (.split 53 (.seed 95 10 135) (.split 59 (.seed 66 10 135) (.split 61 (.seed 95 10 135) (.stop)))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row80_ok : verify row80 [(5,1), (3,4)] 8 19 18 10 2 = true := by
  decide +kernel

private def row78 : Cert := .split 17 row79 row80

private lemma row78_ok : verify row78 [(5,1), (3,4)] 8 15 18 10 2 = true := by
  change ((17 == primeFloor 15) && verify row79 [(17,1), (5,1), (3,4)] 7 19 306 160 2 &&
    verify row80 [(5,1), (3,4)] 8 19 18 10 2) = true
  rw [row79_ok, row80_ok]
  rfl

private def row76 : Cert := .split 13 row77 row78

private lemma row76_ok : verify row76 [(5,1), (3,4)] 8 13 18 10 2 = true := by
  change ((13 == primeFloor 13) && verify row77 [(13,1), (5,1), (3,4)] 7 15 234 120 2 &&
    verify row78 [(5,1), (3,4)] 8 15 18 10 2) = true
  rw [row77_ok, row78_ok]
  rfl

private def row74 : Cert := .split 11 row75 row76

private lemma row74_ok : verify row74 [(5,1), (3,4)] 8 9 18 10 2 = true := by
  change ((11 == primeFloor 9) && verify row75 [(11,1), (5,1), (3,4)] 7 13 198 100 2 &&
    verify row76 [(5,1), (3,4)] 8 13 18 10 2) = true
  rw [row75_ok, row76_ok]
  rfl

private def tab41 : Cert := .split 7 row73 row74

private lemma tab41_ok : verify tab41 [(5,1), (3,4)] 8 7 18 10 2 = true := by
  change ((7 == primeFloor 7) && verify row73 [(7,1), (5,1), (3,4)] 7 9 126 60 2 &&
    verify row74 [(5,1), (3,4)] 8 9 18 10 2) = true
  rw [row73_ok, row74_ok]
  rfl

private def tab42 : Cert :=
  .split 7 (.sat) (.split 11 (.sat) (.split 13 (.seed 66 11 65) (.split 17 (.seed 66 11 75) (.split 19 (.seed 66 10 57) (.split 23 (.seed 66 10 69) (.split 29 (.seed 66 10 75) (.split 31 (.seed 66 10 75) (.split 37 (.seed 66 10 75) (.split 41 (.seed 66 10 75) (.split 43 (.seed 66 10 75) (.split 47 (.seed 66 10 75) (.split 53 (.seed 66 10 75) (.split 59 (.seed 66 10 75) (.split 61 (.seed 66 10 75) (.split 67 (.seed 66 10 75) (.split 71 (.seed 66 10 75) (.split 73 (.seed 66 10 75) (.split 79 (.seed 66 10 79) (.split 83 (.seed 66 10 81) (.split 89 (.seed 66 10 81) (.split 97 (.seed 66 10 81) (.split 101 (.seed 66 10 81) (.split 103 (.seed 66 10 81) (.stop))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma tab42_ok : verify tab42 [(5,2), (3,4)] 8 7 15 8 2 = true := by
  decide +kernel

private def row83 : Cert :=
  .split 17 (.sat) (.split 19 (.sat) (.split 23 (.sat) (.split 29 (.sat) (.split 31 (.sat) (.split 37 (.sat) (.split 41 (.sat) (.split 43 (.sat) (.split 47 (.sat) (.split 53 (.sat) (.split 59 (.sat) (.split 61 (.sat) (.split 67 (.sat) (.split 71 (.sat) (.split 73 (.sat) (.split 79 (.sat) (.split 83 (.sat) (.split 89 (.sat) (.split 97 (.sat) (.split 101 (.sat) (.split 103 (.sat) (.split 107 (.sat) (.split 109 (.sat) (.split 113 (.sat) (.split 127 (.sat) (.split 131 (.sat) (.split 137 (.sat) (.split 139 (.sat) (.split 149 (.sat) (.split 151 (.sat) (.split 157 (.sat) (.split 163 (.sat) (.split 167 (.sat) (.split 173 (.sat) (.split 179 (.sat) (.split 181 (.sat) (.split 191 (.seed 66 11 63) (.split 193 (.seed 66 11 63) (.split 197 (.seed 66 11 63) (.split 199 (.seed 66 11 63) (.split 211 (.seed 66 11 63) (.split 223 (.seed 66 11 63) (.split 227 (.seed 66 11 63) (.split 229 (.seed 66 11 63) (.split 233 (.seed 66 11 63) (.split 239 (.seed 66 11 63) (.split 241 (.seed 66 11 63) (.split 251 (.seed 66 11 63) (.split 257 (.seed 66 11 63) (.split 263 (.seed 66 11 63) (.split 269 (.seed 66 11 63) (.split 271 (.seed 66 11 63) (.split 277 (.seed 66 11 63) (.split 281 (.seed 66 11 63) (.split 283 (.seed 66 11 63) (.split 293 (.seed 66 11 63) (.split 307 (.seed 66 11 63) (.split 311 (.seed 66 11 63) (.split 313 (.seed 66 11 63) (.split 317 (.seed 66 11 63) (.split 331 (.seed 66 11 63) (.split 337 (.seed 66 11 63) (.split 347 (.seed 66 11 63) (.split 349 (.seed 66 11 63) (.split 353 (.seed 66 11 63) (.split 359 (.seed 66 11 63) (.split 367 (.seed 66 11 63) (.split 373 (.seed 66 11 63) (.split 379 (.seed 66 11 63) (.split 383 (.seed 66 11 63) (.split 389 (.seed 66 11 63) (.split 397 (.seed 66 11 63) (.split 401 (.seed 66 11 63) (.split 409 (.seed 66 11 63) (.split 419 (.seed 66 11 63) (.split 421 (.seed 66 11 63) (.split 431 (.seed 66 11 63) (.split 433 (.seed 66 11 63) (.split 439 (.seed 66 11 63) (.split 443 (.seed 66 11 63) (.split 449 (.seed 66 11 63) (.split 457 (.seed 66 11 63) (.split 461 (.seed 66 11 63) (.split 463 (.seed 66 11 63) (.split 467 (.seed 66 11 63) (.split 479 (.seed 66 11 63) (.split 487 (.seed 66 11 63) (.split 491 (.seed 66 11 63) (.split 499 (.seed 66 11 63) (.split 503 (.seed 66 11 63) (.split 509 (.seed 66 11 63) (.split 521 (.seed 66 11 63) (.split 523 (.seed 66 11 63) (.split 541 (.seed 66 11 63) (.split 547 (.seed 66 11 63) (.split 557 (.seed 66 11 63) (.split 563 (.seed 66 11 63) (.stop)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row83_ok : verify row83 [(13,1), (11,1), (7,1), (3,3)] 6 15 3003 1440 0 = true := by
  decide +kernel

private def row86 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row86_ok : verify row86 [(19,1), (17,1), (11,1), (7,1), (3,3)] 5 21 74613 34560 0 = true := by
  decide +kernel

private def row88 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row88_ok : verify row88 [(23,1), (17,1), (11,1), (7,1), (3,3)] 5 25 90321 42240 0 = true := by
  decide +kernel

private def row90 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row90_ok : verify row90 [(29,1), (17,1), (11,1), (7,1), (3,3)] 5 31 113883 53760 0 = true := by
  decide +kernel

private def row92 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row92_ok : verify row92 [(31,1), (17,1), (11,1), (7,1), (3,3)] 5 33 121737 57600 0 = true := by
  decide +kernel

private def row94 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row94_ok : verify row94 [(37,1), (17,1), (11,1), (7,1), (3,3)] 5 39 145299 69120 0 = true := by
  decide +kernel

private def row96 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row96_ok : verify row96 [(41,1), (17,1), (11,1), (7,1), (3,3)] 5 43 161007 76800 0 = true := by
  decide +kernel

private def row98 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row98_ok : verify row98 [(43,1), (17,1), (11,1), (7,1), (3,3)] 5 45 168861 80640 0 = true := by
  decide +kernel

private def row100 : Cert :=
  .seed 66 11 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row100_ok : verify row100 [(47,1), (17,1), (11,1), (7,1), (3,3)] 5 49 184569 88320 0 = true := by
  decide +kernel

private def row102 : Cert :=
  .seed 66 11 53

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row102_ok : verify row102 [(53,1), (17,1), (11,1), (7,1), (3,3)] 5 55 208131 99840 0 = true := by
  decide +kernel

private def row104 : Cert :=
  .seed 66 11 59

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row104_ok : verify row104 [(59,1), (17,1), (11,1), (7,1), (3,3)] 5 61 231693 111360 0 = true := by
  decide +kernel

private def row106 : Cert :=
  .seed 66 11 61

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row106_ok : verify row106 [(61,1), (17,1), (11,1), (7,1), (3,3)] 5 63 239547 115200 0 = true := by
  decide +kernel

private def row108 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row108_ok : verify row108 [(67,1), (17,1), (11,1), (7,1), (3,3)] 5 69 263109 126720 0 = true := by
  decide +kernel

private def row110 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row110_ok : verify row110 [(71,1), (17,1), (11,1), (7,1), (3,3)] 5 73 278817 134400 0 = true := by
  decide +kernel

private def row112 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row112_ok : verify row112 [(73,1), (17,1), (11,1), (7,1), (3,3)] 5 75 286671 138240 0 = true := by
  decide +kernel

private def row114 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row114_ok : verify row114 [(79,1), (17,1), (11,1), (7,1), (3,3)] 5 81 310233 149760 0 = true := by
  decide +kernel

private def row116 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row116_ok : verify row116 [(83,1), (17,1), (11,1), (7,1), (3,3)] 5 85 325941 157440 0 = true := by
  decide +kernel

private def row118 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row118_ok : verify row118 [(89,1), (17,1), (11,1), (7,1), (3,3)] 5 91 349503 168960 0 = true := by
  decide +kernel

private def row120 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row120_ok : verify row120 [(97,1), (17,1), (11,1), (7,1), (3,3)] 5 99 380919 184320 0 = true := by
  decide +kernel

private def row122 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row122_ok : verify row122 [(101,1), (17,1), (11,1), (7,1), (3,3)] 5 103 396627 192000 0 = true := by
  decide +kernel

private def row124 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row124_ok : verify row124 [(103,1), (17,1), (11,1), (7,1), (3,3)] 5 105 404481 195840 0 = true := by
  decide +kernel

private def row126 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row126_ok : verify row126 [(107,1), (17,1), (11,1), (7,1), (3,3)] 5 109 420189 203520 0 = true := by
  decide +kernel

private def row128 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row128_ok : verify row128 [(109,1), (17,1), (11,1), (7,1), (3,3)] 5 111 428043 207360 0 = true := by
  decide +kernel

private def row130 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row130_ok : verify row130 [(113,1), (17,1), (11,1), (7,1), (3,3)] 5 115 443751 215040 0 = true := by
  decide +kernel

private def row132 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row132_ok : verify row132 [(127,1), (17,1), (11,1), (7,1), (3,3)] 5 129 498729 241920 0 = true := by
  decide +kernel

private def row134 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row134_ok : verify row134 [(131,1), (17,1), (11,1), (7,1), (3,3)] 5 133 514437 249600 0 = true := by
  decide +kernel

private def row136 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row136_ok : verify row136 [(137,1), (17,1), (11,1), (7,1), (3,3)] 5 139 537999 261120 0 = true := by
  decide +kernel

private def row138 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row138_ok : verify row138 [(139,1), (17,1), (11,1), (7,1), (3,3)] 5 141 545853 264960 0 = true := by
  decide +kernel

private def row140 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row140_ok : verify row140 [(149,1), (17,1), (11,1), (7,1), (3,3)] 5 151 585123 284160 0 = true := by
  decide +kernel

private def row141 : Cert :=
  .split 151 (.seed 66 11 63) (.split 157 (.seed 66 11 63) (.split 163 (.seed 66 11 63) (.split 167 (.seed 66 11 63) (.split 173 (.seed 66 11 63) (.split 179 (.seed 66 11 63) (.split 181 (.seed 66 11 63) (.split 191 (.seed 66 11 63) (.split 193 (.seed 66 11 63) (.split 197 (.seed 66 11 63) (.split 199 (.seed 66 11 63) (.split 211 (.seed 66 11 63) (.split 223 (.seed 66 11 63) (.split 227 (.seed 66 11 63) (.split 229 (.seed 66 11 63) (.split 233 (.seed 66 11 63) (.split 239 (.seed 66 11 63) (.split 241 (.seed 66 11 63) (.split 251 (.seed 66 11 63) (.split 257 (.seed 66 11 63) (.split 263 (.seed 66 11 63) (.split 269 (.seed 66 11 63) (.split 271 (.seed 66 11 63) (.split 277 (.seed 66 11 63) (.split 281 (.seed 66 11 63) (.split 283 (.seed 66 11 63) (.split 293 (.seed 66 11 63) (.split 307 (.seed 66 11 63) (.split 311 (.seed 66 11 63) (.split 313 (.seed 66 11 63) (.split 317 (.seed 66 11 63) (.split 331 (.seed 66 11 63) (.split 337 (.seed 66 11 63) (.split 347 (.seed 66 11 63) (.split 349 (.seed 66 11 63) (.split 353 (.seed 66 11 63) (.split 359 (.seed 66 11 63) (.split 367 (.seed 66 11 63) (.split 373 (.seed 66 11 63) (.split 379 (.seed 66 11 63) (.split 383 (.seed 66 11 63) (.split 389 (.seed 66 11 63) (.split 397 (.seed 66 11 63) (.split 401 (.seed 66 11 63) (.split 409 (.seed 66 11 63) (.split 419 (.seed 66 11 63) (.split 421 (.seed 66 11 63) (.split 431 (.seed 66 11 63) (.split 433 (.seed 66 11 63) (.split 439 (.seed 66 11 63) (.split 443 (.seed 66 11 63) (.split 449 (.seed 66 11 63) (.split 457 (.seed 66 11 63) (.split 461 (.seed 66 11 63) (.split 463 (.seed 66 11 63) (.split 467 (.seed 66 11 63) (.split 479 (.seed 66 11 63) (.split 487 (.seed 66 11 63) (.split 491 (.seed 66 11 63) (.split 499 (.seed 66 11 63) (.split 503 (.seed 66 11 63) (.split 509 (.seed 66 11 63) (.split 521 (.seed 66 11 63) (.split 523 (.seed 66 11 63) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row141_ok : verify row141 [(17,1), (11,1), (7,1), (3,3)] 6 151 3927 1920 0 = true := by
  decide +kernel

private def row139 : Cert := .split 149 row140 row141

private lemma row139_ok : verify row139 [(17,1), (11,1), (7,1), (3,3)] 6 141 3927 1920 0 = true := by
  change ((149 == primeFloor 141) && verify row140 [(149,1), (17,1), (11,1), (7,1), (3,3)] 5 151 585123 284160 0 &&
    verify row141 [(17,1), (11,1), (7,1), (3,3)] 6 151 3927 1920 0) = true
  rw [row140_ok, row141_ok]
  rfl

private def row137 : Cert := .split 139 row138 row139

private lemma row137_ok : verify row137 [(17,1), (11,1), (7,1), (3,3)] 6 139 3927 1920 0 = true := by
  change ((139 == primeFloor 139) && verify row138 [(139,1), (17,1), (11,1), (7,1), (3,3)] 5 141 545853 264960 0 &&
    verify row139 [(17,1), (11,1), (7,1), (3,3)] 6 141 3927 1920 0) = true
  rw [row138_ok, row139_ok]
  rfl

private def row135 : Cert := .split 137 row136 row137

private lemma row135_ok : verify row135 [(17,1), (11,1), (7,1), (3,3)] 6 133 3927 1920 0 = true := by
  change ((137 == primeFloor 133) && verify row136 [(137,1), (17,1), (11,1), (7,1), (3,3)] 5 139 537999 261120 0 &&
    verify row137 [(17,1), (11,1), (7,1), (3,3)] 6 139 3927 1920 0) = true
  rw [row136_ok, row137_ok]
  rfl

private def row133 : Cert := .split 131 row134 row135

private lemma row133_ok : verify row133 [(17,1), (11,1), (7,1), (3,3)] 6 129 3927 1920 0 = true := by
  change ((131 == primeFloor 129) && verify row134 [(131,1), (17,1), (11,1), (7,1), (3,3)] 5 133 514437 249600 0 &&
    verify row135 [(17,1), (11,1), (7,1), (3,3)] 6 133 3927 1920 0) = true
  rw [row134_ok, row135_ok]
  rfl

private def row131 : Cert := .split 127 row132 row133

private lemma row131_ok : verify row131 [(17,1), (11,1), (7,1), (3,3)] 6 115 3927 1920 0 = true := by
  change ((127 == primeFloor 115) && verify row132 [(127,1), (17,1), (11,1), (7,1), (3,3)] 5 129 498729 241920 0 &&
    verify row133 [(17,1), (11,1), (7,1), (3,3)] 6 129 3927 1920 0) = true
  rw [row132_ok, row133_ok]
  rfl

private def row129 : Cert := .split 113 row130 row131

private lemma row129_ok : verify row129 [(17,1), (11,1), (7,1), (3,3)] 6 111 3927 1920 0 = true := by
  change ((113 == primeFloor 111) && verify row130 [(113,1), (17,1), (11,1), (7,1), (3,3)] 5 115 443751 215040 0 &&
    verify row131 [(17,1), (11,1), (7,1), (3,3)] 6 115 3927 1920 0) = true
  rw [row130_ok, row131_ok]
  rfl

private def row127 : Cert := .split 109 row128 row129

private lemma row127_ok : verify row127 [(17,1), (11,1), (7,1), (3,3)] 6 109 3927 1920 0 = true := by
  change ((109 == primeFloor 109) && verify row128 [(109,1), (17,1), (11,1), (7,1), (3,3)] 5 111 428043 207360 0 &&
    verify row129 [(17,1), (11,1), (7,1), (3,3)] 6 111 3927 1920 0) = true
  rw [row128_ok, row129_ok]
  rfl

private def row125 : Cert := .split 107 row126 row127

private lemma row125_ok : verify row125 [(17,1), (11,1), (7,1), (3,3)] 6 105 3927 1920 0 = true := by
  change ((107 == primeFloor 105) && verify row126 [(107,1), (17,1), (11,1), (7,1), (3,3)] 5 109 420189 203520 0 &&
    verify row127 [(17,1), (11,1), (7,1), (3,3)] 6 109 3927 1920 0) = true
  rw [row126_ok, row127_ok]
  rfl

private def row123 : Cert := .split 103 row124 row125

private lemma row123_ok : verify row123 [(17,1), (11,1), (7,1), (3,3)] 6 103 3927 1920 0 = true := by
  change ((103 == primeFloor 103) && verify row124 [(103,1), (17,1), (11,1), (7,1), (3,3)] 5 105 404481 195840 0 &&
    verify row125 [(17,1), (11,1), (7,1), (3,3)] 6 105 3927 1920 0) = true
  rw [row124_ok, row125_ok]
  rfl

private def row121 : Cert := .split 101 row122 row123

private lemma row121_ok : verify row121 [(17,1), (11,1), (7,1), (3,3)] 6 99 3927 1920 0 = true := by
  change ((101 == primeFloor 99) && verify row122 [(101,1), (17,1), (11,1), (7,1), (3,3)] 5 103 396627 192000 0 &&
    verify row123 [(17,1), (11,1), (7,1), (3,3)] 6 103 3927 1920 0) = true
  rw [row122_ok, row123_ok]
  rfl

private def row119 : Cert := .split 97 row120 row121

private lemma row119_ok : verify row119 [(17,1), (11,1), (7,1), (3,3)] 6 91 3927 1920 0 = true := by
  change ((97 == primeFloor 91) && verify row120 [(97,1), (17,1), (11,1), (7,1), (3,3)] 5 99 380919 184320 0 &&
    verify row121 [(17,1), (11,1), (7,1), (3,3)] 6 99 3927 1920 0) = true
  rw [row120_ok, row121_ok]
  rfl

private def row117 : Cert := .split 89 row118 row119

private lemma row117_ok : verify row117 [(17,1), (11,1), (7,1), (3,3)] 6 85 3927 1920 0 = true := by
  change ((89 == primeFloor 85) && verify row118 [(89,1), (17,1), (11,1), (7,1), (3,3)] 5 91 349503 168960 0 &&
    verify row119 [(17,1), (11,1), (7,1), (3,3)] 6 91 3927 1920 0) = true
  rw [row118_ok, row119_ok]
  rfl

private def row115 : Cert := .split 83 row116 row117

private lemma row115_ok : verify row115 [(17,1), (11,1), (7,1), (3,3)] 6 81 3927 1920 0 = true := by
  change ((83 == primeFloor 81) && verify row116 [(83,1), (17,1), (11,1), (7,1), (3,3)] 5 85 325941 157440 0 &&
    verify row117 [(17,1), (11,1), (7,1), (3,3)] 6 85 3927 1920 0) = true
  rw [row116_ok, row117_ok]
  rfl

private def row113 : Cert := .split 79 row114 row115

private lemma row113_ok : verify row113 [(17,1), (11,1), (7,1), (3,3)] 6 75 3927 1920 0 = true := by
  change ((79 == primeFloor 75) && verify row114 [(79,1), (17,1), (11,1), (7,1), (3,3)] 5 81 310233 149760 0 &&
    verify row115 [(17,1), (11,1), (7,1), (3,3)] 6 81 3927 1920 0) = true
  rw [row114_ok, row115_ok]
  rfl

private def row111 : Cert := .split 73 row112 row113

private lemma row111_ok : verify row111 [(17,1), (11,1), (7,1), (3,3)] 6 73 3927 1920 0 = true := by
  change ((73 == primeFloor 73) && verify row112 [(73,1), (17,1), (11,1), (7,1), (3,3)] 5 75 286671 138240 0 &&
    verify row113 [(17,1), (11,1), (7,1), (3,3)] 6 75 3927 1920 0) = true
  rw [row112_ok, row113_ok]
  rfl

private def row109 : Cert := .split 71 row110 row111

private lemma row109_ok : verify row109 [(17,1), (11,1), (7,1), (3,3)] 6 69 3927 1920 0 = true := by
  change ((71 == primeFloor 69) && verify row110 [(71,1), (17,1), (11,1), (7,1), (3,3)] 5 73 278817 134400 0 &&
    verify row111 [(17,1), (11,1), (7,1), (3,3)] 6 73 3927 1920 0) = true
  rw [row110_ok, row111_ok]
  rfl

private def row107 : Cert := .split 67 row108 row109

private lemma row107_ok : verify row107 [(17,1), (11,1), (7,1), (3,3)] 6 63 3927 1920 0 = true := by
  change ((67 == primeFloor 63) && verify row108 [(67,1), (17,1), (11,1), (7,1), (3,3)] 5 69 263109 126720 0 &&
    verify row109 [(17,1), (11,1), (7,1), (3,3)] 6 69 3927 1920 0) = true
  rw [row108_ok, row109_ok]
  rfl

private def row105 : Cert := .split 61 row106 row107

private lemma row105_ok : verify row105 [(17,1), (11,1), (7,1), (3,3)] 6 61 3927 1920 0 = true := by
  change ((61 == primeFloor 61) && verify row106 [(61,1), (17,1), (11,1), (7,1), (3,3)] 5 63 239547 115200 0 &&
    verify row107 [(17,1), (11,1), (7,1), (3,3)] 6 63 3927 1920 0) = true
  rw [row106_ok, row107_ok]
  rfl

private def row103 : Cert := .split 59 row104 row105

private lemma row103_ok : verify row103 [(17,1), (11,1), (7,1), (3,3)] 6 55 3927 1920 0 = true := by
  change ((59 == primeFloor 55) && verify row104 [(59,1), (17,1), (11,1), (7,1), (3,3)] 5 61 231693 111360 0 &&
    verify row105 [(17,1), (11,1), (7,1), (3,3)] 6 61 3927 1920 0) = true
  rw [row104_ok, row105_ok]
  rfl

private def row101 : Cert := .split 53 row102 row103

private lemma row101_ok : verify row101 [(17,1), (11,1), (7,1), (3,3)] 6 49 3927 1920 0 = true := by
  change ((53 == primeFloor 49) && verify row102 [(53,1), (17,1), (11,1), (7,1), (3,3)] 5 55 208131 99840 0 &&
    verify row103 [(17,1), (11,1), (7,1), (3,3)] 6 55 3927 1920 0) = true
  rw [row102_ok, row103_ok]
  rfl

private def row99 : Cert := .split 47 row100 row101

private lemma row99_ok : verify row99 [(17,1), (11,1), (7,1), (3,3)] 6 45 3927 1920 0 = true := by
  change ((47 == primeFloor 45) && verify row100 [(47,1), (17,1), (11,1), (7,1), (3,3)] 5 49 184569 88320 0 &&
    verify row101 [(17,1), (11,1), (7,1), (3,3)] 6 49 3927 1920 0) = true
  rw [row100_ok, row101_ok]
  rfl

private def row97 : Cert := .split 43 row98 row99

private lemma row97_ok : verify row97 [(17,1), (11,1), (7,1), (3,3)] 6 43 3927 1920 0 = true := by
  change ((43 == primeFloor 43) && verify row98 [(43,1), (17,1), (11,1), (7,1), (3,3)] 5 45 168861 80640 0 &&
    verify row99 [(17,1), (11,1), (7,1), (3,3)] 6 45 3927 1920 0) = true
  rw [row98_ok, row99_ok]
  rfl

private def row95 : Cert := .split 41 row96 row97

private lemma row95_ok : verify row95 [(17,1), (11,1), (7,1), (3,3)] 6 39 3927 1920 0 = true := by
  change ((41 == primeFloor 39) && verify row96 [(41,1), (17,1), (11,1), (7,1), (3,3)] 5 43 161007 76800 0 &&
    verify row97 [(17,1), (11,1), (7,1), (3,3)] 6 43 3927 1920 0) = true
  rw [row96_ok, row97_ok]
  rfl

private def row93 : Cert := .split 37 row94 row95

private lemma row93_ok : verify row93 [(17,1), (11,1), (7,1), (3,3)] 6 33 3927 1920 0 = true := by
  change ((37 == primeFloor 33) && verify row94 [(37,1), (17,1), (11,1), (7,1), (3,3)] 5 39 145299 69120 0 &&
    verify row95 [(17,1), (11,1), (7,1), (3,3)] 6 39 3927 1920 0) = true
  rw [row94_ok, row95_ok]
  rfl

private def row91 : Cert := .split 31 row92 row93

private lemma row91_ok : verify row91 [(17,1), (11,1), (7,1), (3,3)] 6 31 3927 1920 0 = true := by
  change ((31 == primeFloor 31) && verify row92 [(31,1), (17,1), (11,1), (7,1), (3,3)] 5 33 121737 57600 0 &&
    verify row93 [(17,1), (11,1), (7,1), (3,3)] 6 33 3927 1920 0) = true
  rw [row92_ok, row93_ok]
  rfl

private def row89 : Cert := .split 29 row90 row91

private lemma row89_ok : verify row89 [(17,1), (11,1), (7,1), (3,3)] 6 25 3927 1920 0 = true := by
  change ((29 == primeFloor 25) && verify row90 [(29,1), (17,1), (11,1), (7,1), (3,3)] 5 31 113883 53760 0 &&
    verify row91 [(17,1), (11,1), (7,1), (3,3)] 6 31 3927 1920 0) = true
  rw [row90_ok, row91_ok]
  rfl

private def row87 : Cert := .split 23 row88 row89

private lemma row87_ok : verify row87 [(17,1), (11,1), (7,1), (3,3)] 6 21 3927 1920 0 = true := by
  change ((23 == primeFloor 21) && verify row88 [(23,1), (17,1), (11,1), (7,1), (3,3)] 5 25 90321 42240 0 &&
    verify row89 [(17,1), (11,1), (7,1), (3,3)] 6 25 3927 1920 0) = true
  rw [row88_ok, row89_ok]
  rfl

private def row85 : Cert := .split 19 row86 row87

private lemma row85_ok : verify row85 [(17,1), (11,1), (7,1), (3,3)] 6 19 3927 1920 0 = true := by
  change ((19 == primeFloor 19) && verify row86 [(19,1), (17,1), (11,1), (7,1), (3,3)] 5 21 74613 34560 0 &&
    verify row87 [(17,1), (11,1), (7,1), (3,3)] 6 21 3927 1920 0) = true
  rw [row86_ok, row87_ok]
  rfl

private def row144 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row144_ok : verify row144 [(23,1), (19,1), (11,1), (7,1), (3,3)] 5 25 100947 47520 0 = true := by
  decide +kernel

private def row146 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row146_ok : verify row146 [(29,1), (19,1), (11,1), (7,1), (3,3)] 5 31 127281 60480 0 = true := by
  decide +kernel

private def row148 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row148_ok : verify row148 [(31,1), (19,1), (11,1), (7,1), (3,3)] 5 33 136059 64800 0 = true := by
  decide +kernel

private def row150 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row150_ok : verify row150 [(37,1), (19,1), (11,1), (7,1), (3,3)] 5 39 162393 77760 0 = true := by
  decide +kernel

private def row152 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row152_ok : verify row152 [(41,1), (19,1), (11,1), (7,1), (3,3)] 5 43 179949 86400 0 = true := by
  decide +kernel

private def row154 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row154_ok : verify row154 [(43,1), (19,1), (11,1), (7,1), (3,3)] 5 45 188727 90720 0 = true := by
  decide +kernel

private def row156 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row156_ok : verify row156 [(47,1), (19,1), (11,1), (7,1), (3,3)] 5 49 206283 99360 0 = true := by
  decide +kernel

private def row158 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row158_ok : verify row158 [(53,1), (19,1), (11,1), (7,1), (3,3)] 5 55 232617 112320 0 = true := by
  decide +kernel

private def row160 : Cert :=
  .seed 66 11 59

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row160_ok : verify row160 [(59,1), (19,1), (11,1), (7,1), (3,3)] 5 61 258951 125280 0 = true := by
  decide +kernel

private def row162 : Cert :=
  .seed 66 11 61

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row162_ok : verify row162 [(61,1), (19,1), (11,1), (7,1), (3,3)] 5 63 267729 129600 0 = true := by
  decide +kernel

private def row164 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row164_ok : verify row164 [(67,1), (19,1), (11,1), (7,1), (3,3)] 5 69 294063 142560 0 = true := by
  decide +kernel

private def row166 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row166_ok : verify row166 [(71,1), (19,1), (11,1), (7,1), (3,3)] 5 73 311619 151200 0 = true := by
  decide +kernel

private def row168 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row168_ok : verify row168 [(73,1), (19,1), (11,1), (7,1), (3,3)] 5 75 320397 155520 0 = true := by
  decide +kernel

private def row170 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row170_ok : verify row170 [(79,1), (19,1), (11,1), (7,1), (3,3)] 5 81 346731 168480 0 = true := by
  decide +kernel

private def row172 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row172_ok : verify row172 [(83,1), (19,1), (11,1), (7,1), (3,3)] 5 85 364287 177120 0 = true := by
  decide +kernel

private def row174 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row174_ok : verify row174 [(89,1), (19,1), (11,1), (7,1), (3,3)] 5 91 390621 190080 0 = true := by
  decide +kernel

private def row176 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row176_ok : verify row176 [(97,1), (19,1), (11,1), (7,1), (3,3)] 5 99 425733 207360 0 = true := by
  decide +kernel

private def row178 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row178_ok : verify row178 [(101,1), (19,1), (11,1), (7,1), (3,3)] 5 103 443289 216000 0 = true := by
  decide +kernel

private def row180 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row180_ok : verify row180 [(103,1), (19,1), (11,1), (7,1), (3,3)] 5 105 452067 220320 0 = true := by
  decide +kernel

private def row182 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row182_ok : verify row182 [(107,1), (19,1), (11,1), (7,1), (3,3)] 5 109 469623 228960 0 = true := by
  decide +kernel

private def row184 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row184_ok : verify row184 [(109,1), (19,1), (11,1), (7,1), (3,3)] 5 111 478401 233280 0 = true := by
  decide +kernel

private def row186 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row186_ok : verify row186 [(113,1), (19,1), (11,1), (7,1), (3,3)] 5 115 495957 241920 0 = true := by
  decide +kernel

private def row188 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row188_ok : verify row188 [(127,1), (19,1), (11,1), (7,1), (3,3)] 5 129 557403 272160 0 = true := by
  decide +kernel

private def row190 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row190_ok : verify row190 [(131,1), (19,1), (11,1), (7,1), (3,3)] 5 133 574959 280800 0 = true := by
  decide +kernel

private def row192 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row192_ok : verify row192 [(137,1), (19,1), (11,1), (7,1), (3,3)] 5 139 601293 293760 0 = true := by
  decide +kernel

private def row194 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row194_ok : verify row194 [(139,1), (19,1), (11,1), (7,1), (3,3)] 5 141 610071 298080 0 = true := by
  decide +kernel

private def row195 : Cert :=
  .split 149 (.seed 66 11 63) (.split 151 (.seed 66 11 63) (.split 157 (.seed 66 11 63) (.split 163 (.seed 66 11 63) (.split 167 (.seed 66 11 63) (.split 173 (.seed 66 11 63) (.split 179 (.seed 66 11 63) (.split 181 (.seed 66 11 63) (.split 191 (.seed 66 11 63) (.split 193 (.seed 66 11 63) (.split 197 (.seed 66 11 63) (.split 199 (.seed 66 11 63) (.split 211 (.seed 66 11 63) (.split 223 (.seed 66 11 63) (.split 227 (.seed 66 11 63) (.split 229 (.seed 66 11 63) (.split 233 (.seed 66 11 63) (.split 239 (.seed 66 11 63) (.split 241 (.seed 66 11 63) (.split 251 (.seed 66 11 63) (.split 257 (.seed 66 11 63) (.split 263 (.seed 66 11 63) (.split 269 (.seed 66 11 63) (.split 271 (.seed 66 11 63) (.split 277 (.seed 66 11 63) (.split 281 (.seed 66 11 63) (.split 283 (.seed 66 11 63) (.split 293 (.seed 66 11 63) (.split 307 (.seed 66 11 63) (.split 311 (.seed 66 11 63) (.split 313 (.seed 66 11 63) (.split 317 (.seed 66 11 63) (.split 331 (.seed 66 11 63) (.split 337 (.seed 66 11 63) (.split 347 (.seed 66 11 63) (.split 349 (.seed 66 11 63) (.split 353 (.seed 66 11 63) (.split 359 (.seed 66 11 63) (.split 367 (.seed 66 11 63) (.split 373 (.seed 66 11 63) (.split 379 (.seed 66 11 63) (.split 383 (.seed 66 11 63) (.split 389 (.seed 66 11 63) (.split 397 (.seed 66 11 63) (.split 401 (.seed 66 11 63) (.split 409 (.seed 66 11 63) (.split 419 (.seed 66 11 63) (.split 421 (.seed 66 11 63) (.split 431 (.seed 66 11 63) (.split 433 (.seed 66 11 63) (.split 439 (.seed 66 11 63) (.split 443 (.seed 66 11 63) (.split 449 (.seed 66 11 63) (.split 457 (.seed 66 11 63) (.split 461 (.seed 66 11 63) (.split 463 (.seed 66 11 63) (.split 467 (.seed 66 11 63) (.split 479 (.seed 66 11 63) (.split 487 (.seed 66 11 63) (.split 491 (.seed 66 11 63) (.split 499 (.seed 66 11 63) (.split 503 (.seed 66 11 63) (.split 509 (.seed 66 11 63) (.split 521 (.seed 66 11 63) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row195_ok : verify row195 [(19,1), (11,1), (7,1), (3,3)] 6 141 4389 2160 0 = true := by
  decide +kernel

private def row193 : Cert := .split 139 row194 row195

private lemma row193_ok : verify row193 [(19,1), (11,1), (7,1), (3,3)] 6 139 4389 2160 0 = true := by
  change ((139 == primeFloor 139) && verify row194 [(139,1), (19,1), (11,1), (7,1), (3,3)] 5 141 610071 298080 0 &&
    verify row195 [(19,1), (11,1), (7,1), (3,3)] 6 141 4389 2160 0) = true
  rw [row194_ok, row195_ok]
  rfl

private def row191 : Cert := .split 137 row192 row193

private lemma row191_ok : verify row191 [(19,1), (11,1), (7,1), (3,3)] 6 133 4389 2160 0 = true := by
  change ((137 == primeFloor 133) && verify row192 [(137,1), (19,1), (11,1), (7,1), (3,3)] 5 139 601293 293760 0 &&
    verify row193 [(19,1), (11,1), (7,1), (3,3)] 6 139 4389 2160 0) = true
  rw [row192_ok, row193_ok]
  rfl

private def row189 : Cert := .split 131 row190 row191

private lemma row189_ok : verify row189 [(19,1), (11,1), (7,1), (3,3)] 6 129 4389 2160 0 = true := by
  change ((131 == primeFloor 129) && verify row190 [(131,1), (19,1), (11,1), (7,1), (3,3)] 5 133 574959 280800 0 &&
    verify row191 [(19,1), (11,1), (7,1), (3,3)] 6 133 4389 2160 0) = true
  rw [row190_ok, row191_ok]
  rfl

private def row187 : Cert := .split 127 row188 row189

private lemma row187_ok : verify row187 [(19,1), (11,1), (7,1), (3,3)] 6 115 4389 2160 0 = true := by
  change ((127 == primeFloor 115) && verify row188 [(127,1), (19,1), (11,1), (7,1), (3,3)] 5 129 557403 272160 0 &&
    verify row189 [(19,1), (11,1), (7,1), (3,3)] 6 129 4389 2160 0) = true
  rw [row188_ok, row189_ok]
  rfl

private def row185 : Cert := .split 113 row186 row187

private lemma row185_ok : verify row185 [(19,1), (11,1), (7,1), (3,3)] 6 111 4389 2160 0 = true := by
  change ((113 == primeFloor 111) && verify row186 [(113,1), (19,1), (11,1), (7,1), (3,3)] 5 115 495957 241920 0 &&
    verify row187 [(19,1), (11,1), (7,1), (3,3)] 6 115 4389 2160 0) = true
  rw [row186_ok, row187_ok]
  rfl

private def row183 : Cert := .split 109 row184 row185

private lemma row183_ok : verify row183 [(19,1), (11,1), (7,1), (3,3)] 6 109 4389 2160 0 = true := by
  change ((109 == primeFloor 109) && verify row184 [(109,1), (19,1), (11,1), (7,1), (3,3)] 5 111 478401 233280 0 &&
    verify row185 [(19,1), (11,1), (7,1), (3,3)] 6 111 4389 2160 0) = true
  rw [row184_ok, row185_ok]
  rfl

private def row181 : Cert := .split 107 row182 row183

private lemma row181_ok : verify row181 [(19,1), (11,1), (7,1), (3,3)] 6 105 4389 2160 0 = true := by
  change ((107 == primeFloor 105) && verify row182 [(107,1), (19,1), (11,1), (7,1), (3,3)] 5 109 469623 228960 0 &&
    verify row183 [(19,1), (11,1), (7,1), (3,3)] 6 109 4389 2160 0) = true
  rw [row182_ok, row183_ok]
  rfl

private def row179 : Cert := .split 103 row180 row181

private lemma row179_ok : verify row179 [(19,1), (11,1), (7,1), (3,3)] 6 103 4389 2160 0 = true := by
  change ((103 == primeFloor 103) && verify row180 [(103,1), (19,1), (11,1), (7,1), (3,3)] 5 105 452067 220320 0 &&
    verify row181 [(19,1), (11,1), (7,1), (3,3)] 6 105 4389 2160 0) = true
  rw [row180_ok, row181_ok]
  rfl

private def row177 : Cert := .split 101 row178 row179

private lemma row177_ok : verify row177 [(19,1), (11,1), (7,1), (3,3)] 6 99 4389 2160 0 = true := by
  change ((101 == primeFloor 99) && verify row178 [(101,1), (19,1), (11,1), (7,1), (3,3)] 5 103 443289 216000 0 &&
    verify row179 [(19,1), (11,1), (7,1), (3,3)] 6 103 4389 2160 0) = true
  rw [row178_ok, row179_ok]
  rfl

private def row175 : Cert := .split 97 row176 row177

private lemma row175_ok : verify row175 [(19,1), (11,1), (7,1), (3,3)] 6 91 4389 2160 0 = true := by
  change ((97 == primeFloor 91) && verify row176 [(97,1), (19,1), (11,1), (7,1), (3,3)] 5 99 425733 207360 0 &&
    verify row177 [(19,1), (11,1), (7,1), (3,3)] 6 99 4389 2160 0) = true
  rw [row176_ok, row177_ok]
  rfl

private def row173 : Cert := .split 89 row174 row175

private lemma row173_ok : verify row173 [(19,1), (11,1), (7,1), (3,3)] 6 85 4389 2160 0 = true := by
  change ((89 == primeFloor 85) && verify row174 [(89,1), (19,1), (11,1), (7,1), (3,3)] 5 91 390621 190080 0 &&
    verify row175 [(19,1), (11,1), (7,1), (3,3)] 6 91 4389 2160 0) = true
  rw [row174_ok, row175_ok]
  rfl

private def row171 : Cert := .split 83 row172 row173

private lemma row171_ok : verify row171 [(19,1), (11,1), (7,1), (3,3)] 6 81 4389 2160 0 = true := by
  change ((83 == primeFloor 81) && verify row172 [(83,1), (19,1), (11,1), (7,1), (3,3)] 5 85 364287 177120 0 &&
    verify row173 [(19,1), (11,1), (7,1), (3,3)] 6 85 4389 2160 0) = true
  rw [row172_ok, row173_ok]
  rfl

private def row169 : Cert := .split 79 row170 row171

private lemma row169_ok : verify row169 [(19,1), (11,1), (7,1), (3,3)] 6 75 4389 2160 0 = true := by
  change ((79 == primeFloor 75) && verify row170 [(79,1), (19,1), (11,1), (7,1), (3,3)] 5 81 346731 168480 0 &&
    verify row171 [(19,1), (11,1), (7,1), (3,3)] 6 81 4389 2160 0) = true
  rw [row170_ok, row171_ok]
  rfl

private def row167 : Cert := .split 73 row168 row169

private lemma row167_ok : verify row167 [(19,1), (11,1), (7,1), (3,3)] 6 73 4389 2160 0 = true := by
  change ((73 == primeFloor 73) && verify row168 [(73,1), (19,1), (11,1), (7,1), (3,3)] 5 75 320397 155520 0 &&
    verify row169 [(19,1), (11,1), (7,1), (3,3)] 6 75 4389 2160 0) = true
  rw [row168_ok, row169_ok]
  rfl

private def row165 : Cert := .split 71 row166 row167

private lemma row165_ok : verify row165 [(19,1), (11,1), (7,1), (3,3)] 6 69 4389 2160 0 = true := by
  change ((71 == primeFloor 69) && verify row166 [(71,1), (19,1), (11,1), (7,1), (3,3)] 5 73 311619 151200 0 &&
    verify row167 [(19,1), (11,1), (7,1), (3,3)] 6 73 4389 2160 0) = true
  rw [row166_ok, row167_ok]
  rfl

private def row163 : Cert := .split 67 row164 row165

private lemma row163_ok : verify row163 [(19,1), (11,1), (7,1), (3,3)] 6 63 4389 2160 0 = true := by
  change ((67 == primeFloor 63) && verify row164 [(67,1), (19,1), (11,1), (7,1), (3,3)] 5 69 294063 142560 0 &&
    verify row165 [(19,1), (11,1), (7,1), (3,3)] 6 69 4389 2160 0) = true
  rw [row164_ok, row165_ok]
  rfl

private def row161 : Cert := .split 61 row162 row163

private lemma row161_ok : verify row161 [(19,1), (11,1), (7,1), (3,3)] 6 61 4389 2160 0 = true := by
  change ((61 == primeFloor 61) && verify row162 [(61,1), (19,1), (11,1), (7,1), (3,3)] 5 63 267729 129600 0 &&
    verify row163 [(19,1), (11,1), (7,1), (3,3)] 6 63 4389 2160 0) = true
  rw [row162_ok, row163_ok]
  rfl

private def row159 : Cert := .split 59 row160 row161

private lemma row159_ok : verify row159 [(19,1), (11,1), (7,1), (3,3)] 6 55 4389 2160 0 = true := by
  change ((59 == primeFloor 55) && verify row160 [(59,1), (19,1), (11,1), (7,1), (3,3)] 5 61 258951 125280 0 &&
    verify row161 [(19,1), (11,1), (7,1), (3,3)] 6 61 4389 2160 0) = true
  rw [row160_ok, row161_ok]
  rfl

private def row157 : Cert := .split 53 row158 row159

private lemma row157_ok : verify row157 [(19,1), (11,1), (7,1), (3,3)] 6 49 4389 2160 0 = true := by
  change ((53 == primeFloor 49) && verify row158 [(53,1), (19,1), (11,1), (7,1), (3,3)] 5 55 232617 112320 0 &&
    verify row159 [(19,1), (11,1), (7,1), (3,3)] 6 55 4389 2160 0) = true
  rw [row158_ok, row159_ok]
  rfl

private def row155 : Cert := .split 47 row156 row157

private lemma row155_ok : verify row155 [(19,1), (11,1), (7,1), (3,3)] 6 45 4389 2160 0 = true := by
  change ((47 == primeFloor 45) && verify row156 [(47,1), (19,1), (11,1), (7,1), (3,3)] 5 49 206283 99360 0 &&
    verify row157 [(19,1), (11,1), (7,1), (3,3)] 6 49 4389 2160 0) = true
  rw [row156_ok, row157_ok]
  rfl

private def row153 : Cert := .split 43 row154 row155

private lemma row153_ok : verify row153 [(19,1), (11,1), (7,1), (3,3)] 6 43 4389 2160 0 = true := by
  change ((43 == primeFloor 43) && verify row154 [(43,1), (19,1), (11,1), (7,1), (3,3)] 5 45 188727 90720 0 &&
    verify row155 [(19,1), (11,1), (7,1), (3,3)] 6 45 4389 2160 0) = true
  rw [row154_ok, row155_ok]
  rfl

private def row151 : Cert := .split 41 row152 row153

private lemma row151_ok : verify row151 [(19,1), (11,1), (7,1), (3,3)] 6 39 4389 2160 0 = true := by
  change ((41 == primeFloor 39) && verify row152 [(41,1), (19,1), (11,1), (7,1), (3,3)] 5 43 179949 86400 0 &&
    verify row153 [(19,1), (11,1), (7,1), (3,3)] 6 43 4389 2160 0) = true
  rw [row152_ok, row153_ok]
  rfl

private def row149 : Cert := .split 37 row150 row151

private lemma row149_ok : verify row149 [(19,1), (11,1), (7,1), (3,3)] 6 33 4389 2160 0 = true := by
  change ((37 == primeFloor 33) && verify row150 [(37,1), (19,1), (11,1), (7,1), (3,3)] 5 39 162393 77760 0 &&
    verify row151 [(19,1), (11,1), (7,1), (3,3)] 6 39 4389 2160 0) = true
  rw [row150_ok, row151_ok]
  rfl

private def row147 : Cert := .split 31 row148 row149

private lemma row147_ok : verify row147 [(19,1), (11,1), (7,1), (3,3)] 6 31 4389 2160 0 = true := by
  change ((31 == primeFloor 31) && verify row148 [(31,1), (19,1), (11,1), (7,1), (3,3)] 5 33 136059 64800 0 &&
    verify row149 [(19,1), (11,1), (7,1), (3,3)] 6 33 4389 2160 0) = true
  rw [row148_ok, row149_ok]
  rfl

private def row145 : Cert := .split 29 row146 row147

private lemma row145_ok : verify row145 [(19,1), (11,1), (7,1), (3,3)] 6 25 4389 2160 0 = true := by
  change ((29 == primeFloor 25) && verify row146 [(29,1), (19,1), (11,1), (7,1), (3,3)] 5 31 127281 60480 0 &&
    verify row147 [(19,1), (11,1), (7,1), (3,3)] 6 31 4389 2160 0) = true
  rw [row146_ok, row147_ok]
  rfl

private def row143 : Cert := .split 23 row144 row145

private lemma row143_ok : verify row143 [(19,1), (11,1), (7,1), (3,3)] 6 21 4389 2160 0 = true := by
  change ((23 == primeFloor 21) && verify row144 [(23,1), (19,1), (11,1), (7,1), (3,3)] 5 25 100947 47520 0 &&
    verify row145 [(19,1), (11,1), (7,1), (3,3)] 6 25 4389 2160 0) = true
  rw [row144_ok, row145_ok]
  rfl

private def row198 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row198_ok : verify row198 [(29,1), (23,1), (11,1), (7,1), (3,3)] 5 31 154077 73920 0 = true := by
  decide +kernel

private def row200 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row200_ok : verify row200 [(31,1), (23,1), (11,1), (7,1), (3,3)] 5 33 164703 79200 0 = true := by
  decide +kernel

private def row202 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row202_ok : verify row202 [(37,1), (23,1), (11,1), (7,1), (3,3)] 5 39 196581 95040 0 = true := by
  decide +kernel

private def row204 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row204_ok : verify row204 [(41,1), (23,1), (11,1), (7,1), (3,3)] 5 43 217833 105600 0 = true := by
  decide +kernel

private def row206 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row206_ok : verify row206 [(43,1), (23,1), (11,1), (7,1), (3,3)] 5 45 228459 110880 0 = true := by
  decide +kernel

private def row208 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row208_ok : verify row208 [(47,1), (23,1), (11,1), (7,1), (3,3)] 5 49 249711 121440 0 = true := by
  decide +kernel

private def row210 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row210_ok : verify row210 [(53,1), (23,1), (11,1), (7,1), (3,3)] 5 55 281589 137280 0 = true := by
  decide +kernel

private def row212 : Cert :=
  .seed 66 10 59

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row212_ok : verify row212 [(59,1), (23,1), (11,1), (7,1), (3,3)] 5 61 313467 153120 0 = true := by
  decide +kernel

private def row214 : Cert :=
  .seed 66 10 61

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row214_ok : verify row214 [(61,1), (23,1), (11,1), (7,1), (3,3)] 5 63 324093 158400 0 = true := by
  decide +kernel

private def row216 : Cert :=
  .seed 66 10 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row216_ok : verify row216 [(67,1), (23,1), (11,1), (7,1), (3,3)] 5 69 355971 174240 0 = true := by
  decide +kernel

private def row218 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row218_ok : verify row218 [(71,1), (23,1), (11,1), (7,1), (3,3)] 5 73 377223 184800 0 = true := by
  decide +kernel

private def row220 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row220_ok : verify row220 [(73,1), (23,1), (11,1), (7,1), (3,3)] 5 75 387849 190080 0 = true := by
  decide +kernel

private def row222 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row222_ok : verify row222 [(79,1), (23,1), (11,1), (7,1), (3,3)] 5 81 419727 205920 0 = true := by
  decide +kernel

private def row224 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row224_ok : verify row224 [(83,1), (23,1), (11,1), (7,1), (3,3)] 5 85 440979 216480 0 = true := by
  decide +kernel

private def row226 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row226_ok : verify row226 [(89,1), (23,1), (11,1), (7,1), (3,3)] 5 91 472857 232320 0 = true := by
  decide +kernel

private def row228 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row228_ok : verify row228 [(97,1), (23,1), (11,1), (7,1), (3,3)] 5 99 515361 253440 0 = true := by
  decide +kernel

private def row230 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row230_ok : verify row230 [(101,1), (23,1), (11,1), (7,1), (3,3)] 5 103 536613 264000 0 = true := by
  decide +kernel

private def row232 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row232_ok : verify row232 [(103,1), (23,1), (11,1), (7,1), (3,3)] 5 105 547239 269280 0 = true := by
  decide +kernel

private def row234 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row234_ok : verify row234 [(107,1), (23,1), (11,1), (7,1), (3,3)] 5 109 568491 279840 0 = true := by
  decide +kernel

private def row236 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row236_ok : verify row236 [(109,1), (23,1), (11,1), (7,1), (3,3)] 5 111 579117 285120 0 = true := by
  decide +kernel

private def row238 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row238_ok : verify row238 [(113,1), (23,1), (11,1), (7,1), (3,3)] 5 115 600369 295680 0 = true := by
  decide +kernel

private def row240 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row240_ok : verify row240 [(127,1), (23,1), (11,1), (7,1), (3,3)] 5 129 674751 332640 0 = true := by
  decide +kernel

private def row242 : Cert :=
  .seed 66 11 69

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row242_ok : verify row242 [(131,1), (23,1), (11,1), (7,1), (3,3)] 5 133 696003 343200 0 = true := by
  decide +kernel

private def row243 : Cert :=
  .split 137 (.seed 66 11 69) (.split 139 (.seed 66 11 69) (.split 149 (.seed 66 11 69) (.split 151 (.seed 66 11 69) (.split 157 (.seed 66 11 69) (.split 163 (.seed 66 11 69) (.split 167 (.seed 66 11 69) (.split 173 (.seed 66 11 69) (.split 179 (.seed 66 11 69) (.split 181 (.seed 66 11 69) (.split 191 (.seed 66 11 69) (.split 193 (.seed 66 11 69) (.split 197 (.seed 66 11 69) (.split 199 (.seed 66 11 69) (.split 211 (.seed 66 11 69) (.split 223 (.seed 66 11 69) (.split 227 (.seed 66 11 69) (.split 229 (.seed 66 11 69) (.split 233 (.seed 66 11 69) (.split 239 (.seed 66 11 69) (.split 241 (.seed 66 11 69) (.split 251 (.seed 66 11 69) (.split 257 (.seed 66 11 69) (.split 263 (.seed 66 11 69) (.split 269 (.seed 66 11 69) (.split 271 (.seed 66 11 69) (.split 277 (.seed 66 11 69) (.split 281 (.seed 66 11 69) (.split 283 (.seed 66 11 69) (.split 293 (.seed 66 11 69) (.split 307 (.seed 66 11 69) (.split 311 (.seed 66 11 69) (.split 313 (.seed 66 11 69) (.split 317 (.seed 66 11 69) (.split 331 (.seed 66 11 69) (.split 337 (.seed 66 11 69) (.split 347 (.seed 66 11 69) (.split 349 (.seed 66 11 69) (.split 353 (.seed 66 11 69) (.split 359 (.seed 66 11 69) (.split 367 (.seed 66 11 69) (.split 373 (.seed 66 11 69) (.split 379 (.seed 66 11 69) (.split 383 (.seed 66 11 69) (.split 389 (.seed 66 11 69) (.split 397 (.seed 66 11 69) (.split 401 (.seed 66 11 69) (.split 409 (.seed 66 11 69) (.split 419 (.seed 66 11 69) (.split 421 (.seed 66 11 69) (.split 431 (.seed 66 11 69) (.split 433 (.seed 66 11 69) (.split 439 (.seed 66 11 69) (.split 443 (.seed 66 11 69) (.split 449 (.seed 66 11 69) (.split 457 (.seed 66 11 69) (.split 461 (.seed 66 11 69) (.split 463 (.seed 66 11 69) (.split 467 (.seed 66 11 69) (.split 479 (.seed 66 11 69) (.split 487 (.seed 66 11 69) (.split 491 (.seed 66 11 69) (.split 499 (.seed 66 11 69) (.split 503 (.seed 66 11 69) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row243_ok : verify row243 [(23,1), (11,1), (7,1), (3,3)] 6 133 5313 2640 0 = true := by
  decide +kernel

private def row241 : Cert := .split 131 row242 row243

private lemma row241_ok : verify row241 [(23,1), (11,1), (7,1), (3,3)] 6 129 5313 2640 0 = true := by
  change ((131 == primeFloor 129) && verify row242 [(131,1), (23,1), (11,1), (7,1), (3,3)] 5 133 696003 343200 0 &&
    verify row243 [(23,1), (11,1), (7,1), (3,3)] 6 133 5313 2640 0) = true
  rw [row242_ok, row243_ok]
  rfl

private def row239 : Cert := .split 127 row240 row241

private lemma row239_ok : verify row239 [(23,1), (11,1), (7,1), (3,3)] 6 115 5313 2640 0 = true := by
  change ((127 == primeFloor 115) && verify row240 [(127,1), (23,1), (11,1), (7,1), (3,3)] 5 129 674751 332640 0 &&
    verify row241 [(23,1), (11,1), (7,1), (3,3)] 6 129 5313 2640 0) = true
  rw [row240_ok, row241_ok]
  rfl

private def row237 : Cert := .split 113 row238 row239

private lemma row237_ok : verify row237 [(23,1), (11,1), (7,1), (3,3)] 6 111 5313 2640 0 = true := by
  change ((113 == primeFloor 111) && verify row238 [(113,1), (23,1), (11,1), (7,1), (3,3)] 5 115 600369 295680 0 &&
    verify row239 [(23,1), (11,1), (7,1), (3,3)] 6 115 5313 2640 0) = true
  rw [row238_ok, row239_ok]
  rfl

private def row235 : Cert := .split 109 row236 row237

private lemma row235_ok : verify row235 [(23,1), (11,1), (7,1), (3,3)] 6 109 5313 2640 0 = true := by
  change ((109 == primeFloor 109) && verify row236 [(109,1), (23,1), (11,1), (7,1), (3,3)] 5 111 579117 285120 0 &&
    verify row237 [(23,1), (11,1), (7,1), (3,3)] 6 111 5313 2640 0) = true
  rw [row236_ok, row237_ok]
  rfl

private def row233 : Cert := .split 107 row234 row235

private lemma row233_ok : verify row233 [(23,1), (11,1), (7,1), (3,3)] 6 105 5313 2640 0 = true := by
  change ((107 == primeFloor 105) && verify row234 [(107,1), (23,1), (11,1), (7,1), (3,3)] 5 109 568491 279840 0 &&
    verify row235 [(23,1), (11,1), (7,1), (3,3)] 6 109 5313 2640 0) = true
  rw [row234_ok, row235_ok]
  rfl

private def row231 : Cert := .split 103 row232 row233

private lemma row231_ok : verify row231 [(23,1), (11,1), (7,1), (3,3)] 6 103 5313 2640 0 = true := by
  change ((103 == primeFloor 103) && verify row232 [(103,1), (23,1), (11,1), (7,1), (3,3)] 5 105 547239 269280 0 &&
    verify row233 [(23,1), (11,1), (7,1), (3,3)] 6 105 5313 2640 0) = true
  rw [row232_ok, row233_ok]
  rfl

private def row229 : Cert := .split 101 row230 row231

private lemma row229_ok : verify row229 [(23,1), (11,1), (7,1), (3,3)] 6 99 5313 2640 0 = true := by
  change ((101 == primeFloor 99) && verify row230 [(101,1), (23,1), (11,1), (7,1), (3,3)] 5 103 536613 264000 0 &&
    verify row231 [(23,1), (11,1), (7,1), (3,3)] 6 103 5313 2640 0) = true
  rw [row230_ok, row231_ok]
  rfl

private def row227 : Cert := .split 97 row228 row229

private lemma row227_ok : verify row227 [(23,1), (11,1), (7,1), (3,3)] 6 91 5313 2640 0 = true := by
  change ((97 == primeFloor 91) && verify row228 [(97,1), (23,1), (11,1), (7,1), (3,3)] 5 99 515361 253440 0 &&
    verify row229 [(23,1), (11,1), (7,1), (3,3)] 6 99 5313 2640 0) = true
  rw [row228_ok, row229_ok]
  rfl

private def row225 : Cert := .split 89 row226 row227

private lemma row225_ok : verify row225 [(23,1), (11,1), (7,1), (3,3)] 6 85 5313 2640 0 = true := by
  change ((89 == primeFloor 85) && verify row226 [(89,1), (23,1), (11,1), (7,1), (3,3)] 5 91 472857 232320 0 &&
    verify row227 [(23,1), (11,1), (7,1), (3,3)] 6 91 5313 2640 0) = true
  rw [row226_ok, row227_ok]
  rfl

private def row223 : Cert := .split 83 row224 row225

private lemma row223_ok : verify row223 [(23,1), (11,1), (7,1), (3,3)] 6 81 5313 2640 0 = true := by
  change ((83 == primeFloor 81) && verify row224 [(83,1), (23,1), (11,1), (7,1), (3,3)] 5 85 440979 216480 0 &&
    verify row225 [(23,1), (11,1), (7,1), (3,3)] 6 85 5313 2640 0) = true
  rw [row224_ok, row225_ok]
  rfl

private def row221 : Cert := .split 79 row222 row223

private lemma row221_ok : verify row221 [(23,1), (11,1), (7,1), (3,3)] 6 75 5313 2640 0 = true := by
  change ((79 == primeFloor 75) && verify row222 [(79,1), (23,1), (11,1), (7,1), (3,3)] 5 81 419727 205920 0 &&
    verify row223 [(23,1), (11,1), (7,1), (3,3)] 6 81 5313 2640 0) = true
  rw [row222_ok, row223_ok]
  rfl

private def row219 : Cert := .split 73 row220 row221

private lemma row219_ok : verify row219 [(23,1), (11,1), (7,1), (3,3)] 6 73 5313 2640 0 = true := by
  change ((73 == primeFloor 73) && verify row220 [(73,1), (23,1), (11,1), (7,1), (3,3)] 5 75 387849 190080 0 &&
    verify row221 [(23,1), (11,1), (7,1), (3,3)] 6 75 5313 2640 0) = true
  rw [row220_ok, row221_ok]
  rfl

private def row217 : Cert := .split 71 row218 row219

private lemma row217_ok : verify row217 [(23,1), (11,1), (7,1), (3,3)] 6 69 5313 2640 0 = true := by
  change ((71 == primeFloor 69) && verify row218 [(71,1), (23,1), (11,1), (7,1), (3,3)] 5 73 377223 184800 0 &&
    verify row219 [(23,1), (11,1), (7,1), (3,3)] 6 73 5313 2640 0) = true
  rw [row218_ok, row219_ok]
  rfl

private def row215 : Cert := .split 67 row216 row217

private lemma row215_ok : verify row215 [(23,1), (11,1), (7,1), (3,3)] 6 63 5313 2640 0 = true := by
  change ((67 == primeFloor 63) && verify row216 [(67,1), (23,1), (11,1), (7,1), (3,3)] 5 69 355971 174240 0 &&
    verify row217 [(23,1), (11,1), (7,1), (3,3)] 6 69 5313 2640 0) = true
  rw [row216_ok, row217_ok]
  rfl

private def row213 : Cert := .split 61 row214 row215

private lemma row213_ok : verify row213 [(23,1), (11,1), (7,1), (3,3)] 6 61 5313 2640 0 = true := by
  change ((61 == primeFloor 61) && verify row214 [(61,1), (23,1), (11,1), (7,1), (3,3)] 5 63 324093 158400 0 &&
    verify row215 [(23,1), (11,1), (7,1), (3,3)] 6 63 5313 2640 0) = true
  rw [row214_ok, row215_ok]
  rfl

private def row211 : Cert := .split 59 row212 row213

private lemma row211_ok : verify row211 [(23,1), (11,1), (7,1), (3,3)] 6 55 5313 2640 0 = true := by
  change ((59 == primeFloor 55) && verify row212 [(59,1), (23,1), (11,1), (7,1), (3,3)] 5 61 313467 153120 0 &&
    verify row213 [(23,1), (11,1), (7,1), (3,3)] 6 61 5313 2640 0) = true
  rw [row212_ok, row213_ok]
  rfl

private def row209 : Cert := .split 53 row210 row211

private lemma row209_ok : verify row209 [(23,1), (11,1), (7,1), (3,3)] 6 49 5313 2640 0 = true := by
  change ((53 == primeFloor 49) && verify row210 [(53,1), (23,1), (11,1), (7,1), (3,3)] 5 55 281589 137280 0 &&
    verify row211 [(23,1), (11,1), (7,1), (3,3)] 6 55 5313 2640 0) = true
  rw [row210_ok, row211_ok]
  rfl

private def row207 : Cert := .split 47 row208 row209

private lemma row207_ok : verify row207 [(23,1), (11,1), (7,1), (3,3)] 6 45 5313 2640 0 = true := by
  change ((47 == primeFloor 45) && verify row208 [(47,1), (23,1), (11,1), (7,1), (3,3)] 5 49 249711 121440 0 &&
    verify row209 [(23,1), (11,1), (7,1), (3,3)] 6 49 5313 2640 0) = true
  rw [row208_ok, row209_ok]
  rfl

private def row205 : Cert := .split 43 row206 row207

private lemma row205_ok : verify row205 [(23,1), (11,1), (7,1), (3,3)] 6 43 5313 2640 0 = true := by
  change ((43 == primeFloor 43) && verify row206 [(43,1), (23,1), (11,1), (7,1), (3,3)] 5 45 228459 110880 0 &&
    verify row207 [(23,1), (11,1), (7,1), (3,3)] 6 45 5313 2640 0) = true
  rw [row206_ok, row207_ok]
  rfl

private def row203 : Cert := .split 41 row204 row205

private lemma row203_ok : verify row203 [(23,1), (11,1), (7,1), (3,3)] 6 39 5313 2640 0 = true := by
  change ((41 == primeFloor 39) && verify row204 [(41,1), (23,1), (11,1), (7,1), (3,3)] 5 43 217833 105600 0 &&
    verify row205 [(23,1), (11,1), (7,1), (3,3)] 6 43 5313 2640 0) = true
  rw [row204_ok, row205_ok]
  rfl

private def row201 : Cert := .split 37 row202 row203

private lemma row201_ok : verify row201 [(23,1), (11,1), (7,1), (3,3)] 6 33 5313 2640 0 = true := by
  change ((37 == primeFloor 33) && verify row202 [(37,1), (23,1), (11,1), (7,1), (3,3)] 5 39 196581 95040 0 &&
    verify row203 [(23,1), (11,1), (7,1), (3,3)] 6 39 5313 2640 0) = true
  rw [row202_ok, row203_ok]
  rfl

private def row199 : Cert := .split 31 row200 row201

private lemma row199_ok : verify row199 [(23,1), (11,1), (7,1), (3,3)] 6 31 5313 2640 0 = true := by
  change ((31 == primeFloor 31) && verify row200 [(31,1), (23,1), (11,1), (7,1), (3,3)] 5 33 164703 79200 0 &&
    verify row201 [(23,1), (11,1), (7,1), (3,3)] 6 33 5313 2640 0) = true
  rw [row200_ok, row201_ok]
  rfl

private def row197 : Cert := .split 29 row198 row199

private lemma row197_ok : verify row197 [(23,1), (11,1), (7,1), (3,3)] 6 25 5313 2640 0 = true := by
  change ((29 == primeFloor 25) && verify row198 [(29,1), (23,1), (11,1), (7,1), (3,3)] 5 31 154077 73920 0 &&
    verify row199 [(23,1), (11,1), (7,1), (3,3)] 6 31 5313 2640 0) = true
  rw [row198_ok, row199_ok]
  rfl

private def row244 : Cert :=
  .split 29 (.seed 66 11 77) (.split 31 (.seed 66 11 77) (.split 37 (.seed 66 10 63) (.split 41 (.seed 66 10 63) (.split 43 (.seed 66 10 63) (.split 47 (.seed 66 10 63) (.split 53 (.seed 66 10 63) (.split 59 (.seed 66 10 63) (.split 61 (.seed 66 10 63) (.split 67 (.seed 66 10 67) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 77) (.split 83 (.seed 66 10 77) (.split 89 (.seed 66 10 77) (.split 97 (.seed 66 10 77) (.split 101 (.seed 66 10 77) (.split 103 (.seed 66 10 77) (.split 107 (.seed 66 10 77) (.split 109 (.seed 66 10 77) (.split 113 (.seed 66 10 77) (.split 127 (.seed 66 10 77) (.split 131 (.seed 66 10 77) (.split 137 (.seed 66 10 77) (.split 139 (.seed 66 10 77) (.split 149 (.seed 66 10 77) (.split 151 (.seed 66 10 77) (.split 157 (.seed 66 10 77) (.split 163 (.seed 66 10 77) (.split 167 (.seed 66 10 77) (.stop))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row244_ok : verify row244 [(11,1), (7,1), (3,3)] 7 25 231 120 0 = true := by
  decide +kernel

private def row196 : Cert := .split 23 row197 row244

private lemma row196_ok : verify row196 [(11,1), (7,1), (3,3)] 7 21 231 120 0 = true := by
  change ((23 == primeFloor 21) && verify row197 [(23,1), (11,1), (7,1), (3,3)] 6 25 5313 2640 0 &&
    verify row244 [(11,1), (7,1), (3,3)] 7 25 231 120 0) = true
  rw [row197_ok, row244_ok]
  rfl

private def row142 : Cert := .split 19 row143 row196

private lemma row142_ok : verify row142 [(11,1), (7,1), (3,3)] 7 19 231 120 0 = true := by
  change ((19 == primeFloor 19) && verify row143 [(19,1), (11,1), (7,1), (3,3)] 6 21 4389 2160 0 &&
    verify row196 [(11,1), (7,1), (3,3)] 7 21 231 120 0) = true
  rw [row143_ok, row196_ok]
  rfl

private def row84 : Cert := .split 17 row85 row142

private lemma row84_ok : verify row84 [(11,1), (7,1), (3,3)] 7 15 231 120 0 = true := by
  change ((17 == primeFloor 15) && verify row85 [(17,1), (11,1), (7,1), (3,3)] 6 19 3927 1920 0 &&
    verify row142 [(11,1), (7,1), (3,3)] 7 19 231 120 0) = true
  rw [row85_ok, row142_ok]
  rfl

private def row82 : Cert := .split 13 row83 row84

private lemma row82_ok : verify row82 [(11,1), (7,1), (3,3)] 7 13 231 120 0 = true := by
  change ((13 == primeFloor 13) && verify row83 [(13,1), (11,1), (7,1), (3,3)] 6 15 3003 1440 0 &&
    verify row84 [(11,1), (7,1), (3,3)] 7 15 231 120 0) = true
  rw [row83_ok, row84_ok]
  rfl

private def row248 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row248_ok : verify row248 [(19,1), (17,1), (13,1), (7,1), (3,3)] 5 21 88179 41472 0 = true := by
  decide +kernel

private def row250 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row250_ok : verify row250 [(23,1), (17,1), (13,1), (7,1), (3,3)] 5 25 106743 50688 0 = true := by
  decide +kernel

private def row252 : Cert :=
  .seed 66 11 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row252_ok : verify row252 [(29,1), (17,1), (13,1), (7,1), (3,3)] 5 31 134589 64512 0 = true := by
  decide +kernel

private def row254 : Cert :=
  .seed 66 11 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row254_ok : verify row254 [(31,1), (17,1), (13,1), (7,1), (3,3)] 5 33 143871 69120 0 = true := by
  decide +kernel

private def row256 : Cert :=
  .seed 66 11 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row256_ok : verify row256 [(37,1), (17,1), (13,1), (7,1), (3,3)] 5 39 171717 82944 0 = true := by
  decide +kernel

private def row258 : Cert :=
  .seed 66 11 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row258_ok : verify row258 [(41,1), (17,1), (13,1), (7,1), (3,3)] 5 43 190281 92160 0 = true := by
  decide +kernel

private def row260 : Cert :=
  .seed 66 11 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row260_ok : verify row260 [(43,1), (17,1), (13,1), (7,1), (3,3)] 5 45 199563 96768 0 = true := by
  decide +kernel

private def row262 : Cert :=
  .seed 66 10 47

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row262_ok : verify row262 [(47,1), (17,1), (13,1), (7,1), (3,3)] 5 49 218127 105984 0 = true := by
  decide +kernel

private def row264 : Cert :=
  .seed 66 10 51

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row264_ok : verify row264 [(53,1), (17,1), (13,1), (7,1), (3,3)] 5 55 245973 119808 0 = true := by
  decide +kernel

private def row266 : Cert :=
  .seed 66 11 59

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row266_ok : verify row266 [(59,1), (17,1), (13,1), (7,1), (3,3)] 5 61 273819 133632 0 = true := by
  decide +kernel

private def row268 : Cert :=
  .seed 66 11 61

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row268_ok : verify row268 [(61,1), (17,1), (13,1), (7,1), (3,3)] 5 63 283101 138240 0 = true := by
  decide +kernel

private def row270 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row270_ok : verify row270 [(67,1), (17,1), (13,1), (7,1), (3,3)] 5 69 310947 152064 0 = true := by
  decide +kernel

private def row272 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row272_ok : verify row272 [(71,1), (17,1), (13,1), (7,1), (3,3)] 5 73 329511 161280 0 = true := by
  decide +kernel

private def row274 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row274_ok : verify row274 [(73,1), (17,1), (13,1), (7,1), (3,3)] 5 75 338793 165888 0 = true := by
  decide +kernel

private def row276 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row276_ok : verify row276 [(79,1), (17,1), (13,1), (7,1), (3,3)] 5 81 366639 179712 0 = true := by
  decide +kernel

private def row278 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row278_ok : verify row278 [(83,1), (17,1), (13,1), (7,1), (3,3)] 5 85 385203 188928 0 = true := by
  decide +kernel

private def row280 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row280_ok : verify row280 [(89,1), (17,1), (13,1), (7,1), (3,3)] 5 91 413049 202752 0 = true := by
  decide +kernel

private def row282 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row282_ok : verify row282 [(97,1), (17,1), (13,1), (7,1), (3,3)] 5 99 450177 221184 0 = true := by
  decide +kernel

private def row284 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row284_ok : verify row284 [(101,1), (17,1), (13,1), (7,1), (3,3)] 5 103 468741 230400 0 = true := by
  decide +kernel

private def row286 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row286_ok : verify row286 [(103,1), (17,1), (13,1), (7,1), (3,3)] 5 105 478023 235008 0 = true := by
  decide +kernel

private def row288 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row288_ok : verify row288 [(107,1), (17,1), (13,1), (7,1), (3,3)] 5 109 496587 244224 0 = true := by
  decide +kernel

private def row290 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row290_ok : verify row290 [(109,1), (17,1), (13,1), (7,1), (3,3)] 5 111 505869 248832 0 = true := by
  decide +kernel

private def row292 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row292_ok : verify row292 [(113,1), (17,1), (13,1), (7,1), (3,3)] 5 115 524433 258048 0 = true := by
  decide +kernel

private def row294 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row294_ok : verify row294 [(127,1), (17,1), (13,1), (7,1), (3,3)] 5 129 589407 290304 0 = true := by
  decide +kernel

private def row296 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row296_ok : verify row296 [(131,1), (17,1), (13,1), (7,1), (3,3)] 5 133 607971 299520 0 = true := by
  decide +kernel

private def row298 : Cert :=
  .seed 66 11 63

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row298_ok : verify row298 [(137,1), (17,1), (13,1), (7,1), (3,3)] 5 139 635817 313344 0 = true := by
  decide +kernel

private def row299 : Cert :=
  .split 139 (.seed 66 11 63) (.split 149 (.seed 66 11 63) (.split 151 (.seed 66 11 63) (.split 157 (.seed 66 11 63) (.split 163 (.seed 66 11 63) (.split 167 (.seed 66 11 63) (.split 173 (.seed 66 11 63) (.split 179 (.seed 66 11 63) (.split 181 (.seed 66 11 63) (.split 191 (.seed 66 11 63) (.split 193 (.seed 66 11 63) (.split 197 (.seed 66 11 63) (.split 199 (.seed 66 11 63) (.split 211 (.seed 66 11 63) (.split 223 (.seed 66 11 63) (.split 227 (.seed 66 11 63) (.split 229 (.seed 66 11 63) (.split 233 (.seed 66 11 63) (.split 239 (.seed 66 11 63) (.split 241 (.seed 66 11 63) (.split 251 (.seed 66 11 63) (.split 257 (.seed 66 11 63) (.split 263 (.seed 66 11 63) (.split 269 (.seed 66 11 63) (.split 271 (.seed 66 11 63) (.split 277 (.seed 66 11 63) (.split 281 (.seed 66 11 63) (.split 283 (.seed 66 11 63) (.split 293 (.seed 66 11 63) (.split 307 (.seed 66 11 63) (.split 311 (.seed 66 11 63) (.split 313 (.seed 66 11 63) (.split 317 (.seed 66 11 63) (.split 331 (.seed 66 11 63) (.split 337 (.seed 66 11 63) (.split 347 (.seed 66 11 63) (.split 349 (.seed 66 11 63) (.split 353 (.seed 66 11 63) (.split 359 (.seed 66 11 63) (.split 367 (.seed 66 11 63) (.split 373 (.seed 66 11 63) (.split 379 (.seed 66 11 63) (.split 383 (.seed 66 11 63) (.split 389 (.seed 66 11 63) (.split 397 (.seed 66 11 63) (.split 401 (.seed 66 11 63) (.split 409 (.seed 66 11 63) (.split 419 (.seed 66 11 63) (.split 421 (.seed 66 11 63) (.split 431 (.seed 66 11 63) (.split 433 (.seed 66 11 63) (.split 439 (.seed 66 11 63) (.split 443 (.seed 66 11 63) (.split 449 (.seed 66 11 63) (.split 457 (.seed 66 11 63) (.split 461 (.seed 66 11 63) (.split 463 (.seed 66 11 63) (.split 467 (.seed 66 11 63) (.split 479 (.seed 66 11 63) (.split 487 (.seed 66 11 63) (.split 491 (.seed 66 11 63) (.split 499 (.seed 66 11 63) (.split 503 (.seed 66 11 63) (.split 509 (.seed 66 11 63) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row299_ok : verify row299 [(17,1), (13,1), (7,1), (3,3)] 6 139 4641 2304 0 = true := by
  decide +kernel

private def row297 : Cert := .split 137 row298 row299

private lemma row297_ok : verify row297 [(17,1), (13,1), (7,1), (3,3)] 6 133 4641 2304 0 = true := by
  change ((137 == primeFloor 133) && verify row298 [(137,1), (17,1), (13,1), (7,1), (3,3)] 5 139 635817 313344 0 &&
    verify row299 [(17,1), (13,1), (7,1), (3,3)] 6 139 4641 2304 0) = true
  rw [row298_ok, row299_ok]
  rfl

private def row295 : Cert := .split 131 row296 row297

private lemma row295_ok : verify row295 [(17,1), (13,1), (7,1), (3,3)] 6 129 4641 2304 0 = true := by
  change ((131 == primeFloor 129) && verify row296 [(131,1), (17,1), (13,1), (7,1), (3,3)] 5 133 607971 299520 0 &&
    verify row297 [(17,1), (13,1), (7,1), (3,3)] 6 133 4641 2304 0) = true
  rw [row296_ok, row297_ok]
  rfl

private def row293 : Cert := .split 127 row294 row295

private lemma row293_ok : verify row293 [(17,1), (13,1), (7,1), (3,3)] 6 115 4641 2304 0 = true := by
  change ((127 == primeFloor 115) && verify row294 [(127,1), (17,1), (13,1), (7,1), (3,3)] 5 129 589407 290304 0 &&
    verify row295 [(17,1), (13,1), (7,1), (3,3)] 6 129 4641 2304 0) = true
  rw [row294_ok, row295_ok]
  rfl

private def row291 : Cert := .split 113 row292 row293

private lemma row291_ok : verify row291 [(17,1), (13,1), (7,1), (3,3)] 6 111 4641 2304 0 = true := by
  change ((113 == primeFloor 111) && verify row292 [(113,1), (17,1), (13,1), (7,1), (3,3)] 5 115 524433 258048 0 &&
    verify row293 [(17,1), (13,1), (7,1), (3,3)] 6 115 4641 2304 0) = true
  rw [row292_ok, row293_ok]
  rfl

private def row289 : Cert := .split 109 row290 row291

private lemma row289_ok : verify row289 [(17,1), (13,1), (7,1), (3,3)] 6 109 4641 2304 0 = true := by
  change ((109 == primeFloor 109) && verify row290 [(109,1), (17,1), (13,1), (7,1), (3,3)] 5 111 505869 248832 0 &&
    verify row291 [(17,1), (13,1), (7,1), (3,3)] 6 111 4641 2304 0) = true
  rw [row290_ok, row291_ok]
  rfl

private def row287 : Cert := .split 107 row288 row289

private lemma row287_ok : verify row287 [(17,1), (13,1), (7,1), (3,3)] 6 105 4641 2304 0 = true := by
  change ((107 == primeFloor 105) && verify row288 [(107,1), (17,1), (13,1), (7,1), (3,3)] 5 109 496587 244224 0 &&
    verify row289 [(17,1), (13,1), (7,1), (3,3)] 6 109 4641 2304 0) = true
  rw [row288_ok, row289_ok]
  rfl

private def row285 : Cert := .split 103 row286 row287

private lemma row285_ok : verify row285 [(17,1), (13,1), (7,1), (3,3)] 6 103 4641 2304 0 = true := by
  change ((103 == primeFloor 103) && verify row286 [(103,1), (17,1), (13,1), (7,1), (3,3)] 5 105 478023 235008 0 &&
    verify row287 [(17,1), (13,1), (7,1), (3,3)] 6 105 4641 2304 0) = true
  rw [row286_ok, row287_ok]
  rfl

private def row283 : Cert := .split 101 row284 row285

private lemma row283_ok : verify row283 [(17,1), (13,1), (7,1), (3,3)] 6 99 4641 2304 0 = true := by
  change ((101 == primeFloor 99) && verify row284 [(101,1), (17,1), (13,1), (7,1), (3,3)] 5 103 468741 230400 0 &&
    verify row285 [(17,1), (13,1), (7,1), (3,3)] 6 103 4641 2304 0) = true
  rw [row284_ok, row285_ok]
  rfl

private def row281 : Cert := .split 97 row282 row283

private lemma row281_ok : verify row281 [(17,1), (13,1), (7,1), (3,3)] 6 91 4641 2304 0 = true := by
  change ((97 == primeFloor 91) && verify row282 [(97,1), (17,1), (13,1), (7,1), (3,3)] 5 99 450177 221184 0 &&
    verify row283 [(17,1), (13,1), (7,1), (3,3)] 6 99 4641 2304 0) = true
  rw [row282_ok, row283_ok]
  rfl

private def row279 : Cert := .split 89 row280 row281

private lemma row279_ok : verify row279 [(17,1), (13,1), (7,1), (3,3)] 6 85 4641 2304 0 = true := by
  change ((89 == primeFloor 85) && verify row280 [(89,1), (17,1), (13,1), (7,1), (3,3)] 5 91 413049 202752 0 &&
    verify row281 [(17,1), (13,1), (7,1), (3,3)] 6 91 4641 2304 0) = true
  rw [row280_ok, row281_ok]
  rfl

private def row277 : Cert := .split 83 row278 row279

private lemma row277_ok : verify row277 [(17,1), (13,1), (7,1), (3,3)] 6 81 4641 2304 0 = true := by
  change ((83 == primeFloor 81) && verify row278 [(83,1), (17,1), (13,1), (7,1), (3,3)] 5 85 385203 188928 0 &&
    verify row279 [(17,1), (13,1), (7,1), (3,3)] 6 85 4641 2304 0) = true
  rw [row278_ok, row279_ok]
  rfl

private def row275 : Cert := .split 79 row276 row277

private lemma row275_ok : verify row275 [(17,1), (13,1), (7,1), (3,3)] 6 75 4641 2304 0 = true := by
  change ((79 == primeFloor 75) && verify row276 [(79,1), (17,1), (13,1), (7,1), (3,3)] 5 81 366639 179712 0 &&
    verify row277 [(17,1), (13,1), (7,1), (3,3)] 6 81 4641 2304 0) = true
  rw [row276_ok, row277_ok]
  rfl

private def row273 : Cert := .split 73 row274 row275

private lemma row273_ok : verify row273 [(17,1), (13,1), (7,1), (3,3)] 6 73 4641 2304 0 = true := by
  change ((73 == primeFloor 73) && verify row274 [(73,1), (17,1), (13,1), (7,1), (3,3)] 5 75 338793 165888 0 &&
    verify row275 [(17,1), (13,1), (7,1), (3,3)] 6 75 4641 2304 0) = true
  rw [row274_ok, row275_ok]
  rfl

private def row271 : Cert := .split 71 row272 row273

private lemma row271_ok : verify row271 [(17,1), (13,1), (7,1), (3,3)] 6 69 4641 2304 0 = true := by
  change ((71 == primeFloor 69) && verify row272 [(71,1), (17,1), (13,1), (7,1), (3,3)] 5 73 329511 161280 0 &&
    verify row273 [(17,1), (13,1), (7,1), (3,3)] 6 73 4641 2304 0) = true
  rw [row272_ok, row273_ok]
  rfl

private def row269 : Cert := .split 67 row270 row271

private lemma row269_ok : verify row269 [(17,1), (13,1), (7,1), (3,3)] 6 63 4641 2304 0 = true := by
  change ((67 == primeFloor 63) && verify row270 [(67,1), (17,1), (13,1), (7,1), (3,3)] 5 69 310947 152064 0 &&
    verify row271 [(17,1), (13,1), (7,1), (3,3)] 6 69 4641 2304 0) = true
  rw [row270_ok, row271_ok]
  rfl

private def row267 : Cert := .split 61 row268 row269

private lemma row267_ok : verify row267 [(17,1), (13,1), (7,1), (3,3)] 6 61 4641 2304 0 = true := by
  change ((61 == primeFloor 61) && verify row268 [(61,1), (17,1), (13,1), (7,1), (3,3)] 5 63 283101 138240 0 &&
    verify row269 [(17,1), (13,1), (7,1), (3,3)] 6 63 4641 2304 0) = true
  rw [row268_ok, row269_ok]
  rfl

private def row265 : Cert := .split 59 row266 row267

private lemma row265_ok : verify row265 [(17,1), (13,1), (7,1), (3,3)] 6 55 4641 2304 0 = true := by
  change ((59 == primeFloor 55) && verify row266 [(59,1), (17,1), (13,1), (7,1), (3,3)] 5 61 273819 133632 0 &&
    verify row267 [(17,1), (13,1), (7,1), (3,3)] 6 61 4641 2304 0) = true
  rw [row266_ok, row267_ok]
  rfl

private def row263 : Cert := .split 53 row264 row265

private lemma row263_ok : verify row263 [(17,1), (13,1), (7,1), (3,3)] 6 49 4641 2304 0 = true := by
  change ((53 == primeFloor 49) && verify row264 [(53,1), (17,1), (13,1), (7,1), (3,3)] 5 55 245973 119808 0 &&
    verify row265 [(17,1), (13,1), (7,1), (3,3)] 6 55 4641 2304 0) = true
  rw [row264_ok, row265_ok]
  rfl

private def row261 : Cert := .split 47 row262 row263

private lemma row261_ok : verify row261 [(17,1), (13,1), (7,1), (3,3)] 6 45 4641 2304 0 = true := by
  change ((47 == primeFloor 45) && verify row262 [(47,1), (17,1), (13,1), (7,1), (3,3)] 5 49 218127 105984 0 &&
    verify row263 [(17,1), (13,1), (7,1), (3,3)] 6 49 4641 2304 0) = true
  rw [row262_ok, row263_ok]
  rfl

private def row259 : Cert := .split 43 row260 row261

private lemma row259_ok : verify row259 [(17,1), (13,1), (7,1), (3,3)] 6 43 4641 2304 0 = true := by
  change ((43 == primeFloor 43) && verify row260 [(43,1), (17,1), (13,1), (7,1), (3,3)] 5 45 199563 96768 0 &&
    verify row261 [(17,1), (13,1), (7,1), (3,3)] 6 45 4641 2304 0) = true
  rw [row260_ok, row261_ok]
  rfl

private def row257 : Cert := .split 41 row258 row259

private lemma row257_ok : verify row257 [(17,1), (13,1), (7,1), (3,3)] 6 39 4641 2304 0 = true := by
  change ((41 == primeFloor 39) && verify row258 [(41,1), (17,1), (13,1), (7,1), (3,3)] 5 43 190281 92160 0 &&
    verify row259 [(17,1), (13,1), (7,1), (3,3)] 6 43 4641 2304 0) = true
  rw [row258_ok, row259_ok]
  rfl

private def row255 : Cert := .split 37 row256 row257

private lemma row255_ok : verify row255 [(17,1), (13,1), (7,1), (3,3)] 6 33 4641 2304 0 = true := by
  change ((37 == primeFloor 33) && verify row256 [(37,1), (17,1), (13,1), (7,1), (3,3)] 5 39 171717 82944 0 &&
    verify row257 [(17,1), (13,1), (7,1), (3,3)] 6 39 4641 2304 0) = true
  rw [row256_ok, row257_ok]
  rfl

private def row253 : Cert := .split 31 row254 row255

private lemma row253_ok : verify row253 [(17,1), (13,1), (7,1), (3,3)] 6 31 4641 2304 0 = true := by
  change ((31 == primeFloor 31) && verify row254 [(31,1), (17,1), (13,1), (7,1), (3,3)] 5 33 143871 69120 0 &&
    verify row255 [(17,1), (13,1), (7,1), (3,3)] 6 33 4641 2304 0) = true
  rw [row254_ok, row255_ok]
  rfl

private def row251 : Cert := .split 29 row252 row253

private lemma row251_ok : verify row251 [(17,1), (13,1), (7,1), (3,3)] 6 25 4641 2304 0 = true := by
  change ((29 == primeFloor 25) && verify row252 [(29,1), (17,1), (13,1), (7,1), (3,3)] 5 31 134589 64512 0 &&
    verify row253 [(17,1), (13,1), (7,1), (3,3)] 6 31 4641 2304 0) = true
  rw [row252_ok, row253_ok]
  rfl

private def row249 : Cert := .split 23 row250 row251

private lemma row249_ok : verify row249 [(17,1), (13,1), (7,1), (3,3)] 6 21 4641 2304 0 = true := by
  change ((23 == primeFloor 21) && verify row250 [(23,1), (17,1), (13,1), (7,1), (3,3)] 5 25 106743 50688 0 &&
    verify row251 [(17,1), (13,1), (7,1), (3,3)] 6 25 4641 2304 0) = true
  rw [row250_ok, row251_ok]
  rfl

private def row247 : Cert := .split 19 row248 row249

private lemma row247_ok : verify row247 [(17,1), (13,1), (7,1), (3,3)] 6 19 4641 2304 0 = true := by
  change ((19 == primeFloor 19) && verify row248 [(19,1), (17,1), (13,1), (7,1), (3,3)] 5 21 88179 41472 0 &&
    verify row249 [(17,1), (13,1), (7,1), (3,3)] 6 21 4641 2304 0) = true
  rw [row248_ok, row249_ok]
  rfl

private def row302 : Cert :=
  .sat

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row302_ok : verify row302 [(23,1), (19,1), (13,1), (7,1), (3,3)] 5 25 119301 57024 0 = true := by
  decide +kernel

private def row304 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row304_ok : verify row304 [(29,1), (19,1), (13,1), (7,1), (3,3)] 5 31 150423 72576 0 = true := by
  decide +kernel

private def row306 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row306_ok : verify row306 [(31,1), (19,1), (13,1), (7,1), (3,3)] 5 33 160797 77760 0 = true := by
  decide +kernel

private def row308 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row308_ok : verify row308 [(37,1), (19,1), (13,1), (7,1), (3,3)] 5 39 191919 93312 0 = true := by
  decide +kernel

private def row310 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row310_ok : verify row310 [(41,1), (19,1), (13,1), (7,1), (3,3)] 5 43 212667 103680 0 = true := by
  decide +kernel

private def row312 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row312_ok : verify row312 [(43,1), (19,1), (13,1), (7,1), (3,3)] 5 45 223041 108864 0 = true := by
  decide +kernel

private def row314 : Cert :=
  .seed 66 11 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row314_ok : verify row314 [(47,1), (19,1), (13,1), (7,1), (3,3)] 5 49 243789 119232 0 = true := by
  decide +kernel

private def row316 : Cert :=
  .seed 66 10 53

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row316_ok : verify row316 [(53,1), (19,1), (13,1), (7,1), (3,3)] 5 55 274911 134784 0 = true := by
  decide +kernel

private def row318 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row318_ok : verify row318 [(59,1), (19,1), (13,1), (7,1), (3,3)] 5 61 306033 150336 0 = true := by
  decide +kernel

private def row320 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row320_ok : verify row320 [(61,1), (19,1), (13,1), (7,1), (3,3)] 5 63 316407 155520 0 = true := by
  decide +kernel

private def row322 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row322_ok : verify row322 [(67,1), (19,1), (13,1), (7,1), (3,3)] 5 69 347529 171072 0 = true := by
  decide +kernel

private def row324 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row324_ok : verify row324 [(71,1), (19,1), (13,1), (7,1), (3,3)] 5 73 368277 181440 0 = true := by
  decide +kernel

private def row326 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row326_ok : verify row326 [(73,1), (19,1), (13,1), (7,1), (3,3)] 5 75 378651 186624 0 = true := by
  decide +kernel

private def row328 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row328_ok : verify row328 [(79,1), (19,1), (13,1), (7,1), (3,3)] 5 81 409773 202176 0 = true := by
  decide +kernel

private def row330 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row330_ok : verify row330 [(83,1), (19,1), (13,1), (7,1), (3,3)] 5 85 430521 212544 0 = true := by
  decide +kernel

private def row332 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row332_ok : verify row332 [(89,1), (19,1), (13,1), (7,1), (3,3)] 5 91 461643 228096 0 = true := by
  decide +kernel

private def row334 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row334_ok : verify row334 [(97,1), (19,1), (13,1), (7,1), (3,3)] 5 99 503139 248832 0 = true := by
  decide +kernel

private def row336 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row336_ok : verify row336 [(101,1), (19,1), (13,1), (7,1), (3,3)] 5 103 523887 259200 0 = true := by
  decide +kernel

private def row338 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row338_ok : verify row338 [(103,1), (19,1), (13,1), (7,1), (3,3)] 5 105 534261 264384 0 = true := by
  decide +kernel

private def row340 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row340_ok : verify row340 [(107,1), (19,1), (13,1), (7,1), (3,3)] 5 109 555009 274752 0 = true := by
  decide +kernel

private def row342 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row342_ok : verify row342 [(109,1), (19,1), (13,1), (7,1), (3,3)] 5 111 565383 279936 0 = true := by
  decide +kernel

private def row344 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row344_ok : verify row344 [(113,1), (19,1), (13,1), (7,1), (3,3)] 5 115 586131 290304 0 = true := by
  decide +kernel

private def row346 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row346_ok : verify row346 [(127,1), (19,1), (13,1), (7,1), (3,3)] 5 129 658749 326592 0 = true := by
  decide +kernel

private def row348 : Cert :=
  .seed 66 10 57

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row348_ok : verify row348 [(131,1), (19,1), (13,1), (7,1), (3,3)] 5 133 679497 336960 0 = true := by
  decide +kernel

private def row349 : Cert :=
  .split 137 (.seed 66 10 57) (.split 139 (.seed 66 10 57) (.split 149 (.seed 66 10 57) (.split 151 (.seed 66 10 57) (.split 157 (.seed 66 10 57) (.split 163 (.seed 66 10 57) (.split 167 (.seed 66 10 57) (.split 173 (.seed 66 10 57) (.split 179 (.seed 66 10 57) (.split 181 (.seed 66 10 57) (.split 191 (.seed 66 10 57) (.split 193 (.seed 66 10 57) (.split 197 (.seed 66 10 57) (.split 199 (.seed 66 10 57) (.split 211 (.seed 66 10 57) (.split 223 (.seed 66 10 57) (.split 227 (.seed 66 10 57) (.split 229 (.seed 66 10 57) (.split 233 (.seed 66 10 57) (.split 239 (.seed 66 10 57) (.split 241 (.seed 66 10 57) (.split 251 (.seed 66 10 57) (.split 257 (.seed 66 10 57) (.split 263 (.seed 66 10 57) (.split 269 (.seed 66 10 57) (.split 271 (.seed 66 10 57) (.split 277 (.seed 66 10 57) (.split 281 (.seed 66 10 57) (.split 283 (.seed 66 10 57) (.split 293 (.seed 66 10 57) (.split 307 (.seed 66 10 57) (.split 311 (.seed 66 10 57) (.split 313 (.seed 66 10 57) (.split 317 (.seed 66 10 57) (.split 331 (.seed 66 10 57) (.split 337 (.seed 66 10 57) (.split 347 (.seed 66 10 57) (.split 349 (.seed 66 10 57) (.split 353 (.seed 66 10 57) (.split 359 (.seed 66 10 57) (.split 367 (.seed 66 10 57) (.split 373 (.seed 66 10 57) (.split 379 (.seed 66 10 57) (.split 383 (.seed 66 10 57) (.split 389 (.seed 66 10 57) (.split 397 (.seed 66 10 57) (.split 401 (.seed 66 10 57) (.split 409 (.seed 66 10 57) (.split 419 (.seed 66 10 57) (.split 421 (.seed 66 10 57) (.split 431 (.seed 66 10 57) (.split 433 (.seed 66 10 57) (.split 439 (.seed 66 10 57) (.split 443 (.seed 66 10 57) (.split 449 (.seed 66 10 57) (.split 457 (.seed 66 10 57) (.split 461 (.seed 66 10 57) (.split 463 (.seed 66 10 57) (.split 467 (.seed 66 10 57) (.split 479 (.seed 66 10 57) (.split 487 (.seed 66 10 57) (.split 491 (.seed 66 10 57) (.split 499 (.seed 66 10 57) (.split 503 (.seed 66 10 57) (.stop))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row349_ok : verify row349 [(19,1), (13,1), (7,1), (3,3)] 6 133 5187 2592 0 = true := by
  decide +kernel

private def row347 : Cert := .split 131 row348 row349

private lemma row347_ok : verify row347 [(19,1), (13,1), (7,1), (3,3)] 6 129 5187 2592 0 = true := by
  change ((131 == primeFloor 129) && verify row348 [(131,1), (19,1), (13,1), (7,1), (3,3)] 5 133 679497 336960 0 &&
    verify row349 [(19,1), (13,1), (7,1), (3,3)] 6 133 5187 2592 0) = true
  rw [row348_ok, row349_ok]
  rfl

private def row345 : Cert := .split 127 row346 row347

private lemma row345_ok : verify row345 [(19,1), (13,1), (7,1), (3,3)] 6 115 5187 2592 0 = true := by
  change ((127 == primeFloor 115) && verify row346 [(127,1), (19,1), (13,1), (7,1), (3,3)] 5 129 658749 326592 0 &&
    verify row347 [(19,1), (13,1), (7,1), (3,3)] 6 129 5187 2592 0) = true
  rw [row346_ok, row347_ok]
  rfl

private def row343 : Cert := .split 113 row344 row345

private lemma row343_ok : verify row343 [(19,1), (13,1), (7,1), (3,3)] 6 111 5187 2592 0 = true := by
  change ((113 == primeFloor 111) && verify row344 [(113,1), (19,1), (13,1), (7,1), (3,3)] 5 115 586131 290304 0 &&
    verify row345 [(19,1), (13,1), (7,1), (3,3)] 6 115 5187 2592 0) = true
  rw [row344_ok, row345_ok]
  rfl

private def row341 : Cert := .split 109 row342 row343

private lemma row341_ok : verify row341 [(19,1), (13,1), (7,1), (3,3)] 6 109 5187 2592 0 = true := by
  change ((109 == primeFloor 109) && verify row342 [(109,1), (19,1), (13,1), (7,1), (3,3)] 5 111 565383 279936 0 &&
    verify row343 [(19,1), (13,1), (7,1), (3,3)] 6 111 5187 2592 0) = true
  rw [row342_ok, row343_ok]
  rfl

private def row339 : Cert := .split 107 row340 row341

private lemma row339_ok : verify row339 [(19,1), (13,1), (7,1), (3,3)] 6 105 5187 2592 0 = true := by
  change ((107 == primeFloor 105) && verify row340 [(107,1), (19,1), (13,1), (7,1), (3,3)] 5 109 555009 274752 0 &&
    verify row341 [(19,1), (13,1), (7,1), (3,3)] 6 109 5187 2592 0) = true
  rw [row340_ok, row341_ok]
  rfl

private def row337 : Cert := .split 103 row338 row339

private lemma row337_ok : verify row337 [(19,1), (13,1), (7,1), (3,3)] 6 103 5187 2592 0 = true := by
  change ((103 == primeFloor 103) && verify row338 [(103,1), (19,1), (13,1), (7,1), (3,3)] 5 105 534261 264384 0 &&
    verify row339 [(19,1), (13,1), (7,1), (3,3)] 6 105 5187 2592 0) = true
  rw [row338_ok, row339_ok]
  rfl

private def row335 : Cert := .split 101 row336 row337

private lemma row335_ok : verify row335 [(19,1), (13,1), (7,1), (3,3)] 6 99 5187 2592 0 = true := by
  change ((101 == primeFloor 99) && verify row336 [(101,1), (19,1), (13,1), (7,1), (3,3)] 5 103 523887 259200 0 &&
    verify row337 [(19,1), (13,1), (7,1), (3,3)] 6 103 5187 2592 0) = true
  rw [row336_ok, row337_ok]
  rfl

private def row333 : Cert := .split 97 row334 row335

private lemma row333_ok : verify row333 [(19,1), (13,1), (7,1), (3,3)] 6 91 5187 2592 0 = true := by
  change ((97 == primeFloor 91) && verify row334 [(97,1), (19,1), (13,1), (7,1), (3,3)] 5 99 503139 248832 0 &&
    verify row335 [(19,1), (13,1), (7,1), (3,3)] 6 99 5187 2592 0) = true
  rw [row334_ok, row335_ok]
  rfl

private def row331 : Cert := .split 89 row332 row333

private lemma row331_ok : verify row331 [(19,1), (13,1), (7,1), (3,3)] 6 85 5187 2592 0 = true := by
  change ((89 == primeFloor 85) && verify row332 [(89,1), (19,1), (13,1), (7,1), (3,3)] 5 91 461643 228096 0 &&
    verify row333 [(19,1), (13,1), (7,1), (3,3)] 6 91 5187 2592 0) = true
  rw [row332_ok, row333_ok]
  rfl

private def row329 : Cert := .split 83 row330 row331

private lemma row329_ok : verify row329 [(19,1), (13,1), (7,1), (3,3)] 6 81 5187 2592 0 = true := by
  change ((83 == primeFloor 81) && verify row330 [(83,1), (19,1), (13,1), (7,1), (3,3)] 5 85 430521 212544 0 &&
    verify row331 [(19,1), (13,1), (7,1), (3,3)] 6 85 5187 2592 0) = true
  rw [row330_ok, row331_ok]
  rfl

private def row327 : Cert := .split 79 row328 row329

private lemma row327_ok : verify row327 [(19,1), (13,1), (7,1), (3,3)] 6 75 5187 2592 0 = true := by
  change ((79 == primeFloor 75) && verify row328 [(79,1), (19,1), (13,1), (7,1), (3,3)] 5 81 409773 202176 0 &&
    verify row329 [(19,1), (13,1), (7,1), (3,3)] 6 81 5187 2592 0) = true
  rw [row328_ok, row329_ok]
  rfl

private def row325 : Cert := .split 73 row326 row327

private lemma row325_ok : verify row325 [(19,1), (13,1), (7,1), (3,3)] 6 73 5187 2592 0 = true := by
  change ((73 == primeFloor 73) && verify row326 [(73,1), (19,1), (13,1), (7,1), (3,3)] 5 75 378651 186624 0 &&
    verify row327 [(19,1), (13,1), (7,1), (3,3)] 6 75 5187 2592 0) = true
  rw [row326_ok, row327_ok]
  rfl

private def row323 : Cert := .split 71 row324 row325

private lemma row323_ok : verify row323 [(19,1), (13,1), (7,1), (3,3)] 6 69 5187 2592 0 = true := by
  change ((71 == primeFloor 69) && verify row324 [(71,1), (19,1), (13,1), (7,1), (3,3)] 5 73 368277 181440 0 &&
    verify row325 [(19,1), (13,1), (7,1), (3,3)] 6 73 5187 2592 0) = true
  rw [row324_ok, row325_ok]
  rfl

private def row321 : Cert := .split 67 row322 row323

private lemma row321_ok : verify row321 [(19,1), (13,1), (7,1), (3,3)] 6 63 5187 2592 0 = true := by
  change ((67 == primeFloor 63) && verify row322 [(67,1), (19,1), (13,1), (7,1), (3,3)] 5 69 347529 171072 0 &&
    verify row323 [(19,1), (13,1), (7,1), (3,3)] 6 69 5187 2592 0) = true
  rw [row322_ok, row323_ok]
  rfl

private def row319 : Cert := .split 61 row320 row321

private lemma row319_ok : verify row319 [(19,1), (13,1), (7,1), (3,3)] 6 61 5187 2592 0 = true := by
  change ((61 == primeFloor 61) && verify row320 [(61,1), (19,1), (13,1), (7,1), (3,3)] 5 63 316407 155520 0 &&
    verify row321 [(19,1), (13,1), (7,1), (3,3)] 6 63 5187 2592 0) = true
  rw [row320_ok, row321_ok]
  rfl

private def row317 : Cert := .split 59 row318 row319

private lemma row317_ok : verify row317 [(19,1), (13,1), (7,1), (3,3)] 6 55 5187 2592 0 = true := by
  change ((59 == primeFloor 55) && verify row318 [(59,1), (19,1), (13,1), (7,1), (3,3)] 5 61 306033 150336 0 &&
    verify row319 [(19,1), (13,1), (7,1), (3,3)] 6 61 5187 2592 0) = true
  rw [row318_ok, row319_ok]
  rfl

private def row315 : Cert := .split 53 row316 row317

private lemma row315_ok : verify row315 [(19,1), (13,1), (7,1), (3,3)] 6 49 5187 2592 0 = true := by
  change ((53 == primeFloor 49) && verify row316 [(53,1), (19,1), (13,1), (7,1), (3,3)] 5 55 274911 134784 0 &&
    verify row317 [(19,1), (13,1), (7,1), (3,3)] 6 55 5187 2592 0) = true
  rw [row316_ok, row317_ok]
  rfl

private def row313 : Cert := .split 47 row314 row315

private lemma row313_ok : verify row313 [(19,1), (13,1), (7,1), (3,3)] 6 45 5187 2592 0 = true := by
  change ((47 == primeFloor 45) && verify row314 [(47,1), (19,1), (13,1), (7,1), (3,3)] 5 49 243789 119232 0 &&
    verify row315 [(19,1), (13,1), (7,1), (3,3)] 6 49 5187 2592 0) = true
  rw [row314_ok, row315_ok]
  rfl

private def row311 : Cert := .split 43 row312 row313

private lemma row311_ok : verify row311 [(19,1), (13,1), (7,1), (3,3)] 6 43 5187 2592 0 = true := by
  change ((43 == primeFloor 43) && verify row312 [(43,1), (19,1), (13,1), (7,1), (3,3)] 5 45 223041 108864 0 &&
    verify row313 [(19,1), (13,1), (7,1), (3,3)] 6 45 5187 2592 0) = true
  rw [row312_ok, row313_ok]
  rfl

private def row309 : Cert := .split 41 row310 row311

private lemma row309_ok : verify row309 [(19,1), (13,1), (7,1), (3,3)] 6 39 5187 2592 0 = true := by
  change ((41 == primeFloor 39) && verify row310 [(41,1), (19,1), (13,1), (7,1), (3,3)] 5 43 212667 103680 0 &&
    verify row311 [(19,1), (13,1), (7,1), (3,3)] 6 43 5187 2592 0) = true
  rw [row310_ok, row311_ok]
  rfl

private def row307 : Cert := .split 37 row308 row309

private lemma row307_ok : verify row307 [(19,1), (13,1), (7,1), (3,3)] 6 33 5187 2592 0 = true := by
  change ((37 == primeFloor 33) && verify row308 [(37,1), (19,1), (13,1), (7,1), (3,3)] 5 39 191919 93312 0 &&
    verify row309 [(19,1), (13,1), (7,1), (3,3)] 6 39 5187 2592 0) = true
  rw [row308_ok, row309_ok]
  rfl

private def row305 : Cert := .split 31 row306 row307

private lemma row305_ok : verify row305 [(19,1), (13,1), (7,1), (3,3)] 6 31 5187 2592 0 = true := by
  change ((31 == primeFloor 31) && verify row306 [(31,1), (19,1), (13,1), (7,1), (3,3)] 5 33 160797 77760 0 &&
    verify row307 [(19,1), (13,1), (7,1), (3,3)] 6 33 5187 2592 0) = true
  rw [row306_ok, row307_ok]
  rfl

private def row303 : Cert := .split 29 row304 row305

private lemma row303_ok : verify row303 [(19,1), (13,1), (7,1), (3,3)] 6 25 5187 2592 0 = true := by
  change ((29 == primeFloor 25) && verify row304 [(29,1), (19,1), (13,1), (7,1), (3,3)] 5 31 150423 72576 0 &&
    verify row305 [(19,1), (13,1), (7,1), (3,3)] 6 31 5187 2592 0) = true
  rw [row304_ok, row305_ok]
  rfl

private def row301 : Cert := .split 23 row302 row303

private lemma row301_ok : verify row301 [(19,1), (13,1), (7,1), (3,3)] 6 21 5187 2592 0 = true := by
  change ((23 == primeFloor 21) && verify row302 [(23,1), (19,1), (13,1), (7,1), (3,3)] 5 25 119301 57024 0 &&
    verify row303 [(19,1), (13,1), (7,1), (3,3)] 6 25 5187 2592 0) = true
  rw [row302_ok, row303_ok]
  rfl

private def row350 : Cert :=
  .split 23 (.seed 66 10 63) (.split 29 (.seed 66 11 87) (.split 31 (.seed 66 11 91) (.split 37 (.seed 66 11 91) (.split 41 (.seed 66 10 63) (.split 43 (.seed 66 10 63) (.split 47 (.seed 66 10 63) (.split 53 (.seed 66 10 63) (.split 59 (.seed 66 10 63) (.split 61 (.seed 66 10 63) (.split 67 (.seed 66 10 67) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 79) (.split 83 (.seed 66 10 83) (.split 89 (.seed 66 10 89) (.split 97 (.seed 66 10 91) (.split 101 (.seed 66 10 91) (.split 103 (.seed 66 10 91) (.split 107 (.seed 66 10 91) (.split 109 (.seed 66 10 91) (.stop)))))))))))))))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row350_ok : verify row350 [(13,1), (7,1), (3,3)] 7 21 273 144 0 = true := by
  decide +kernel

private def row300 : Cert := .split 19 row301 row350

private lemma row300_ok : verify row300 [(13,1), (7,1), (3,3)] 7 19 273 144 0 = true := by
  change ((19 == primeFloor 19) && verify row301 [(19,1), (13,1), (7,1), (3,3)] 6 21 5187 2592 0 &&
    verify row350 [(13,1), (7,1), (3,3)] 7 21 273 144 0) = true
  rw [row301_ok, row350_ok]
  rfl

private def row246 : Cert := .split 17 row247 row300

private lemma row246_ok : verify row246 [(13,1), (7,1), (3,3)] 7 15 273 144 0 = true := by
  change ((17 == primeFloor 15) && verify row247 [(17,1), (13,1), (7,1), (3,3)] 6 19 4641 2304 0 &&
    verify row300 [(13,1), (7,1), (3,3)] 7 19 273 144 0) = true
  rw [row247_ok, row300_ok]
  rfl

private def row351 : Cert :=
  .split 17 (.split 19 (.seed 66 10 57) (.split 23 (.seed 66 10 63) (.split 29 (.seed 66 10 63) (.split 31 (.seed 66 10 63) (.split 37 (.seed 66 11 111) (.split 41 (.seed 66 11 119) (.split 43 (.seed 66 11 119) (.split 47 (.seed 66 11 119) (.split 53 (.seed 66 10 63) (.split 59 (.seed 66 9 59) (.split 61 (.seed 66 9 61) (.split 67 (.seed 66 9 63) (.split 71 (.seed 66 10 71) (.split 73 (.seed 66 10 73) (.split 79 (.seed 66 10 79) (.stop)))))))))))))))) (.split 19 (.split 23 (.seed 66 10 63) (.split 29 (.seed 66 10 63) (.split 31 (.seed 66 10 63) (.split 37 (.seed 66 10 63) (.split 41 (.seed 66 11 123) (.split 43 (.seed 66 11 129) (.split 47 (.seed 66 11 133) (.split 53 (.seed 66 11 133) (.split 59 (.seed 66 9 59) (.split 61 (.seed 66 9 61) (.split 67 (.seed 66 9 63) (.split 71 (.seed 66 9 63) (.split 73 (.seed 66 9 63) (.stop)))))))))))))) (.split 23 (.split 29 (.seed 66 10 69) (.split 31 (.seed 66 10 69) (.split 37 (.seed 66 10 69) (.split 41 (.seed 66 10 69) (.split 43 (.seed 66 10 69) (.split 47 (.seed 66 11 141) (.split 53 (.seed 66 11 159) (.split 59 (.seed 66 11 161) (.split 61 (.seed 66 11 161) (.split 67 (.seed 66 11 161) (.stop))))))))))) (.split 29 (.split 31 (.seed 66 10 87) (.split 37 (.seed 66 10 87) (.split 41 (.seed 66 10 87) (.split 43 (.seed 66 10 87) (.split 47 (.seed 66 10 87) (.split 53 (.seed 66 10 87) (.split 59 (.seed 66 11 177) (.stop)))))))) (.split 31 (.split 37 (.seed 66 10 93) (.split 41 (.seed 66 10 93) (.split 43 (.seed 66 10 93) (.split 47 (.seed 66 10 93) (.split 53 (.seed 66 10 93) (.split 59 (.seed 66 10 93) (.stop))))))) (.split 37 (.split 41 (.seed 66 10 111) (.split 43 (.seed 66 10 111) (.split 47 (.seed 66 10 111) (.split 53 (.seed 66 10 111) (.stop))))) (.split 41 (.split 43 (.seed 66 10 123) (.split 47 (.seed 66 10 123) (.stop))) (.split 43 (.split 47 (.seed 66 10 129) (.stop)) (.stop))))))))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row351_ok : verify row351 [(7,1), (3,3)] 8 15 21 12 0 = true := by
  decide +kernel

private def row245 : Cert := .split 13 row246 row351

private lemma row245_ok : verify row245 [(7,1), (3,3)] 8 13 21 12 0 = true := by
  change ((13 == primeFloor 13) && verify row246 [(13,1), (7,1), (3,3)] 7 15 273 144 0 &&
    verify row351 [(7,1), (3,3)] 8 15 21 12 0) = true
  rw [row246_ok, row351_ok]
  rfl

private def row81 : Cert := .split 11 row82 row245

private lemma row81_ok : verify row81 [(7,1), (3,3)] 8 9 21 12 0 = true := by
  change ((11 == primeFloor 9) && verify row82 [(11,1), (7,1), (3,3)] 7 13 231 120 0 &&
    verify row245 [(7,1), (3,3)] 8 13 21 12 0) = true
  rw [row82_ok, row245_ok]
  rfl

private def row352 : Cert :=
  .split 11 (.split 13 (.split 17 (.seed 66 11 99) (.split 19 (.seed 66 11 99) (.split 23 (.seed 66 11 99) (.split 29 (.seed 66 10 87) (.split 31 (.seed 66 10 93) (.split 37 (.seed 66 10 99) (.split 41 (.seed 66 10 99) (.split 43 (.seed 66 10 99) (.split 47 (.seed 66 10 99) (.stop)))))))))) (.split 17 (.split 19 (.seed 66 11 99) (.split 23 (.seed 66 10 69) (.split 29 (.seed 66 10 87) (.split 31 (.seed 66 10 93) (.split 37 (.seed 66 10 99) (.split 41 (.seed 95 11 123) (.stop))))))) (.split 19 (.split 23 (.seed 66 10 69) (.split 29 (.seed 66 10 87) (.split 31 (.seed 66 10 93) (.split 37 (.seed 66 10 99) (.stop))))) (.split 23 (.split 29 (.seed 66 10 87) (.split 31 (.seed 66 10 93) (.split 37 (.seed 66 10 99) (.stop)))) (.split 29 (.split 31 (.seed 66 9 87) (.stop)) (.stop)))))) (.split 13 (.split 17 (.split 19 (.seed 66 11 117) (.split 23 (.seed 66 10 69) (.split 29 (.seed 66 10 87) (.split 31 (.seed 66 10 93) (.split 37 (.seed 66 10 111) (.stop)))))) (.split 19 (.split 23 (.seed 66 10 69) (.split 29 (.seed 66 10 87) (.split 31 (.seed 66 10 93) (.stop)))) (.split 23 (.split 29 (.seed 66 10 87) (.split 31 (.seed 66 10 93) (.stop))) (.stop)))) (.split 17 (.split 19 (.split 23 (.seed 66 11 153) (.split 29 (.seed 66 10 87) (.stop))) (.split 23 (.split 29 (.seed 66 9 69) (.stop)) (.stop))) (.stop)))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1200000 in
private lemma row352_ok : verify row352 [(3,3)] 9 9 3 2 0 = true := by
  decide +kernel

private def tab30 : Cert := .split 7 row81 row352

private lemma tab30_ok : verify tab30 [(3,3)] 9 7 3 2 0 = true := by
  change ((7 == primeFloor 7) && verify row81 [(7,1), (3,3)] 8 9 21 12 0 &&
    verify row352 [(3,3)] 9 9 3 2 0) = true
  rw [row81_ok, row352_ok]
  rfl

/-- With five absent, only the listed positive excess values remain. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 10 → 3 ≤ n.factorization 3 → ¬ 5 ∣ n →
    sigma 1 n - 2 * n ∈ ([2, 6, 14, 18, 22, 26, 34, 38, 42, 46, 54, 58, 62] : List ℕ) →
      n.Pseudoperfect

/-- If five divides n, exact three-adic valuation three is already closed.
The higher-valuation case only needs these five excess values. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 10 → 4 ≤ n.factorization 3 → 5 ∣ n →
    sigma 1 n - 2 * n ∈ ([2, 22, 26, 34, 38] : List ℕ) →
      n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1.H3 := by
  intro h1 h2 n hn ho hab hpr hthree hcard ha1 ha2
  have P : Problem n := ⟨hn, hab, hpr⟩
  obtain ⟨ps, hs⟩ := sorted_three ho hab.pos.ne' hthree
  have hval : 3 ≤ n.factorization 3 := by
    have hpos := Nat.prime_three.factorization_pos_of_dvd hab.pos.ne' hthree
    omega
  have hlen0 : n.primeFactors.sort.length = 10 := by simpa using hcard
  have hlen : ps.length = 9 := by
    rw [hs, List.length_cons] at hlen0
    omega
  have h := initialRest P ho hs
  have hsort : (3 :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hlo5 (p : ℕ) (hp : p ∈ ps) : 5 ≤ p :=
    oddGap (show Odd (3 : ℕ) from ⟨1, by decide⟩) (h.odd p hp) ((List.pairwise_cons.mp hsort).1 p hp)
  have hD (p : ℕ) (hp : p ∈ ps) : p ∣ n := by
    apply Nat.dvd_of_mem_primeFactors
    apply (Finset.mem_sort (r := (· ≤ ·))).mp
    rw [hs]
    exact List.mem_cons_of_mem _ hp
  have h4sig := sigma_four_dvd P h hlen hlo5 hval
  by_cases h5 : 5 ∣ n
  · have hm : 5 ∈ ps := by
      have hh := (Finset.mem_sort (r := (· ≤ ·))).mpr
        (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hab.pos.ne'⟩)
      rw [hs] at hh
      exact (List.mem_cons.mp hh).resolve_left (by decide)
    cases ps with
    | nil => simp at hm
    | cons p qs =>
      have hp : p = 5 := by
        apply le_antisymm _ (hlo5 p (by simp))
        rcases List.mem_cons.mp hm with e | hh
        · omega
        · exact ((List.pairwise_cons.mp h.sorted).1 5 hh).le
      subst p
      have hlen' : qs.length = 8 := by simp only [List.length_cons] at hlen; omega
      have hlo7 := h.lower_next (lo := 5) le_rfl
      have hval5 := h.exp 5 (by simp)
      have hfive := h.prime 5 (by simp)
      have hfree := h.free 5 (by simp)
      by_cases he : n.factorization 3 = 3
      · have hmod := goodMod_twenty P ho h he h5
        have hr := Ratio.three_exact he
        have hf : FactorFloor [(3,3)] (3 ^ n.factorization 3) := FactorFloor.three hval
        by_cases hu : n.factorization 5 = 1
        · have hv := verify_sound P h.push (.push hf hfive hfree hval5)
            (hr.push_one h hu) (by decide) (by decide : 2 ≤ 7) hlo7 (by omega) hmod tab31
            (by simpa only [hlen'] using tab31_ok)
          exact hv.resolve_right (by simp [holes])
        · have hval5' : 2 ≤ n.factorization 5 := by omega
          have hv := verify_sound P h.push (.push hf hfive hfree hval5')
            (hr.push h) (by decide) (by decide : 2 ≤ 7) hlo7 (by omega) hmod tab32
            (by simpa only [hlen'] using tab32_ok)
          exact hv.resolve_right (by simp [holes])
      · have hval' : 4 ≤ n.factorization 3 := by omega
        have hmod := goodMod_four (mode := 2) (by decide) P ho h4sig
        have hf : FactorFloor [(3,4)] (3 ^ n.factorization 3) := FactorFloor.three hval'
        have hr := Ratio.three_cap (n.factorization 3)
        have hres : n.Pseudoperfect ∨ excess n ∈ holes 2 := by
          by_cases hu : n.factorization 5 = 1
          · exact verify_sound P h.push (.push hf hfive hfree hval5)
              (hr.push_one h hu) (by decide) (by decide : 2 ≤ 7) hlo7 (by omega) hmod tab41
              (by simpa only [hlen'] using tab41_ok)
          · have hval5' : 2 ≤ n.factorization 5 := by omega
            exact verify_sound P h.push (.push hf hfive hfree hval5')
              (hr.push h) (by decide) (by decide : 2 ≤ 7) hlo7 (by omega) hmod tab42
              (by simpa only [hlen'] using tab42_ok)
        exact hres.elim id (fun hh => h2 n hn ho hab hpr hcard hval' h5 (by
          simpa [holes, excess] using hh))
  · have hlo7 (p : ℕ) (hp : p ∈ ps) : 7 ≤ p := by
      have hlo := hlo5 p hp
      have hne : p ≠ 5 := fun he => h5 (he ▸ hD p hp)
      obtain ⟨u, hu⟩ := h.odd p hp
      omega
    have hmod := goodMod_four (mode := 0) (by decide) P ho h4sig
    have hres := verify_sound P h (FactorFloor.three hval)
      (Ratio.three_cap (n.factorization 3)) (by decide) (by decide : 2 ≤ 7) hlo7
      (by omega) hmod tab30 (by simpa only [hlen] using tab30_ok)
    exact hres.elim id (fun hh => h1 n hn ho hab hpr hcard hval h5 (by simpa [holes, excess] using hh))

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H3_R1
