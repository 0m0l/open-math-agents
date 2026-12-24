import OMAStatements.S_arxiv_2106_11340
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2106_11340

lemma lognat (m : ℕ) (s : Finset ℕ) (h : m.primeFactors ⊆ s) :
    Real.log (m:ℝ) = ∑ p ∈ s, (m.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · simpa using h
  · intro i _; simp

lemma logq (q : ℚ) (hq : q ≠ 0) :
    Real.log |(q:ℝ)| = ∑ p ∈ primeSupp q, (padicValRat p q : ℝ) * Real.log p := by
  have h1 : |(q:ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  have hn : q.num.natAbs ≠ 0 := by simpa using hq
  rw [h1, Real.log_div (by exact_mod_cast hn) (by exact_mod_cast q.den_nz),
    lognat q.num.natAbs (primeSupp q) Finset.subset_union_left,
    lognat q.den (primeSupp q) Finset.subset_union_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have pp : p.Prime := by
    rcases Finset.mem_union.1 hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  rw [Nat.factorization_def _ pp, Nat.factorization_def _ pp, padicValRat_def]
  unfold padicValInt
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

lemma formula (n k : ℕ) (hn : 1 ≤ n) (q : ℚ) (hq : q ≠ 0) :
    bmuHeight n k q = (1 / (n : ℝ)) * ∑ p ∈ primeSupp q, (((((k : ℤ) * padicValRat p q) % (n : ℤ)) : ℤ) : ℝ) * Real.log (p : ℝ) := by
  unfold bmuHeight
  rw [logq q hq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have hn0 : (n:ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have h2 : Int.ceil (-((k : ℚ) * (padicValRat p q : ℚ)) / (n : ℚ)) = -(((k:ℤ) * padicValRat p q) / (n:ℤ)) := by
    rw [neg_div, Int.ceil_neg]
    congr 1
    have := Rat.floor_intCast_div_natCast ((k:ℤ) * padicValRat p q) n
    push_cast at this ⊢
    exact this
  rw [h2, Int.emod_def]
  push_cast
  field_simp
  ring

lemma ext (q : ℚ) (s : Finset ℕ) (h : primeSupp q ⊆ s) (hs : ∀ p ∈ s, p.Prime) (n k : ℕ) :
    ∑ p ∈ primeSupp q, (((((k : ℤ) * padicValRat p q) % (n : ℤ)) : ℤ) : ℝ) * Real.log (p : ℝ)
    = ∑ p ∈ s, (((((k : ℤ) * padicValRat p q) % (n : ℤ)) : ℤ) : ℝ) * Real.log (p : ℝ) := by
  apply Finset.sum_subset h
  intro p ps hp
  have : padicValRat p q = 0 := by
    by_cases z : q = 0
    · simp [z]
    have pp := hs p ps
    · simp only [primeSupp, Finset.mem_union, Nat.mem_primeFactors, not_or] at hp
      have a : ¬ p ∣ q.num.natAbs := fun d => by
        exact hp.1 ⟨pp, d, by simpa using z⟩
      have b : ¬ p ∣ q.den := fun d => hp.2 ⟨pp, d, q.den_nz⟩
      rw [padicValRat_def]
      unfold padicValInt
      rw [padicValNat.eq_zero_of_not_dvd a, padicValNat.eq_zero_of_not_dvd b]
      simp
  simp [this]

lemma count (n : ℕ) (hn : 1 ≤ n) (v : ℤ) :
    2 * ∑ k ∈ Finset.range n, ((k:ℤ) * v) % (n:ℤ) = (n:ℤ) * ((n:ℤ) - (Int.gcd (n:ℤ) v : ℤ)) := by
  set f : ℕ → ℤ := fun k => ((k:ℤ) * v) % (n:ℤ) with hf
  have f0 : f 0 = 0 := by simp [hf]
  have fn : f n = 0 := by simp [hf]
  have r := Finset.sum_range_reflect f (n+1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ f] at r
  have e : n + 1 - 1 - n = 0 := by omega
  rw [e, f0, fn, add_zero, add_zero] at r
  have key : ∀ k ∈ Finset.range n, f k + f (n + 1 - 1 - k) = if (n:ℤ) ∣ (k:ℤ) * v then 0 else (n:ℤ) := by
    intro k hk
    have hk' : k ≤ n := (Finset.mem_range.1 hk).le
    have : f (n + 1 - 1 - k) = (-((k:ℤ)*v)) % (n:ℤ) := by
      have : n + 1 - 1 - k = n - k := by omega
      rw [this]
      simp only [hf]
      rw [Nat.cast_sub hk', sub_mul, sub_eq_neg_add, Int.add_mul_emod_self_left]
    rw [this, Int.neg_emod]
    simp only [hf]
    split_ifs with h <;> simp [h, Int.emod_eq_zero_of_dvd]
  have s : 2 * ∑ k ∈ Finset.range n, f k = ∑ k ∈ Finset.range n, (if (n:ℤ) ∣ (k:ℤ) * v then (0:ℤ) else (n:ℤ)) := by
    rw [← Finset.sum_congr rfl key, Finset.sum_add_distrib, r]; ring
  rw [s, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun k : ℕ => (n:ℤ) ∣ (k:ℤ) * v)
  rw [Finset.card_range] at h1
  have h2 : ((Finset.range n).filter (fun k : ℕ => (n:ℤ) ∣ (k:ℤ) * v)).card = Int.gcd (n:ℤ) v := by
    have hg : Int.gcd (n:ℤ) v = Nat.gcd n v.natAbs := by simp [Int.gcd]
    rw [hg]
    set w := v.natAbs with hw
    set g := Nat.gcd n w with hgd
    have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ hn
    set d := n / g with hd
    have nd : d * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have dpos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) gpos
    have iff : ∀ k : ℕ, (n:ℤ) ∣ (k:ℤ) * v ↔ d ∣ k := by
      intro k
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, ← hw]
      have wd : w / g * g = w := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have cop : Nat.Coprime d (w / g) := Nat.coprime_div_gcd_div_gcd gpos
      conv_lhs => rw [← nd, ← wd, ← mul_assoc]
      rw [Nat.mul_dvd_mul_iff_right gpos]
      exact cop.dvd_mul_right
    have : (Finset.range n).filter (fun k : ℕ => (n:ℤ) ∣ (k:ℤ) * v) = (Finset.range g).image (fun j => d * j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, iff]
      constructor
      · rintro ⟨hk, j, rfl⟩
        rw [← nd] at hk
        exact ⟨j, Nat.lt_of_mul_lt_mul_left hk, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, dvd_mul_right _ _⟩
        rw [← nd]
        exact Nat.mul_lt_mul_of_pos_left hj dpos
    rw [this, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left dpos h), Finset.card_range]
  omega

lemma reg (n : ℕ) (hn : 1 ≤ n) (q : ℚ) (hq : q ≠ 0) :
    bmuRegHeight n q = (1 / 2 : ℝ) * ∑ p ∈ primeSupp q, (((n : ℤ) - (Int.gcd (n : ℤ) (padicValRat p q) : ℤ)) : ℝ) * Real.log (p : ℝ) := by
  unfold bmuRegHeight
  simp_rw [formula n _ hn q hq]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_mul]
  have hn0 : (n:ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have := congrArg (fun z : ℤ => (z:ℝ)) (count n hn (padicValRat p q))
  simp only [Int.cast_mul, Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at this ⊢
  field_simp
  linear_combination Real.log (p:ℝ) * this

end OMA_H_S

open OMA.S_arxiv_2106_11340 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11340.main := by
  refine ⟨?_, fun n k hn q hq => formula n k hn q hq, fun n hn q hq => reg n hn q hq, ?_⟩
  · intro n k hn q y hq hy
    have hq' : q * y ^ n ≠ 0 := mul_ne_zero hq (pow_ne_zero _ hy)
    have hs : ∀ p ∈ primeSupp (q * y ^ n) ∪ primeSupp q, p.Prime := by
      intro p hp
      simp only [primeSupp, Finset.mem_union] at hp
      rcases hp with (h | h) | (h | h) <;> exact Nat.prime_of_mem_primeFactors h
    rw [formula n k hn _ hq', formula n k hn _ hq,
      ext (q * y ^ n) (primeSupp (q * y ^ n) ∪ primeSupp q) Finset.subset_union_left hs,
      ext q (primeSupp (q * y ^ n) ∪ primeSupp q) Finset.subset_union_right hs]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have pp : p.Prime := hs p hp
    haveI : Fact p.Prime := ⟨pp⟩
    rw [padicValRat.mul hq (pow_ne_zero _ hy), padicValRat.pow y, mul_add, mul_left_comm,
      Int.add_mul_emod_self_left]
  · intro N M hN hM sN sM cop q
    have hN0 : N ≠ 0 := by omega
    have hM0 : M ≠ 0 := by omega
    have hqc : q = ((N * M^2 : ℕ) : ℚ) := by simp [q]
    have hq : q ≠ 0 := by
      rw [hqc]; exact_mod_cast mul_ne_zero hN0 (pow_ne_zero 2 hM0)
    have supp : primeSupp q = N.primeFactors ∪ M.primeFactors := by
      rw [hqc]
      unfold primeSupp
      rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.primeFactors_one, Finset.union_empty,
        Nat.primeFactors_mul hN0 (pow_ne_zero 2 hM0), Nat.primeFactors_pow _ two_ne_zero]
    have disj : Disjoint N.primeFactors M.primeFactors := cop.disjoint_primeFactors
    have val : ∀ p, p.Prime → padicValRat p q = (N.factorization p : ℤ) + 2 * (M.factorization p : ℤ) := by
      intro p pp
      haveI : Fact p.Prime := ⟨pp⟩
      rw [hqc, padicValRat.of_nat, ← Nat.factorization_def _ pp,
        Nat.factorization_mul hN0 (pow_ne_zero 2 hM0), Nat.factorization_pow]
      simp
    have one : ∀ m : ℕ, Squarefree m → ∀ p ∈ m.primeFactors, m.factorization p = 1 := by
      intro m sm p hp
      have h := Nat.mem_primeFactors.1 hp
      have a := sm.natFactorization_le_one p
      have b := h.1.factorization_pos_of_dvd h.2.2 h.2.1
      omega
    have zero : ∀ m l : ℕ, Disjoint m.primeFactors l.primeFactors → ∀ p ∈ m.primeFactors, l.factorization p = 0 := by
      intro m l d p hp
      have := Finset.disjoint_left.1 d hp
      rw [← Nat.support_factorization] at this
      exact Finsupp.notMem_support_iff.1 this
    have vN : ∀ p ∈ N.primeFactors, padicValRat p q = 1 := by
      intro p hp
      rw [val p (Nat.prime_of_mem_primeFactors hp), one N sN p hp, zero N M disj p hp]; simp
    have vM : ∀ p ∈ M.primeFactors, padicValRat p q = 2 := by
      intro p hp
      rw [val p (Nat.prime_of_mem_primeFactors hp), one M sM p hp, zero M N disj.symm p hp]; simp
    have lg : ∀ m : ℕ, Squarefree m → Real.log (m:ℝ) = ∑ p ∈ m.primeFactors, Real.log (p:ℝ) := by
      intro m sm
      rw [lognat m _ (Finset.Subset.refl _)]
      apply Finset.sum_congr rfl
      intro p hp
      rw [one m sm p hp]; simp
    have h1 : bmuHeight 3 1 q = (1 / 3 : ℝ) * Real.log (N : ℝ) + (2 / 3 : ℝ) * Real.log (M : ℝ) := by
      rw [formula 3 1 (by norm_num) q hq, supp, Finset.sum_union disj, lg N sN, lg M sM,
        Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro p hp
        rw [vN p hp]; norm_num
      · apply Finset.sum_congr rfl
        intro p hp
        rw [vM p hp]; norm_num; ring
    have h2 : bmuHeight 3 2 q = (2 / 3 : ℝ) * Real.log (N : ℝ) + (1 / 3 : ℝ) * Real.log (M : ℝ) := by
      rw [formula 3 2 (by norm_num) q hq, supp, Finset.sum_union disj, lg N sN, lg M sM,
        Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro p hp
        rw [vN p hp]; norm_num; ring
      · apply Finset.sum_congr rfl
        intro p hp
        rw [vM p hp]; norm_num
    have h0 : bmuHeight 3 0 q = 0 := by
      rw [formula 3 0 (by norm_num) q hq]; simp
    have h3 : bmuRegHeight 3 q = Real.log (N : ℝ) + Real.log (M : ℝ) := by
      unfold bmuRegHeight
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
      ring
    refine ⟨h1, h2, h3, ?_⟩
    rw [h3, Real.log_pow, Real.log_mul (by exact_mod_cast hN0) (by exact_mod_cast hM0)]
    push_cast
    ring
