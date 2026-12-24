import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R3

/-!
# Four arbitrary prime shifts

Credit: @para1lel. The Selberg sieve through `tupleCount_uniform_bound` and
its local penalty comparison are reused from @MBMMurad, PR #103233,
proofs/Erdos950.erdos_950.variants.sum_primes.R2.H3.lean.
We bound the penalty by an Euler product over any common multiple of the
pairwise differences, and absorb the square root error uniformly for X ≥ 2.
-/

/- SieveWeights -/

section S585Part_SieveWeights

noncomputable section S585_SieveWeights

open Finset Nat ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

namespace S585

def sieveG (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ d ∈ s.prodPrimes.divisors, if d ≤ z then s.selbergTerms d else 0

lemma sieveG_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) : 0 < sieveG s z := by
  classical
  unfold sieveG
  apply Finset.sum_pos'
  · intro d hd
    split_ifs
    · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · rfl
  · refine ⟨1, Nat.one_mem_divisors.mpr s.prodPrimes_ne_zero, ?_⟩
    rw [if_pos hz]
    exact s.selbergTerms_pos (one_dvd _)

def sieveTail (s : BoundingSieve) (z d : ℕ) : ℝ :=
  ∑ e ∈ s.prodPrimes.divisors, if d ∣ e ∧ e ≤ z then s.selbergTerms e else 0

def sieveLambda (s : BoundingSieve) (z d : ℕ) : ℝ :=
  (s.nu d)⁻¹ * (μ d : ℝ) * (sieveG s z)⁻¹ * sieveTail s z d

lemma sieveTail_nonneg (s : BoundingSieve) (z d : ℕ) : 0 ≤ sieveTail s z d := by
  classical
  apply Finset.sum_nonneg
  intro e he
  split_ifs
  · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors he)).le
  · rfl

lemma sieveTail_le (s : BoundingSieve) (z d : ℕ) : sieveTail s z d ≤ sieveG s z := by
  classical
  apply Finset.sum_le_sum
  intro e he
  split_ifs with h h'
  · rfl
  · exact False.elim (h' h.2)
  · exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors he)).le
  · rfl

lemma sieveLambda_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    sieveLambda s z 1 = 1 := by
  classical
  have he : sieveTail s z 1 = sieveG s z := by simp [sieveTail, sieveG]
  simp [sieveLambda, s.nu_mult.1, he,
    (sieveG_pos s hz).ne']

lemma sieveLambda_eq_zero_of_not_dvd (s : BoundingSieve) (z d : ℕ)
    (hd : ¬ d ∣ s.prodPrimes) : sieveLambda s z d = 0 := by
  classical
  have he : sieveTail s z d = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    exact if_neg (fun h => hd (h.1.trans (Nat.dvd_of_mem_divisors he)))
  simp [sieveLambda, he]

lemma sieveLambda_eq_zero_of_lt (s : BoundingSieve) {z d : ℕ}
    (hd : z < d) : sieveLambda s z d = 0 := by
  classical
  have he : sieveTail s z d = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    apply if_neg
    intro h
    have := Nat.le_of_dvd (Nat.pos_of_mem_divisors he) h.1
    omega
  simp [sieveLambda, he]

lemma nu_mul_sieveLambda (s : BoundingSieve) (z : ℕ) {d : ℕ}
    (hd : d ∣ s.prodPrimes) :
    s.nu d * sieveLambda s z d = (μ d : ℝ) * (sieveG s z)⁻¹ * sieveTail s z d := by
  unfold sieveLambda
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (s.nu_ne_zero hd), one_mul]

lemma moebius_upper_divisor_sum (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul,
        ← isMultiplicative_moebius.map_mul_of_coprime, hmul]
      apply coprime_of_squarefree_mul
      rw [hmul]
      exact hm
    · intro d _ hdl
      rw [if_neg hdl.symm, smul_zero]
    · intro h
      exact False.elim (h (Nat.mem_divisors.mpr ⟨hl, hm_pos.ne'⟩))
  · rw [if_neg hl, sum_eq_zero]
    intro d hd
    rw [if_neg, smul_zero]
    intro h
    subst d
    exact hl (Nat.dvd_of_mem_divisors hd)

lemma moebius_interval_sum {P : ℕ} (hP : Squarefree P) (l m : ℕ)
    (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  have h : (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0) =
      if l = m then (μ l : ℤ) else 0 := by
    rw [← moebius_upper_divisor_sum l m (Squarefree.squarefree_of_dvd hm hP)]
    rw [← Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    split_ifs <;> aesop
  exact_mod_cast h

lemma sieveLambda_diagonal (s : BoundingSieve) (z : ℕ) {l : ℕ}
    (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * sieveLambda s z d else 0) =
      if l ≤ z then s.selbergTerms l * (μ l : ℝ) * (sieveG s z)⁻¹ else 0 := by
  classical
  calc
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ k ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ k ∧ k ≤ z then
          s.selbergTerms k * (sieveG s z)⁻¹ * (μ d : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [nu_mul_sieveLambda s z (Nat.dvd_of_mem_divisors hd)]
      unfold sieveTail
      rw [Finset.mul_sum, Finset.ite_sum_zero]
      apply Finset.sum_congr rfl
      intro k hk
      split_ifs <;> ring_nf <;> aesop
    _ = ∑ k ∈ s.prodPrimes.divisors, if k ≤ z then
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
          s.selbergTerms k * (sieveG s z)⁻¹ else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul, Finset.sum_mul, Finset.ite_sum_zero]
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> ring_nf <;> aesop
    _ = _ := by
      rw [Finset.sum_eq_single l]
      · rw [moebius_interval_sum s.prodPrimes_squarefree l l
          (Nat.dvd_of_mem_divisors hl)]
        simp [mul_comm]
      · intro k hk hkl
        rw [moebius_interval_sum s.prodPrimes_squarefree l k
          (Nat.dvd_of_mem_divisors hk)]
        simp [Ne.symm hkl]
      · exact fun h => False.elim (h hl)

lemma sieveLambda_main (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (sieveLambda s z)) = (sieveG s z)⁻¹ := by
  classical
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc
    _ = ∑ l ∈ s.prodPrimes.divisors,
        (if l ≤ z then s.selbergTerms l else 0) * (sieveG s z)⁻¹ ^ 2 := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [sieveLambda_diagonal s z hl]
      have hg := (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).ne'
      have hm : (μ l : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree
          (s.squarefree_of_mem_divisors_prodPrimes hl)
      split_ifs
      · rw [mul_pow, mul_pow, hm, mul_one]
        field_simp
      · simp
    _ = sieveG s z * (sieveG s z)⁻¹ ^ 2 := by rw [← Finset.sum_mul]; rfl
    _ = _ := by field_simp [(sieveG_pos s hz).ne']

lemma abs_sieveLambda_le_nu_inv (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∣ s.prodPrimes) : |sieveLambda s z d| ≤ (s.nu d)⁻¹ := by
  have hnu := s.nu_pos_of_dvd_prodPrimes hd
  have hg := sieveG_pos s hz
  have hm : |(μ d : ℝ)| = 1 := by
    exact_mod_cast abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)
  unfold sieveLambda
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hnu), hm, mul_one,
    abs_of_pos (inv_pos.mpr hg), abs_of_nonneg (sieveTail_nonneg s z d)]
  calc
    _ ≤ (s.nu d)⁻¹ * (sieveG s z)⁻¹ * sieveG s z :=
      mul_le_mul_of_nonneg_left (sieveTail_le s z d)
        (mul_nonneg (inv_nonneg.mpr hnu.le) (inv_nonneg.mpr hg.le))
    _ = _ := by rw [mul_assoc, inv_mul_cancel₀ hg.ne', mul_one]

lemma abs_sieveLambda_le_self (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z)
    (hnu : ∀ d, d ∣ s.prodPrimes → (1 : ℝ) / (d : ℝ) ≤ s.nu d)
    (hd : d ∣ s.prodPrimes) : |sieveLambda s z d| ≤ (d : ℝ) := by
  have hdpos : 0 < (d : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero s.prodPrimes_ne_zero)
  refine (abs_sieveLambda_le_nu_inv s hz hd).trans ?_
  rw [inv_le_iff_one_le_mul₀ (s.nu_pos_of_dvd_prodPrimes hd)]
  have h := (div_le_iff₀ hdpos).mp (hnu d hd)
  nlinarith

lemma divisor_triple_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
    (∑ d ∈ n.divisors, ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
      if d = Nat.lcm d1 d2 then f d1 d2 d else 0) := by
  congr! 1 with d hd
  rw [mem_divisors] at hd
  suffices ∀ d1 d2, (d1 ∣ d ∧ d2 ∣ d ∧ d = d1.lcm d2) = (d = d1.lcm d2) by
    simp_rw [← Nat.divisors_filter_dvd_of_dvd hd.2 hd.1,
      sum_filter, ite_sum_zero, ← ite_and, this]
  simp +contextual [← and_assoc, Nat.dvd_lcm_left, Nat.dvd_lcm_right]

lemma errSum_lambdaSquared_le (s : BoundingSieve) (w : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| := by
  classical
  calc
    _ ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
        if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
      unfold BoundingSieve.errSum BoundingSieve.lambdaSquared
      apply Finset.sum_le_sum
      intro d hd
      have habs :
          |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro d1 hd1
        exact Finset.abs_sum_le_sum_abs _ _
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right habs (abs_nonneg (s.rem d))
        _ = _ := by
          simp_rw [Finset.sum_mul, abs_ite, abs_mul, abs_zero, ite_mul, zero_mul]
    _ = ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ s.prodPrimes.divisors,
        ∑ d2 ∈ s.prodPrimes.divisors,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 :=
      divisor_triple_sum _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d1 hd1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d2 hd2
      have h : Nat.lcm d1 d2 ∣ s.prodPrimes :=
        Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors hd1, Nat.dvd_of_mem_divisors hd2⟩
      rw [Finset.sum_ite_eq_of_mem' _ _ _ (Nat.mem_divisors.mpr ⟨h, s.prodPrimes_ne_zero⟩)]

lemma sieveLambda_error (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z)
    (hnu : ∀ d, d ∣ s.prodPrimes → (1 : ℝ) / (d : ℝ) ≤ s.nu d)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.errSum (BoundingSieve.lambdaSquared (sieveLambda s z)) ≤ (z : ℝ) ^ 6 := by
  classical
  let D := s.prodPrimes.divisors.filter (fun d => d ≤ z)
  have hD : D.card ≤ z := by
    calc
      D.card ≤ (Finset.Icc 1 z).card := by
        apply Finset.card_le_card
        intro d hd
        obtain ⟨hd, hdz⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hdz⟩
      _ = z := by simp
  have hDc : (D.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        |sieveLambda s z d1| * |sieveLambda s z d2| * |s.rem (Nat.lcm d1 d2)| :=
      errSum_lambdaSquared_le s _
    _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
        if d1 ≤ z ∧ d2 ≤ z then (z : ℝ) ^ 4 else 0 := by
      apply Finset.sum_le_sum
      intro d1 hd1
      apply Finset.sum_le_sum
      intro d2 hd2
      by_cases h1 : d1 ≤ z
      · by_cases h2 : d2 ≤ z
        · rw [if_pos ⟨h1, h2⟩]
          have hc1 : (d1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
          have hc2 : (d2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast h2
          have hl1 := (abs_sieveLambda_le_self s hz hnu
            (Nat.dvd_of_mem_divisors hd1)).trans hc1
          have hl2 := (abs_sieveLambda_le_self s hz hnu
            (Nat.dvd_of_mem_divisors hd2)).trans hc2
          have hprod : |sieveLambda s z d1| * |sieveLambda s z d2| ≤ (z : ℝ) ^ 2 := by
            simpa only [pow_two] using mul_le_mul hl1 hl2
              (abs_nonneg (sieveLambda s z d2)) (Nat.cast_nonneg z)
          have hlcm : Nat.lcm d1 d2 ≤ d1 * d2 := by
            apply Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors hd1)
              (Nat.pos_of_mem_divisors hd2))
            exact Nat.lcm_dvd_iff.mpr ⟨⟨d2, rfl⟩, ⟨d1, Nat.mul_comm _ _⟩⟩
          have hlcmc : (Nat.lcm d1 d2 : ℝ) ≤ (d1 : ℝ) * (d2 : ℝ) := by
            exact_mod_cast hlcm
          have hr : |s.rem (Nat.lcm d1 d2)| ≤ (z : ℝ) ^ 2 := by
            calc
              _ ≤ (Nat.lcm d1 d2 : ℝ) := hrem _
                (Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors hd1,
                  Nat.dvd_of_mem_divisors hd2⟩)
              _ ≤ (d1 : ℝ) * (d2 : ℝ) := hlcmc
              _ ≤ (z : ℝ) ^ 2 := by
                simpa only [pow_two] using mul_le_mul hc1 hc2
                  (Nat.cast_nonneg d2) (Nat.cast_nonneg z)
          calc
            _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := mul_le_mul hprod hr
              (abs_nonneg _) (sq_nonneg _)
            _ = _ := by ring
        · rw [sieveLambda_eq_zero_of_lt s (Nat.lt_of_not_ge h2)]
          simp [h2]
      · rw [sieveLambda_eq_zero_of_lt s (Nat.lt_of_not_ge h1)]
        simp [h1]
    _ = (D.card : ℝ) ^ 2 * (z : ℝ) ^ 4 := by
      simp only [ite_and, ← Finset.ite_sum_zero, ← Finset.sum_filter]
      simp [D, pow_two, mul_assoc]
    _ ≤ (z : ℝ) ^ 6 := by
      have hsq : (D.card : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hDc 2
      calc
        _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hsq (pow_nonneg (Nat.cast_nonneg z) _)
        _ = _ := by ring

theorem weak_selberg_bound (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z)
    (hnu : ∀ d, d ∣ s.prodPrimes → (1 : ℝ) / (d : ℝ) ≤ s.nu d)
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.siftedSum ≤ s.totalMass / sieveG s z + (z : ℝ) ^ 6 := by
  have hs := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (sieveLambda s z))
    (BoundingSieve.upperMoebius_lambdaSquared _ (sieveLambda_one s hz))
  rw [sieveLambda_main s hz] at hs
  exact hs.trans (by
    simpa only [div_eq_mul_inv] using
      add_le_add (le_refl (s.totalMass * (sieveG s z)⁻¹)) (sieveLambda_error s hz hnu hrem))

end S585

end S585_SieveWeights

end S585Part_SieveWeights

/- PrimeLog -/

section S585Part_PrimeLog

noncomputable section
open Finset
open scoped BigOperators
namespace S585

lemma div_le_factorization_factorial {N p : ℕ} (hp : p.Prime) :
    N / p ≤ N.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
  simpa using Finset.single_le_sum (fun i (_ : i ∈ Finset.Ico 1 (Nat.log p N + 2)) =>
    Nat.zero_le (N / p ^ i)) (show 1 ∈ Finset.Ico 1 (Nat.log p N + 2) by simp)

lemma nat_le_twice_mul_div {N p : ℕ} (hp : 0 < p) (hpN : p ≤ N) :
    N ≤ 2 * p * (N / p) := by
  have hdiv : 1 ≤ N / p := Nat.one_le_div_iff hp |>.mpr hpN
  have hmod := Nat.mod_lt N hp
  have heq := Nat.mod_add_div N p
  nlinarith

lemma prime_log_sum_factorial_le (N : ℕ) :
    (∑ p ∈ Nat.primesLE N,
      (N.factorial.factorization p : ℝ) * Real.log p) ≤ Real.log N.factorial := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.mp hp
    exact Finsupp.mem_support_iff.mpr
      (hp.factorization_pos_of_dvd (Nat.factorial_ne_zero N)
        (Nat.dvd_factorial hp.pos hpN)).ne'
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma log_factorial_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log N.factorial ≤ (N : ℝ) * Real.log N := by
  have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
    (show (N.factorial : ℝ) ≤ (N : ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
  simpa only [Real.log_pow] using h

lemma prime_log_reciprocal_sum_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ Nat.primesLE N, Real.log p / (p : ℝ)) ≤ 2 * Real.log N := by
  have hNp : (0 : ℝ) < N := by positivity
  have hterm : ∀ p ∈ Nat.primesLE N,
      (N : ℝ) * (Real.log p / (p : ℝ)) ≤
        2 * (N.factorial.factorization p : ℝ) * Real.log p := by
    intro p hp
    obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.mp hp
    have hpc : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hn : (N : ℝ) ≤ 2 * (p : ℝ) * (N / p : ℕ) := by
      exact_mod_cast nat_le_twice_mul_div hp.pos hpN
    have hf : ((N / p : ℕ) : ℝ) ≤ (N.factorial.factorization p : ℝ) := by
      exact_mod_cast div_le_factorization_factorial hp
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hnf : (N : ℝ) ≤ 2 * (p : ℝ) * (N.factorial.factorization p : ℝ) :=
      hn.trans (mul_le_mul_of_nonneg_left hf (by positivity))
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpc).mpr
    nlinarith [mul_le_mul_of_nonneg_right hnf hl]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hfactor : (∑ p ∈ Nat.primesLE N,
      2 * (N.factorial.factorization p : ℝ) * Real.log p) =
      2 * ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ) * Real.log p := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hfactor] at hsum
  have hlog := (prime_log_sum_factorial_le N).trans (log_factorial_le N hN)
  nlinarith

end S585
end

end S585Part_PrimeLog

/- EulerHarmonic -/

section S585Part_EulerHarmonic

noncomputable section
open Finset
open scoped BigOperators

namespace S585

def reciprocalNatHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [Nat.cast_mul, mul_comm]

lemma harmonic_le_reciprocal_euler (N : ℕ) :
    (harmonic N : ℝ) ≤ ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  have hs := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := reciprocalNatHom) (fun {p} hp => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (inv_lt_one₀ (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt))
    (N + 1)
  let f : {n // n ∈ Icc 1 N} → (N + 1).smoothNumbers := fun n =>
    ⟨n.1, Nat.mem_smoothNumbers_of_lt (by have := (mem_Icc.mp n.2).1; omega)
      (by have := (mem_Icc.mp n.2).2; omega)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun x : (N + 1).smoothNumbers => x.val) hab
  have hsum := sum_le_hasSum ((Icc 1 N).attach.image f)
    (fun i _ => show 0 ≤ reciprocalNatHom i.1 by dsimp [reciprocalNatHom]; positivity) hs.2
  have heq : (∑ i ∈ (Icc 1 N).attach.image f, reciprocalNatHom i.1) =
      ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by
    rw [sum_image (fun a _ b _ h => hf h)]
    change (∑ n ∈ (Icc 1 N).attach, (n.val : ℝ)⁻¹) = _
    exact Finset.sum_attach (Icc 1 N) (fun n : ℕ => (n : ℝ)⁻¹)
  rw [heq] at hsum
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.primesLE, reciprocalNatHom, MonoidHom.coe_mk, OneHom.coe_mk] using hsum

end S585
end

end S585Part_EulerHarmonic

/- TupleDefs -/

section S585Part_TupleDefs

noncomputable section

open Finset
open scoped BigOperators

namespace S585

/-- The product of the positive differences between distinct offsets. -/
def tupleDiscriminant (H : Finset ℕ) : ℕ :=
  ∏ t ∈ (H ×ˢ H).filter (fun t => t.1 < t.2), (t.2 - t.1)

lemma tupleDiscriminant_pos (H : Finset ℕ) : 0 < tupleDiscriminant H := by
  apply Finset.prod_pos
  intro t ht
  exact Nat.sub_pos_of_lt (mem_filter.mp ht).2

lemma tupleDiscriminant_ne_zero (H : Finset ℕ) : tupleDiscriminant H ≠ 0 :=
  (tupleDiscriminant_pos H).ne'

lemma difference_dvd_tupleDiscriminant {H : Finset ℕ} {a b : ℕ}
    (ha : a ∈ H) (hb : b ∈ H) (hab : a < b) : b - a ∣ tupleDiscriminant H := by
  apply Finset.dvd_prod_of_mem (fun t : ℕ × ℕ => t.2 - t.1) (a := (a, b))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩

def tupleBadMod (H : Finset ℕ) : ℕ := H.card.factorial * tupleDiscriminant H

lemma tupleBadMod_pos (H : Finset ℕ) : 0 < tupleBadMod H :=
  Nat.mul_pos H.card.factorial_pos (tupleDiscriminant_pos H)

def tuplePrimeSet (H : Finset ℕ) (R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun p => p.Prime ∧ H.card < p ∧ ¬ p ∣ tupleDiscriminant H)

def tuplePrimes (H : Finset ℕ) (R : ℕ) : ℕ := ∏ p ∈ tuplePrimeSet H R, p

lemma mem_tuplePrimeSet {H : Finset ℕ} {R p : ℕ} :
    p ∈ tuplePrimeSet H R ↔
      p.Prime ∧ p ≤ R ∧ H.card < p ∧ ¬ p ∣ tupleDiscriminant H := by
  simp only [tuplePrimeSet, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, hpR⟩, hp, hpr, hpD⟩
    exact ⟨hp, hpR, hpr, hpD⟩
  · rintro ⟨hp, hpR, hpr, hpD⟩
    exact ⟨⟨hp.one_le, hpR⟩, hp, hpr, hpD⟩

lemma tuplePrimes_squarefree (H : Finset ℕ) (R : ℕ) : Squarefree (tuplePrimes H R) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_tuplePrimeSet.mp hp).1
        (mem_tuplePrimeSet.mp hq).1).mpr hpq)
  · intro p hp
    exact (mem_tuplePrimeSet.mp hp).1.squarefree

lemma tuplePrimes_ne_zero (H : Finset ℕ) (R : ℕ) : tuplePrimes H R ≠ 0 :=
  (tuplePrimes_squarefree H R).ne_zero

lemma tuplePrimes_primeFactors (H : Finset ℕ) (R : ℕ) :
    (tuplePrimes H R).primeFactors = tuplePrimeSet H R := by
  exact Nat.primeFactors_prod (fun _ hp => (mem_tuplePrimeSet.mp hp).1)

lemma prime_dvd_tuplePrimes {H : Finset ℕ} {R p : ℕ} (hp : p.Prime) :
    p ∣ tuplePrimes H R ↔ p ∈ tuplePrimeSet H R := by
  rw [← tuplePrimes_primeFactors]
  simp only [Nat.mem_primeFactors_of_ne_zero (tuplePrimes_ne_zero H R), hp, true_and]

lemma squarefree_dvd_tuplePrimes {H : Finset ℕ} {R d : ℕ} (hd : Squarefree d)
    (hdR : d ≤ R) (hdB : Nat.Coprime d (tupleBadMod H)) : d ∣ tuplePrimes H R := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpB : ¬ p ∣ tupleBadMod H :=
    hpp.coprime_iff_not_dvd.mp (hdB.of_dvd_left hpd)
  apply mem_tuplePrimeSet.mpr
  refine ⟨hpp, (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hpd).trans hdR, ?_, ?_⟩
  · by_contra h
    have hpf : p ∣ H.card.factorial := Nat.dvd_factorial hpp.pos (by omega)
    exact hpB (dvd_mul_of_dvd_left hpf (tupleDiscriminant H))
  · intro hpD
    exact hpB (dvd_mul_of_dvd_right hpD H.card.factorial)

def tupleNu (r : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => (r : ℝ) / (p : ℝ))

lemma tupleNu_multiplicative (r : ℕ) : (tupleNu r).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

lemma tupleNu_prime (r : ℕ) {p : ℕ} (hp : p.Prime) :
    tupleNu r p = (r : ℝ) / (p : ℝ) := by
  simp [tupleNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

lemma tupleNu_squarefree (r : ℕ) {d : ℕ} (hd : Squarefree d) :
    tupleNu r d = (r : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  rw [tupleNu, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,
    Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hd]

lemma tupleNu_lower {H : Finset ℕ} (hH : H.Nonempty) {R d : ℕ}
    (hd : d ∣ tuplePrimes H R) : (1 : ℝ) / (d : ℝ) ≤ tupleNu H.card d := by
  have hsf := (tuplePrimes_squarefree H R).squarefree_of_dvd hd
  rw [tupleNu_squarefree H.card hsf]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  apply one_le_pow₀
  exact_mod_cast hH.card_pos

def tupleValue (H : Finset ℕ) (n : ℕ) : ℕ := ∏ h ∈ H, (n + 1 + h)

lemma tupleValue_pos (H : Finset ℕ) (n : ℕ) : 0 < tupleValue H n := by
  exact Finset.prod_pos fun h _ => by omega

lemma tupleValue_strictMono {H : Finset ℕ} (hH : H.Nonempty) :
    StrictMono (tupleValue H) := by
  intro m n hmn
  apply Finset.prod_lt_prod_of_nonempty
  · intro h _
    omega
  · intro h _
    omega
  · exact hH

def tupleSieve (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) : BoundingSieve where
  support := (range (X + 1)).image (tupleValue H)
  prodPrimes := tuplePrimes H R
  prodPrimes_squarefree := tuplePrimes_squarefree H R
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X + 1
  nu := tupleNu H.card
  nu_mult := tupleNu_multiplicative H.card
  nu_pos_of_prime := by
    intro p hp _
    rw [tupleNu_prime H.card hp]
    exact div_pos (by exact_mod_cast hH.card_pos) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hpd
    rw [tupleNu_prime H.card hp]
    apply (div_lt_one (by exact_mod_cast hp.pos)).mpr
    exact_mod_cast (mem_tuplePrimeSet.mp ((prime_dvd_tuplePrimes hp).mp hpd)).2.2.1

lemma tupleSieve_nu_lower (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) {d : ℕ}
    (hd : d ∣ (tupleSieve H hH X R).prodPrimes) :
    (1 : ℝ) / (d : ℝ) ≤ (tupleSieve H hH X R).nu d :=
  tupleNu_lower hH hd

lemma tupleSieve_multSum (H : Finset ℕ) (hH : H.Nonempty) (X R d : ℕ) :
    (tupleSieve H hH X R).multSum d =
      (((range (X + 1)).filter (fun n => d ∣ tupleValue H n)).card : ℝ) := by
  simp only [BoundingSieve.multSum, tupleSieve]
  rw [sum_image]
  · simp
  · intro m _ n _ h
    exact (tupleValue_strictMono hH).injective h

def tupleCount (H : Finset ℕ) (X : ℕ) : ℕ :=
  ((range (X + 1)).filter (fun n => ∀ h ∈ H, (n + 1 + h).Prime)).card

end S585
end

end S585Part_TupleDefs

/- TupleSieve -/

section S585Part_TupleSieve

noncomputable section

open Finset
open scoped BigOperators

namespace S585

def tupleRoots (H : Finset ℕ) (d : ℕ) :=
  {x : ZMod d // (∏ h ∈ H, (x + 1 + (h : ZMod d))) = 0}

def tupleRootCount (H : Finset ℕ) (d : ℕ) : ℕ := Nat.card (tupleRoots H d)

def tupleRootsCRT (H : Finset ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    tupleRoots H (m * n) ≃ tupleRoots H m × tupleRoots H n where
  toFun x :=
    (⟨(ZMod.chineseRemainder hmn x.val).1, by
      have h := congrArg (fun t => (ZMod.chineseRemainder hmn t).1) x.property
      simpa only [map_prod, map_add, map_natCast, map_one, map_zero,
        Prod.fst_prod, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero] using h⟩,
     ⟨(ZMod.chineseRemainder hmn x.val).2, by
      have h := congrArg (fun t => (ZMod.chineseRemainder hmn t).2) x.property
      simpa only [map_prod, map_add, map_natCast, map_one, map_zero,
        Prod.snd_prod, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero] using h⟩)
  invFun x := ⟨(ZMod.chineseRemainder hmn).symm (x.1.val, x.2.val), by
    apply (ZMod.chineseRemainder hmn).injective
    simp only [map_prod, map_add, map_natCast, map_one, map_zero,
      RingEquiv.apply_symm_apply]
    apply Prod.ext
    · simpa only [Prod.fst_prod, Prod.fst_add, Prod.fst_natCast, Prod.fst_one,
        Prod.fst_zero] using x.1.property
    · simpa only [Prod.snd_prod, Prod.snd_add, Prod.snd_natCast, Prod.snd_one,
        Prod.snd_zero] using x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (ZMod.chineseRemainder hmn).symm_apply_apply x.val
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst ((ZMod.chineseRemainder hmn).apply_symm_apply
        (x.1.val, x.2.val))
    · apply Subtype.ext
      exact congrArg Prod.snd ((ZMod.chineseRemainder hmn).apply_symm_apply
        (x.1.val, x.2.val))

lemma tupleRootCount_mul (H : Finset ℕ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    tupleRootCount H (m * n) = tupleRootCount H m * tupleRootCount H n := by
  exact (Nat.card_congr (tupleRootsCRT H hmn)).trans (Nat.card_prod _ _)

lemma tupleRootCount_one (H : Finset ℕ) : tupleRootCount H 1 = 1 := by
  have h : ∀ x : ZMod 1, (∏ h ∈ H, (x + 1 + (h : ZMod 1))) = 0 :=
    fun _ => Subsingleton.elim _ _
  unfold tupleRootCount tupleRoots
  simp only [h, Nat.card_eq_fintype_card, Fintype.card_subtype_true, ZMod.card]

lemma tupleCast_inj {H : Finset ℕ} {p a b : ℕ}
    (hpD : ¬ p ∣ tupleDiscriminant H) (ha : a ∈ H) (hb : b ∈ H)
    (he : (a : ZMod p) = (b : ZMod p)) : a = b := by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hab | hba
  · have hz : ((b - a : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hab.le, he, sub_self]
    exact hpD (((ZMod.natCast_eq_zero_iff (b - a) p).mp hz).trans
      (difference_dvd_tupleDiscriminant ha hb hab))
  · have hz : ((a - b : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hba.le, he, sub_self]
    exact hpD (((ZMod.natCast_eq_zero_iff (a - b) p).mp hz).trans
      (difference_dvd_tupleDiscriminant hb ha hba))

lemma tupleRootCount_prime (H : Finset ℕ) {p : ℕ}
    (hp : p.Prime) (hpD : ¬ p ∣ tupleDiscriminant H) :
    tupleRootCount H p = H.card := by
  let : Fact p.Prime := ⟨hp⟩
  have hlinear (x : ZMod p) (h : ℕ) :
      x + 1 + (h : ZMod p) = 0 ↔ x = -(1 + (h : ZMod p)) := by
    rw [add_assoc, add_eq_zero_iff_eq_neg]
  have hfilter : (univ.filter (fun x : ZMod p =>
      (∏ h ∈ H, (x + 1 + (h : ZMod p))) = 0)) =
      H.image (fun h : ℕ => -(1 + (h : ZMod p))) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Finset.prod_eq_zero_iff,
      hlinear, mem_image]
    constructor
    · rintro ⟨h, hh, hx⟩
      exact ⟨h, hh, hx.symm⟩
    · rintro ⟨h, hh, hx⟩
      exact ⟨h, hh, hx.symm⟩
  unfold tupleRootCount tupleRoots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter]
  apply Finset.card_image_of_injOn
  intro a ha b hb he
  apply tupleCast_inj hpD ha hb
  exact add_left_cancel (neg_injective he)

lemma tupleRootCount_prod (H : Finset ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ ¬ p ∣ tupleDiscriminant H) :
    tupleRootCount H (∏ p ∈ s, p) = H.card ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [tupleRootCount_one]
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hss : ∀ q ∈ s, q.Prime ∧ ¬ q ∣ tupleDiscriminant H :=
      fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      apply (Nat.coprime_primes hp.1 (hss q hq).1).mpr
      intro heq
      exact hps (heq ▸ hq)
    rw [prod_insert hps, tupleRootCount_mul H hcop, tupleRootCount_prime H hp.1 hp.2,
      ih hss, card_insert_of_notMem hps, pow_succ]
    ring

lemma tupleRootCount_of_dvd {H : Finset ℕ} {R d : ℕ}
    (hd : d ∣ tuplePrimes H R) : tupleRootCount H d = H.card ^ d.primeFactors.card := by
  have hsf := (tuplePrimes_squarefree H R).squarefree_of_dvd hd
  calc
    tupleRootCount H d = tupleRootCount H (∏ p ∈ d.primeFactors, p) := by
      rw [Nat.prod_primeFactors_of_squarefree hsf]
    _ = H.card ^ d.primeFactors.card := by
      apply tupleRootCount_prod
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hd
      exact ⟨hpp, (mem_tuplePrimeSet.mp ((prime_dvd_tuplePrimes hpp).mp hpP)).2.2.2⟩

lemma tupleRootCount_eq_count (H : Finset ℕ) (d : ℕ) (hd : d ≠ 0) :
    tupleRootCount H d = Nat.count (fun n => d ∣ tupleValue H n) d := by
  classical
  let : NeZero d := ⟨hd⟩
  unfold tupleRootCount tupleRoots
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.count_eq_card_filter_range]
  symm
  apply Finset.card_bij (fun (n : ℕ) _ => (n : ZMod d))
  · intro n hn
    simp only [mem_filter, mem_univ, true_and]
    have h := (ZMod.natCast_eq_zero_iff (tupleValue H n) d).mpr (mem_filter.mp hn).2
    simpa only [tupleValue, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using h
  · intro m hm n hn heq
    have h := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hm).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hn).1)] using h
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr x.val_lt, ?_⟩
    apply (ZMod.natCast_eq_zero_iff (tupleValue H x.val) d).mp
    simpa only [tupleValue, Nat.cast_prod, Nat.cast_add, Nat.cast_one,
      ZMod.natCast_zmod_val] using (mem_filter.mp hx).2

lemma tupleValue_periodic (H : Finset ℕ) (d q n : ℕ) :
    d ∣ tupleValue H (q * d + n) ↔ d ∣ tupleValue H n := by
  have h : q * d + n ≡ n [MOD d] := by simp [Nat.ModEq]
  have hval : tupleValue H (q * d + n) ≡ tupleValue H n [MOD d] :=
    Nat.ModEq.prod fun a _ => (h.add (Nat.ModEq.refl 1)).add (Nat.ModEq.refl a)
  exact hval.dvd_iff dvd_rfl

lemma tuple_count_blocks (H : Finset ℕ) (d q : ℕ) :
    Nat.count (fun n => d ∣ tupleValue H n) (q * d) =
      q * Nat.count (fun n => d ∣ tupleValue H n) d := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.count_add]
    simp_rw [tupleValue_periodic]
    rw [ih]
    ring

lemma tuple_count_div_mod (H : Finset ℕ) (d N : ℕ) :
    Nat.count (fun n => d ∣ tupleValue H n) N =
      (N / d) * Nat.count (fun n => d ∣ tupleValue H n) d +
        Nat.count (fun n => d ∣ tupleValue H n) (N % d) := by
  conv_lhs => rw [← Nat.div_add_mod N d]
  rw [Nat.mul_comm d (N / d)]
  rw [Nat.count_add, tuple_count_blocks]
  simp_rw [tupleValue_periodic]

lemma tuple_count_remainder (H : Finset ℕ) (d N : ℕ) (hd : d ≠ 0) :
    |(Nat.count (fun n => d ∣ tupleValue H n) N : ℝ) -
      (tupleRootCount H d : ℝ) / (d : ℝ) * (N : ℝ)| ≤ (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hcount : (tupleRootCount H d : ℝ) ≤ d := by
    rw [tupleRootCount_eq_count H d hd]
    exact_mod_cast (Nat.count_le (p := fun n => d ∣ tupleValue H n) (n := d))
  have htail :
      (Nat.count (fun n => d ∣ tupleValue H n) (N % d) : ℝ) ≤ d := by
    exact_mod_cast (Nat.count_le (p := fun n => d ∣ tupleValue H n) (n := N % d)).trans
      (Nat.mod_lt N (Nat.pos_of_ne_zero hd)).le
  have hprod : (tupleRootCount H d : ℝ) / (d : ℝ) * (N % d : ℕ) ≤ d := by
    calc
      (tupleRootCount H d : ℝ) / (d : ℝ) * (N % d : ℕ) ≤ 1 * (N % d : ℕ) :=
        mul_le_mul_of_nonneg_right ((div_le_one hdpos).mpr hcount) (by positivity)
      _ ≤ d := by
        rw [one_mul]
        exact_mod_cast (Nat.mod_lt N (Nat.pos_of_ne_zero hd)).le
  have heq : (Nat.count (fun n => d ∣ tupleValue H n) N : ℝ) -
      (tupleRootCount H d : ℝ) / (d : ℝ) * (N : ℝ) =
      (Nat.count (fun n => d ∣ tupleValue H n) (N % d) : ℝ) -
        (tupleRootCount H d : ℝ) / (d : ℝ) * (N % d : ℕ) := by
    rw [tuple_count_div_mod, ← tupleRootCount_eq_count H d hd]
    push_cast
    have hN : (N : ℝ) = (N / d : ℕ) * (d : ℝ) + (N % d : ℕ) := by
      exact_mod_cast (by simpa only [Nat.mul_comm d] using (Nat.div_add_mod N d).symm :
        N = N / d * d + N % d)
    rw [hN]
    field_simp
    ring
  rw [heq]
  apply abs_le.mpr
  have hnonneg : (0 : ℝ) ≤ (tupleRootCount H d : ℝ) / (d : ℝ) * (N % d : ℕ) := by
    positivity
  have htailnonneg : (0 : ℝ) ≤
      (Nat.count (fun n => d ∣ tupleValue H n) (N % d) : ℝ) := by positivity
  constructor <;> linarith

lemma tupleSieve_rem_bound (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) {d : ℕ}
    (hd : d ∣ (tupleSieve H hH X R).prodPrimes) :
    |(tupleSieve H hH X R).rem d| ≤ (d : ℝ) := by
  have hsf := (tuplePrimes_squarefree H R).squarefree_of_dvd hd
  rw [BoundingSieve.rem, tupleSieve_multSum, ← Nat.count_eq_card_filter_range]
  change |(Nat.count (fun n => d ∣ tupleValue H n) (X + 1) : ℝ) -
    tupleNu H.card d * ((X : ℝ) + 1)| ≤ d
  rw [tupleNu_squarefree H.card hsf, ← Nat.cast_pow, ← tupleRootCount_of_dvd hd]
  simpa only [Nat.cast_add, Nat.cast_one] using tuple_count_remainder H d (X + 1) hsf.ne_zero

lemma tupleSieve_siftedSum (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) :
    (tupleSieve H hH X R).siftedSum =
      (((range (X + 1)).filter
        (fun n => Nat.Coprime (tuplePrimes H R) (tupleValue H n))).card : ℝ) := by
  change (∑ n ∈ (range (X + 1)).image (tupleValue H),
    if Nat.Coprime (tuplePrimes H R) n then (1 : ℝ) else 0) = _
  rw [sum_image]
  · simp
  · intro m _ n _ h
    exact (tupleValue_strictMono hH).injective h

lemma prime_tuple_coprime {H : Finset ℕ} {R n : ℕ}
    (hprime : ∀ h ∈ H, (n + 1 + h).Prime) (hRn : R ≤ n) :
    Nat.Coprime (tuplePrimes H R) (tupleValue H n) := by
  unfold tupleValue
  rw [Nat.coprime_prod_right_iff]
  intro h hh
  apply Nat.Coprime.symm
  apply (hprime h hh).coprime_iff_not_dvd.mpr
  intro hd
  have hm := (prime_dvd_tuplePrimes (hprime h hh)).mp hd
  have hle := (mem_tuplePrimeSet.mp hm).2.1
  omega

lemma tupleCount_le_sifted (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ) :
    (tupleCount H X : ℝ) ≤ (R : ℝ) + (tupleSieve H hH X R).siftedSum := by
  have hsub :
      (range (X + 1)).filter (fun n => ∀ h ∈ H, (n + 1 + h).Prime) ⊆
        (range R) ∪ ((range (X + 1)).filter
          (fun n => Nat.Coprime (tuplePrimes H R) (tupleValue H n))) := by
    intro n hn
    obtain ⟨hnX, hprime⟩ := mem_filter.mp hn
    by_cases hnR : n < R
    · exact mem_union_left _ (mem_range.mpr hnR)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨hnX, prime_tuple_coprime hprime (by omega)⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hbound : tupleCount H X ≤ R +
      (((range (X + 1)).filter
        (fun n => Nat.Coprime (tuplePrimes H R) (tupleValue H n))).card) := by
    simpa only [tupleCount, card_range] using hc
  rw [tupleSieve_siftedSum]
  exact_mod_cast hbound

lemma tupleSieve_selbergTerms_ge_nu (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ)
    {d : ℕ} (hd : d ∣ (tupleSieve H hH X R).prodPrimes) :
    (tupleSieve H hH X R).nu d ≤ (tupleSieve H hH X R).selbergTerms d := by
  let s := tupleSieve H hH X R
  change s.nu d ≤ s.selbergTerms d
  rw [s.selbergTerms_apply]
  apply le_mul_of_one_le_right (s.nu_pos_of_dvd_prodPrimes hd).le
  apply Finset.one_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  apply (one_le_inv₀ (sub_pos.mpr (s.nu_lt_one_of_prime p hpp hpd))).mpr
  linarith [s.nu_pos_of_prime p hpp hpd]

lemma tupleSieve_selbergTerms_formula (H : Finset ℕ) (hH : H.Nonempty) (X R : ℕ)
    {d : ℕ} (hd : d ∣ (tupleSieve H hH X R).prodPrimes) :
    (tupleSieve H hH X R).selbergTerms d =
      ∏ p ∈ d.primeFactors, (H.card : ℝ) / ((p : ℝ) - H.card) := by
  have hsf := (tuplePrimes_squarefree H R).squarefree_of_dvd hd
  rw [BoundingSieve.selbergTerms_apply]
  change tupleNu H.card d * (∏ p ∈ d.primeFactors, (1 - tupleNu H.card p)⁻¹) = _
  rw [tupleNu, ArithmeticFunction.prodPrimeFactors_apply hsf.ne_zero,
    ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hpr : (H.card : ℝ) < p := by
    exact_mod_cast (mem_tuplePrimeSet.mp ((prime_dvd_tuplePrimes hpp).mp hpd)).2.2.1
  change (H.card : ℝ) / p * (1 - tupleNu H.card p)⁻¹ = _
  rw [tupleNu_prime H.card hpp]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hpr0 : (p : ℝ) - H.card ≠ 0 := by linarith
  field_simp

/-- An upper bound for any nonempty finite family of positive prime shifts.
The only nonsifted prime configurations occur for the at most `R` values `n < R`. -/
theorem tupleCount_raw_bound (H : Finset ℕ) (hH : H.Nonempty)
    (X R : ℕ) (hR : 1 ≤ R) :
    (tupleCount H X : ℝ) ≤
      ((X : ℝ) + 1) / sieveG (tupleSieve H hH X R) R + (R : ℝ) ^ 6 + R := by
  have hs := weak_selberg_bound (tupleSieve H hH X R) R hR
    (fun _ hd => tupleSieve_nu_lower H hH X R hd)
    (fun _ hd => tupleSieve_rem_bound H hH X R hd)
  have hc := tupleCount_le_sifted H hH X R
  change (tupleSieve H hH X R).siftedSum ≤
    ((X : ℝ) + 1) / sieveG (tupleSieve H hH X R) R + (R : ℝ) ^ 6 at hs
  linarith

end S585
end

end S585Part_TupleSieve

namespace S585
open Finset

noncomputable def primePenalty (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + 4 / (p : ℝ))

lemma one_le_primePenalty (n : ℕ) : 1 ≤ primePenalty n := by
  apply Finset.one_le_prod
  intro p hp
  have : 0 ≤ (4 : ℝ) / (p : ℝ) := by positivity
  linarith

lemma primePenalty_nonneg (n : ℕ) : 0 ≤ primePenalty n :=
  le_trans zero_le_one (one_le_primePenalty n)

lemma primePenalty_le_of_primeFactors_subset {m n : ℕ}
    (h : m.primeFactors ⊆ n.primeFactors) : primePenalty m ≤ primePenalty n := by
  unfold primePenalty
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p _
    positivity
  · intro p _ _
    have : (0 : ℝ) ≤ 4 / p := by positivity
    linarith

end S585

/- SieveDenominator -/

section S585Part_SieveDenominator

noncomputable section
open Finset Nat ArithmeticFunction
open scoped BigOperators
namespace S585

lemma euler_local_correction (r : ℕ) (hr : r ≤ 4) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    1 ≤ (1 - t) ^ r * (1 + (r : ℝ) * t) * (1 + 256 * t ^ 2) := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  have hb : 1 - (r : ℝ) * t ≤ (1 - t) ^ r := by
    simpa only [mul_neg, ← sub_eq_add_neg] using
      (one_add_mul_le_pow (show (-2 : ℝ) ≤ -t by linarith) r)
  have hpow : (1 / 16 : ℝ) ≤ (1 - t) ^ r := by
    calc
      (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (1 - t) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      _ ≤ (1 - t) ^ r := pow_le_pow_of_le_one (by linarith) (by linarith) hr
  have hrt : 0 ≤ (r : ℝ) * t := mul_nonneg hr0 ht
  have hq : (1 / 16 : ℝ) ≤ (1 - t) ^ r * (1 + (r : ℝ) * t) := by
    have := mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - t) r) hrt
    nlinarith
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 + (r : ℝ) * t by positivity)
  have hr2 : (r : ℝ) ^ 2 ≤ 16 := by nlinarith
  have hs := mul_le_mul_of_nonneg_right hr2 (sq_nonneg t)
  have hq' : 1 - 16 * t ^ 2 ≤ (1 - t) ^ r * (1 + (r : ℝ) * t) := by
    nlinarith
  have hq'' := mul_le_mul_of_nonneg_right hq (show 0 ≤ 256 * t ^ 2 by positivity)
  nlinarith

lemma powerset_weighted_sum_le {α : Type*} [DecidableEq α]
    (s : Finset α) (w l : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hl : ∀ a ∈ s, 0 ≤ l a) :
    (∑ t ∈ s.powerset, (∏ a ∈ t, w a) * ∑ a ∈ t, l a) ≤
      (∏ a ∈ s, (1 + w a)) * ∑ a ∈ s, w a * l a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hwa := hw a (mem_insert_self a s)
    have hla := hl a (mem_insert_self a s)
    have hws : ∀ b ∈ s, 0 ≤ w b := fun b hb => hw b (mem_insert_of_mem hb)
    have hls : ∀ b ∈ s, 0 ≤ l b := fun b hb => hl b (mem_insert_of_mem hb)
    have ih' := ih hws hls
    let E := ∏ b ∈ s, (1 + w b)
    let T := ∑ t ∈ s.powerset, (∏ b ∈ t, w b) * ∑ b ∈ t, l b
    let A := ∑ b ∈ s, w b * l b
    have hE : 0 ≤ E := prod_nonneg fun b hb => by linarith [hws b hb]
    have hA : 0 ≤ A := sum_nonneg fun b hb => mul_nonneg (hws b hb) (hls b hb)
    have hT : T ≤ E * A := ih'
    have heq :
        (∑ t ∈ s.powerset, (∏ b ∈ insert a t, w b) * ∑ b ∈ insert a t, l b) =
          w a * l a * E + w a * T := by
      calc
        _ = ∑ t ∈ s.powerset,
            ((w a * l a) * (∏ b ∈ t, w b) +
              w a * ((∏ b ∈ t, w b) * ∑ b ∈ t, l b)) := by
          apply sum_congr rfl
          intro t ht
          have hat : a ∉ t := fun hat => ha ((mem_powerset.mp ht) hat)
          rw [prod_insert hat, sum_insert hat]
          ring
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← prod_one_add]
    rw [sum_powerset_insert ha, heq, prod_insert ha, sum_insert ha]
    change T + (w a * l a * E + w a * T) ≤ (1 + w a) * E * (w a * l a + A)
    have hmul := mul_le_mul_of_nonneg_left hT (show 0 ≤ 1 + w a by linarith)
    have hextra : 0 ≤ w a ^ 2 * l a * E := by positivity
    nlinarith

lemma powerset_log_weight_bound (s : Finset ℕ) (r Y : ℕ)
    (hs : s ⊆ Nat.primesLE Y) (hY : 1 ≤ Y) :
    (∑ t ∈ s.powerset, (∏ p ∈ t, (r : ℝ) / p) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) ≤
      (∏ p ∈ s, (1 + (r : ℝ) / p)) * (2 * r * Real.log Y) := by
  have hw (p : ℕ) (hp : p ∈ s) : 0 ≤ (r : ℝ) / p := by positivity
  have hl (p : ℕ) (hp : p ∈ s) : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  have ht := powerset_weighted_sum_le s (fun p => (r : ℝ) / p)
    (fun p => Real.log p) hw hl
  have heq : (∑ t ∈ s.powerset, (∏ p ∈ t, (r : ℝ) / p) * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) =
      ∑ t ∈ s.powerset, (∏ p ∈ t, (r : ℝ) / p) * ∑ p ∈ t, Real.log p := by
    apply sum_congr rfl
    intro t ht
    congr 1
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE (hs (mem_powerset.mp ht hp))).ne_zero
  rw [heq]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => by positivity)
  have hsum : (∑ p ∈ s, Real.log p / (p : ℝ)) ≤
      ∑ p ∈ Nat.primesLE Y, Real.log p / (p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hmain := mul_le_mul_of_nonneg_left
    (hsum.trans (prime_log_reciprocal_sum_le Y hY)) (Nat.cast_nonneg (α := ℝ) r)
  calc
    (∑ p ∈ s, (r : ℝ) / p * Real.log p) =
        (r : ℝ) * ∑ p ∈ s, Real.log p / (p : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
    _ ≤ (r : ℝ) * (2 * Real.log Y) := hmain
    _ = _ := by ring

lemma euler_mass_le_twice_small_subsets (s : Finset ℕ) (r Y R : ℕ)
    (hs : s ⊆ Nat.primesLE Y) (hr : r ≤ 4) (hY : 2 ≤ Y) (hR : Y ^ 16 ≤ R) :
    (∏ p ∈ s, (1 + (r : ℝ) / p)) ≤
      2 * ∑ t ∈ s.powerset, if (∏ p ∈ t, p) ≤ R then ∏ p ∈ t, (r : ℝ) / p else 0 := by
  classical
  let W : Finset ℕ → ℝ := fun t => ∏ p ∈ t, (r : ℝ) / p
  let E := ∏ p ∈ s, (1 + (r : ℝ) / p)
  let C := ∑ t ∈ s.powerset, if (∏ p ∈ t, p) ≤ R then W t else 0
  let B := ∑ t ∈ s.powerset, if (∏ p ∈ t, p) ≤ R then 0 else W t
  have hW (t : Finset ℕ) : 0 ≤ W t := prod_nonneg fun p hp => by positivity
  have hE : 0 ≤ E := prod_nonneg fun p hp => by positivity
  have hL : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hpartition : C + B = E := by
    dsimp [C, B, E]
    rw [← sum_add_distrib, prod_one_add]
    apply sum_congr rfl
    intro t ht
    dsimp [W]
    split_ifs <;> simp
  have htail : 16 * Real.log Y * B ≤
      ∑ t ∈ s.powerset, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
    dsimp [B]
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    by_cases hsmall : (∏ p ∈ t, p) ≤ R
    · rw [if_pos hsmall, mul_zero]
      exact mul_nonneg (hW t) (Real.log_natCast_nonneg _)
    · rw [if_neg hsmall]
      have hprod : Y ^ 16 ≤ ∏ p ∈ t, p := hR.trans (le_of_lt (lt_of_not_ge hsmall))
      have hlog : 16 * Real.log Y ≤ Real.log ((∏ p ∈ t, p : ℕ) : ℝ) := by
        have hy0 : (0 : ℝ) < Y := by positivity
        have h := Real.log_le_log (pow_pos hy0 16)
          (show (Y : ℝ) ^ 16 ≤ (∏ p ∈ t, p : ℕ) by exact_mod_cast hprod)
        simpa only [Real.log_pow, Nat.cast_ofNat] using h
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlog (hW t)
  have hbound := powerset_log_weight_bound s r Y hs (by omega)
  change (∑ t ∈ s.powerset, W t * Real.log ((∏ p ∈ t, p : ℕ) : ℝ)) ≤ E * (2 * r * Real.log Y) at hbound
  have hr' : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_left hr' (show 0 ≤ 2 * E * Real.log Y by positivity)
  have hB : 2 * B ≤ E := by nlinarith [htail.trans hbound]
  change E ≤ 2 * C
  linarith

lemma nu_le_selbergTerms (s : BoundingSieve) {d : ℕ} (hd : d ∣ s.prodPrimes) :
    s.nu d ≤ s.selbergTerms d := by
  rw [s.selbergTerms_apply]
  have hp : 1 ≤ ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ := by
    apply one_le_prod
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hd
    have hν0 := s.nu_pos_of_prime p hpp hpd
    have hν1 := s.nu_lt_one_of_prime p hpp hpd
    exact (one_le_inv₀ (by linarith : 0 < 1 - s.nu p)).mpr (by linarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (s.nu_pos_of_dvd_prodPrimes hd).le

lemma small_subsets_le_sieveG (s : BoundingSieve) (q : Finset ℕ) (r R : ℕ)
    (hq : ∀ p ∈ q, p.Prime) (hqd : ∀ p ∈ q, p ∣ s.prodPrimes)
    (hν : ∀ p ∈ q, s.nu p = (r : ℝ) / p) :
    (∑ t ∈ q.powerset, if (∏ p ∈ t, p) ≤ R then ∏ p ∈ t, (r : ℝ) / p else 0) ≤
      sieveG s R := by
  classical
  let T := q.powerset.filter (fun t => (∏ p ∈ t, p) ≤ R)
  let D : Finset ℕ := T.image (fun t => ∏ p ∈ t, p)
  have hsub (t : Finset ℕ) (ht : t ∈ T) : t ⊆ q :=
    mem_powerset.mp (mem_filter.mp ht).1
  have htp (t : Finset ℕ) (ht : t ∈ T) : ∀ p ∈ t, p.Prime :=
    fun p hp => hq p (hsub t ht hp)
  have htd (t : Finset ℕ) (ht : t ∈ T) : (∏ p ∈ t, p) ∣ s.prodPrimes := by
    have hsubset : t ⊆ s.prodPrimes.primeFactors := by
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨htp t ht p hp, hqd p (hsub t ht hp), s.prodPrimes_ne_zero⟩
    have h := Finset.prod_dvd_prod_of_subset t s.prodPrimes.primeFactors id hsubset
    simpa only [id_eq, Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree] using h
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (T : Set (Finset ℕ)) := by
    intro t ht u hu h
    have hh := congrArg Nat.primeFactors h
    simpa only [Nat.primeFactors_prod (htp t ht), Nat.primeFactors_prod (htp u hu)] using hh
  have hDsub : D ⊆ s.prodPrimes.divisors.filter (fun d => d ≤ R) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨htd t ht, s.prodPrimes_ne_zero⟩,
      (mem_filter.mp ht).2⟩
  have hterm (t : Finset ℕ) (ht : t ∈ T) :
      (∏ p ∈ t, (r : ℝ) / p) ≤ s.selbergTerms (∏ p ∈ t, p) := by
    calc
      _ = s.nu (∏ p ∈ t, p) := by
        rw [← s.prod_primeFactors_nu (htd t ht), Nat.primeFactors_prod (htp t ht)]
        exact prod_congr rfl (fun p hp => (hν p (hsub t ht hp)).symm)
      _ ≤ _ := nu_le_selbergTerms s (htd t ht)
  calc
    _ = ∑ t ∈ T, ∏ p ∈ t, (r : ℝ) / p := by rw [sum_filter]
    _ ≤ ∑ t ∈ T, s.selbergTerms (∏ p ∈ t, p) := sum_le_sum hterm
    _ = ∑ d ∈ D, s.selbergTerms d := (sum_image hinj).symm
    _ ≤ ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ R), s.selbergTerms d := by
      apply sum_le_sum_of_subset_of_nonneg hDsub
      intro d hd _
      exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
    _ = sieveG s R := by rw [sum_filter]; rfl

lemma good_euler_le_twice_sieveG (s : BoundingSieve) (q : Finset ℕ) (r Y R : ℕ)
    (hq : q ⊆ Nat.primesLE Y) (hr : r ≤ 4) (hY : 2 ≤ Y) (hR : Y ^ 16 ≤ R)
    (hqd : ∀ p ∈ q, p ∣ s.prodPrimes)
    (hν : ∀ p ∈ q, s.nu p = (r : ℝ) / p) :
    (∏ p ∈ q, (1 + (r : ℝ) / p)) ≤ 2 * sieveG s R := by
  exact (euler_mass_le_twice_small_subsets q r Y R hq hr hY hR).trans
    (mul_le_mul_of_nonneg_left
      (small_subsets_le_sieveG s q r R (fun p hp => Nat.prime_of_mem_primesLE (hq hp)) hqd hν)
      (by norm_num))

def denominatorPrimeSet (r Δ Y : ℕ) : Finset ℕ :=
  (Nat.primesLE Y).filter (fun p => r < p ∧ ¬ p ∣ Δ)

lemma prod_union_le_prod_mul {α : Type*} [DecidableEq α] (a b : Finset α) (f : α → ℝ)
    (hf : ∀ x, 1 ≤ f x) :
    (∏ x ∈ a ∪ b, f x) ≤ (∏ x ∈ a, f x) * ∏ x ∈ b, f x := by
  have hi : 1 ≤ ∏ x ∈ a ∩ b, f x := one_le_prod (fun x _ => hf x)
  have hu : 0 ≤ ∏ x ∈ a ∪ b, f x := prod_nonneg (fun x _ => (hf x).trans' zero_le_one)
  have h := mul_le_mul_of_nonneg_left hi hu
  simpa only [mul_one, prod_union_inter] using h

lemma remove_bad_primes_bound (r Δ Y : ℕ) (hr : r ≤ 4) (hΔ : Δ ≠ 0) :
    (∏ p ∈ Nat.primesLE Y, (1 + (r : ℝ) / p)) ≤
      7 * (∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) *
        ∏ p ∈ denominatorPrimeSet r Δ Y, (1 + (r : ℝ) / p) := by
  classical
  let f : ℕ → ℝ := fun p => 1 + (r : ℝ) / p
  have hf (p : ℕ) : 1 ≤ f p := by
    dsimp [f]
    have := div_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) p)
    linarith
  have hcover : Nat.primesLE Y ⊆ denominatorPrimeSet r Δ Y ∪ (Nat.primesLE 4 ∪ Δ.primeFactors) := by
    intro p hp
    by_cases hpr : p ≤ r
    · exact mem_union_right _ (mem_union_left _ (Nat.mem_primesLE.mpr
        ⟨hpr.trans hr, Nat.prime_of_mem_primesLE hp⟩))
    · by_cases hpΔ : p ∣ Δ
      · exact mem_union_right _ (mem_union_right _
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp, hpΔ, hΔ⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, by omega, hpΔ⟩)
  have hsmall : (∏ p ∈ Nat.primesLE 4, f p) ≤ 7 := by
    calc
      _ ≤ ∏ p ∈ Nat.primesLE 4, (1 + 4 / (p : ℝ)) := by
        apply prod_le_prod (fun p _ => (hf p).trans' zero_le_one)
        intro p hp
        dsimp [f]
        gcongr
        exact_mod_cast hr
      _ = 7 := by
        have he : Nat.primesLE 4 = {2, 3} := by decide
        rw [he]
        norm_num
  have hbad : (∏ p ∈ Δ.primeFactors, f p) ≤
      ∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ)) := by
    apply prod_le_prod (fun p _ => (hf p).trans' zero_le_one)
    intro p hp
    dsimp [f]
    gcongr
    exact_mod_cast hr
  have hgood0 : 0 ≤ ∏ p ∈ denominatorPrimeSet r Δ Y, f p :=
    prod_nonneg (fun p _ => (hf p).trans' zero_le_one)
  have hbad0 : 0 ≤ ∏ p ∈ Δ.primeFactors, f p := prod_nonneg (fun p _ => (hf p).trans' zero_le_one)
  calc
    _ ≤ ∏ p ∈ denominatorPrimeSet r Δ Y ∪ (Nat.primesLE 4 ∪ Δ.primeFactors), f p :=
      prod_le_prod_of_subset_of_one_le hcover (fun p _ => (hf p).trans' zero_le_one) (fun p _ _ => hf p)
    _ ≤ (∏ p ∈ denominatorPrimeSet r Δ Y, f p) *
        ∏ p ∈ Nat.primesLE 4 ∪ Δ.primeFactors, f p := prod_union_le_prod_mul _ _ f hf
    _ ≤ (∏ p ∈ denominatorPrimeSet r Δ Y, f p) *
        ((∏ p ∈ Nat.primesLE 4, f p) * ∏ p ∈ Δ.primeFactors, f p) :=
      mul_le_mul_of_nonneg_left (prod_union_le_prod_mul _ _ f hf) hgood0
    _ ≤ (∏ p ∈ denominatorPrimeSet r Δ Y, f p) *
        (7 * ∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hgood0
      exact mul_le_mul hsmall hbad hbad0 (by norm_num)
    _ = _ := by dsimp [f]; ring

def eulerCorrectionConstant : ℝ :=
  Real.exp (256 * ∑' n : ℕ, ((n : ℝ)⁻¹) ^ 2)

lemma eulerCorrectionConstant_pos : 0 < eulerCorrectionConstant := Real.exp_pos _

lemma correction_product_le (s : Finset ℕ) :
    (∏ p ∈ s, (1 + 256 * ((p : ℝ)⁻¹) ^ 2)) ≤ eulerCorrectionConstant := by
  have hs : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ 2) := by
    simpa only [inv_pow] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
  have hsum := hs.sum_le_tsum s (fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∏ p ∈ s, Real.exp (256 * ((p : ℝ)⁻¹) ^ 2) := by
      apply prod_le_prod
      · intro p hp; positivity
      · intro p hp; simpa only [add_comm] using Real.add_one_le_exp (256 * ((p : ℝ)⁻¹) ^ 2)
    _ = Real.exp (256 * ∑ p ∈ s, ((p : ℝ)⁻¹) ^ 2) := by rw [mul_sum, Real.exp_sum]
    _ ≤ eulerCorrectionConstant := by
      unfold eulerCorrectionConstant
      exact Real.exp_le_exp.mpr (by linarith)

lemma full_euler_product_lower (r N : ℕ) (hr : r ≤ 4) :
    (harmonic N : ℝ) ^ r ≤
      eulerCorrectionConstant * ∏ p ∈ Nat.primesLE N, (1 + (r : ℝ) / p) := by
  have h0 : ∀ p ∈ Nat.primesLE N, 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact (inv_le_inv₀ (show (0 : ℝ) < p by linarith) (by norm_num : (0 : ℝ) < 2)).mpr hp2
    exact inv_nonneg.mpr (by linarith)
  have hlocal (p : ℕ) (hp : p ∈ Nat.primesLE N) :
      ((1 - (p : ℝ)⁻¹)⁻¹) ^ r ≤
        (1 + (r : ℝ) / p) * (1 + 256 * ((p : ℝ)⁻¹) ^ 2) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact (inv_le_inv₀ (show (0 : ℝ) < p by linarith) (by norm_num : (0 : ℝ) < 2)).mpr hp2
    have hc := euler_local_correction r hr (inv_nonneg.mpr (Nat.cast_nonneg p)) hinv
    rw [div_eq_mul_inv, inv_pow]
    apply (inv_le_iff_one_le_mul₀ (pow_pos (by linarith : 0 < 1 - (p : ℝ)⁻¹) r)).mpr
    nlinarith only [hc]
  have hh0 : (0 : ℝ) ≤ harmonic N := by
    exact_mod_cast (show (0 : ℚ) ≤ harmonic N by unfold harmonic; positivity)
  calc
    (harmonic N : ℝ) ^ r ≤ (∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹) ^ r :=
      pow_le_pow_left₀ hh0 (harmonic_le_reciprocal_euler N) r
    _ = ∏ p ∈ Nat.primesLE N, ((1 - (p : ℝ)⁻¹)⁻¹) ^ r := by rw [prod_pow]
    _ ≤ ∏ p ∈ Nat.primesLE N,
          ((1 + (r : ℝ) / p) * (1 + 256 * ((p : ℝ)⁻¹) ^ 2)) :=
      prod_le_prod (fun p hp => pow_nonneg (h0 p hp) r) hlocal
    _ = (∏ p ∈ Nat.primesLE N, (1 + (r : ℝ) / p)) *
          ∏ p ∈ Nat.primesLE N, (1 + 256 * ((p : ℝ)⁻¹) ^ 2) := prod_mul_distrib
    _ ≤ eulerCorrectionConstant * ∏ p ∈ Nat.primesLE N, (1 + (r : ℝ) / p) := by
      have h := mul_le_mul_of_nonneg_left (correction_product_le (Nat.primesLE N))
        (show 0 ≤ ∏ p ∈ Nat.primesLE N, (1 + (r : ℝ) / p) from
          prod_nonneg fun _ _ => by positivity)
      simpa only [mul_comm] using h

theorem sieveG_log_lower (s : BoundingSieve) (r Δ Y R : ℕ)
    (hr : r ≤ 4) (hΔ : Δ ≠ 0) (hY : 2 ≤ Y) (hR : Y ^ 16 ≤ R)
    (hprimes : ∀ p, p.Prime → p ≤ Y → r < p → ¬ p ∣ Δ → p ∣ s.prodPrimes)
    (hν : ∀ p, p.Prime → p ≤ Y → r < p → ¬ p ∣ Δ → s.nu p = (r : ℝ) / p) :
    (Real.log (Y : ℝ)) ^ r ≤
      (14 * eulerCorrectionConstant) *
        (∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) * sieveG s R := by
  have hq : denominatorPrimeSet r Δ Y ⊆ Nat.primesLE Y := filter_subset _ _
  have hqd (p : ℕ) (hp : p ∈ denominatorPrimeSet r Δ Y) : p ∣ s.prodPrimes := by
    obtain ⟨hpY, hpr, hpΔ⟩ := mem_filter.mp hp
    obtain ⟨hpY, hpp⟩ := Nat.mem_primesLE.mp hpY
    exact hprimes p hpp hpY hpr hpΔ
  have hqν (p : ℕ) (hp : p ∈ denominatorPrimeSet r Δ Y) : s.nu p = (r : ℝ) / p := by
    obtain ⟨hpY, hpr, hpΔ⟩ := mem_filter.mp hp
    obtain ⟨hpY, hpp⟩ := Nat.mem_primesLE.mp hpY
    exact hν p hpp hpY hpr hpΔ
  have hgood := good_euler_le_twice_sieveG s (denominatorPrimeSet r Δ Y) r Y R
    hq hr hY hR hqd hqν
  have hlog : Real.log (Y : ℝ) ≤ (harmonic Y : ℝ) := by
    calc
      Real.log (Y : ℝ) ≤ Real.log ((Y + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ Y)
      _ ≤ _ := log_add_one_le_harmonic Y
  have hp0 : 0 ≤ ∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ)) := prod_nonneg fun _ _ => by positivity
  calc
    (Real.log (Y : ℝ)) ^ r ≤ (harmonic Y : ℝ) ^ r :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg Y) hlog r
    _ ≤ eulerCorrectionConstant * ∏ p ∈ Nat.primesLE Y, (1 + (r : ℝ) / p) :=
      full_euler_product_lower r Y hr
    _ ≤ eulerCorrectionConstant *
        (7 * (∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) *
          ∏ p ∈ denominatorPrimeSet r Δ Y, (1 + (r : ℝ) / p)) :=
      mul_le_mul_of_nonneg_left (remove_bad_primes_bound r Δ Y hr hΔ) eulerCorrectionConstant_pos.le
    _ ≤ eulerCorrectionConstant *
        (7 * (∏ p ∈ Δ.primeFactors, (1 + 4 / (p : ℝ))) * (2 * sieveG s R)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgood (by positivity)) eulerCorrectionConstant_pos.le
    _ = _ := by ring

end S585
end

end S585Part_SieveDenominator

/- TupleBound -/

section S585Part_TupleBound

noncomputable section
open Finset Nat
open scoped BigOperators
namespace S585

def tupleCutoffY (X : ℕ) : ℕ := ⌈(X : ℝ) ^ (1 / 192 : ℝ)⌉₊
def tupleCutoffR (X : ℕ) : ℕ := tupleCutoffY X ^ 16

lemma tupleCutoffY_two_le (X : ℕ) (hX : 2 ≤ X) : 2 ≤ tupleCutoffY X := by
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have h : (1 : ℝ) < (X : ℝ) ^ (1 / 192 : ℝ) := Real.one_lt_rpow hx (by norm_num)
  have hc : 1 < tupleCutoffY X := Nat.lt_ceil.mpr (by simpa using h)
  omega

lemma tupleCutoffY_le (X : ℕ) (hX : 1 ≤ X) :
    (tupleCutoffY X : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 192 : ℝ) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hy := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 192)
  exact Nat.ceil_le_two_mul (by linarith)

lemma tupleCutoffY_log (X : ℕ) (hX : 1 ≤ X) :
    Real.log X ≤ 192 * Real.log (tupleCutoffY X : ℝ) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hh := Real.log_le_log (Real.rpow_pos_of_pos hx (1 / 192 : ℝ))
    (Nat.le_ceil ((X : ℝ) ^ (1 / 192 : ℝ)))
  rw [Real.log_rpow hx] at hh
  change (1 / 192 : ℝ) * Real.log X ≤ Real.log (tupleCutoffY X : ℝ) at hh
  linarith

lemma tupleCutoffR_one_le (X : ℕ) (hX : 2 ≤ X) : 1 ≤ tupleCutoffR X :=
  one_le_pow₀ (by have := tupleCutoffY_two_le X hX; omega)

lemma tupleCutoff_error (X : ℕ) (hX : 2 ≤ X) :
    (tupleCutoffR X : ℝ) ^ 6 + tupleCutoffR X ≤ (2 : ℝ) ^ 97 * (X : ℝ) ^ (1 / 2 : ℝ) := by
  have hx : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hR : (1 : ℝ) ≤ tupleCutoffR X := by exact_mod_cast tupleCutoffR_one_le X hX
  have hRle : (tupleCutoffR X : ℝ) ≤ (tupleCutoffR X : ℝ) ^ 6 := le_self_pow₀ hR (by norm_num)
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (tupleCutoffY X))
    (tupleCutoffY_le X (by omega)) 96
  have hpow' : ((X : ℝ) ^ (1 / 192 : ℝ)) ^ 96 = (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have hRpow : (tupleCutoffR X : ℝ) ^ 6 = (tupleCutoffY X : ℝ) ^ 96 := by
    simp only [tupleCutoffR, Nat.cast_pow, ← pow_mul]
  calc
    _ ≤ 2 * (tupleCutoffR X : ℝ) ^ 6 := by linarith
    _ = 2 * (tupleCutoffY X : ℝ) ^ 96 := by rw [hRpow]
    _ ≤ 2 * (2 * (X : ℝ) ^ (1 / 192 : ℝ)) ^ 96 := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = _ := by rw [mul_pow, hpow']; ring

lemma tuple_denominator_lower (H : Finset ℕ) (hH : H.Nonempty) (X Y R : ℕ)
    (hr : H.card ≤ 4) (hY : 2 ≤ Y) (hR : Y ^ 16 ≤ R) :
    (Real.log (Y : ℝ)) ^ H.card ≤
      (14 * eulerCorrectionConstant) * primePenalty (tupleDiscriminant H) *
        sieveG (tupleSieve H hH X R) R := by
  have hYR : Y ≤ R := (le_self_pow₀ (show 1 ≤ Y by omega) (by norm_num : (16 : ℕ) ≠ 0)).trans hR
  have h := sieveG_log_lower (tupleSieve H hH X R) H.card (tupleDiscriminant H) Y R
    hr (tupleDiscriminant_ne_zero H) hY hR
    (fun p hp hpY hpr hpD => by
      change p ∣ tuplePrimes H R
      exact (prime_dvd_tuplePrimes hp).mpr (mem_tuplePrimeSet.mpr ⟨hp, hpY.trans hYR, hpr, hpD⟩))
    (fun p hp _ _ _ => by
      change tupleNu H.card p = _
      exact tupleNu_prime H.card hp)
  simpa only [primePenalty] using h

def tupleBoundMainConstant : ℝ := 28 * eulerCorrectionConstant * (192 : ℝ) ^ 4

def tupleBoundConstant : ℝ := tupleBoundMainConstant + (2 : ℝ) ^ 97

lemma tupleBoundMainConstant_pos : 0 < tupleBoundMainConstant := by
  have := eulerCorrectionConstant_pos
  unfold tupleBoundMainConstant
  positivity

lemma tupleBoundConstant_pos : 0 < tupleBoundConstant := by
  have := tupleBoundMainConstant_pos
  unfold tupleBoundConstant
  positivity

lemma tuple_sieve_main_bound (H : Finset ℕ) (hH : H.Nonempty) (X : ℕ)
    (hX : 2 ≤ X) (hr : H.card ≤ 4) :
    ((X : ℝ) + 1) / sieveG (tupleSieve H hH X (tupleCutoffR X)) (tupleCutoffR X) ≤
      tupleBoundMainConstant * primePenalty (tupleDiscriminant H) * X /
        (Real.log X) ^ H.card := by
  let Y := tupleCutoffY X
  let R := tupleCutoffR X
  let G := sieveG (tupleSieve H hH X R) R
  let P := primePenalty (tupleDiscriminant H)
  have hY := tupleCutoffY_two_le X hX
  have hR := tupleCutoffR_one_le X hX
  have hG : 0 < G := sieveG_pos _ hR
  have hP : 0 ≤ P := primePenalty_nonneg _
  have he := eulerCorrectionConstant_pos
  have hLX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLY : 0 ≤ Real.log (Y : ℝ) := Real.log_natCast_nonneg Y
  have hden := tuple_denominator_lower H hH X Y R hr hY (le_refl _)
  change (Real.log (Y : ℝ)) ^ H.card ≤ (14 * eulerCorrectionConstant) * P * G at hden
  have hlogpow : (Real.log (X : ℝ)) ^ H.card ≤ (192 : ℝ) ^ 4 * (Real.log (Y : ℝ)) ^ H.card := by
    calc
      _ ≤ (192 * Real.log (Y : ℝ)) ^ H.card :=
        pow_le_pow_left₀ hLX.le (tupleCutoffY_log X (by omega)) H.card
      _ = (192 : ℝ) ^ H.card * (Real.log (Y : ℝ)) ^ H.card := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 192) hr)
        (pow_nonneg hLY _)
  have hLG : (Real.log (X : ℝ)) ^ H.card ≤
      (14 * eulerCorrectionConstant * (192 : ℝ) ^ 4) * P * G := by
    have h := mul_le_mul_of_nonneg_left hden (show 0 ≤ (192 : ℝ) ^ 4 by positivity)
    calc
      _ ≤ (192 : ℝ) ^ 4 * (Real.log (Y : ℝ)) ^ H.card := hlogpow
      _ ≤ (192 : ℝ) ^ 4 * ((14 * eulerCorrectionConstant) * P * G) := h
      _ = _ := by ring
  have hxplus : (X : ℝ) + 1 ≤ 2 * X := by
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    linarith
  change ((X : ℝ) + 1) / G ≤ tupleBoundMainConstant * P * X / (Real.log X) ^ H.card
  apply (div_le_div_iff₀ hG (pow_pos hLX _)).mpr
  calc
    ((X : ℝ) + 1) * (Real.log (X : ℝ)) ^ H.card ≤
        ((X : ℝ) + 1) * ((14 * eulerCorrectionConstant * (192 : ℝ) ^ 4) * P * G) :=
      mul_le_mul_of_nonneg_left hLG (by positivity)
    _ ≤ (2 * X) * ((14 * eulerCorrectionConstant * (192 : ℝ) ^ 4) * P * G) :=
      mul_le_mul_of_nonneg_right hxplus (by positivity)
    _ = (tupleBoundMainConstant * P * X) * G := by unfold tupleBoundMainConstant; ring

/-- A uniform upper bound for prime configurations of two, three, or four shifts. -/
theorem tupleCount_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ H : Finset ℕ,
      2 ≤ H.card → H.card ≤ 4 →
      (tupleCount H X : ℝ) ≤
        C * primePenalty (tupleDiscriminant H) * (X : ℝ) / (Real.log X) ^ H.card +
          C * (X : ℝ) ^ (1 / 2 : ℝ) := by
  refine ⟨tupleBoundConstant, tupleBoundConstant_pos, ?_⟩
  intro X hX H hH2 hH4
  have hH : H.Nonempty := card_pos.mp (by omega)
  have hraw := tupleCount_raw_bound H hH X (tupleCutoffR X) (tupleCutoffR_one_le X hX)
  have hmain := tuple_sieve_main_bound H hH X hX hH4
  have herr := tupleCutoff_error X hX
  have hCmain : tupleBoundMainConstant ≤ tupleBoundConstant := by
    unfold tupleBoundConstant
    exact le_add_of_nonneg_right (by positivity)
  have hCerr : (2 : ℝ) ^ 97 ≤ tupleBoundConstant := by
    unfold tupleBoundConstant
    have := tupleBoundMainConstant_pos
    linarith
  have hP := primePenalty_nonneg (tupleDiscriminant H)
  have hmc : tupleBoundMainConstant * primePenalty (tupleDiscriminant H) * (X : ℝ) /
        (Real.log X) ^ H.card ≤
      tupleBoundConstant * primePenalty (tupleDiscriminant H) * (X : ℝ) / (Real.log X) ^ H.card := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg (Real.log_natCast_nonneg X) _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmain hP) (Nat.cast_nonneg X)
  have hec := mul_le_mul_of_nonneg_right hCerr (Real.rpow_nonneg (Nat.cast_nonneg X) (1 / 2 : ℝ))
  linarith

end S585
end

end S585Part_TupleBound

namespace FourShift

open Finset S585 OMA.R_Erdos141_erdos_141_variants_infinite_three_R3

private theorem local_penalty {p : ℕ} (hp : p.Prime) :
    1 + 4 / (p : ℝ) ≤ ((1 - (p : ℝ)⁻¹)⁻¹)^4 := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have hs : 1 + (p : ℝ)⁻¹ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [inv_eq_one_div (1 - _), le_div_iff₀ ht]
    nlinarith [sq_nonneg ((p : ℝ)⁻¹)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 4)
  simpa [div_eq_mul_inv] using one_add_mul_le_pow
    (show (-2 : ℝ) ≤ (p : ℝ)⁻¹ by linarith [show 0 ≤ (p : ℝ)⁻¹ by positivity]) 4

private theorem penalty {S : Finset ℕ} {Δ : ℕ} (hΔ : 0 < Δ)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a < b → b - a ∣ Δ) :
    primePenalty (tupleDiscriminant S) ≤
      (∏ p ∈ (24 * Δ).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)^4 := by
  have hsub : (tupleDiscriminant S).primeFactors ⊆ (24 * Δ).primeFactors := by
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨⟨a,b⟩, hab, hdiv⟩ := (hpp.prime.dvd_finsetProd_iff
      (fun t : ℕ × ℕ => t.2 - t.1)).mp hd
    obtain ⟨hab, hlt⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    exact Nat.mem_primeFactors.mpr ⟨hpp,
      hdiv.trans ((hs a ha b hb hlt).trans (dvd_mul_left _ _)), by positivity⟩
  refine (primePenalty_le_of_primeFactors_subset hsub).trans ?_
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod (fun p _ => by positivity)
    (fun _ hp => local_penalty (Nat.prime_of_mem_primeFactors hp))

private theorem log_error {x : ℝ} (hx : 1 < x) :
    (Real.log x)^4 * x^(1 / 2 : ℝ) ≤ 8^4 * x := by
  have hx0 := zero_lt_one.trans hx
  have h : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
    linarith [Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 8 by norm_num)]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.log_nonneg hx.le) h 4) (by positivity)).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hx0.le, mul_assoc, ← Real.rpow_add hx0]
  norm_num

private theorem count_le (S : Finset ℕ) (X : ℕ) :
    ((Icc 1 X).filter fun p => ∀ a ∈ S, (p+a).Prime).card ≤ tupleCount S X := by
  apply Finset.card_le_card_of_injOn (fun p => p - 1)
  · intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    obtain ⟨h1,hX⟩ := mem_Icc.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (show p - 1 < X + 1 by omega),
      by simpa [Nat.sub_add_cancel h1] using h⟩
  · intro p hp q hq he
    have hp1 := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hq1 := (mem_Icc.mp (mem_filter.mp hq).1).1
    dsimp only at he
    omega

end FourShift

open FourShift S585 OMA.R_Erdos141_erdos_141_variants_infinite_three_R3

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_infinite_three_R3.H2 := by
  obtain ⟨C, hC, bound⟩ := tupleCount_uniform_bound
  refine ⟨C * (1 + 8^4), by positivity, 2, ?_⟩
  intro X hX S hS Δ hΔ hd
  let R := ∏ p ∈ (24 * Δ).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹
  have hR : primePenalty (tupleDiscriminant S) ≤ R^4 := penalty hΔ hd
  have hr := (one_le_primePenalty _).trans hR
  have hx : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hl := pow_pos (Real.log_pos hx) 4
  have h := bound X hX S (by omega) hS.le
  rw [hS] at h
  have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hC.le)
    (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
  have herr := (log_error hx).trans
    (le_mul_of_one_le_right (by positivity) hr)
  refine (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (count_le S X)).trans h) hl.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hl.ne']
  calc
    _ ≤ C * R^4 * X + C * (8^4 * X * R^4) := by
      rw [mul_left_comm (Real.log X ^ 4) C]
      exact add_le_add hmain (mul_le_mul_of_nonneg_left herr hC.le)
    _ = _ := by dsimp only [R]; ring

