import OMAReductions.R_mo_507228_R2_H1_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Step mo-507228.R2.H1.R2.H2: hypothesis H2 of reduction mo-507228.R2.H1.R2
-- Credit: @para1lel

namespace MO507228H2

open Finset OMA.S_mo_507228

/-- Exact minimum threshold for sumWithLcm k n. -/
private def Nval (k : ℕ) : ℕ :=
  k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)

/-- Representation with r = 1, i.e. k positive integers summing to n with lcm equal to k!. -/
private def sumWithLcmR1 (k n : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧ Finset.univ.lcm x = k.factorial

private lemma sumWithLcmR1_to_sumWithLcm {k n : ℕ} (h : sumWithLcmR1 k n) : sumWithLcm k n := by
  obtain ⟨x, hx, hsum, hlcm⟩ := h
  refine ⟨1, by decide, x, hx, hsum, ?_⟩
  rw [hlcm, Fin.prod_univ_eq_prod_range (fun i => 1 + i), ← Nat.ascFactorial_eq_prod_range,
    Nat.one_ascFactorial]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma sum_cost_le_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : (∑ i ∈ s, (f i - 1)) + 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hpos := hf a (mem_insert_self _ _)
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hu]
    simp only [Nat.succ_sub_one]
    rw [Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left u (show 1 ≤ ∏ i ∈ s, f i by omega)
    simp only [Nat.mul_one] at hmul
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma single_cost (s : Finset ℕ) (x : ℕ)
    (hx : 0 < x) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (p ^ x.factorization p - 1)) + 1 ≤ x := by
  classical
  apply (sum_cost_le_product s _ (fun p h => pow_pos (hp p h).pos _)).trans
  let t := s ∪ x.primeFactors
  have sub : x.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ x.factorization p = x := by
    calc
      _ = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Nat.le_of_dvd hx
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ x.factorization p) subset_union_left).trans hprod.dvd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma prime_cost_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i, 0 < x i) (p : ℕ) :
    p ^ (s.lcm x).factorization p - 1 ≤ ∑ i ∈ s, (p ^ (x i).factorization p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, lcm_insert]
    change p ^ ((x i).lcm (s.lcm x)).factorization p - 1 ≤ _
    rw [Nat.factorization_lcm (hx i).ne' (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hx j).ne'))]
    simp only [Finsupp.sup_apply]
    rcases le_total ((x i).factorization p) ((s.lcm x).factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      omega
    · rw [sup_eq_left.mpr h]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma lower_bound {k n : ℕ} (h : sumWithLcm k n) : Nval k ≤ n := by
  classical
  unfold Nval
  obtain ⟨r, hr, x, hx, hsum, heq⟩ := h
  have dvdL : k.factorial ∣ univ.lcm x := by
    rw [heq, Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have hnz : univ.lcm x ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have h1 : (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤
      ∑ i, ∑ p ∈ k.factorial.primeFactors, (p ^ (x i).factorization p - 1) := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
      ((Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mpr dvdL p)
    exact (Nat.sub_le_sub_right hpow 1).trans (prime_cost_lcm univ x hx p)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    single_cost k.factorial.primeFactors (x i) (hx i) (fun _ h => Nat.prime_of_mem_primeFactors h))
  rw [sum_add_distrib, hsum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma primes_fit (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have sub : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pp.one_le, pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa [Nat.card_Icc] using card_le_card sub

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma assembleR1 (k : ℕ) (u : Fin (k - k.factorial.primeFactors.card) → ℕ)
    (hu : ∀ i, u i ∣ k.factorial) :
    sumWithLcmR1 k ((∑ p ∈ k.factorial.primeFactors, p ^ k.factorial.factorization p) + ∑ i, u i) := by
  classical
  let P := k.factorial.primeFactors
  let I := (↥P) ⊕ Fin (k - P.card)
  let f : I → ℕ := Sum.elim (fun p : ↥P => (p : ℕ) ^ k.factorial.factorization p) u
  have cardI : Fintype.card I = k := by
    simp [I, P, Nat.add_sub_of_le (primes_fit k)]
  let e : Fin k ≃ I := Fintype.equivOfCardEq (by simpa using cardI.symm)
  have hf : ∀ i, f i ∣ k.factorial := by
    intro i
    cases i with
    | inl p => exact Nat.ordProj_dvd _ _
    | inr j => exact hu j
  refine ⟨fun i => f (e i), fun i => Nat.pos_of_dvd_of_pos (hf _) k.factorial_pos, ?_, ?_⟩
  · change (∑ i, f (e i)) = _
    rw [e.sum_comp]
    change (∑ i : (↥P ⊕ Fin (k - P.card)), f i) = _
    rw [Fintype.sum_sum_type]
    simp [f, P]
  · apply Nat.dvd_antisymm (Finset.lcm_dvd (fun i _ => hf (e i)))
    have hnz : (univ.lcm (fun i => f (e i))) ≠ 0 := Finset.lcm_ne_zero_iff.mpr
      (fun i _ => (Nat.pos_of_dvd_of_pos (hf (e i)) k.factorial_pos).ne')
    apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mp
    intro p
    by_cases hp : p ∈ P
    · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hnz).mp
      let j : I := Sum.inl ⟨p, hp⟩
      have hd := Finset.dvd_lcm (s := (univ : Finset (Fin k))) (f := fun i => f (e i)) (mem_univ (e.symm j))
      simpa [j, f] using hd
    · have hz : k.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma odd_le_three_pow (m : ℕ) : 2 * m + 1 ≤ 3 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma odd_prime_power_bound {p k : ℕ} (pp : p.Prime) (h : p ≠ 2) :
    p ^ k.factorial.factorization p ≤ 3 ^ (k / 2) := by
  obtain ⟨u, hu⟩ := pp.odd_of_ne_two h
  let e := k.factorial.factorization p
  have hval := Nat.sub_one_mul_factorization_factorial (n := k) pp
  have h₀ : (p - 1) * e ≤ k := by dsimp [e]; omega
  have h₁ : p - 1 = 2 * u := by omega
  rw [h₁, Nat.mul_assoc] at h₀
  calc
    p ^ e ≤ (3 ^ u) ^ e := Nat.pow_le_pow_left (by have := odd_le_three_pow u; omega) _
    _ = 3 ^ (u * e) := (pow_mul _ _ _).symm
    _ ≤ 3 ^ (k / 2) := Nat.pow_le_pow_right (by decide) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma exponential_bound (m : ℕ) (hm : 20 ≤ m) :
    (2 * m + 4) * 3 ^ m ≤ 2 ^ (2 * m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have ht : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
    rw [pow_succ (3 : ℕ), ht, pow_add]
    have hc : (2 * (m + 1) + 4) * 3 ≤ 4 * (2 * m + 4) := by omega
    calc
      _ = ((2 * (m + 1) + 4) * 3) * 3 ^ m := by ring
      _ ≤ (4 * (2 * m + 4)) * 3 ^ m := Nat.mul_le_mul_right _ hc
      _ = 4 * ((2 * m + 4) * 3 ^ m) := by ring
      _ ≤ 4 * 2 ^ (2 * m - 1) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-507228.R1.lean (via LTS Wiki)
private lemma minimum_le_threshold (k : ℕ) (hk : 2 < k) : Nval k ≤ 2 ^ k - 2 := by
  classical
  unfold Nval
  by_cases hsmall : k < 40
  · have table : ∀ j : Fin 40, 2 < j.val →
        j.val + ∑ p ∈ j.val.factorial.primeFactors, (p ^ j.val.factorial.factorization p - 1) ≤ 2 ^ j.val - 2 := by
      decide +kernel
    exact table ⟨k, hsmall⟩ hk
  let m := k / 2
  have hm : 20 ≤ m := by dsimp [m]; omega
  have hkm : 2 * m ≤ k ∧ k ≤ 2 * m + 1 := by dsimp [m]; omega
  have binpos : 0 < ((2 : ℕ).digits k).sum := by
    have hn : k ≠ 0 := by omega
    have hn' : (2 : ℕ).digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)).trans_le
      (List.le_sum_of_mem (List.getLast_mem (l := (2 : ℕ).digits k) (h := hn')))
  have twoExp := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at twoExp
  have twoBound := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show k.factorial.factorization 2 ≤ k - 1 by omega)
  have inP : 2 ∈ k.factorial.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.prime_two.dvd_factorial.mpr (by omega), k.factorial_ne_zero⟩
  let S := k.factorial.primeFactors.erase 2
  have oddSum : (∑ p ∈ S, (p ^ k.factorial.factorization p - 1)) ≤ k * 3 ^ m := by
    calc
      _ ≤ ∑ _p ∈ S, 3 ^ m := by
        apply sum_le_sum
        intro p hp
        have h := odd_prime_power_bound (k := k) (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))
          (ne_of_mem_erase hp)
        dsimp only [m]
        omega
      _ = S.card * 3 ^ m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((show S.card ≤ k.factorial.primeFactors.card from card_erase_le).trans (primes_fit k))
  have full := add_sum_erase k.factorial.primeFactors (fun p => p ^ k.factorial.factorization p - 1) inP
  change _ + (∑ p ∈ S, (p ^ k.factorial.factorization p - 1)) = _ at full
  have hm3 := odd_le_three_pow m
  have h₀ : k + 2 ≤ 2 * 3 ^ m := by omega
  have h₁ := Nat.mul_le_mul_right (3 ^ m) (show k ≤ 2 * m + 2 by omega)
  have h₂ : k + k * 3 ^ m + 2 ≤ (2 * m + 4) * 3 ^ m := by nlinarith only [h₀, h₁]
  have h₃ := (h₂.trans (exponential_bound m hm)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 * m - 1 ≤ k - 1 by omega))
  have endpow : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
  omega

/-- Lower bound on the number of free (non-prime) slots: at least k / 2 for every k. -/
private lemma half_le_free_slots (k : ℕ) : k / 2 ≤ k - k.factorial.primeFactors.card := by
  let nonPrimes : Finset ℕ := (Finset.range (k / 2)).image (fun j => if j = 0 then 1 else 2 * (j + 1))
  have hinj : Set.InjOn (fun j : ℕ => if j = 0 then 1 else 2 * (j + 1)) (Finset.range (k / 2) : Set ℕ) := by
    intro a _ b _ hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · omega
    · simp only [ha, hb, ↓reduceIte] at hab; omega
    · simp only [ha, hb, ↓reduceIte] at hab; omega
    · simp only [ha, hb, ↓reduceIte] at hab; omega
  have hcardNP : nonPrimes.card = k / 2 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsubNP : nonPrimes ⊆ Icc 1 k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hjk : j < k / 2 := Finset.mem_range.mp hj
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte, mem_Icc]; omega
    · simp only [hj0, ↓reduceIte, mem_Icc]; omega
  have hsubP : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pp.one_le, pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  have hdisj : Disjoint k.factorial.primeFactors nonPrimes := by
    rw [Finset.disjoint_left]
    intro p hp hnp
    have pp := Nat.prime_of_mem_primeFactors hp
    rcases Finset.mem_image.mp hnp with ⟨j, _, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte] at pp; exact pp.ne_one rfl
    · simp only [hj0, ↓reduceIte] at pp
      have h2 : 2 ∣ 2 * (j + 1) := dvd_mul_right 2 (j + 1)
      rcases (Nat.dvd_prime pp).mp h2 with h | h <;> omega
  have hunion : k.factorial.primeFactors ∪ nonPrimes ⊆ Icc 1 k := Finset.union_subset hsubP hsubNP
  have hle : k.factorial.primeFactors.card + nonPrimes.card ≤ (Icc 1 k).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  have hIcc : (Icc 1 k).card = k := by simp
  omega

/-- Falling factorial M k r = k * (k - 1) * ... * (k - r + 1). -/
private def fallM (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => (k - r) * fallM k r

/-- Cumulative upper bound covered by r free divisors in the falling-factorial chain. -/
private def fallB (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => fallB k r + fallM k (r + 1)

private lemma fallM_pos (k r : ℕ) (hr : r ≤ k) : 0 < fallM k r := by
  induction r with
  | zero => simp [fallM]
  | succ r ih =>
    simp only [fallM]
    exact Nat.mul_pos (by omega) (ih (by omega))

private lemma factorial_mul_fallM (k r : ℕ) (hr : r ≤ k) :
    (k - r).factorial * fallM k r = k.factorial := by
  induction r with
  | zero => simp [fallM]
  | succ r ih =>
    have hsub : k - r = (k - (r + 1)) + 1 := by omega
    calc
      (k - (r + 1)).factorial * fallM k (r + 1)
        = (k - (r + 1)).factorial * ((k - r) * fallM k r) := rfl
      _ = ((k - r) * (k - (r + 1)).factorial) * fallM k r := by ring
      _ = (k - r).factorial * fallM k r := by
          rw [hsub, Nat.factorial_succ]
      _ = k.factorial := ih (by omega)

private lemma mul_fallM_dvd_factorial (k r j : ℕ) (hr : r ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ k - r) :
    j * fallM k r ∣ k.factorial := by
  rw [← factorial_mul_fallM k r hr]
  exact Nat.mul_dvd_mul_right (Nat.dvd_factorial (by omega) hj2) (fallM k r)

private lemma fallB_ge_self (k r : ℕ) (hr : r ≤ k) : r ≤ fallB k r := by
  induction r with
  | zero => simp [fallB]
  | succ r ih =>
    have hpos := fallM_pos k (r + 1) hr
    have hih := ih (by omega)
    simp only [fallB]
    omega

private lemma fallB_width (k r : ℕ) (hr : r ≤ k) : r + fallM k r ≤ fallB k r + 1 := by
  cases r with
  | zero => simp [fallB, fallM]
  | succ r =>
    have hge := fallB_ge_self k r (by omega)
    simp only [fallB]
    omega

/-- Any integer m in [r, fallB k r] is a sum of r divisors of k!. -/
private lemma falling_chain_cover (k r : ℕ) (hr : r ≤ k) :
    ∀ m, r ≤ m → m ≤ fallB k r → ∃ u : Fin r → ℕ, (∀ i, u i ∣ k.factorial) ∧ (∑ i, u i) = m := by
  induction r with
  | zero =>
    intro m _ hm
    simp only [fallB] at hm
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    simp; omega
  | succ r ih =>
    intro m hm1 hm2
    have hMpos : 0 < fallM k r := fallM_pos k r (by omega)
    have hwidth : r + fallM k r ≤ fallB k r + 1 := fallB_width k r (by omega)
    by_cases hlow : m ≤ fallB k r + 1
    · obtain ⟨u, hu, hsum⟩ := ih (by omega) (m - 1) (by omega) (by omega)
      refine ⟨Fin.cons 1 u, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using hu j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hsum]
        omega
    · have hlt : fallB k r + 1 < m := by omega
      let d := m - (fallB k r + 1)
      have hd_lt : d < (k - r) * fallM k r := by
        simp only [fallB, fallM] at hm2
        dsimp only [d]
        omega
      let q := d / fallM k r + 1
      let rem := d % fallM k r
      have hq_le : q ≤ k - r := by
        have hdiv : d / fallM k r < k - r := (Nat.div_lt_iff_lt_mul hMpos).mpr hd_lt
        dsimp only [q]
        omega
      have hrem_lt : rem < fallM k r := Nat.mod_lt d hMpos
      have hdivmod : (q - 1) * fallM k r + rem = d := by
        have h := Nat.div_add_mod d (fallM k r)
        dsimp only [q, rem]
        rw [Nat.add_sub_cancel, Nat.mul_comm]
        exact h
      let m' := fallB k r + 1 - fallM k r + rem
      have hm'_lo : r ≤ m' := by dsimp only [m']; omega
      have hm'_hi : m' ≤ fallB k r := by dsimp only [m']; omega
      obtain ⟨u, hu, hsum⟩ := ih (by omega) m' hm'_lo hm'_hi
      have hq1 : 1 ≤ q := Nat.le_add_left 1 _
      have hv_dvd : q * fallM k r ∣ k.factorial :=
        mul_fallM_dvd_factorial k r q (by omega) hq1 hq_le
      refine ⟨Fin.cons (q * fallM k r) u, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hv_dvd
        · simpa using hu j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hsum]
        have hqm : q * fallM k r = (q - 1) * fallM k r + fallM k r := by
          conv_lhs => rw [← Nat.sub_add_cancel hq1, Nat.add_mul, Nat.one_mul]
        rw [hqm]
        dsimp only [m', d] at hdivmod ⊢
        omega

/-- Extending r divisors to s >= r divisors by padding with ones. -/
private lemma pad_divisors {k r s m : ℕ} (hrs : r ≤ s) (hm1 : r ≤ m) (hm2 : m ≤ fallB k r)
    (hrk : r ≤ k) :
    ∃ u : Fin s → ℕ, (∀ i, u i ∣ k.factorial) ∧ (∑ i, u i) = (s - r) + m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hrs
  induction t with
  | zero =>
    simpa using falling_chain_cover k r hrk m hm1 hm2
  | succ t ih =>
    obtain ⟨u, hu, hsum⟩ := ih (by omega)
    refine ⟨Fin.cons 1 u, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hu j
    · change (∑ i : Fin ((r + t) + 1), Fin.cons 1 u i) = r + (t + 1) - r + m
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      omega

/-- Bottom range coverage: every n in [Nval k, Nval k - r + fallB k r] has an r = 1 witness. -/
private lemma r1_bottom_range (k r n : ℕ) (hr : r ≤ k - k.factorial.primeFactors.card)
    (hn1 : Nval k ≤ n) (hn2 : n ≤ Nval k - r + fallB k r) : sumWithLcmR1 k n := by
  let P := k.factorial.primeFactors
  let s := k - P.card
  have hcard : P.card + s = k := Nat.add_sub_of_le (primes_fit k)
  have hpow : (∑ p ∈ P, p ^ k.factorial.factorization p) =
      (∑ p ∈ P, (p ^ k.factorial.factorization p - 1)) + P.card := by
    calc
      _ = ∑ p ∈ P, ((p ^ k.factorial.factorization p - 1) + 1) := by
        apply sum_congr rfl
        intro p hp
        have hp' := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (k.factorial.factorization p)
        omega
      _ = _ := by simp [sum_add_distrib]
  have hN_ge : r ≤ Nval k := by
    unfold Nval
    omega
  let m := n - Nval k + r
  have hm1 : r ≤ m := by dsimp only [m]; omega
  have hm2 : m ≤ fallB k r := by dsimp only [m]; omega
  have hrk : r ≤ k := hr.trans (Nat.sub_le k P.card)
  obtain ⟨u, hu, hsum⟩ := pad_divisors (k := k) (r := r) (s := s) (m := m) hr hm1 hm2 hrk
  have hass := assembleR1 k u hu
  change sumWithLcmR1 k ((∑ p ∈ P, p ^ k.factorial.factorization p) + ∑ i, u i) at hass
  rw [hpow, hsum] at hass
  convert hass using 1
  dsimp only [m, s] at *
  unfold Nval at *
  dsimp only [P] at *
  omega

/-- Distributing a constant multiplier across Finset.lcm on a nonempty finset. -/
private lemma finset_lcm_mul_left {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (c : ℕ) (f : ι → ℕ) :
    s.lcm (fun i => c * f i) = c * s.lcm f := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.cons_eq_insert, Finset.lcm_insert, Finset.lcm_insert]
    change Nat.lcm (c * f a) (s.lcm (fun i => c * f i)) = c * Nat.lcm (f a) (s.lcm f)
    rw [ih, Nat.lcm_mul_left]

/-- Top range scaling step: lift an r = 1 witness for k to k + 1 by scaling by k + 1. -/
private lemma r1_scale_step (k : ℕ) (hk : 0 < k)
    (ih : ∀ m, Nval k ≤ m → m < k.factorial → sumWithLcmR1 k m)
    (n : ℕ) (hn1 : (k + 1) * Nval k + 1 ≤ n) (hn2 : n < (k + 1).factorial) :
    sumWithLcmR1 (k + 1) n := by
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  let q := (n - 1) / (k + 1)
  let r := (n - 1) % (k + 1)
  have hqr : (k + 1) * q + r = n - 1 := Nat.div_add_mod (n - 1) (k + 1)
  have hr_lt : r < k + 1 := Nat.mod_lt (n - 1) hk1
  have hq_lo : Nval k ≤ q := by
    have : (k + 1) * Nval k ≤ n - 1 := by omega
    exact (Nat.le_div_iff_mul_le hk1).mpr (by rw [Nat.mul_comm]; exact this)
  have hq_hi : q < k.factorial := by
    have : n - 1 < k.factorial * (k + 1) := by
      rw [Nat.mul_comm, ← Nat.factorial_succ]; omega
    exact (Nat.div_lt_iff_lt_mul hk1).mpr this
  obtain ⟨y, hy_pos, hy_sum, hy_lcm⟩ := ih q hq_lo hq_hi
  let x : Fin (k + 1) → ℕ := Fin.cons (r + 1) (fun i => (k + 1) * y i)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp only [x]; simp only [Fin.cons_zero]; omega
    · dsimp only [x]; simp only [Fin.cons_succ]; exact Nat.mul_pos hk1 (hy_pos j)
  · dsimp only [x]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hy_sum]
    omega
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hlcm_cons : (Finset.univ : Finset (Fin (k + 1))).lcm x =
        Nat.lcm (r + 1) ((Finset.univ : Finset (Fin k)).lcm (fun i => (k + 1) * y i)) := by
      have hdecomp : (Finset.univ : Finset (Fin (k + 1))) =
          insert 0 (Finset.univ.image Fin.succ) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simp
      rw [hdecomp, Finset.lcm_insert, Finset.lcm_image]
      rfl
    rw [hlcm_cons, finset_lcm_mul_left Finset.univ hne (k + 1) y, hy_lcm, ← Nat.factorial_succ]
    exact Nat.lcm_eq_right (Nat.dvd_factorial (by omega) (by omega))

/-- Lower bound on fallM k r when each factor is at least c. -/
private lemma fallM_ge_mul_pow (k r c : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) (hc : c ≤ k - r + 1) :
    k * c ^ (r - 1) ≤ fallM k r := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp [fallM]
    | succ r =>
      have hih := ih (by omega) (by omega) (by omega)
      have hfac : c ≤ k - (r + 1) := by omega
      change k * c ^ (r + 1) ≤ (k - (r + 1)) * fallM k (r + 1)
      calc
        k * c ^ (r + 1) = c * (k * c ^ r) := by ring
        _ ≤ (k - (r + 1)) * fallM k (r + 1) := Nat.mul_le_mul hfac hih

private lemma six_pow_ge_four_pow (m : ℕ) (hm : 5 ≤ m) : 4 ^ m ≤ 6 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [pow_succ (4 : ℕ), hsub, pow_succ (6 : ℕ)]
    omega

/-- Bridge inequality: the bottom chain reaches k * Nval (k - 1) for every k >= 6. -/
private lemma bridge_bound (k : ℕ) (hk : 6 ≤ k) :
    k * Nval (k - 1) ≤ fallB k (k / 2) := by
  have hBM : fallM k (k / 2) ≤ fallB k (k / 2) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k / 2 ≠ 0)
    rw [hm, Nat.succ_eq_add_one, fallB]
    omega
  by_cases h10 : 10 ≤ k
  · have hN : Nval (k - 1) ≤ 2 ^ (k - 1) :=
      (minimum_le_threshold (k - 1) (by omega)).trans (Nat.sub_le _ _)
    have hpow2 : 2 ^ (k - 1) ≤ 4 ^ (k / 2) := by
      have h4 : (4 : ℕ) ^ (k / 2) = 2 ^ (2 * (k / 2)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      rw [h4]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpow6 : 4 ^ (k / 2) ≤ 6 ^ (k / 2 - 1) := six_pow_ge_four_pow (k / 2) (by omega)
    have hM : k * 6 ^ (k / 2 - 1) ≤ fallM k (k / 2) :=
      fallM_ge_mul_pow k (k / 2) 6 (by omega) (by omega) (by omega)
    calc
      k * Nval (k - 1) ≤ k * 2 ^ (k - 1) := Nat.mul_le_mul_left k hN
      _ ≤ k * 4 ^ (k / 2) := Nat.mul_le_mul_left k hpow2
      _ ≤ k * 6 ^ (k / 2 - 1) := Nat.mul_le_mul_left k hpow6
      _ ≤ fallM k (k / 2) := hM
      _ ≤ fallB k (k / 2) := hBM
  · have hsmall : ∀ j : Fin 10, 6 ≤ j.val →
        j.val * Nval (j.val - 1) ≤ fallB j.val (j.val / 2) := by
      decide +kernel
    exact hsmall ⟨k, by omega⟩ hk

/-- Base case k = 5: every n in [18, 119] has an r = 1 witness with lcm = 5! = 120. -/
private lemma r1_five_of_triple (c0 c1 c2 a b : ℕ)
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (ha : 0 < a) (hb : 0 < b)
    (hlcm : Nat.lcm c0 (Nat.lcm c1 c2) = 120)
    (had : a ∣ 120) (hbd : b ∣ 120) :
    sumWithLcmR1 5 (c0 + c1 + c2 + a + b) := by
  let x : Fin 5 → ℕ := ![c0, c1, c2, a, b]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simpa [x]
  · simp [x, Fin.sum_univ_five]
  · have h120 : (5 : ℕ).factorial = 120 := by decide
    rw [h120]
    have hval : (Finset.univ : Finset (Fin 5)).lcm x =
        Nat.lcm c0 (Nat.lcm c1 (Nat.lcm c2 (Nat.lcm a b))) := by
      have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
      rw [hu]
      simp [x]
      rfl
    rw [hval]
    have hab : Nat.lcm a b ∣ 120 := Nat.lcm_dvd had hbd
    rw [← Nat.lcm_assoc, ← Nat.lcm_assoc, Nat.lcm_assoc c0 c1 c2, hlcm]
    exact Nat.lcm_eq_left hab

private lemma free2_120 (m : ℕ) (hm1 : 2 ≤ m) (hm2 : m ≤ 36) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∣ 120 ∧ b ∣ 120 ∧ a + b = m := by
  let L1 : List ℕ := [1, 2, 3, 4, 5, 6]
  let L2 : List ℕ := [1, 6, 12, 15, 20, 24, 30]
  have hcov : ∀ j : Fin 37, 2 ≤ j.val →
      ∃ a ∈ L1, ∃ b ∈ L2, a + b = j.val := by
    decide
  have hL1 : ∀ a ∈ L1, 0 < a ∧ a ∣ 120 := by decide
  have hL2 : ∀ b ∈ L2, 0 < b ∧ b ∣ 120 := by decide
  obtain ⟨a, ha1, b, hb2, hab⟩ := hcov ⟨m, by omega⟩ hm1
  exact ⟨a, b, (hL1 a ha1).1, (hL2 b hb2).1, (hL1 a ha1).2, (hL2 b hb2).2, hab⟩

private lemma Nval_five : Nval 5 = 18 := by decide +kernel

private lemma r1_five (n : ℕ) (hn1 : Nval 5 ≤ n) (hn2 : n < (5 : ℕ).factorial) :
    sumWithLcmR1 5 n := by
  rw [Nval_five] at hn1
  have h120 : (5 : ℕ).factorial = 120 := by decide
  rw [h120] at hn2
  by_cases h1 : n ≤ 52
  · obtain ⟨a, b, ha, hb, had, hbd, hab⟩ := free2_120 (n - 16) (by omega) (by omega)
    have h := r1_five_of_triple 3 5 8 a b (by decide) (by decide) (by decide) ha hb
      (by decide) had hbd
    convert h using 1; omega
  · by_cases h2 : n ≤ 87
    · obtain ⟨a, b, ha, hb, had, hbd, hab⟩ := free2_120 (n - 51) (by omega) (by omega)
      have h := r1_five_of_triple 12 15 24 a b (by decide) (by decide) (by decide) ha hb
        (by decide) had hbd
      convert h using 1; omega
    · obtain ⟨a, b, ha, hb, had, hbd, hab⟩ := free2_120 (n - 86) (by omega) (by omega)
      have h := r1_five_of_triple 6 40 40 a b (by decide) (by decide) (by decide) ha hb
        (by decide) had hbd
      convert h using 1; omega

/-- Full initial-interval coverage for all k >= 5: every n in [Nval k, k!) has an r = 1 witness. -/
private lemma r1_all (k : ℕ) (hk : 5 ≤ k) :
    ∀ n, Nval k ≤ n → n < k.factorial → sumWithLcmR1 k n := by
  induction k, hk using Nat.le_induction with
  | base => exact r1_five
  | succ k hk ih =>
    intro n hn1 hn2
    by_cases hbot : n ≤ (k + 1) * Nval k
    · have hbridge : (k + 1) * Nval k ≤ fallB (k + 1) ((k + 1) / 2) := by
        simpa using bridge_bound (k + 1) (by omega)
      have hNge : (k + 1) / 2 ≤ Nval (k + 1) := by
        unfold Nval; omega
      exact r1_bottom_range (k + 1) ((k + 1) / 2) n (half_le_free_slots (k + 1)) hn1 (by omega)
    · exact r1_scale_step k (by omega) ih n (by omega) hn2

end MO507228H2

theorem OMA.solution : OMA.R_mo_507228_R2_H1_R2.H2 := by
  intro k hk
  refine ⟨MO507228H2.Nval k, ?_, MO507228H2.minimum_le_threshold k (by omega), ?_⟩
  · unfold MO507228H2.Nval; omega
  · intro n hn
    exact ⟨fun h => MO507228H2.lower_bound h,
      fun h => MO507228H2.sumWithLcmR1_to_sumWithLcm (MO507228H2.r1_all k (by omega) n h hn)⟩
