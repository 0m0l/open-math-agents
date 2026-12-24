import OMAReductions.R_mo_507228_R2_H1_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
Proof of mo-507228.R2.H1.R2.H1:
For every k with 3 <= k <= 9, there exists N with 0 < N <= 2^k - 2 such that
sumWithLcm k n <-> N <= n.
Exact thresholds: N(3)=6, N(4)=13, N(5)=18, N(6)=33, N(7)=40, N(8)=153, N(9)=226.

Proof outline:
- Section A: Universal factorial prime-power lower bound gives sumWithLcm k n -> N(k) <= n.
- Section B: r = 1 factorial divisor-sum interval doubling covers [N(k), k * S) for k = 6..9
  (with 11 explicit witnesses in [329, 383] for k = 6).
- Section C: Universal primewise local lifting (period 120, universal p = 7 slots for k = 8, 9).
- Section D: Carry-free Kronecker polynomial certificates with mirror symmetry.
- Section E: Finite witness tables and lift_local ray covers for k = 3, 4, 5.
- Sections F-L: Concrete cases k = 3, 4, 5, 6, 7, 8, 9 and final assembly into OMA.solution.
-/

namespace OMA.P_mo_507228_R2_H1_R2_H1

open Finset OMA.S_mo_507228 OMA.R_mo_507228_R2_H1_R2
open scoped BigOperators

/- ============================================================
   Section A: Universal factorial prime-power lower bound
   ============================================================ -/

private lemma cost_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : (∑ i ∈ s, (f i - 1)) + 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have ha_pos := hf a (mem_insert_self _ _)
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
    rw [hu]
    simp only [Nat.succ_sub_one, Nat.succ_mul]
    have hprod_pos : 1 ≤ ∏ i ∈ s, f i := by omega
    nlinarith

private lemma single_prime_cost (s : Finset ℕ) (x : ℕ)
    (hx : 0 < x) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (p ^ x.factorization p - 1)) + 1 ≤ x := by
  classical
  refine (cost_sum_le_prod s _ (fun p h => pow_pos (hp p h).pos _)).trans ?_
  have hdvd : (∏ p ∈ s, p ^ x.factorization p) ∣ x := by
    let t := s ∪ x.primeFactors
    have hsub : ∏ p ∈ s, p ^ x.factorization p ∣ ∏ p ∈ t, p ^ x.factorization p :=
      Finset.prod_dvd_prod_of_subset s t (fun p => p ^ x.factorization p) subset_union_left
    have hprod : ∏ p ∈ t, p ^ x.factorization p = x := by
      calc ∏ p ∈ t, p ^ x.factorization p
          = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
            symm
            apply Finset.prod_subset subset_union_right
            intro p _ hpout
            have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hpout
            simp [hz]
        _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
    exact hsub.trans (dvd_of_eq hprod)
  exact Nat.le_of_dvd hx hdvd

private lemma lcm_prime_cost {ι : Type*} (s : Finset ι) (x : ι → ℕ)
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
    · rw [sup_eq_right.mpr h]; omega
    · rw [sup_eq_left.mpr h]; omega

private theorem lower_bound_lcm {k n : ℕ} (h : sumWithLcm k n) :
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n := by
  classical
  obtain ⟨r, _, x, hx, hsum, heq⟩ := h
  have hdvd : k.factorial ∣ univ.lcm x := by
    rw [heq, Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have hnz : univ.lcm x ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have h1 : (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤
      ∑ i : Fin k, ∑ p ∈ k.factorial.primeFactors, (p ^ (x i).factorization p - 1) := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
      ((Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mpr hdvd p)
    exact (Nat.sub_le_sub_right hpow 1).trans (lcm_prime_cost univ x hx p)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    single_prime_cost k.factorial.primeFactors (x i) (hx i)
      (fun _ h => Nat.prime_of_mem_primeFactors h))
  rw [sum_add_distrib, hsum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

private theorem exact_threshold_of_above (k N : ℕ)
    (hmin : k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) = N)
    (habove : ∀ n, N ≤ n → sumWithLcm k n) :
    ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n := by
  intro n
  refine ⟨fun h => hmin ▸ lower_bound_lcm h, habove n⟩

/- ============================================================
   Section B: r = 1 factorial interval-doubling lemma
   ============================================================ -/

private lemma foldl_lcm_dvd_of_all_dvd (L : List ℕ) (W acc : ℕ)
    (hacc : acc ∣ W) (hL : ∀ x ∈ L, x ∣ W) : L.foldl Nat.lcm acc ∣ W := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons a t ih =>
    exact ih (Nat.lcm acc a) (Nat.lcm_dvd hacc (hL a List.mem_cons_self))
      (fun x hx => hL x (List.mem_cons_of_mem a hx))

private lemma dvd_foldl_lcm_of_dvd (L : List ℕ) (a acc : ℕ) (h : a ∣ acc) :
    a ∣ L.foldl Nat.lcm acc := by
  induction L generalizing acc with
  | nil => exact h
  | cons b t ih => exact ih (Nat.lcm acc b) (h.trans (Nat.dvd_lcm_left acc b))

private lemma mem_dvd_foldl_lcm (L : List ℕ) (acc x : ℕ) (hx : x ∈ L) :
    x ∣ L.foldl Nat.lcm acc := by
  induction L generalizing acc with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact dvd_foldl_lcm_of_dvd t x (Nat.lcm acc x) (Nat.dvd_lcm_right acc x)
    · exact ih (Nat.lcm acc a) ht

private lemma sumWithLcm_of_r1_lists (k : ℕ) (base free : List ℕ)
    (hlen : (base ++ free).length = k)
    (hpos_b : ∀ x ∈ base, 0 < x)
    (hpos_f : ∀ x ∈ free, 0 < x)
    (hdvd_f : ∀ x ∈ free, x ∣ k.factorial)
    (hlcm_b : base.foldl Nat.lcm 1 = k.factorial) :
    sumWithLcm k (base.sum + free.sum) := by
  let L := base ++ free
  let x : Fin k → ℕ := fun i => L[i.val]'(by dsimp only [L]; omega)
  have hx_mem : ∀ i : Fin k, x i ∈ L := fun i => List.getElem_mem _
  have hpos : ∀ i : Fin k, 0 < x i := by
    intro i
    rcases List.mem_append.mp (hx_mem i) with hb | hf
    · exact hpos_b _ hb
    · exact hpos_f _ hf
  have hsum : ∑ i : Fin k, x i = base.sum + free.sum := by
    have hs : ∑ i : Fin k, x i = L.sum := by
      have h1 : (List.ofFn x).sum = ∑ i : Fin k, x i := List.sum_ofFn
      rw [← h1]
      congr 1
      apply List.ext_getElem (by simp [L, hlen])
      intro j hj1 hj2
      simp [x]
    rw [hs, List.sum_append]
  have hdvd_b : ∀ y ∈ base, y ∣ k.factorial := by
    intro y hy
    rw [← hlcm_b]
    exact mem_dvd_foldl_lcm base 1 y hy
  have hprod : ∏ i : Fin k, (1 + i.val) = k.factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun i => 1 + i), ← Nat.ascFactorial_eq_prod_range,
      Nat.one_ascFactorial]
  have hlcm : univ.lcm x = ∏ i : Fin k, (1 + i.val) := by
    rw [hprod]
    apply Nat.dvd_antisymm
    · apply Finset.lcm_dvd
      intro i _
      rcases List.mem_append.mp (hx_mem i) with hb | hf
      · exact hdvd_b _ hb
      · exact hdvd_f _ hf
    · rw [← hlcm_b]
      apply foldl_lcm_dvd_of_all_dvd base (univ.lcm x) 1 (one_dvd _)
      intro y hy
      have hyL : y ∈ L := List.mem_append_left free hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyL
      have hjk : j < k := by dsimp only [L] at hj; omega
      exact Finset.dvd_lcm (f := x) (Finset.mem_univ ⟨j, hjk⟩)
  exact ⟨1, by decide, x, hpos, hsum, hlcm⟩

private def chainGapOk (F span : ℕ) : List ℕ → Bool
  | [] => false
  | [d] => decide (0 < d ∧ d ∣ F)
  | d0 :: d1 :: rest =>
    decide (0 < d0 ∧ d0 ∣ F ∧ d0 ≤ d1 ∧ d1 - d0 ≤ span) && chainGapOk F span (d1 :: rest)

private def listLastD : List ℕ → ℕ
  | [] => 0
  | [d] => d
  | _ :: t => listLastD t

private def listHeadD : List ℕ → ℕ
  | [] => 0
  | d :: _ => d

private lemma step_r1_interval {F A B : ℕ} {P : ℕ → List ℕ → Prop}
    (hcov : ∀ n, A ≤ n → n ≤ B → ∃ xs, P n xs)
    (L : List ℕ) (hok : chainGapOk F (B - A + 1) L = true) (hAB : A ≤ B) :
    ∀ n, listHeadD L + A ≤ n → n ≤ listLastD L + B →
      ∃ d xs, 0 < d ∧ d ∣ F ∧ P (n - d) xs ∧ d + (n - d) = n := by
  induction L with
  | nil => simp [chainGapOk] at hok
  | cons d0 rest ih =>
    cases rest with
    | nil =>
      simp only [chainGapOk, decide_eq_true_eq] at hok
      simp only [listHeadD, listLastD]
      intro n hlo hhi
      obtain ⟨xs, hxs⟩ := hcov (n - d0) (by omega) (by omega)
      exact ⟨d0, xs, hok.1, hok.2, hxs, by omega⟩
    | cons d1 tail =>
      simp only [chainGapOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hd0_pos, hd0_dvd, hle, hgap⟩, hrest⟩ := hok
      simp only [listHeadD, listLastD] at ih ⊢
      intro n hlo hhi
      by_cases hle0 : n ≤ d0 + B
      · obtain ⟨xs, hxs⟩ := hcov (n - d0) (by omega) (by omega)
        exact ⟨d0, xs, hd0_pos, hd0_dvd, hxs, by omega⟩
      · exact ih hrest n (by omega) hhi

private def DivSumValid (F len n : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length = len ∧ (∀ d ∈ xs, 0 < d ∧ d ∣ F) ∧ xs.sum = n

private lemma divSum_zero : ∀ n, 0 ≤ n → n ≤ 0 → DivSumValid F 0 n := by
  intro n h1 h2
  have hn : n = 0 := by omega
  subst hn
  exact ⟨[], rfl, by simp, rfl⟩

private lemma divSum_step {F len A B : ℕ}
    (hcov : ∀ n, A ≤ n → n ≤ B → DivSumValid F len n)
    (L : List ℕ) (hok : chainGapOk F (B - A + 1) L = true) (hAB : A ≤ B) :
    ∀ n, listHeadD L + A ≤ n → n ≤ listLastD L + B → DivSumValid F (len + 1) n := by
  have h1 := step_r1_interval (F := F) (A := A) (B := B)
    (P := fun u xs => xs.length = len ∧ (∀ d ∈ xs, 0 < d ∧ d ∣ F) ∧ xs.sum = u)
    hcov L hok hAB
  intro n hlo hhi
  obtain ⟨d, xs, hd_pos, hd_dvd, ⟨hlen, hall, hsum⟩, hadd⟩ := h1 n hlo hhi
  refine ⟨d :: xs, by simp [hlen], ?_, by simp [hsum, hadd]⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hxt
  · exact ⟨hd_pos, hd_dvd⟩
  · exact hall x hxt

/- ============================================================
   Section D: Universal primewise lifting theorem for k = 6..9
   ============================================================ -/

private def slotCap (k i : ℕ) : ℕ := i.factorial * (k - 1 - i).factorial

private lemma slotCap_pos (k i : ℕ) : 0 < slotCap k i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

private lemma slotCap_symm {k : ℕ} (i : Fin k) :
    slotCap k (k - 1 - i.val) = slotCap k i.val := by
  dsimp only [slotCap]
  have hi : i.val ≤ k - 1 := by omega
  rw [show k - 1 - (k - 1 - i.val) = i.val by omega, Nat.mul_comm]

private lemma slotCap_dvd_W {k t : ℕ} (i : Fin k) :
    slotCap k i.val ∣ ∏ j ∈ univ.erase i, (t + j.val) := by
  classical
  let s1 : Finset (Fin k) := univ.filter (fun j : Fin k => j.val < i.val)
  let s2 : Finset (Fin k) := univ.filter (fun j : Fin k => i.val < j.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase i := by
    ext j
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq
      rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h
      have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      omega
  rw [← hunion, Finset.prod_union hdisj]
  apply mul_dvd_mul
  · have hprod1 : ∏ j ∈ s1, (t + j.val) = t.ascFactorial i.val := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : m < k then ⟨m, h⟩ else i)
      · intro m hm
        have hmi : m < i.val := Finset.mem_range.mp hm
        have hmk : m < k := hmi.trans i.isLt
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]
        exact hmi
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k := (Finset.mem_range.mp hm1).trans i.isLt
        have h2 : m2 < k := (Finset.mem_range.mp hm2).trans i.isLt
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        exact heq
      · intro j hj
        have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val, Finset.mem_range.mpr hji, ?_⟩
        simp [j.isLt]
      · intro m hm
        have hmk : m < k := (Finset.mem_range.mp hm).trans i.isLt
        simp [hmk]
    rw [hprod1]
    exact t.factorial_dvd_ascFactorial i.val
  · have hprod2 : ∏ j ∈ s2, (t + j.val) = (t + i.val + 1).ascFactorial (k - 1 - i.val) := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : i.val + 1 + m < k then ⟨i.val + 1 + m, h⟩ else i)
      · intro m hm
        have hmr : m < k - 1 - i.val := Finset.mem_range.mp hm
        have hmk : i.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]
        omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : i.val + 1 + m1 < k := by have := Finset.mem_range.mp hm1; omega
        have h2 : i.val + 1 + m2 < k := by have := Finset.mem_range.mp hm2; omega
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        omega
      · intro j hj
        have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : i.val + 1 + (j.val - i.val - 1) < k := by omega
        simp only [dif_pos hmk]
        ext; dsimp only; omega
      · intro m hm
        have hmk : i.val + 1 + m < k := by have := Finset.mem_range.mp hm; omega
        simp only [dif_pos hmk]
        omega
    rw [hprod2]
    exact (t + i.val + 1).factorial_dvd_ascFactorial (k - 1 - i.val)

private lemma factorization_le_of_sub_dvd {p a b d : ℕ} (hp : p.Prime)
    (hd : d ≠ 0) (hle : a.factorization p ≤ b.factorization p)
    (hsub : a + d = b ∨ b + d = a) : a.factorization p ≤ d.factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization hd]
  have hpa : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hpb : p ^ a.factorization p ∣ b :=
    (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd b p)
  rcases hsub with h | h
  · exact (Nat.dvd_add_right hpa).mp (h ▸ hpb)
  · exact (Nat.dvd_add_right hpb).mp (h ▸ hpa)

private lemma factorization_W_le_slotCap {k t p : ℕ} (hp : p.Prime) (ht : 0 < t)
    (j : Fin k) (hmax : ∀ i : Fin k, (t + i.val).factorization p ≤ (t + j.val).factorization p) :
    (∏ i ∈ univ.erase j, (t + i.val)).factorization p ≤ (slotCap k j.val).factorization p := by
  classical
  have hnz : ∀ i ∈ univ.erase j, t + i.val ≠ 0 := fun i _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  dsimp only [slotCap]
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply]
  let s1 : Finset (Fin k) := univ.filter (fun i : Fin k => i.val < j.val)
  let s2 : Finset (Fin k) := univ.filter (fun i : Fin k => j.val < i.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase j := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq; rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h; have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv); omega
  rw [← hunion, Finset.sum_union hdisj]
  apply Nat.add_le_add
  · have hfac1 : j.val.factorial = ∏ i ∈ s1, (j.val - i.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val - 1 - m < k then ⟨j.val - 1 - m, h⟩ else j)
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < j.val := Finset.mem_range.mp hm1
        have h2 : m2 < j.val := Finset.mem_range.mp hm2
        have hk1 : j.val - 1 - m1 < k := by omega
        have hk2 : j.val - 1 - m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
        refine ⟨j.val - 1 - i.val, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val - 1 - (j.val - 1 - i.val) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac1, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inl (by omega))
  · have hfac2 : (k - 1 - j.val).factorial = ∏ i ∈ s2, (i.val - j.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val + 1 + m < k then ⟨j.val + 1 + m, h⟩ else j)
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k - 1 - j.val := Finset.mem_range.mp hm1
        have h2 : m2 < k - 1 - j.val := Finset.mem_range.mp hm2
        have hk1 : j.val + 1 + m1 < k := by omega
        have hk2 : j.val + 1 + m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
        refine ⟨i.val - j.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val + 1 + (i.val - j.val - 1) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac2, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inr (by omega))

private def ordPowAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n % p == 0 then ordPowAux p fuel (n / p) (acc * p) else acc

private def ordPow (p n : ℕ) : ℕ := ordPowAux p 16 n 1

private lemma ordPowAux_eq {p : ℕ} (hp : p.Prime) :
    ∀ fuel n acc, 0 < n → n.factorization p ≤ fuel →
      ordPowAux p fuel n acc = acc * p ^ n.factorization p
  | 0, n, acc, _, hle => by
    have h0 : n.factorization p = 0 := by omega
    simp [ordPowAux, h0]
  | fuel + 1, n, acc, hn, hle => by
    unfold ordPowAux
    by_cases hd : n % p = 0
    · simp only [beq_iff_eq, hd, ↓reduceIte]
      have hpd : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have hq_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
      have hmul : n / p * p = n := Nat.div_mul_cancel hpd
      have hfac : n.factorization p = (n / p).factorization p + 1 := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul hq_pos.ne' hp.ne_zero, Finsupp.add_apply, hp.factorization_self]
      rw [ordPowAux_eq hp fuel (n / p) (acc * p) hq_pos (by omega), hfac, pow_succ]
      ring
    · simp only [beq_iff_eq, hd, ↓reduceIte]
      have hnd : ¬ p ∣ n := fun h => hd (Nat.mod_eq_zero_of_dvd h)
      have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
      simp [h0]

private lemma ordPow_eq {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hsmall : n < 2 ^ 16) :
    ordPow p n = p ^ n.factorization p := by
  have hle : n.factorization p ≤ 16 := by
    by_contra hgt
    have h17 : 17 ≤ n.factorization p := by omega
    have hpow : 2 ^ 16 < p ^ n.factorization p := by
      calc 2 ^ 16 < 2 ^ 17 := by decide
        _ ≤ p ^ 17 := Nat.pow_le_pow_left hp.two_le 17
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp.pos h17
    have hdv : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    omega
  simpa [ordPow] using ordPowAux_eq hp 16 n 1 hn hle

private def maxPow2 (k r : ℕ) : ℕ :=
  if (List.range k).any (fun j => (r + j) % 8 == 0) then 8
  else if (List.range k).any (fun j => (r + j) % 4 == 0) then 4
  else if (List.range k).any (fun j => (r + j) % 2 == 0) then 2
  else 1

private def cleanReq (k r i : ℕ) : ℕ :=
  let D := slotCap k i
  let f7 := if 8 ≤ k then ordPow 7 D else 1
  let f5 := if (r + i) % 5 == 0 then ordPow 5 D else 1
  let f3 := if (r + i) % 3 == 0 then ordPow 3 D else 1
  let f2 := if (r + i) % (maxPow2 k r) == 0 then ordPow 2 D else 1
  f7 * f5 * f3 * f2

private lemma slotCap_lt_2_16 {k : ℕ} (hk : k ≤ 9) (i : Fin k) : slotCap k i.val < 2 ^ 16 := by
  have hi : i.val ≤ 8 := by omega
  have hj : k - 1 - i.val ≤ 8 := by omega
  have hle : i.val.factorial * (k - 1 - i.val).factorial ≤ (k - 1).factorial := by
    have hbin : i.val.factorial * (k - 1 - i.val).factorial * (k - 1).choose i.val = (k - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show i.val ≤ k - 1 by omega)
      linarith
    have hpos : 0 < (k - 1).choose i.val := Nat.choose_pos (by omega)
    nlinarith
  have hf8 : (k - 1).factorial ≤ Nat.factorial 8 := Nat.factorial_le (by omega)
  have hf8val : Nat.factorial 8 < 2 ^ 16 := by decide
  dsimp only [slotCap]; omega

private lemma maxPow2_spec (k r : ℕ) :
    (maxPow2 k r = 8 ∧ ∃ j < k, (r + j) % 8 = 0) ∨
    (maxPow2 k r = 4 ∧ ∃ j < k, (r + j) % 4 = 0) ∨
    (maxPow2 k r = 2 ∧ ∃ j < k, (r + j) % 2 = 0) ∨
    (maxPow2 k r = 1) := by
  unfold maxPow2
  split_ifs with h8 h4 h2
  · left
    obtain ⟨j, hj, hmod⟩ := List.any_eq_true.mp h8
    exact ⟨rfl, j, List.mem_range.mp hj, eq_of_beq hmod⟩
  · right; left
    obtain ⟨j, hj, hmod⟩ := List.any_eq_true.mp h4
    exact ⟨rfl, j, List.mem_range.mp hj, eq_of_beq hmod⟩
  · right; right; left
    obtain ⟨j, hj, hmod⟩ := List.any_eq_true.mp h2
    exact ⟨rfl, j, List.mem_range.mp hj, eq_of_beq hmod⟩
  · right; right; right; rfl

private theorem lcm_of_cleanReq {k t : ℕ} (hk6 : 6 ≤ k) (hk9 : k ≤ 9) (ht : 0 < t)
    (a : Fin k → ℕ)
    (ha_cap : ∀ i : Fin k, a i ∣ slotCap k i.val)
    (ha_req : ∀ i : Fin k, cleanReq k (t % 120) i.val ∣ a i) :
    univ.lcm (fun i : Fin k => a i * (t + i.val)) = ∏ j : Fin k, (t + j.val) := by
  have divide (i : Fin k) (w : ℕ) :
      w * (t + i.val) ∣ ∏ j : Fin k, (t + j.val) ↔
        w ∣ ∏ j ∈ univ.erase i, (t + j.val) := by
    rw [← prod_erase_mul _ (fun j : Fin k => t + j.val) (mem_univ i)]
    exact Nat.mul_dvd_mul_iff_right (Nat.add_pos_left ht _)
  have hdv (i : Fin k) : a i * (t + i.val) ∣ ∏ j : Fin k, (t + j.val) :=
    (divide i _).mpr ((ha_cap i).trans (slotCap_dvd_W i))
  have hpos : 0 < ∏ j : Fin k, (t + j.val) := prod_pos (fun _ _ => Nat.add_pos_left ht _)
  refine (lcm_full_iff (by omega) hpos _ hdv).mpr ?_
  intro p hp bad
  have hbad (i : Fin k) : p * a i ∣ ∏ j ∈ univ.erase i, (t + j.val) :=
    (divide i _).mp (by rw [mul_assoc]; exact bad i)
  have hpk : p ≤ k - 1 := prime_short hp (by omega) fun i => (dvd_mul_right _ _).trans (hbad i)
  have hne_univ : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image univ (fun i : Fin k => (t + i.val).factorization p) hne_univ
  have hmax : ∀ i : Fin k, (t + i.val).factorization p ≤ (t + j.val).factorization p :=
    fun i => hjmax i (mem_univ i)
  have hW_le := factorization_W_le_slotCap hp ht j hmax
  have hreq_dvd : p ^ (slotCap k j.val).factorization p ∣ cleanReq k (t % 120) j.val := by
    have hord := ordPow_eq hp (slotCap_pos k j.val) (slotCap_lt_2_16 hk9 j)
    have hpk8 : p ≤ 8 := by omega
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      interval_cases p <;> first | exact absurd hp (by decide) | simp
    rcases hp_cases with rfl | rfl | rfl | rfl
    · -- p = 2
      have hm2 : (t % 120 + j.val) % maxPow2 k (t % 120) = 0 := by
        rcases maxPow2_spec k (t % 120) with ⟨heq, j0, hj0, hmod⟩ | ⟨heq, j0, hj0, hmod⟩ | ⟨heq, j0, hj0, hmod⟩ | heq
        · rw [heq]
          have hd0 : 2 ^ 3 ∣ t + j0 := by
            have h1 : (t + j0) % 8 = 0 := by omega
            exact Nat.dvd_of_mod_eq_zero h1
          have hfac0 : 3 ≤ (t + j0).factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd0
          have hfacj : 3 ≤ (t + j.val).factorization 2 := hfac0.trans (hmax ⟨j0, hj0⟩)
          have hdj : 8 ∣ t + j.val := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hfacj
          omega
        · rw [heq]
          have hd0 : 2 ^ 2 ∣ t + j0 := Nat.dvd_of_mod_eq_zero (by omega)
          have hfac0 : 2 ≤ (t + j0).factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd0
          have hfacj : 2 ≤ (t + j.val).factorization 2 := hfac0.trans (hmax ⟨j0, hj0⟩)
          have hdj : 4 ∣ t + j.val := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hfacj
          omega
        · rw [heq]
          have hd0 : 2 ^ 1 ∣ t + j0 := Nat.dvd_of_mod_eq_zero (by omega)
          have hfac0 : 1 ≤ (t + j0).factorization 2 :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd0
          have hfacj : 1 ≤ (t + j.val).factorization 2 := hfac0.trans (hmax ⟨j0, hj0⟩)
          have hdj : 2 ∣ t + j.val := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hfacj
          omega
        · rw [heq]; exact Nat.mod_one _
      dsimp only [cleanReq]
      rw [if_pos (beq_iff_eq.mpr hm2), ← hord]
      exact dvd_mul_left _ _
    · -- p = 3
      let j0 : Fin k := ⟨(3 - t % 3) % 3, by omega⟩
      have hd0 : 3 ^ 1 ∣ t + j0.val := Nat.dvd_of_mod_eq_zero (by dsimp [j0]; omega)
      have hfac0 : 1 ≤ (t + j0.val).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hd0
      have hfacj : 1 ≤ (t + j.val).factorization 3 := hfac0.trans (hmax j0)
      have hdj : 3 ∣ t + j.val := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr hfacj
      have hm3 : (t % 120 + j.val) % 3 = 0 := by omega
      dsimp only [cleanReq]
      rw [if_pos (beq_iff_eq.mpr hm3), ← hord]
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · -- p = 5
      let j0 : Fin k := ⟨(5 - t % 5) % 5, by omega⟩
      have hd0 : 5 ^ 1 ∣ t + j0.val := Nat.dvd_of_mod_eq_zero (by dsimp [j0]; omega)
      have hfac0 : 1 ≤ (t + j0.val).factorization 5 :=
        (Nat.prime_five.pow_dvd_iff_le_factorization (by omega)).mp hd0
      have hfacj : 1 ≤ (t + j.val).factorization 5 := hfac0.trans (hmax j0)
      have hdj : 5 ∣ t + j.val := (Nat.prime_five.pow_dvd_iff_le_factorization (by omega)).mpr hfacj
      have hm5 : (t % 120 + j.val) % 5 = 0 := by omega
      dsimp only [cleanReq]
      rw [if_pos (beq_iff_eq.mpr hm5), ← hord]
      exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    · -- p = 7
      have hk8 : 8 ≤ k := by omega
      dsimp only [cleanReq]
      rw [if_pos hk8, ← hord]
      exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have ha_pos : a j ≠ 0 := by
    intro hz
    have hbadj := hbad j
    rw [hz, mul_zero, zero_dvd_iff] at hbadj
    have hWpos : 0 < ∏ i ∈ univ.erase j, (t + i.val) :=
      prod_pos (fun _ _ => Nat.add_pos_left ht _)
    omega
  have hpa_le : (slotCap k j.val).factorization p ≤ (a j).factorization p :=
    (hp.pow_dvd_iff_le_factorization ha_pos).mp (hreq_dvd.trans (ha_req j))
  have hWpos : ∏ i ∈ univ.erase j, (t + i.val) ≠ 0 :=
    (prod_pos (fun _ _ => Nat.add_pos_left ht _)).ne'
  have hbad_fac : (p * a j).factorization p ≤ (∏ i ∈ univ.erase j, (t + i.val)).factorization p :=
    (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero ha_pos) hWpos).mpr (hbad j) p
  rw [Nat.factorization_mul hp.ne_zero ha_pos, Finsupp.add_apply, hp.factorization_self] at hbad_fac
  omega

private def HasMomentWitness (k S : ℕ) (req : Fin k → ℕ) (B : ℕ) : Prop :=
  ∃ a : Fin k → ℕ, (∀ i, 0 < a i ∧ a i ∣ slotCap k i.val ∧ req i ∣ a i) ∧
    (∑ i, a i) = S ∧ (∑ i, i.val * a i) = B

private theorem moment_witness_mirror {k S B : ℕ} {req : Fin k → ℕ}
    (hB : B ≤ (k - 1) * S) (hw : HasMomentWitness k S req B) :
    HasMomentWitness k S (fun i => req (Fin.rev i)) ((k - 1) * S - B) := by
  obtain ⟨a, ha, hS, hM⟩ := hw
  refine ⟨fun i => a (Fin.rev i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨h1, h2, h3⟩ := ha (Fin.rev i)
    have hcap : slotCap k (Fin.rev i).val = slotCap k i.val := by
      rw [Fin.val_rev, show k - (i.val + 1) = k - 1 - i.val by omega]
      exact slotCap_symm i
    exact ⟨h1, hcap ▸ h2, h3⟩
  · simpa using (Equiv.sum_comp (Fin.revPerm (n := k)) a).trans hS
  · have hsum_rev : ∑ i : Fin k, i.val * a (Fin.rev i) + ∑ i : Fin k, i.val * a i = (k - 1) * S := by
      have h1 : ∑ i : Fin k, i.val * a (Fin.rev i) = ∑ i : Fin k, (k - 1 - i.val) * a i := by
        have hcomp := Equiv.sum_comp (Fin.revPerm (n := k)) (fun i : Fin k => (Fin.rev i).val * a i)
        simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev] at hcomp
        rw [hcomp]
        apply Finset.sum_congr rfl
        intro i _
        rw [show k - (i.val + 1) = k - 1 - i.val by omega]
      rw [h1, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin k, (k - 1 - i.val) * a i + i.val * a i = (k - 1) * a i := by
        intro i
        rw [← add_mul, Nat.sub_add_cancel (show i.val ≤ k - 1 by omega)]
      simp_rw [hterm, ← Finset.mul_sum, hS]
    dsimp only
    omega

private theorem sumWithLcm_of_moment_witness {k S Q c m : ℕ}
    (hk6 : 6 ≤ k) (hk9 : k ≤ 9) (hQ : k ≤ Q) (hc : c < k)
    (hw : HasMomentWitness k S (fun i => cleanReq k ((Q - c) % 120) i.val) (c * S + m)) :
    sumWithLcm k (Q * S + m) := by
  obtain ⟨a, ha, hS, hM⟩ := hw
  refine ⟨Q - c, by omega, fun i => a i * (Q - c + i.val), ?_, ?_, ?_⟩
  · intro i; exact Nat.mul_pos (ha i).1 (by omega)
  · exact two_moments a (by omega) hS hM
  · exact lcm_of_cleanReq hk6 hk9 (by omega) a (fun i => (ha i).2.1) (fun i => (ha i).2.2)

/- ============================================================
   Section E: Kronecker Polynomial Certificate Engine & Soundness
   ============================================================ -/

private def IsValidPoly (M P C : ℕ) (Valid : ℕ → Prop) : Prop :=
  ∃ L : List ℕ, L.length = C ∧ (∀ b ∈ L, Valid b) ∧ P = (L.map (fun b => M ^ b)).sum

private lemma IsValidPoly.zero {M : ℕ} {Valid : ℕ → Prop} : IsValidPoly M 0 0 Valid :=
  ⟨[], rfl, by simp, rfl⟩

private lemma IsValidPoly.single {M b : ℕ} {Valid : ℕ → Prop} (hb : Valid b) :
    IsValidPoly M (M ^ b) 1 Valid :=
  ⟨[b], rfl, by simpa, by simp⟩

private lemma IsValidPoly.mono {M P C : ℕ} {V1 V2 : ℕ → Prop}
    (h : IsValidPoly M P C V1) (himp : ∀ b, V1 b → V2 b) : IsValidPoly M P C V2 := by
  obtain ⟨L, hlen, hall, hP⟩ := h
  exact ⟨L, hlen, fun b hb => himp b (hall b hb), hP⟩

private lemma IsValidPoly.add {M P1 C1 P2 C2 : ℕ} {V1 V2 : ℕ → Prop}
    (h1 : IsValidPoly M P1 C1 V1) (h2 : IsValidPoly M P2 C2 V2) :
    IsValidPoly M (P1 + P2) (C1 + C2) (fun b => V1 b ∨ V2 b) := by
  obtain ⟨L1, hl1, ha1, hp1⟩ := h1
  obtain ⟨L2, hl2, ha2, hp2⟩ := h2
  refine ⟨L1 ++ L2, by simp [hl1, hl2], ?_, by simp [hp1, hp2]⟩
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact Or.inl (ha1 b h)
  · exact Or.inr (ha2 b h)

private lemma IsValidPoly.add_same {M P1 C1 P2 C2 : ℕ} {V : ℕ → Prop}
    (h1 : IsValidPoly M P1 C1 V) (h2 : IsValidPoly M P2 C2 V) :
    IsValidPoly M (P1 + P2) (C1 + C2) V :=
  (h1.add h2).mono (fun _ h => h.elim id id)

private lemma IsValidPoly.shift {M P C sh : ℕ} {V : ℕ → Prop}
    (h : IsValidPoly M P C V) :
    IsValidPoly M (P * M ^ sh) C (fun b => ∃ b0, V b0 ∧ b0 + sh = b) := by
  obtain ⟨L, hlen, hall, hP⟩ := h
  refine ⟨L.map (· + sh), by simp [hlen], ?_, ?_⟩
  · intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    exact ⟨b0, hall b0 hb0, rfl⟩
  · rw [hP]
    clear hlen hall hP
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, pow_add]
      rw [ih]

private lemma IsValidPoly.mul {M P1 C1 P2 C2 : ℕ} {V1 V2 : ℕ → Prop}
    (h1 : IsValidPoly M P1 C1 V1) (h2 : IsValidPoly M P2 C2 V2) :
    IsValidPoly M (P1 * P2) (C1 * C2) (fun b => ∃ b1 b2, V1 b1 ∧ V2 b2 ∧ b1 + b2 = b) := by
  obtain ⟨L1, hl1, ha1, hp1⟩ := h1
  obtain ⟨L2, hl2, ha2, hp2⟩ := h2
  refine ⟨L1.flatMap (fun b1 => L2.map (fun b2 => b1 + b2)), ?_, ?_, ?_⟩
  · clear ha1 ha2 hp1 hp2
    rw [← hl1]
    induction L1 with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, hl2]; ring
  · intro b hb
    obtain ⟨b1, hb1, hb'⟩ := List.mem_flatMap.mp hb
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hb'
    exact ⟨b1, b2, ha1 b1 hb1, ha2 b2 hb2, rfl⟩
  · rw [hp1, hp2]
    clear hl1 hl2 ha1 ha2 hp1 hp2
    induction L1 with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, List.flatMap_cons, List.map_append,
        List.sum_append]
      rw [ih]
      congr 1
      clear ih t
      induction L2 with
      | nil => simp
      | cons c u ih2 =>
        simp only [List.map_cons, List.sum_cons, mul_add, pow_add]
        rw [ih2]

private lemma list_sum_pow_lt_gt (M e : ℕ) (hM : 0 < M) (L : List ℕ) (hne : ∀ b ∈ L, b ≠ e) :
    ∃ lo hi : ℕ, (L.map (fun b => M ^ b)).sum = lo + M ^ (e + 1) * hi ∧
      (e = 0 → lo = 0) ∧ (0 < e → lo ≤ L.length * M ^ (e - 1)) := by
  induction L with
  | nil => exact ⟨0, 0, by simp, fun _ => rfl, fun _ => by simp⟩
  | cons a t ih =>
    have hat : a ≠ e := hne a List.mem_cons_self
    obtain ⟨lo, hi, hsum, h0, hpos⟩ := ih (fun b hb => hne b (List.mem_cons_of_mem a hb))
    rcases lt_or_gt_of_ne hat with hlt | hgt
    · refine ⟨lo + M ^ a, hi, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hsum]; ring
      · intro he; omega
      · intro he
        have ha_le : M ^ a ≤ M ^ (e - 1) := Nat.pow_le_pow_right hM (by omega)
        have hlo := hpos he
        simp only [List.length_cons, Nat.succ_mul]
        omega
    · have hpow_dvd : M ^ (e + 1) ∣ M ^ a := Nat.pow_dvd_pow M (by omega)
      obtain ⟨q, hq⟩ := hpow_dvd
      refine ⟨lo, hi + q, ?_, h0, ?_⟩
      · simp only [List.map_cons, List.sum_cons, hsum, hq]; ring
      · intro he
        have hlo := hpos he
        simp only [List.length_cons, Nat.succ_mul]
        omega

private lemma IsValidPoly.extract {M P C e : ℕ} {Valid : ℕ → Prop}
    (h : IsValidPoly M P C Valid) (hC : C < M) (hdig : (P / M ^ e) % M ≠ 0) :
    Valid e := by
  by_contra hne
  obtain ⟨L, hlen, hall, hP⟩ := h
  have hneL : ∀ b ∈ L, b ≠ e := fun b hb heq => hne (heq ▸ hall b hb)
  have hMpos : 0 < M := by omega
  obtain ⟨lo, hi, hsum, h0, hpos⟩ := list_sum_pow_lt_gt M e hMpos L hneL
  have hMe_pos : 0 < M ^ e := pow_pos hMpos e
  have hlo_lt : lo < M ^ e := by
    rcases Nat.eq_zero_or_pos e with rfl | he
    · rw [h0 rfl]; simp
    · calc lo ≤ L.length * M ^ (e - 1) := hpos he
        _ < M * M ^ (e - 1) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hMpos _)
        _ = M ^ e := by rw [← pow_succ', Nat.sub_add_cancel he]
  have hdiv : P / M ^ e = M * hi := by
    rw [hP, hsum, pow_succ, mul_assoc, add_comm]
    rw [Nat.mul_add_div hMe_pos, Nat.div_eq_of_lt hlo_lt, add_zero]
  rw [hdiv, Nat.mul_mod_right] at hdig
  exact hdig rfl

/- Binary tree and 16-way unrolled digit checker -/
private inductive BTree (α : Type)
  | leaf (v : α)
  | node (l r : BTree α)

private def mkTree {α : Type} (d : α) : ℕ → List α → BTree α × List α
  | 0, x :: xs => (.leaf x, xs)
  | 0, [] => (.leaf d, [])
  | depth + 1, xs =>
    let (l, xs1) := mkTree d depth xs
    let (r, xs2) := mkTree d depth xs1
    (.node l r, xs2)

private def treeGet {α : Type} : ℕ → ℕ → BTree α → α
  | _, _, .leaf v => v
  | 0, _, .node l _ => treeGet 0 0 l
  | depth + 1, idx, .node l r =>
    let half := 2 ^ depth
    if idx < half then treeGet depth idx l else treeGet depth (idx - half) r

private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P

private lemma mkTree_all {α : Type} (P : α → Prop) (d : α) (hd : P d) :
    ∀ depth xs, (∀ x ∈ xs, P x) → (mkTree d depth xs).1.All P ∧ (∀ x ∈ (mkTree d depth xs).2, P x)
  | 0, [], _ => ⟨hd, by simp [mkTree]⟩
  | 0, x :: xs, hxs =>
    ⟨hxs x List.mem_cons_self, fun y hy => hxs y (List.mem_cons_of_mem x hy)⟩
  | depth + 1, xs, hxs => by
    dsimp only [mkTree]
    have h1 := mkTree_all P d hd depth xs hxs
    have h2 := mkTree_all P d hd depth (mkTree d depth xs).2 h1.2
    exact ⟨⟨h1.1, h2.1⟩, h2.2⟩

private lemma treeGet_all {α : Type} (P : α → Prop) :
    ∀ depth idx (t : BTree α), t.All P → P (treeGet depth idx t)
  | _, _, .leaf v, hv => hv
  | 0, _, .node l _, ⟨hl, _⟩ => treeGet_all P 0 0 l hl
  | depth + 1, idx, .node l r, ⟨hl, hr⟩ => by
    dsimp only [treeGet]
    split_ifs
    · exact treeGet_all P depth idx l hl
    · exact treeGet_all P depth (idx - 2 ^ depth) r hr

private def check16 (M x : ℕ) : Bool :=
  let q1 := x / M; let q2 := q1 / M; let q3 := q2 / M; let q4 := q3 / M
  let q5 := q4 / M; let q6 := q5 / M; let q7 := q6 / M; let q8 := q7 / M
  let q9 := q8 / M; let q10 := q9 / M; let q11 := q10 / M; let q12 := q11 / M
  let q13 := q12 / M; let q14 := q13 / M; let q15 := q14 / M
  (x % M != 0) && (q1 % M != 0) && (q2 % M != 0) && (q3 % M != 0) &&
  (q4 % M != 0) && (q5 % M != 0) && (q6 % M != 0) && (q7 % M != 0) &&
  (q8 % M != 0) && (q9 % M != 0) && (q10 % M != 0) && (q11 % M != 0) &&
  (q12 % M != 0) && (q13 % M != 0) && (q14 % M != 0) && (q15 % M != 0)

private lemma div_pow_succ_eq (x M k : ℕ) : x / M ^ (k + 1) = (x / M ^ k) / M := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

private lemma check16_sound {M x : ℕ} (h : check16 M x = true) :
    ∀ j < 16, (x / M ^ j) % M ≠ 0 := by
  dsimp only [check16] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  have d1 : x / M ^ 1 = x / M := by rw [pow_one]
  have d2 : x / M ^ 2 = x / M / M := by rw [show (2 : ℕ) = 1 + 1 from rfl, div_pow_succ_eq, d1]
  have d3 : x / M ^ 3 = x / M / M / M := by rw [show (3 : ℕ) = 2 + 1 from rfl, div_pow_succ_eq, d2]
  have d4 : x / M ^ 4 = x / M / M / M / M := by rw [show (4 : ℕ) = 3 + 1 from rfl, div_pow_succ_eq, d3]
  have d5 : x / M ^ 5 = x / M / M / M / M / M := by rw [show (5 : ℕ) = 4 + 1 from rfl, div_pow_succ_eq, d4]
  have d6 : x / M ^ 6 = x / M / M / M / M / M / M := by rw [show (6 : ℕ) = 5 + 1 from rfl, div_pow_succ_eq, d5]
  have d7 : x / M ^ 7 = x / M / M / M / M / M / M / M := by rw [show (7 : ℕ) = 6 + 1 from rfl, div_pow_succ_eq, d6]
  have d8 : x / M ^ 8 = x / M / M / M / M / M / M / M / M := by rw [show (8 : ℕ) = 7 + 1 from rfl, div_pow_succ_eq, d7]
  have d9 : x / M ^ 9 = x / M / M / M / M / M / M / M / M / M := by rw [show (9 : ℕ) = 8 + 1 from rfl, div_pow_succ_eq, d8]
  have d10 : x / M ^ 10 = x / M / M / M / M / M / M / M / M / M / M := by rw [show (10 : ℕ) = 9 + 1 from rfl, div_pow_succ_eq, d9]
  have d11 : x / M ^ 11 = x / M / M / M / M / M / M / M / M / M / M / M := by rw [show (11 : ℕ) = 10 + 1 from rfl, div_pow_succ_eq, d10]
  have d12 : x / M ^ 12 = x / M / M / M / M / M / M / M / M / M / M / M / M := by rw [show (12 : ℕ) = 11 + 1 from rfl, div_pow_succ_eq, d11]
  have d13 : x / M ^ 13 = x / M / M / M / M / M / M / M / M / M / M / M / M / M := by rw [show (13 : ℕ) = 12 + 1 from rfl, div_pow_succ_eq, d12]
  have d14 : x / M ^ 14 = x / M / M / M / M / M / M / M / M / M / M / M / M / M / M := by rw [show (14 : ℕ) = 13 + 1 from rfl, div_pow_succ_eq, d13]
  have d15 : x / M ^ 15 = x / M / M / M / M / M / M / M / M / M / M / M / M / M / M / M := by rw [show (15 : ℕ) = 14 + 1 from rfl, div_pow_succ_eq, d14]
  intro j hj
  interval_cases j
  · simpa using h0
  · rw [d1]; exact h1
  · rw [d2]; exact h2
  · rw [d3]; exact h3
  · rw [d4]; exact h4
  · rw [d5]; exact h5
  · rw [d6]; exact h6
  · rw [d7]; exact h7
  · rw [d8]; exact h8
  · rw [d9]; exact h9
  · rw [d10]; exact h10
  · rw [d11]; exact h11
  · rw [d12]; exact h12
  · rw [d13]; exact h13
  · rw [d14]; exact h14
  · rw [d15]; exact h15

private def allDigitsPows16 (M : ℕ) : List ℕ → ℕ → Bool
  | [], x => check16 M x
  | p :: rest, x => allDigitsPows16 M rest (x % p) && allDigitsPows16 M rest (x / p)

private def buildPowsTop16Aux (M : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | rem + 1, cur, acc => buildPowsTop16Aux M rem (cur * cur) (cur :: acc)

private def buildPowsTop16 (M d : ℕ) : List ℕ :=
  buildPowsTop16Aux M d (M ^ 16) []

private lemma mod_pow_div_mod {M x j k : ℕ} (hj : j < k) :
    ((x % M ^ k) / M ^ j) % M = (x / M ^ j) % M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [zero_pow (by omega : k ≠ 0)]
  · have hk : k = j + 1 + (k - j - 1) := by omega
    have h1 : M ^ k = M ^ j * (M * M ^ (k - j - 1)) := by
      conv_lhs => rw [hk, pow_add, pow_succ, mul_assoc]
    have hdiv_mod : x = x % M ^ k + M ^ k * (x / M ^ k) := (Nat.mod_add_div x (M ^ k)).symm
    have hMj : 0 < M ^ j := pow_pos hM j
    have hsplit : x / M ^ j = (x % M ^ k) / M ^ j + M * (M ^ (k - j - 1) * (x / M ^ k)) := by
      calc x / M ^ j
          = (x % M ^ k + M ^ k * (x / M ^ k)) / M ^ j := by rw [← hdiv_mod]
        _ = (M ^ j * (M * (M ^ (k - j - 1) * (x / M ^ k))) + x % M ^ k) / M ^ j := by
            rw [h1]; ring_nf
        _ = M * (M ^ (k - j - 1) * (x / M ^ k)) + (x % M ^ k) / M ^ j := Nat.mul_add_div hMj _ _
        _ = (x % M ^ k) / M ^ j + M * (M ^ (k - j - 1) * (x / M ^ k)) := add_comm _ _
    rw [hsplit, Nat.add_mul_mod_self_left]

private lemma div_pow_div_eq {M x j k : ℕ} :
    (x / M ^ k) / M ^ j = x / M ^ (k + j) := by
  rw [Nat.div_div_eq_div_mul, pow_add]

private lemma allDigitsPows16_sound_aux (M : ℕ) :
    ∀ (d : ℕ) (pows : List ℕ),
      (∀ (x : ℕ), allDigitsPows16 M pows x = true → ∀ j < 16 * 2 ^ d, (x / M ^ j) % M ≠ 0) →
      ∀ (rem : ℕ) (x : ℕ),
        allDigitsPows16 M (buildPowsTop16Aux M rem (M ^ (16 * 2 ^ d)) pows) x = true →
        ∀ j < 16 * 2 ^ (d + rem), (x / M ^ j) % M ≠ 0 := by
  intro d pows ih rem
  induction rem generalizing d pows with
  | zero =>
    intro x hx j hj
    exact ih x hx j (by simpa using hj)
  | succ rem' ih_rem =>
    intro x hx j hj
    unfold buildPowsTop16Aux at hx
    have hcur : M ^ (16 * 2 ^ d) * M ^ (16 * 2 ^ d) = M ^ (16 * 2 ^ (d + 1)) := by
      rw [← pow_add, pow_succ]; congr 1; ring
    rw [hcur] at hx
    have hstep : ∀ y : ℕ, allDigitsPows16 M (M ^ (16 * 2 ^ d) :: pows) y = true →
        ∀ m < 16 * 2 ^ (d + 1), (y / M ^ m) % M ≠ 0 := by
      intro y hy m hm
      simp only [allDigitsPows16, Bool.and_eq_true] at hy
      by_cases hlt : m < 16 * 2 ^ d
      · have h1 := ih (y % M ^ (16 * 2 ^ d)) hy.1 m hlt
        rwa [mod_pow_div_mod hlt] at h1
      · have hm' : m - 16 * 2 ^ d < 16 * 2 ^ d := by rw [pow_succ] at hm; omega
        have h2 := ih (y / M ^ (16 * 2 ^ d)) hy.2 (m - 16 * 2 ^ d) hm'
        rw [div_pow_div_eq, Nat.add_sub_cancel' (by omega)] at h2
        exact h2
    have hfin := ih_rem (d + 1) (M ^ (16 * 2 ^ d) :: pows) hstep x hx j
    exact hfin (by rw [show d + 1 + rem' = d + (rem' + 1) by omega]; exact hj)

private lemma allDigitsPows16_sound (M d x : ℕ)
    (h : allDigitsPows16 M (buildPowsTop16 M d) x = true) :
    ∀ j < 16 * 2 ^ d, (x / M ^ j) % M ≠ 0 := by
  have hbase : ∀ y : ℕ, allDigitsPows16 M [] y = true → ∀ j < 16 * 2 ^ 0, (y / M ^ j) % M ≠ 0 :=
    fun y hy j hj => check16_sound hy j (by simpa using hj)
  have h1 := allDigitsPows16_sound_aux M 0 [] hbase d x (by simpa [buildPowsTop16] using h)
  simpa using h1

private def checkSmallDigits (M : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | r + 1, c => (c % M != 0) && checkSmallDigits M r (c / M)

private lemma checkSmallDigits_sound (M : ℕ) :
    ∀ r c, checkSmallDigits M r c = true → ∀ j < r, (c / M ^ j) % M ≠ 0
  | 0, _, _, _, hj => by omega
  | r + 1, c, h, j, hj => by
    simp only [checkSmallDigits, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      have hrec := checkSmallDigits_sound M r (c / M) h.2 j' (by omega)
      rwa [show c / M ^ (j' + 1) = (c / M) / M ^ j' by rw [pow_succ', Nat.div_div_eq_div_mul]]

private def checkInterval16Aux (M : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, rem, cur => checkSmallDigits M rem cur
  | d + 1, rem, cur =>
    let chunk := 16 * 2 ^ d
    if rem ≥ chunk then
      let pows := buildPowsTop16 M d
      let p_c := M ^ chunk
      allDigitsPows16 M pows (cur % p_c) && checkInterval16Aux M d (rem - chunk) (cur / p_c)
    else
      checkInterval16Aux M d rem cur

private lemma checkInterval16Aux_sound (M : ℕ) :
    ∀ d rem cur, checkInterval16Aux M d rem cur = true →
      ∀ j < rem, (cur / M ^ j) % M ≠ 0
  | 0, rem, cur, h, j, hj => checkSmallDigits_sound M rem cur h j hj
  | d + 1, rem, cur, h, j, hj => by
    unfold checkInterval16Aux at h
    dsimp only at h
    split_ifs at h with hge
    · simp only [Bool.and_eq_true] at h
      by_cases hlt : j < 16 * 2 ^ d
      · have h1 := allDigitsPows16_sound M d (cur % M ^ (16 * 2 ^ d)) h.1 j hlt
        rwa [mod_pow_div_mod hlt] at h1
      · have h2 := checkInterval16Aux_sound M d (rem - 16 * 2 ^ d) (cur / M ^ (16 * 2 ^ d)) h.2
          (j - 16 * 2 ^ d) (by omega)
        rw [div_pow_div_eq, Nat.add_sub_cancel' (by omega)] at h2
        exact h2
    · exact checkInterval16Aux_sound M d rem cur h j hj

private def checkInterval16 (M lo len x : ℕ) : Bool :=
  checkInterval16Aux M 11 len (x / M ^ lo)

private lemma checkInterval16_sound {M lo len x : ℕ}
    (h : checkInterval16 M lo len x = true) :
    ∀ B, lo ≤ B → B < lo + len → (x / M ^ B) % M ≠ 0 := by
  intro B hlo hhi
  have h1 := checkInterval16Aux_sound M 11 len (x / M ^ lo) h (B - lo) (by omega)
  rwa [div_pow_div_eq, Nat.add_sub_cancel' hlo] at h1

/- Group polynomial evaluators and 3-group combiner -/

private def ValidG2 (D0 r0 D1 r1 u b : ℕ) : Prop :=
  ∃ a0 a1 : ℕ, 0 < a0 ∧ a0 ∣ D0 ∧ r0 ∣ a0 ∧ 0 < a1 ∧ a1 ∣ D1 ∧ r1 ∣ a1 ∧
    a0 + a1 = u ∧ a1 = b

private def ValidG3 (D0 r0 D1 r1 D2 r2 u b : ℕ) : Prop :=
  ∃ a0 a1 a2 : ℕ, 0 < a0 ∧ a0 ∣ D0 ∧ r0 ∣ a0 ∧ 0 < a1 ∧ a1 ∣ D1 ∧ r1 ∣ a1 ∧
    0 < a2 ∧ a2 ∣ D2 ∧ r2 ∣ a2 ∧ a0 + a1 + a2 = u ∧ a1 + 2 * a2 = b

private def evalG2Aux (M D0 r0 D1 r1 u : ℕ) : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], p, c => some (p, c)
  | a1 :: rest, p, c =>
    if a1 < u then
      let a0 := u - a1
      if a0 > 0 && a1 > 0 && D0 % a0 == 0 && a0 % r0 == 0 && D1 % a1 == 0 && a1 % r1 == 0 then
        evalG2Aux M D0 r0 D1 r1 u rest (p + M ^ a1) (c + 1)
      else none
    else none

private lemma evalG2Aux_sound (M D0 r0 D1 r1 u : ℕ) :
    ∀ (ps : List ℕ) (p c P C : ℕ),
      IsValidPoly M p c (ValidG2 D0 r0 D1 r1 u) →
      evalG2Aux M D0 r0 D1 r1 u ps p c = some (P, C) →
      IsValidPoly M P C (ValidG2 D0 r0 D1 r1 u)
  | [], p, c, P, C, hp, h => by
    simp only [evalG2Aux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact hp
  | a1 :: rest, p, c, P, C, hp, h => by
    unfold evalG2Aux at h
    split_ifs at h with h1
    · dsimp only at h
      split_ifs at h with h2
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        rcases h2 with ⟨⟨⟨⟨⟨ha0p, ha1p⟩, hD0⟩, hr0⟩, hD1⟩, hr1⟩
        have hv : ValidG2 D0 r0 D1 r1 u a1 :=
          ⟨u - a1, a1, ha0p, Nat.dvd_of_mod_eq_zero hD0, Nat.dvd_of_mod_eq_zero hr0,
            ha1p, Nat.dvd_of_mod_eq_zero hD1, Nat.dvd_of_mod_eq_zero hr1, by omega, rfl⟩
        exact evalG2Aux_sound M D0 r0 D1 r1 u rest (p + M ^ a1) (c + 1) P C
          (hp.add_same (IsValidPoly.single hv)) h

private def evalAllG2 (M D0 r0 D1 r1 : ℕ) : List (ℕ × List ℕ) → Option (List (ℕ × ℕ × ℕ))
  | [] => some []
  | (u, ps) :: rest =>
    match evalG2Aux M D0 r0 D1 r1 u ps 0 0, evalAllG2 M D0 r0 D1 r1 rest with
    | some (p, c), some tail => some ((u, p, c) :: tail)
    | _, _ => none

private lemma evalAllG2_sound (M D0 r0 D1 r1 : ℕ) :
    ∀ (xs : List (ℕ × List ℕ)) (res : List (ℕ × ℕ × ℕ)),
      evalAllG2 M D0 r0 D1 r1 xs = some res →
      ∀ t ∈ res, IsValidPoly M t.2.1 t.2.2 (ValidG2 D0 r0 D1 r1 t.1)
  | [], res, h => by
    simp only [evalAllG2, Option.some.injEq] at h; subst h; simp
  | (u, ps) :: rest, res, h => by
    unfold evalAllG2 at h
    cases h1 : evalG2Aux M D0 r0 D1 r1 u ps 0 0 with
    | none => simp [h1] at h
    | some pc =>
      cases h2 : evalAllG2 M D0 r0 D1 r1 rest with
      | none => simp [h1, h2] at h
      | some tail =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact evalG2Aux_sound M D0 r0 D1 r1 u ps 0 0 pc.1 pc.2 IsValidPoly.zero h1
        · exact evalAllG2_sound M D0 r0 D1 r1 rest tail h2 t hmem


private def evalG3Aux (M D0 r0 D1 r1 D2 r2 u : ℕ) : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], p, c => some (p, c)
  | code :: rest, p, c =>
    let a1 := code % 2048
    let a2 := code / 2048
    if a1 + a2 < u then
      let a0 := u - a1 - a2
      if a0 > 0 && a1 > 0 && a2 > 0 &&
         D0 % a0 == 0 && a0 % r0 == 0 &&
         D1 % a1 == 0 && a1 % r1 == 0 &&
         D2 % a2 == 0 && a2 % r2 == 0 then
        evalG3Aux M D0 r0 D1 r1 D2 r2 u rest (p + M ^ (a1 + 2 * a2)) (c + 1)
      else none
    else none

private lemma evalG3Aux_sound (M D0 r0 D1 r1 D2 r2 u : ℕ) :
    ∀ (ps : List ℕ) (p c P C : ℕ),
      IsValidPoly M p c (ValidG3 D0 r0 D1 r1 D2 r2 u) →
      evalG3Aux M D0 r0 D1 r1 D2 r2 u ps p c = some (P, C) →
      IsValidPoly M P C (ValidG3 D0 r0 D1 r1 D2 r2 u)
  | [], p, c, P, C, hp, h => by
    simp only [evalG3Aux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact hp
  | code :: rest, p, c, P, C, hp, h => by
    unfold evalG3Aux at h
    dsimp only at h
    split_ifs at h with h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨ha0p, ha1p⟩, ha2p⟩, hD0⟩, hr0⟩, hD1⟩, hr1⟩, hD2⟩, hr2⟩
    have hv : ValidG3 D0 r0 D1 r1 D2 r2 u (code % 2048 + 2 * (code / 2048)) :=
      ⟨u - code % 2048 - code / 2048, code % 2048, code / 2048, ha0p,
        Nat.dvd_of_mod_eq_zero hD0, Nat.dvd_of_mod_eq_zero hr0,
        ha1p, Nat.dvd_of_mod_eq_zero hD1, Nat.dvd_of_mod_eq_zero hr1,
        ha2p, Nat.dvd_of_mod_eq_zero hD2, Nat.dvd_of_mod_eq_zero hr2, by omega, rfl⟩
    exact evalG3Aux_sound M D0 r0 D1 r1 D2 r2 u rest
      (p + M ^ (code % 2048 + 2 * (code / 2048))) (c + 1) P C
      (hp.add_same (IsValidPoly.single hv)) h

private def evalAllG3 (M D0 r0 D1 r1 D2 r2 : ℕ) : List (ℕ × List ℕ) → Option (List (ℕ × ℕ × ℕ))
  | [] => some []
  | (u, ps) :: rest =>
    match evalG3Aux M D0 r0 D1 r1 D2 r2 u ps 0 0, evalAllG3 M D0 r0 D1 r1 D2 r2 rest with
    | some (p, c), some tail => some ((u, p, c) :: tail)
    | _, _ => none

private lemma evalAllG3_sound (M D0 r0 D1 r1 D2 r2 : ℕ) :
    ∀ (xs : List (ℕ × List ℕ)) (res : List (ℕ × ℕ × ℕ)),
      evalAllG3 M D0 r0 D1 r1 D2 r2 xs = some res →
      ∀ t ∈ res, IsValidPoly M t.2.1 t.2.2 (ValidG3 D0 r0 D1 r1 D2 r2 t.1)
  | [], res, h => by
    simp only [evalAllG3, Option.some.injEq] at h; subst h; simp
  | (u, ps) :: rest, res, h => by
    unfold evalAllG3 at h
    cases h1 : evalG3Aux M D0 r0 D1 r1 D2 r2 u ps 0 0 with
    | none => simp [h1] at h
    | some pc =>
      cases h2 : evalAllG3 M D0 r0 D1 r1 D2 r2 rest with
      | none => simp [h1, h2] at h
      | some tail =>
        simp only [h1, h2, Option.some.injEq] at h
        subst h
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact evalG3Aux_sound M D0 r0 D1 r1 D2 r2 u ps 0 0 pc.1 pc.2 IsValidPoly.zero h1
        · exact evalAllG3_sound M D0 r0 D1 r1 D2 r2 rest tail h2 t hmem

private def combinePairs (M S s1 s2 dv dw u : ℕ) (tV tW : BTree (ℕ × ℕ × ℕ)) :
    List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], sP, sC => some (sP, sC)
  | code :: rest, sP, sC =>
    let vi := code % 512
    let wi := code / 512
    let (v, pV, cV) := treeGet dv vi tV
    let (w, pW, cW) := treeGet dw wi tW
    if u + v + w == S then
      combinePairs M S s1 s2 dv dw u tV tW rest (sP + pV * pW * M ^ (s1 * v + s2 * w)) (sC + cV * cW)
    else none

private def combine3 (M S s1 s2 du dv dw : ℕ) (tU tV tW : BTree (ℕ × ℕ × ℕ)) :
    List (ℕ × List ℕ) → ℕ → ℕ → Option (ℕ × ℕ)
  | [], accP, accC => some (accP, accC)
  | (ui, pairs) :: rest, accP, accC =>
    let (u, pU, cU) := treeGet du ui tU
    match combinePairs M S s1 s2 dv dw u tV tW pairs 0 0 with
    | none => none
    | some (sumVW, cntVW) =>
      combine3 M S s1 s2 du dv dw tU tV tW rest (accP + pU * sumVW) (accC + cU * cntVW)

private def ValidVW (S s1 s2 u : ℕ) (V1 V2 : ℕ → ℕ → Prop) (bVW : ℕ) : Prop :=
  ∃ v w b1 b2, u + v + w = S ∧ V1 v b1 ∧ V2 w b2 ∧ b1 + b2 + (s1 * v + s2 * w) = bVW

private def Valid3Comb (S s1 s2 : ℕ) (V0 V1 V2 : ℕ → ℕ → Prop) (B : ℕ) : Prop :=
  ∃ u v w b0 b1 b2, u + v + w = S ∧ V0 u b0 ∧ V1 v b1 ∧ V2 w b2 ∧
    b0 + (b1 + b2 + (s1 * v + s2 * w)) = B

private lemma combinePairs_sound {M S s1 s2 dv dw u : ℕ} {tV tW : BTree (ℕ × ℕ × ℕ)}
    {V1 V2 : ℕ → ℕ → Prop}
    (htV : tV.All (fun t => IsValidPoly M t.2.1 t.2.2 (V1 t.1)))
    (htW : tW.All (fun t => IsValidPoly M t.2.1 t.2.2 (V2 t.1))) :
    ∀ (pairs : List ℕ) (sP sC P C : ℕ),
      IsValidPoly M sP sC (ValidVW S s1 s2 u V1 V2) →
      combinePairs M S s1 s2 dv dw u tV tW pairs sP sC = some (P, C) →
      IsValidPoly M P C (ValidVW S s1 s2 u V1 V2)
  | [], sP, sC, P, C, hs, h => by
    simp only [combinePairs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact hs
  | code :: rest, sP, sC, P, C, hs, h => by
    unfold combinePairs at h
    have hV := treeGet_all _ dv (code % 512) tV htV
    have hW := treeGet_all _ dw (code / 512) tW htW
    rcases htv : treeGet dv (code % 512) tV with ⟨v, pV, cV⟩
    rcases htw : treeGet dw (code / 512) tW with ⟨w, pW, cW⟩
    dsimp only at h
    rw [htv] at hV h
    rw [htw] at hW h
    dsimp only at hV hW h
    split_ifs at h with hsum
    · have heq : u + v + w = S := eq_of_beq hsum
      have hmul : IsValidPoly M (pV * pW * M ^ (s1 * v + s2 * w)) (cV * cW)
          (ValidVW S s1 s2 u V1 V2) := by
        refine ((hV.mul hW).shift).mono ?_
        rintro b ⟨b0, ⟨b1, b2, hb1, hb2, rfl⟩, rfl⟩
        exact ⟨v, w, b1, b2, heq, hb1, hb2, rfl⟩
      exact combinePairs_sound htV htW rest _ _ P C (hs.add_same hmul) h

private lemma combine3_sound {M S s1 s2 du dv dw : ℕ} {tU tV tW : BTree (ℕ × ℕ × ℕ)}
    {V0 V1 V2 : ℕ → ℕ → Prop}
    (htU : tU.All (fun t => IsValidPoly M t.2.1 t.2.2 (V0 t.1)))
    (htV : tV.All (fun t => IsValidPoly M t.2.1 t.2.2 (V1 t.1)))
    (htW : tW.All (fun t => IsValidPoly M t.2.1 t.2.2 (V2 t.1))) :
    ∀ (groups : List (ℕ × List ℕ)) (accP accC P C : ℕ),
      IsValidPoly M accP accC (Valid3Comb S s1 s2 V0 V1 V2) →
      combine3 M S s1 s2 du dv dw tU tV tW groups accP accC = some (P, C) →
      IsValidPoly M P C (Valid3Comb S s1 s2 V0 V1 V2)
  | [], accP, accC, P, C, ha, h => by
    simp only [combine3, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ha
  | (ui, pairs) :: rest, accP, accC, P, C, ha, h => by
    unfold combine3 at h
    cases hp : combinePairs M S s1 s2 dv dw (treeGet du ui tU).1 tV tW pairs 0 0 with
    | none => simp [hp] at h
    | some sc =>
      simp only [hp] at h
      have hU := treeGet_all _ du ui tU htU
      have hVW := combinePairs_sound htV htW pairs 0 0 sc.1 sc.2 IsValidPoly.zero hp
      have hterm : IsValidPoly M ((treeGet du ui tU).2.1 * sc.1) ((treeGet du ui tU).2.2 * sc.2)
          (Valid3Comb S s1 s2 V0 V1 V2) := by
        refine (hU.mul hVW).mono ?_
        rintro B ⟨b0, bVW, hb0, ⟨v, w, b1, b2, huvw, hb1, hb2, rfl⟩, rfl⟩
        exact ⟨(treeGet du ui tU).1, v, w, b0, b1, b2, huvw, hb0, hb1, hb2, rfl⟩
      exact combine3_sound htU htV htW rest _ _ P C (ha.add_same hterm) h


/- ============================================================
   Section F: Finite witness tables and lift_local ray covers (k = 3, 4, 5)
   ============================================================ -/

private def prodRun (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => prodRun r k * (r + k)

private lemma prodRun_eq (k r : ℕ) : prodRun r k = ∏ i : Fin k, (r + i.val) := by
  induction k with
  | zero => simp [prodRun]
  | succ k ih =>
    rw [prodRun, Fin.prod_univ_castSucc, ih]
    rfl

private def listAllPos : List ℕ → Bool
  | [] => true
  | x :: xs => (0 < x) && listAllPos xs

private lemma listAllPos_sound (xs : List ℕ) (h : listAllPos xs = true) :
    ∀ x ∈ xs, 0 < x := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [listAllPos, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact h.1
    · exact ih h.2 x ht

private lemma fin_lcm_eq_foldl_lcm {k : ℕ} (xs : List ℕ) (hlen : xs.length = k) :
    univ.lcm (fun i : Fin k => xs[i.val]'(by omega)) = xs.foldl Nat.lcm 1 := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i _
    exact mem_dvd_foldl_lcm xs 1 (xs[i.val]'(by omega)) (List.getElem_mem _)
  · apply foldl_lcm_dvd_of_all_dvd xs _ 1 (one_dvd _)
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact Finset.dvd_lcm (f := fun i : Fin k => xs[i.val]'(by omega)) (Finset.mem_univ ⟨j, by omega⟩)

private lemma fin_sum_eq_list_sum {k : ℕ} (xs : List ℕ) (hlen : xs.length = k) :
    (∑ i : Fin k, xs[i.val]'(by omega)) = xs.sum := by
  have h1 : (List.ofFn (fun i : Fin k => xs[i.val]'(by omega))).sum =
      ∑ i : Fin k, xs[i.val]'(by omega) := List.sum_ofFn
  rw [← h1]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro j hj1 hj2
  simp

private def checkWitnessRow (k n : ℕ) (w : ℕ × List ℕ) : Bool :=
  (0 < w.1) && (w.2.length == k) && listAllPos w.2 &&
  (w.2.sum == n) && (w.2.foldl Nat.lcm 1 == prodRun w.1 k)

private lemma sumWithLcm_of_witnessRow {k n : ℕ} {w : ℕ × List ℕ}
    (h : checkWitnessRow k n w = true) : sumWithLcm k n := by
  dsimp only [checkWitnessRow] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hr, hlen⟩, hpos⟩, hsum⟩, hlcm⟩
  refine ⟨w.1, hr, fun i : Fin k => w.2[i.val]'(by omega), ?_, ?_, ?_⟩
  · intro i; exact listAllPos_sound w.2 hpos _ (List.getElem_mem _)
  · rw [fin_sum_eq_list_sum w.2 hlen, hsum]
  · rw [fin_lcm_eq_foldl_lcm w.2 hlen, hlcm, prodRun_eq]

private def checkWitnessTable (k : ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | cur, w :: rest => checkWitnessRow k cur w && checkWitnessTable k (cur + 1) rest

private lemma sumWithLcm_of_witnessTable (k : ℕ) :
    ∀ (cur : ℕ) (rows : List (ℕ × List ℕ)),
      checkWitnessTable k cur rows = true →
      ∀ n, cur ≤ n → n < cur + rows.length → sumWithLcm k n
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | cur, w :: rest, h, n, hlo, hhi => by
    simp only [checkWitnessTable, Bool.and_eq_true] at h
    by_cases heq : n = cur
    · subst heq; exact sumWithLcm_of_witnessRow h.1
    · exact sumWithLcm_of_witnessTable k (cur + 1) rest h.2 n (by omega)
        (by simp only [List.length_cons] at hhi; omega)

private def prodEraseListGo (r i : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | j' + 1, acc => prodEraseListGo r i j' (if j' == i then acc else acc * (r + j'))

private def prodEraseList (r k i : ℕ) : ℕ := prodEraseListGo r i k 1

private lemma prodEraseListGo_eq (r i : ℕ) :
    ∀ m acc, prodEraseListGo r i m acc = acc * ∏ j ∈ Finset.range m with j ≠ i, (r + j)
  | 0, acc => by simp [prodEraseListGo]
  | m + 1, acc => by
    unfold prodEraseListGo
    rw [prodEraseListGo_eq r i m, Finset.range_add_one, Finset.filter_insert]
    by_cases hm : m = i
    · subst hm; simp
    · have hbeq : (m == i) = false := beq_eq_false_iff_ne.mpr hm
      have hmem : m ∉ ({j ∈ Finset.range m | j ≠ i}) := by simp
      rw [if_neg (by simp [hbeq]), if_pos hm, Finset.prod_insert hmem]
      ring

private lemma prodEraseList_eq (r k : ℕ) (i : Fin k) :
    prodEraseList r k i.val = ∏ j ∈ univ.erase i, (r + j.val) := by
  unfold prodEraseList
  rw [prodEraseListGo_eq, one_mul]
  symm
  apply Finset.prod_nbij (fun j : Fin k => j.val)
  · intro j hj
    simp only [mem_erase, mem_univ, and_true] at hj
    simp only [mem_filter, mem_range]
    exact ⟨j.isLt, fun h => hj (Fin.ext h)⟩
  · intro j1 _ j2 _ h; exact Fin.ext h
  · intro m hm
    simp only [Finset.mem_coe, mem_filter, mem_range] at hm
    exact ⟨⟨m, hm.1⟩, by simp only [Finset.mem_coe, mem_erase, mem_univ, and_true]; exact fun h => hm.2 (congrArg Fin.val h), rfl⟩
  · intro _ _; rfl

private def smallPrimes (k : ℕ) : List ℕ :=
  [2, 3, 5, 7].filter (fun p => p ≤ k - 1)

private lemma mem_smallPrimes {k p : ℕ} (hk : k ≤ 9) (hp : p.Prime) (hpk : p ≤ k - 1) :
    p ∈ smallPrimes k := by
  dsimp only [smallPrimes]
  rw [List.mem_filter]
  refine ⟨?_, decide_eq_true hpk⟩
  have hp8 : p ≤ 8 := by omega
  interval_cases p <;> first | exact absurd hp (by decide) | simp

private def weightedSum : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, a :: rest => i * a + weightedSum (i + 1) rest

private lemma weightedSum_eq_aux :
    ∀ (L : List ℕ) (off : ℕ),
      weightedSum off L = ∑ j : Fin L.length, (off + j.val) * L[j.val]
  | [], _ => by simp [weightedSum]
  | a :: rest, off => by
    simp only [weightedSum, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, add_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1
    rw [weightedSum_eq_aux rest (off + 1)]
    apply Finset.sum_congr rfl
    intro j _
    ring

private lemma fin_weightedSum_eq {k : ℕ} (L : List ℕ) (hlen : L.length = k) :
    (∑ i : Fin k, i.val * L[i.val]'(by omega)) = weightedSum 0 L := by
  subst hlen
  rw [weightedSum_eq_aux L 0]
  apply Finset.sum_congr rfl
  intro j _
  simp

private structure RayRow where
  S : ℕ
  B : ℕ
  D : ℕ
  e : ℕ
  mask : ℕ
  a : List ℕ

private def chkDivAux (k r : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, ai :: rest => (prodEraseList r k i % ai == 0) && chkDivAux k r (i + 1) rest

private def chkPrimeAux (k r p : ℕ) : ℕ → List ℕ → Bool
  | _, [] => false
  | i, ai :: rest => (prodEraseList r k i % (p * ai) != 0) || chkPrimeAux k r p (i + 1) rest

private def checkRayAt (k : ℕ) (a : List ℕ) (r : ℕ) : Bool :=
  chkDivAux k r 0 a && (smallPrimes k).all (fun p => chkPrimeAux k r p 0 a)

private lemma chkDivAux_sound (k r : ℕ) :
    ∀ (off : ℕ) (xs : List ℕ),
      chkDivAux k r off xs = true →
      ∀ (j : Fin xs.length), xs[j.val] ∣ prodEraseList r k (off + j.val)
  | _, [], _, j => Fin.elim0 j
  | off, ai :: rest, h, j => by
    simp only [chkDivAux, Bool.and_eq_true, beq_iff_eq] at h
    refine Fin.cases ?_ ?_ j
    · simpa using Nat.dvd_of_mod_eq_zero h.1
    · intro j'
      have ih := chkDivAux_sound k r (off + 1) rest h.2 j'
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih

private lemma chkPrimeAux_sound (k r p : ℕ) :
    ∀ (off : ℕ) (xs : List ℕ),
      chkPrimeAux k r p off xs = true →
      ∃ (j : Fin xs.length), ¬ (p * xs[j.val] ∣ prodEraseList r k (off + j.val))
  | _, [], h => by simp [chkPrimeAux] at h
  | off, ai :: rest, h => by
    simp only [chkPrimeAux, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h1 | h2
    · refine ⟨⟨0, by simp⟩, ?_⟩
      intro hd
      exact h1 (by simpa using Nat.mod_eq_zero_of_dvd hd)
    · obtain ⟨j', hj'⟩ := chkPrimeAux_sound k r p (off + 1) rest h2
      refine ⟨j'.succ, ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1] using hj'

private def checkRayD (k D e mask : ℕ) (a : List ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let r := rem + 1
    (if mask.testBit (r % e) then checkRayAt k a r else true) && checkRayD k D e mask a rem

private lemma checkRayD_sound (k D e mask : ℕ) (a : List ℕ) :
    ∀ m, checkRayD k D e mask a m = true →
      ∀ r, 1 ≤ r → r ≤ m → mask.testBit (r % e) = true → checkRayAt k a r = true
  | 0, _, r, h1, h2, _ => by omega
  | m + 1, h, r, h1, h2, hbit => by
    simp only [checkRayD, Bool.and_eq_true] at h
    by_cases heq : r = m + 1
    · subst heq
      have h1' := h.1
      rw [if_pos hbit] at h1'
      exact h1'
    · exact checkRayD_sound k D e mask a m h.2 r h1 (by omega) hbit

private def checkRayRow (k M : ℕ) (row : RayRow) : Bool :=
  (row.a.length == k) && listAllPos row.a &&
  (row.a.sum == row.S) && (weightedSum 0 row.a == row.B) &&
  (0 < row.D) && (0 < row.e) && (row.D % row.e == 0) &&
  (M % (row.S * row.e) == 0) &&
  row.a.all (fun ai => row.D % ai == 0) &&
  (smallPrimes k).all (fun p => row.a.all (fun ai => row.D % (p * ai) == 0)) &&
  checkRayD k row.D row.e row.mask row.a row.D

private lemma sumWithLcm_of_rayRow {k M : ℕ} (hk : 0 < k) (hk9 : k ≤ 9)
    {row : RayRow} (hrow : checkRayRow k M row = true)
    {r : ℕ} (hr : 0 < r) (hbit : row.mask.testBit (r % row.e) = true) :
    sumWithLcm k (row.S * r + row.B) := by
  dsimp only [checkRayRow] at hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hrow
  rcases hrow with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlen, hpos⟩, hS⟩, hB⟩, hDpos⟩, hepos⟩, heD⟩, hSeM⟩, haD⟩, hpaD⟩, hchkD⟩
  let a : Fin k → ℕ := fun i => row.a[i.val]'(by omega)
  let r0 := (r - 1) % row.D + 1
  have hr0_lo : 1 ≤ r0 := by omega
  have hr0_hi : r0 ≤ row.D := by
    have := Nat.mod_lt (r - 1) hDpos; omega
  have heq_mod : r0 ≡ r [MOD row.D] := by
    have h1 : (r - 1) % row.D ≡ r - 1 [MOD row.D] := Nat.mod_modEq (r - 1) row.D
    have h2 := h1.add_right 1
    rwa [Nat.sub_add_cancel hr] at h2
  have he_dvd_D : row.e ∣ row.D := Nat.dvd_of_mod_eq_zero heD
  have hr0_e : r0 % row.e = r % row.e := heq_mod.of_dvd he_dvd_D
  have hat := checkRayD_sound k row.D row.e row.mask row.a row.D hchkD r0 hr0_lo hr0_hi (hr0_e ▸ hbit)
  dsimp only [checkRayAt] at hat
  simp only [Bool.and_eq_true, List.all_eq_true] at hat
  refine ⟨r, hr, fun i => a i * (r + i.val), ?_, ?_, ?_⟩
  · intro i
    exact Nat.mul_pos (listAllPos_sound row.a hpos _ (List.getElem_mem _)) (by omega)
  · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      show ∀ i : Fin k, a i * i.val = i.val * a i from fun i => mul_comm _ _]
    rw [fin_sum_eq_list_sum row.a hlen, hS, fin_weightedSum_eq row.a hlen, hB]
  · apply lift_local hk hr heq_mod a
    · intro i; exact Nat.dvd_of_mod_eq_zero (haD _ (List.getElem_mem _))
    · intro p hp hpk i
      exact Nat.dvd_of_mod_eq_zero (hpaD p (mem_smallPrimes hk9 hp hpk) _ (List.getElem_mem _))
    · intro i
      have h1 := chkDivAux_sound k r0 0 row.a hat.1 ⟨i.val, by omega⟩
      simpa [a, prodEraseList_eq] using h1
    · intro p hp hpk
      obtain ⟨j, hj⟩ := chkPrimeAux_sound k r0 p 0 row.a (hat.2 p (mem_smallPrimes hk9 hp hpk))
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      have hpe := prodEraseList_eq r0 k ⟨j.val, by omega⟩
      simpa [a, hpe] using hj

private def checkRayCovAux (M B0 : ℕ) (rows : BTree RayRow) (depth : ℕ) : ℕ → List ℕ → Bool
  | j, [] => j == M
  | j, idx :: rest =>
    let row := treeGet depth idx rows
    let n0 := B0 + j
    let r0 := (n0 - row.B) / row.S
    (0 < r0) && (row.S * r0 + row.B == n0) && row.mask.testBit (r0 % row.e) &&
      checkRayCovAux M B0 rows depth (j + 1) rest

private lemma checkRayCovAux_sound (M B0 : ℕ) (rows : BTree RayRow) (depth : ℕ) :
    ∀ (j : ℕ) (pick : List ℕ),
      checkRayCovAux M B0 rows depth j pick = true →
      ∀ m, j ≤ m → m < M →
        ∃ idx, let row := treeGet depth idx rows
          let n0 := B0 + m
          let r0 := (n0 - row.B) / row.S
          0 < r0 ∧ row.S * r0 + row.B = n0 ∧ row.mask.testBit (r0 % row.e) = true
  | j, [], h, m, hjm, hmM => by
    simp only [checkRayCovAux, beq_iff_eq] at h; omega
  | j, idx :: rest, h, m, hjm, hmM => by
    simp only [checkRayCovAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_cases heq : m = j
    · subst heq
      exact ⟨idx, h.1.1.1, h.1.1.2, h.1.2⟩
    · exact checkRayCovAux_sound M B0 rows depth (j + 1) rest h.2 m (by omega) hmM

private lemma sumWithLcm_of_rayCover {k M B0 depth : ℕ} (hk : 0 < k) (hk9 : k ≤ 9) (hM : 0 < M)
    (rows : List RayRow) (pick : List ℕ) (dflt : RayRow)
    (hdflt : checkRayRow k M dflt = true)
    (hrows : rows.all (checkRayRow k M) = true)
    (hcov : checkRayCovAux M B0 (mkTree dflt depth rows).1 depth 0 pick = true) :
    ∀ n, B0 ≤ n → sumWithLcm k n := by
  have hall : (mkTree dflt depth rows).1.All (fun row => checkRayRow k M row = true) :=
    (mkTree_all (fun row => checkRayRow k M row = true) dflt hdflt depth rows
      (List.all_eq_true.mp hrows)).1
  intro n hn
  let j := (n - B0) % M
  let q := (n - B0) / M
  have hjM : j < M := Nat.mod_lt _ hM
  obtain ⟨idx, hr0, hsum0, hbit0⟩ :=
    checkRayCovAux_sound M B0 (mkTree dflt depth rows).1 depth 0 pick hcov j (Nat.zero_le _) hjM
  let row := treeGet depth idx (mkTree dflt depth rows).1
  have hrow : checkRayRow k M row = true := treeGet_all _ depth idx _ hall
  have hSeM : row.S * row.e ∣ M := by
    dsimp only [checkRayRow] at hrow
    simp only [Bool.and_eq_true, beq_iff_eq] at hrow
    exact Nat.dvd_of_mod_eq_zero hrow.1.1.1.2
  obtain ⟨v, hv⟩ := hSeM
  let r0 := (B0 + j - row.B) / row.S
  have hr0' : 0 < r0 := hr0
  have hsum0' : row.S * r0 + row.B = B0 + j := hsum0
  have hbit0' : row.mask.testBit (r0 % row.e) = true := hbit0
  let r := r0 + row.e * (v * q)
  have hre : r % row.e = r0 % row.e := by
    dsimp only [r]
    rw [Nat.add_mul_mod_self_left]
  have hrep := sumWithLcm_of_rayRow hk hk9 hrow (r := r) (by dsimp only [r]; omega) (hre ▸ hbit0')
  have hneq : row.S * r + row.B = n := by
    have hsplit : n = B0 + j + M * q := by
      have := Nat.mod_add_div (n - B0) M
      dsimp only [j, q]; omega
    calc row.S * r + row.B
        = row.S * r0 + row.B + row.S * row.e * v * q := by dsimp only [r]; ring
      _ = B0 + j + M * q := by rw [hsum0', ← hv]
      _ = n := hsplit.symm
  rwa [hneq] at hrep

/- ============================================================
   Section G: Bridges from combine3 to HasMomentWitness for k = 6, 7, 8, 9
   ============================================================ -/

private lemma valid3_to_witness6 {S : ℕ} {req : Fin 6 → ℕ} {B : ℕ}
    (h : Valid3Comb S 2 4
      (ValidG2 (slotCap 6 0) (req 0) (slotCap 6 1) (req 1))
      (ValidG2 (slotCap 6 2) (req 2) (slotCap 6 3) (req 3))
      (ValidG2 (slotCap 6 4) (req 4) (slotCap 6 5) (req 5)) B) :
    HasMomentWitness 6 S req B := by
  obtain ⟨u, v, w, b0, b1, b2, huvw,
    ⟨a0, a1, hp0, hd0, hr0, hp1, hd1, hr1, hu, rfl⟩,
    ⟨a2, a3, hp2, hd2, hr2, hp3, hd3, hr3, hv, rfl⟩,
    ⟨a4, a5, hp4, hd4, hr4, hp5, hd5, hr5, hw, rfl⟩, hB⟩ := h
  refine ⟨![a0, a1, a2, a3, a4, a5], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hp0, hd0, hr0⟩
    · exact ⟨hp1, hd1, hr1⟩
    · exact ⟨hp2, hd2, hr2⟩
    · exact ⟨hp3, hd3, hr3⟩
    · exact ⟨hp4, hd4, hr4⟩
    · exact ⟨hp5, hd5, hr5⟩
  · simp [Fin.sum_univ_six]; omega
  · simp [Fin.sum_univ_six]; omega

private lemma valid3_to_witness7 {S : ℕ} {req : Fin 7 → ℕ} {B : ℕ}
    (h : Valid3Comb S 2 4
      (ValidG2 (slotCap 7 0) (req 0) (slotCap 7 1) (req 1))
      (ValidG2 (slotCap 7 2) (req 2) (slotCap 7 3) (req 3))
      (ValidG3 (slotCap 7 4) (req 4) (slotCap 7 5) (req 5) (slotCap 7 6) (req 6)) B) :
    HasMomentWitness 7 S req B := by
  obtain ⟨u, v, w, b0, b1, b2, huvw,
    ⟨a0, a1, hp0, hd0, hr0, hp1, hd1, hr1, hu, rfl⟩,
    ⟨a2, a3, hp2, hd2, hr2, hp3, hd3, hr3, hv, rfl⟩,
    ⟨a4, a5, a6, hp4, hd4, hr4, hp5, hd5, hr5, hp6, hd6, hr6, hw, rfl⟩, hB⟩ := h
  refine ⟨![a0, a1, a2, a3, a4, a5, a6], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hp0, hd0, hr0⟩
    · exact ⟨hp1, hd1, hr1⟩
    · exact ⟨hp2, hd2, hr2⟩
    · exact ⟨hp3, hd3, hr3⟩
    · exact ⟨hp4, hd4, hr4⟩
    · exact ⟨hp5, hd5, hr5⟩
    · exact ⟨hp6, hd6, hr6⟩
  · simp [Fin.sum_univ_seven]; omega
  · simp [Fin.sum_univ_seven]; omega

private lemma valid3_to_witness8 {S : ℕ} {req : Fin 8 → ℕ} {B : ℕ}
    (h : Valid3Comb S 3 5
      (ValidG3 (slotCap 8 0) (req 0) (slotCap 8 1) (req 1) (slotCap 8 2) (req 2))
      (ValidG2 (slotCap 8 3) (req 3) (slotCap 8 4) (req 4))
      (ValidG3 (slotCap 8 5) (req 5) (slotCap 8 6) (req 6) (slotCap 8 7) (req 7)) B) :
    HasMomentWitness 8 S req B := by
  obtain ⟨u, v, w, b0, b1, b2, huvw,
    ⟨a0, a1, a2, hp0, hd0, hr0, hp1, hd1, hr1, hp2, hd2, hr2, hu, rfl⟩,
    ⟨a3, a4, hp3, hd3, hr3, hp4, hd4, hr4, hv, rfl⟩,
    ⟨a5, a6, a7, hp5, hd5, hr5, hp6, hd6, hr6, hp7, hd7, hr7, hw, rfl⟩, hB⟩ := h
  refine ⟨![a0, a1, a2, a3, a4, a5, a6, a7], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hp0, hd0, hr0⟩
    · exact ⟨hp1, hd1, hr1⟩
    · exact ⟨hp2, hd2, hr2⟩
    · exact ⟨hp3, hd3, hr3⟩
    · exact ⟨hp4, hd4, hr4⟩
    · exact ⟨hp5, hd5, hr5⟩
    · exact ⟨hp6, hd6, hr6⟩
    · exact ⟨hp7, hd7, hr7⟩
  · simp [Fin.sum_univ_eight]; omega
  · simp [Fin.sum_univ_eight]; omega

private lemma valid3_to_witness9 {S : ℕ} {req : Fin 9 → ℕ} {B : ℕ}
    (h : Valid3Comb S 3 6
      (ValidG3 (slotCap 9 0) (req 0) (slotCap 9 1) (req 1) (slotCap 9 2) (req 2))
      (ValidG3 (slotCap 9 3) (req 3) (slotCap 9 4) (req 4) (slotCap 9 5) (req 5))
      (ValidG3 (slotCap 9 6) (req 6) (slotCap 9 7) (req 7) (slotCap 9 8) (req 8)) B) :
    HasMomentWitness 9 S req B := by
  obtain ⟨u, v, w, b0, b1, b2, huvw,
    ⟨a0, a1, a2, hp0, hd0, hr0, hp1, hd1, hr1, hp2, hd2, hr2, hu, rfl⟩,
    ⟨a3, a4, a5, hp3, hd3, hr3, hp4, hd4, hr4, hp5, hd5, hr5, hv, rfl⟩,
    ⟨a6, a7, a8, hp6, hd6, hr6, hp7, hd7, hr7, hp8, hd8, hr8, hw, rfl⟩, hB⟩ := h
  refine ⟨![a0, a1, a2, a3, a4, a5, a6, a7, a8], ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨hp0, hd0, hr0⟩
    · exact ⟨hp1, hd1, hr1⟩
    · exact ⟨hp2, hd2, hr2⟩
    · exact ⟨hp3, hd3, hr3⟩
    · exact ⟨hp4, hd4, hr4⟩
    · exact ⟨hp5, hd5, hr5⟩
    · exact ⟨hp6, hd6, hr6⟩
    · exact ⟨hp7, hd7, hr7⟩
    · exact ⟨hp8, hd8, hr8⟩
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.sum_univ_succ]; omega

private def evalPoly6 (M S du dv dw : ℕ) (req : Fin 6 → ℕ)
    (uD vD wD : List (ℕ × List ℕ)) (gU : List (ℕ × List ℕ)) : Option (ℕ × ℕ) :=
  match evalAllG2 M (slotCap 6 0) (req 0) (slotCap 6 1) (req 1) uD,
        evalAllG2 M (slotCap 6 2) (req 2) (slotCap 6 3) (req 3) vD,
        evalAllG2 M (slotCap 6 4) (req 4) (slotCap 6 5) (req 5) wD with
  | some lU, some lV, some lW =>
    let tU := (mkTree (0, 0, 0) du lU).1
    let tV := (mkTree (0, 0, 0) dv lV).1
    let tW := (mkTree (0, 0, 0) dw lW).1
    combine3 M S 2 4 du dv dw tU tV tW gU 0 0
  | _, _, _ => none

private lemma evalPoly6_sound {M S du dv dw P C : ℕ} {req : Fin 6 → ℕ}
    {uD vD wD : List (ℕ × List ℕ)} {gU : List (ℕ × List ℕ)}
    (h : evalPoly6 M S du dv dw req uD vD wD gU = some (P, C)) :
    IsValidPoly M P C (HasMomentWitness 6 S req) := by
  unfold evalPoly6 at h
  cases hU : evalAllG2 M (slotCap 6 0) (req 0) (slotCap 6 1) (req 1) uD with
  | none => simp [hU] at h
  | some lU =>
    cases hV : evalAllG2 M (slotCap 6 2) (req 2) (slotCap 6 3) (req 3) vD with
    | none => simp [hU, hV] at h
    | some lV =>
      cases hW : evalAllG2 M (slotCap 6 4) (req 4) (slotCap 6 5) (req 5) wD with
      | none => simp [hU, hV, hW] at h
      | some lW =>
        simp only [hU, hV, hW] at h
        have htU := (mkTree_all _ (0, 0, 0) IsValidPoly.zero du lU (evalAllG2_sound _ _ _ _ _ uD lU hU)).1
        have htV := (mkTree_all _ (0, 0, 0) IsValidPoly.zero dv lV (evalAllG2_sound _ _ _ _ _ vD lV hV)).1
        have htW := (mkTree_all _ (0, 0, 0) IsValidPoly.zero dw lW (evalAllG2_sound _ _ _ _ _ wD lW hW)).1
        exact (combine3_sound htU htV htW gU 0 0 P C IsValidPoly.zero h).mono (fun _ => valid3_to_witness6)

private def evalPoly7 (M S du dv dw : ℕ) (req : Fin 7 → ℕ)
    (uD vD wD : List (ℕ × List ℕ)) (gU : List (ℕ × List ℕ)) : Option (ℕ × ℕ) :=
  match evalAllG2 M (slotCap 7 0) (req 0) (slotCap 7 1) (req 1) uD,
        evalAllG2 M (slotCap 7 2) (req 2) (slotCap 7 3) (req 3) vD,
        evalAllG3 M (slotCap 7 4) (req 4) (slotCap 7 5) (req 5) (slotCap 7 6) (req 6) wD with
  | some lU, some lV, some lW =>
    let tU := (mkTree (0, 0, 0) du lU).1
    let tV := (mkTree (0, 0, 0) dv lV).1
    let tW := (mkTree (0, 0, 0) dw lW).1
    combine3 M S 2 4 du dv dw tU tV tW gU 0 0
  | _, _, _ => none

private lemma evalPoly7_sound {M S du dv dw P C : ℕ} {req : Fin 7 → ℕ}
    {uD vD wD : List (ℕ × List ℕ)} {gU : List (ℕ × List ℕ)}
    (h : evalPoly7 M S du dv dw req uD vD wD gU = some (P, C)) :
    IsValidPoly M P C (HasMomentWitness 7 S req) := by
  unfold evalPoly7 at h
  cases hU : evalAllG2 M (slotCap 7 0) (req 0) (slotCap 7 1) (req 1) uD with
  | none => simp [hU] at h
  | some lU =>
    cases hV : evalAllG2 M (slotCap 7 2) (req 2) (slotCap 7 3) (req 3) vD with
    | none => simp [hU, hV] at h
    | some lV =>
      cases hW : evalAllG3 M (slotCap 7 4) (req 4) (slotCap 7 5) (req 5) (slotCap 7 6) (req 6) wD with
      | none => simp [hU, hV, hW] at h
      | some lW =>
        simp only [hU, hV, hW] at h
        have htU := (mkTree_all _ (0, 0, 0) IsValidPoly.zero du lU (evalAllG2_sound _ _ _ _ _ uD lU hU)).1
        have htV := (mkTree_all _ (0, 0, 0) IsValidPoly.zero dv lV (evalAllG2_sound _ _ _ _ _ vD lV hV)).1
        have htW := (mkTree_all _ (0, 0, 0) IsValidPoly.zero dw lW (evalAllG3_sound _ _ _ _ _ _ _ wD lW hW)).1
        exact (combine3_sound htU htV htW gU 0 0 P C IsValidPoly.zero h).mono (fun _ => valid3_to_witness7)

private def evalPoly8 (M S du dv dw : ℕ) (req : Fin 8 → ℕ)
    (uD vD wD : List (ℕ × List ℕ)) (gU : List (ℕ × List ℕ)) : Option (ℕ × ℕ) :=
  match evalAllG3 M (slotCap 8 0) (req 0) (slotCap 8 1) (req 1) (slotCap 8 2) (req 2) uD,
        evalAllG2 M (slotCap 8 3) (req 3) (slotCap 8 4) (req 4) vD,
        evalAllG3 M (slotCap 8 5) (req 5) (slotCap 8 6) (req 6) (slotCap 8 7) (req 7) wD with
  | some lU, some lV, some lW =>
    let tU := (mkTree (0, 0, 0) du lU).1
    let tV := (mkTree (0, 0, 0) dv lV).1
    let tW := (mkTree (0, 0, 0) dw lW).1
    combine3 M S 3 5 du dv dw tU tV tW gU 0 0
  | _, _, _ => none

private lemma evalPoly8_sound {M S du dv dw P C : ℕ} {req : Fin 8 → ℕ}
    {uD vD wD : List (ℕ × List ℕ)} {gU : List (ℕ × List ℕ)}
    (h : evalPoly8 M S du dv dw req uD vD wD gU = some (P, C)) :
    IsValidPoly M P C (HasMomentWitness 8 S req) := by
  unfold evalPoly8 at h
  cases hU : evalAllG3 M (slotCap 8 0) (req 0) (slotCap 8 1) (req 1) (slotCap 8 2) (req 2) uD with
  | none => simp [hU] at h
  | some lU =>
    cases hV : evalAllG2 M (slotCap 8 3) (req 3) (slotCap 8 4) (req 4) vD with
    | none => simp [hU, hV] at h
    | some lV =>
      cases hW : evalAllG3 M (slotCap 8 5) (req 5) (slotCap 8 6) (req 6) (slotCap 8 7) (req 7) wD with
      | none => simp [hU, hV, hW] at h
      | some lW =>
        simp only [hU, hV, hW] at h
        have htU := (mkTree_all _ (0, 0, 0) IsValidPoly.zero du lU (evalAllG3_sound _ _ _ _ _ _ _ uD lU hU)).1
        have htV := (mkTree_all _ (0, 0, 0) IsValidPoly.zero dv lV (evalAllG2_sound _ _ _ _ _ vD lV hV)).1
        have htW := (mkTree_all _ (0, 0, 0) IsValidPoly.zero dw lW (evalAllG3_sound _ _ _ _ _ _ _ wD lW hW)).1
        exact (combine3_sound htU htV htW gU 0 0 P C IsValidPoly.zero h).mono (fun _ => valid3_to_witness8)

private def evalPoly9 (M S du dv dw : ℕ) (req : Fin 9 → ℕ)
    (uD vD wD : List (ℕ × List ℕ)) (gU : List (ℕ × List ℕ)) : Option (ℕ × ℕ) :=
  match evalAllG3 M (slotCap 9 0) (req 0) (slotCap 9 1) (req 1) (slotCap 9 2) (req 2) uD,
        evalAllG3 M (slotCap 9 3) (req 3) (slotCap 9 4) (req 4) (slotCap 9 5) (req 5) vD,
        evalAllG3 M (slotCap 9 6) (req 6) (slotCap 9 7) (req 7) (slotCap 9 8) (req 8) wD with
  | some lU, some lV, some lW =>
    let tU := (mkTree (0, 0, 0) du lU).1
    let tV := (mkTree (0, 0, 0) dv lV).1
    let tW := (mkTree (0, 0, 0) dw lW).1
    combine3 M S 3 6 du dv dw tU tV tW gU 0 0
  | _, _, _ => none

private lemma evalPoly9_sound {M S du dv dw P C : ℕ} {req : Fin 9 → ℕ}
    {uD vD wD : List (ℕ × List ℕ)} {gU : List (ℕ × List ℕ)}
    (h : evalPoly9 M S du dv dw req uD vD wD gU = some (P, C)) :
    IsValidPoly M P C (HasMomentWitness 9 S req) := by
  unfold evalPoly9 at h
  cases hU : evalAllG3 M (slotCap 9 0) (req 0) (slotCap 9 1) (req 1) (slotCap 9 2) (req 2) uD with
  | none => simp [hU] at h
  | some lU =>
    cases hV : evalAllG3 M (slotCap 9 3) (req 3) (slotCap 9 4) (req 4) (slotCap 9 5) (req 5) vD with
    | none => simp [hU, hV] at h
    | some lV =>
      cases hW : evalAllG3 M (slotCap 9 6) (req 6) (slotCap 9 7) (req 7) (slotCap 9 8) (req 8) wD with
      | none => simp [hU, hV, hW] at h
      | some lW =>
        simp only [hU, hV, hW] at h
        have htU := (mkTree_all _ (0, 0, 0) IsValidPoly.zero du lU (evalAllG3_sound _ _ _ _ _ _ _ uD lU hU)).1
        have htV := (mkTree_all _ (0, 0, 0) IsValidPoly.zero dv lV (evalAllG3_sound _ _ _ _ _ _ _ vD lV hV)).1
        have htW := (mkTree_all _ (0, 0, 0) IsValidPoly.zero dw lW (evalAllG3_sound _ _ _ _ _ _ _ wD lW hW)).1
        exact (combine3_sound htU htV htW gU 0 0 P C IsValidPoly.zero h).mono (fun _ => valid3_to_witness9)

private def checkCertOption (M lo len : ℕ) (opt : Option (ℕ × ℕ)) : Bool :=
  match opt with
  | none => false
  | some (P, C) => (C < M) && checkInterval16 M lo len P

private lemma checkCertOption_sound {M lo len : ℕ} {Valid : ℕ → Prop} {opt : Option (ℕ × ℕ)}
    (hsound : ∀ P C, opt = some (P, C) → IsValidPoly M P C Valid)
    (hchk : checkCertOption M lo len opt = true) :
    ∀ B, lo ≤ B → B < lo + len → Valid B := by
  cases hopt : opt with
  | none => simp [checkCertOption, hopt] at hchk
  | some pc =>
    simp only [checkCertOption, hopt, Bool.and_eq_true, decide_eq_true_eq] at hchk
    intro B hlo hhi
    exact (hsound pc.1 pc.2 hopt).extract hchk.1 (checkInterval16_sound hchk.2 B hlo hhi)

private def checkPairOption (M S c1 c2 : ℕ) (opt1 opt2 : Option (ℕ × ℕ)) : Bool :=
  match opt1, opt2 with
  | some (P1, C1), some (P2, C2) =>
    (C1 + C2 < M) && checkInterval16 M ((c1 + c2) * S) S (P1 * M ^ (c2 * S) + P2 * M ^ (c1 * S))
  | _, _ => false

private lemma checkPairOption_sound {M S c1 c2 : ℕ} {V1 V2 : ℕ → Prop}
    {opt1 opt2 : Option (ℕ × ℕ)}
    (hs1 : ∀ P C, opt1 = some (P, C) → IsValidPoly M P C V1)
    (hs2 : ∀ P C, opt2 = some (P, C) → IsValidPoly M P C V2)
    (hchk : checkPairOption M S c1 c2 opt1 opt2 = true) :
    ∀ m < S, V1 (c1 * S + m) ∨ V2 (c2 * S + m) := by
  cases h1 : opt1 with
  | none => simp [checkPairOption, h1] at hchk
  | some pc1 =>
    cases h2 : opt2 with
    | none => simp [checkPairOption, h1, h2] at hchk
    | some pc2 =>
      simp only [checkPairOption, h1, h2, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hv1 := (hs1 pc1.1 pc1.2 h1).shift (sh := c2 * S)
      have hv2 := (hs2 pc2.1 pc2.2 h2).shift (sh := c1 * S)
      have hcomb := hv1.add hv2
      intro m hm
      have hres := hcomb.extract hchk.1
        (checkInterval16_sound hchk.2 ((c1 + c2) * S + m) (by omega) (by omega))
      rcases hres with ⟨b1, hb1, heq⟩ | ⟨b2, hb2, heq⟩
      · left; rwa [show c1 * S + m = b1 by nlinarith]
      · right; rwa [show c2 * S + m = b2 by nlinarith]

private lemma sumWithLcm_of_single_direct {k S Q c m lo len : ℕ} {creq : Fin k → ℕ}
    (hk6 : 6 ≤ k) (hk9 : k ≤ 9) (hQ : k ≤ Q) (hc : c < k) (hm : m < S)
    (hreq_eq : ∀ i : Fin k, cleanReq k ((Q - c) % 120) i.val = creq i)
    (hlo : lo ≤ c * S) (hhi : c * S + S ≤ lo + len)
    (hcert : ∀ B, lo ≤ B → B < lo + len → HasMomentWitness k S creq B) :
    sumWithLcm k (Q * S + m) := by
  have hw := hcert (c * S + m) (by omega) (by omega)
  exact sumWithLcm_of_moment_witness hk6 hk9 hQ hc (by simpa [hreq_eq] using hw)

private lemma sumWithLcm_of_single_mirror {k S Q c m lo len : ℕ} {creq : Fin k → ℕ}
    (hk6 : 6 ≤ k) (hk9 : k ≤ 9) (hQ : k ≤ Q) (hc : c < k - 1) (hm : m < S)
    (hreq_eq : ∀ i : Fin k, cleanReq k ((Q - c) % 120) i.val = creq (Fin.rev i))
    (hlo : lo ≤ (k - 1) * S - (c * S + S - 1))
    (hhi : (k - 1) * S - c * S < lo + len)
    (hcert : ∀ B, lo ≤ B → B < lo + len → HasMomentWitness k S creq B) :
    sumWithLcm k (Q * S + m) := by
  have hcs : c * S + S ≤ (k - 1) * S := by
    have : (c + 1) * S ≤ (k - 1) * S := Nat.mul_le_mul_right S (by omega)
    linarith
  have hB_le : c * S + m ≤ (k - 1) * S := by omega
  let B' := (k - 1) * S - (c * S + m)
  have hB'_lo : lo ≤ B' := by dsimp only [B']; omega
  have hB'_hi : B' < lo + len := by dsimp only [B']; omega
  have hw := moment_witness_mirror (show B' ≤ (k - 1) * S by dsimp only [B']; omega)
    (hcert B' hB'_lo hB'_hi)
  have hsub : (k - 1) * S - B' = c * S + m := by dsimp only [B']; omega
  rw [hsub] at hw
  exact sumWithLcm_of_moment_witness (c := c) hk6 hk9 hQ (by omega) (by simpa [hreq_eq] using hw)

private lemma treeGet_mkTree_eq {α : Type} (d : α) :
    ∀ (depth : ℕ) (xs : List α) (idx : ℕ), idx < 2 ^ depth → (hlen : idx < xs.length) →
      treeGet depth idx (mkTree d depth xs).1 = xs[idx]'hlen
  | 0, [], 0, _, hlen => by simp at hlen
  | 0, x :: _, 0, _, _ => rfl
  | 0, _, idx + 1, hlt, _ => by simp at hlt
  | depth + 1, xs, idx, hlt, hlen => by
    have hsplit : ∀ (d0 : ℕ) (ys : List α), (mkTree d d0 ys).2 = ys.drop (2 ^ d0) := by
      intro d0; induction d0 with
      | zero => intro ys; cases ys <;> simp [mkTree]
      | succ d' ih =>
        intro ys
        simp only [mkTree, ih, List.drop_drop]
        congr 1; ring
    dsimp only [mkTree, treeGet]
    split_ifs with hleft
    · exact treeGet_mkTree_eq d depth xs idx hleft hlen
    · rw [hsplit depth xs]
      have hsub_lt : idx - 2 ^ depth < 2 ^ depth := by rw [pow_succ] at hlt; omega
      have hsub_len : idx - 2 ^ depth < (xs.drop (2 ^ depth)).length := by
        simp only [List.length_drop]; omega
      have ih := treeGet_mkTree_eq d depth (xs.drop (2 ^ depth)) (idx - 2 ^ depth) hsub_lt hsub_len
      rw [ih, List.getElem_drop]
      congr 1; omega


/- Case k = 3 (N = 6, B0 = 25, M = 480, 14 rays) -/

private def k3_small : List (ℕ × List ℕ) := [(1,[2,3,1]),(1,[2,3,2]),(1,[2,3,3]),(1,[1,2,6]),(1,[1,3,6]),(1,[2,3,6]),(2,[8,3,1]),(2,[8,3,2]),(2,[8,3,3]),(2,[8,3,4]),(4,[8,3,5]),(2,[8,3,6]),(1,[6,6,6]),(2,[8,3,8]),(2,[6,6,8]),(2,[1,8,12]),(2,[2,8,12]),(2,[8,3,12]),(7,[8,9,7])]
private def k3_rows : List RayRow := [⟨5,5,4,1,1,[2,1,2]⟩,⟨4,5,4,4,14,[1,1,2]⟩,⟨4,3,4,4,11,[2,1,1]⟩,⟨3,3,2,2,2,[1,1,1]⟩,⟨5,7,6,6,40,[1,1,3]⟩,⟨5,3,6,6,34,[3,1,1]⟩,⟨5,6,4,4,4,[1,2,2]⟩,⟨5,4,4,4,1,[2,2,1]⟩,⟨8,13,12,12,2668,[1,1,6]⟩,⟨10,14,12,6,5,[2,2,6]⟩,⟨8,3,12,12,2482,[6,1,1]⟩,⟨10,6,12,6,20,[6,2,2]⟩,⟨6,9,8,8,152,[1,1,4]⟩,⟨6,3,8,8,140,[4,1,1]⟩]
private def k3_dflt : RayRow := ⟨5,5,4,1,1,[2,1,2]⟩
private def k3_pick : List ℕ := [0,11,12,5,1,0,2,4,1,9,0,3,8,5,2,0,1,3,10,7,0,11,2,3,1,0,2,4,8,3,0,6,1,5,10,0,1,4,2,7,0,3,2,5,13,0,2,3,1,9,0,6,1,3,2,0,1,4,2,3,0,11,2,5,1,0,10,4,1,9,0,3,1,5,2,0,8,3,2,7,0,11,10,3,1,0,2,4,1,3,0,6,13,5,2,0,1,4,12,7,0,3,2,5,1,0,2,3,8,9,0,6,1,3,10,0,1,4,2,3,0,11,2,5,8,0,2,4,1,9,0,3,1,5,2,0,1,3,2,7,0,11,2,3,1,0,12,4,1,3,0,6,1,5,2,0,8,4,2,7,0,3,10,5,1,0,2,3,1,9,0,6,8,3,2,0,1,4,10,3,0,11,2,5,1,0,2,4,13,9,0,3,1,5,12,0,1,3,2,7,0,11,2,3,8,0,2,4,1,3,0,6,1,5,2,0,1,4,2,7,0,3,2,5,1,0,10,3,1,9,0,6,1,3,2,0,13,4,2,3,0,11,12,5,1,0,2,4,1,9,0,3,8,5,2,0,1,3,10,7,0,11,2,3,1,0,2,4,8,3,0,6,1,5,10,0,1,4,2,7,0,3,2,5,13,0,2,3,1,9,0,6,1,3,2,0,1,4,2,3,0,11,2,5,1,0,10,4,1,9,0,3,1,5,2,0,8,3,2,7,0,11,10,3,1,0,2,4,1,3,0,6,13,5,2,0,1,4,12,7,0,3,2,5,1,0,2,3,8,9,0,6,1,3,10,0,1,4,2,3,0,11,2,5,8,0,2,4,1,9,0,3,1,5,2,0,1,3,2,7,0,11,2,3,1,0,12,4,1,3,0,6,1,5,2,0,8,4,2,7,0,3,10,5,1,0,2,3,1,9,0,6,8,3,2,0,1,4,10,3,0,11,2,5,1,0,2,4,13,9,0,3,1,5,12,0,1,3,2,7,0,11,2,3,8,0,2,4,1,3,0,6,1,5,2,0,1,4,2,7,0,3,2,5,1,0,10,3,1,9,0,6,1,3,2,0,13,4,2,3]
private theorem k3_small_ok : checkWitnessTable 3 6 k3_small = true := by decide +kernel
private theorem k3_dflt_ok : checkRayRow 3 480 k3_dflt = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem k3_rows_ok : k3_rows.all (checkRayRow 3 480) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem k3_cov_ok : checkRayCovAux 480 25 (mkTree k3_dflt 4 k3_rows).1 4 0 k3_pick = true := by decide +kernel

private theorem lcm_3_above (n : ℕ) (hn : 6 ≤ n) : sumWithLcm 3 n := by
  by_cases hlt : n < 25
  · exact sumWithLcm_of_witnessTable 3 6 k3_small k3_small_ok n hn
      (by change n < 6 + 19; omega)
  · exact sumWithLcm_of_rayCover (by decide) (by decide) (by decide)
      k3_rows k3_pick k3_dflt k3_dflt_ok k3_rows_ok k3_cov_ok n (by omega)


/- Case k = 4 (N = 13, B0 = 60, M = 864, 49 rays) -/

private def k4_small : List (ℕ × List ℕ) := [(1,[8,3,1,1]),(1,[8,3,1,2]),(1,[8,3,1,3]),(1,[8,3,1,4]),(1,[8,3,2,4]),(1,[8,3,1,6]),(1,[8,3,2,6]),(1,[8,3,1,8]),(1,[8,3,2,8]),(1,[8,3,3,8]),(1,[8,3,4,8]),(1,[8,3,1,12]),(1,[8,3,2,12]),(1,[8,3,3,12]),(1,[8,3,4,12]),(2,[8,3,5,12]),(1,[8,3,6,12]),(3,[8,9,5,8]),(1,[8,3,8,12]),(3,[8,9,5,10]),(1,[1,2,6,24]),(3,[8,9,5,12]),(1,[8,3,12,12]),(1,[8,3,1,24]),(1,[8,3,2,24]),(1,[8,3,3,24]),(1,[8,3,4,24]),(2,[8,3,5,24]),(1,[8,3,6,24]),(3,[8,9,5,20]),(1,[8,3,8,24]),(1,[2,6,12,24]),(1,[1,8,12,24]),(2,[8,3,5,30]),(1,[8,3,12,24]),(1,[4,8,12,24]),(1,[1,12,12,24]),(1,[1,1,24,24]),(6,[16,27,7,1]),(3,[8,9,5,30]),(6,[16,27,7,3]),(6,[16,27,7,4]),(1,[1,6,24,24]),(2,[8,3,5,40]),(6,[16,27,7,7]),(3,[8,9,5,36]),(1,[8,3,24,24])]
private def k4_rows : List RayRow := [⟨8,12,12,3,6,[2,2,2,2]⟩,⟨12,24,36,9,510,[2,2,2,6]⟩,⟨6,11,12,12,1062,[1,1,2,2]⟩,⟨6,9,12,12,3204,[1,2,2,1]⟩,⟨6,9,12,12,306,[2,1,1,2]⟩,⟨6,7,12,12,2448,[2,2,1,1]⟩,⟨8,14,36,18,87380,[2,1,2,3]⟩,⟨8,10,36,18,141994,[3,2,1,2]⟩,⟨16,24,36,1,1,[6,2,2,6]⟩,⟨8,13,36,36,41097468312,[2,2,1,3]⟩,⟨8,11,36,36,18897856038,[3,1,2,2]⟩,⟨16,32,36,9,364,[2,2,6,6]⟩,⟨9,16,24,24,10102962,[1,2,4,2]⟩,⟨12,22,24,12,2448,[2,2,4,4]⟩,⟨9,11,24,24,5457174,[2,4,2,1]⟩,⟨12,18,24,12,3204,[4,2,2,4]⟩,⟨12,14,24,12,1062,[4,4,2,2]⟩,⟨9,18,24,12,3204,[1,2,2,4]⟩,⟨9,14,24,12,1062,[1,4,2,2]⟩,⟨9,9,24,12,3204,[4,2,2,1]⟩,⟨12,26,36,18,165928,[1,2,3,6]⟩,⟨9,13,36,12,1042,[2,3,2,2]⟩,⟨12,13,36,4,9,[6,2,1,3]⟩,⟨12,17,72,8,70,[3,4,2,3]⟩,⟨12,23,36,4,6,[3,1,2,6]⟩,⟨12,22,36,2,2,[3,2,1,6]⟩,⟨12,19,72,8,152,[3,2,4,3]⟩,⟨8,13,36,12,288,[2,1,3,2]⟩,⟨12,25,36,36,13441831200,[2,1,3,6]⟩,⟨9,15,24,12,306,[2,1,4,2]⟩,⟨8,14,36,6,32,[1,2,3,2]⟩,⟨8,11,36,12,18,[2,3,1,2]⟩,⟨8,10,36,6,16,[2,3,2,1]⟩,⟨18,14,72,4,4,[12,1,2,3]⟩,⟨12,11,36,36,304165395,[6,3,1,2]⟩,⟨12,22,36,18,20804,[2,1,6,3]⟩,⟨8,15,36,36,54841101516,[1,2,2,3]⟩,⟨12,25,36,36,26883400770,[1,3,2,6]⟩,⟨8,9,36,36,54975548556,[3,2,2,1]⟩,⟨12,11,36,36,38798366985,[6,2,3,1]⟩,⟨6,8,12,6,20,[2,1,2,1]⟩,⟨8,13,36,12,1026,[1,3,2,2]⟩,⟨8,11,36,12,2304,[2,2,3,1]⟩,⟨12,17,36,36,2433323160,[2,6,1,3]⟩,⟨12,19,36,36,1680228900,[3,1,6,2]⟩,⟨12,27,72,72,925954177074289848370,[1,1,4,6]⟩,⟨12,21,72,72,703725166184437523494,[4,1,1,6]⟩,⟨12,15,72,72,461821932859253397785,[6,1,1,4]⟩,⟨12,9,72,72,350709679171191378707,[6,4,1,1]⟩]
private def k4_dflt : RayRow := ⟨8,12,12,3,6,[2,2,2,2]⟩
private def k4_pick : List ℕ := [1,12,6,36,11,38,7,26,0,3,13,2,1,5,16,3,0,9,6,12,11,17,7,10,1,28,20,4,8,2,32,10,0,3,6,2,1,22,7,19,0,9,15,5,8,4,13,39,1,9,6,4,11,2,7,10,0,17,13,34,1,5,33,3,0,23,6,5,11,4,21,18,29,9,16,19,8,14,15,31,0,3,6,2,1,5,7,3,0,27,15,26,8,38,13,10,1,21,20,4,11,2,7,26,0,3,35,2,1,12,16,42,0,9,6,5,40,4,7,10,1,37,16,4,8,2,15,10,0,17,6,14,1,5,7,3,0,9,30,5,8,4,25,34,1,9,6,19,11,14,7,10,0,3,13,2,1,5,16,3,0,23,6,12,11,17,7,24,1,28,20,4,8,2,32,31,0,3,6,2,29,12,7,10,0,14,15,5,8,4,13,10,1,22,6,4,11,2,7,26,0,9,13,14,1,5,33,3,0,9,6,5,11,4,25,18,1,12,16,45,8,23,15,10,0,3,6,2,1,5,7,3,0,9,15,12,8,17,13,14,1,22,20,4,11,2,7,10,0,3,35,2,1,28,16,10,0,14,6,5,18,4,7,24,1,9,16,4,8,2,15,12,0,9,6,24,1,5,7,3,0,27,30,5,8,4,21,18,29,12,6,19,11,14,7,26,0,3,13,2,1,5,16,3,0,9,6,44,11,46,7,10,1,21,20,4,8,2,32,10,0,3,6,2,1,12,7,42,0,9,15,5,8,4,13,39,1,9,6,4,11,2,7,10,0,17,13,14,1,5,33,3,0,23,6,5,11,4,25,24,1,9,16,19,8,14,15,21,0,3,6,2,1,5,7,3,0,27,15,12,8,17,13,10,1,22,20,4,11,2,7,26,0,3,21,2,8,12,16,19,0,9,6,5,18,4,7,10,1,37,16,4,8,2,15,10,0,41,6,14,1,5,7,3,0,9,30,5,8,4,25,18,1,9,6,47,11,43,7,10,0,3,13,2,1,5,16,3,0,23,6,12,11,17,7,14,1,28,20,4,8,2,32,31,0,3,6,2,1,22,7,10,0,14,15,5,8,4,13,10,1,22,6,4,11,2,7,12,0,9,13,34,1,5,33,3,0,9,6,5,11,4,21,18,29,12,16,19,8,14,15,10,0,3,6,2,1,5,7,3,0,9,15,26,8,48,13,14,1,21,20,4,11,2,7,10,0,3,35,2,1,12,16,10,0,23,6,5,40,4,7,24,1,9,16,4,8,2,15,12,0,9,6,14,1,5,7,3,0,27,30,5,8,4,25,34,1,22,6,19,11,14,7,21,0,3,13,2,1,5,16,3,0,9,6,12,11,17,7,10,1,28,20,4,8,2,32,10,0,3,6,2,29,12,7,19,0,9,15,5,8,4,13,39,1,9,6,4,11,2,7,10,0,41,13,14,1,5,33,3,0,23,6,5,11,4,25,18,1,9,16,36,8,23,15,31,0,3,6,2,1,5,7,3,0,27,15,12,8,17,13,10,1,22,20,4,11,2,7,26,0,3,35,2,1,28,16,19,0,9,6,5,18,4,7,10,1,37,16,4,8,2,15,10,0,17,6,24,1,5,7,3,0,9,30,5,8,4,21,18,29,9,6,19,11,14,7,10,0,3,13,2,1,5,16,3,0,23,6,36,11,38,7,14,1,21,20,4,8,2,32,31,0,3,6,2,1,12,7,10,0,27,15,5,8,4,13,10,1,22,6,4,11,2,7,12,0,9,13,14,1,5,33,3,0,9,6,5,11,4,25,24,1,28,16,19,8,14,15,10,0,3,6,2,1,5,7,3,0,9,15,12,8,17,13,34,1,22,20,4,11,2,7,10,0,3,21,2,8,12,16,10,0,14,6,5,18,4,7,24,1,9,16,4,8,2,15,31,0,9,6,14,1,5,7,3,0,27,30,5,8,4,25,18]
private theorem k4_small_ok : checkWitnessTable 4 13 k4_small = true := by decide +kernel
private theorem k4_dflt_ok : checkRayRow 4 864 k4_dflt = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem k4_rows_ok : k4_rows.all (checkRayRow 4 864) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem k4_cov_ok : checkRayCovAux 864 60 (mkTree k4_dflt 6 k4_rows).1 6 0 k4_pick = true := by decide +kernel

private theorem lcm_4_above (n : ℕ) (hn : 13 ≤ n) : sumWithLcm 4 n := by
  by_cases hlt : n < 60
  · exact sumWithLcm_of_witnessTable 4 13 k4_small k4_small_ok n hn
      (by change n < 13 + 47; omega)
  · exact sumWithLcm_of_rayCover (by decide) (by decide) (by decide)
      k4_rows k4_pick k4_dflt k4_dflt_ok k4_rows_ok k4_cov_ok n (by omega)


/- Case k = 5 (N = 18, B0 = 90, M = 1440, 109 rays) -/

private def k5_small : List (ℕ × List ℕ) := [(1,[8,3,5,1,1]),(1,[8,3,5,1,2]),(1,[8,3,5,1,3]),(1,[8,3,5,1,4]),(1,[8,3,5,1,5]),(1,[8,3,5,1,6]),(1,[8,3,5,2,6]),(1,[8,3,5,1,8]),(1,[8,3,5,2,8]),(1,[8,3,5,1,10]),(1,[8,3,5,2,10]),(1,[8,3,5,1,12]),(1,[8,3,5,2,12]),(1,[8,3,5,3,12]),(1,[8,3,5,1,15]),(1,[8,3,5,2,15]),(1,[8,3,5,3,15]),(1,[8,3,5,4,15]),(1,[8,3,5,5,15]),(1,[8,3,5,1,20]),(1,[8,3,5,2,20]),(1,[8,3,5,3,20]),(1,[8,3,5,4,20]),(1,[8,3,5,1,24]),(1,[8,3,5,2,24]),(1,[8,3,5,3,24]),(1,[8,3,5,4,24]),(1,[8,3,5,5,24]),(1,[8,3,5,6,24]),(1,[8,3,5,1,30]),(1,[8,3,5,2,30]),(1,[8,3,5,3,30]),(1,[8,3,5,4,30]),(1,[8,3,5,5,30]),(1,[8,3,5,6,30]),(2,[16,9,5,3,20]),(1,[8,3,5,8,30]),(1,[8,3,5,15,24]),(1,[8,3,5,10,30]),(1,[8,3,5,1,40]),(1,[8,3,5,2,40]),(1,[8,3,5,3,40]),(1,[8,3,5,4,40]),(1,[8,3,5,5,40]),(1,[8,3,5,6,40]),(2,[16,9,5,3,30]),(1,[8,3,5,8,40]),(2,[16,9,5,5,30]),(1,[8,3,5,10,40]),(2,[16,9,5,1,36]),(1,[8,3,5,12,40]),(2,[16,9,5,3,36]),(1,[8,3,5,24,30]),(1,[8,3,5,15,40]),(2,[16,9,5,2,40]),(2,[16,9,5,3,40]),(2,[16,9,5,4,40]),(2,[16,9,5,5,40]),(1,[8,3,5,20,40]),(1,[8,3,5,1,60]),(1,[8,3,5,2,60]),(1,[8,3,5,3,60]),(1,[8,3,5,4,60]),(1,[8,3,5,5,60]),(1,[8,3,5,6,60]),(2,[16,9,5,5,48]),(1,[8,3,5,8,60]),(2,[16,9,5,10,45]),(1,[8,3,5,10,60]),(2,[16,9,5,9,48]),(1,[8,3,5,12,60]),(3,[8,9,5,7,60])]
private def k5_rows : List RayRow := [⟨20,44,72,36,64003697902,[1,6,4,6,3]⟩,⟨20,36,72,36,64129773262,[3,6,4,6,1]⟩,⟨20,52,72,36,29576719598,[2,2,4,6,6]⟩,⟨20,40,72,36,63995292878,[2,6,4,6,2]⟩,⟨20,28,72,36,55539805838,[6,6,4,2,2]⟩,⟨20,49,144,72,1446228132964652170782,[3,3,4,2,8]⟩,⟨20,46,144,72,2631449524743691976350,[3,6,1,2,8]⟩,⟨20,34,144,72,870424087255969279150,[8,2,1,6,3]⟩,⟨20,31,144,72,1458414125112183344334,[8,2,4,3,3]⟩,⟨20,57,144,72,852457694002140560414,[1,3,2,6,8]⟩,⟨20,55,144,72,852457694002140560414,[2,3,1,6,8]⟩,⟨20,45,144,72,2629134639212873522846,[3,6,2,1,8]⟩,⟨20,43,144,72,261006741185603976734,[6,3,1,2,8]⟩,⟨20,50,36,18,174250,[1,6,1,6,6]⟩,⟨20,30,36,18,174730,[6,6,1,6,1]⟩,⟨20,53,72,36,27487528038,[1,3,4,6,6]⟩,⟨20,47,72,36,54841101516,[1,6,4,3,6]⟩,⟨20,42,72,36,27420550758,[3,4,4,6,3]⟩,⟨20,41,72,36,54975548556,[3,6,4,1,6]⟩,⟨20,39,72,36,54967176396,[3,6,4,3,4]⟩,⟨20,38,72,36,54975548556,[3,6,4,4,3]⟩,⟨20,37,144,72,277822433750072003726,[8,2,1,3,6]⟩,⟨20,23,144,72,2638428086363784711566,[8,6,2,3,1]⟩,⟨16,36,36,18,43690,[3,2,2,6,3]⟩,⟨16,28,36,18,141994,[3,6,2,2,3]⟩,⟨20,19,72,36,18293728770,[12,1,4,2,1]⟩,⟨20,51,144,72,2621066444818221800606,[1,6,2,3,8]⟩,⟨20,35,144,72,870387917169550240814,[8,1,2,6,3]⟩,⟨20,29,144,72,869819335547703471374,[8,3,2,6,1]⟩,⟨20,25,144,72,2638428086363784711566,[8,6,1,3,2]⟩,⟨8,18,12,6,2,[1,2,1,2,2]⟩,⟨8,14,12,6,2,[2,2,1,2,1]⟩,⟨20,41,72,36,27487528038,[4,3,4,6,3]⟩,⟨20,33,72,36,27487774278,[6,3,4,6,1]⟩,⟨20,27,72,36,54967176396,[6,6,4,3,1]⟩,⟨15,29,72,12,3204,[1,6,4,1,3]⟩,⟨16,26,72,6,34,[4,6,1,2,3]⟩,⟨20,61,72,36,2156431496,[2,2,1,3,12]⟩,⟨16,38,72,6,10,[3,2,1,6,4]⟩,⟨10,23,36,12,34,[1,3,1,2,3]⟩,⟨10,17,36,12,136,[3,2,1,3,1]⟩,⟨20,60,72,18,10402,[2,2,2,2,12]⟩,⟨20,26,144,24,9121190,[8,6,1,2,3]⟩,⟨10,22,36,18,10402,[2,2,1,2,3]⟩,⟨10,18,36,18,8842,[3,2,1,2,2]⟩,⟨20,42,144,72,258691855654785523230,[6,3,2,1,8]⟩,⟨20,38,144,72,277786263663652965390,[8,1,2,3,6]⟩,⟨10,24,36,18,10402,[1,2,2,2,3]⟩,⟨20,45,72,36,27487774278,[3,3,4,6,4]⟩,⟨20,35,72,36,54841101516,[4,6,4,3,3]⟩,⟨30,56,144,24,2930330,[12,2,2,6,8]⟩,⟨20,44,144,72,233363629597556225690,[6,2,2,2,8]⟩,⟨15,37,36,12,34,[2,3,2,2,6]⟩,⟨15,23,36,12,136,[6,2,2,3,2]⟩,⟨20,59,144,72,1996146872115549189210,[1,1,4,6,8]⟩,⟨20,56,144,72,815591210377238066330,[2,2,2,6,8]⟩,⟨6,11,12,12,128,[1,2,1,1,1]⟩,⟨8,16,12,6,2,[1,2,2,2,1]⟩,⟨8,17,36,36,2148040840,[1,2,1,3,1]⟩,⟨15,25,36,12,514,[6,1,1,6,1]⟩,⟨20,54,144,24,2930330,[3,2,1,6,8]⟩,⟨12,23,36,12,2176,[1,6,1,1,3]⟩,⟨6,13,12,12,2,[1,1,1,2,1]⟩,⟨10,21,24,12,1152,[1,2,4,1,2]⟩,⟨10,19,24,12,1026,[2,1,4,2,1]⟩,⟨15,22,24,12,1026,[4,4,4,2,1]⟩,⟨8,15,36,36,570564610,[1,3,1,2,1]⟩,⟨20,64,72,36,2156398720,[1,2,1,4,12]⟩,⟨24,45,72,12,2052,[2,6,12,1,3]⟩,⟨24,51,72,12,576,[3,1,12,6,2]⟩,⟨20,53,108,36,34359771272,[1,6,1,3,9]⟩,⟨20,27,108,36,9160491008,[9,3,1,6,1]⟩,⟨10,26,24,6,2,[1,2,1,2,4]⟩,⟨15,38,24,12,1152,[1,2,4,4,4]⟩,⟨16,34,36,18,174218,[1,6,1,6,2]⟩,⟨16,30,36,18,174218,[2,6,1,6,1]⟩,⟨12,25,36,12,514,[3,1,1,6,1]⟩,⟨10,27,24,12,2,[1,1,2,2,4]⟩,⟨12,23,24,24,4195330,[1,4,4,1,2]⟩,⟨12,25,24,24,4719616,[2,1,4,4,1]⟩,⟨10,13,24,12,128,[4,2,2,1,1]⟩,⟨16,46,36,18,43178,[1,2,1,6,6]⟩,⟨12,27,36,12,32,[1,3,3,2,3]⟩,⟨15,35,36,12,2176,[1,6,1,1,6]⟩,⟨10,21,36,36,572531234,[3,1,1,2,3]⟩,⟨10,19,36,36,2290616456,[3,2,1,1,3]⟩,⟨12,21,36,12,8,[3,2,3,3,1]⟩,⟨20,41,36,36,9129034240,[3,3,6,6,2]⟩,⟨20,36,36,18,133672,[3,6,6,2,3]⟩,⟨16,18,36,18,141962,[6,6,1,2,1]⟩,⟨16,42,60,30,34086914,[1,2,1,10,2]⟩,⟨16,22,60,30,33562754,[2,10,1,2,1]⟩,⟨10,24,72,36,17184080900,[1,1,4,1,3]⟩,⟨16,42,72,18,32776,[1,2,3,6,4]⟩,⟨15,32,72,12,2176,[1,6,1,4,3]⟩,⟨15,28,72,12,514,[3,4,1,6,1]⟩,⟨16,22,72,18,133120,[4,6,3,2,1]⟩,⟨30,49,72,24,4981832,[12,1,4,12,1]⟩,⟨24,59,120,60,288793343318565888,[4,1,4,10,5]⟩,⟨10,15,24,12,128,[4,2,1,1,2]⟩,⟨15,27,36,12,2048,[2,6,3,1,3]⟩,⟨15,33,36,12,512,[3,1,3,6,2]⟩,⟨10,16,36,18,8842,[3,2,2,2,1]⟩,⟨12,29,72,24,526336,[1,3,1,4,3]⟩,⟨24,65,72,12,3204,[1,6,4,1,12]⟩,⟨12,19,72,24,514,[3,4,1,3,1]⟩,⟨24,31,72,12,1602,[12,1,4,6,1]⟩,⟨20,41,144,72,74224388494848169490,[6,4,1,1,8]⟩,⟨20,39,144,72,166958581202865949700,[8,1,1,4,6]⟩]
private def k5_dflt : RayRow := ⟨20,44,72,36,64003697902,[1,6,4,6,3]⟩
private def k5_pick : List ℕ := [14,8,2,15,7,10,1,9,20,19,3,18,45,12,0,11,6,16,24,5,13,26,2,70,60,10,23,9,31,54,57,37,30,12,51,11,6,105,53,5,89,26,43,76,7,10,55,9,36,54,24,32,17,73,0,79,50,34,23,64,13,8,2,15,47,49,1,77,81,19,3,32,17,22,0,29,31,16,4,58,14,8,2,15,7,49,1,21,20,19,3,18,38,22,0,11,6,16,73,28,13,26,2,39,35,69,55,56,96,25,41,37,36,80,24,99,75,40,4,85,14,63,23,33,31,66,1,65,30,25,59,87,17,12,51,11,6,34,4,5,91,8,52,33,7,27,1,21,20,19,3,18,17,12,0,11,6,16,4,5,14,8,2,15,7,10,1,9,20,19,3,18,31,12,0,11,6,16,44,5,13,26,2,39,47,10,23,9,38,25,41,37,45,12,51,11,6,40,4,5,14,26,52,33,7,10,1,9,36,54,3,32,17,12,0,48,6,62,53,5,13,8,2,15,30,10,55,9,20,54,41,18,17,22,0,29,50,16,44,58,14,8,2,15,7,49,1,21,74,19,3,56,38,22,0,29,42,16,101,28,13,8,2,70,7,27,50,21,31,35,57,37,30,22,24,29,42,71,4,28,14,98,23,33,35,82,1,94,93,25,3,32,45,12,0,11,6,34,4,5,13,26,43,15,36,10,1,9,20,19,59,18,17,12,23,11,6,34,4,5,14,8,52,56,7,27,1,21,20,19,3,18,45,12,0,11,6,16,24,5,13,26,2,39,47,10,23,9,38,25,41,37,45,12,67,11,6,40,4,5,14,26,43,33,7,10,1,9,30,25,3,32,17,12,0,48,6,34,4,5,13,8,2,15,60,10,1,9,20,19,3,18,17,69,0,48,42,16,53,5,36,8,2,15,7,49,88,21,20,54,23,18,31,22,0,29,30,16,44,28,13,8,2,39,7,27,72,21,46,25,41,37,36,22,24,29,42,40,4,28,14,8,23,33,7,27,1,21,46,35,3,32,17,12,0,11,6,34,4,5,13,26,2,15,30,10,1,9,20,19,3,18,45,12,0,11,6,16,4,5,14,26,43,15,47,10,1,9,20,19,59,18,45,12,51,11,6,61,24,5,75,84,52,104,60,62,50,68,31,35,57,63,30,12,51,11,6,71,4,5,14,26,43,33,7,10,1,9,36,25,3,32,17,12,0,48,6,34,4,5,13,8,2,15,47,10,1,9,20,19,3,18,17,22,0,29,31,16,4,5,14,8,2,15,7,49,1,21,20,19,3,18,38,82,0,11,6,16,53,68,13,8,2,39,7,27,55,21,46,108,41,37,36,22,24,29,50,40,44,28,14,8,23,33,7,27,1,21,30,25,3,32,17,22,0,29,42,34,4,28,13,8,2,15,7,10,1,9,20,19,3,18,17,12,0,11,6,16,4,5,14,26,2,15,35,10,1,9,20,19,3,18,31,12,0,11,6,16,24,5,13,26,43,39,47,10,23,9,38,25,59,107,45,12,51,11,6,40,4,5,14,69,52,33,7,27,1,86,36,35,3,32,17,12,0,48,6,34,4,5,13,8,2,15,30,10,1,9,20,19,3,18,17,22,0,29,50,16,4,5,14,8,2,15,7,49,1,21,20,19,3,18,38,22,0,11,6,16,44,28,13,8,2,70,7,27,55,21,31,64,57,37,30,69,92,56,42,106,53,85,74,8,23,76,7,27,88,21,46,97,83,32,17,22,0,29,50,34,44,28,13,8,2,15,7,27,1,21,46,19,3,32,17,22,0,29,31,16,4,28,14,8,2,15,7,10,1,9,20,19,3,18,45,12,0,11,6,16,24,5,13,26,2,39,35,10,23,9,38,25,41,37,45,12,67,11,6,40,4,5,14,26,43,33,31,10,1,9,30,25,24,87,17,12,51,48,6,34,4,5,38,8,52,33,60,49,1,68,20,19,3,18,17,22,0,29,42,16,4,5,14,8,2,15,7,49,1,21,20,19,3,18,31,22,0,11,6,16,44,28,13,8,2,39,7,27,72,21,46,25,41,37,36,22,24,29,42,40,4,28,14,8,23,33,7,27,1,21,46,61,3,32,17,12,0,11,6,62,53,5,13,8,2,15,7,10,24,9,20,54,41,18,17,22,0,29,38,16,44,28,14,8,2,15,7,27,1,21,46,19,3,56,96,95,0,86,36,16,24,97,13,26,2,70,60,10,23,9,31,35,57,37,30,12,51,11,6,71,4,5,14,26,100,33,35,10,1,9,36,25,3,32,75,12,0,48,6,34,4,5,13,66,43,15,47,10,1,9,20,19,59,18,17,22,92,29,31,34,4,5,14,8,52,56,7,49,1,21,20,19,3,18,38,22,0,11,6,16,53,28,13,8,2,39,7,27,55,21,46,25,41,37,36,22,24,29,50,40,4,28,14,8,43,33,7,27,1,21,30,25,3,32,17,12,0,11,6,34,4,5,13,8,2,15,7,10,1,9,20,19,3,18,17,12,0,11,6,16,53,5,90,8,2,15,7,10,55,9,20,54,83,18,31,73,0,58,30,16,24,64,13,84,2,39,47,98,23,77,38,25,41,37,93,62,67,68,42,40,4,28,14,26,65,33,7,10,1,9,36,35,3,32,17,12,0,48,6,34,4,5,13,66,2,15,30,10,1,9,20,19,3,18,89,80,0,48,102,16,4,5,14,63,24,15,47,78,1,65,20,19,23,18,38,22,51,11,6,61,44,28,81,8,52,103,7,27,50,21,31,35,57,58,30,22,24,29,42,71,4,28,14,8,23,33,7,27,1,21,46,25,3,32,17,12,0,11,6,34,4,5,13,8,2,15,7,10,1,9,20,19,3,18,17,12,0,11,6,16,4,5,14,8,2,15,7,10,1,9,20,19,3,18,45,12,0,11,6,16,24,5,13,26,2,39,35,10,23,9,38,54,41,37,90,61,67,79,50,40,44,28,14,63,43,33,7,27,1,58,30,25,3,32,17,95,0,48,74,34,4,76,13,8,2,15,60,10,1,9,20,19,3,18,17,22,0,29,42,16,4,5,14,61,2,15,35,49,1,94,20,19,3,18,31,66,0,11,6,16,44,64,13,26,43,39,47,78,72,65,91,25,59,58,36,22,24,29,42,40,4,28,14,8,23,33,7,27,1,21,46,35,3,32,17,12,0,11,6,34,4,5,13,8,2,15,7,10,1,9,20,19,3,18,17,12,0,11,6,16,4,5]
private theorem k5_small_ok : checkWitnessTable 5 18 k5_small = true := by decide +kernel
private theorem k5_dflt_ok : checkRayRow 5 1440 k5_dflt = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem k5_rows_ok : k5_rows.all (checkRayRow 5 1440) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
private theorem k5_cov_ok : checkRayCovAux 1440 90 (mkTree k5_dflt 7 k5_rows).1 7 0 k5_pick = true := by decide +kernel

private theorem lcm_5_above (n : ℕ) (hn : 18 ≤ n) : sumWithLcm 5 n := by
  by_cases hlt : n < 90
  · exact sumWithLcm_of_witnessTable 5 18 k5_small k5_small_ok n hn
      (by change n < 18 + 72; omega)
  · exact sumWithLcm_of_rayCover (by decide) (by decide) (by decide)
      k5_rows k5_pick k5_dflt k5_dflt_ok k5_rows_ok k5_cov_ok n (by omega)


/- Case k = 6 (N = 33, S = 48 + S = 64) -/

private def k6_ch0 : List ℕ := [1,2,3,4,5,6]
private def k6_ch1 : List ℕ := [1,6,12,18,24,30,36,40,45,48]
private def k6_ch2 : List ℕ := [1,48,90,120,144,180]
private theorem k6_r1_lo (n : ℕ) (h1 : 33 ≤ n) (h2 : n ≤ 264) : sumWithLcm 6 n := by
  have h0 := divSum_zero (F := 720)
  have h1' := divSum_step h0 k6_ch0 (by decide +kernel) (by decide)
  have h2' := divSum_step h1' k6_ch1 (by decide +kernel) (by decide)
  have h3' := divSum_step h2' k6_ch2 (by decide +kernel) (by decide)
  obtain ⟨xs, hlen, hall, hsum⟩ := h3' (n - 30)
    (by refine le_trans ?_ (show 3 ≤ n - 30 by omega); decide)
    (by refine le_trans (show n - 30 ≤ 234 by omega) ?_; decide)
  have hres := sumWithLcm_of_r1_lists 6 [16, 9, 5] xs (by simp [hlen])
    (by decide) (fun x hx => (hall x hx).1) (fun x hx => (hall x hx).2) (by decide)
  have heq : ([16, 9, 5] : List ℕ).sum + xs.sum = n := by rw [hsum]; change 30 + (n - 30) = n; omega
  rwa [heq] at hres

private def k6_mid : List (ℕ × List ℕ) := [(1,[16,9,5,1,90,144]),(1,[16,9,5,2,90,144]),(1,[16,9,5,3,90,144]),(1,[16,9,5,4,90,144]),(1,[16,9,5,5,90,144]),(1,[16,9,5,6,90,144]),(1,[16,9,5,1,60,180]),(1,[16,9,5,1,1,240]),(1,[16,9,5,1,2,240]),(1,[16,9,5,1,3,240]),(1,[16,9,5,1,4,240]),(1,[16,9,5,1,5,240]),(1,[16,9,5,1,6,240]),(1,[16,9,5,2,6,240]),(1,[16,9,5,1,8,240]),(1,[16,9,5,1,9,240]),(1,[16,9,5,1,10,240]),(1,[16,9,5,2,10,240]),(1,[16,9,5,1,12,240]),(1,[16,9,5,2,12,240]),(1,[16,9,5,3,12,240]),(1,[16,9,5,1,15,240]),(1,[16,9,5,1,16,240]),(1,[16,9,5,2,16,240]),(1,[16,9,5,1,18,240]),(1,[16,9,5,2,18,240]),(1,[16,9,5,1,20,240]),(1,[16,9,5,2,20,240]),(1,[16,9,5,3,20,240]),(1,[16,9,5,4,20,240]),(1,[16,9,5,1,24,240]),(1,[16,9,5,2,24,240]),(1,[16,9,5,3,24,240]),(1,[16,9,5,4,24,240]),(1,[16,9,5,5,24,240]),(1,[16,9,5,6,24,240]),(1,[16,9,5,1,30,240]),(1,[16,9,5,2,30,240]),(1,[16,9,5,3,30,240]),(1,[16,9,5,4,30,240]),(1,[16,9,5,5,30,240]),(1,[16,9,5,6,30,240]),(1,[16,9,5,1,36,240]),(1,[16,9,5,2,36,240]),(1,[16,9,5,3,36,240]),(1,[16,9,5,4,36,240]),(1,[16,9,5,1,40,240]),(1,[16,9,5,2,40,240]),(1,[16,9,5,3,40,240]),(1,[16,9,5,4,40,240]),(1,[16,9,5,5,40,240]),(1,[16,9,5,1,45,240]),(1,[16,9,5,2,45,240]),(1,[16,9,5,3,45,240]),(1,[16,9,5,1,48,240]),(1,[16,9,5,2,48,240]),(1,[16,9,5,3,48,240]),(1,[16,9,5,4,48,240]),(1,[16,9,5,5,48,240]),(1,[16,9,5,6,48,240]),(1,[16,9,5,10,45,240]),(1,[16,9,5,8,48,240]),(1,[16,9,5,9,48,240]),(1,[16,9,5,10,48,240]),(2,[16,9,5,7,12,280]),(1,[16,9,5,12,48,240]),(1,[16,9,5,1,60,240]),(1,[16,9,5,2,60,240]),(1,[16,9,5,3,60,240]),(1,[16,9,5,4,60,240]),(1,[16,9,5,5,60,240]),(1,[16,9,5,6,60,240]),(2,[16,9,5,7,20,280]),(1,[16,9,5,8,60,240]),(1,[16,9,5,9,60,240]),(1,[16,9,5,10,60,240]),(2,[16,9,5,7,24,280]),(1,[16,9,5,12,60,240]),(1,[16,9,5,1,72,240]),(1,[16,9,5,2,72,240]),(1,[16,9,5,3,72,240]),(1,[16,9,5,4,72,240]),(1,[16,9,5,5,72,240]),(1,[16,9,5,6,72,240]),(2,[16,9,5,7,60,252]),(1,[16,9,5,8,72,240]),(1,[16,9,5,1,80,240]),(1,[16,9,5,2,80,240]),(1,[16,9,5,3,80,240]),(1,[16,9,5,4,80,240]),(1,[16,9,5,1,144,180]),(1,[16,9,5,2,144,180]),(1,[16,9,5,3,144,180]),(1,[16,9,5,4,144,180]),(1,[16,9,5,5,144,180]),(1,[16,9,5,6,144,180]),(1,[16,9,5,1,90,240]),(1,[16,9,5,2,90,240]),(1,[16,9,5,3,90,240]),(1,[16,9,5,4,90,240]),(1,[16,9,5,5,90,240]),(1,[16,9,5,6,90,240]),(2,[16,9,5,7,15,315]),(1,[16,9,5,8,90,240]),(1,[16,9,5,9,90,240]),(1,[16,9,5,10,90,240]),(3,[64,9,5,7,6,280]),(1,[16,9,5,12,90,240]),(2,[16,9,5,7,21,315]),(1,[16,9,5,20,144,180]),(1,[16,9,5,15,90,240]),(1,[16,9,5,16,90,240]),(2,[16,9,5,7,4,336]),(1,[16,9,5,18,90,240]),(2,[16,9,5,7,6,336]),(1,[16,9,5,20,90,240]),(2,[16,9,5,7,8,336]),(1,[16,9,5,40,72,240]),(2,[16,9,5,7,10,336])]
private theorem k6_mid_ok : checkWitnessTable 6 265 k6_mid = true := by decide +kernel

private def k6_creqs : List (Fin 6 → ℕ) := [![1,3,1,4,3,1],![1,1,3,4,1,3],![3,1,1,3,1,8],![1,8,3,1,1,3],![1,1,3,1,8,3],![1,3,1,1,3,8],![1,1,12,1,1,3],![5,3,1,4,3,5],![5,1,3,4,1,15],![1,3,1,1,24,1],![1,1,3,1,1,24],![5,8,3,1,1,15],![5,1,3,1,8,15],![5,1,12,1,1,15],![5,3,1,1,24,5],![5,3,1,1,3,40],![15,1,1,3,1,40],![5,1,3,1,1,120]]
private def k6_rinfo : List (ℕ × Bool) := [(17,true),(1,false),(0,true),(2,false),(4,false),(7,false),(1,true),(3,false),(5,true),(6,true),(13,false),(5,false),(3,true),(1,false),(0,true),(12,true),(2,true),(0,false),(1,true),(10,false),(14,false),(6,true),(6,false),(9,true),(10,true),(8,false),(0,true),(2,false),(4,false),(0,false),(8,true),(3,false),(5,true),(6,true),(6,false),(15,false),(3,true),(1,false),(0,true),(4,true),(16,true),(0,false),(1,true),(10,false),(9,false),(13,true),(6,false),(9,true),(10,true),(1,false),(7,true),(2,false),(4,false),(0,false),(1,true),(11,false),(5,true),(6,true),(6,false),(5,false),(11,true),(1,false),(0,true),(4,true),(2,true),(7,false),(1,true),(10,false),(9,false),(6,true),(13,false),(9,true),(10,true),(1,false),(0,true),(16,false),(4,false),(0,false),(1,true),(3,false),(15,true),(6,true),(6,false),(5,false),(3,true),(8,false),(0,true),(4,true),(2,true),(0,false),(8,true),(10,false),(9,false),(6,true),(6,false),(14,true),(10,true),(1,false),(0,true),(2,false),(12,false),(0,false),(1,true),(3,false),(5,true),(13,true),(6,false),(5,false),(3,true),(1,false),(7,true),(4,true),(2,true),(0,false),(1,true),(17,false),(9,false),(6,true),(6,false),(9,true)]
private def k6_polys_48 : List (Option (ℕ × ℕ)) := [
  evalPoly6 1024 48 5 4 5 ![1,3,1,4,3,1] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[3,6]),(9,[3,6]),(10,[6]),(11,[3,6]),(13,[3,12]),(14,[6,12]),(15,[3,12]),(16,[6,12]),(18,[3,6,12]),(25,[24]),(26,[6,24]),(27,[3,12,24]),(30,[6,24]),(34,[24]),(36,[6,12,24])] [(5,[4]),(6,[4]),(7,[4]),(8,[4]),(10,[4]),(13,[12]),(14,[12]),(15,[12]),(16,[4,12]),(24,[12])] [(4,[1]),(5,[2]),(7,[1,4]),(8,[2,5]),(9,[3,6]),(11,[5,8]),(13,[1,10]),(14,[2,8]),(15,[3,12]),(16,[4,10]),(17,[5]),(18,[6,12,15]),(20,[8]),(21,[15]),(25,[1]),(26,[2,20]),(27,[3,15,24]),(28,[4]),(30,[6,24]),(32,[8,20]),(33,[30]),(34,[10]),(36,[12,24,30])] [(0,[11267,8712]),(1,[8200,11266]),(2,[11265]),(3,[11264,8198,7687,7176]),(4,[8197,10753,10242,9731]),(5,[10241]),(6,[10240]),(7,[6664,3081]),(8,[2569,9216,6151]),(9,[5640,8194,8705]),(10,[8193,7682]),(11,[4616,7170,1545]),(12,[3592,5125]),(13,[1032,5121,4099]),(14,[2053,1031,3587]),(15,[1541,3586,520,1030]),(16,[2562,517,6]),(17,[1026,4]),(18,[1024,514,3])],
  evalPoly6 1024 48 5 3 5 ![1,1,3,4,1,3] [(2,[1]),(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(6,[1,2,3,4]),(7,[1,2,3,4,6]),(9,[1,3,4,6,8]),(10,[2,4,6,8]),(11,[1,3,6,8]),(13,[1,3,8,12]),(14,[2,4,6,8,12]),(16,[1,4,6,8,12]),(17,[2,12]),(18,[3,6,8,12]),(24,[4,12]),(25,[1,24]),(26,[2,6,24]),(27,[3,12,24]),(28,[4,8,24]),(32,[2,8,12,24]),(33,[3]),(34,[4,24])] [(7,[4]),(10,[4]),(15,[12]),(16,[4]),(24,[12])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(9,[3,6]),(11,[3]),(12,[6]),(13,[12]),(14,[6,12]),(15,[3,12]),(16,[12,15]),(17,[15]),(18,[6,12,15]),(26,[24]),(27,[3,15,24]),(31,[30]),(32,[24,30]),(34,[30]),(36,[12,24,30]),(38,[30])] [(0,[9217,7682]),(1,[9728]),(2,[8705]),(3,[9216,7171]),(4,[6659,6148,8193]),(5,[5636]),(6,[8192]),(7,[4100]),(8,[7169]),(9,[2564]),(10,[7168,6147]),(11,[5123]),(12,[1540]),(13,[4099,1028,4610]),(14,[2050]),(15,[1539]),(16,[4608,1538,3073]),(17,[4096,2561]),(18,[3584,3]),(19,[2048]),(20,[513]),(21,[1536,1])],
  evalPoly6 1024 48 5 4 4 ![3,1,1,3,1,8] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(10,[4]),(11,[8]),(13,[1]),(14,[2,8]),(15,[3,12]),(16,[1,4]),(17,[2]),(18,[3,6,12]),(19,[4]),(20,[8]),(24,[12]),(25,[1]),(27,[3,12,24]),(28,[4]),(30,[6,24]),(31,[1]),(32,[2,8]),(33,[3]),(34,[4])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[6]),(9,[3,6]),(10,[6]),(12,[6]),(13,[12]),(14,[12]),(15,[3,12]),(16,[12]),(18,[6,12]),(24,[12])] [(9,[8]),(10,[8]),(11,[8]),(12,[8]),(14,[8]),(16,[8]),(20,[8]),(25,[24]),(26,[24]),(27,[24]),(28,[24]),(30,[24]),(32,[8,24]),(36,[24])] [(0,[6151,6660]),(1,[6659,5640]),(2,[6150,5129,6658]),(3,[6149,6657,4617,3595]),(4,[2573]),(5,[6147,5637,3593]),(6,[6146]),(7,[4614]),(8,[3082]),(9,[3589,3081,2572,5632,4611]),(10,[4099,3080,5121]),(11,[2060,4609,4098,3079]),(12,[3586]),(13,[3585,2569,3078,4096,2059]),(14,[3584]),(15,[2057]),(16,[2564,521]),(17,[9]),(18,[2051,1541,2561,1030,7]),(19,[1540]),(20,[1027,516,5,2048,1538]),(21,[1537,1026]),(22,[3,1025,514]),(23,[513,2]),(24,[1])],
  evalPoly6 1024 48 5 4 5 ![1,8,3,1,1,3] [(9,[8]),(10,[8]),(11,[8]),(12,[8]),(13,[8]),(14,[8]),(16,[8]),(18,[8]),(20,[8]),(23,[8]),(25,[24]),(26,[24]),(28,[8,24]),(29,[24]),(30,[24]),(32,[8,24]),(36,[24]),(38,[8]),(39,[24])] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(10,[4]),(12,[6]),(13,[1]),(14,[2]),(15,[3,12]),(16,[4]),(18,[6,12]),(24,[12])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[6]),(9,[3,6]),(11,[3]),(12,[6]),(13,[12]),(14,[6,12]),(15,[3,12]),(16,[12,15]),(17,[15]),(18,[6,12,15]),(19,[15]),(20,[12]),(23,[15]),(25,[24]),(26,[24]),(27,[3,15,24]),(28,[24]),(30,[6,24]),(31,[30]),(32,[24,30]),(33,[30]),(34,[30])] [(0,[11779,10757,12801,12290,9224,8203]),(1,[11267,8202,4621,12800,12289,9223]),(2,[10755,10245,7180,12288,11777,8201]),(3,[9733,11776,11265,9222]),(4,[10243,7690,11264,6156]),(5,[9731,5644,6667,8709,9220]),(6,[6665,8707]),(7,[8705]),(8,[8193]),(9,[6659]),(10,[5635,6657,7168,2058,1547]),(11,[5123,1546,6656,6145]),(12,[5632,5121,4099,522,1544]),(13,[4609,521]),(14,[3075,520]),(15,[2563,1541,1030,3584,7]),(16,[1537,4]),(17,[1024,513,2]),(18,[512,1])],
  evalPoly6 1024 48 5 4 4 ![1,1,3,1,8,3] [(2,[1]),(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(6,[1,2,3,4]),(7,[1,2,3,4,6]),(9,[1,3,4,6,8]),(10,[2,4,6,8]),(12,[2,4,6,8]),(13,[1,3,8,12]),(14,[2,4,6,8,12]),(16,[1,4,6,8,12]),(18,[3,6,8,12]),(19,[4]),(20,[8,12]),(22,[2,12]),(24,[4,12]),(25,[1,24]),(27,[3,12,24]),(28,[4,8,24]),(30,[6,24]),(31,[1]),(32,[2,8,12,24]),(33,[3])] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(9,[3,6]),(10,[4]),(12,[6]),(14,[2]),(15,[3,12]),(16,[4]),(18,[6,12]),(24,[12])] [(11,[3]),(14,[6]),(20,[12]),(23,[15]),(27,[3]),(30,[6]),(32,[24]),(36,[12]),(38,[30]),(39,[15])] [(0,[4611]),(1,[4099,2058,4610]),(2,[4609,4098]),(3,[4608,4097]),(4,[4096]),(5,[1546,3076,3585]),(6,[3075]),(7,[1034]),(8,[2562,3072]),(9,[11,2561]),(10,[2051]),(11,[522,2049,1030]),(12,[1539,521]),(13,[1028,10]),(14,[519]),(15,[8,1026,518]),(16,[517,1024]),(17,[516,6]),(18,[515,5]),(19,[4,514]),(20,[3,512]),(21,[2]),(22,[1]),(23,[0])],
  evalPoly6 1024 48 5 4 3 ![1,3,1,1,3,8] [(4,[3]),(5,[3]),(7,[3,6]),(8,[3,6]),(10,[6]),(13,[3,12]),(14,[6,12]),(15,[3,12]),(16,[6,12]),(18,[3,6,12]),(20,[12]),(21,[6]),(23,[3]),(25,[24]),(26,[6,24]),(27,[3,12,24]),(28,[24]),(29,[24]),(30,[6,24]),(32,[12,24]),(33,[3]),(34,[24])] [(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(6,[2,3,4]),(7,[1,3,4,6]),(8,[2,4,6]),(10,[4,6]),(13,[1,12]),(14,[2,12]),(15,[3,12]),(16,[4,12]),(18,[6,12])] [(11,[8]),(14,[8]),(20,[8]),(27,[24]),(30,[24]),(32,[8]),(36,[24])] [(0,[3077,2056]),(1,[1546]),(2,[3074,1544]),(3,[2054,3073]),(4,[2053,1035]),(5,[2050,1541,2560,1033]),(6,[1032]),(7,[1031,2048]),(8,[1538]),(9,[1030,1536]),(10,[1029,520]),(11,[1028]),(12,[8]),(13,[1024]),(14,[517]),(15,[516]),(16,[515]),(17,[514]),(18,[513,4]),(19,[2]),(20,[1]),(21,[0])],
  evalPoly6 1024 48 5 3 5 ![1,1,12,1,1,3] [(2,[1]),(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(6,[1,2,3,4]),(7,[1,2,3,4,6]),(9,[1,3,4,6,8]),(11,[1,3,6,8]),(13,[1,3,8,12]),(14,[2,4,6,8,12]),(15,[3,12]),(16,[1,4,6,8,12]),(17,[2,12]),(18,[3,6,8,12]),(20,[8,12]),(21,[1,6]),(22,[2,12]),(23,[3,8]),(25,[1,24]),(26,[2,6,24]),(27,[3,12,24]),(28,[4,8,24]),(30,[6,24]),(31,[1])] [(13,[1]),(14,[2]),(15,[3]),(16,[4]),(18,[6]),(24,[12])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[6]),(9,[3,6]),(10,[6]),(11,[3]),(13,[12]),(14,[6,12]),(15,[3,12]),(18,[6,12,15]),(19,[15]),(21,[15]),(27,[3,15,24]),(28,[24]),(30,[6,24]),(31,[30]),(32,[24,30]),(33,[30])] [(0,[9728,9217,8706]),(1,[9216,8194,8705]),(2,[8193,8704,7683]),(3,[7171,6149]),(4,[7170]),(5,[7169]),(6,[5125]),(7,[6148]),(8,[6657,3589]),(9,[5635]),(10,[2565]),(11,[5633]),(12,[1541]),(13,[5122,4611]),(14,[5120]),(15,[4097]),(16,[3075]),(17,[2563]),(18,[3072]),(19,[2560,1538,2049,1027]),(20,[1537,2048]),(21,[1536,3,514,1025]),(22,[512,1]),(23,[0])],
  evalPoly6 1024 48 4 4 4 ![5,3,1,4,3,5] [(8,[3]),(11,[6]),(13,[3]),(16,[6]),(17,[12]),(18,[3]),(21,[6]),(22,[12]),(23,[3]),(26,[6]),(27,[12]),(29,[24]),(32,[12]),(33,[3]),(34,[24])] [(5,[4]),(6,[4]),(7,[4]),(8,[4]),(10,[4]),(13,[12]),(14,[12]),(15,[12]),(16,[4,12]),(18,[12]),(24,[12])] [(8,[5]),(11,[5]),(13,[10]),(16,[10]),(17,[5]),(18,[15]),(21,[15]),(22,[10]),(23,[20]),(26,[20]),(27,[15]),(29,[5]),(32,[20]),(33,[30]),(34,[10])] [(0,[5125,7169,4614,6658,6147,1546]),(1,[3080,6144,4102,3591,5635,5124,1034]),(2,[3589,5633,3078,522]),(3,[1544,5120,2566,2055,10]),(4,[4608,2054,4099,3076,1033]),(5,[2053,1542]),(6,[520,3584,1030]),(7,[2563,1540,9]),(8,[518,2051]),(9,[6]),(10,[1536,5,1027,516]),(11,[1025,515]),(12,[512,3]),(13,[2]),(14,[1])],
  evalPoly6 1024 48 4 3 4 ![5,1,3,4,1,15] [(6,[1]),(7,[2]),(8,[3]),(9,[4]),(11,[1,6]),(12,[2]),(13,[3,8]),(14,[4]),(16,[1,6]),(17,[2,12]),(18,[3,8]),(19,[4]),(21,[1,6]),(22,[2,12])] [(7,[4]),(10,[4]),(15,[12]),(16,[4]),(18,[12]),(24,[12])] [(16,[15]),(17,[15]),(18,[15]),(19,[15]),(21,[15]),(23,[15]),(27,[15]),(31,[30]),(32,[30]),(34,[30])] [(0,[3074,4097]),(1,[4608,3585,2564]),(2,[5]),(3,[2052,2563]),(4,[3073,1540,2051]),(5,[2050,1028]),(6,[516,1539]),(7,[1027]),(8,[514,3]),(9,[2,2049]),(10,[2560]),(11,[1537]),(12,[513]),(13,[1,1536])],
  evalPoly6 1024 48 4 3 4 ![1,3,1,1,24,1] [(4,[3]),(5,[3]),(7,[3,6]),(8,[3,6]),(9,[3,6]),(13,[3,12]),(14,[6,12]),(15,[3,12]),(16,[6,12]),(18,[3,6,12]),(21,[6])] [(2,[1]),(4,[1,2,3]),(5,[1,2,3,4]),(7,[1,3,4,6]),(8,[2,4,6]),(10,[4,6]),(16,[4,12])] [(25,[1]),(26,[2]),(27,[3]),(28,[4]),(29,[5]),(30,[6]),(32,[8]),(34,[10]),(36,[12]),(39,[15])] [(0,[4610,4100]),(1,[4609]),(2,[4098,3587,4608,6]),(3,[2565,4097]),(4,[3586,3075]),(5,[2562]),(6,[2050]),(7,[1538]),(8,[1026]),(9,[2,513]),(10,[0])],
  evalPoly6 1024 48 4 3 3 ![1,1,3,1,1,24] [(3,[1,2]),(5,[1,2,3,4]),(7,[1,2,3,4,6]),(8,[2,3,4,6]),(9,[1,3,4,6,8]),(14,[2,4,6,8,12]),(16,[1,4,6,8,12]),(17,[2,12]),(18,[3,6,8,12]),(19,[4])] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(9,[3,6]),(13,[1]),(14,[2]),(15,[3,12])] [(25,[24]),(26,[24]),(28,[24]),(32,[24]),(36,[24])] [(0,[2052]),(1,[2051]),(2,[519,1540,2049,1029]),(3,[7]),(4,[6]),(5,[4]),(6,[3]),(7,[2]),(8,[1]),(9,[0])],
  evalPoly6 1024 48 2 4 3 ![5,8,3,1,1,15] [(13,[8]),(18,[8]),(23,[8]),(28,[8])] [(4,[1]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(12,[6]),(13,[1]),(14,[2]),(16,[4]),(18,[6,12])] [(16,[15]),(17,[15]),(18,[15]),(19,[15]),(21,[15]),(23,[15]),(27,[15]),(31,[30])] [(0,[521,3584,3075,2565,2055,1544]),(1,[2052,2562,1029,518,7]),(2,[1026,4,2048,1537,515]),(3,[0])],
  evalPoly6 1024 48 4 4 1 ![5,1,3,1,8,15] [(6,[1]),(7,[2]),(9,[4]),(11,[1,6]),(12,[2]),(13,[3,8]),(16,[1,6]),(17,[2,12]),(18,[3,8]),(19,[4]),(21,[1,6])] [(4,[1]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(12,[6]),(13,[1]),(14,[2]),(16,[4]),(18,[6,12])] [(23,[15]),(38,[30])] [(0,[512]),(1,[9]),(2,[8]),(3,[7]),(4,[6]),(5,[5]),(6,[4]),(7,[3]),(8,[2]),(9,[1]),(10,[0])],
  evalPoly6 1024 48 4 3 3 ![5,1,12,1,1,15] [(6,[1]),(7,[2]),(8,[3]),(9,[4]),(11,[1,6]),(12,[2]),(13,[3,8]),(14,[4]),(16,[1,6]),(17,[2,12]),(18,[3,8]),(19,[4])] [(13,[1]),(14,[2]),(15,[3]),(16,[4]),(18,[6]),(24,[12])] [(16,[15]),(17,[15]),(18,[15]),(19,[15]),(21,[15]),(23,[15]),(27,[15])] [(0,[3074,1029]),(1,[3073,2564,517]),(2,[3072,5]),(3,[2563]),(4,[2561,2051,1540]),(5,[1028]),(6,[2049,1539,516]),(7,[1027]),(8,[1025,514,1536,3]),(9,[1024,513,2]),(10,[512,1]),(11,[0])],
  evalPoly6 1024 48 2 2 1 ![5,3,1,1,24,5] [(8,[3]),(11,[6]),(13,[3]),(16,[6])] [(3,[1,2]),(6,[2,3,4]),(8,[2,4,6])] [(29,[5]),(34,[10])] [(0,[513]),(1,[2,512]),(2,[1]),(3,[0])],
  some (0, 0),
  some (0, 0),
  some (0, 0)
]
private def k6_polys_64 : List (Option (ℕ × ℕ)) := [
  evalPoly6 1024 64 5 4 6 ![1,3,1,4,3,1] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[3,6]),(9,[3,6]),(11,[3,6]),(13,[3,12]),(14,[6,12]),(15,[3,12]),(16,[6,12]),(17,[12]),(18,[3,6,12]),(20,[12]),(22,[12]),(23,[3]),(25,[24]),(26,[6,24]),(27,[3,12,24]),(29,[24]),(30,[6,24]),(32,[12,24]),(33,[3]),(36,[6,12,24]),(39,[24]),(42,[12]),(43,[3]),(44,[24]),(46,[6]),(48,[24]),(52,[12]),(54,[24])] [(5,[4]),(6,[4]),(7,[4]),(8,[4]),(10,[4]),(13,[12]),(14,[12]),(15,[12]),(16,[4,12]),(18,[12]),(24,[12])] [(4,[1]),(5,[2]),(7,[1,4]),(8,[2,5]),(9,[3,6]),(10,[4]),(11,[5,8]),(12,[6]),(13,[1,10]),(14,[2,8]),(15,[3,12]),(17,[5]),(18,[6,12,15]),(21,[15]),(22,[10]),(23,[20]),(25,[1]),(26,[2,20]),(27,[3,15,24]),(28,[4]),(29,[5]),(30,[6,24]),(32,[8,20]),(33,[30]),(36,[12,24,30]),(39,[15]),(42,[30]),(43,[40]),(44,[20]),(46,[40]),(48,[24]),(52,[40]),(54,[30])] [(0,[14344,12298,14854,15875,13321]),(1,[13832,16384,15874]),(2,[13831]),(3,[15872,13830,14341,13319,12809]),(4,[13829,15363,11274,14852]),(5,[12808]),(6,[15360,14850,10250]),(7,[12295,14848,14338,13827,9226]),(8,[12294,13315]),(9,[12293,12804]),(10,[11272,13824,11783]),(11,[10249]),(12,[10760,11781,11270]),(13,[10247]),(14,[8712,9223]),(15,[12288,9733]),(16,[10244]),(17,[8197,7176,7687,4618]),(18,[9220,7175,6664]),(19,[3082]),(20,[6152,9218,10240]),(21,[6150,9216,1546,8194,5639]),(22,[5128,1034]),(23,[3592,6148,5125,10,2569]),(24,[2056]),(25,[1542,5122]),(26,[1541,520,3076,1030]),(27,[1029,8,519]),(28,[4096,1540,517,6,2563]),(29,[3072,2050]),(30,[1024,514,3]),(31,[512,1])],
  evalPoly6 1024 64 5 3 6 ![1,1,3,4,1,3] [(3,[1,2]),(4,[1,2,3]),(6,[1,2,3,4]),(7,[1,2,3,4,6]),(8,[2,3,4,6]),(9,[1,3,4,6,8]),(10,[2,4,6,8]),(12,[2,4,6,8]),(13,[1,3,8,12]),(15,[3,12]),(16,[1,4,6,8,12]),(18,[3,6,8,12]),(21,[1,6]),(22,[2,12]),(23,[3,8]),(26,[2,6,24]),(27,[3,12,24]),(28,[4,8,24]),(29,[24]),(31,[1]),(32,[2,8,12,24]),(33,[3]),(34,[4,24]),(36,[6,12,24]),(39,[24]),(41,[1]),(42,[2,12]),(43,[3]),(44,[4,24]),(48,[8,24]),(52,[12])] [(7,[4]),(10,[4]),(15,[12]),(16,[4]),(18,[12]),(24,[12])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[6]),(9,[3,6]),(10,[6]),(11,[3]),(12,[6]),(13,[12]),(14,[6,12]),(15,[3,12]),(16,[12,15]),(17,[15]),(18,[6,12,15]),(19,[15]),(20,[12]),(21,[15]),(23,[15]),(25,[24]),(27,[3,15,24]),(28,[24]),(30,[6,24]),(31,[30]),(32,[24,30]),(33,[30]),(34,[30]),(36,[12,24,30]),(38,[30]),(39,[15]),(42,[30]),(48,[24]),(54,[30])] [(0,[16384]),(1,[13829,15364]),(2,[13317]),(3,[15362,14852,12805]),(4,[14340]),(5,[15872,14851]),(6,[11269]),(7,[13827]),(8,[13826,10245]),(9,[14849,11780,9733]),(10,[11268,12291]),(11,[14848,11267]),(12,[10243,7685]),(13,[10242]),(14,[9220,11777]),(15,[8196,9218,10753]),(16,[10241]),(17,[7172,8706]),(18,[3589]),(19,[7170]),(20,[5124,6658,9728,2053]),(21,[4612,1541]),(22,[5634,1029]),(23,[7169,8704,4099,5]),(24,[2563]),(25,[6144,516,1539]),(26,[5632,1538,4097]),(27,[515]),(28,[514,3073,3,4608]),(29,[2560]),(30,[512])],
  evalPoly6 1024 64 5 4 5 ![3,1,1,3,1,8] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(10,[4]),(11,[8]),(13,[1]),(14,[2,8]),(15,[3,12]),(16,[1,4]),(17,[2]),(18,[3,6,12]),(19,[4]),(23,[8]),(27,[3,12,24]),(28,[4]),(30,[6,24]),(31,[1]),(32,[2,8]),(33,[3]),(34,[4]),(36,[6,12,24]),(38,[8]),(39,[24]),(42,[12]),(48,[24])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[6]),(9,[3,6]),(10,[6]),(12,[6]),(13,[12]),(14,[12]),(15,[3,12]),(16,[12]),(18,[6,12]),(24,[12])] [(9,[8]),(10,[8]),(11,[8]),(12,[8]),(14,[8]),(16,[8]),(20,[8]),(25,[24]),(26,[24]),(27,[24]),(28,[24]),(30,[24]),(32,[8,24]),(36,[24]),(41,[40]),(42,[40]),(43,[40]),(44,[40]),(46,[40]),(48,[24,40]),(52,[40])] [(0,[9735,10244]),(1,[10243,9224]),(2,[9734,8713,10242]),(3,[9733,10241,8201,7179]),(4,[6157]),(5,[9731,9221,7177]),(6,[9730]),(7,[8198]),(8,[6666]),(9,[6156,7173,6665,9216,8195]),(10,[7683,6664,8705]),(11,[5644,8193,7682,6663]),(12,[7170,6154]),(13,[6153,7169,6662,7680,5643]),(14,[7168]),(15,[6149]),(16,[5635,5125,6145,3591,4614]),(17,[5124,3083]),(18,[2572,4611,4100,3589,5122,525]),(19,[3080,5121,4610]),(20,[3587,4609,4098]),(21,[3586]),(22,[3585]),(23,[524,3076,1547,2057]),(24,[1545,3074,1034,523]),(25,[1544,3073,2565,522]),(26,[8,2052,2562,519]),(27,[3,1536,1025,514])],
  evalPoly6 1024 64 5 4 5 ![1,8,3,1,1,3] [(9,[8]),(10,[8]),(11,[8]),(12,[8]),(13,[8]),(14,[8]),(16,[8]),(18,[8]),(20,[8]),(23,[8]),(25,[24]),(26,[24]),(27,[24]),(28,[8,24]),(29,[24]),(30,[24]),(32,[8,24]),(36,[24]),(38,[8]),(39,[24]),(44,[24]),(48,[8,24]),(54,[24])] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(10,[4]),(12,[6]),(13,[1]),(14,[2]),(15,[3,12]),(16,[4]),(18,[6,12]),(24,[12])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[6]),(9,[3,6]),(10,[6]),(11,[3]),(12,[6]),(14,[6,12]),(15,[3,12]),(16,[12,15]),(17,[15]),(18,[6,12,15]),(19,[15]),(20,[12]),(21,[15]),(23,[15]),(25,[24]),(26,[24]),(27,[3,15,24]),(28,[24]),(30,[6,24]),(31,[30]),(32,[24,30]),(33,[30]),(34,[30]),(36,[12,24,30]),(38,[30]),(39,[15]),(42,[30]),(48,[24])] [(0,[15875,15368]),(1,[14858,15367,14347]),(2,[14346]),(3,[13324,14345]),(4,[13834,15365,14344]),(5,[12300,13323]),(6,[11276,14853]),(7,[11786,11275]),(8,[14338]),(9,[12293]),(10,[11269,12802,10247,9736]),(11,[11779,13312,12801,8714,7692]),(12,[7180]),(13,[10245,6668,12288,11266,10756,9734]),(14,[9222,3597]),(15,[5644]),(16,[6665,9219,4620,8709,7687,6154]),(17,[6662,5128]),(18,[6660,5638,2060,8193,7682,3083]),(19,[6659,1548,5637,2571,4104]),(20,[4610,3589,522,5632,4100]),(21,[2563,1541,4096,3585,3074,1030,7,2052]),(22,[2])],
  evalPoly6 1024 64 6 4 4 ![1,1,3,1,8,3] [(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(6,[1,2,3,4]),(7,[1,2,3,4,6]),(8,[2,3,4,6]),(9,[1,3,4,6,8]),(11,[1,3,6,8]),(13,[1,3,8,12]),(14,[2,4,6,8,12]),(16,[1,4,6,8,12]),(17,[2,12]),(18,[3,6,8,12]),(20,[8,12]),(23,[3,8]),(24,[4,12]),(25,[1,24]),(26,[2,6,24]),(27,[3,12,24]),(28,[4,8,24]),(30,[6,24]),(31,[1]),(32,[2,8,12,24]),(33,[3]),(34,[4,24]),(36,[6,12,24]),(38,[8]),(41,[1]),(42,[2,12]),(43,[3]),(44,[4,24]),(46,[6]),(48,[8,24])] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(10,[4]),(12,[6]),(13,[1]),(14,[2]),(15,[3,12]),(16,[4]),(18,[6,12]),(24,[12])] [(11,[3]),(14,[6]),(20,[12]),(23,[15]),(27,[3]),(30,[6]),(32,[24]),(36,[12]),(38,[30]),(39,[15]),(48,[24]),(54,[30])] [(0,[5635,5128]),(1,[5127,5634]),(2,[5633]),(3,[5632]),(4,[4620,5125]),(5,[4108]),(6,[4619,5123]),(7,[5121]),(8,[3594,4615,4104,2061]),(9,[4103]),(10,[4613,2572,3591]),(11,[4101]),(12,[4611,2571]),(13,[1037]),(14,[3077,1548]),(15,[2566,3584]),(16,[3075,2565]),(17,[1546,525]),(18,[2563,3073,2054,1545]),(19,[3072,2562]),(20,[2051,2560]),(21,[2050]),(22,[1541,524,2049]),(23,[2048]),(24,[1539,1030,523]),(25,[521]),(26,[10,1026,519]),(27,[517,7]),(28,[516]),(29,[515,6]),(30,[5,514]),(31,[3,512]),(32,[1])],
  evalPoly6 1024 64 5 4 4 ![1,3,1,1,3,8] [(4,[3]),(5,[3]),(7,[3,6]),(8,[3,6]),(10,[6]),(13,[3,12]),(14,[6,12]),(15,[3,12]),(16,[6,12]),(18,[3,6,12]),(21,[6]),(24,[12]),(25,[24]),(26,[6,24]),(27,[3,12,24]),(29,[24]),(30,[6,24]),(32,[12,24]),(33,[3]),(34,[24]),(36,[6,12,24]),(39,[24]),(42,[12]),(43,[3]),(44,[24]),(46,[6]),(48,[24])] [(2,[1]),(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(6,[2,3,4]),(7,[1,3,4,6]),(8,[2,4,6]),(9,[3,6]),(10,[4,6]),(13,[1,12]),(14,[2,12]),(15,[3,12]),(16,[4,12]),(18,[6,12]),(24,[12])] [(11,[8]),(14,[8]),(20,[8]),(27,[24]),(30,[24]),(32,[8]),(36,[24]),(43,[40]),(46,[40]),(48,[24]),(52,[40])] [(0,[5126,4106]),(1,[3596]),(2,[5123,3594]),(3,[4104,5122,2574]),(4,[4102,3085]),(5,[4099,3590,4609,3083]),(6,[3082,2573]),(7,[3081,4097]),(8,[3587]),(9,[3080,3585]),(10,[3077]),(11,[2566]),(12,[2565]),(13,[1037,526]),(14,[2563,2053]),(15,[2051]),(16,[2560]),(17,[1539]),(18,[1538]),(19,[1537,1032]),(20,[1030,522]),(21,[1027]),(22,[518,1024]),(23,[517]),(24,[516,7]),(25,[5,514]),(26,[3,512])],
  evalPoly6 1024 64 5 3 5 ![1,1,12,1,1,3] [(2,[1]),(3,[1,2]),(4,[1,2,3]),(6,[1,2,3,4]),(7,[1,2,3,4,6]),(8,[2,3,4,6]),(9,[1,3,4,6,8]),(13,[1,3,8,12]),(14,[2,4,6,8,12]),(16,[1,4,6,8,12]),(18,[3,6,8,12]),(20,[8,12]),(22,[2,12]),(23,[3,8]),(24,[4,12]),(25,[1,24]),(26,[2,6,24]),(27,[3,12,24]),(28,[4,8,24]),(29,[24]),(31,[1]),(32,[2,8,12,24]),(34,[4,24]),(36,[6,12,24]),(38,[8]),(39,[24]),(41,[1]),(42,[2,12]),(43,[3]),(44,[4,24]),(46,[6])] [(13,[1]),(14,[2]),(15,[3]),(16,[4]),(18,[6]),(24,[12])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[6]),(9,[3,6]),(10,[6]),(11,[3]),(12,[6]),(13,[12]),(14,[6,12]),(15,[3,12]),(16,[12,15]),(18,[6,12,15]),(19,[15]),(20,[12]),(24,[12]),(25,[24]),(26,[24]),(27,[3,15,24]),(28,[24]),(30,[6,24]),(32,[24,30]),(33,[30]),(34,[30]),(36,[12,24,30]),(39,[15]),(42,[30]),(48,[24])] [(0,[14337]),(1,[14336]),(2,[12805,13828]),(3,[13827,12293]),(4,[11781,13826]),(5,[11269]),(6,[13315]),(7,[9733,12802,11780]),(8,[12801]),(9,[11778,10756,11267]),(10,[11265,10244]),(11,[10753,7685]),(12,[9730,9219]),(13,[9729]),(14,[9728,6149]),(15,[8705]),(16,[8704,5125]),(17,[8192,7172]),(18,[6660]),(19,[3589]),(20,[5636]),(21,[6657,6147,5124]),(22,[6145,5123,1029]),(23,[5632,4610,5121,3076]),(24,[4097,3586,3075]),(25,[3585,2563,1540]),(26,[3072,2050]),(27,[2560,1538,4,2049,1027]),(28,[1537]),(29,[1536,514,1025,3]),(30,[512,1])],
  evalPoly6 1024 64 5 4 5 ![5,3,1,4,3,5] [(8,[3]),(11,[6]),(13,[3]),(16,[6]),(17,[12]),(18,[3]),(21,[6]),(22,[12]),(23,[3]),(26,[6]),(27,[12]),(29,[24]),(32,[12]),(33,[3]),(34,[24]),(36,[6]),(39,[24]),(42,[12]),(43,[3]),(44,[24]),(46,[6])] [(5,[4]),(6,[4]),(7,[4]),(8,[4]),(10,[4]),(13,[12]),(14,[12]),(15,[12]),(16,[4,12]),(18,[12]),(24,[12])] [(8,[5]),(11,[5]),(13,[10]),(16,[10]),(17,[5]),(18,[15]),(21,[15]),(22,[10]),(23,[20]),(26,[20]),(27,[15]),(29,[5]),(32,[20]),(33,[30]),(34,[10]),(36,[30]),(39,[15]),(42,[30]),(43,[40]),(46,[40])] [(0,[9221,8710,9732,6154]),(1,[8198,9730,9220,5642]),(2,[7687,9219,6665,5130]),(3,[6152,9216,8705,7174,6663]),(4,[8704,7173,6662,6151,8195,5641,4106]),(5,[6150,7684]),(6,[5128]),(7,[4616,5637,5127,7171,2570]),(8,[5126,4615,6659,2058]),(9,[3592,6656,6145]),(10,[3080,6144,4102,3591,5635,1034]),(11,[3589,5633,3078,5123,2057,522]),(12,[1544,5120,2566,2055,10]),(13,[4608,2565,2054,1543,3076]),(14,[2053,1542,4098,3587]),(15,[4096,3585,3074,1031]),(16,[518,2562,2051]),(17,[2048,1537,6]),(18,[1536,5,1027,516]),(19,[1026]),(20,[1024,514,4])],
  evalPoly6 1024 64 5 3 4 ![5,1,3,4,1,15] [(6,[1]),(7,[2]),(8,[3]),(9,[4]),(11,[1,6]),(12,[2]),(13,[3,8]),(16,[1,6]),(17,[2,12]),(18,[3,8]),(19,[4]),(21,[1,6]),(22,[2,12]),(23,[3,8]),(24,[4]),(26,[6]),(27,[12]),(29,[24]),(31,[1]),(32,[2,12]),(33,[3]),(34,[4,24]),(36,[6]),(38,[8]),(41,[1])] [(7,[4]),(10,[4]),(15,[12]),(16,[4]),(18,[12]),(24,[12])] [(16,[15]),(17,[15]),(18,[15]),(19,[15]),(21,[15]),(23,[15]),(27,[15]),(31,[30]),(32,[30]),(33,[30]),(34,[30]),(36,[30]),(38,[30]),(39,[15]),(42,[30])] [(0,[7171,5125]),(1,[7170,6660]),(2,[6148]),(3,[6659]),(4,[6146]),(5,[5124]),(6,[5634,4612,3077]),(7,[4610,4099,6145]),(8,[4098,2565]),(9,[6656,3586,5633]),(10,[3076]),(11,[5632,3075,1541,4609]),(12,[3074,4097,1029]),(13,[2564,517,3585]),(14,[5]),(15,[3584]),(16,[2051]),(17,[516]),(18,[1026,2561,515]),(19,[514,3]),(20,[2,2049]),(21,[2560]),(22,[2048]),(23,[1]),(24,[0])],
  evalPoly6 1024 64 5 4 4 ![1,3,1,1,24,1] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6]),(8,[3,6]),(10,[6]),(11,[3,6]),(12,[6]),(13,[3,12]),(14,[6,12]),(15,[3,12]),(17,[12]),(18,[3,6,12]),(25,[24]),(26,[6,24]),(27,[3,12,24]),(30,[6,24]),(32,[12,24]),(33,[3]),(36,[6,12,24])] [(2,[1]),(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(6,[2,3,4]),(7,[1,3,4,6]),(8,[2,4,6]),(9,[3,6]),(10,[4,6]),(12,[6]),(13,[1,12]),(14,[2,12]),(18,[6,12]),(24,[12])] [(25,[1]),(26,[2]),(27,[3]),(28,[4]),(29,[5]),(30,[6]),(32,[8]),(34,[10]),(36,[12]),(39,[15]),(44,[20]),(48,[24]),(54,[30])] [(0,[6148,5641]),(1,[6147]),(2,[6146,5640]),(3,[6145,5639,5130]),(4,[5638,3085,6144]),(5,[5636]),(6,[5635]),(7,[4618]),(8,[5125,5633]),(9,[5124,3084,4107]),(10,[5123,4106,4616]),(11,[4614]),(12,[4613,3083]),(13,[3587,3077,4097]),(14,[1544,4096,3586,3076,2566]),(15,[3075,2565]),(16,[2051]),(17,[5,1027]),(18,[1026,1537,4,2048,515]),(19,[1,512])],
  evalPoly6 1024 64 5 4 3 ![1,1,3,1,1,24] [(3,[1,2]),(4,[1,2,3]),(7,[1,2,3,4,6]),(8,[2,3,4,6]),(9,[1,3,4,6,8]),(10,[2,4,6,8]),(12,[2,4,6,8]),(13,[1,3,8,12]),(15,[3,12]),(16,[1,4,6,8,12]),(17,[2,12]),(21,[1,6]),(22,[2,12]),(25,[1,24]),(26,[2,6,24]),(27,[3,12,24]),(28,[4,8,24]),(31,[1]),(32,[2,8,12,24]),(33,[3]),(34,[4,24])] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(10,[4]),(12,[6]),(13,[1]),(14,[2]),(15,[3,12]),(18,[6,12]),(24,[12])] [(25,[24]),(26,[24]),(27,[24]),(28,[24]),(30,[24]),(32,[24]),(36,[24]),(48,[24])] [(0,[3592]),(1,[3591,3084]),(2,[3589]),(3,[3588,2572]),(4,[3587]),(5,[3083,2060]),(6,[3584]),(7,[3082]),(8,[3080]),(9,[2059,3079]),(10,[2570]),(11,[1546]),(12,[3074]),(13,[9,2053]),(14,[2562,519,8]),(15,[2051,1541,2561,1030]),(16,[1029,1540]),(17,[1537,1026,4]),(18,[3,1025,514]),(19,[2]),(20,[1])],
  evalPoly6 1024 64 3 4 4 ![5,8,3,1,1,15] [(13,[8]),(18,[8]),(23,[8]),(28,[8]),(29,[24]),(34,[24]),(38,[8]),(39,[24])] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(10,[4]),(12,[6]),(13,[1]),(14,[2]),(15,[3,12]),(16,[4]),(18,[6,12]),(24,[12])] [(16,[15]),(17,[15]),(18,[15]),(19,[15]),(21,[15]),(23,[15]),(27,[15]),(31,[30]),(32,[30]),(33,[30]),(34,[30]),(36,[30]),(38,[30]),(39,[15]),(42,[30])] [(0,[7173,5642,4620,6663,6152,3085]),(1,[6659,3594,6148,5638,4105]),(2,[5123,4101,2572,4612,3590]),(3,[1036,4096,3585,3077,2058,2568]),(4,[524,3076,2567,2057,1547]),(5,[2053,2563,1031,520,9]),(6,[1539,517,2049,1028,6]),(7,[1027,5,2048,1538,516])],
  evalPoly6 1024 64 5 4 2 ![5,1,3,1,8,15] [(6,[1]),(8,[3]),(9,[4]),(11,[1,6]),(12,[2]),(13,[3,8]),(16,[1,6]),(17,[2,12]),(18,[3,8]),(19,[4]),(21,[1,6]),(23,[3,8]),(26,[6]),(28,[8]),(29,[24]),(31,[1]),(32,[2,12]),(33,[3]),(34,[4,24]),(36,[6])] [(4,[1]),(5,[2]),(6,[3]),(7,[1,4]),(8,[2]),(9,[3,6]),(10,[4]),(12,[6]),(13,[1]),(14,[2]),(15,[3,12]),(16,[4]),(18,[6,12]),(24,[12])] [(23,[15]),(38,[30]),(39,[15]),(54,[30])] [(0,[1536]),(1,[524]),(2,[1035]),(3,[522,1033]),(4,[521]),(5,[1031,520]),(6,[1029]),(7,[517,13,1028]),(8,[1027,516]),(9,[1026]),(10,[1024,513]),(11,[12]),(12,[10]),(13,[8]),(14,[7]),(15,[6]),(16,[5]),(17,[4]),(18,[3]),(19,[1])],
  evalPoly6 1024 64 5 3 4 ![5,1,12,1,1,15] [(6,[1]),(7,[2]),(8,[3]),(9,[4]),(11,[1,6]),(12,[2]),(13,[3,8]),(14,[4]),(16,[1,6]),(17,[2,12]),(18,[3,8]),(19,[4]),(21,[1,6]),(22,[2,12]),(23,[3,8]),(24,[4]),(27,[12]),(28,[8]),(29,[24]),(31,[1]),(32,[2,12]),(33,[3]),(34,[4,24])] [(13,[1]),(14,[2]),(15,[3]),(16,[4]),(18,[6]),(24,[12])] [(16,[15]),(17,[15]),(18,[15]),(19,[15]),(21,[15]),(23,[15]),(27,[15]),(31,[30]),(32,[30]),(33,[30]),(34,[30]),(36,[30]),(38,[30]),(39,[15]),(42,[30])] [(0,[7171,5125]),(1,[7170,4613]),(2,[7169]),(3,[7168,6659,3589]),(4,[6657,6146]),(5,[6656,6145]),(6,[6144,5634,3077]),(7,[5633,5123]),(8,[4610]),(9,[5120,4609,4098,2565]),(10,[4608,3586]),(11,[4096,3585,2053]),(12,[3075,1541]),(13,[3074,1029]),(14,[3073,517]),(15,[3072,5]),(16,[2051,1540]),(17,[2560,2050,1028]),(18,[2049]),(19,[1537,1026]),(20,[1536,1025,514,3]),(21,[513,2]),(22,[512,1])],
  evalPoly6 1024 64 4 4 3 ![5,3,1,1,24,5] [(8,[3]),(11,[6]),(13,[3]),(16,[6]),(17,[12]),(18,[3]),(21,[6]),(22,[12]),(23,[3]),(26,[6]),(27,[12]),(29,[24]),(32,[12]),(33,[3])] [(2,[1]),(3,[1,2]),(4,[1,2,3]),(6,[2,3,4]),(7,[1,3,4,6]),(8,[2,4,6]),(9,[3,6]),(12,[6]),(13,[1,12]),(14,[2,12]),(18,[6,12])] [(29,[5]),(34,[10]),(39,[15]),(44,[20]),(54,[30])] [(0,[2048,1543]),(1,[1542,1033]),(2,[1540,1031]),(3,[1538,521,1030]),(4,[1029,520,10,1537]),(5,[1028,519]),(6,[1026,9,518]),(7,[517,1025,8]),(8,[516,7]),(9,[514,6]),(10,[5,513]),(11,[3]),(12,[1]),(13,[0])],
  evalPoly6 1024 64 3 3 2 ![5,3,1,1,3,40] [(8,[3]),(11,[6]),(13,[3]),(16,[6]),(17,[12]),(18,[3])] [(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(7,[1,3,4,6]),(8,[2,4,6]),(10,[4,6]),(13,[1,12])] [(43,[40]),(46,[40]),(52,[40])] [(0,[1025,6,517]),(1,[515,5]),(2,[514,4]),(3,[2]),(4,[1]),(5,[0])],
  evalPoly6 1024 64 2 2 2 ![15,1,1,3,1,40] [(16,[1]),(17,[2]),(18,[3]),(19,[4])] [(4,[3]),(5,[3]),(6,[3]),(7,[3,6])] [(41,[40]),(42,[40]),(43,[40]),(44,[40])] [(0,[3,1536,1025,514]),(1,[513,2]),(2,[1]),(3,[0])],
  some (0, 0)
]

private def k6_rinfoTree : BTree (ℕ × Bool) := (mkTree (0, false) 7 k6_rinfo).1
private def k6_creqTree : BTree (Fin 6 → ℕ) := (mkTree ![1,1,1,1,1,1] 5 k6_creqs).1

private def k6_checkRinfo : ℕ → Bool
  | 0 => true
  | r' + 1 =>
    let r := r'
    let (idx, fl) := treeGet 7 r k6_rinfoTree
    let creq := treeGet 5 idx k6_creqTree
    let ok := (idx < 18) && (List.finRange 6).all (fun i =>
      cleanReq 6 r i.val == (if fl then creq (Fin.rev i) else creq i))
    ok && k6_checkRinfo r'

private lemma k6_checkRinfo_sound :
    ∀ m, k6_checkRinfo m = true → ∀ r < m,
      let (idx, fl) := treeGet 7 r k6_rinfoTree
      let creq := treeGet 5 idx k6_creqTree
      idx < 18 ∧ ∀ i : Fin 6, cleanReq 6 r i.val = (if fl then creq (Fin.rev i) else creq i)
  | 0, _, _, hr => by omega
  | m + 1, h, r, hr => by
    unfold k6_checkRinfo at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    by_cases heq : r = m
    · subst heq; exact ⟨h.1.1, fun i => h.1.2 i (List.mem_finRange i)⟩
    · exact k6_checkRinfo_sound m h.2 r (by omega)

private theorem k6_rinfo_ok : k6_checkRinfo 120 = true := by decide +kernel

private def k6_hitS (S : ℕ) (tP : BTree (ℕ × ℕ)) (q m : ℕ) : Bool :=
  (List.range 5).any (fun c =>
    let r := (q + 120 - c) % 120
    let (idx, fl) := treeGet 7 r k6_rinfoTree
    let (P, _) := treeGet 5 idx tP
    let B := if fl then 5 * S - (c * S + m) else c * S + m
    (P / 1024 ^ B) % 1024 != 0)

private def k6_extractOpts : List (Option (ℕ × ℕ)) → Option (List (ℕ × ℕ))
  | [] => some []
  | none :: _ => none
  | some (P, C) :: rest =>
    if C < 1024 then
      match k6_extractOpts rest with
      | none => none
      | some tl => some ((P, C) :: tl)
    else none

private def k6_checkAllQ (t48 t64 : BTree (ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | q' + 1 =>
    let q := q'
    let okQ := (List.range 48).all (fun m =>
      k6_hitS 48 t48 q m ||
      (List.range 4).all (fun t =>
        let n0 := 48 * q + m + 5760 * t
        k6_hitS 64 t64 ((n0 / 64) % 120) (n0 % 64)))
    okQ && k6_checkAllQ t48 t64 q'

private def k6_runDualCheck : Bool :=
  match k6_extractOpts k6_polys_48, k6_extractOpts k6_polys_64 with
  | some l48, some l64 =>
    let t48 := (mkTree (0, 0) 5 l48).1
    let t64 := (mkTree (0, 0) 5 l64).1
    k6_checkAllQ t48 t64 120
  | _, _ => false

set_option maxHeartbeats 4000000 in
private theorem k6_dual_ok : k6_runDualCheck = true := by decide +kernel

private lemma k6_extract_sound (S : ℕ) :
    ∀ (opts : List (Option (ℕ × ℕ))) (reqs : List (Fin 6 → ℕ)) (res : List (ℕ × ℕ))
      (hlen : opts.length = reqs.length),
      (∀ (j : ℕ) (hj1 : j < opts.length) (hj2 : j < reqs.length),
        ∀ P C, opts[j]'hj1 = some (P, C) → IsValidPoly 1024 P C (HasMomentWitness 6 S (reqs[j]'hj2))) →
      k6_extractOpts opts = some res →
      res.length = reqs.length ∧
      ∀ (j : ℕ) (hj1 : j < res.length) (hj2 : j < reqs.length),
        (res[j]'hj1).2 < 1024 ∧ IsValidPoly 1024 (res[j]'hj1).1 (res[j]'hj1).2 (HasMomentWitness 6 S (reqs[j]'hj2))
  | [], [], res, _, _, h => by
    simp only [k6_extractOpts, Option.some.injEq] at h; subst h; simp
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | opt :: orest, rq :: rrest, res, hlen, hsound, h => by
    cases opt with
    | none => simp [k6_extractOpts] at h
    | some pc =>
      simp only [k6_extractOpts] at h
      split_ifs at h with hC
      cases hr : k6_extractOpts orest with
      | none => simp [hr] at h
      | some tl =>
        simp only [hr, Option.some.injEq] at h
        subst h
        have hlen' : orest.length = rrest.length := by simpa using hlen
        have hsound' : ∀ (j : ℕ) (hj1 : j < orest.length) (hj2 : j < rrest.length),
            ∀ P C, orest[j]'hj1 = some (P, C) → IsValidPoly 1024 P C (HasMomentWitness 6 S (rrest[j]'hj2)) := by
          intro j hj1 hj2 P C heq; exact hsound (j + 1) (by simp; omega) (by simp; omega) P C heq
        obtain ⟨htl_len, htl_s⟩ := k6_extract_sound S orest rrest tl hlen' hsound' hr
        refine ⟨by simp [htl_len], ?_⟩
        intro j hj1 hj2
        cases j with
        | zero => exact ⟨hC, hsound 0 (by simp) (by simp) pc.1 pc.2 rfl⟩
        | succ j' => exact htl_s j' (by simp at hj1; omega) (by simp at hj2; omega)

private lemma k6_hitS_sound {S Q m : ℕ} {lP : List (ℕ × ℕ)}
    (hQ : 6 ≤ Q) (hm : m < S) (hlen : lP.length = 18)
    (hvalid : ∀ (j : ℕ) (hj : j < 18),
      (lP[j]'(by omega)).2 < 1024 ∧
      IsValidPoly 1024 (lP[j]'(by omega)).1 (lP[j]'(by omega)).2
        (HasMomentWitness 6 S (k6_creqs[j]'(by simp [k6_creqs]; omega))))
    (hhit : k6_hitS S (mkTree (0, 0) 5 lP).1 (Q % 120) m = true) :
    sumWithLcm 6 (Q * S + m) := by
  dsimp only [k6_hitS] at hhit
  rw [List.any_eq_true] at hhit
  obtain ⟨c, hc_mem, hc_ok⟩ := hhit
  have hc5 : c < 5 := List.mem_range.mp hc_mem
  have hc : c < 6 := by omega
  have hr_eq : (Q % 120 + 120 - c) % 120 = (Q - c) % 120 := by omega
  rw [hr_eq] at hc_ok
  have hrinfo := k6_checkRinfo_sound 120 k6_rinfo_ok ((Q - c) % 120) (Nat.mod_lt _ (by decide))
  rcases hpair : treeGet 7 ((Q - c) % 120) k6_rinfoTree with ⟨idx, fl⟩
  rw [hpair] at hrinfo hc_ok
  dsimp only at hrinfo hc_ok
  obtain ⟨hidx, hreq_eq⟩ := hrinfo
  have hcreq_eq : treeGet 5 idx k6_creqTree = k6_creqs[idx]'(by simp [k6_creqs]; omega) :=
    treeGet_mkTree_eq _ 5 k6_creqs idx (by omega) (by simp [k6_creqs]; omega)
  rw [hcreq_eq] at hreq_eq
  have hP_eq : treeGet 5 idx (mkTree (0, 0) 5 lP).1 = lP[idx]'(by omega) :=
    treeGet_mkTree_eq _ 5 lP idx (by omega) (by omega)
  rw [hP_eq] at hc_ok
  simp only [bne_iff_ne, ne_eq] at hc_ok
  obtain ⟨hC_lt, hpoly⟩ := hvalid idx hidx
  have hw := hpoly.extract hC_lt hc_ok
  cases fl with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hw hreq_eq
    exact sumWithLcm_of_moment_witness (by decide) (by decide) hQ hc (by simpa [hreq_eq] using hw)
  | true =>
    simp only [↓reduceIte] at hw hreq_eq
    have hcs : c * S + S ≤ 5 * S := by
      have : (c + 1) * S ≤ 5 * S := Nat.mul_le_mul_right S (by omega)
      linarith
    have hB_le : c * S + m ≤ 5 * S := by omega
    have hmir := moment_witness_mirror (show 5 * S - (c * S + m) ≤ (6 - 1) * S by omega) hw
    have hsub : (6 - 1) * S - (5 * S - (c * S + m)) = c * S + m := by omega
    rw [hsub] at hmir
    exact sumWithLcm_of_moment_witness (by decide) (by decide) hQ hc (by simpa [hreq_eq] using hmir)

private lemma k6_checkAllQ_sound (t48 t64 : BTree (ℕ × ℕ)) :
    ∀ m, k6_checkAllQ t48 t64 m = true →
      ∀ q < m, ∀ r < 48,
        k6_hitS 48 t48 q r = true ∨
        ∀ t < 4, let n0 := 48 * q + r + 5760 * t
          k6_hitS 64 t64 ((n0 / 64) % 120) (n0 % 64) = true
  | 0, _, _, hq => by omega
  | m + 1, h, q, hq => by
    unfold k6_checkAllQ at h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    by_cases heq : q = m
    · subst heq
      intro r hr
      rcases h.1 r (List.mem_range.mpr hr) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (fun t ht => h2 t (List.mem_range.mpr ht))
    · exact k6_checkAllQ_sound t48 t64 m h.2 q (by omega)

private theorem k6_tail (n : ℕ) (hn : 384 ≤ n) : sumWithLcm 6 n := by
  have hrun := k6_dual_ok
  unfold k6_runDualCheck at hrun
  cases he48 : k6_extractOpts k6_polys_48 with
  | none => simp [he48] at hrun
  | some l48 =>
    cases he64 : k6_extractOpts k6_polys_64 with
    | none => simp [he48, he64] at hrun
    | some l64 =>
      simp only [he48, he64] at hrun
      have hs48 : ∀ (j : ℕ) (hj1 : j < k6_polys_48.length) (hj2 : j < k6_creqs.length),
          ∀ P C, k6_polys_48[j]'hj1 = some (P, C) →
            IsValidPoly 1024 P C (HasMomentWitness 6 48 (k6_creqs[j]'hj2)) := by
        intro j hj1 hj2 P C heq
        have hj18 : j < 18 := by simpa [k6_polys_48] using hj1
        interval_cases j <;> (
          simp only [k6_polys_48, k6_creqs, List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
          first
          | (simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact IsValidPoly.zero)
          | exact evalPoly6_sound heq)
      have hs64 : ∀ (j : ℕ) (hj1 : j < k6_polys_64.length) (hj2 : j < k6_creqs.length),
          ∀ P C, k6_polys_64[j]'hj1 = some (P, C) →
            IsValidPoly 1024 P C (HasMomentWitness 6 64 (k6_creqs[j]'hj2)) := by
        intro j hj1 hj2 P C heq
        have hj18 : j < 18 := by simpa [k6_polys_64] using hj1
        interval_cases j <;> (
          simp only [k6_polys_64, k6_creqs, List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
          first
          | (simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact IsValidPoly.zero)
          | exact evalPoly6_sound heq)
      obtain ⟨hlen48, hv48⟩ := k6_extract_sound 48 k6_polys_48 k6_creqs l48 rfl hs48 he48
      obtain ⟨hlen64, hv64⟩ := k6_extract_sound 64 k6_polys_64 k6_creqs l64 rfl hs64 he64
      have hlen48' : l48.length = 18 := by simpa [k6_creqs] using hlen48
      have hlen64' : l64.length = 18 := by simpa [k6_creqs] using hlen64
      let Q48 := n / 48
      let m48 := n % 48
      let q48 := Q48 % 120
      have h48_or_64 := k6_checkAllQ_sound _ _ 120 hrun q48 (Nat.mod_lt _ (by decide)) m48 (Nat.mod_lt _ (by decide))
      rcases h48_or_64 with h48 | h64
      · have hres := k6_hitS_sound (S := 48) (Q := Q48) (m := m48) (by dsimp [Q48]; omega)
          (Nat.mod_lt _ (by decide)) hlen48' (fun j hj => hv48 j (by omega) (by simp [k6_creqs]; omega)) h48
        rwa [show Q48 * 48 + m48 = n by dsimp [Q48, m48]; omega] at hres
      · let t := (n / 5760) % 4
        have ht : t < 4 := Nat.mod_lt _ (by decide)
        have h64t := h64 t ht
        let n0 := 48 * q48 + m48 + 5760 * t
        change k6_hitS 64 (mkTree (0, 0) 5 l64).1 ((n0 / 64) % 120) (n0 % 64) = true at h64t
        have hmod : n % 23040 = n0 % 23040 := by dsimp only [n0, q48, Q48, m48, t]; omega
        have hq64 : (n0 / 64) % 120 = (n / 64) % 120 := by omega
        have hm64 : n0 % 64 = n % 64 := by omega
        rw [hq64, hm64] at h64t
        have hres := k6_hitS_sound (S := 64) (Q := n / 64) (m := n % 64) (by omega)
          (Nat.mod_lt _ (by decide)) hlen64' (fun j hj => hv64 j (by omega) (by simp [k6_creqs]; omega)) h64t
        rwa [show n / 64 * 64 + n % 64 = n by omega] at hres

private theorem lcm_6_above (n : ℕ) (hn : 33 ≤ n) : sumWithLcm 6 n := by
  by_cases h1 : n ≤ 264
  · exact k6_r1_lo n hn h1
  · by_cases h2 : n < 384
    · exact sumWithLcm_of_witnessTable 6 265 k6_mid k6_mid_ok n (by omega)
        (by change n < 265 + 119; omega)
    · exact k6_tail n (by omega)


/- Case k = 7 (N = 40, S = 120, 10 canonical certs + 2 pair certs) -/

private def k7_ch0 : List ℕ := [1,2,3,4,5,6,7,8,9,10]
private def k7_ch1 : List ℕ := [1,10,20,30,40,48,56,63,72,80,90]
private def k7_ch2 : List ℕ := [1,90,180,252,336,420,504,560,630,720]
private theorem k7_r1_init (n : ℕ) (h1 : 40 ≤ n) (h2 : n < 840) : sumWithLcm 7 n := by
  have h0 := divSum_zero (F := 5040)
  have h1 := divSum_step h0 k7_ch0 (by decide +kernel) (by decide)
  have h2 := divSum_step h1 k7_ch1 (by decide +kernel) (by decide)
  have h3 := divSum_step h2 k7_ch2 (by decide +kernel) (by decide)
  obtain ⟨xs, hlen, hall, hsum⟩ := h3 (n - 37)
    (by refine le_trans ?_ (show 3 ≤ n - 37 by omega); decide)
    (by refine le_trans (show n - 37 ≤ 820 by omega) ?_; decide)
  have hres := sumWithLcm_of_r1_lists 7 [16,9,5,7] xs (by simp [hlen])
    (by decide) (fun x hx => (hall x hx).1) (fun x hx => (hall x hx).2) (by decide)
  have heq : ([16,9,5,7] : List ℕ).sum + xs.sum = n := by
    rw [hsum]; change 37 + (n - 37) = n; omega
  rwa [heq] at hres

private def k7_g0_0 : List (ℕ × List ℕ) := [(4,[1,2,3]),(5,[1,2,3,4]),(6,[1,2,3,4,5]),(7,[1,2,3,4,5,6]),(8,[2,3,4,5,6]),(9,[1,3,4,5,6,8]),(11,[1,2,3,5,6,8,10]),(13,[1,3,4,5,8,10,12]),(14,[2,4,5,6,8,10,12]),(16,[1,4,6,8,10,12,15]),(17,[1,2,5,8,12,15]),(18,[2,3,6,8,10,12,15]),(19,[1,3,4,10,15]),(20,[2,4,5,8,10,12,15]),(23,[3,5,8,15,20]),(25,[1,5,10,15,20,24]),(26,[2,6,8,10,20,24]),(32,[2,8,12,20,24,30]),(35,[5,15,20,30]),(36,[6,12,20,24,30]),(44,[4,8,20,24,40]),(45,[5,15,30,40]),(48,[3,8,12,24,30,40]),(50,[2,5,10,20,30,40]),(60,[12,15,20,24,30,40]),(63,[3,15,60]),(70,[10,30,40,60]),(80,[8,20,40,60]),(84,[4,12,24,60]),(90,[10,30,60]),(92,[2,12,20]),(96,[6,24,60])]
private def k7_g0_1 : List (ℕ × List ℕ) := [(11,[3,6]),(13,[3,12]),(14,[6,12]),(15,[3,6,12]),(16,[6,12,15]),(18,[3,6,12,15]),(21,[3,6,12,15]),(27,[3,12,15,24]),(30,[6,12,15,24]),(36,[6,12,24,30]),(39,[3,15,24,30]),(48,[3,12,24,30]),(51,[3,6,15]),(54,[6,24,30]),(60,[12,15,24,30]),(63,[3,15,60]),(66,[6,30,60]),(69,[24,60]),(70,[30,60]),(72,[12,24,60]),(75,[3,15,30,60]),(84,[12,24,60]),(92,[12]),(96,[6,24,60])]
private def k7_g0_2 : List (ℕ × List ℕ) := [(11,[5,10]),(12,[10]),(14,[5,10]),(15,[5,10]),(16,[10,15]),(17,[5,15]),(18,[10,15]),(19,[10,15]),(20,[5,10,15]),(23,[5,15,20]),(24,[15,20]),(25,[5,10,15,20]),(26,[10,20]),(29,[5,20]),(30,[10,15,20]),(32,[20,30]),(33,[15,30]),(35,[5,15,20,30]),(38,[20,30]),(40,[10,20,30]),(41,[5,40]),(45,[5,15,30,40]),(50,[5,10,20,30,40]),(55,[10,15,40]),(60,[15,20,30,40])]
private def k7_g0_3 : List (ℕ × List ℕ) := [(25,[15]),(31,[15,30]),(33,[15,30]),(35,[15,30]),(39,[15,30]),(45,[15,30]),(60,[15,30]),(63,[15,60]),(66,[30,60]),(70,[30,60])]
private def k7_g0_4 : List (ℕ × List ℕ) := [(41,[40]),(42,[40]),(43,[40]),(44,[40]),(46,[40]),(48,[40]),(49,[40]),(52,[40]),(55,[40])]
private def k7_g0_5 : List (ℕ × List ℕ) := [(40,[30]),(45,[15,30]),(48,[3]),(50,[30]),(52,[12]),(55,[15]),(60,[15,30]),(63,[3]),(65,[60]),(66,[6]),(69,[24]),(70,[30,60]),(72,[12])]
private def k7_g0_6 : List (ℕ × List ℕ) := [(11,[2]),(13,[4]),(14,[5]),(19,[1,10]),(21,[3,12]),(24,[6,15]),(26,[8]),(33,[15,24]),(38,[2,20]),(39,[3,30]),(41,[5]),(42,[6,24]),(48,[3,12,30]),(51,[6,15]),(55,[10]),(60,[15,24]),(65,[20]),(66,[30]),(69,[24,60])]
private def k7_g1_0 : List (ℕ × List ℕ) := [(2,[1]),(3,[1,2]),(4,[1,2,3]),(5,[1,2,3,4]),(6,[2,3,4]),(7,[1,3,4,6]),(8,[2,4,6]),(9,[1,3,6]),(10,[2,4,6,9]),(11,[3,9]),(12,[4,6,9]),(13,[1,9,12]),(14,[2,6,12]),(15,[3,9,12]),(18,[2,6,12]),(20,[4,12,18]),(25,[1,9]),(28,[4,12])]
private def k7_g1_1 : List (ℕ × List ℕ) := [(6,[4]),(12,[4]),(13,[12]),(14,[12]),(16,[4,12]),(18,[12]),(20,[4,12]),(28,[4,12]),(36,[12]),(38,[36]),(44,[36]),(52,[4,36])]
private def k7_g1_2 : List (ℕ × List ℕ) := [(37,[36]),(38,[36]),(39,[36]),(40,[36]),(42,[36]),(44,[36]),(48,[36]),(52,[36]),(60,[36]),(84,[36])]
private def k7_g1_3 : List (ℕ × List ℕ) := [(5,[2]),(7,[1,4]),(9,[3,6]),(12,[6,9]),(15,[3,9,12]),(18,[6,12]),(21,[9,18]),(24,[12,18]),(25,[1]),(30,[6,18]),(42,[18,36]),(52,[4]),(60,[12,36])]
private def k7_g1_4 : List (ℕ × List ℕ) := [(7,[4]),(10,[4]),(15,[12]),(16,[4]),(18,[12]),(24,[12]),(28,[4]),(36,[12]),(39,[36]),(42,[36]),(48,[36]),(52,[4]),(60,[12,36])]
private def k7_g1_5 : List (ℕ × List ℕ) := [(49,[1]),(50,[2]),(66,[18])]
private def k7_g2_0 : List (ℕ × List ℕ) := [(11,[18433]),(12,[18433,18434]),(13,[18433,18434,18435]),(14,[18433,18434,18435,18436]),(15,[18434,18435,18436,18437]),(16,[18433,18435,18436,18437,18438]),(18,[18433,18435,18437,18438,18440]),(20,[18435,18437,18440,18442,36865]),(22,[18433,18437,18442,18444,36865,36866,36867]),(23,[18434,18438,18440,18442,18444,36865,36866,36867,36868]),(25,[18436,18440,18442,18444,18447,36865,36867,36868,36869,36870]),(27,[18434,18438,18442,18444,18447,36865,36867,36869,36870,36872]),(29,[18436,18440,18444,36867,36869,36872,36874]),(30,[18437,18447,18452,36868,36870,36872,36874]),(34,[18433,18456,36868,36872,36874,36876,36879]),(37,[18436,18444,18452,18456,36867,36879]),(39,[18438,18456,36869,36879,36884,73729,73730]),(41,[18440,18452,18456,18462,36879,36884,73729,73730,73731,73732]),(43,[18442,18462,36865,36888,73729,73731,73732,73733,73734]),(45,[18444,18452,18456,18462,36867,36879,36888,73729,73731,73733,73734,73736]),(49,[18456,36879,36894,73729,73733,73738,73740,92161,92162,92163]),(50,[18472,36872,36884,36888,36894,73730,73734,73736,73738,73740,92161,92162,92163,92164]),(52,[18472,36874,36894,73732,73736,73738,73740,73743,92161,92163,92164,92165,92166]),(54,[36876,36884,36888,36894,73730,73734,73738,73740,73743,92161,92163,92165,92166,92168]),(57,[18456,18472,36879,73733,73743,73748,92164,92166,92168,92170]),(58,[18433,36888,73734,73738,73748,92161,92165,92170,92172]),(62,[18437,36884,36904,73730,73738,73748,73752,92161,92165,92175]),(63,[18438,18462,73731,73743,73752,92162,92170,92172,92175]),(72,[18447,18492,36870,36894,73740,73748,73752,73758,92163,92175,92184])]
private def k7_g2_1 : List (ℕ × List ℕ) := [(10,[2051,2054,4102,6147,6150,8195,10243,12291]),(12,[2051,4102,6147,6150,8198,10243,10246,12291,16387]),(15,[2054,2060,4108,6150,8195,12291,12294,16387,16390,18435,20483]),(17,[2060,2063,4099,4108,6150,6156,8204,12291,16387,16390,18438,20483,20486,24579]),(20,[2051,2063,4102,4108,4111,6159,8204,8207,10243,10252,12294,12300,20486,24582,30723,32771]),(21,[2060,4099,4111,6150,6156,6159,8207,10252,10255,12291,12300,16396,24579,24582,30723,32771]),(24,[2063,4102,6159,8204,10243,10255,12294,12300,12303,16396,16399,18444,20486,20492,30723,30726,32774,36867,40963]),(28,[2051,2063,2072,4120,6168,8204,10255,12294,18435,18447,20492,20495,24588,24591,30732,32774,40966,49155]),(33,[2072,2078,4111,4126,6150,6168,10252,12291,12303,12312,16408,20495,24591,30732,30735,32783,36876,40972,49155,49158]),(42,[4120,6159,8222,12300,12312,12318,16414,18462,20504,20510,24582,30723,30735,30744,32792,49164,49167,61446,73731]),(45,[6174,10264,12303,18444,18456,18462,24606,36867,36879,36888,40984,49167,61452,73731,73734,81923]),(49,[2072,6174,18456,20495,30750,32798,36879,36894,49176,61443,61455,73740,81923,81926,92163]),(63,[2108,4156,6156,18438,18462,24579,30744,49167,61470,73731,73743,73752,81935,92172,92175,98307,98316]),(64,[2063,2108,4156,6204,8204,20486,20510,32792,49176,61470,73740,73752,81932,92163,92175,98316,98319,122883]),(66,[4156,6159,6204,8252,10300,12300,24582,24606,30723,36888,49182,61452,61464,61470,73752,81944,92175,98310,98316,98319,122883]),(67,[2108,6204,8207,8252,10300,12348,32771,73743,73758,81923,81935,81944,92166,98307,98319,122883,122886]),(87,[6204,18462,30744,30780,49167,49212,73731,92190,98319,122883,122895,122904,147459,147468,163843,163846]),(96,[24636,36894,41020,49176,49212,61500,92163,122892,122904,122910,147468,163852,163855,184323]),(99,[30780,73743,73788,92166,92190,98307,122895,147459,147471,147480,163843,163855,184323,184326])]
private def k7_g2_2 : List (ℕ × List ℕ) := [(23,[10246,10252,10255,20492,30726]),(25,[10252,20483,20492,30726,40963]),(28,[10255,20486,20492,20495,30732,40966]),(29,[10252,20483,20495,30726,30732,40963,40966]),(32,[10243,10255,10264,20486,30735,40966]),(37,[10264,10270,20483,20495,20504,30726,40975,61443,61446]),(41,[10252,10264,10270,20495,20510,30744,40975,61443]),(42,[20504,20510,30723,30735,30744,40966,61446]),(45,[10264,30726,30744,40984,61443,61452,81923]),(46,[20492,20504,20510,30735,30750,40984,61452,61455,81923]),(47,[10270,30744,30750,40963,40975,40984,61455,81923,81926]),(50,[20504,40966,40984,61452,81926,92163]),(52,[20510,40984,40990,61446,81926,92163,92166]),(53,[10264,30750,40990,61455,81932,92166]),(54,[30735,40990,61452,81926,81932,92163,92166]),(56,[10243,20510,40972,40984,40990,61464,81932,81935,92163]),(57,[30750,61443,61455,61464,81935,92166]),(58,[20504,40990,61452,61464,81926,81932,81935,92172]),(61,[20483,30750,61455,61470,81935,92172,92175]),(62,[40990,61464,61470,81926,92175]),(63,[30744,61470,81935,92166,92172,92175]),(65,[10252,81944,92172,122883]),(67,[10300,81923,81935,81944,92166,122883,122886]),(68,[10255,10300,40984,61470,81932,81944,92175,122886]),(71,[10300,20540,40963,81935,81950,92184,122883]),(76,[20540,30780,81932,81944,81950,92175,92190,122892,122895]),(78,[20540,30735,30780,61464,81950,92190,122886,122892,122895]),(79,[30780,81935,92190,122883,122895]),(81,[10300,30780,41020,61443,92172,92184,92190,122895]),(83,[10270,30780,40975,41020,92190,122895]),(85,[92184,122904,163843]),(87,[30744,30780,92190,122883,122895,122904,163843,163846]),(88,[20510,41020,81944,122892,122904,163846]),(90,[61452,122886,122904,163846]),(91,[30780,61500,81923,122895,122910,163843]),(93,[30750,61455,61500,92184,122910,163852]),(94,[20540,61500,81926,81950,122910,163846,163852,184323]),(95,[163843,163852,184323]),(96,[41020,61500,92163,122892,122904,122910,163852,163855,184323]),(99,[30780,92166,92190,122895,163843,163855,184323,184326]),(102,[61464,61500,81980,122910,163846,184326])]
private def k7_g2_3 : List (ℕ × List ℕ) := [(44,[32780,32792]),(52,[32780,32792,32798,98307]),(57,[98307,98310]),(64,[32792,98316,98319]),(67,[32771,98307,98319]),(70,[32774,32798,98310]),(79,[32783,32828,98319,98334]),(88,[32792,32828,98328,163846])]
private def k7_g2_4 : List (ℕ × List ℕ) := [(35,[6168,10264,16408,18456,20504]),(41,[2072,10264,18456,30744,32792]),(42,[4120,12312,20504,24600,30744,32792]),(45,[10264,18456,30744,36888,40984]),(52,[8216,24600,32792,40984,49176]),(60,[24600,40984,49176,61464]),(72,[49176,73752,81944,92184]),(76,[8216,73752,81944,98328]),(80,[16408,81944,98328]),(88,[32792,81944,98328,122904]),(92,[40984,122904]),(96,[49176,98328,122904]),(97,[147480]),(100,[122904,147480]),(108,[73752,122904,147480,163864])]
private def k7_g2_5 : List (ℕ × List ℕ) := [(40,[20504,30744]),(55,[30744,61464]),(56,[40984,61464]),(60,[40984,61464]),(66,[61464,81944]),(68,[40984,81944]),(70,[61464,81944,92184]),(72,[81944,92184]),(77,[10264,92184]),(80,[81944])]
private def k7_g2_6 : List (ℕ × List ℕ) := [(23,[10246,10252,10255,20481,20490,30722,30725]),(29,[10252,30722,30728,40963,40966]),(32,[10243,10255,10264,20490,30725,40966]),(35,[10246,10264,20481,30728,40963,40972,61442]),(36,[20482,20500,30735,40964,40970,61443]),(37,[10248,10260,20483,20495,20504,30730,40965,61441,61444]),(38,[10270,20484,30740,40966,40972,40975,61442,61445]),(51,[10280,30732,30744,30750,61455,81925,81928,92163]),(53,[10264,20520,40990,61460,81921,81930,92162,92165]),(59,[10246,10270,20481,30740,40975,61445,92162,92168]),(65,[10252,30722,81921,92168,122882]),(67,[30724,30760,81923,81935,81944,92170,122881,122884]),(69,[10280,30726,30750,40961,61455,81925,92172,122883,122886]),(71,[10300,30728,40963,92162,92180,122885,122888]),(72,[40964,41000,61470,81928,81940,92163,92175,92184,122886]),(73,[10260,20495,20540,30730,40965,61480,81950,92164,122881,122890])]
private def k7_g2_7 : List (ℕ × List ℕ) := [(42,[32770,32788]),(43,[32771,32783,32792]),(52,[32780,32792,32798,98305]),(55,[32783,98305,98308]),(62,[32808,98306,98312]),(64,[32792,98308,98314]),(66,[32770,98310,98316,98319]),(68,[32772,32808,98312]),(76,[32780,98308]),(79,[32783,32828]),(84,[32788,98316,98328,98334,163841]),(88,[32792,32828,163842,163845]),(94,[32798,98344,163842,163848]),(98,[98306,163846,163852,163855]),(100,[32828,98308,98344,163848])]
private def k7_g2_8 : List (ℕ × List ℕ) := [(15,[2056,8200]),(16,[4104,10248]),(17,[6152,12296]),(19,[10248,16392]),(20,[12296,18440]),(21,[2056,20488]),(23,[6152,18440,24584]),(26,[12296,24584,30728]),(29,[4120,18440,30728,36872]),(31,[2072,8216,40968]),(35,[6152,10264,16408,30728,49160]),(38,[4120,12296,16408,36872,49160]),(47,[2088,8232,30728,40984,73736]),(50,[4120,8232,36872,40984,61448,73736]),(52,[8216,12328,18472,32792,40968]),(62,[12296,20520,32808,61448,98312]),(68,[8232,24584,32808,40984,73736,98312]),(76,[8216,24616,40968,49192,61480,81944]),(80,[16408,32808,49160,98312,122888]),(91,[6184,92200,98344,163848]),(92,[8232,40984,73736,81960,122888,147464]),(94,[12328,61480,98344,163848]),(96,[16424,49176,81928,98328,122904]),(100,[24616,73768,98344,163848]),(102,[61464,147480])]
private def k7_g2_9 : List (ℕ × List ℕ) := [(44,[2088]),(45,[4136]),(46,[6184]),(47,[2088,8232]),(48,[4136,10280]),(49,[6184,12328]),(51,[10280,16424]),(52,[12328,18472]),(54,[4136,16424]),(55,[6184,18472,24616]),(61,[18472,30760,36904])]
private def k7_req_0 : Fin 7 → ℕ := ![1,1,3,4,1,3,1]
private def k7_opt_0 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 4 5 k7_req_0 k7_g0_0 k7_g1_4 k7_g2_1 [(5,[8197]),(6,[5644,9217]),(8,[8705,7688,9216]),(11,[4620]),(17,[3596]),(19,[3084]),(22,[524]),(23,[12]),(27,[4096,3075]),(28,[2051]),(29,[1026]),(30,[2560]),(31,[1536])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_0 : checkCertOption 8192 120 481 k7_opt_0 = true := by decide +kernel
private theorem k7_cert_0 : ∀ B, 120 ≤ B → B < 601 → HasMomentWitness 7 120 k7_req_0 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_0
private def k7_req_1 : Fin 7 → ℕ := ![1,3,1,1,3,8,1]
private def k7_opt_1 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 5 5 k7_req_1 k7_g0_1 k7_g1_0 k7_g2_8 [(0,[12293]),(1,[11781]),(2,[11272]),(3,[11779,9740]),(4,[11778,10760]),(5,[10248,10758]),(6,[10755,10245]),(8,[9224]),(10,[8707]),(11,[7688,8194]),(15,[6661,7171]),(16,[6149]),(20,[5637,5128,1041]),(21,[4611,3592,4101,527]),(22,[3075]),(23,[1029,1539,518,2050,2561,7])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_1 : checkCertOption 8192 120 481 k7_opt_1 = true := by decide +kernel
private theorem k7_cert_1 : ∀ B, 120 ≤ B → B < 601 → HasMomentWitness 7 120 k7_req_1 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_1
private def k7_req_2 : Fin 7 → ℕ := ![1,1,3,1,1,24,1]
private def k7_opt_2 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 4 4 k7_req_2 k7_g0_0 k7_g1_3 k7_g2_4 [(1,[7169]),(2,[3082,5637]),(4,[2060,4615]),(5,[5636]),(6,[4614,6658]),(7,[5124]),(8,[6146]),(10,[4612]),(11,[1036,2570]),(12,[524]),(14,[4610]),(15,[4100,12]),(17,[3587]),(21,[2564]),(22,[1033]),(24,[1540]),(25,[1028]),(26,[4])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_2 : checkCertOption 8192 240 361 k7_opt_2 = true := by decide +kernel
private theorem k7_cert_2 : ∀ B, 240 ≤ B → B < 601 → HasMomentWitness 7 120 k7_req_2 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_2
private def k7_req_3 : Fin 7 → ℕ := ![1,5,3,4,1,3,5]
private def k7_opt_3 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 4 6 k7_req_3 k7_g0_2 k7_g1_4 k7_g2_2 [(0,[18434,20480]),(1,[16900]),(2,[4620,19457,19968,17410]),(3,[15876]),(4,[18433]),(5,[19456,17921]),(6,[15874,18944]),(7,[18432,3084]),(8,[12805,17920]),(9,[2572,15873]),(10,[14338]),(11,[7688,5130,12293,16384,13827,15361]),(12,[13315,15872]),(14,[14848]),(15,[13313]),(17,[524,13312,11268]),(21,[11]),(22,[4613,7171,1033]),(23,[2566,1543]),(24,[3588,2054,4098])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_3 : checkCertOption 8192 240 361 k7_opt_3 = true := by decide +kernel
private theorem k7_cert_3 : ∀ B, 240 ≤ B → B < 601 → HasMomentWitness 7 120 k7_req_3 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_3
private def k7_req_4 : Fin 7 → ℕ := ![9,1,1,36,1,1,9]
private def k7_opt_4 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 4 5 k7_req_4 k7_g0_6 k7_g1_2 k7_g2_0 [(0,[14336]),(1,[4617]),(2,[13317,12806]),(3,[13314,13825,12293,10247]),(4,[13312]),(5,[11269,12290,12801]),(6,[11779]),(7,[10752,9732,5640,8198,9221]),(8,[9728,9218,4104]),(9,[9217,7685]),(10,[8195]),(11,[8704]),(12,[6660,7169,3591]),(13,[5125,6147]),(14,[4612]),(15,[4608,3076])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_4 : checkCertOption 8192 240 240 k7_opt_4 = true := by decide +kernel
private theorem k7_cert_4 : ∀ B, 240 ≤ B → B < 480 → HasMomentWitness 7 120 k7_req_4 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_4
private def k7_req_5 : Fin 7 → ℕ := ![1,3,1,1,3,1,16]
private def k7_opt_5 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 5 4 k7_req_5 k7_g0_1 k7_g1_0 k7_g2_7 [(1,[7173]),(3,[6661]),(4,[6660]),(5,[6658,5134]),(6,[6147]),(7,[5635,5127]),(8,[5124]),(9,[4611]),(10,[4099,3595]),(11,[2056,1039,3076]),(12,[2563]),(13,[1036]),(14,[1030,1539]),(15,[1027,524]),(17,[518]),(18,[517]),(19,[4,515])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_5 : checkCertOption 8192 240 361 k7_opt_5 = true := by decide +kernel
private theorem k7_cert_5 : ∀ B, 240 ≤ B → B < 601 → HasMomentWitness 7 120 k7_req_5 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_5
private def k7_req_6 : Fin 7 → ℕ := ![1,15,1,4,3,1,5]
private def k7_opt_6 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 4 4 4 k7_req_6 k7_g0_3 k7_g1_1 k7_g2_6 [(0,[5639]),(1,[7684,2571,4104,6150]),(2,[5638,6149,1547,6660]),(3,[5126,7170]),(4,[6145,523,2570]),(5,[4612,11,2569]),(6,[1031]),(7,[2566,3584]),(8,[3076,2053]),(9,[2051])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_6 : checkCertOption 8192 240 241 k7_opt_6 = true := by decide +kernel
private theorem k7_cert_6 : ∀ B, 240 ≤ B → B < 481 → HasMomentWitness 7 120 k7_req_6 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_6
private def k7_req_7 : Fin 7 → ℕ := ![1,1,3,1,1,3,16]
private def k7_opt_7 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 4 3 k7_req_7 k7_g0_0 k7_g1_3 k7_g2_3 [(9,[12,523]),(10,[3588]),(13,[3078]),(16,[3076]),(17,[2054]),(18,[2564]),(20,[1539,519]),(22,[1028])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_7 : checkCertOption 8192 360 121 k7_opt_7 = true := by decide +kernel
private theorem k7_cert_7 : ∀ B, 360 ≤ B → B < 481 → HasMomentWitness 7 120 k7_req_7 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_7
private def k7_req_8 : Fin 7 → ℕ := ![1,5,3,1,1,24,5]
private def k7_opt_8 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 4 4 k7_req_8 k7_g0_2 k7_g1_3 k7_g2_5 [(8,[3081,12]),(11,[4101,4612,3080]),(13,[3078]),(14,[1545]),(16,[3588]),(17,[3076,521]),(18,[3075]),(19,[1031,2563]),(20,[3074,3585]),(21,[1540,2561,2050,3072]),(22,[516])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_8 : checkCertOption 8192 360 121 k7_opt_8 = true := by decide +kernel
private theorem k7_cert_8 : ∀ B, 360 ≤ B → B < 481 → HasMomentWitness 7 120 k7_req_8 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_8
private def k7_req_9 : Fin 7 → ℕ := ![1,1,48,1,1,3,1]
private def k7_opt_9 : Option (ℕ × ℕ) :=
  evalPoly7 8192 120 5 2 5 k7_req_9 k7_g0_0 k7_g1_5 k7_g2_1 [(0,[7169]),(3,[6656,6145]),(5,[5122])]
set_option maxHeartbeats 4000000 in
private theorem k7_chk_9 : checkCertOption 8192 360 121 k7_opt_9 = true := by decide +kernel
private theorem k7_cert_9 : ∀ B, 360 ≤ B → B < 481 → HasMomentWitness 7 120 k7_req_9 B :=
  checkCertOption_sound (fun _ _ h => evalPoly7_sound h) k7_chk_9
private def k7_preq1_0 : Fin 7 → ℕ := ![5,3,1,1,3,40,1]
private def k7_preq2_0 : Fin 7 → ℕ := ![9,1,1,36,1,1,9]
private def k7_popt1_0 : Option (ℕ × ℕ) := evalPoly7 8192 120 4 5 4 k7_preq1_0 k7_g0_5 k7_g1_0 k7_g2_9 [(0,[4624]),(1,[4623]),(2,[5129]),(3,[4621]),(4,[5125]),(5,[4616]),(6,[4611,2058,1547,3079,4100]),(7,[3587,1544]),(8,[2564]),(9,[1541,2563,2052,8,519]),(10,[1538]),(11,[1537]),(12,[2,513,1024])]
private def k7_popt2_0 : Option (ℕ × ℕ) := evalPoly7 8192 120 5 4 5 k7_preq2_0 k7_g0_6 k7_g1_2 k7_g2_0 [(0,[14336]),(1,[13829])]
set_option maxHeartbeats 4000000 in
private theorem k7_pchk_0 : checkPairOption 8192 120 2 4 k7_popt1_0 k7_popt2_0 = true := by decide +kernel
private theorem k7_pair_0 (Q m : ℕ) (hQ : 7 ≤ Q) (hq : Q % 120 = 37) (hm : m < 120) :
    sumWithLcm 7 (Q * 120 + m) := by
  have h1 := checkPairOption_sound (fun _ _ h => evalPoly7_sound h) (fun _ _ h => evalPoly7_sound h) k7_pchk_0 m hm
  have hr1 : (Q - 2) % 120 = 35 := by omega
  have hr2 : (Q - 4) % 120 = 33 := by omega
  rcases h1 with hw1 | hw2
  · have hreq : ∀ i : Fin 7, cleanReq 7 ((Q - 2) % 120) i.val = k7_preq1_0 i := by rw [hr1]; decide
    exact sumWithLcm_of_moment_witness (c := 2) (by decide) (by decide) hQ (by decide) (by simpa [hreq] using hw1)
  · have hreq : ∀ i : Fin 7, cleanReq 7 ((Q - 4) % 120) i.val = k7_preq2_0 i := by rw [hr2]; decide
    exact sumWithLcm_of_moment_witness (c := 4) (by decide) (by decide) hQ (by decide) (by simpa [hreq] using hw2)
private def k7_preq1_1 : Fin 7 → ℕ := ![9,1,1,36,1,1,9]
private def k7_preq2_1 : Fin 7 → ℕ := ![1,40,3,1,1,3,5]
private def k7_popt1_1 : Option (ℕ × ℕ) := evalPoly7 8192 120 5 4 5 k7_preq1_1 k7_g0_6 k7_g1_2 k7_g2_0 [(15,[2565,3076,4097,3587,518]),(16,[2562,2051,1028]),(17,[2561]),(18,[1536,1025,514,3])]
private def k7_popt2_1 : Option (ℕ × ℕ) := evalPoly7 8192 120 4 4 6 k7_preq2_1 k7_g0_4 k7_g1_3 k7_g2_2 [(0,[8710,11267]),(1,[10244]),(2,[11778,9732]),(3,[9220,6151]),(4,[10754]),(5,[8196]),(6,[7684]),(7,[5126,6660]),(8,[5636])]
set_option maxHeartbeats 4000000 in
private theorem k7_pchk_1 : checkPairOption 8192 120 1 3 k7_popt1_1 k7_popt2_1 = true := by decide +kernel
private theorem k7_pair_1 (Q m : ℕ) (hQ : 7 ≤ Q) (hq : Q % 120 = 82) (hm : m < 120) :
    sumWithLcm 7 (Q * 120 + m) := by
  have h1 := checkPairOption_sound (fun _ _ h => evalPoly7_sound h) (fun _ _ h => evalPoly7_sound h) k7_pchk_1 m hm
  have hr1 : (Q - 1) % 120 = 81 := by omega
  have hr2 : (Q - 3) % 120 = 79 := by omega
  rcases h1 with hw1 | hw2
  · have hreq : ∀ i : Fin 7, cleanReq 7 ((Q - 1) % 120) i.val = k7_preq1_1 i := by rw [hr1]; decide
    exact sumWithLcm_of_moment_witness (c := 1) (by decide) (by decide) hQ (by decide) (by simpa [hreq] using hw1)
  · have hreq : ∀ i : Fin 7, cleanReq 7 ((Q - 3) % 120) i.val = k7_preq2_1 i := by rw [hr2]; decide
    exact sumWithLcm_of_moment_witness (c := 3) (by decide) (by decide) hQ (by decide) (by simpa [hreq] using hw2)
private def k7_creqs : List (Fin 7 → ℕ) := [![1,1,3,4,1,3,1],![1,3,1,1,3,8,1],![1,1,3,1,1,24,1],![1,5,3,4,1,3,5],![9,1,1,36,1,1,9],![1,3,1,1,3,1,16],![1,15,1,4,3,1,5],![1,1,3,1,1,3,16],![1,5,3,1,1,24,5],![1,1,48,1,1,3,1]]
private def k7_bounds : List (ℕ × ℕ) := [(120,481),(120,481),(240,361),(240,361),(240,240),(240,361),(240,241),(360,121),(360,121),(360,121)]
private def k7_qtab : List (ℕ × ℕ × Bool) := [(3,4,false),(3,9,false),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(1,3,true),(2,3,true),(1,1,true),(2,1,true),(3,1,true),(4,1,true),(1,1,false),(2,1,false),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(3,8,false),(2,4,false),(1,2,true),(2,2,true),(3,2,true),(2,6,true),(2,5,false),(3,5,false),(4,5,false),(2,6,false),(1,1,true),(2,1,true),(3,1,true),(4,1,true),(3,4,false),(0,99,false),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(3,2,false),(4,2,false),(1,2,true),(2,2,true),(3,2,true),(2,3,false),(3,3,false),(4,3,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(2,7,true),(2,4,false),(3,4,false),(3,7,false),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(1,3,true),(2,3,true),(3,3,true),(2,2,false),(3,2,false),(4,2,false),(1,2,true),(2,2,true),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(0,99,false),(2,4,false),(1,1,false),(2,1,false),(3,1,false),(4,1,false),(3,6,true),(1,5,true),(2,5,true),(3,5,true),(3,6,false),(2,2,false),(3,2,false),(4,2,false),(3,4,false),(2,8,true),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(3,1,true),(4,1,true),(1,1,false),(2,1,false),(3,1,false),(4,1,false),(3,3,false),(4,3,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(2,9,true),(2,4,false)]
private def k7_qtree : BTree (ℕ × ℕ × Bool) := (mkTree (0, 99, false) 7 k7_qtab).1
private def k7_creqTree : BTree (Fin 7 → ℕ) := (mkTree k7_req_0 4 k7_creqs).1
private def k7_bndTree : BTree (ℕ × ℕ) := (mkTree (0, 0) 4 k7_bounds).1
private def k7_checkQTab : ℕ → Bool
  | 0 => true
  | q' + 1 =>
    let q := q'
    let ok :=
      if (q == 37) || (q == 82) then true
      else
        let (c, ci, fl) := treeGet 7 q k7_qtree
        let creq := treeGet 4 ci k7_creqTree
        let (lo, len) := treeGet 4 ci k7_bndTree
        let r := (q + 120 - c) % 120
        (c < 6) && (ci < 10) &&
        (List.finRange 7).all (fun i => cleanReq 7 r i.val == (if fl then creq (Fin.rev i) else creq i)) &&
        (if fl then
          (lo ≤ 6 * 120 - (c * 120 + 120 - 1)) && (6 * 120 - c * 120 < lo + len)
         else
          (lo ≤ c * 120) && (c * 120 + 120 ≤ lo + len))
    ok && k7_checkQTab q'

private theorem k7_qtab_ok : k7_checkQTab 120 = true := by decide +kernel

private lemma k7_checkQTab_sound :
    ∀ m, k7_checkQTab m = true → ∀ q < m,
      (q = 37 ∨ q = 82) ∨
      let (c, ci, fl) := treeGet 7 q k7_qtree
      let creq := treeGet 4 ci k7_creqTree
      let (lo, len) := treeGet 4 ci k7_bndTree
      let r := (q + 120 - c) % 120
      c < 6 ∧ ci < 10 ∧
      (∀ i : Fin 7, cleanReq 7 r i.val = (if fl then creq (Fin.rev i) else creq i)) ∧
      (if fl then lo ≤ 6 * 120 - (c * 120 + 120 - 1) ∧ 6 * 120 - c * 120 < lo + len
       else lo ≤ c * 120 ∧ c * 120 + 120 ≤ lo + len)
  | 0, _, _, hq => by omega
  | m + 1, h, q, hq => by
    unfold k7_checkQTab at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : q = m
    · subst heq
      have h1 := h.1
      by_cases hpq : q = 37 ∨ q = 82
      · exact Or.inl hpq
      · right
        have hfalse : ((q == 37) || (q == 82)) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          tauto
        rw [hfalse] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rcases hqt : treeGet 7 q k7_qtree with ⟨c, ci, fl⟩
        rw [hqt] at h1
        dsimp only at h1 ⊢
        rcases hbt : treeGet 4 ci k7_bndTree with ⟨lo, len⟩
        rw [hbt] at h1
        dsimp only at h1 ⊢
        cases fl with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1 ⊢
          exact ⟨h1.1.1.1, h1.1.1.2, fun i => h1.1.2 i (List.mem_finRange i), h1.2⟩
        | true =>
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1 ⊢
          exact ⟨h1.1.1.1, h1.1.1.2, fun i => h1.1.2 i (List.mem_finRange i), h1.2⟩
    · exact k7_checkQTab_sound m h.2 q (by omega)

private theorem k7_cert_dispatch (ci : ℕ) (hci : ci < 10) :
    let (lo, len) := treeGet 4 ci k7_bndTree
    ∀ B, lo ≤ B → B < lo + len → HasMomentWitness 7 120 (treeGet 4 ci k7_creqTree) B := by
  have hcreq : treeGet 4 ci k7_creqTree = k7_creqs[ci]'(by simp [k7_creqs]; omega) :=
    treeGet_mkTree_eq _ 4 k7_creqs ci (by omega) (by simp [k7_creqs]; omega)
  have hbnd : treeGet 4 ci k7_bndTree = k7_bounds[ci]'(by simp [k7_bounds]; omega) :=
    treeGet_mkTree_eq _ 4 k7_bounds ci (by omega) (by simp [k7_bounds]; omega)
  rw [hcreq, hbnd]
  interval_cases ci
  · exact k7_cert_0
  · exact k7_cert_1
  · exact k7_cert_2
  · exact k7_cert_3
  · exact k7_cert_4
  · exact k7_cert_5
  · exact k7_cert_6
  · exact k7_cert_7
  · exact k7_cert_8
  · exact k7_cert_9

private theorem k7_tail (n : ℕ) (hn : 840 ≤ n) : sumWithLcm 7 n := by
  let Q := n / 120
  let m := n % 120
  have hQ : 7 ≤ Q := by dsimp [Q]; omega
  have hm : m < 120 := Nat.mod_lt _ (by decide)
  have hsplit : Q * 120 + m = n := by dsimp [Q, m]; omega
  rw [← hsplit]
  rcases k7_checkQTab_sound 120 k7_qtab_ok (Q % 120) (Nat.mod_lt _ (by decide)) with hpq | hsing
  ·
    rcases hpq with hpq0 | hpq1
    · exact k7_pair_0 Q m hQ hpq0 hm
    · exact k7_pair_1 Q m hQ hpq1 hm
  · rcases hq : treeGet 7 (Q % 120) k7_qtree with ⟨c, ci, fl⟩
    rw [hq] at hsing
    dsimp only at hsing
    obtain ⟨hc, hci, hreq, hbnd⟩ := hsing
    have hcert := k7_cert_dispatch ci hci
    rcases hb : treeGet 4 ci k7_bndTree with ⟨lo, len⟩
    rw [hb] at hbnd hcert
    dsimp only at hbnd hcert
    have hrmod : (Q % 120 + 120 - c) % 120 = (Q - c) % 120 := by omega
    rw [hrmod] at hreq
    cases fl with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hreq hbnd
      exact sumWithLcm_of_single_direct (by decide) (by decide) hQ (by omega) hm hreq hbnd.1 hbnd.2 hcert
    | true =>
      simp only [↓reduceIte] at hreq hbnd
      exact sumWithLcm_of_single_mirror (by decide) (by decide) hQ hc hm hreq hbnd.1 hbnd.2 hcert

private theorem lcm_7_above (n : ℕ) (hn : 40 ≤ n) : sumWithLcm 7 n := by
  by_cases hlt : n < 840
  · exact k7_r1_init n hn hlt
  · exact k7_tail n (by omega)


/- Case k = 8 (N = 153, S = 720, 11 canonical certs + 2 pair certs) -/

private def k8_ch0 : List ℕ := [1,2,3,4,5,6,7,8,9,10]
private def k8_ch1 : List ℕ := [1,10,20,30,40,48,56,64,72,80,90,96,105,112,120,128]
private def k8_ch2 : List ℕ := [1,128,252,384,504,640,720,840,960,1008,1120,1152,1260,1344,1440]
private def k8_ch3 : List ℕ := [1,1440,2880,4032,5040]
private theorem k8_r1_init (n : ℕ) (h1 : 153 ≤ n) (h2 : n < 5760) : sumWithLcm 8 n := by
  have h0 := divSum_zero (F := 40320)
  have h1 := divSum_step h0 k8_ch0 (by decide +kernel) (by decide)
  have h2 := divSum_step h1 k8_ch1 (by decide +kernel) (by decide)
  have h3 := divSum_step h2 k8_ch2 (by decide +kernel) (by decide)
  have h4 := divSum_step h3 k8_ch3 (by decide +kernel) (by decide)
  obtain ⟨xs, hlen, hall, hsum⟩ := h4 (n - 149)
    (by refine le_trans ?_ (show 4 ≤ n - 149 by omega); decide)
    (by refine le_trans (show n - 149 ≤ 6618 by omega) ?_; decide)
  have hres := sumWithLcm_of_r1_lists 8 [128,9,5,7] xs (by simp [hlen])
    (by decide) (fun x hx => (hall x hx).1) (fun x hx => (hall x hx).2) (by decide)
  have heq : ([128,9,5,7] : List ℕ).sum + xs.sum = n := by
    rw [hsum]; change 149 + (n - 149) = n; omega
  rwa [heq] at hres

private def k8_g0_0 : List (ℕ × List ℕ) := [(60,[6145,6159,6180,12300,12328,24582,24596,30723,30730,30744,49153,49160,49167,61442,61449,61456,98309]),(74,[6145,6152,6159,6180,12293,12300,12328,24582,24596,24624,30723,30744,30765,49160,49167,49188,61442,61449,61456,61470,98309,98316]),(77,[6148,6162,6204,12289,12296,12303,12324,24578,24585,24606,30726,30740,30768,61445,61452,61480,98305,98312,98319,122883,122890]),(81,[6152,6159,6180,12293,12300,12328,24582,24624,30723,30730,30744,30765,49153,49167,49188,61449,61456,61470,98309,98316]),(86,[6164,6192,12298,12312,12333,24580,24594,24636,30721,30728,30735,30756,49172,49200,98307,98314,98328,122885,122892]),(88,[6145,6159,12300,12328,24582,24596,24624,30723,30730,30765,49153,49160,49188,61442,61456,61470,98309,98316]),(89,[6146,6160,6174,6216,12308,12336,30724,30738,30780,49154,49161,61443,61464,61485,98310,98324,122881,122888,122895]),(92,[6149,12290,12304,12318,12360,24586,24600,24621,49157,49164,49192,61446,61460,61488,98306,98313,98320,98334,122884,122898]),(98,[6204,12296,12324,24578,24592,24606,24648,30740,30768,49156,49212,61445,61452,61480,98312,98319,98340,122883,122890,122904]),(102,[6159,6180,12300,12328,24582,24596,24624,30723,30744,30765,30800,49160,49167,49188,61442,61449,61456,61470,98316,98344]),(104,[6189,6224,24584,24612,30725,49162,49176,49197,61444,61458,61500,122882,122889,122896,122910]),(110,[6146,6216,12308,12336,12378,30780,49154,49168,49224,61450,61464,61485,98324,98352,122888,122895,122916]),(112,[6148,12289,12324,24592,24606,24648,30810,49156,49170,49212,61452,61480,98305,98312,98340,122890,122904,122925]),(114,[6150,6192,6234,12291,12312,12333,12368,24594,24636,30735,30756,49172,98307,98314,98328,98349,122892,122920]),(116,[6145,6152,12293,12328,24596,24624,24666,30765,30800,49160,49188,61442,61456,61470,61512,98309,98316,98344]),(119,[6148,6204,12289,12296,24578,24648,30740,30768,30810,49212,61445,98305,98312,98319,98340,122883,122904,122925]),(120,[6149,6156,12290,12297,12318,12360,24579,24600,24621,24656,49164,49192,61446,61460,61488,98306,98313,98320,98334,122884,122898]),(121,[6150,6192,6234,12291,12298,12333,12368,24580,30721,30756,49242,98307,98314,98349,122885,122920]),(123,[6152,6159,6180,12293,12300,24582,24624,24666,30723,30744,30765,30800,49167,49188,61449,61470,61512,98309,98316,98344]),(131,[6146,6160,6216,12308,12378,30724,30780,49154,49224,61485,61520,98324,98352,122881,122888,122895,122916,245764]),(132,[6147,6168,6189,24584,24591,24612,30725,30732,49176,49197,49232,61458,61500,122882,122889,122896,122910,245765]),(134,[6149,12290,12304,12360,24586,24656,49157,49192,61460,61488,61530,98306,98320,98334,98376,122884,122898,122940]),(135,[6150,6164,6192,6234,12291,12312,12333,24594,24636,30728,30735,30756,49242,98307,98328,98349,98384,122885,122892,122920,245761,245768]),(136,[12292,12306,12348,24588,24616,30729,30736,61441,61476,98308,98322,98364,122886,122900,122928,245762,245769]),(138,[6153,6174,6216,12294,12308,12336,12378,30738,30780,49154,49161,49224,61443,61464,61485,61520,98324,98352,122888,122895,122916,245764]),(142,[12298,12312,12368,24580,24594,24636,30721,30735,30840,49158,49200,49242,98314,98328,98384,122892,122920,245761,245768,245775]),(144,[6145,6159,6180,6264,12300,24582,24596,24624,24666,30723,30744,30765,49160,49167,49188,61442,61449,61470,61512,98316,98344,245763,245770]),(147,[6148,6162,6204,12289,12303,12324,12408,24585,24606,24648,30726,30740,30768,30810,49212,61445,61452,98319,122883,122904,122925,122960,245766,245780]),(150,[12292,12306,12348,24588,30729,30750,30792,61448,61455,61476,98322,98364,122886,122900,122928,245762,245769,245776]),(156,[6192,6234,12298,12312,12333,12368,24580,24594,24636,30721,30735,30756,30840,49172,49242,98307,98328,98349,98384,122892,122920,245761,245768,245775]),(168,[6204,6288,12324,12408,24592,24606,24648,30768,30810,49156,49212,61452,98312,98319,122883,122904,122925,122960,245766,245780]),(170,[12312,12368,24594,24720,30735,30840,49158,49172,49242,98314,98384,122885,122920,245768,245775,245796]),(180,[6153,6216,12294,12336,12378,30780,30864,49168,49224,61450,61464,61485,61520,98324,98352,98394,122888,122895,122916,245764,245778]),(198,[6234,12312,12368,24594,24636,24720,30735,30840,49158,49242,98314,98328,98349,98384,122892,245768,245775,245796]),(206,[12348,12432,24756,61448,61476,61560,98322,98448,122886,122900,122970,245762,245776,245790,245832]),(210,[6288,12324,12408,24606,24648,30810,49170,49212,49296,61452,61480,98424,122890,122904,122925,122960,245766,245780,245808]),(212,[12368,24636,24720,49172,49200,98328,98384,122892,122920,245768,245796]),(214,[6145,12328,12468,24666,49272,61456,61512,98344,245770,245784,245840]),(228,[6159,6264,12300,12468,24582,24624,24666,30723,30765,49188,49272,61470,61512,98316,98344,245763,245784,245805,245840]),(234,[12306,12348,12432,24588,24756,30729,61476,61560,98322,98448,122886,122928,122970,245762,245769,245790,245832]),(252,[6288,12324,12408,24606,24648,49170,49212,49296,61452,61620,98424,122904,122960,245766,245780,245808,245850,491525]),(270,[6159,12300,12468,24582,24624,24666,30723,30765,49188,49272,61470,61512,98316,98484,245770,245784,245805,245840,491522,491529,491536]),(273,[6162,6204,6288,12303,24585,24816,30726,30768,30810,49296,61620,98319,98424,122883,122925,245808,245850,491525,491532]),(276,[12306,12348,12432,24588,24756,30729,30960,61476,61560,98322,98448,122886,122928,122970,245776,245832,491521,491528,491535]),(278,[6384,12308,49154,49392,61520,98324,98394,122888,245778,245904,491523,491530,491544]),(284,[6145,24596,49160,49272,61442,61680,98484,245784,245840,491522,491529,491536,491550]),(285,[6146,6174,6216,6384,30738,30780,30864,49161,49392,61443,61485,122895,123000,245820,245904,491523,491530,491544]),(288,[6149,6324,12290,12318,12360,12528,24600,49164,49332,61446,61488,61530,98334,98376,122898,122940,123024,491526,491540]),(290,[12292,12432,30960,61448,61560,122900,122970,245762,491528,491535,491556]),(294,[12296,12324,12408,24578,24606,24648,24816,49170,49212,49296,61452,61620,98424,122904,245766,245808,245850,491532,491560]),(298,[6159,12300,12328,12468,24582,30723,61456,61680,98344,98484,245770,491522,491536,491550]),(300,[6189,24584,24612,24696,30725,30900,49176,61458,61500,61584,122910,122952,245772,245800,491524,491538]),(304,[12306,24588,24616,24756,30729,98308,98448,245776,245832,491521,491528,491556]),(306,[6384,12308,12336,12378,49154,49182,49224,49392,61464,98352,98394,122916,123000,245778,245820,245904,491523,491530,491544,491565]),(308,[24592,24816,49156,49296,98312,98424,122960,245780,245808,491525,491532,491560]),(312,[12468,24596,24624,24666,30765,49160,49188,49272,61442,61470,61512,61680,98316,98484,245784,245840,491522,491529,491536,491550]),(315,[6204,6288,24816,30740,30768,30810,61445,61620,98319,122883,122925,245850,491525,491532,491560]),(318,[12348,12432,24756,30960,61448,61476,61560,98322,98448,122886,122928,122970,245832,491528,491535,491556]),(320,[6146,49168,49392,61450,61520,98324,122888,123000,245820,245904,491530,491544,491565]),(327,[6153,6216,6384,12294,30780,30864,49392,61485,122895,245904,491523,491544,491565,491600]),(328,[6154,6189,24577,24612,49176,61458,122896,123120,245800,245940,491524,491538,491580]),(330,[6156,12297,12360,12528,24579,49332,61460,61488,61530,98306,98334,98376,98544,122898,122940,123024,491526,491540,491568]),(333,[6159,6264,12300,24582,30723,61680,98309,98484,245763,245805,491529,491550,491592]),(334,[6160,12336,30724,49182,49392,61464,98310,245764,245904,491530,491544,491600]),(336,[6162,12303,12408,24585,24648,24816,30726,49212,49296,61620,98312,98424,122904,245766,245808,245850,491532,491560]),(340,[6145,24624,30730,30765,49153,49188,61470,61680,98316,98344,98484,245770,245840,491536,491550,491592]),(342,[6147,6168,24591,24696,30732,49155,61500,61584,122882,122910,122952,123120,245772,245940,491538,491580]),(344,[6149,12290,24656,49157,49192,49332,98320,98544,122884,123024,491540,491568,491610]),(345,[6150,6234,12291,12312,24594,30735,30840,49158,98349,122885,123060,245775,245880]),(348,[6153,6174,6384,12294,12378,30738,49161,49224,49392,61443,98324,98352,98394,122888,122916,123000,245778,245820,245904,491523,491544,491565,491600]),(354,[6159,6180,12300,12468,24582,24666,30723,30744,49167,49272,61449,61512,61680,98484,245784,491522,491529,491550,491592]),(357,[6162,6288,12303,12324,24585,24606,24816,30726,30810,49170,61452,122925,491525,491532]),(358,[6184,12304,12360,12528,24586,61488,98334,98544,122898,491526,491568,491610]),(360,[12306,12432,24588,24756,30729,30750,30960,61455,61560,98448,122900,122928,122970,245832,491528,491535,491556]),(372,[12318,12528,24600,24621,24656,49164,49332,61446,61530,98313,98376,98544,122940,123024,491526,491540,491568,491610]),(375,[6180,6264,24624,30744,30765,30800,49167,49188,61449,61470,61680,98316,245763,245805,491529,491550,491592]),(376,[12378,49168,49224,49392,61450,98352,122881,122916,245764,245904,491530,491544,491600]),(381,[12348,30750,30960,61455,61476,98322,122886,245769,246000,491521,491535,491556,491640]),(384,[6189,6504,24612,24696,49176,49197,49232,61458,61584,122889,122952,123120,245772,245940,491524,491538,491580]),(390,[6216,12336,30780,49392,61464,61485,61520,98310,98394,122895,123000,245778,245820,245904,491530,491544,491565,491600]),(393,[6324,12360,24621,24936,61488,98313,98334,98544,122898,491568,491610]),(396,[12468,24624,30765,31080,49188,49272,61470,61680,98316,98484,245784,491536,491550,491592]),(402,[12348,12432,24756,30792,61476,61560,98322,98448,122886,122970,245762,245790,245832,246000,491556,491640]),(405,[6504,30900,49197,49512,61500,122889,122910,123120,245765,245940,491580,491664]),(408,[6234,12648,24636,24720,98328,98349,98384,122892,123060,245768,245796,245880]),(411,[6216,6384,12378,30780,30864,49224,61485,61800,98352,122895,122916,491523,491565]),(420,[24648,24816,30810,49212,49296,61620,98340,98424,122904,122925,122960,245780,245808,245850,491532,491560]),(426,[6147,6504,49512,61500,61584,122910,123120,245940,491538,491580,491664]),(432,[6153,12294,12378,49224,49392,61800,98352,122916,123000,245820,245904,491544,491600]),(438,[6159,6264,12300,12468,24582,24666,30723,31080,61512,61680,98484,245763,491550,491592]),(440,[24584,30725,49232,49512,123120,245765,245800,245940,491580,491664]),(441,[6162,12303,12408,24585,30726,30810,122925,123240,245766,491700]),(444,[12306,24588,24756,30729,98364,98448,122928,245769,245832,246000,491556,491640]),(447,[6168,6504,24591,24696,30732,30900,49155,49512,122952,245772,491664]),(448,[24592,49156,49296,98424,123240,245808,491560,491700]),(453,[6174,6384,30738,49161,61443,61800,98394,245778,491523,491565]),(456,[12318,12528,24600,24936,49164,49332,61446,61530,98376,98544,122940,123024,491526,491568,491610]),(468,[6189,6504,24612,24696,49176,49512,61458,122952,123120,245772,245940,491538,491580,491664]),(471,[6192,12333,12648,24720,30756,30840,98307,98664,245775,245796]),(480,[24624,30765,31080,49188,49272,61470,61680,98316,98484,245784,245805,245840,491550,491592]),(483,[6204,6288,30768,49296,98319,98424,122883,123240,245808,491700]),(495,[6216,6384,30780,30864,61485,61800,122895,123000,245820,491523,491565]),(504,[24648,24816,49212,49296,98340,98424,122904,123240,245808,491532,491700]),(510,[6147,30900,49512,61500,61584,122910,123120,245940,491538,491580,491664]),(516,[6153,12294,12378,49224,49392,61800,98352,122916,123000,245820,245904,491544]),(522,[6159,12300,12468,24582,24666,30723,61512,61680,246120,491522,491550,491592,491760]),(525,[6162,12303,24585,30726,30810,61620,122925,123240,245850,491525,491700]),(528,[12306,24588,24756,30729,98364,98448,122928,245832,246000,491528,491556,491640]),(540,[12318,24600,24936,49164,49332,61446,61530,98376,98544,122940,123024,491540,491568,491610]),(543,[6180,6264,30744,31080,49167,61449,98484,245763,246120,491760]),(552,[6189,24612,24696,49176,49512,61458,122952,123120,245772,245940,491580,491664]),(564,[6145,24624,30765,49188,49272,61470,98316,98484,245784,246120,491529,491592,491760]),(570,[12292,12348,12432,30960,61476,61560,98322,122886,122970,246000,491535,491640]),(576,[12298,12648,24580,24636,24720,30721,49200,98328,98664,122892,123060,245796,245880]),(579,[6160,6216,6384,30724,30780,30864,49392,61485,122895,245904,491523,491544]),(582,[12304,12360,12528,24586,24936,61488,98334,122898,491526,491610]),(588,[24592,24648,24816,49156,49212,49296,98340,98424,122904,123240,245808,491532,491700]),(600,[12378,49168,49224,49392,61450,61800,98352,122916,123000,245820,245904,491544,491565,491600]),(624,[24936,49192,49332,61530,98320,98376,98544,122884,122940,123024,491568])]
private def k8_g0_1 : List (ℕ × List ℕ) := [(245,[30740,30810,61445,61620,122925,122960,245780,245850]),(285,[30738,30780,30864,61443,61485,122895,123000,245820,245904,491523,491530,491544]),(297,[30722,30750,30792,30960,61455,245769,245832,491521,491535,491556]),(300,[30725,30900,61458,61500,61584,122910,122952,245772,245800,491524,491538]),(305,[30730,30800,61680,245805,245840,491522,491529,491550]),(306,[61464,122916,123000,245778,245820,245904,491523,491530,491544,491565]),(307,[30732,30760,30900,123120,245940,491524,491580]),(315,[30740,30768,30810,61445,61620,122883,122925,245850,491525,491532,491560]),(318,[30960,61448,61476,61560,122886,122928,122970,245832,491528,491535,491556]),(327,[30780,30864,61485,122895,245904,491523,491544,491565,491600]),(330,[61460,61488,61530,122898,122940,123024,491526,491540,491568]),(342,[30732,61500,61584,122882,122910,122952,123120,245772,245940,491538,491580]),(348,[30738,61443,122888,122916,123000,245778,245820,245904,491523,491544,491565,491600]),(350,[30740,61445,61480,61620,122890,122960,245780,245850,491525,491560]),(354,[30723,30744,61449,61512,61680,245784,491522,491529,491550,491592]),(355,[30724,30780,61450,61485,122895,491523,491530,491565,491600]),(360,[30729,30750,30960,61455,61560,122900,122928,122970,245832,491528,491535,491556]),(369,[30738,30864,61443,61464,245904,491523,491544,491565]),(370,[30760,61444,61500,122910,123120,245800,245940,491524,491538,491580]),(375,[30744,30765,30800,61449,61470,61680,245763,245805,491529,491550,491592]),(378,[30768,61452,61620,122883,245766,245808,245850,491532]),(381,[30750,30960,61455,61476,122886,245769,246000,491521,491535,491556,491640]),(382,[31080,61456,61512,61680,245770,491522,491536,491550,491592]),(384,[61458,61584,122889,122952,123120,245772,245940,491524,491538,491580]),(390,[30780,61464,61485,61520,122895,123000,245778,245820,245904,491530,491544,491565,491600]),(402,[30792,61476,61560,122886,122970,245762,245790,245832,246000,491556,491640]),(405,[30900,61500,122889,122910,123120,245765,245940,491580,491664]),(410,[30800,31080,61680,245770,245840,491522,491550]),(411,[30780,30864,61485,61800,122895,122916,491523,491565]),(412,[122896,122952,123120,245772,245800,245940,491524,491580,491664]),(414,[61488,122898,123024,491526,491568,491610]),(420,[30810,61620,122904,122925,122960,245780,245808,245850,491532,491560]),(426,[61500,61584,122910,123120,245940,491538,491580,491664]),(432,[61800,122916,123000,245820,245904,491544,491600]),(438,[30723,31080,61512,61680,245763,491550,491592]),(440,[30725,123120,245765,245800,245940,491580,491664]),(459,[30744,31080,61449,245763,245784,491529]),(462,[61452,61620,123240,245766,245850,491532,491700]),(465,[30750,30960,61455,61560,122970,245769,246000,491535,491640]),(468,[61458,122952,123120,245772,245940,491538,491580,491664]),(480,[30765,31080,61470,61680,245784,245805,245840,491550,491592]),(486,[61476,61560,122886,122970,245790,246000,491556,491640]),(490,[61480,61620,122890,123240,245850,491560,491700]),(495,[30780,30864,61485,61800,122895,123000,245820,491523,491565]),(496,[122896,245800,491524,491664]),(498,[61488,122898,491526,491568,491610]),(504,[122904,123240,245808,491532,491700]),(507,[30792,30960,245832,491535]),(510,[30900,61500,61584,122910,123120,245940,491538,491580,491664]),(520,[30721,122920,123060,245880]),(522,[30723,61512,61680,246120,491522,491550,491592,491760]),(525,[30726,30810,61620,122925,123240,245850,491525,491700]),(528,[30729,122928,245832,246000,491528,491556,491640]),(536,[61442,245840,246120,491536,491760]),(537,[30738,61443,491565]),(540,[61446,61530,122940,123024,491540,491568,491610]),(543,[30744,31080,61449,245763,246120,491760]),(546,[61452,61620,123240,245766,245850,491700]),(550,[61456,61680,245770,246120,491550,491760]),(552,[61458,122952,123120,245772,245940,491580,491664]),(555,[30756,30840,123060,245775,245880]),(564,[30765,61470,245784,246120,491529,491592,491760]),(570,[30960,61476,61560,122886,122970,246000,491535,491640]),(576,[30721,122892,123060,245796,245880]),(579,[30724,30780,30864,61485,122895,245904,491523,491544]),(580,[30725,122896,123120,245800,245940,491524,491580]),(582,[61488,122898,491526,491610]),(585,[30730,31080,61680,245805,246120,491529,491550,491760]),(588,[122904,123240,245808,491532,491700]),(591,[30736,30792,30960,61441,491535,491556]),(592,[61442,246120,491536,491592,491760]),(594,[61444,61500,61584,122910,491538,491664]),(599,[30744,30800,61449]),(600,[61450,61800,122916,123000,245820,245904,491544,491565,491600]),(606,[61456,61512,61680,246120,491550,491760]),(612,[122928,245832,246000,491556,491640]),(615,[30760,30900,123120,245940,491580]),(620,[30765,61470,245840,246120,491760]),(621,[122881,491565,491880]),(624,[61530,122884,122940,123024,491568]),(630,[61480,61620,122890,123240,245766,245850,491700]),(636,[122896,122952,123120,245772,245940,491580,491664])]
private def k8_g0_2 : List (ℕ × List ℕ) := [(255,[491521,491528]),(262,[491521,491528,491535]),(263,[491522,491529,491536]),(269,[491521,491528,491535]),(270,[491522,491529,491536]),(276,[491521,491528,491535]),(277,[491522,491529,491536,491550]),(278,[491523,491530,491544]),(283,[491521,491528,491535,491556]),(290,[491528,491535,491556]),(306,[491523,491530,491544,491565]),(311,[491521,491528,491535,491556]),(312,[491522,491529,491536,491550]),(320,[491530,491544,491565]),(327,[491523,491544,491565,491600]),(344,[491540,491568,491610]),(348,[491523,491544,491565,491600]),(354,[491522,491529,491550,491592]),(355,[491523,491530,491565,491600]),(360,[491528,491535,491556]),(367,[491521,491535,491640]),(368,[491522,491536,491592]),(372,[491526,491540,491568,491610]),(375,[491529,491550,491592]),(376,[491530,491544,491600]),(381,[491521,491535,491556,491640]),(382,[491522,491536,491550,491592]),(386,[491526,491540,491610]),(388,[491528,491556,491640]),(390,[491530,491544,491565,491600]),(412,[491524,491580,491664]),(416,[491528,491556,491640]),(425,[491565,491600]),(426,[491538,491580,491664]),(456,[491526,491568,491610]),(460,[491530,491600]),(465,[491535,491640]),(468,[491538,491580,491664]),(470,[491540,491610]),(480,[491550,491592]),(495,[491523,491565]),(498,[491526,491568,491610]),(500,[491528,491640]),(510,[491538,491580,491664]),(522,[491522,491550,491592,491760]),(532,[491532,491560,491700]),(540,[491540,491568,491610]),(560,[491525,491560,491700]),(564,[491529,491592,491760]),(565,[491530,491565]),(592,[491536,491592,491760])]
private def k8_g0_3 : List (ℕ × List ℕ) := [(285,[6174,6384,30780,49392,61485,122895,123000,245820,491530]),(288,[6149,6324,12318,12528,49332,61530,98334,122940,491540]),(307,[24591,30760,30900,123120,245940,491580]),(312,[12468,24596,24666,30765,49272,61470,61680,98484,245840,491550]),(315,[6204,24816,30740,30810,61445,61620,98319,122925,245850,491525,491560]),(318,[12348,24756,30960,61560,98364,122970,491535]),(320,[49392,61450,61520,98324,123000,245820,491530,491565]),(335,[6224,30725,30760,30900,123120,245765,245940,491580]),(340,[30730,30765,61470,61680,98344,98484,245770,245840,491550]),(342,[24591,24696,61500,122910,123120,245940,491580]),(345,[6234,30735,30840,98349,122885,123060,245775,245880]),(355,[6384,30780,61450,61485,122895,491530,491565,491600]),(360,[24756,30750,30960,61455,61560,98364,122900,122970,491535]),(370,[6504,30760,49162,61500,122910,123120,245800,245940,491580]),(372,[12318,12528,24621,24656,49332,61530,98544,122940,491540,491610]),(390,[30780,49182,49392,61485,61520,98394,122895,123000,245820,491530,491565,491600]),(396,[12468,30765,31080,49272,61470,61680,98484,491550]),(402,[12348,24756,61560,122970,245790,246000,491640]),(405,[6504,30900,49197,49512,61500,122910,123120,245765,245940,491580]),(420,[24816,30810,49212,61620,98424,122925,122960,245780,245850,491560]),(426,[6504,49512,61500,122910,123120,245940,491580]),(432,[12378,49392,61800,123000,245820,491600]),(438,[6159,6264,12468,24666,31080,61680,98484,491550]),(440,[30725,49232,49512,123120,245765,245800,245940,491580]),(450,[12648,30735,30840,49242,98664,123060,245775,245880]),(456,[12318,12528,24936,49332,61530,98544,122940,491610]),(462,[12408,24606,24816,61620,123240,245850,491700]),(480,[30765,31080,49272,61470,61680,98484,245805,245840,491550]),(495,[6384,30780,61485,61800,122895,123000,245820,491565]),(498,[6324,12528,24936,98334,98544,491610]),(504,[24816,49212,98424,123240,491700]),(510,[30900,49512,61500,122910,123120,245940,491580]),(525,[12303,30810,61620,122925,123240,245850,491525,491700]),(530,[12308,61520,61800,491530,491600]),(540,[12318,24936,49332,61530,98544,122940,491540,491610]),(552,[6189,24696,49512,123120,245940,491580])]
private def k8_g0_4 : List (ℕ × List ℕ) := [(40,[2066,6153,16402,20489,30738,49161]),(45,[2057,4132,12306,16393,30729,40978]),(52,[2057,4132,12306,16393,30729,40978]),(54,[2066,4141,6153,8228,16402,20489,30738,49161]),(56,[6162,8237,10249,12324,20498,24585,49170,81929]),(59,[4132,12306,16393,30729,32804,40978]),(63,[6162,8237,12324,20498,24585,40996,49170,81929]),(67,[2093,4105,6180,16429,20516,30765,32777,49188,61449]),(68,[4141,6153,8228,16402,30738,32813,49161]),(70,[8237,10249,12324,20498,40996,49170,81929]),(72,[2084,12333,16420,24594,30756,41005,81938]),(75,[2066,4141,6153,8228,20489,30738,32813,49161]),(76,[4114,6189,8201,10276,20525,24612,32786,49197,61458,122889]),(78,[8210,10285,12297,24621,98313]),(79,[2084,10258,12333,16420,30756,41005,81938]),(80,[2057,2120,4132,12306,16393,30729,32804,40978,61476,98322]),(81,[2093,4105,4168,6180,16429,20516,30765,32777,49188,61449]),(82,[2066,4141,6153,6216,8228,16402,20489,32813,61485]),(83,[4114,6189,8201,8264,10276,20525,24612,49197,61458,81956,122889]),(84,[6162,8237,10249,10312,12324,20498,24585,40996,49170,81929]),(86,[10258,12333,16420,24594,30756,41005,81938]),(87,[2120,12306,16393,16456,30729,32804,61476,98322]),(90,[4114,6189,8264,20525,24612,32786,49197,61458,81956,122889]),(92,[8210,10285,12360,24621,40969,81965,98313,122898]),(93,[2084,10258,12333,24594,30756,41005,81938]),(94,[2057,2120,4132,12306,16456,30729,30792,32804,40978,61476,98322]),(95,[4105,4168,6180,16429,30765,32777,32840,49188,61449]),(96,[6153,6216,8228,16402,20552,30738,32813,49161,61485,163849]),(99,[4186,12297,12360,24621,40969,41032,81965,98313,122898]),(103,[2066,4141,6216,8228,12378,20489,20552,30738,32813,49161,49224,61485,122916,163849]),(105,[2138,6162,8237,10312,12324,16474,24585,24648,49170,81929,98340,163858]),(106,[4186,8210,10285,12360,41032,81965,122898]),(108,[2120,4132,8282,12306,16456,30729,30792,32804,40978,61476,98322]),(109,[2093,4168,6180,10330,16429,20516,24666,32777,32840,61449,61512]),(110,[4141,6216,8228,12378,16402,20552,49224,61485,122916,163849]),(112,[2138,8237,10312,12324,16474,20498,24648,30810,40996,49170,81929,98340,122925,163858]),(116,[2093,4105,4168,10330,16429,20516,24666,30765,32840,49188,61512]),(117,[4141,6153,6216,12378,20552,30738,32813,41050,49161,49224,61485,122916,163849]),(118,[6189,8201,8264,20525,24612,32786,61458,81956]),(119,[2138,8237,10249,10312,16474,24648,30810,40996,81929,81992,98340,122925,163858]),(120,[4186,10285,12297,12360,24621,32858,41032,81965,98313,122898]),(121,[2084,6234,12333,20570,30756,41005,49242,81938,98349]),(122,[2057,4132,8282,16393,16456,30792,32804,40978,61476,98322]),(123,[4105,6180,10330,16429,24666,30765,32840,49188,61449,61512,163876]),(124,[2066,6153,8228,12378,20489,20552,32813,41050,49224,122916,163849]),(126,[2138,6162,10249,12324,16474,24585,24648,30810,40996,49170,81992,98340,122925,163858]),(127,[4186,8210,12297,24621,32858,41032,61530,81965,98313,98376]),(131,[2066,4141,6216,12378,16402,20489,32813,41050,49224,61485,122916,163849]),(133,[2138,6162,8237,10312,16474,20498,24585,30810,81929,81992,122925,163858]),(134,[4186,8210,10285,12360,32858,40969,41032,61530,98376,122898]),(136,[2057,2120,8282,12306,16456,30729,32804,61476,98322,245769]),(138,[6153,6216,12378,16402,20552,30738,41050,49161,49224,61485,122916]),(139,[8201,8264,20525,32786,49197,81956,122889,122952,163885]),(144,[4168,6180,24666,30765,32840,49188,61449,61512,82010,163876]),(145,[2066,6216,8228,20489,20552,30738,32813,41050,49161,61485,98394,163849,245778]),(147,[2138,6162,10312,12324,24585,24648,30810,49170,81992,98340,122925]),(148,[4186,8210,12360,32858,41032,61530,81965,98376,122898]),(152,[2192,4141,6153,8228,12378,16402,20552,41050,49224,98394,122916,163849,245778]),(153,[4240,6189,8201,10276,24612,49197,61458,122889,122952,163885]),(154,[2138,6288,8237,10249,12324,16474,20498,24648,49170,81929,81992,98340,163858]),(155,[4186,8336,10285,12297,40969,41032,61530,81965,98376]),(156,[6234,10384,12333,16420,20570,24594,30756,49242,98349]),(158,[2093,4168,10330,16429,20516,24666,32840,61512,82010,163876]),(159,[2066,2192,4141,6216,12378,16528,20489,30738,49161,49224,61485,98394,122916,163849,163912,245778]),(161,[2138,6162,6288,8237,10312,16474,20624,24585,30810,40996,81929,122925,163858]),(164,[4132,8282,12306,12432,16456,30729,32804,40978,122970,245769]),(166,[2192,8228,12378,16402,16528,20552,30864,32813,41050,49224,98394,122916,163912,245778]),(168,[6288,12324,16474,20498,20624,24648,30810,40996,49170,81992,98340,122925,163858]),(170,[10384,16420,20570,24594,24720,41005,49242,81938,245796]),(171,[12432,30792,41104,61476,98322,122970,245769]),(173,[2192,4141,16528,30738,30864,32813,41050,49161,98394,163849,163912,245778]),(177,[2084,6234,10384,12333,24720,30756,41005,49242,98349,163930,245796]),(180,[2192,6153,6216,8228,12378,16528,30864,41050,49224,61485,98394,122916,163912,245778]),(187,[2066,2192,4141,6216,16528,20489,20552,30864,32813,61485,163912]),(188,[2228,4114,4240,6189,8264,24612,32912,61458,61584,81956,122952,163885]),(189,[4276,6162,6288,8237,10312,20624,24585,24648,30810,49296,81929,98340,122925]),(192,[10420,12306,12432,16456,30729,30792,32804,41104,61476,98322,122970,245769]),(201,[2192,6216,12378,30738,30864,32813,49161,49224,61485,98394,122916,163849,245778]),(206,[4132,8282,10420,12432,16456,24756,40978,41104,61476,98322,98448,122970,245832]),(207,[6180,10330,12468,24666,41140,61449,61512,245805]),(210,[4276,6288,12324,16474,20624,24648,30810,32948,49170,49296,98340,122925,163858]),(213,[2120,10420,12432,24756,30792,98448,122970,245769,245832]),(216,[2228,4240,6189,8264,16564,24612,30900,32912,61458,61584,81956,122952]),(218,[4186,6324,8336,10285,12360,20660,32858,41032,49332,122898,123024]),(219,[6234,8372,10384,12333,24720,30756,49242,82064,98349,245796]),(222,[6153,12378,16528,20552,30864,41050,49224,98394,122916,163912,245778]),(224,[4276,10249,16474,20624,24648,32948,40996,49296,61620,81992,98340,163858,245850]),(225,[6324,12297,20660,24621,49332,61530,81965,98313,98376,123024]),(231,[2138,6162,6288,24585,30810,32948,49296,61620,122925,163984,245850]),(234,[8282,12306,12432,24756,30729,41104,61476,82100,98322,98448,122970,245769,245832]),(240,[8372,20570,24594,24720,49242,82064,163930,245796]),(248,[4132,10420,16456,24756,40978,41104,82100,98448,245832]),(252,[4276,6288,12324,24648,32948,49170,49296,61620,81992,98340,163984,245850]),(256,[2093,12468,20516,32840,41140,82010,98484,163876,491529]),(259,[2138,6288,8237,20624,32948,81929,163984]),(261,[6234,10384,12333,24720,30756,98349,123060,245796]),(264,[6153,12378,16528,30864,49224,98394,122916,163912,245778]),(268,[8372,20570,24720,81938,82064,123060,245796]),(273,[6162,6288,24585,30810,49296,61620,122925,245850]),(276,[12306,12432,24756,30729,41104,61476,82100,98322,98448,122970,245832]),(282,[24594,24720,49242,123060,163930,245796]),(285,[2192,6216,30738,30864,49161,61485,245904]),(288,[6324,8336,12360,49332,61530,98376,122898,123024,164020]),(290,[2057,4132,10420,12432,16456,40978,41104,82100,122970,491556]),(292,[6153,8228,16528,20552,163912,245904,491565]),(294,[4276,10249,12324,20624,24648,49170,49296,61620,98340,163984,245850]),(297,[10420,16393,24756,30792,98448,245769,245832,491556]),(300,[4114,6189,16564,24612,30900,32912,61458,61584,122952,491538]),(304,[8282,12306,24756,30729,32804,41104,82100,98448,245832,491556]),(306,[12378,16402,49224,98394,122916,245778,245904,491565]),(310,[8372,20570,24594,81938,82064,123060,163930]),(318,[4132,12432,24756,40978,61476,98322,98448,122970,245832,491556]),(322,[4276,12324,20624,32948,49170,61620,81992,245850]),(324,[8372,16420,24720,49242,82064,123060,245796]),(326,[2093,4105,4168,12468,20516,41140,163876,491592]),(327,[4141,6153,6216,30864,61485,245904,491565]),(328,[6189,8201,8264,16564,24612,32912,61458,81956,245940,491538]),(330,[10285,12297,12360,20660,49332,61530,98376,122898,123024,164020]),(332,[16393,16456,24756,32804,41104,82100,98448,245832,491556]),(336,[6162,24585,24648,32948,40996,49296,61620,98340,163984,245850]),(340,[30765,32777,32840,41140,49188,82010,98484,491592]),(344,[4186,40969,41032,49332,123024,164020,491610]),(345,[6234,24594,41005,98349,123060]),(348,[6153,12378,30738,49161,49224,98394,122916,245778,245904,491565]),(350,[4276,10249,16474,61620,163858,163984,245850]),(354,[4168,6180,12468,24666,61449,61512,98484,491529,491592]),(356,[4114,4240,8264,10276,16564,81956,245940]),(357,[6162,6288,10312,12324,24585,30810,49170,122925]),(358,[8210,8336,12360,20660,32858,122898,491610]),(360,[12306,12432,16456,24756,30729,82100,98448,122970,245832,491556]),(364,[8237,20498,20624,24648,32948,81929,81992,98340,163984]),(368,[2408,16429,32840,41140,98484,163876,491592]),(372,[4186,10600,24621,41032,49332,61530,98313,98376,123024,164020,491610]),(375,[2408,6180,10330,16744,30765,49188,61449,245805,491529,491592]),(376,[4456,8228,12378,32813,49224,122916,245904]),(380,[12648,16420,20570,41005,123060,163930]),(382,[2093,2408,16744,20516,24666,31080,61512,82010,491592]),(384,[6189,6504,20840,24612,49197,61458,61584,122889,122952,245940,491538]),(385,[8237,8552,30810,81929,122925]),(389,[2408,4168,16429,16744,31080,491529]),(390,[4456,6216,33128,41050,61485,98394,245778,245904,491565]),(391,[2228,6504,8264,20525,20840,49512,81956,491664]),(392,[4276,8552,10312,40996,81992,163984]),(393,[6324,10600,12360,24621,24936,98313,122898,491610]),(396,[2408,12468,16744,30765,31080,49188,98484,163876,491592]),(399,[6288,8552,24648,98340]),(400,[8336,10600,20660,24936,61530,81965,98376,164020,491610]),(402,[12432,24756,30792,61476,98322,98448,122970,245832,491556]),(405,[6504,20840,30900,49197,49512,122889,163885,245940,491664]),(407,[4186,10600,24936,41032,82280]),(408,[6234,12648,24720,41320,98349,123060,245796]),(411,[6216,12378,30864,33128,49224,61485,61800,122916,491565]),(412,[8264,20840,32912,49512,81956,122952,245940,491664]),(414,[12360,24936,49332,82280,122898,123024,491610]),(417,[2408,24666,31080,61512,245805,491529,491592]),(420,[8552,24648,30810,49296,61620,98340,122925,245850]),(425,[2192,4456,41050,61800,163849,491565]),(426,[4240,6504,20840,49512,61584,245940,491538,491664]),(427,[2138,6288,8552,81992,123240,491700]),(428,[4186,8336,10600,24936,41032,82280,164020]),(429,[6234,10384,12648,49242,98349,98664]),(431,[2408,4105,10330,16744,31080,163876]),(432,[4456,6153,12378,16528,33128,49224,61800,122916,163912,245904]),(434,[4276,8552,10249,16474,20624,123240,163858,163984,491700]),(435,[6324,10600,12297,24936,61530,82280,98376,491610]),(436,[8372,12648,20570,24720,41320,82064,98664,245796]),(440,[4114,16564,20840,32912,49512,163885,245940,491664]),(441,[6162,24585,30810,122925,123240,491700]),(444,[12306,24756,30729,41104,98448,245769,245832,491556]),(447,[6504,30900,49512,122952,164200,491664]),(448,[8552,20498,32948,49296,81992,123240,491700]),(450,[12648,24594,41320,49242,98664,123060,163930]),(453,[30738,49161,61800,98394,245778,491565]),(454,[20840,32786,49512,61584,164200,491664]),(456,[24936,49332,61530,82280,98376,123024,491610]),(462,[4276,6288,12324,49170,61620,123240,245850,491700]),(464,[8372,10384,16420,41320,82064,98664]),(467,[4141,4456,16528,163912]),(468,[6189,6504,16564,24612,49512,61458,122952,164200,245940,491538,491664]),(470,[10285,10600,20660,82280,164020,491610]),(471,[12333,12648,24720,30756,98664,245796]),(475,[6504,20525,20840,30900,32912,164200]),(480,[16744,30765,31080,41140,49188,98484,245805,491592]),(486,[12432,61476,98322,122970,491556]),(489,[6504,49197,49512,61584,122889,491664]),(490,[8552,20624,61620,123240,245850,491700]),(492,[12648,24720,41320,98664,123060,245796]),(495,[6216,30864,61485,61800,491565]),(496,[2228,8264,20840,32912,49512,81956,164200,491664]),(498,[6324,12360,24936,122898,491610]),(507,[24756,30792,98448,245832]),(510,[20840,30900,49512,61584,164200,245940,491538,491664]),(515,[4105,10330,31080,41140,246120]),(516,[6153,12378,33128,49224,61800,122916,245904]),(518,[4276,10249,16474,163858]),(520,[8372,20570,41320,82064,98664,123060]),(524,[4114,16564,49512,164200,491664]),(525,[6162,24585,30810,61620,122925,123240,245850,491700]),(526,[8210,20660,32858,82280]),(528,[12306,24756,30729,98448,245832,491556]),(529,[2408,32777,491529]),(530,[4456,16402,41050,61800]),(532,[8552,20498,32948,81992,123240,491700]),(534,[12648,24594,49242,98664]),(537,[30738,49161,491565]),(540,[24936,49332,61530,82280,98376,123024,164020,491610]),(543,[6180,31080,61449,98484,246120]),(546,[12324,49170,61620,123240,245850,491700]),(548,[16420,41320,98664]),(550,[2093,20516,82010,246120]),(552,[6189,24612,49512,61458,122952,164200,245940,491664]),(553,[8237,81929]),(556,[32804,82100,491556]),(560,[40996,123240,163984,491700]),(564,[30765,49188,98484,246120,491529,491592]),(570,[2057,12432,61476,98322,122970]),(573,[6504,8201,49197,122889,491538]),(574,[8552,10249,20624]),(576,[12648,24720,98664,123060,245796]),(579,[2066,6216,20489,30864,61485,245904]),(580,[4114,8264,20840,32912,81956,164200,245940]),(582,[8210,12360,24936,122898,491610]),(584,[12306,16456,30729,41104]),(585,[31080,32777,245805,246120,491529]),(588,[20498,24648,49296,98340,123240,491700]),(593,[30738,49161,163849]),(600,[8228,12378,49224,61800,122916,245904,491565]),(602,[4276,12324,16474,49170,163858]),(606,[2093,12468,20516,24666,61512,246120]),(609,[8237,30810,81929,122925]),(610,[10285,20660,32858,82280,491610]),(612,[24756,32804,98448,245832,491556]),(616,[8552,32948,40996,81992]),(620,[16744,30765,41140,49188,163876,246120])]
private def k8_g0_5 : List (ℕ × List ℕ) := [(39,[32777]),(41,[32786]),(48,[32786]),(60,[32777]),(71,[98313]),(73,[32804,98322]),(75,[32813]),(78,[98313]),(80,[32804,98322]),(87,[32804,98322]),(94,[32804,98322]),(95,[32777,32840]),(96,[32813,163849]),(103,[32813,163849]),(105,[98340,163858]),(108,[32804,98322]),(112,[98340,163858]),(113,[32858,98313]),(120,[32858,98313]),(122,[32804,98322]),(123,[32840,163876]),(124,[32813,163849]),(126,[98340,163858]),(127,[32858,98313,98376]),(130,[32777,32840,163876]),(141,[32858,98313,98376]),(145,[32813,98394,163849]),(151,[32777,32840,163876]),(159,[98394,163849,163912]),(162,[32858,98313,98376]),(166,[32813,98394,163912]),(168,[98340,163858]),(169,[32858,98313]),(173,[32813,98394,163849,163912]),(174,[32786,32912]),(177,[98349,163930]),(178,[32804,98322]),(181,[32912,163885]),(183,[98313,98376]),(187,[32813,163912]),(188,[32912,163885]),(192,[32804,98322]),(194,[98394,163849,163912])]
private def k8_g0_6 : List (ℕ × List ℕ) := [(312,[12468,24666,30765,41140,98484]),(321,[2228,30900,49197,245940]),(330,[10285,20660,49332,61530,164020]),(335,[20525,30900,163885,245940]),(344,[4186,49332,164020,491610]),(360,[24756,82100,122970]),(368,[2408,16429,41140,98484]),(372,[4186,10600,24621,49332,61530,164020,491610]),(373,[6234,12648,98349]),(375,[2408,10330,16744,30765,245805]),(377,[6504,20840,163885]),(380,[12648,20570,41005,123060,163930]),(382,[2093,2408,16744,24666,31080,82010]),(384,[6189,6504,20840,49197,245940]),(385,[8237,8552,30810,122925]),(386,[10285,10600,24936,32858,164020,491610]),(387,[12333,12648,41320]),(389,[2408,16429,16744,31080]),(390,[4456,33128,41050,61485,98394,491565]),(391,[2228,6504,20525,20840,49512]),(393,[6324,10600,24621,24936,491610]),(394,[8372,12648,41320,49242]),(396,[2408,12468,16744,30765,31080,98484]),(400,[10600,20660,24936,61530,81965,164020,491610]),(403,[2408,16744,31080]),(405,[6504,20840,30900,49197,49512,163885,245940]),(407,[4186,10600,24936,82280]),(408,[6234,12648,41320,98349,123060]),(410,[10330,16744,31080,41140,82010]),(411,[12378,33128,61485,61800,491565]),(412,[20840,49512,245940]),(415,[20570,41320,98664]),(417,[2408,24666,31080,245805]),(418,[4456,33128,61800,98394]),(419,[6504,49512]),(420,[8552,30810,61620,122925,245850]),(421,[10600,32858,81965,82280]),(425,[4456,41050,61800,491565]),(427,[2138,8552,123240,491700]),(428,[4186,10600,24936,82280,164020]),(429,[6234,12648,49242,98349,98664]),(432,[4456,12378,33128,61800]),(434,[4276,8552,16474,123240,491700]),(435,[6324,10600,24936,61530,82280,491610]),(436,[8372,12648,20570,41320,98664]),(438,[12468,16744,24666,31080,98484]),(440,[16564,20840,49512,163885,245940]),(442,[20660,24936,32858,82280,491610]),(445,[2408,31080,82010,245805]),(446,[4456,33128,41050,61800]),(448,[8552,32948,123240,491700]),(450,[12648,41320,49242,98664,123060,163930]),(454,[20840,49512,164200]),(455,[123240,491700]),(456,[24936,49332,61530,82280,491610]),(461,[2228,163885,164200]),(462,[4276,61620,123240,245850,491700]),(463,[6324,82280]),(464,[8372,41320,98664]),(465,[10420,122970]),(466,[2093,2408,12468,82010]),(468,[6189,6504,16564,49512,164200,245940]),(470,[10285,10600,20660,82280,164020,491610]),(471,[12333,12648,98664]),(472,[24756,82100]),(473,[2408,16429,16744]),(475,[6504,20525,20840,30900,164200]),(476,[8552,32948,123240,491700]),(477,[10600,24621,24936]),(480,[16744,30765,31080,41140,98484,245805]),(485,[41005,41320,163930]),(486,[122970]),(487,[2408,31080,246120]),(489,[6504,49197,49512]),(490,[8552,61620,123240,245850,491700]),(491,[10600]),(492,[12648,41320,98664,123060]),(495,[61485,61800,491565]),(496,[2228,20840,49512,164200]),(501,[2408,12468,31080,245805,246120]),(502,[4456,33128,61800]),(503,[6504,16564,164200]),(505,[10600,20660,81965,82280]),(508,[16744,98484,246120]),(510,[20840,30900,49512,164200,245940]),(512,[4186,24936,82280,164020]),(513,[6234,98349,98664]),(515,[10330,31080,41140,246120]),(516,[12378,33128,61800]),(520,[8372,20570,41320,98664,123060]),(522,[12468,24666,246120]),(525,[30810,61620,122925,123240,245850,491700]),(530,[4456,41050,61800]),(531,[6504,30900]),(532,[8552,32948,123240,491700]),(534,[12648,49242,98664]),(536,[16744,41140,246120]),(540,[24936,49332,61530,82280,164020,491610]),(543,[31080,98484,246120]),(546,[61620,123240,245850,491700]),(548,[41320,98664]),(552,[6189,49512,164200,245940]),(560,[123240,491700])]
private def k8_g0_7 : List (ℕ × List ℕ) := [(161,[6288,20624]),(166,[2192,16528,30864]),(174,[4240,32912]),(175,[6288,20624,49296]),(181,[4240,32912,61584]),(182,[6288,20624,49296])]
private def k8_g0_8 : List (ℕ × List ℕ) := [(498,[6324,12528,24936,491526]),(506,[2049,41320]),(507,[2050,4097,24756,30960,98448,245832,491535]),(508,[2051,4098,6145,33008,491536]),(509,[2052,4099,6146,8193]),(510,[2053,4100,6147,8194,10241,30900,49512,491538,491664]),(511,[2054,4101,6148,8195,10242,12289,32948]),(512,[4102,6149,8196,10243,12290,41200,164020,491540]),(515,[2058,4105,6152,10246,12293,16387,20481,41140,163960,245840]),(516,[4106,6153,8200,12294,16388,20482,49392,61800,245904,491544]),(519,[6156,10250,12297,20485,24579,49332,123024]),(522,[4112,6159,12300,16394,20488,24582,30723,32770,61680,491550]),(524,[4114,8208,10255,16396,20490,24584,30725,32772]),(525,[2068,6162,10256,12303,24585,30726,32773,40961,61620,245850]),(532,[8216,16404,20498,24592,32780,40968,49156,82160,491560]),(535,[2078,30736,32783,61441,82100]),(536,[4126,16408,24596,32784,40972,49160,61442]),(539,[10270,30740,40975,61445,163984]),(540,[12318,24600,32788,40976,49164,61446,98544,491568]),(541,[2084]),(542,[4132,16414,40978,61448]),(543,[6180,30744,49167,61449,98484,246120,491760]),(544,[8228,20510,32792,40980,49168,61450]),(545,[2088,10276,81921]),(546,[4136,12324,24606,49170,61452,81922,123240,491700]),(550,[2093,12328,20516,32798,61456,81926]),(552,[6189,16424,24612,49176,61458,81928,123120,245940,491580]),(554,[4144,10285,20520,40990,61460,81930,98306]),(555,[6192,12333,30756,98307,123060,245880]),(556,[2288,8240,24616,32804,81932,98308,491521]),(557,[4336,10288,16429,98309,491522]),(558,[6384,12336,49182,61464,98310,491523])]
private def k8_g0_9 : List (ℕ × List ℕ) := [(144,[2128]),(145,[4176]),(146,[6224]),(147,[8272]),(148,[10320]),(149,[12368]),(151,[16464]),(153,[20560]),(155,[24656]),(158,[30800]),(159,[32848]),(163,[41040]),(167,[49232]),(173,[61520]),(183,[82000]),(191,[98384]),(203,[122960]),(207,[2128]),(208,[4176]),(209,[6224]),(210,[8272]),(211,[10320]),(212,[12368]),(214,[16464]),(216,[20560]),(218,[24656]),(221,[30800]),(222,[32848]),(223,[163920]),(226,[41040]),(230,[49232]),(236,[61520]),(246,[82000]),(254,[98384]),(263,[245840]),(266,[122960]),(286,[163920]),(306,[6384]),(307,[8432]),(308,[10480]),(309,[12528]),(313,[20720]),(315,[24816]),(318,[30960]),(327,[49392]),(333,[2128,61680])]
private def k8_g1_0 : List (ℕ × List ℕ) := [(4,[1,2,3]),(5,[1,2,3,4]),(6,[2,3,4]),(7,[1,3,4,6]),(8,[2,4,6]),(9,[1,3,6,8]),(10,[1,2,4,6,8,9]),(11,[2,3,8,9]),(12,[3,4,6,8,9]),(13,[1,4,9,12]),(14,[2,6,8,12]),(15,[3,6,9,12]),(16,[4,8,12]),(17,[1,8,9,16]),(18,[2,6,9,12,16]),(19,[1,3,16,18]),(20,[2,4,8,12,16,18]),(21,[3,9,12,18]),(22,[4,6,16,18]),(24,[6,8,12,16,18]),(25,[1,9,16,24]),(26,[2,8,18,24]),(27,[3,9,18,24]),(28,[4,12,16,24]),(30,[6,12,18,24]),(32,[8,16,24]),(40,[4,16,24,36]),(42,[6,18,24,36]),(48,[12,24,36]),(51,[3,48]),(52,[4,16,36,48]),(54,[6,18,36,48]),(60,[12,24,36,48]),(72,[24,36,48]),(84,[12,36,48,72])]
private def k8_g1_1 : List (ℕ × List ℕ) := [(10,[9]),(11,[9]),(12,[9]),(13,[9]),(15,[9]),(17,[9]),(18,[9]),(19,[18]),(20,[18]),(21,[9,18]),(22,[18]),(24,[18]),(25,[9]),(26,[18]),(27,[9,18]),(30,[18]),(33,[9]),(34,[18]),(36,[18]),(37,[36]),(38,[36]),(39,[36]),(40,[36]),(42,[18,36]),(44,[36]),(45,[9,36]),(48,[36]),(52,[36]),(54,[18,36]),(57,[9]),(60,[36]),(66,[18]),(72,[36]),(73,[72]),(74,[72]),(75,[72]),(76,[72]),(78,[72]),(80,[72]),(81,[9,72]),(84,[36,72]),(88,[72]),(90,[18,72]),(96,[72]),(108,[36,72]),(120,[72]),(144,[72]),(145,[144]),(146,[144]),(147,[144]),(148,[144]),(150,[144]),(152,[144]),(153,[9,144]),(156,[144]),(160,[144]),(162,[18,144]),(168,[144]),(180,[36,144]),(216,[72,144]),(288,[144])]
private def k8_g1_2 : List (ℕ × List ℕ) := [(18,[16]),(24,[16]),(52,[16,48]),(60,[48]),(64,[16,48]),(160,[16,144]),(192,[48,144]),(288,[144])]
private def k8_g1_3 : List (ℕ × List ℕ) := [(10,[1]),(11,[2]),(12,[3]),(13,[4]),(15,[6]),(17,[8]),(18,[9]),(19,[1]),(20,[2]),(21,[3,12]),(22,[4]),(24,[6]),(25,[16]),(26,[8]),(27,[9,18]),(34,[16]),(36,[18]),(37,[1]),(38,[2]),(39,[3]),(40,[4]),(42,[6,24]),(44,[8]),(45,[9,36]),(48,[12]),(52,[16]),(54,[18,36]),(57,[48]),(66,[48]),(74,[2]),(81,[9,72]),(84,[12,48]),(90,[18,72]),(108,[36,72]),(145,[1]),(152,[8]),(153,[9,144]),(156,[12]),(160,[16]),(162,[18,144]),(168,[24]),(180,[36,144]),(216,[72,144])]
private def k8_g1_4 : List (ℕ × List ℕ) := [(25,[9]),(34,[18]),(52,[36]),(57,[9]),(66,[18]),(84,[36]),(88,[72]),(120,[72]),(153,[9]),(160,[144]),(162,[18]),(180,[36]),(192,[144]),(216,[72]),(288,[144])]
private def k8_g2_0 : List (ℕ × List ℕ) := [(69,[129025,129026,129027,129028,129029]),(70,[129025,129026,129027,129028,129029,129030]),(72,[129025,129027,129028,129029,129030,129032]),(74,[129025,129027,129029,129030,129032,129033,129034]),(75,[129026,129028,129030,129032,129033,129034]),(77,[129026,129028,129030,129032,129033,129034,129036]),(78,[129027,129029,129033,129034,129036]),(79,[129025,129028,129030,129032,129034,129036,129039]),(80,[129025,129026,129029,129033,129036,129039,129040]),(83,[129028,129029,129032,129034,129036,129039,129040,129042]),(84,[129025,129029,129030,129033,129039,129040,129042,129044]),(85,[129026,129030,129034,129036,129040,129042,129044]),(86,[129027,129032,129039,129042,129044]),(87,[129028,129032,129033,129036,129040,129042,129044]),(88,[129025,129029,129033,129034,129039,129044,129048]),(89,[129026,129030,129034,129040,129042,129044,129048]),(93,[129030,129034,129039,129042,129044,129048]),(95,[129026,129032,129036,129040,129044,129048,129054]),(99,[129030,129036,129040,129044,129048,129054]),(107,[129028,129044,129048,129060,129064]),(111,[129032,129042,129048,129060,129064,129069]),(113,[129026,129034,129044,129054,129064,129069,129072]),(123,[129036,129044,129054,129060,129064,129069,129072]),(131,[129032,129044,129072,129084,258049,258050,258051,258052]),(132,[129033,129069,258049,258050,258051,258052,258053]),(133,[129034,129054,129064,129084,258049,258050,258051,258052,258053,258054]),(135,[129036,129048,129072,129084,258049,258051,258052,258053,258054,258056]),(136,[129096,258050,258052,258053,258054,258056,258057]),(138,[129039,129069,129084,129096,258050,258052,258054,258056,258057,258058]),(139,[129040,129060,129084,129096,258049,258051,258053,258056,258057,258058,258060]),(140,[129096,258050,258052,258054,258056,258057,258058,258060]),(143,[129044,129064,129084,129096,258049,258050,258053,258057,258060,258063,258064]),(144,[129025,129104,258050,258051,258054,258056,258058,258060,258063,258064]),(145,[129026,129096,129104,258051,258052,258057,258063,258064,258066]),(146,[129027,129104,258052,258053,258056,258058,258060,258063,258064,258066]),(147,[129028,129048,129060,129084,129096,129104,258049,258053,258054,258057,258063,258064,258066,258068]),(148,[129029,129069,129104,258050,258054,258058,258060,258064,258066,258068]),(149,[129030,129104,258051,258056,258063,258066,258068]),(150,[129096,258052,258056,258057,258060,258064,258066,258068]),(152,[129033,258050,258054,258058,258064,258066,258068,258072]),(158,[129039,129104,129114,258050,258056,258060,258064,258068,258072,258078]),(186,[129027,129144,258060,258068,258078,258084,258088,258093,258096]),(258,[129204,258060,258120,258168,516097,516098,516099,516100,516101]),(263,[129104,129144,129204,516097,516099,516101,516102,516104,516105,516106]),(266,[258068,258108,258128,258168,516098,516100,516102,516104,516105,516106,516108]),(268,[516097,516100,516102,516104,516106,516108,516111]),(270,[258072,258168,516098,516099,516102,516104,516106,516108,516111,516112]),(272,[258192,516100,516101,516104,516106,516108,516111,516112,516114]),(273,[129114,129204,258192,516097,516101,516102,516105,516111,516112,516114,516116]),(274,[258192,516098,516102,516106,516108,516112,516114,516116]),(276,[258078,258138,258168,258192,516100,516104,516105,516108,516112,516114,516116]),(304,[129025,129264,516100,516108,516132,516136,516144]),(306,[129027,129264,258108,258168,516102,516120,516126,516144]),(318,[129039,129264,258120,258192,258228,516102,516114,516132,516156,645121,645122]),(320,[516104,516116,516144,516156,645121,645122,645123,645124]),(322,[258228,516106,516126,516136,516156,645121,645122,645123,645124,645125,645126]),(324,[516108,516120,516144,516156,645121,645123,645124,645125,645126,645128]),(326,[258128,258168,258228,516168,645121,645123,645125,645126,645128,645129,645130]),(327,[129048,129168,129264,516111,516141,516156,516168,645122,645124,645126,645128,645129,645130]),(333,[129054,129264,516097,516176,645122,645123,645126,645128,645130,645132,645135,645136]),(336,[258138,258228,516100,516120,516132,516156,516168,516176,645121,645125,645126,645129,645135,645136,645138,645140]),(340,[516104,516136,516144,516168,516176,645121,645125,645129,645130,645135,645140,645144]),(343,[129064,129264,516186,645124,645128,645132,645136,645138,645140,645144]),(348,[129069,516112,516132,516144,516168,516176,516186,645123,645129,645138,645150]),(363,[129084,129204,129264,645128,645138,645144,645156,645160,645165]),(375,[129096,258057,516099,516216,645132,645140,645150,645156,645160,645165,645168]),(399,[516240,645124,645144,645156,645180,645192,645200]),(411,[258093,516240,645136,645156,645168,645192,645200,645210]),(494,[258408,516098,516336]),(495,[516099,516336,645180,645240]),(507,[516111,516336,645192,645264,645300,1032193,1032194]),(510,[258192,258408,516114,645300,1032193,1032194,1032195,1032196,1032197]),(511,[645300,1032193,1032194,1032195,1032196,1032197,1032198]),(512,[516116,516276,516336,1032194,1032195,1032196,1032197,1032198]),(515,[645200,645240,645300,1032193,1032195,1032197,1032198,1032200,1032201,1032202]),(516,[258408,516120,516240,516336,1032194,1032196,1032198,1032200,1032201,1032202]),(517,[1032193,1032195,1032197,1032200,1032201,1032202,1032204]),(519,[645264,645300,1032195,1032197,1032201,1032202,1032204]),(520,[1032193,1032196,1032198,1032200,1032202,1032204,1032207]),(521,[1032193,1032194,1032197,1032201,1032204,1032207,1032208]),(522,[516126,516336,1032194,1032195,1032198,1032200,1032202,1032204,1032207,1032208]),(524,[1032196,1032197,1032200,1032202,1032204,1032207,1032208,1032210]),(525,[645210,645300,1032193,1032197,1032198,1032201,1032207,1032208,1032210,1032212]),(526,[258408,1032194,1032198,1032202,1032204,1032208,1032210,1032212]),(528,[516132,1032196,1032200,1032201,1032204,1032208,1032210,1032212]),(529,[1032193,1032197,1032201,1032202,1032207,1032212,1032216]),(532,[516136,516336,1032196,1032200,1032204,1032208,1032210,1032212,1032216]),(534,[258408,1032198,1032202,1032207,1032210,1032212,1032216]),(536,[1032194,1032200,1032204,1032208,1032212,1032216,1032222]),(537,[516141,1032195,1032201,1032210,1032222]),(539,[645264,1032197,1032207,1032212,1032222]),(540,[516144,516336,1032198,1032204,1032208,1032212,1032216,1032222]),(543,[129264,129384,645300,1032201,1032207,1032216,1032228]),(544,[1032202,1032208,1032212,1032216,1032222,1032228]),(546,[258228,258408,1032194,1032204,1032210,1032222,1032228,1032232]),(548,[1032196,1032212,1032216,1032228,1032232]),(550,[1032198,1032208,1032222,1032228,1032232,1032237]),(552,[516156,516276,516336,1032200,1032210,1032216,1032228,1032232,1032237]),(554,[1032194,1032202,1032212,1032222,1032232,1032237,1032240]),(556,[645121,645360,1032196,1032204,1032228,1032232,1032240]),(557,[645122,645360,1032197,1032237,1032240]),(558,[645123,645360,1032198,1032216,1032222,1032240]),(559,[645124,645360,1032207,1032232,1032237]),(560,[645125,645360,1032200,1032208,1032228,1032232,1032240]),(564,[516168,645129,1032204,1032212,1032222,1032228,1032232,1032237,1032240]),(567,[645132,645360,1032195,1032207,1032240,1032252]),(568,[1032196,1032208,1032216,1032232,1032240,1032252]),(570,[645135,645360,1032198,1032210,1032228,1032252]),(572,[516176,516336,1032200,1032212,1032240,1032252]),(579,[645144,645264,645360,1032207,1032237,1032252,1032264]),(582,[516186,1032210,1032222,1032240,1032264]),(584,[1032212,1032232,1032252,1032264]),(588,[1032196,1032216,1032228,1032252,1032264,1032272]),(592,[1032200,1032232,1032240,1032264,1032272]),(594,[1032202,1032222,1032252,1032272]),(596,[1032204,1032264,1032272,1032282]),(599,[1032207,1032272,1032282]),(600,[645165,1032208,1032228,1032240,1032264,1032272,1032282]),(604,[1032212,1032232,1032252,1032272,1032282]),(606,[258288,258408,1032264,1032282]),(612,[516216,516336,1032240,1032252]),(636,[516240,516456,1032204,1032264,1032312,1290241,1290242,1290243,1290244,1290245])]
private def k8_g2_1 : List (ℕ × List ℕ) := [(99,[129040]),(119,[129040,129072]),(127,[129040,129072]),(144,[129104,258064]),(145,[129104,258064]),(146,[129104,258064]),(147,[129104,258064]),(148,[129104,258064]),(151,[129072,129104]),(153,[129104]),(158,[129104,258064]),(159,[129040,129072,129104]),(162,[258064]),(182,[258064,258096]),(191,[129072,129104]),(202,[258064]),(208,[129168,258128]),(210,[129168,258128]),(211,[129168,258128]),(212,[129168,258128]),(214,[258096,258128]),(222,[129168,258064,258096,258128]),(223,[129104,129168]),(231,[129072,129168]),(254,[258096,258128]),(271,[258192,516112]),(272,[258192,516112]),(273,[258192,516112]),(274,[258192,516112]),(276,[258192,516112]),(286,[258128,258192]),(294,[258096,258192]),(304,[129264,516144]),(306,[129264,516144]),(308,[129264,516112,516144]),(315,[129264,516144]),(318,[129264,258192]),(319,[129040,129264]),(327,[129168,129264]),(330,[258192,516144]),(333,[129264,516176,645136]),(335,[516176,645136]),(336,[516176,645136]),(337,[516176,645136]),(343,[129264,645136]),(348,[516112,516144,516176]),(351,[129072,129264,645136]),(369,[258288,645168]),(371,[258288,645136,645168]),(378,[258288,645168]),(379,[645136,645168]),(380,[516144,516176]),(383,[129104,129264,645168]),(396,[258288,645200]),(399,[516240,645200]),(401,[516240,645200]),(406,[258288,516240]),(411,[516240,645136,645168,645200]),(423,[129264,645168]),(443,[645168,645200]),(446,[258128,258288]),(475,[645200,645264]),(483,[645168,645264]),(507,[516336,645264]),(508,[516112,516336]),(516,[516240,516336]),(522,[516336,1032208]),(532,[516336,1032208]),(540,[516144,516336,1032208]),(556,[645360,1032240]),(557,[645360,1032240]),(558,[645360,1032240]),(560,[645360,1032208,1032240]),(567,[645360,1032240]),(568,[1032208,1032240]),(571,[645136,645360]),(572,[516176,516336,1032240]),(585,[645360,1032272]),(587,[1032272]),(592,[1032240,1032272]),(600,[1032208,1032240,1032272]),(603,[645168,645360]),(612,[516336,1032240])]
private def k8_g2_2 : List (ℕ × List ℕ) := [(312,[172212,229556,258228,430170,516141]),(321,[43188,258228,286900,516141]),(330,[143540,258228,286900,430170,573485]),(335,[71860,286900,430125,573485]),(344,[28762,172212,286900,516186]),(366,[258228,516186,645165]),(372,[14696,86106,229556,344244,516186,573530,645165]),(373,[14696,573485,573530]),(375,[14696,29032,430125,573530,645165]),(377,[14696,29032,516141]),(378,[29032,344154,344244,573530]),(382,[14696,29032,43368,516186,573530,688173]),(384,[29032,43368,172212,645165,688173]),(385,[43368,573485,573530,688173]),(386,[29032,43368,114778,258228,573530,688173]),(387,[14696,43368,688173]),(389,[29032,43368,57704,688173]),(390,[29032,57704,215085,516186,573530,645165]),(391,[14696,43368,57704,430260,688173]),(393,[43368,57704,129114,430260,688173]),(394,[29032,57704,430260,573530]),(396,[43368,57704,72040,344244,430260,688173]),(400,[57704,72040,143450,286900,430260,573530,645165]),(405,[43368,72040,86376,215220,430260,573485,688173]),(407,[14696,72040,86376,645210]),(408,[57704,86376,344244,645165,645210]),(411,[43368,72040,258093,645210,688173]),(414,[29032,86376,172122,430260]),(415,[14696,72040,645210]),(417,[86376,115048,516141,645210]),(418,[57704,86376,115048,573530]),(419,[72040,115048]),(420,[115048,430170,430260,645165,645210]),(421,[43368,115048,645210,688173]),(422,[29032,86376,115048,516186]),(425,[72040,129384,286765,645210]),(426,[86376,115048,129384,258228]),(427,[14516,14696,129384,688218]),(428,[57704,115048,129384,344244,688218]),(429,[43368,129384,645210,688173,688218]),(431,[115048,129384,143720,688218]),(432,[86376,115048,143720,688218]),(436,[57704,115048,143720,516276,688218]),(440,[115048,143720,286900,516276,645165]),(445,[143720,172392,573485,645210]),(446,[115048,143720,172392,688218]),(448,[57524,57704,172392,516276]),(450,[86376,143720,172392,430260,573530,688218]),(454,[29032,143720,172392]),(455,[71860,72040]),(456,[115048,172392,258138,516276,688218]),(466,[215400,573620,688218,860205]),(468,[57704,172392,215400,344244,573620,860205]),(470,[143720,215400,286810,430260,573620,860205]),(475,[72040,215400,229736,573620,860205]),(476,[114868,115048,229736,573620]),(477,[215400,229736,860205]),(480,[215400,229736,516276,573620,645165,860205]),(490,[143540,143720,258408,573530,573620]),(496,[115048,229736,258408,645300]),(516,[258408,287080,860250])]
private def k8_g2_3 : List (ℕ × List ℕ) := [(144,[129104]),(145,[129104]),(146,[129104]),(147,[129104]),(148,[129104]),(149,[129104]),(151,[129104]),(153,[129104]),(155,[129104]),(158,[129104]),(159,[129104]),(163,[129104]),(167,[129104]),(173,[129104]),(183,[129104]),(191,[129104]),(203,[129104]),(207,[258128]),(208,[258128]),(209,[258128]),(210,[258128]),(211,[258128]),(212,[258128]),(214,[258128]),(216,[258128]),(218,[258128]),(221,[258128]),(222,[258128]),(223,[129104]),(226,[258128]),(230,[258128]),(236,[258128]),(246,[258128]),(254,[258128]),(263,[129104]),(266,[258128]),(286,[258128]),(306,[129264]),(307,[129264]),(308,[129264]),(309,[129264]),(313,[129264]),(315,[129264]),(318,[129264]),(327,[129264])]
private def k8_g2_4 : List (ℕ × List ℕ) := [(152,[14480]),(153,[14480]),(154,[14480]),(155,[14480]),(156,[14480]),(157,[14480]),(159,[14480,28816]),(160,[28816]),(161,[14480,28816]),(162,[28816]),(163,[14480,28816]),(164,[28816]),(166,[14480,28816,43152]),(167,[14480,43152]),(168,[28816,43152]),(171,[14480,43152]),(173,[28816,43152,57488]),(174,[28816,57488]),(175,[14480,43152,57488]),(177,[43152,57488]),(178,[28816,57488]),(180,[43152,57488,71824]),(181,[14480,43152,71824]),(182,[28816,57488,71824]),(184,[57488,71824]),(187,[57488,71824,86160]),(188,[28816,57488,86160]),(189,[43152,71824,86160]),(191,[14480,71824,86160]),(192,[57488,86160]),(196,[57488,86160]),(198,[28816,86160]),(202,[57488,86160,114832]),(203,[71824,114832])]
private def k8_g2_5 : List (ℕ × List ℕ) := [(60,[14341,28688,28712,43017,43023,43032,43044,57346,57352,57364,71681,71690,86019,86022,86028,86031,114689]),(77,[14346,14376,28675,28687,28720,28732,43016,57345,71692,71710,71716,86021,86036,114694,114697,114703,114706,129026,129032,143361,143364]),(86,[28684,28696,28720,28732,43013,57354,71683,71716,71725,71728,86036,114703,114706,114712,129032,129044,143361,143364,143370]),(89,[28687,28717,28732,28744,43016,43028,57345,71686,71704,71728,114691,114697,114706,114718,129026,129044,143364,143376,172034]),(92,[28690,28702,28720,28744,57348,57360,57384,71689,71725,86018,86036,114694,114700,114712,114718,129029,143370,143376,172034,172037]),(116,[28744,28762,43088,57384,114700,114718,114724,114733,114736,129029,143376,143400,172034,172040,172052,215045,215048,229377]),(123,[43080,43098,57424,71720,129036,129054,129060,129069,129072,143365,172041,172047,172056,172068,215043,215046,215052,215055,229381,229384]),(128,[14337,28762,57384,71725,71770,86096,114700,114712,114748,129029,143370,172052,215048,215060,229377,229380,229386]),(131,[14340,43088,71716,71728,71752,71770,114703,114733,114748,114760,129032,129044,143361,215042,215060,229380,229392,258050]),(135,[14344,14416,28673,43098,71720,86061,86106,129036,129048,129084,143365,172035,172068,172077,172080,215055,215058,215064,229384,229396,258051,258054]),(156,[43023,43128,57352,57424,71681,86106,114728,129069,129114,143440,172044,172056,172092,215043,215076,215085,215088,229396,258063,258066,258072,286721,286724,286730]),(168,[43152,57364,57424,86022,86136,129069,129114,172056,172092,172104,215043,215055,215088,215100,229384,258060,258078,258084,286724,286736]),(170,[28708,28816,71695,71800,86024,86096,114778,143400,172112,215045,229386,258068,286726,286735,286738,286744]),(180,[43152,86034,86106,114692,143440,172068,172080,172104,172122,215055,215085,215100,215112,229384,229396,258072,258096,286730,286736,344070,344073]),(201,[43068,43128,86160,129042,129114,215076,215088,215112,215130,258063,258093,258108,258120,286721,344067,344073,344082,344094]),(212,[114724,114832,172040,172112,229416,258128,286732,286744,286768,286780,344084]),(255,[14344,28673,129096,129168,129204,215070,215130,215160,215184,258057,344136,430095,430110]),(262,[14351,14576,28680,43009,143432,143504,143540,229466,229496,229520,258064,286722,430084,430120,516100]),(270,[28688,43017,57346,86196,143440,172212,215085,258072,258168,286730,344136,344154,430092,430110,430116,430125,430128,516099,516102,516108,516111]),(276,[43023,43248,57352,71681,172104,172176,172212,258138,258168,258192,286736,344112,430086,430098,430116,430140,516105,516108,516114]),(285,[43032,43152,43248,71690,86019,86256,215100,215160,258192,430095,430125,430140,430152,516099,516105,516114,516126,573442]),(290,[28708,71695,71920,86024,286810,286840,286864,344066,430100,516104,573444]),(308,[57384,114700,114928,129029,286768,286840,286864,344084,344144,516104,573444,573456]),(348,[57424,129069,172056,172176,172272,215043,215280,344124,344184,430098,430170,516132,516144,516168,516186,573448,573460,645123,645129,645138,645150,688134,688137]),(372,[86106,172080,172272,229396,258054,258288,344208,344244,516156,516168,516186,573520,645129,645165,688134,688140,688152,688158]),(390,[143440,215085,258072,258192,258288,286730,430140,430200,516114,516186,573520,645135,645165,645180,645192,688134,688152,688176]),(393,[43368,129114,215088,215280,430260,645138,645150,645168,645192,688137,688173]),(396,[43368,172104,258078,258288,286736,344244,430260,516120,516216,688140,688158,688164,688173,688176]),(447,[129168,129384,172392,516276,645132,645192,645240,860163,860172,860175,860184]),(456,[172392,258138,344112,344304,430086,430320,516240,516276,688188,688200,688218,860166,860172,860184,860190]),(468,[172176,172392,215400,344124,344244,344304,430098,688140,688200,688248,860178,860184,860196,860205]),(486,[258168,258288,430116,688158,688218,688248,688272,860166,860178,860196,860220]),(522,[86256,86376,430152,516126,516336,573442,688308,860232,860250,1032195,1032198,1032204,1032207]),(525,[215220,215400,573445,645210,645300,860205,860250,1032198,1032201,1032207,1032210]),(564,[172272,172392,516168,645129,688308,860184,860280,1032204,1032222,1032228,1032237,1032240,1146881]),(570,[430200,430320,645135,645360,860250,860280,860304,1032198,1032210,1032228,1032252,1146884]),(576,[344424,430440,688248,688308,860196,860304,1032204,1032216,1032240,1032252,1146881,1146884,1146890]),(579,[645144,645264,645360,688131,688368,860304,1032207,1032237,1032252,1032264,1146884,1146896])]
private def k8_g2_6 : List (ℕ × List ℕ) := [(118,[71760,143378,143384,143396,143405,215041,215050]),(136,[143366,143378,143396,143420,215041,215056]),(138,[143368,143380,215043,215049,215058,215070]),(140,[71725,71770,143370,143400,215045,215060]),(145,[71760,143375,143405,143420,143432,215050,215056,286722]),(148,[143378,143390,143408,143432,215080,286722,286725]),(156,[71681,143440,215043,215076,215085,215088,286721,286724,286730]),(158,[71683,71800,143400,215045,286723,286726,286732,286735]),(160,[71685,143390,143420,215080,286725,286728]),(168,[215043,215055,215088,215100,286724,286736]),(170,[71695,71800,143400,215045,286726,286735,286738,286744]),(171,[71696,215046,215058,215076,215100,286721,286736]),(173,[71698,71770,215048,215060,286723,286729,286738,286750]),(180,[143440,215055,215085,215100,215112,286730,286736]),(185,[71710,71770,71800,71824,215060,286735,286750]),(188,[215120,286738,286744,286756,286765]),(191,[71716,71824,143361,215120,286723,286756,286765,286768]),(200,[71725,143370,215120,286732,286750,286756,286765,286768]),(210,[143380,143440,215085,215130,286730,286760]),(215,[71740,71800,215120,286735,286765,286780,286792,430082]),(225,[215100,215112,215130,430083,430089,430092]),(226,[143396,143504,215041,286800,430081,430084,430090]),(228,[215043,215160,286760,430083,430086,430092,430095]),(230,[71860,143400,215045,286750,286780,430085,430088]),(240,[215055,215160,286760,430086,430095,430098,430104]),(243,[215058,215130,430083,430089,430098,430110]),(245,[71770,71860,215060,215120,286765,286810,430085,430100]),(270,[143440,215085,286730,430092,430110,430116,430125,430128]),(278,[71683,71920,286738,286810,430088,430100]),(280,[71685,143450,143540,286740,286800,430090,430120]),(285,[71690,215100,215160,430095,430125,430140,430152,573442]),(290,[71695,71920,286810,286840,286864,430100,573444]),(305,[71710,71920,215120,286765,430160,573441,573450]),(310,[143480,143540,430120,573446,573455,573458,573464]),(315,[71720,143365,215130,215220,430125,430170,573445,573460]),(320,[71725,143370,286780,286840,430160,573450,573456,645122]),(322,[143372,143600,573452,573458,573470,573476,645121,645124]),(326,[143376,286900,573456,573480,645125,645128]),(330,[143380,430140,430152,430170,573442,573460,645123,645129,645132]),(334,[143384,143504,143600,430084,573446,573464,573470,573488,645124,645136]),(335,[71740,71860,71920,286900,430085,573480,645125,645128]),(340,[143390,143600,286800,430090,573452,573470,573476,573485,573488,645121,645130]),(345,[215160,215220,430095,430200,573445,645126,645135,645138,645144]),(348,[215043,215280,430098,430170,573448,573460,645123,645129,645138,645150]),(350,[143400,215045,286810,286900,430100,430160,573450,573480,645125,645140]),(355,[71760,143405,215050,573455,573485,573500,573512,645130,645136]),(375,[215070,215280,430125,573520,645132,645150,645156,645165,645168]),(390,[143440,215085,286730,430140,430200,573520,645135,645165,645180,645192]),(420,[286760,430170,430260,573460,573520,645165,645210]),(430,[143480,143600,573470,573530,573560,573584,860164]),(436,[143720,573476,573584,645121,860161,860164,860170]),(438,[430260,645123,645240,860163,860166,860172,860175]),(441,[645126,645240,860166,860169,860175,860178]),(447,[645132,645192,645240,860163,860172,860175,860184]),(448,[573488,573560,573584,860164,860176]),(450,[430200,430260,645135,645240,860166,860175,860178,860184]),(453,[430083,430320,645138,645210,860163,860169,860178,860190])]
private def k8_g2_7 : List (ℕ × List ℕ) := [(130,[229379,229382,229388,229391]),(136,[229385,229388,229394]),(145,[229379,229385,229394,229406]),(148,[229382,229388,229400,229406]),(160,[229394,229400,229412,229421]),(163,[229379,229412,229421,229424]),(172,[229388,229406,229412,229421,229424]),(175,[229379,229391,229424,229436]),(184,[229388,229400,229424,229436]),(187,[229391,229421,229436,229448]),(196,[229400,229412,229436,229448]),(208,[229412,229424,229448,229466]),(232,[229436,229448,229466]),(247,[229391,229496]),(256,[229400,229496]),(262,[229406,229466,229496,229520]),(280,[229424,229496,229520]),(304,[229448,229520,229556]),(352,[229496,229556,688129,688132,688138]),(353,[229377,688130,688133]),(354,[229378,688131,688134,688140,688143]),(355,[229379,229616,688132,688144]),(356,[229380,688133,688136]),(357,[229381,688134,688137,688143,688146]),(358,[229382,229616,688138,688144]),(360,[229384,688137,688140,688146]),(362,[229386,688130,688148]),(364,[229388,229616,688132,688144]),(366,[688134,688143,688146,688152]),(367,[229391,229616,688129,688144]),(368,[229392,688130,688136,688148]),(372,[229396,688134,688140,688152,688158]),(376,[229400,229520,229616,688138,688144]),(382,[229406,229616,688144,688168]),(396,[688140,688158,688164,688173,688176]),(400,[229424,229616,688132,688144,688168]),(402,[688134,688146,688164,688188]),(411,[688143,688173,688188,688200]),(412,[229436,229556,229616,688144]),(414,[688146,688158,688176,688200]),(420,[688152,688164,688188,688200]),(432,[229456,688164,688176,688200,688218]),(472,[229496,229616,688144]),(486,[688158,688218,688248,688272]),(592,[229616,229736,688144,1146882,1146888,1146900])]
private def k8_g2_8 : List (ℕ × List ℕ) := [(93,[14416,43056,86064]),(99,[14416,43056,71696]),(102,[14416,86064,114704]),(106,[28752,57392,86032,172048]),(107,[43088,71728,114736]),(110,[28720,114736,143376]),(111,[14416,57424,71696]),(117,[14416,43056,129072]),(120,[57424,86064,114704]),(124,[28752,57392,143408,172048,215056]),(131,[43088,71728,229392]),(134,[86096,114736,143376,229392]),(146,[86096,129104,143376]),(148,[114768,143408,172048,258064]),(171,[43152,71696,129072,286736]),(175,[14384,14480,57488,71760,229424]),(180,[43152,143440,172080,258096,286736]),(182,[28720,28816,71824,86096]),(188,[28816,172112,215120,229392]),(203,[71728,71824,114832,129104,286768]),(220,[57488,143504,172048,229424]),(232,[57488,286800,344080,430096]),(252,[172080,172176,215184,229456]),(262,[14576,143504,229520,258064]),(271,[14480,14576,57584,229520,516112]),(276,[43248,172176,258192,286736,344112]),(278,[28816,28912,71920,344144]),(299,[71824,71920,114928,286864,573456]),(302,[28720,28912,114928,430160,573456]),(308,[114928,286768,286864,344144,573456]),(312,[86256,114704,229456,516144]),(320,[114832,114928,430160,573456]),(327,[14416,129168,129264,172272,344208]),(334,[28752,143504,143600,573488,645136]),(348,[57424,172176,172272,215280,516144]),(355,[71760,229616,645136,688144]),(358,[143408,143600,229616,573488,688144]),(369,[215184,215280,258288,430224,645168]),(372,[172080,172272,258288,344208,573520]),(378,[258288,430128,430224,645168]),(390,[143440,258192,258288,573520,688176]),(420,[344304,516144,516240,573520]),(432,[229456,344208,344304,688176]),(440,[114832,286960,688208]),(456,[344112,344304,430320,516240]),(472,[229616,573584,688144]),(474,[430224,430320,645264,860208]),(483,[645168,645264,688272,860208]),(498,[430128,430320,516336,860208]),(528,[344304,688272,860208]),(540,[516144,516336,688272]),(544,[573584,573680,1032208]),(550,[143600,573680,1032208]),(568,[573488,573680,1032208]),(570,[430320,645360,860304]),(579,[645264,645360,688368,860304,1146896]),(600,[573520,688272,688368,1032240,1146896]),(606,[258288,688368,1146896])]
private def k8_g2_9 : List (ℕ × List ℕ) := [(57,[71696]),(66,[71696]),(75,[71696]),(81,[71696]),(86,[71728]),(89,[71728,143376]),(92,[143376]),(95,[71728]),(98,[71728,143376]),(101,[143376]),(107,[71728]),(110,[143376]),(111,[71696]),(113,[71728]),(116,[143376]),(121,[71760,143408]),(124,[143408,215056]),(127,[71760,215056]),(130,[71760,143408]),(131,[71728]),(133,[143408,215056]),(136,[215056]),(145,[71760,215056]),(156,[143440,215088]),(159,[215088,286736]),(162,[143440,286736]),(165,[143440,215088]),(168,[215088,286736]),(171,[71696,286736]),(175,[71760]),(180,[143440,286736]),(191,[71824,215120,286768]),(200,[215120,286768]),(203,[71728,71824,286768]),(226,[143504,286800]),(229,[143504,430096]),(232,[286800,430096]),(235,[71760,286800]),(238,[143408,143504,430096]),(241,[215056,430096]),(270,[143440,430128]),(273,[215088,215184,430128]),(290,[71920,286864]),(299,[71824,71920,286864,573456]),(305,[71920,215120,430160]),(308,[286768,286864,573456]),(320,[430160,573456]),(326,[143376,573456]),(334,[143504,143600,573488,645136]),(340,[143600,286800,573488]),(358,[143408,143600,573488]),(369,[215184,215280,430224,645168]),(375,[215280,573520,645168]),(393,[215088,215280,645168]),(410,[286960,430160,645200])]
private def k8_g2_10 : List (ℕ × List ℕ) := [(84,[43023,57352,71681]),(91,[14372,57359,71688,86017]),(92,[28702,57360,71689,86018]),(100,[14381,57368,86026]),(110,[28720,86036,114694]),(112,[57380,114696,129025]),(114,[43053,86040,114698,129027]),(120,[86046,114704,129033,143362]),(126,[86052,129039,143368]),(134,[28744,114718,143376,172034]),(156,[57424,129069,172056,215043]),(162,[86088,172062,215049,229378]),(163,[71760,143405,215050,229379]),(180,[86106,172080,229396,258054]),(190,[143432,229406,258064,286722]),(252,[14341,172152,344100]),(256,[14345,28674,57524,344104]),(262,[14351,28680,43009,143504,430084]),(264,[28682,43011,258138,344112,430086]),(270,[28688,43017,57346,86196,430092]),(276,[43023,57352,71681,172176,344124,430098]),(278,[28696,57354,71683,286810,430100]),(306,[43053,86040,114698,129027,344154,430128,516102]),(340,[57416,143390,172048,229556,516136,573452]),(348,[57424,129069,172056,215043,430170,516144,573460]),(358,[57434,143408,143600,229382,573470]),(368,[114760,229392,258050,286900,573480,645125]),(372,[86106,172080,172272,229396,258054,516168,645129]),(381,[43128,215076,258063,286721,645138]),(390,[143440,215085,258072,286730,516186,688134]),(393,[129114,215088,215280,645150,688137]),(396,[172104,258078,286736,344244,688140]),(400,[143450,229424,229616,286740,573512,688144]),(456,[258138,344112,344304,430086,688200]),(480,[344136,430110,516276,860172]),(498,[344154,430128,430320,516102,860190]),(504,[172212,516108,688248,860196]),(522,[86256,430152,516126,573442]),(528,[344184,516132,573448,688272,860220]),(540,[430170,516144,516336,573460,860232]),(560,[286900,573480,645125,1032200]),(564,[172272,516168,645129,688308,1032204]),(568,[573488,573680,1032208]),(588,[344244,688140,860280,1032228]),(612,[516216,688164,860304,1032252,1146884]),(624,[688176,688368,1032264,1146896])]
private def k8_g2_11 : List (ℕ × List ℕ) := [(85,[71682]),(86,[71683]),(87,[71684]),(88,[71685]),(89,[71686]),(92,[71689]),(93,[71690]),(95,[71692]),(98,[71695]),(99,[71696]),(101,[71698]),(103,[71700]),(107,[71704]),(113,[71710]),(119,[71716,143361]),(120,[143362]),(121,[143363]),(123,[71720,143365]),(124,[143366]),(127,[143369]),(128,[71725,143370]),(130,[143372]),(131,[71728]),(136,[143378]),(138,[143380]),(154,[143396,215041]),(155,[71752,215042]),(157,[215044]),(158,[143400,215045]),(163,[71760,143405,215050]),(173,[71770,215060]),(189,[215076,286721]),(190,[143432,286722]),(193,[215080,286725]),(198,[143440,215085,286730]),(203,[71800,286735]),(208,[143450,286740]),(262,[143504,430084]),(276,[71681,430098]),(278,[71683,286810,430100]),(298,[143540,430120]),(311,[71716,143361]),(318,[143368,430140]),(320,[71725,143370]),(323,[71728,71920]),(330,[143380,430152,573442]),(340,[143390,573452]),(346,[143396,215041,573458]),(348,[215043,430170,573460]),(355,[71760,143405,215050]),(358,[143408,143600,573470]),(368,[286900,573480,645125]),(381,[215076,286721,645138]),(390,[143440,215085,286730]),(393,[215088,215280,645150]),(455,[71860,430085])]
private def k8_g2_12 : List (ℕ × List ℕ) := [(135,[14416,86061]),(152,[28762,172052]),(156,[57424,129069]),(163,[71760,143405,215050]),(170,[86096,229386]),(173,[71770,215060]),(175,[14456,229391]),(180,[86106,229396]),(198,[143440,215085,286730]),(208,[143450,286740]),(252,[14341,172152]),(273,[57349,215160,430095]),(276,[43023,344124]),(278,[57354,286810,430100]),(280,[71685,229496]),(288,[57364,430110]),(295,[14576,71700]),(298,[57374,143540,430120]),(306,[43053,114698,344154]),(308,[57384,129029,286840]),(315,[71720,143365,516111]),(320,[71725,143370,516116]),(330,[86256,143380,516126]),(333,[129054,215220,573445]),(338,[430160,573450]),(340,[143390,229556,516136]),(348,[57424,129069,430170,573460]),(358,[57434,143600,573470]),(368,[286900,573480,645125]),(390,[143440,215085,286730,516186]),(393,[129114,215280,645150]),(395,[71800,286735]),(423,[129144,344079,645180]),(425,[215120,286765])]
private def k8_req_0 : Fin 8 → ℕ := ![7,1,3,1,1,3,16,7]
private def k8_opt_0 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 7 6 6 k8_req_0 k8_g0_0 k8_g1_0 k8_g2_8 [(0,[28704]),(3,[28192]),(9,[29192]),(11,[28678]),(17,[28176]),(19,[28166]),(24,[27656]),(25,[27142]),(28,[26640]),(29,[25619,26128]),(30,[25608]),(32,[25096]),(33,[24595]),(35,[24584]),(38,[23056,24069,23566]),(39,[23560]),(40,[22536]),(41,[21518,22022]),(42,[21014]),(43,[21512,21011]),(47,[21000]),(57,[20488,19987]),(59,[18963]),(62,[18958]),(64,[19464]),(66,[18448]),(68,[17936]),(69,[17427,15392]),(76,[16902]),(77,[16392]),(79,[15878]),(81,[15368]),(82,[14854]),(84,[14342]),(85,[13830]),(88,[13318,12808]),(89,[11792]),(92,[12289]),(96,[11272]),(97,[10768]),(99,[10256]),(101,[9746]),(104,[8211]),(105,[8206,9222,7190]),(106,[7696]),(107,[8710,8200,7693]),(108,[7681]),(110,[6672]),(111,[6150]),(113,[4624,5638]),(114,[4621,5126,3603]),(116,[1557,4104]),(117,[1038,2566,1546,3077,529,22,2057])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_0 : checkCertOption 65536 720 3601 k8_opt_0 = true := by decide +kernel
private theorem k8_cert_0 : ∀ B, 720 ≤ B → B < 4321 → HasMomentWitness 8 720 k8_req_0 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_0
private def k8_req_1 : Fin 8 → ℕ := ![7,1,3,1,16,3,1,7]
private def k8_opt_1 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 7 3 6 k8_req_1 k8_g0_0 k8_g1_2 k8_g2_5 [(0,[15366]),(1,[15877]),(2,[18948]),(3,[14342]),(6,[18946]),(7,[15365,18434,17412]),(8,[17922]),(10,[14853]),(19,[16900]),(20,[13830]),(21,[16388]),(22,[13318]),(27,[10247]),(29,[12294]),(31,[12805]),(32,[11782]),(36,[11781]),(40,[9734]),(41,[10757]),(42,[8198]),(45,[12292]),(48,[9221]),(50,[8709]),(55,[11779]),(59,[7174]),(69,[6662,11777,11268,7685]),(70,[11776]),(73,[5638]),(74,[5126]),(79,[6149]),(80,[4614]),(83,[3078]),(88,[3589]),(97,[2053,6]),(100,[517]),(106,[4100]),(108,[3586]),(110,[2562]),(111,[2052]),(112,[1028]),(113,[2050]),(114,[516,1538])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_1 : checkCertOption 65536 720 3601 k8_opt_1 = true := by decide +kernel
private theorem k8_cert_1 : ∀ B, 720 ≤ B → B < 4321 → HasMomentWitness 8 720 k8_req_1 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_1
private def k8_req_2 : Fin 8 → ℕ := ![7,1,3,1,1,48,1,7]
private def k8_opt_2 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 7 6 6 k8_req_2 k8_g0_0 k8_g1_0 k8_g2_10 [(3,[22550]),(4,[23046]),(5,[22544]),(8,[22534]),(12,[22032]),(16,[22024]),(19,[21012]),(22,[21009]),(23,[21008]),(24,[21006]),(25,[21510]),(26,[21000]),(27,[20489,20997]),(29,[19987]),(32,[19464,18958]),(34,[18438]),(35,[17928]),(38,[17416]),(40,[16904]),(53,[14867]),(54,[16392]),(55,[14358,14862,15880]),(56,[16385,15368]),(58,[14854]),(59,[13841]),(61,[13838]),(66,[13318]),(69,[12307,12810]),(75,[11777]),(79,[11283,10782,9760]),(86,[10259]),(87,[9747]),(88,[10758,10248,9235]),(89,[8720,9736]),(92,[8208]),(96,[7688]),(103,[7184]),(104,[6675]),(105,[6670]),(107,[6664]),(108,[5139,5646,6157]),(110,[5128,6145]),(112,[3608]),(113,[4614,3603,4110]),(115,[3091]),(116,[3592,3086,2576]),(117,[2054,1552,1047]),(118,[8,513])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_2 : checkCertOption 65536 720 3601 k8_opt_2 = true := by decide +kernel
private theorem k8_cert_2 : ∀ B, 720 ≤ B → B < 4321 → HasMomentWitness 8 720 k8_req_2 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_2
private def k8_req_3 : Fin 8 → ℕ := ![7,9,1,1,9,1,16,63]
private def k8_opt_3 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 8 6 7 k8_req_3 k8_g0_4 k8_g1_1 k8_g2_1 [(2,[36908]),(3,[39463]),(7,[38951]),(9,[36906]),(10,[34860]),(11,[40985]),(12,[36904]),(13,[40983]),(14,[36903]),(15,[40982]),(16,[41998]),(18,[31288,35367,40473,40979]),(19,[31797]),(21,[41993]),(22,[34858,41486]),(24,[29243,40974]),(25,[30778]),(27,[34856,41481]),(28,[40969,34855]),(29,[38937,36893,40965,28219]),(30,[32300,40964]),(31,[36892,38935]),(32,[39438,33834,27195]),(33,[35868]),(35,[38930,39945]),(37,[36377,33831,29754]),(38,[36887]),(39,[35353]),(40,[33320]),(41,[38926]),(42,[38414]),(43,[32298]),(44,[30261]),(45,[34844,38922,37390]),(46,[38921]),(47,[32807,37897]),(48,[36878,24635]),(51,[34839]),(52,[36873]),(53,[33820]),(54,[36868]),(55,[29240]),(57,[28728]),(58,[34830,23611]),(60,[31274]),(61,[29237]),(63,[34825,33305]),(64,[29234,34318,31272]),(66,[30764,28213]),(67,[32281]),(69,[20539]),(71,[33294,33801]),(72,[25144]),(73,[26165,24632]),(74,[25653]),(75,[23610,17979]),(76,[23098,32265]),(77,[29228]),(79,[23608]),(80,[23096,10812,31758]),(82,[23605]),(83,[31246]),(84,[23093]),(85,[21560]),(86,[22581]),(87,[20536]),(88,[19512]),(89,[20533,16954]),(91,[18997]),(92,[17973,29721]),(93,[26663]),(94,[17461]),(95,[23596]),(96,[29209]),(97,[24615]),(99,[21548,27673]),(100,[29198]),(101,[23592]),(102,[29193,23591]),(103,[10299,29191]),(104,[26649]),(105,[21546,8763,13877,18476,29188]),(106,[20522]),(108,[24601,17452,12344]),(109,[20519]),(110,[26638]),(111,[10810]),(112,[24590,17450]),(113,[23577]),(114,[15404,10298,16426]),(115,[23575]),(116,[17448,9786,24585]),(117,[23063,21532,8762,24073,10809,16936]),(118,[17446]),(119,[10808,11829,14892,19996,23568]),(120,[13356]),(121,[11317]),(122,[10805]),(123,[23561,8760,18460,10803,19481,19991]),(126,[9269,18969,22030]),(127,[3131,8757,21518]),(128,[17436,21006,23553]),(129,[20494,1595,16924,14888,17945]),(132,[19465,15900,16919,20484,16408,14370]),(133,[18446,17427]),(134,[6712]),(135,[18953]),(136,[12328]),(137,[15895,18949]),(138,[17422]),(139,[4154]),(140,[10796]),(141,[17417]),(142,[3642]),(143,[5689,3130,17415]),(144,[1594]),(145,[5688]),(146,[5176]),(147,[17408]),(148,[5686,13847,15881,4664,6197]),(149,[4152]),(150,[5685,10794]),(151,[3128,5683]),(152,[2616]),(153,[1592]),(154,[10791]),(155,[3125,13838]),(156,[9256,14345]),(157,[13833]),(158,[9767]),(159,[9255,12809]),(160,[8743]),(161,[1080,8231]),(162,[10783]),(163,[7720]),(164,[11804]),(166,[1077]),(167,[5677]),(168,[10780,11801]),(169,[11799]),(170,[7207]),(171,[10778]),(172,[10777,5676]),(173,[5164]),(174,[10775]),(175,[11790]),(176,[3628]),(177,[2092]),(178,[1580,11785,8727,10767,53]),(179,[8215,11278]),(180,[10766]),(181,[7196]),(182,[5671,10758]),(183,[10754]),(184,[3112,8713]),(185,[2600]),(186,[1576,3111]),(188,[6679,9730]),(190,[5660]),(191,[7175]),(192,[4124]),(193,[5657]),(195,[5143,551]),(199,[3097,5648]),(202,[2583]),(203,[5646]),(205,[5641]),(210,[5120])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_3 : checkCertOption 65536 1440 2881 k8_opt_3 = true := by decide +kernel
private theorem k8_cert_3 : ∀ B, 1440 ≤ B → B < 4321 → HasMomentWitness 8 720 k8_req_3 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_3
private def k8_req_4 : Fin 8 → ℕ := ![7,9,1,16,9,1,1,63]
private def k8_opt_4 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 8 4 7 k8_req_4 k8_g0_4 k8_g1_4 k8_g2_0 [(0,[39945]),(1,[37897]),(3,[48135,59908,56325]),(4,[47623]),(5,[61952]),(6,[59907]),(8,[53254,59906]),(10,[53253]),(12,[52741,57858]),(15,[57346,49670]),(17,[60417]),(19,[38407,32270]),(20,[59905]),(22,[53252]),(23,[31246]),(26,[59904]),(27,[30734,46597]),(29,[52739,43526,57856]),(30,[29710,33805]),(34,[40966]),(35,[27662,50690]),(36,[38406,49666]),(37,[37894,34316,48131,45572]),(40,[38405]),(41,[37893]),(42,[36358,53249]),(45,[36357,52737]),(47,[44035]),(49,[49665]),(50,[44034]),(51,[38404]),(52,[37892]),(53,[36356]),(56,[37891]),(57,[38402,47104,36867]),(58,[37890,36355,33292]),(59,[44033]),(62,[36354]),(64,[31757,41985,35842,33801]),(65,[40961]),(67,[30733]),(68,[41984]),(70,[40960]),(72,[37888,32268]),(75,[34311]),(78,[28172]),(81,[29707]),(86,[30729]),(87,[30218]),(88,[24589]),(89,[30216,29193,23565]),(90,[29704]),(92,[26634]),(98,[29703]),(101,[17934]),(102,[16398]),(103,[23561]),(105,[24584,14350,22537]),(106,[13326]),(107,[21514,32771,12302]),(111,[30724,27141]),(114,[25095]),(115,[30723]),(116,[29188]),(117,[30211,23559,28676]),(118,[30722,28164]),(119,[29699]),(124,[30721]),(125,[21003]),(127,[17933]),(129,[25605,16397,24070,29185]),(130,[23046,26114]),(131,[29696]),(132,[21002]),(136,[20491,17420]),(137,[16396,23556]),(140,[24579,14348,19467]),(141,[18955]),(143,[17931]),(144,[16395]),(146,[22019,20490]),(147,[14347,20489]),(148,[13323,22018]),(151,[17930]),(154,[15881]),(155,[17928]),(159,[14856]),(162,[13320,22016,1037]),(163,[12808,525]),(165,[11784]),(168,[5132]),(172,[17927]),(173,[10760]),(174,[5131]),(175,[14343]),(178,[20996,9224,12295]),(180,[7689]),(182,[4105,6664]),(184,[15878,17925]),(185,[2568]),(187,[1032]),(189,[8]),(191,[16388]),(192,[14852,18435,5639]),(193,[17923,5127,14340,19970]),(194,[16899]),(195,[15875,18434,4103]),(196,[14851,16386]),(197,[15874,14339,2055,10245]),(198,[1543]),(199,[13315,20481,15362,1031]),(200,[14850]),(201,[12803]),(202,[11779,13826]),(204,[20480]),(205,[11267]),(206,[15873,7686]),(207,[15361]),(208,[17920,14337]),(209,[16896]),(210,[15872,4102,5125,10243]),(211,[12801]),(212,[14848]),(213,[13312]),(214,[11776,1029]),(215,[5124,8195]),(216,[10753,8706]),(217,[4100]),(218,[6659,3076]),(219,[7682,5123,2052,9729]),(220,[4611,1540,7170]),(221,[10752,1028]),(222,[5122]),(223,[4610]),(224,[4098,2051]),(225,[2050]),(226,[8704,6145]),(227,[5121]),(228,[7680,4097]),(229,[2561]),(230,[5632]),(231,[4608]),(232,[3584]),(233,[2048])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_4 : checkCertOption 65536 720 3601 k8_opt_4 = true := by decide +kernel
private theorem k8_cert_4 : ∀ B, 720 ≤ B → B < 4321 → HasMomentWitness 8 720 k8_req_4 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_4
private def k8_req_5 : Fin 8 → ℕ := ![7,1,3,1,1,3,1,112]
private def k8_opt_5 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 7 6 6 k8_req_5 k8_g0_0 k8_g1_0 k8_g2_7 [(13,[22538]),(14,[22536]),(15,[22533]),(18,[22529]),(35,[22035]),(37,[22032]),(38,[21520]),(41,[21006,14370]),(43,[21000]),(44,[20998]),(46,[18963]),(47,[20488,19982,19472,15904]),(49,[19976]),(51,[17936]),(52,[17424]),(53,[18440,17422]),(55,[17416]),(57,[16912]),(59,[16397]),(60,[16902]),(61,[16394,15886]),(62,[16391]),(63,[16390]),(64,[15880,13840,11798]),(65,[12816]),(66,[12304,10259,15366]),(67,[9235]),(68,[10768]),(69,[9232,13318,14849,10765,12808]),(70,[10248,11270,9226]),(71,[9734]),(72,[9222]),(73,[10242]),(78,[8729]),(79,[8725]),(81,[8720]),(85,[8705]),(86,[8208]),(89,[7696]),(90,[7694,5154]),(91,[7693]),(92,[7690,7184]),(93,[7687]),(94,[7686]),(95,[7681]),(96,[6669]),(97,[6160]),(98,[6157]),(101,[5645]),(102,[5136]),(105,[3093,4615]),(106,[3600,4103]),(107,[3088,4609,3597]),(108,[3585,2573,2064]),(109,[3073]),(110,[1552]),(111,[528,1031]),(112,[16])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_5 : checkCertOption 65536 1440 2161 k8_opt_5 = true := by decide +kernel
private theorem k8_cert_5 : ∀ B, 1440 ≤ B → B < 3601 → HasMomentWitness 8 720 k8_req_5 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_5
private def k8_req_6 : Fin 8 → ℕ := ![7,1,15,1,1,48,1,35]
private def k8_opt_6 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 7 6 6 k8_req_6 k8_g0_1 k8_g1_0 k8_g2_11 [(0,[28176]),(1,[26655]),(2,[26651]),(4,[25120]),(5,[27155]),(8,[27144,27653]),(9,[26632]),(10,[26629]),(11,[26118]),(12,[24595,26112]),(13,[24083,25608]),(14,[24080]),(15,[25094]),(16,[24584,25089,22042,23064]),(18,[23056,23558]),(20,[23048]),(21,[23045]),(22,[20000]),(23,[22537]),(24,[19998,22022,21512,21007,19487,22531]),(25,[19994]),(29,[20486,19992]),(31,[19475,19986]),(32,[19470,19980]),(33,[19974]),(34,[17442,18960]),(39,[17439]),(40,[17435]),(41,[18453]),(43,[17430,18445]),(44,[17429]),(45,[17427]),(46,[17422]),(48,[17416,16400,15889,17923,16909,14366]),(49,[16390]),(50,[14362,15877]),(51,[14873,13338,16385,15378,8737,15874]),(53,[14865]),(54,[14864]),(55,[14861,15363]),(56,[14858,13330,8735,13840]),(57,[14855,12816,8733]),(58,[14851,10267]),(59,[14342,14849,10266]),(60,[13318]),(62,[8726,10258,10768,12296,9237]),(63,[7188]),(64,[8718,7186,10249,11270,8208,1055,7697,5146,9229,6679,9738,11777]),(65,[10248,7185,8717,7696,10758,543,4123,6678,8207]),(66,[10246]),(67,[8712,10243,7180,6167,3610,6674]),(68,[7177,8709]),(69,[7174,8706,5653]),(70,[7173,8705]),(71,[7171,6159,6665]),(73,[2583,5135,6659,5645,6153,4625,3094,4114]),(74,[3089,1046,4619,5129,6147,2068]),(75,[1552,4102]),(77,[3075]),(79,[518,1029,2051]),(80,[1])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_6 : checkCertOption 65536 720 2161 k8_opt_6 = true := by decide +kernel
private theorem k8_cert_6 : ∀ B, 720 ≤ B → B < 2881 → HasMomentWitness 8 720 k8_req_6 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_6
private def k8_req_7 : Fin 8 → ℕ := ![7,1,240,1,1,3,1,35]
private def k8_opt_7 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 6 6 6 k8_req_7 k8_g0_2 k8_g1_0 k8_g2_6 [(0,[28680]),(1,[26128,28673,27654]),(2,[27142,26127,28163]),(3,[26630]),(4,[25104,26120]),(5,[24095]),(6,[26113,25603,25097]),(7,[25096]),(8,[25091,24589]),(9,[24090,24582]),(10,[24083]),(11,[23071]),(12,[22048]),(13,[24070]),(14,[23566]),(15,[23057]),(16,[22035]),(17,[21013]),(18,[21520]),(19,[21008,22534]),(20,[19983]),(21,[21000]),(22,[17943]),(23,[20486]),(24,[19974]),(25,[17427,19969,15391,19461]),(26,[18952,17934,19968]),(27,[18440]),(28,[17928]),(29,[17926,16404,17419,16912,14366]),(30,[15886]),(31,[14867]),(32,[15366]),(33,[13843]),(34,[12307]),(35,[12304]),(36,[13318]),(37,[12296,11283,13315,10262,12805,10773]),(38,[11792,12294]),(39,[11782]),(40,[9734]),(41,[9224]),(42,[9222]),(43,[8710,3103]),(44,[5143,7686,3099,3610,8195,7177,6164,5654,6670]),(45,[5134,4624]),(46,[5126,4112,3091]),(47,[2568,1552]),(48,[528,1038]),(49,[2054]),(50,[6])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_7 : checkCertOption 65536 1440 2161 k8_opt_7 = true := by decide +kernel
private theorem k8_cert_7 : ∀ B, 1440 ≤ B → B < 3601 → HasMomentWitness 8 720 k8_req_7 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_7
private def k8_req_8 : Fin 8 → ℕ := ![7,5,3,1,1,48,5,7]
private def k8_opt_8 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 6 6 6 k8_req_8 k8_g0_3 k8_g1_0 k8_g2_12 [(0,[16902]),(1,[16389]),(2,[15376]),(3,[14862,13344,14362]),(4,[14859,15878,11809]),(5,[14856]),(6,[14854]),(7,[13846]),(8,[14344]),(9,[14342]),(10,[13837]),(11,[13325,12820]),(12,[13320]),(13,[11280]),(14,[12294]),(15,[10758,10251,9235,6175]),(16,[9230]),(17,[9224,8720,6682]),(18,[9731,8208,9221]),(19,[7688,7184,6674,6163,5148]),(20,[6158]),(21,[6662]),(22,[4130,5637]),(23,[5635]),(24,[5134]),(25,[5128,3618]),(26,[4128]),(27,[4123,3616]),(28,[4118,2590,4621]),(29,[4115]),(30,[4110]),(31,[4104]),(32,[3088,32,3595]),(33,[3590]),(34,[1549,2054,1043,535]),(35,[1537])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_8 : checkCertOption 65536 1440 1441 k8_opt_8 = true := by decide +kernel
private theorem k8_cert_8 : ∀ B, 1440 ≤ B → B < 2881 → HasMomentWitness 8 720 k8_req_8 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_8
private def k8_req_9 : Fin 8 → ℕ := ![7,1,15,1,1,3,16,35]
private def k8_opt_9 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 7 6 6 k8_req_9 k8_g0_1 k8_g1_0 k8_g2_9 [(1,[26656]),(3,[27654]),(6,[27152]),(7,[27144]),(8,[27141]),(9,[26131]),(11,[26117,25616]),(12,[25610]),(15,[25603,22560]),(16,[25104,24597]),(17,[22046,24589]),(18,[25094]),(19,[22554]),(21,[22042,24577]),(24,[23558,20512,24064]),(25,[23046,22537,22031]),(26,[22534,22028]),(27,[22023]),(28,[22022]),(30,[22019]),(31,[21510,21014]),(35,[20486]),(36,[19984]),(37,[19472]),(38,[19469,16926,18960,17941]),(39,[19466,18448,18957]),(40,[17927,17418,15392,16410]),(42,[16918]),(43,[16914,14367]),(47,[16902,15890]),(48,[16390,15887,16899,15384]),(50,[15875,14358]),(51,[13336,14355,15371,15872,13846,14864]),(52,[12824,14353]),(55,[12814,13832]),(56,[12302,13320]),(57,[12808]),(59,[11784]),(60,[11280]),(61,[9237,10768]),(62,[9232,10253,4126,8213,11265]),(63,[8208]),(64,[7696,2590,9223,8205,8714,9734,10244,34,1568,4634]),(65,[9222,4123,8713,10243,8204,6678,2079]),(67,[7690,8199,9217,8708,6163,5143,5652]),(68,[8705]),(69,[2586,8193,6158]),(70,[4120,7683]),(71,[4119,7681,5135]),(72,[2585]),(73,[4114,5638,3604,5129,6659,7168]),(74,[2580,4108]),(75,[4102,2575]),(76,[4099]),(77,[2567]),(78,[2566]),(79,[2563,3072]),(80,[531,1035]),(81,[526])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_9 : checkCertOption 65536 720 2161 k8_opt_9 = true := by decide +kernel
private theorem k8_cert_9 : ∀ B, 720 ≤ B → B < 2881 → HasMomentWitness 8 720 k8_req_9 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_9
private def k8_req_10 : Fin 8 → ℕ := ![7,9,16,1,9,1,1,63]
private def k8_opt_10 : Option (ℕ × ℕ) :=
  evalPoly8 65536 720 6 6 7 k8_req_10 k8_g0_5 k8_g1_1 k8_g2_0 [(0,[43061]),(1,[42549,38968]),(2,[53292]),(3,[49708]),(4,[54311]),(5,[46124,51242,61953,55331]),(6,[53287,59929]),(7,[49706,59927]),(8,[44076,50728,49194,52263,53284,49705,52774,59926]),(9,[49703,57369,55836,61449,60942]),(10,[56855,59917,59406]),(11,[60425]),(12,[46632,38444,55833,44586,47143,54812,56343,49696,55323]),(13,[55321,58889,59909]),(14,[42026,57358,54809,33851,58377,59908]),(15,[53785]),(16,[50204,41512,53272]),(17,[42535]),(18,[38440,55817]),(19,[50711]),(20,[38439,49689,47132]),(21,[37927]),(22,[49687]),(23,[37415,55305,37925,48665,50197]),(24,[37923,45084,49684]),(25,[42012,49678,51721]),(26,[50185,34855]),(27,[37916,41497]),(28,[46601,38425,35868,39447]),(29,[38423]),(30,[37399,37909,38420,36376]),(31,[41998,35865]),(32,[37906]),(33,[42505,39950,35862,41994,40972,35355]),(34,[39438,41993]),(35,[40969]),(36,[40457,37902]),(37,[37390]),(38,[38409]),(39,[37385]),(40,[36873,37893]),(41,[35849,37891]),(42,[37889])]
set_option maxHeartbeats 4000000 in
private theorem k8_chk_10 : checkCertOption 65536 3600 721 k8_opt_10 = true := by decide +kernel
private theorem k8_cert_10 : ∀ B, 3600 ≤ B → B < 4321 → HasMomentWitness 8 720 k8_req_10 B :=
  checkCertOption_sound (fun _ _ h => evalPoly8_sound h) k8_chk_10
private def k8_preq1_0 : Fin 8 → ℕ := ![63,1,1,9,1,1,144,7]
private def k8_preq2_0 : Fin 8 → ℕ := ![63,80,1,9,1,1,45,7]
private def k8_popt1_0 : Option (ℕ × ℕ) := evalPoly8 65536 720 5 6 6 k8_preq1_0 k8_g0_8 k8_g1_3 k8_g2_4 [(0,[10773]),(1,[16386]),(2,[7191,16385,9234,14857,7701,15365,15876,16896]),(3,[14345,16384]),(4,[15875]),(5,[13833,7189,6166,8209,14854,2074,15874]),(6,[13321,11790,6677,7698]),(7,[6165,12809,11278,5143]),(8,[5141,12297,10254,6163,7185,3607,4118,6674]),(9,[3095,6162]),(10,[10761,3093,9229,13826,2071,4116,5138,4627,5649]),(11,[7694,9737,2069]),(12,[9225]),(13,[8713,7182,10756,8202,9224,3088,533,4111,1556,2067]),(14,[4110,6665]),(15,[6151,8194,9216,4107,5641,6662]),(16,[5129]),(17,[1038,5126]),(18,[3081,4103]),(19,[3080]),(20,[3079]),(21,[6145,2057,3078,6656,12,1546,2568,4612,5635]),(22,[1545]),(23,[1544]),(24,[521,4099,3076,5121,1543]),(25,[3073,1540]),(26,[516,1539,2561,2050]),(27,[1026,515,1537,2048]),(28,[514,1025]),(29,[513,2,1024]),(30,[1,512]),(31,[0])]
private def k8_popt2_0 : Option (ℕ × ℕ) := evalPoly8 65536 720 6 6 6 k8_preq2_0 k8_g0_9 k8_g1_3 k8_g2_2 [(0,[10793,26657]),(1,[17444]),(2,[29727,16932]),(3,[9769,13351,16420]),(4,[15908]),(5,[9257,29726]),(6,[8233,12327]),(7,[11815,7721,13349]),(8,[11814]),(9,[5673,11303]),(10,[29214]),(11,[11811,28190,4649,8232]),(12,[11300,9255]),(13,[10276]),(14,[554,6180,25630,30729]),(15,[16929]),(16,[21534,27669,18976,3106]),(17,[11809,26647,21022,19999]),(18,[27157,19487,20510,27665,23068]),(19,[16928,18975,30212,28687]),(20,[26645,25626,16416,19998,18463,1065]),(21,[17951,29703]),(22,[11297,26133,27154,24602]),(23,[17439,26642]),(24,[24090,10785,13856]),(25,[27662,15391,24089]),(26,[15390,29191]),(27,[8737,12832,25621,14878,24088,29190]),(28,[27150,12320,2084,8225,1575,28169,25109]),(29,[7201,22042,26637,16413,27655,28166]),(30,[11296,5665,21530,23573,27144,29184]),(31,[11295]),(32,[8735,39]),(33,[5663,6686,22537]),(34,[11801,21513,11291,14357,3615]),(35,[11290,18958]),(36,[12813]),(37,[3093,8715]),(38,[7182,11267]),(39,[11266]),(40,[8713,6158,7180]),(41,[7177]),(42,[6153,5134]),(43,[4110]),(44,[3081,2574]),(45,[2569])]
set_option maxHeartbeats 4000000 in
private theorem k8_pchk_0 : checkPairOption 65536 720 1 4 k8_popt1_0 k8_popt2_0 = true := by decide +kernel
private theorem k8_pair_0 (Q m : ℕ) (hQ : 8 ≤ Q) (hq : Q % 120 = 43) (hm : m < 720) :
    sumWithLcm 8 (Q * 720 + m) := by
  have h1 := checkPairOption_sound (fun _ _ h => evalPoly8_sound h) (fun _ _ h => evalPoly8_sound h) k8_pchk_0 m hm
  have hr1 : (Q - 1) % 120 = 42 := by omega
  have hr2 : (Q - 4) % 120 = 39 := by omega
  rcases h1 with hw1 | hw2
  · have hreq : ∀ i : Fin 8, cleanReq 8 ((Q - 1) % 120) i.val = k8_preq1_0 i := by rw [hr1]; decide
    exact sumWithLcm_of_moment_witness (c := 1) (by decide) (by decide) hQ (by decide) (by simpa [hreq] using hw1)
  · have hreq : ∀ i : Fin 8, cleanReq 8 ((Q - 4) % 120) i.val = k8_preq2_0 i := by rw [hr2]; decide
    exact sumWithLcm_of_moment_witness (c := 4) (by decide) (by decide) hQ (by decide) (by simpa [hreq] using hw2)
private def k8_preq1_1 : Fin 8 → ℕ := ![7,45,1,1,9,1,80,63]
private def k8_preq2_1 : Fin 8 → ℕ := ![7,144,1,1,9,1,1,63]
private def k8_popt1_1 : Option (ℕ × ℕ) := evalPoly8 65536 720 7 6 6 k8_preq1_1 k8_g0_6 k8_g1_1 k8_g2_3 [(0,[16440]),(1,[7227]),(2,[10298]),(3,[14392]),(4,[14389]),(5,[59]),(6,[19481]),(7,[18967,22537,8239]),(8,[17448]),(9,[7224,22030]),(10,[5690]),(11,[18460,21006]),(12,[4666,15404]),(13,[7221,20494,21513,16426]),(14,[4154,6712,16935]),(15,[21001,14892,19470]),(16,[3642]),(17,[3130,5689]),(18,[20489,16424,7217]),(19,[6200,2618,13356]),(20,[1594]),(21,[6709]),(22,[58,12332,20484]),(23,[4664,6197,11308,15402,15912,17948,19459,19970]),(24,[17436]),(25,[3640,8748,4151,5684,5174,6194]),(26,[3128]),(27,[13866,5173,18445]),(28,[2104,14888]),(29,[1592,3638,5680]),(30,[4149]),(31,[17431]),(32,[13863]),(33,[12840]),(34,[2101]),(35,[1589,10282,12328,2100]),(36,[1077,9770,7724,3632]),(37,[11815,2608]),(38,[11303,9768,17934]),(39,[10791,9256,1072,17933]),(40,[10279,8744,7212,16409,560,1582,10790,12833]),(41,[8743,16407]),(42,[17928]),(43,[8741,9764,17418,10786]),(44,[8231,17417,15388]),(45,[9250]),(46,[14876,14365]),(47,[15895]),(48,[13340,16905]),(49,[9247]),(50,[15383]),(51,[12316,10270,14872]),(52,[4652]),(53,[14359]),(54,[7207,10268,13847]),(55,[3116]),(56,[12311]),(57,[14353]),(58,[2092,10777]),(59,[1580,10265]),(60,[6695,1068,11287,10264,15878]),(61,[8729,10263,44,11796,11286,14861]),(62,[14350,9239,11284,15368,10262,14859]),(63,[14349]),(64,[6183]),(65,[8216]),(66,[8215,4138,12814,7708,9235,14855,6181,8724,10769,13323]),(67,[5671,14345,2091,14854]),(68,[12302,3626,4137,9745]),(69,[5159,8211,13319,14341,6177,12810,15360]),(70,[3112]),(71,[11784]),(72,[7703,2600,11273]),(73,[3110,12803]),(74,[2599,8206,9737,1064,9226,6685,10248,10759]),(75,[2598]),(76,[40,1575,2086,3619,4129,9224,10757]),(77,[39]),(78,[8201,3105,8709,9732]),(79,[9217,35,546,1057]),(80,[6681,7694,545,8705]),(81,[5660,7693]),(82,[7691,8194]),(83,[7689]),(84,[7182,7687,6675]),(85,[5657,7180]),(86,[6673]),(87,[5655,3100]),(88,[5145,7177]),(89,[6670,4121,4631,1052,5651]),(90,[3609]),(91,[3607,4627,1562,3096,4118]),(92,[2071,537]),(93,[5645]),(94,[6153,24,3091]),(95,[23]),(96,[5641,533,3088]),(97,[3598,5129,5637,18,1041,1552,4108]),(98,[3085]),(99,[1550,5633]),(100,[526,3081]),(101,[1545,2056,2567,3077,4608]),(102,[2050])]
private def k8_popt2_1 : Option (ℕ × ℕ) := evalPoly8 65536 720 3 6 7 k8_preq2_1 k8_g0_7 k8_g1_1 k8_g2_0 [(0,[44046]),(1,[37399]),(2,[41993]),(3,[41992]),(4,[37899]),(5,[36878])]
set_option maxHeartbeats 4000000 in
private theorem k8_pchk_1 : checkPairOption 65536 720 2 5 k8_popt1_1 k8_popt2_1 = true := by decide +kernel
private theorem k8_pair_1 (Q m : ℕ) (hQ : 8 ≤ Q) (hq : Q % 120 = 76) (hm : m < 720) :
    sumWithLcm 8 (Q * 720 + m) := by
  have h1 := checkPairOption_sound (fun _ _ h => evalPoly8_sound h) (fun _ _ h => evalPoly8_sound h) k8_pchk_1 m hm
  have hr1 : (Q - 2) % 120 = 74 := by omega
  have hr2 : (Q - 5) % 120 = 71 := by omega
  rcases h1 with hw1 | hw2
  · have hreq : ∀ i : Fin 8, cleanReq 8 ((Q - 2) % 120) i.val = k8_preq1_1 i := by rw [hr1]; decide
    exact sumWithLcm_of_moment_witness (c := 2) (by decide) (by decide) hQ (by decide) (by simpa [hreq] using hw1)
  · have hreq : ∀ i : Fin 8, cleanReq 8 ((Q - 5) % 120) i.val = k8_preq2_1 i := by rw [hr2]; decide
    exact sumWithLcm_of_moment_witness (c := 5) (by decide) (by decide) hQ (by decide) (by simpa [hreq] using hw2)
private def k8_creqs : List (Fin 8 → ℕ) := [![7,1,3,1,1,3,16,7],![7,1,3,1,16,3,1,7],![7,1,3,1,1,48,1,7],![7,9,1,1,9,1,16,63],![7,9,1,16,9,1,1,63],![7,1,3,1,1,3,1,112],![7,1,15,1,1,48,1,35],![7,1,240,1,1,3,1,35],![7,5,3,1,1,48,5,7],![7,1,15,1,1,3,16,35],![7,9,16,1,9,1,1,63]]
private def k8_bounds : List (ℕ × ℕ) := [(720,3601),(720,3601),(720,3601),(1440,2881),(720,3601),(1440,2161),(720,2161),(1440,2161),(1440,1441),(720,2161),(3600,721)]
private def k8_qtab : List (ℕ × ℕ × Bool) := [(2,7,false),(3,7,false),(4,7,false),(2,5,false),(2,3,false),(3,3,false),(4,3,false),(5,3,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(5,0,true),(1,4,true),(2,4,true),(3,4,true),(4,4,true),(5,4,true),(2,5,true),(3,5,true),(4,5,true),(2,8,false),(3,8,false),(1,2,true),(2,2,true),(3,2,true),(4,2,true),(5,2,true),(2,3,false),(3,3,false),(4,3,false),(5,3,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(5,0,true),(1,4,true),(1,1,true),(2,1,true),(3,1,true),(4,1,true),(5,1,true),(0,99,false),(1,6,false),(2,6,false),(3,6,false),(1,2,true),(2,2,true),(3,2,true),(4,2,true),(5,2,true),(1,10,true),(1,1,false),(2,1,false),(3,1,false),(4,1,false),(5,1,false),(3,9,true),(1,9,false),(2,9,false),(3,9,false),(1,1,true),(2,1,true),(3,1,true),(4,1,true),(5,1,true),(5,10,false),(1,2,false),(2,2,false),(3,2,false),(4,2,false),(5,2,false),(3,6,true),(4,6,true),(5,6,true),(0,99,false),(1,1,false),(2,1,false),(3,1,false),(4,1,false),(5,1,false),(5,4,false),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(5,0,false),(1,3,true),(2,3,true),(3,3,true),(4,3,true),(1,2,false),(2,2,false),(3,2,false),(4,2,false),(5,2,false),(3,8,true),(4,8,true),(2,5,false),(3,5,false),(4,5,false),(1,4,false),(2,4,false),(3,4,false),(4,4,false),(5,4,false),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(5,0,false),(1,3,true),(2,3,true),(3,3,true),(4,3,true),(4,5,true),(2,7,true),(3,7,true),(4,7,true)]
private def k8_qtree : BTree (ℕ × ℕ × Bool) := (mkTree (0, 99, false) 7 k8_qtab).1
private def k8_creqTree : BTree (Fin 8 → ℕ) := (mkTree k8_req_0 4 k8_creqs).1
private def k8_bndTree : BTree (ℕ × ℕ) := (mkTree (0, 0) 4 k8_bounds).1
private def k8_checkQTab : ℕ → Bool
  | 0 => true
  | q' + 1 =>
    let q := q'
    let ok :=
      if (q == 43) || (q == 76) then true
      else
        let (c, ci, fl) := treeGet 7 q k8_qtree
        let creq := treeGet 4 ci k8_creqTree
        let (lo, len) := treeGet 4 ci k8_bndTree
        let r := (q + 120 - c) % 120
        (c < 7) && (ci < 11) &&
        (List.finRange 8).all (fun i => cleanReq 8 r i.val == (if fl then creq (Fin.rev i) else creq i)) &&
        (if fl then
          (lo ≤ 7 * 720 - (c * 720 + 720 - 1)) && (7 * 720 - c * 720 < lo + len)
         else
          (lo ≤ c * 720) && (c * 720 + 720 ≤ lo + len))
    ok && k8_checkQTab q'

private theorem k8_qtab_ok : k8_checkQTab 120 = true := by decide +kernel

private lemma k8_checkQTab_sound :
    ∀ m, k8_checkQTab m = true → ∀ q < m,
      (q = 43 ∨ q = 76) ∨
      let (c, ci, fl) := treeGet 7 q k8_qtree
      let creq := treeGet 4 ci k8_creqTree
      let (lo, len) := treeGet 4 ci k8_bndTree
      let r := (q + 120 - c) % 120
      c < 7 ∧ ci < 11 ∧
      (∀ i : Fin 8, cleanReq 8 r i.val = (if fl then creq (Fin.rev i) else creq i)) ∧
      (if fl then lo ≤ 7 * 720 - (c * 720 + 720 - 1) ∧ 7 * 720 - c * 720 < lo + len
       else lo ≤ c * 720 ∧ c * 720 + 720 ≤ lo + len)
  | 0, _, _, hq => by omega
  | m + 1, h, q, hq => by
    unfold k8_checkQTab at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : q = m
    · subst heq
      have h1 := h.1
      by_cases hpq : q = 43 ∨ q = 76
      · exact Or.inl hpq
      · right
        have hfalse : ((q == 43) || (q == 76)) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          tauto
        rw [hfalse] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rcases hqt : treeGet 7 q k8_qtree with ⟨c, ci, fl⟩
        rw [hqt] at h1
        dsimp only at h1 ⊢
        rcases hbt : treeGet 4 ci k8_bndTree with ⟨lo, len⟩
        rw [hbt] at h1
        dsimp only at h1 ⊢
        cases fl with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1 ⊢
          exact ⟨h1.1.1.1, h1.1.1.2, fun i => h1.1.2 i (List.mem_finRange i), h1.2⟩
        | true =>
          simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1 ⊢
          exact ⟨h1.1.1.1, h1.1.1.2, fun i => h1.1.2 i (List.mem_finRange i), h1.2⟩
    · exact k8_checkQTab_sound m h.2 q (by omega)

private theorem k8_cert_dispatch (ci : ℕ) (hci : ci < 11) :
    let (lo, len) := treeGet 4 ci k8_bndTree
    ∀ B, lo ≤ B → B < lo + len → HasMomentWitness 8 720 (treeGet 4 ci k8_creqTree) B := by
  have hcreq : treeGet 4 ci k8_creqTree = k8_creqs[ci]'(by simp [k8_creqs]; omega) :=
    treeGet_mkTree_eq _ 4 k8_creqs ci (by omega) (by simp [k8_creqs]; omega)
  have hbnd : treeGet 4 ci k8_bndTree = k8_bounds[ci]'(by simp [k8_bounds]; omega) :=
    treeGet_mkTree_eq _ 4 k8_bounds ci (by omega) (by simp [k8_bounds]; omega)
  rw [hcreq, hbnd]
  interval_cases ci
  · exact k8_cert_0
  · exact k8_cert_1
  · exact k8_cert_2
  · exact k8_cert_3
  · exact k8_cert_4
  · exact k8_cert_5
  · exact k8_cert_6
  · exact k8_cert_7
  · exact k8_cert_8
  · exact k8_cert_9
  · exact k8_cert_10

private theorem k8_tail (n : ℕ) (hn : 5760 ≤ n) : sumWithLcm 8 n := by
  let Q := n / 720
  let m := n % 720
  have hQ : 8 ≤ Q := by dsimp [Q]; omega
  have hm : m < 720 := Nat.mod_lt _ (by decide)
  have hsplit : Q * 720 + m = n := by dsimp [Q, m]; omega
  rw [← hsplit]
  rcases k8_checkQTab_sound 120 k8_qtab_ok (Q % 120) (Nat.mod_lt _ (by decide)) with hpq | hsing
  ·
    rcases hpq with hpq0 | hpq1
    · exact k8_pair_0 Q m hQ hpq0 hm
    · exact k8_pair_1 Q m hQ hpq1 hm
  · rcases hq : treeGet 7 (Q % 120) k8_qtree with ⟨c, ci, fl⟩
    rw [hq] at hsing
    dsimp only at hsing
    obtain ⟨hc, hci, hreq, hbnd⟩ := hsing
    have hcert := k8_cert_dispatch ci hci
    rcases hb : treeGet 4 ci k8_bndTree with ⟨lo, len⟩
    rw [hb] at hbnd hcert
    dsimp only at hbnd hcert
    have hrmod : (Q % 120 + 120 - c) % 120 = (Q - c) % 120 := by omega
    rw [hrmod] at hreq
    cases fl with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hreq hbnd
      exact sumWithLcm_of_single_direct (by decide) (by decide) hQ (by omega) hm hreq hbnd.1 hbnd.2 hcert
    | true =>
      simp only [↓reduceIte] at hreq hbnd
      exact sumWithLcm_of_single_mirror (by decide) (by decide) hQ hc hm hreq hbnd.1 hbnd.2 hcert

private theorem lcm_8_above (n : ℕ) (hn : 153 ≤ n) : sumWithLcm 8 n := by
  by_cases hlt : n < 5760
  · exact k8_r1_init n hn hlt
  · exact k8_tail n (by omega)


/- Case k = 9 (N = 226, S = 1680, 16 canonical certs + 0 pair certs) -/

private def k9_ch0 : List ℕ := [1,2,3,4,5,6,7,8,9,10]
private def k9_ch1 : List ℕ := [1,10,20,30,40,48,56,64,72,81,90,96,105,112,120,128,135,144]
private def k9_ch2 : List ℕ := [1,144,288,432,576,720,864,1008,1152,1296,1440,1512,1620,1728]
private def k9_ch3 : List ℕ := [1,1728,3456,5184,6720,8064,9072,10368,12096,13440,15120]
private def k9_ch4 : List ℕ := [1]
private theorem k9_r1_init (n : ℕ) (h1 : 226 ≤ n) (h2 : n < 15120) : sumWithLcm 9 n := by
  have h0 := divSum_zero (F := 362880)
  have h1 := divSum_step h0 k9_ch0 (by decide +kernel) (by decide)
  have h2 := divSum_step h1 k9_ch1 (by decide +kernel) (by decide)
  have h3 := divSum_step h2 k9_ch2 (by decide +kernel) (by decide)
  have h4 := divSum_step h3 k9_ch3 (by decide +kernel) (by decide)
  have h5 := divSum_step h4 k9_ch4 (by decide +kernel) (by decide)
  obtain ⟨xs, hlen, hall, hsum⟩ := h5 (n - 221)
    (by refine le_trans ?_ (show 5 ≤ n - 221 by omega); decide)
    (by refine le_trans (show n - 221 ≤ 17003 by omega) ?_; decide)
  have hres := sumWithLcm_of_r1_lists 9 [128,81,5,7] xs (by simp [hlen])
    (by decide) (fun x hx => (hall x hx).1) (fun x hx => (hall x hx).2) (by decide)
  have heq : ([128,81,5,7] : List ℕ).sum + xs.sum = n := by
    rw [hsum]; change 221 + (n - 221) = n; omega
  rwa [heq] at hres

private def k9_g0_0 : List (ℕ × List ℕ) := [(86,[18439,18446,18453,18467,18474,18488,18495,18502,147463]),(93,[18446,18453,18460,18474,18488,18495,18502,147463,147470]),(100,[18439,18453,18460,18467,18488,18495,18502,18516,147463,147470,147477]),(106,[73735,73742,73756,73763,73770,73784,73791]),(107,[18446,18460,18467,18474,18488,18495,18502,18516,147463,147470,147477,147484]),(114,[18453,18467,18474,18495,18502,18516,147463,147470,147477,147484,147491]),(121,[18439,18460,18474,18488,18502,18516,18537,147463,147470,147477,147484,147491,147498]),(128,[18439,18446,18467,18488,18495,18516,18537,18544,147470,147477,147484,147491,147498]),(135,[18446,18453,18474,18488,18495,18502,18516,18537,18544,147463,147477,147484,147491,147498,147512]),(142,[18439,18453,18460,18495,18502,18537,18544,18558,147463,147470,147484,147491,147498,147512,147519]),(149,[18446,18460,18467,18488,18502,18516,18537,18544,18558,147463,147470,147477,147491,147498,147512,147519,147526]),(156,[18439,18453,18467,18474,18495,18516,18537,18544,18558,18572,147477,147484,147498,147512,147519,147526]),(158,[36878,36892,36899,36920,36934,36948,36969,36976,36990,294919]),(163,[18446,18460,18474,18502,18516,18544,18558,18572,147463,147477,147484,147491,147512,147519,147526,147540]),(165,[36871,36885,36899,36906,36927,36948,36969,36976,36990,37004,294919,294926]),(169,[73735,73749,73756,73791,73798,73833,73840,73854]),(170,[18453,18467,18488,18537,18558,18572,147484,147491,147498,147512,147519,147526,147540]),(172,[36878,36892,36906,36934,36948,36976,36990,37004,294919,294926,294933]),(177,[18460,18474,18488,18495,18516,18537,18544,18558,18572,147477,147491,147498,147519,147526,147540]),(184,[18439,18467,18495,18502,18537,18544,18572,18600,147463,147484,147512,147526,147540,147561]),(186,[36892,36906,36920,36927,36948,36969,36976,36990,37004,294919,294926,294933,294940,294947]),(191,[18446,18474,18488,18502,18544,18558,18572,18600,147463,147491,147512,147519,147540,147561,147568]),(192,[92167,92181,92195,92202,92223,92244,92265,92272,92286,92300]),(193,[36871,36899,36927,36934,36969,36976,37004,37032,294919,294926,294933,294940,294947,294954]),(198,[18453,18495,18516,18537,18558,18600,147470,147477,147512,147519,147526,147540,147561,147568]),(205,[18460,18488,18502,18516,18544,18558,18572,18600,147463,147477,147484,147519,147526,147561,147568,147582]),(214,[36892,36920,36934,36948,36976,36990,37004,37032,294919,294926,294940,294947,294954,294968,294975]),(219,[18474,18502,18516,18537,18558,18572,18600,147463,147477,147491,147519,147540,147561,147568,147582,147596]),(226,[18439,18537,18544,18642,147470,147484,147498,147526,147568,147582,147596]),(228,[36906,36934,36948,36969,36990,37004,37032,294926,294933,294940,294954,294968,294975,294982]),(233,[18446,18488,18516,18544,18572,18600,18642,147477,147491,147512,147561,147582,147596]),(240,[18439,18453,18495,18537,18558,18600,18642,147484,147512,147519,147561,147568,147582,147596]),(242,[36878,36920,36948,36976,37004,37032,37074,294926,294940,294947,294954,294968,294975,294982,294996]),(247,[18446,18460,18502,18544,18558,18600,18642,147463,147491,147519,147526,147561,147568,147596,147624]),(249,[36871,36885,36927,36969,36990,37032,37074,294933,294947,294954,294975,294982,294996]),(256,[36878,36892,36934,36976,36990,37032,37074,294919,294940,294954,294968,294982,294996,295017]),(268,[18439,18467,18684,147484,147512,147526,147540,147568,147596,147624]),(270,[36892,36906,36948,36976,36990,37004,37032,37074,294926,294933,294954,294968,294975,294982,294996,295017,295024]),(275,[18446,18474,18488,18558,18572,18642,18684,147491,147519,147596,147624]),(284,[36878,36906,36920,36990,37004,37074,37116,294926,294940,294947,294968,294982,294996,295017,295024,295038]),(291,[36885,36927,36969,37032,37074,37116,294919,294933,294947,294954,294975,294996,295017,295024,295038,295052]),(296,[18439,18467,18495,18684,18712,147470,147512,147540,147568,147596,147624,147666]),(298,[36892,36920,36934,36976,37004,37032,37074,37116,294926,294940,294954,294982,294996,295024,295038,295052]),(303,[18446,18474,18502,18516,18558,18600,18642,18684,18712,147463,147477,147519,147561,147624,147666]),(312,[36878,36906,36934,36948,36990,37032,37074,37116,37144,294954,294968,294975,294996,295017,295024,295038,295052]),(326,[36892,36920,36948,37004,37032,37116,37144,294926,294954,294968,294982,295024,295038,295052,295080]),(345,[18453,18488,18516,18544,18558,18600,18642,18684,18712,18747,147477,147519,147561,147624,147666,147708]),(354,[36885,36920,36948,36976,36990,37032,37074,37116,37144,37179,294954,294982,294996,295017,295038,295052,295080]),(358,[73735,73770,73798,73840,73938,73980,74008,74043,589831,589838,589852,589859,589866,589880,589887]),(368,[36878,36899,36934,36990,37004,37074,37144,37179,37200,294926,294968,295024,295052,295080,295122]),(372,[73749,73784,73812,73840,73854,73896,73938,73980,74008,74043,589838,589845,589852,589866,589880,589887,589894]),(386,[73742,73763,73798,73854,73868,73938,74008,74043,74064,589838,589852,589859,589866,589880,589887,589894,589908]),(387,[18474,18495,18558,18600,18642,18684,18747,18768,147491,147519,147561,147708,147736]),(396,[36906,36927,36990,37032,37074,37116,37179,37200,294940,294954,295024,295038,295052,295080,295122]),(410,[36920,36976,37004,37032,37116,37144,37200,294926,294954,294968,295038,295052,295122,295164]),(414,[73770,73791,73854,73896,73938,73980,74043,74064,589838,589845,589866,589880,589887,589894,589908,589929,589936]),(428,[73784,73840,73868,73896,73980,74008,74064,589838,589852,589859,589880,589894,589908,589929,589936,589950]),(435,[73791,73812,74043,74064,589831,589845,589859,589866,589887,589908,589929,589936,589950,589964]),(438,[36948,36969,37004,37032,37074,37116,37144,37179,37200,294926,294954,294982,295038,295080,295122,295164,295192]),(456,[73812,73833,73868,73896,73938,73980,74008,74043,74064,589852,589866,589880,589887,589908,589929,589936,589950,589964]),(480,[36878,36906,36990,37074,37116,37200,37284,294933,294968,295024,295038,295122,295164,295192,295227]),(486,[92181,92265,92286,92475,92496,92580,737294,737301,737322,737336,737343,737350,737364,737385,737392]),(492,[18467,18495,18600,18747,18852,147540,147561,147596,147624,147666,147708,147736,147771,147792]),(494,[36892,36920,37004,37116,37200,37284,294926,294947,294982,295038,295052,295122,295192,295227,295248]),(500,[92167,92195,92300,92475,92580,737294,737308,737315,737336,737350,737364,737385,737392,737406]),(507,[92174,92202,92286,92370,92412,92496,92580,737287,737301,737315,737322,737343,737364,737385,737392,737406,737420]),(522,[36920,36948,37032,37116,37144,37200,37284,294954,294975,295038,295122,295164,295227,295248]),(528,[92195,92223,92328,92475,92580,737308,737322,737336,737343,737364,737385,737392,737406,737420]),(534,[18453,18537,18642,18747,18852,18936,147470,147498,147582,147666,147708,147792,147876]),(540,[73784,73812,73896,73980,74008,74064,74148,589852,589866,589908,589936,589950,589964,589992,590034]),(561,[73749,73833,73938,74043,74148,74232,589845,589887,589929,589992,590034,590076]),(570,[92181,92265,92370,92475,92580,92664,737322,737350,737364,737385,737406,737420,737448]),(576,[18439,18495,18684,18747,18936,18992,147512,147540,147624,147708,147736,147792,147876]),(597,[18460,18516,18572,18600,18684,18768,18852,18936,18992,147477,147561,147771,147876,147960]),(612,[92167,92223,92412,92475,92664,92720,737308,737322,737364,737392,737406,737420,737448,737490]),(624,[73756,73812,73868,73896,73980,74064,74148,74232,74288,589845,589908,589936,589950,589992,590034,590076,590104,590139]),(633,[92188,92244,92300,92328,92412,92496,92580,92664,92720,737301,737343,737385,737448,737490,737532]),(660,[18453,18747,18768,19062,147484,147540,147596,147624,147708,147792,147876,148016]),(690,[36906,36976,37032,37116,37200,37284,37368,37424,37494,294954,295038,295122,295248,295332,295416]),(696,[92181,92475,92496,92790,737301,737336,737364,737392,737406,737448,737490,737532,737560,737595]),(704,[36878,36920,36990,37424,37494,294968,295024,295052,295192,295248,295332,295416]),(708,[73770,73840,73896,73980,74064,74148,74232,74288,74358,589908,589929,589964,589992,590034,590076,590104,590139,590160]),(710,[92195,92265,92720,92790,737294,737315,737350,737406,737420,737490,737560,737595,737616]),(717,[92202,92272,92328,92412,92496,92580,92664,92720,92790,737301,737322,737385,737532,737595,737616]),(718,[36892,36934,37004,37116,37144,37284,37424,37494,294926,294982,295038,295416,295472]),(732,[36906,36948,37074,37368,37494,294940,294996,295052,295080,295248,295332,295416,295472]),(736,[73756,73798,73868,73980,74008,74148,74288,74358,589852,589936,589992,590104,590160,590244]),(745,[92188,92230,92300,92412,92440,92580,92720,92790,737350,737385,737560,737595]),(762,[184362,184432,184488,184572,184656,184740,184824,184880,184950,1474567,1474574,1474581,1474588,1474595]),(780,[92223,92265,92475,92580,92790,737364,737385,737420,737448,737490,737532,737560,737595,737616]),(788,[37004,37074,37424,37494,294926,294996,295052,295332,295416,295472,295542]),(790,[184348,184390,184460,184572,184600,184740,184880,184950,1474567,1474574,1474588,1474595,1474602,1474616,1474623]),(792,[73812,73854,73980,74064,74148,74232,74358,589880,589908,589992,590076,590104,590160,590244]),(801,[92244,92286,92412,92496,92580,92664,92790,737301,737385,737406,737595,737616,737700]),(818,[184376,184488,184600,184824,184880,1474574,1474588,1474595,1474602,1474616,1474623,1474630,1474644]),(846,[184404,184446,184572,184656,184740,184824,184950,1474574,1474581,1474602,1474616,1474623,1474630,1474644,1474665,1474672]),(860,[184460,184530,184880,184950,1474574,1474588,1474595,1474616,1474630,1474644,1474665,1474672,1474686]),(876,[73896,73938,74008,74064,74148,74232,74288,74358,589852,589908,589964,589992,590076,590160,590244,590328,590384]),(885,[92328,92370,92440,92496,92580,92664,92720,92790,737301,737385,737490,737595,737700,737784]),(888,[184446,184488,184950,1474588,1474602,1474616,1474623,1474644,1474665,1474672,1474686,1474700]),(900,[36906,37074,37116,37494,37704,294996,295038,295164,295248,295332,295416,295542]),(920,[92195,92475,92720,93000,737336,737392,737420,737560,737616,737700,737784]),(927,[92202,92370,92412,92790,93000,737287,737343,737532,737595,737784,737840]),(928,[36878,36934,37144,37494,37704,295024,295192,295248,295416,295472]),(930,[184488,184530,184600,184656,184740,184824,184880,184950,1474602,1474630,1474644,1474665,1474686,1474700,1474728]),(932,[73784,74064,74288,74568,589838,589908,589964,590244,590328,590384,590454]),(948,[92167,92223,93000,737308,737364,737420,737448,737532,737616,737700,737784,737840]),(960,[73756,73812,73980,74148,74232,74568,589866,589936,589992,590076,590244,590328,590384,590454]),(972,[184362,184530,184572,184950,185160,1474588,1474602,1474644,1474672,1474686,1474700,1474728,1474770]),(984,[36934,36990,37200,37494,37704,295080,295122,295192,295248,295332,295416,295472,295542]),(986,[184376,184656,184880,185160,1474574,1474602,1474616,1474686,1474700,1474770,1474812]),(988,[73784,73840,74008,74232,74568,589852,589894,589964,590076,590104,590244,590384,590454]),(1000,[184334,184390,184600,184950,185160,1474588,1474616,1474630,1474672,1474700,1474728,1474770,1474812]),(1014,[184348,184404,184572,184740,184824,185160,1474574,1474602,1474630,1474644,1474686,1474728,1474770,1474812,1474840]),(1016,[73812,73868,74148,74288,74568,589992,590104,590328,590384]),(1025,[92244,92300,92580,92720,93000,737315,737385,737840,737910]),(1026,[36976,37032,37200,37368,37424,37704,294954,295122,295542,295752]),(1042,[184376,184432,184600,184824,185160,1474567,1474602,1474630,1474672,1474770,1474812,1474840,1474875]),(1044,[73840,73896,74064,74232,74288,74568,589908,589950,590076,590244,590328,590454]),(1056,[184390,184446,184656,184950,185160,1474581,1474616,1474644,1474672,1474686,1474728,1474770,1474812,1474840,1474875]),(1060,[92167,93168,737308,737350,737420,737532,737560,737700,737840,737910]),(1068,[36906,37074,37284,37494,37704,37872,294940,294996,295164,295332,295416,295752]),(1070,[184404,184460,184740,184880,185160,1474574,1474595,1474630,1474686,1474700,1474770,1474840,1474875,1474896]),(1082,[36920,37032,37368,37424,37704,37872,294954]),(1095,[92202,92370,92580,92790,93000,93168,737343,737385,737595,737700,737910]),(1098,[184432,184488,184656,184824,184880,185160,1474602,1474623,1474686,1474728,1474770,1474812,1474875,1474896]),(1100,[73784,73896,74232,74288,74568,74736,589964,590076,590384]),(1110,[36948,37116,37284,37704,37872,294982,295038,295248,295542,295752]),(1112,[184334,184446,185328,1474616,1474672,1474700,1474728,1474812,1474840,1474896]),(1116,[92223,93168,737364,737406,737532,737616,737700,737784,737910]),(1124,[37074,294996,295052,295332,295472,295752]),(1128,[73812,73980,74148,74568,74736,589992,590034,590104,590244,590384,590454]),(1136,[18439,147512,147624,147960,148016,148296,148464]),(1140,[184362,184530,184740,184950,185160,185328,1474644,1474665,1474700,1474728,1474770,1474812,1474840,1474875,1474896]),(1143,[18446,18558,18936,19062,19440,147519,148464]),(1152,[36878,36990,37368,37494,37872,295024,295080,295248,295416,295472,295752]),(1154,[184376,184488,184824,184880,185160,185328,1474574,1474770,1474980]),(1156,[73840,74008,74288,74568,74736,589852,590244,590664]),(1164,[18467,18747,19272,147540,147708,147876,148296,148464]),(1166,[36892,37004,37116,37872,294926,295038,295920]),(1170,[73742,73854,74232,74358,74736,589866,590034,590076,590454,590664]),(1182,[184404,184572,184740,185160,185328,1474574,1474602,1474686,1474770,1474812,1474896,1474980]),(1184,[73756,73868,73980,74736,589880,590160,590384,590664]),(1185,[18488,18600,18712,18768,18936,19272,19440,147561,148464]),(1194,[36920,37032,37144,37200,37368,37704,37872,294954,295122,295332,295542,295752,295920]),(1200,[92195,92475,93000,737448,737560,737616,737700,737784,737840,737910]),(1208,[36934,37424,37494,294968,295080,295416,295472,295752,295920]),(1210,[184432,184600,184880,185160,185328,1474602,1474630,1474770,1474840,1474980]),(1212,[73784,73896,74008,74064,74232,74568,74736,589852,589908,590076,590244,590664]),(1221,[92216,92328,92440,92496,92664,93000,93168,737301,738120]),(1224,[184334,184446,184824,184950,185328,1474616,1474644,1474728,1474812,1474840,1474896,1474980]),(1235,[92230,92720,92790,737315,737595,737840,738120]),(1245,[184355,184635,185160,1474581,1474665,1474770,1474875,1474980,1475064]),(1264,[36990,295024,295192,295472,295752,295920]),(1266,[184376,184488,184600,184656,184824,185160,185328,1474602,1474686,1474770,1474896,1474980,1475064]),(1268,[73840,74064,74288,74736,589908,589964,590244,590384,590664]),(1278,[37004,37116,37284,37494,37704,37872,294926,295038,295416,295542,295920]),(1280,[184390,184880,184950,1474616,1474672,1474700,1474840,1474896,1474980,1475064]),(1290,[18453,19692,147666,148464]),(1296,[73868,73980,74148,74358,74568,74736,589936,589992,590384,590664]),(1297,[18460,18600,18712,19272,19440,19692,147561]),(1304,[18467,19692,147568,147792,148016,148464]),(1305,[92300,92412,92580,92790,93000,93168,737385,737595,737910,738120]),(1306,[36892,37032,37144,37704,37872,38124,294954]),(1308,[184530,185328,1474588,1474644,1474700,1474728,1474812,1474896,1474980,1475064,1475120]),(1320,[36906,37494,38124,294968,295080,295192,295248,295416,295752]),(1322,[184432,184656,184880,185328,1474602,1475120]),(1324,[73756,73896,74008,74568,74736,74988,589852,589964,590832]),(1332,[18495,18747,19440,19692,147596,147708,147876,148086,148296,148464]),(1333,[92188,92328,92440,93000,93168,93420]),(1334,[36920,37284,38124,294982,295472,295542]),(1336,[184446,1474616,1474672,1474728,1474840,1474896,1475064,1475120]),(1338,[73770,74358,74988,589866,590034,590244,590454,590664,590832]),(1340,[92195,93420,737364,737420,737700,737840,738120]),(1350,[184460,184572,184740,184950,185160,185328,1474630,1474686,1474770,1474875,1474980,1475064,1475120]),(1352,[73784,74148,74988,589880,589992,590328,590384,590664,590832]),(1353,[18516,18768,18936,19272,19440,19692,147477,148716]),(1360,[18439,147484,147624,147736,148296,148464,148716]),(1362,[36948,37200,37368,37704,37872,38124,295122]),(1364,[184334,185580,1474574,1474644,1474700,1474980,1475064,1475120,1475190]),(1368,[92223,92475,93168,93420,737392,737448,737616,737784,737840,738120]),(1374,[18453,18537,19692,147498,148086,148716]),(1375,[92230,92370,93420,737287,738288]),(1376,[36878,295024,295248,295472,295920]),(1378,[184348,184488,184600,185160,185328,185580,1474588,1474770,1475190]),(1380,[73812,74064,74232,74568,74736,74988,589908,590076,590244,590664,590832]),(1385,[184355,185580,1474595,1474665,1475120,1475190]),(1389,[92244,92496,92664,93000,93168,93420,737301,738288]),(1392,[184362,184950,185580,1474602,1474672,1474728,1474812,1474896,1474980,1475064,1475120,1475190]),(1395,[18474,18558,19692,147519,147771,148464,148716]),(1404,[36906,36990,38124,295052,295164,295332,295542,295752]),(1406,[184376,184740,185580,1474574,1474616,1474686,1475120,1475190]),(1408,[73756,73840,73980,74988,589936,590104,590384,590664,590832]),(1409,[18488,18572,18712,18936,18992,19272,19692]),(1410,[92181,92265,93420,737322,737490,737700,738120,738288]),(1413,[184383,184635,185328,185580,1474581,1474623,1475190]),(1418,[36920,37004,37144,37368,37424,37704,38124,294926,296172]),(1420,[184390,184530,185580,1474588,1474630,1474700,1474812,1474840,1474980,1475120,1475190]),(1422,[73770,73854,74988,589838,589950,590328,590454,590832]),(1424,[92195,737336,737448,737784,737840,738120,738288]),(1432,[36934,294940,295080,295192,295752,295920,296172]),(1434,[184404,184656,184824,185160,185328,185580,1474602,1474644,1474770,1475064,1475190]),(1436,[73784,73868,74008,74232,74288,74568,74988,589852,589964,590076,590832]),(1437,[18516,18600,18852,19440,19692,147477,147561,148716]),(1444,[18747,147484,147568,147708,148716]),(1445,[92216,92300,92440,92664,92720,93000,93420]),(1446,[36948,37032,37284,37872,38124,294954,295542,296172]),(1455,[184341,184425,185580,1474623,1474665,1474875,1474980,1475190]),(1464,[73812,73896,74148,74736,74988,589880,589992,590104,590160,590664,590832]),(1468,[368668,368808,368920,369480,369648,369900,2949127,2949134,2949141])]
private def k9_g0_1 : List (ℕ × List ℕ) := [(108,[92167,92181,92188,92195,92202,92216]),(115,[92167,92174,92188,92195,92202,92216,92223]),(122,[92167,92174,92181,92195,92202,92216,92223,92230]),(129,[92174,92181,92188,92202,92216,92223,92230]),(136,[92167,92181,92188,92195,92216,92223,92230,92244]),(139,[184327,184334,184341,184348,184355,184362]),(143,[92174,92188,92195,92202,92216,92223,92230,92244]),(150,[92181,92195,92202,92223,92230,92244]),(153,[184327,184341,184348,184355,184362,184376]),(157,[92167,92188,92202,92216,92230,92244,92265]),(160,[184327,184334,184348,184355,184362,184376,184383]),(164,[92167,92174,92195,92216,92223,92244,92265,92272]),(167,[184327,184334,184341,184355,184362,184376,184383,184390]),(171,[92174,92181,92202,92216,92223,92230,92244,92265,92272]),(174,[184334,184341,184348,184362,184376,184383,184390]),(178,[92167,92181,92188,92223,92230,92265,92272,92286]),(181,[184327,184341,184348,184355,184376,184383,184390,184404]),(185,[92174,92188,92195,92216,92230,92244,92265,92272,92286]),(188,[184334,184348,184355,184362,184376,184383,184390,184404]),(192,[92167,92181,92195,92202,92223,92244,92265,92272,92286,92300]),(213,[92188,92202,92216,92223,92244,92265,92272,92286,92300]),(216,[184334,184341,184362,184376,184383,184390,184404,184425,184432]),(220,[92167,92195,92223,92230,92265,92272,92300,92328]),(230,[184334,184348,184355,184376,184390,184404,184425,184432,184446]),(237,[184327,184341,184355,184362,184383,184404,184425,184432,184446,184460]),(258,[184348,184362,184376,184383,184404,184425,184432,184446,184460]),(306,[368654,368661,368682,368696,368703,368710,368724,368745,368752]),(320,[368654,368668,368675,368696,368710,368724,368745,368752,368766]),(327,[368647,368661,368675,368682,368703,368724,368745,368752,368766,368780]),(342,[184348,184362,184404,184432,184446,184460,184488,184530]),(381,[92181,92216,92244,92272,92286,92328,92370,92412,92440,92475,737287,737294]),(395,[92174,92195,92230,92286,92300,92370,92440,92475,92496,737287,737294,737301,737308]),(402,[92181,92202,92265,92412,92475,92496,737287,737294,737301,737308,737315]),(409,[92188,92244,92272,92300,92412,92440,92496,737287,737294,737301,737308,737315,737322]),(423,[92202,92223,92286,92328,92370,92412,92475,92496,737287,737301,737308,737315,737322,737336]),(430,[92230,92265,92440,92475,737287,737294,737308,737315,737322,737336,737343]),(437,[92216,92272,92300,92328,92412,92440,92496,737287,737294,737301,737315,737322,737336,737343,737350]),(444,[92223,92244,92475,92496,737294,737301,737308,737322,737336,737343,737350]),(451,[92230,92286,92440,92496,737287,737301,737308,737315,737336,737343,737350,737364]),(465,[92244,92265,92300,92328,92370,92412,92440,92475,92496,737301,737315,737322,737343,737350,737364]),(479,[92174,92370,92580,737287,737294,737315,737336,737343,737364,737385,737392]),(486,[92181,92265,92286,92475,92496,92580,737294,737301,737322,737336,737343,737350,737364,737385,737392]),(493,[92188,92272,92328,92440,92496,92580,737287,737301,737308,737343,737350,737385,737392,737406]),(500,[92167,92195,92300,92475,92580,737294,737308,737315,737336,737350,737364,737385,737392,737406]),(507,[92174,92202,92286,92370,92412,92496,92580,737287,737301,737315,737322,737343,737364,737385,737392,737406,737420]),(521,[92188,92216,92300,92412,92496,92580,737301,737315,737336,737385,737406,737420]),(528,[92195,92223,92328,92475,92580,737308,737322,737336,737343,737364,737385,737392,737406,737420]),(535,[92202,92230,92370,92440,92580,737287,737315,737343,737350,737385,737392,737420,737448]),(549,[92216,92244,92328,92412,92440,92496,92580,737301,737343,737364,737385,737406,737448]),(556,[92167,92223,92664,737308,737336,737350,737364,737392,737406,737420,737448]),(570,[92181,92265,92370,92475,92580,92664,737322,737350,737364,737385,737406,737420,737448]),(612,[92167,92223,92412,92475,92664,92720,737308,737322,737364,737392,737406,737420,737448,737490]),(633,[92188,92244,92300,92328,92412,92496,92580,92664,92720,737301,737343,737385,737448,737490,737532]),(640,[92195,92440,92475,92720,737308,737336,737350,737392,737420,737448,737490,737532]),(710,[92195,92265,92720,92790,737294,737315,737350,737406,737420,737490,737560,737595,737616]),(717,[92202,92272,92328,92412,92496,92580,92664,92720,92790,737301,737322,737385,737532,737595,737616]),(745,[92188,92230,92300,92412,92440,92580,92720,92790,737350,737385,737560,737595]),(762,[184362,184432,184488,184572,184656,184740,184824,184880,184950,1474567,1474574,1474581,1474588,1474595]),(780,[92223,92265,92475,92580,92790,737364,737385,737420,737448,737490,737532,737560,737595,737616]),(790,[184348,184390,184460,184572,184600,184740,184880,184950,1474567,1474574,1474588,1474595,1474602,1474616,1474623]),(796,[368696,368752,368808,368920,368976,369144,369200]),(801,[92244,92286,92412,92496,92580,92664,92790,737301,737385,737406,737595,737616,737700]),(804,[184362,184404,184530,184824,184950,1474574,1474581,1474588,1474602,1474616,1474623,1474630]),(818,[184376,184488,184600,184824,184880,1474574,1474588,1474595,1474602,1474616,1474623,1474630,1474644]),(825,[184383,184425,184635,184740,184950,1474581,1474595,1474602,1474623,1474630,1474644]),(846,[184404,184446,184572,184656,184740,184824,184950,1474574,1474581,1474602,1474616,1474623,1474630,1474644,1474665,1474672]),(852,[368682,368752,368808,368892,368976,369060,369144,369200,369270]),(860,[184460,184530,184880,184950,1474574,1474588,1474595,1474616,1474630,1474644,1474665,1474672,1474686]),(874,[184432,184600,184656,184824,184880,1474574,1474588,1474602,1474630,1474644,1474672,1474686,1474700]),(885,[92328,92370,92440,92496,92580,92664,92720,92790,737301,737385,737490,737595,737700,737784]),(888,[184446,184488,184950,1474588,1474602,1474616,1474623,1474644,1474665,1474672,1474686,1474700]),(902,[184460,184572,184880,1474574,1474602,1474616,1474630,1474672,1474686,1474700,1474728]),(920,[92195,92475,92720,93000,737336,737392,737420,737560,737616,737700,737784]),(927,[92202,92370,92412,92790,93000,737287,737343,737532,737595,737784,737840]),(930,[184488,184530,184600,184656,184740,184824,184880,184950,1474602,1474630,1474644,1474665,1474686,1474700,1474728]),(944,[184334,184950,185160,1474574,1474616,1474644,1474672,1474700,1474728,1474770]),(948,[92167,92223,93000,737308,737364,737420,737448,737532,737616,737700,737784,737840]),(958,[184348,184740,185160,1474574,1474588,1474630,1474672,1474686,1474728,1474770]),(972,[184362,184530,184572,184950,185160,1474588,1474602,1474644,1474672,1474686,1474700,1474728,1474770]),(990,[92265,92475,92790,93000,737350,737406,737595,737700,737784,737840]),(993,[184327,184383,185160,1474581,1474623,1474665,1474728,1474770,1474812]),(1000,[184334,184390,184600,184950,185160,1474588,1474616,1474630,1474672,1474700,1474728,1474770,1474812]),(1011,[92230,92286,92496,92790,93000,737301,737595,737616,737910]),(1014,[184348,184404,184572,184740,184824,185160,1474574,1474602,1474630,1474644,1474686,1474728,1474770,1474812,1474840]),(1032,[92475,737322,737392,737448,737532,737616,737700,737784,737840,737910]),(1035,[184425,184635,184950,185160,1474595,1474623,1474665,1474770,1474812,1474840]),(1042,[184376,184432,184600,184824,185160,1474567,1474602,1474630,1474672,1474770,1474812,1474840,1474875]),(1053,[92272,92328,92496,92664,92720,93000,737301,737343,737910]),(1056,[184390,184446,184656,184950,185160,1474581,1474616,1474644,1474672,1474686,1474728,1474770,1474812,1474840,1474875]),(1060,[92167,93168,737308,737350,737420,737532,737560,737700,737840,737910]),(1070,[184404,184460,184740,184880,185160,1474574,1474595,1474630,1474686,1474700,1474770,1474840,1474875,1474896]),(1095,[92202,92370,92580,92790,93000,93168,737343,737385,737595,737700,737910]),(1098,[184432,184488,184656,184824,184880,185160,1474602,1474623,1474686,1474728,1474770,1474812,1474875,1474896]),(1112,[184334,184446,185328,1474616,1474672,1474700,1474728,1474812,1474840,1474896]),(1116,[92223,93168,737364,737406,737532,737616,737700,737784,737910]),(1126,[184348,184460,185328,1474630,1474686,1474840,1474896]),(1140,[184362,184530,184740,184950,185160,185328,1474644,1474665,1474700,1474728,1474770,1474812,1474840,1474875,1474896]),(1154,[184376,184488,184824,184880,185160,185328,1474574,1474770,1474980]),(1161,[184383,185328,1474581,1474665,1474686,1474875,1474896,1474980]),(1168,[184390,184950,185328,1474588,1474672,1474728,1474840,1474896,1474980]),(1179,[92174,92286,92664,92790,93168,737595,737784]),(1182,[184404,184572,184740,185160,185328,1474574,1474602,1474686,1474770,1474812,1474896,1474980]),(1200,[92195,92475,93000,737448,737560,737616,737700,737784,737840,737910]),(1203,[184425,185328,1474595,1474623,1474728,1474875,1474980]),(1210,[184432,184600,184880,185160,185328,1474602,1474630,1474770,1474840,1474980]),(1221,[92216,92328,92440,92496,92664,93000,93168,737301,738120]),(1224,[184334,184446,184824,184950,185328,1474616,1474644,1474728,1474812,1474840,1474896,1474980]),(1235,[92230,92720,92790,737315,737595,737840,738120]),(1238,[184348,184460,184572,185328,1474574,1474630,1475064]),(1245,[184355,184635,185160,1474581,1474665,1474770,1474875,1474980,1475064]),(1252,[184362,1474588,1474644,1474672,1474812,1474840,1474980,1475064]),(1266,[184376,184488,184600,184656,184824,185160,185328,1474602,1474686,1474770,1474896,1474980,1475064]),(1270,[92265,737294,737350,737560,737910,738120]),(1280,[184390,184880,184950,1474616,1474672,1474700,1474840,1474896,1474980,1475064]),(1305,[92300,92412,92580,92790,93000,93168,737385,737595,737910,738120]),(1308,[184530,185328,1474588,1474644,1474700,1474728,1474812,1474896,1474980,1475064,1475120]),(1312,[92167,93420,737336,737392,737560,737784,738120]),(1322,[184432,184656,184880,185328,1474602,1475120]),(1326,[92181,93420,737350,737406,737616,738120]),(1333,[92188,92328,92440,93000,93168,93420]),(1336,[184446,1474616,1474672,1474728,1474840,1474896,1475064,1475120]),(1340,[92195,93420,737364,737420,737700,737840,738120]),(1350,[184460,184572,184740,184950,185160,185328,1474630,1474686,1474770,1474875,1474980,1475064,1475120]),(1356,[368696,368808,368920,368976,369144,369480,369648]),(1357,[184327,185580,1474567,1475190]),(1364,[184334,185580,1474574,1474644,1474700,1474980,1475064,1475120,1475190]),(1368,[92223,92475,93168,93420,737392,737448,737616,737784,737840,738120]),(1375,[92230,92370,93420,737287,738288]),(1378,[184348,184488,184600,185160,185328,185580,1474588,1474770,1475190]),(1385,[184355,185580,1474595,1474665,1475120,1475190]),(1389,[92244,92496,92664,93000,93168,93420,737301,738288]),(1392,[184362,184950,185580,1474602,1474672,1474728,1474812,1474896,1474980,1475064,1475120,1475190]),(1396,[92167,737308,737420,738288]),(1406,[184376,184740,185580,1474574,1474616,1474686,1475120,1475190]),(1410,[92181,92265,93420,737322,737490,737700,738120,738288]),(1413,[184383,184635,185328,185580,1474581,1474623,1475190]),(1417,[92188,92272,92412,93420]),(1420,[184390,184530,185580,1474588,1474630,1474700,1474812,1474840,1474980,1475120,1475190]),(1424,[92195,737336,737448,737784,737840,738120,738288]),(1431,[92202,92286,93420,737343,738288]),(1434,[184404,184656,184824,185160,185328,185580,1474602,1474644,1474770,1475064,1475190]),(1440,[368780,368892,369060,369270,369480,369648]),(1445,[92216,92300,92440,92664,92720,93000,93420]),(1452,[92223,737364,737532,737700,738120,738288]),(1455,[184341,184425,185580,1474623,1474665,1474875,1474980,1475190]),(1461,[368661,369900,2949127,2949134]),(1462,[184348,184432,184572,185580,1474630,1474672,1475190]),(1468,[368668,368808,368920,369480,369648,369900,2949127,2949134,2949141]),(1473,[92244,92328,92580,93168,93420,737385,738288]),(1476,[184362,184446,185580,1474644,1474686,1474812,1474896,1474980,1475064,1475190]),(1482,[368682,369270,369900,2949127,2949134,2949141,2949148,2949155]),(1490,[184376,184460,184600,184824,184880,185160,185580,1474700,1474770,1475120,1475190]),(1496,[368696,369060,369900,2949134,2949141,2949148,2949155,2949162]),(1503,[368703,368955,369648,369900,2949127,2949141,2949148,2949155,2949162,2949176]),(1510,[368710,368850,369900,2949127,2949134,2949148,2949155,2949162,2949176,2949183]),(1524,[368724,368976,369144,369480,369648,369900,2949134,2949141,2949148,2949162,2949176,2949183,2949190])]
private def k9_g0_2 : List (ℕ × List ℕ) := [(884,[18467,18747,18992,19272,147596,148016]),(965,[184355,184635,184880,185160,1474595,1474665,1474700,1474770]),(984,[36934,37494,37704,295122,295192,295332,295472,295542]),(988,[74008,74568,589894,589964,590104,590244,590384,590454]),(990,[92265,92475,92790,93000,737350,737595,737700,737840]),(1016,[73868,74148,74288,74568,590104,590384]),(1017,[18992,19272,147561,147771,148086,148296]),(1019,[36969,294947,295227,295472,295752]),(1025,[92300,92580,92720,93000,737315,737385,737840,737910]),(1035,[184425,184635,184950,185160,1474595,1474665,1474770,1474840]),(1042,[184600,185160,1474630,1474770,1474840,1474875]),(1052,[18467,147596,147876,148016,148296]),(1054,[37004,294982,295192,295542,295752]),(1056,[184390,184950,185160,1474770,1474840,1474875]),(1068,[37074,37284,37494,37704,295332,295752]),(1070,[184460,184740,184880,185160,1474595,1474630,1474700,1474770,1474840,1474875]),(1086,[73938,74148,74358,74568,590454]),(1095,[92370,92580,92790,93000,737385,737595,737700,737910]),(1110,[37284,37704,294982,295542,295752]),(1122,[18537,147666,147876,148086,148296]),(1124,[37074,295052,295332,295472,295752]),(1128,[74148,74568,590034,590104,590244,590384,590454]),(1140,[184530,184740,184950,185160,1474665,1474700,1474770,1474840,1474875]),(1156,[74008,74288,74568,590244,590664]),(1164,[18467,18747,19272,147876,148296]),(1168,[184390,184950,1474840,1474980]),(1191,[73763,74043,74568,590664]),(1194,[37144,37704,295122,295332,295542,295752]),(1200,[92195,92475,93000,737560,737700,737840,737910]),(1208,[36934,37424,37494,295472,295752]),(1210,[184600,184880,185160,1474630,1474770,1474840,1474980]),(1212,[74008,74568,590244,590664]),(1227,[18642,147491,147771,148296]),(1235,[92230,92720,92790,737315,737595,737840,738120]),(1245,[184355,184635,185160,1474665,1474770,1474875,1474980]),(1270,[92265,737350,737560,737910,738120]),(1278,[37004,37284,37494,37704,295542]),(1280,[184390,184880,184950,1474700,1474840,1474980]),(1296,[73868,74148,74358,74568,590384,590664]),(1297,[18712,19272,19692,147561]),(1299,[38124,294947,295227,295752]),(1304,[18467,19692,148016]),(1305,[92300,92580,92790,93000,737385,737595,737910,738120]),(1315,[184425,1474595,1474840,1474875,1475120]),(1324,[74008,74568,74988,589964]),(1331,[73763,74988,589859]),(1332,[18747,19692,147596,147876,148086,148296]),(1334,[37284,38124,294982,295472,295542]),(1338,[74358,74988,590034,590244,590454,590664]),(1339,[18502,18642,19692,148716]),(1340,[92195,93420,737420,737700,737840,738120]),(1348,[36934,37074,38124]),(1350,[184460,184740,184950,185160,1474630,1474770,1474875,1474980,1475120]),(1366,[73798,73938,74988,589894,590454]),(1368,[92475,93420,737840,738120]),(1374,[18537,19692,148086,148716]),(1375,[92230,92370,93420]),(1378,[184600,185160,185580,1474770,1475190]),(1385,[184355,185580,1474595,1474665,1475120,1475190]),(1388,[18467,147876,148716]),(1402,[147526,147666,148716]),(1404,[38124,295052,295332,295542,295752]),(1409,[18572,18712,18992,19272,19692]),(1410,[92265,93420,737490,737700,738120]),(1415,[73763]),(1418,[37004,37144,37424,37704,38124,296172]),(1420,[184390,184530,185580,1474630,1474700,1474840,1474980,1475120,1475190]),(1423,[18502]),(1424,[92195,737840,738120]),(1432,[36934,295192,295752,296172]),(1436,[73868,74008,74288,74568,74988,589964]),(1437,[18852,19692,147561,148716]),(1445,[92300,92440,92720,93000,93420]),(1450,[73798]),(1451,[147491]),(1455,[184425,185580,1474665,1474875,1474980,1475190]),(1469,[184355]),(1472,[147596,147736,148016,148296,148716])]
private def k9_g0_3 : List (ℕ × List ℕ) := [(93,[4159,18495,32831]),(94,[6207,20543,49215]),(100,[4159,18495,32831,61503]),(106,[2111,16447,30783,73791]),(107,[4159,18495,32831,61503]),(108,[6207,20543,49215]),(120,[2111,30783,73791]),(123,[8255,36927,65599]),(129,[6207,20543,49215,92223]),(134,[2111,2174,16447,30783,73791]),(135,[4159,4222,18495,32831,61503]),(137,[8255,8318,36927,65599,122943]),(138,[10303,10366,24639,81983]),(141,[2174,16447,16510,30783,73791]),(142,[4222,18495,18558,32831,147519]),(149,[4159,4222,18558,32831,32894,61503,147519]),(150,[6207,6270,20606,49215,92223,163903]),(151,[8255,8318,36927,36990,65599,122943]),(156,[4222,18495,18558,32894,61503,147519]),(157,[6270,20543,20606,49215,49278,163903]),(163,[4222,18558,32831,32894,61503,61566,147519]),(165,[8318,36927,36990,65599,65662,122943]),(171,[6207,6270,20606,49215,49278,92223,163903]),(178,[6207,20543,20606,49278,92223,92286,163903]),(183,[2174,16447,30783,30846,73791,73854]),(192,[6207,6270,20606,49215,49278,92223,92286]),(193,[8255,8318,36927,65662,122943,123006]),(195,[12351,12414,41023,98367,98430,184383]),(198,[4222,18495,18558,32894,61503,61566,147519]),(204,[2111,16510,30783,30846,73791,73854,245823]),(213,[6270,20543,49215,49278,92223,92286,163903,163966]),(228,[36990,65662,122943,123006,294975]),(237,[12351,12414,98367,98430,184383,184446,327743]),(267,[2174,2300,16636,30846,73791,73854,245823,245886]),(271,[10366,10492,24828,81983,82046,196671,368703]),(276,[6207,6396,20606,20732,49278,92223,92286,163966]),(279,[12351,12540,41212,98367,98430,184383,184446,327743]),(291,[8255,8444,36927,37116,65788,122943,123006,294975,295038]),(309,[2300,30846,30972,73791,73980,245823,245886]),(312,[8444,36990,37116,65788,123006,294975,295038]),(318,[6207,6396,20732,49278,49404,92223,92412,163966]),(327,[10492,10555,24639,24828,81983,82172,196671,196734,368703,368766]),(338,[4222,4348,4411,18747,33020,33083,61692,147582,147708,491583]),(345,[4159,4411,18558,18684,18747,33083,61503,61692,147519,147708,491583]),(386,[2363,16447,16510,16636,16699,31035,73854,74043,245886,246012,589887]),(394,[4348,18747,32831,32894,33020,33083,61692,147708,147771,491646]),(408,[4222,18495,18747,33020,61503,61566,61692,61755,147582,147708,147771,491583,491646]),(410,[8318,37116,65599,65662,65788,65851,123006,123195,295038,295164]),(477,[2300,30846,30972,73854,74043,246012,246075,589887,589950]),(507,[6396,49215,49467,92286,92412,164155,737343,737406]),(576,[4222,4600,18495,18684,18747,18936,33272,61566,61944,147708,491646,491772,491835]),(582,[16510,16888,30783,30972,31035,31224,73854,74232,245886,246012,589950,590076]),(591,[6396,6648,49215,49404,49467,49656,92286,92664,163903,164344,737343,737406]),(597,[4411,18684,18936,61503,61692,61755,61944,147771,147960,491772,491835]),(666,[2678,17014,31035,31350,73854,74043,74232,245886,246264,589887,589950,590076,590139]),(675,[6396,6648,6774,21110,49467,49782,92286,92475,92664,164155,737343,737532]),(696,[6207,6774,20606,21110,49404,49656,49782,92475,92790,164344,737406,737532,737595]),(738,[6207,6459,6774,20984,49656,49782,92223,92790,164470,737343,737406,737532,737595]),(759,[6270,6396,6648,6774,49215,49467,49782,92664,92790,737343,737595]),(765,[4411,18558,18684,18936,19062,61503,61755,62070,147519,148086,491835,492024]),(771,[2678,16699,30846,30972,31224,31350,73791,74043,74358,246075,246390,589887,590139]),(774,[8822,36990,37116,37368,37494,66166,123384,123510,295038,295227,295416,983166,983292]),(804,[12414,12918,41464,98430,98556,98808,98934,184824,184950,328184,328310,1474623]),(816,[8444,36990,37494,66040,123006,123132,123384,123510,295164,295416,295542,983166,983292,983355]),(843,[6648,6774,49467,49656,92286,92790,164155,737343,737595]),(846,[12792,12918,98430,98934,184446,184572,184824,184950,327806,328310,1474623]),(852,[25080,25206,82172,196734,196860,197112,197238,368892,369144,369270]),(855,[2678,31224,31350,74043,74232,245823,246075,246390,589887,590076,590139,590328]),(858,[8822,37368,37494,123006,123510,295416,295542,983103,983166,983292,983355]),(870,[33398,61944,62070,147582,148086,491646,491835,492024]),(888,[12540,12918,98808,98934,184446,184950,328184,1474623,1474686]),(900,[37116,37494,123384,123510,295038,295164,295416,295542,983292,983355]),(912,[4726,18495,61692,62070,147960,148086,491772,492024,492150]),(915,[10870,24639,82235,196923,197112,368703,368955,369270]),(918,[17014,30783,73980,74358,245886,246390,590139,590328]),(927,[6396,6648,49215,92412,92790,737343,737532,737595,737784]),(930,[12540,12792,41590,98556,98934,184824,184950,328310,1474686]),(933,[18684,18936,61503,491583,492150]),(939,[30972,31224,73791,246075,246264,590139,590454]),(942,[37116,37368,66166,123132,123510,295038,295542,983166,983292]),(948,[6459,6774,49404,49656,92223,737532,737784]),(954,[4600,18747,19062,61692,61944,147708,148086,492024,492150]),(960,[2111,16888,31035,31350,73980,74232,246264,246390,590076,590328,590454]),(963,[8255,37179,37494,122943,295227,295416,983103,983355]),(972,[12414,12918,41464,98556,98808,184572,184950,327932,1474686]),(975,[18558,19062,32831,61755,62070,147519,491583,491835,492150]),(984,[36990,37494,66040,123132,123384,295416,295542,983292]),(990,[6459,49278,49782,92475,92790,164470,737406,737595,737784]),(1023,[2174,3056,17392,31224,74043,245823,589887,590139,590454]),(1080,[4726,5104,18495,19440,33272,33776,62070,62448,147960,492024,492150]),(1095,[6396,7152,49215,50160,92790,93168,164848,737343,737595,737910]),(1110,[37116,37872,66166,66544,123510,123888,295038,295542,983166,983355,983544]),(1116,[7152,49404,50160,92223,93168,164848,737406,737532,737784,737910]),(1140,[12414,12792,12918,13296,41968,98556,99312,184950,185328,1474812,1474875]),(1152,[8444,9200,36990,37368,37494,37872,66544,123132,123888,295416,983292,983544,983670]),(1158,[6459,20732,21488,49278,49656,49782,50160,93168,164470,164848,737406,737910]),(1164,[18747,33020,33776,61566,61944,62070,62448,147708,148464,491772,492024]),(1166,[37116,37872,65662,66040,66166,66544,295038,295920,983166,983670]),(1170,[31035,73854,74232,74358,74736,246390,246768,590076,590454]),(1182,[12792,13296,98430,98808,98934,99312,184572,185328,327806,328688,1474686,1474812])]
private def k9_g0_4 : List (ℕ × List ℕ) := [(382,[36976,37200,295024]),(396,[37200,295024]),(408,[18768,147568]),(414,[74064,589936]),(428,[73840,74064,589936]),(429,[18768,147792]),(435,[74064,589936]),(436,[18544,147568,147792]),(466,[36976,37200,295024]),(471,[18768,147792]),(484,[73840,74064,589936]),(493,[92272,92496,737392]),(507,[92496,737392]),(606,[37200,37424,295248]),(624,[74064,74288,589936]),(652,[73840,74064,74288,589936,590160]),(708,[73840,74064,74288,590160]),(717,[92272,92496,92720,737616]),(816,[295024,295248,295472]),(820,[73840,74064,74288,589936]),(852,[368752,368976,369200]),(876,[74064,74288,590160,590384]),(960,[589936,590160,590384]),(984,[37200,295248,295472]),(1044,[73840,74064,74288,590160])]
private def k9_g0_5 : List (ℕ × List ℕ) := [(95,[36871,36906]),(107,[18460,18495]),(114,[18467,18502,147463]),(116,[36892,36927]),(121,[18439,18474,147470]),(123,[36899,36934]),(128,[18446,18516,147477]),(130,[36871,36906]),(135,[18453,18488,147484]),(149,[18467,18502,18537,147463,147498]),(156,[18439,18474,18544,147470]),(158,[36899,36934,36969]),(163,[18446,18516,147477,147512]),(165,[36871,36906,36976]),(170,[18453,18488,18558,147484,147519]),(177,[18460,18495,147491,147526]),(184,[18467,18502,18537,18572,147463,147498]),(191,[18474,18544,147470,147540]),(193,[36899,36934,36969,37004,294926]),(205,[18488,18558,147484,147519]),(211,[73763,73798,73833,73868]),(212,[18495,18600,147491,147526,147561]),(219,[18502,18537,18572,147463,147498,147568]),(221,[36927,37032,294919,294954]),(233,[18446,18516,147477,147512,147582]),(240,[18453,18558,147484,147519]),(247,[18460,18600,147491,147526,147561,147596]),(249,[36885,36990,294947,294982]),(254,[18467,18537,18572,18642,147498,147568]),(263,[36899,36969,37004,37074,294926,294996]),(275,[18488,18558,147519,147624]),(281,[73763,73833,73868,73938]),(284,[36920,36990,294947,294982,295017]),(291,[36927,37032,294919,294954,295024]),(296,[18439,18684,147470,147540]),(298,[36934,37004,37074,294926,294996]),(303,[18446,18516,147477,147582]),(305,[36871,37116,294933,294968,295038]),(317,[18460,18600,147491,147561,147596,147666]),(324,[18467,18537,18642,18712,147498,147568]),(326,[36892,37032,294954,295024]),(333,[36899,36969,37074,37144,294996]),(340,[36871,36906,36976,37116,294968,295038]),(345,[18453,18488,18558,147519,147624]),(354,[36885,36920,36990,294982,295017,295052]),(359,[18467,18502,18572,18642,18712,18747,147463,147708]),(368,[36899,36934,37004,37074,37144,37179,294926,294996]),(386,[73763,73798,73868,73938,74008,74043,589852,589887]),(387,[18495,18600,147491,147561,147666,147736]),(389,[36920,37200,294947,295017,295052,295122]),(394,[18502,18537,18712,18747,147463,147498,147568,147708]),(395,[92195,92230,92300,92370,92440,92475]),(422,[147491,147526,147596,147666,147736,147771]),(429,[18537,18572,18642,18712,18747,147498,147708]),(438,[36969,37004,37074,37144,37179,294926,294996]),(440,[184355,184390,184460,184530,184600,184635]),(456,[73833,73868,73938,74008,74043,589852,589887]),(459,[36885,36990,37200,294947,295017,295122,295192]),(464,[18467,18572,18747,18852,147568,147708]),(465,[92265,92300,92370,92440,92475,737315,737350]),(486,[92181,92286,92496,737301,737336]),(491,[73763,73868,74043,74148,589887,589992]),(492,[18495,18600,147561,147596,147666,147736,147771]),(494,[36920,37200,294947,294982,295052,295122,295192,295227]),(498,[73770,73980,589894,589929,589964]),(500,[92195,92300,92475,92580,737315,737350,737385]),(507,[92202,92412,737287,737322,737392]),(526,[73798,73938,74008,74148,589852,589992]),(534,[18537,18642,18747,18852,147498,147708]),(535,[92230,92370,92440,92580,737315,737350,737385,737420]),(543,[36969,37074,37179,37284,294996]),(561,[73833,73938,74043,74148,589887,589992]),(570,[92265,92370,92475,92580,737350,737385,737420]),(603,[73735,73980,589859,589929,590034,590104]),(639,[18502,18642,18747,18852,18992,147463,147708]),(675,[92230,92370,92475,92580,92720,737315,737385,737490,737560]),(708,[73770,73840,73980,589929,589964,590034,590104,590139]),(710,[92195,92265,92720,92790,737315,737350,737420,737490,737560,737595]),(718,[36934,37004,37144,37284,37424,37494,294926,295416]),(736,[73798,73868,74008,74148,74288,74358,589852,589992]),(744,[18537,18747,18852,19062,147498,147568,147708]),(745,[92230,92300,92440,92580,92720,92790,737350,737385,737560,737595]),(774,[36990,37200,294982,295122,295227,295332,295472]),(780,[92265,92475,92580,92790,737385,737420,737490,737560,737595]),(788,[37004,37074,37424,37494,294926,294996,295416]),(815,[92300,92370,92720,92790,737315,737420,737595,737700]),(858,[37074,37144,37284,37424,37494,294996,295416]),(860,[184460,184530,184880,184950,1474595,1474630,1474665]),(876,[73938,74008,74148,74288,74358,589852,589992]),(885,[92370,92440,92580,92720,92790,737385,737490,737595,737700]),(912,[18495,147666,147736,147876,148016,148086]),(920,[92195,92475,92720,93000,737420,737560,737700]),(930,[184530,184600,184740,184880,184950,1474630,1474665,1474700]),(955,[92230,92440,92790,93000,737315,737560,737595,737840]),(965,[184355,184635,184880,185160,1474595,1474665,1474700,1474770]),(984,[36990,37200,295122,295192,295332,295472,295542]),(988,[73840,589894,589964,590104,590244,590384,590454]),(990,[92265,92475,92790,93000,737350,737595,737700,737840]),(1017,[18600,147561,147771,148086,148296]),(1025,[92300,92580,92720,93000,737315,737385,737840,737910]),(1035,[184425,184635,184950,185160,1474595,1474665,1474770,1474840]),(1056,[184446,184656,1474581,1474616,1474686]),(1068,[37074,37284,37494,37704,294996,295416]),(1070,[184460,184740,184880,185160,1474595,1474630,1474700,1474770,1474840,1474875]),(1089,[295017,295227,295542,295752]),(1095,[92370,92580,92790,93000,737385,737595,737700,737910]),(1122,[19440,147666,147876,148086,148296]),(1128,[73980,590034,590104,590244,590384,590454]),(1140,[184530,184740,184950,185160,1474665,1474700,1474770,1474840,1474875]),(1163,[73735,589859,590139,590384,590664]),(1164,[18467,18747,19272,147708]),(1170,[73742,74232,589866,590076]),(1184,[73756,74736,589880,590160]),(1191,[73763,74043,74568,589887]),(1194,[36920,37200,295122,295332,295542,295752]),(1198,[73770,589894,590104,590454,590664]),(1199,[18502,18992,19062,147463]),(1200,[92195,92475,93000,737560,737700,737840,737910]),(1210,[184600,184880,185160,1474630,1474770,1474840,1474980]),(1230,[368850,369060,369270,369480]),(1235,[92230,92720,92790,737315,737595,737840,738120]),(1245,[184355,184635,185160,1474665,1474770,1474875,1474980]),(1264,[36990,295192,295472,295752]),(1266,[184376,184656,1474686,1474896]),(1268,[73840,589964,590244,590384,590664]),(1270,[92265,737350,737560,737910,738120]),(1278,[37004,37284,37494,37704,294926,295416]),(1280,[184390,184880,184950,1474700,1474840,1474980]),(1292,[36878,294940,295920]),(1294,[184404,1474574,1475064]),(1296,[73868,74148,74358,74568,589992]),(1297,[18460,18600,19440,147561]),(1305,[92300,92580,92790,93000,737385,737595,737910,738120]),(1306,[36892,37032,37872,294954]),(1315,[184425,1474595,1474840,1474875,1475120]),(1320,[36906,294968,295248]),(1326,[92181,737406,737616]),(1331,[73763,74988,590832]),(1332,[18495,19440,147596,147876,148086,148296]),(1334,[36920,294982,295472,295542]),(1338,[73770,590034,590244,590454,590664]),(1339,[18502,18642,19692,147463]),(1340,[92195,93420,737420,737700,737840,738120]),(1348,[36934,37074,38124,294996]),(1350,[184460,184740,184950,185160,1474630,1474770,1474875,1474980,1475120]),(1362,[36948,37368,295920]),(1366,[73798,73938,74988,590832]),(1368,[92223,93168,737448]),(1374,[18537,19692,147498]),(1378,[184348,184488,185328,1474588]),(1385,[184355,185580,1474595,1474665,1475120,1475190]),(1390,[36976,37116,295038]),(1401,[73833,74988,590832]),(1404,[36990,295052,295332,295542,295752]),(1408,[73840,73980,590104,590384,590664]),(1409,[18572,18712,18992,19272,19692]),(1410,[92265,93420,737490,737700,738120]),(1418,[37004,37144,37424,37704,38124,294926]),(1420,[184390,184530,185580,1474630,1474700,1474840,1474980,1475120,1475190]),(1422,[73854,589838,590328]),(1432,[294940,295080,295920]),(1434,[184404,184824,1474644,1475064]),(1436,[73868,74008,74288,74568,74988,589852,590832]),(1437,[18600,19440,147561,148716]),(1445,[92300,92440,92720,93000,93420])]
private def k9_g0_6 : List (ℕ × List ℕ) := [(386,[589852,589887]),(414,[589845,589880]),(428,[589859,589894,589929]),(435,[589831,589866,589936]),(463,[589859,589894,589929,589964]),(498,[589894,589929,589964]),(533,[589859,589929,589964,590034]),(603,[589859,589929,590034,590104]),(638,[589859,589894,589964,590034,590104,590139])]
private def k9_g1_0 : List (ℕ × List ℕ) := [(19,[18433,18434,18436,18438,18440,18441]),(21,[18434,18435,18436,18438,18440,18441,36865,36866]),(23,[18434,18436,18438,18440,18441,18444,36865,36866,36867,36868]),(25,[18433,18436,18438,18440,18444,36865,36866,36867,36868,36870]),(26,[18433,18434,18440,18441,18444,18448,36866,36867,36868,36870]),(28,[18433,18435,18436,18441,18448,18450,36865,36866,36868,36870,36872,36873]),(30,[18433,18435,18438,18441,18444,18448,18450,36866,36867,36868,36870,36872,36873]),(31,[18434,18436,18438,18444,18448,18450,36865,36867,36868,36872,36873,36876]),(33,[18436,18438,18440,18441,18444,18448,18450,36867,36870,36873,36876]),(35,[18434,18438,18440,18448,18450,18456,36865,36866,36872,36873,36876,36880]),(39,[18438,18444,18450,18456,36865,36867,36873,36876,36880,36882,73729,73730]),(40,[18433,18448,36866,36868,36870,36876,36880,36882,73729,73730,73731]),(41,[18434,18440,18444,18448,18456,36867,36872,36882,73729,73730,73731,73732]),(42,[18435,18441,18450,18456,18464,36868,36872,36873,36876,36880,36882,73729,73730,73731,73732]),(43,[18436,18448,18450,18456,18464,36865,36873,36880,36888,73729,73730,73731,73732,73734]),(45,[18438,18444,18448,18450,18456,18464,36867,36873,36876,36882,36888,73729,73731,73732,73734,73736]),(46,[18433,18464,18468,36868,36872,36876,36880,36888,73729,73730,73732,73734,73736,73737]),(47,[18434,18440,18450,18464,18468,36873,36888,73729,73730,73731,73734,73736,73737,92161]),(48,[18435,18441,18456,18468,36876,36888,73730,73731,73732,73734,73736,73737,92161,92162]),(49,[18436,18448,18456,18464,18468,36865,36880,73729,73731,73732,73736,73737,73740,92161,92162,92163]),(50,[18433,18464,18468,36866,36872,36876,36880,36888,73730,73732,73734,73736,73737,73740,92161,92162,92163,92164]),(51,[18434,18438,18444,18450,18456,18464,18468,36867,36873,36888,36896,73731,73734,73737,73740,92161,92162,92163,92164]),(52,[18435,36868,36880,36882,36888,36896,73729,73732,73734,73736,73740,92161,92162,92163,92164,92166]),(53,[18436,18440,18456,18464,18468,36896,73729,73730,73736,73737,73740,73744,92162,92163,92164,92166]),(54,[18441,18468,36870,36876,36880,36888,36896,73730,73731,73734,73736,73737,73740,73744,92161,92163,92164,92166,92168]),(55,[18433,18438,18448,18468,36865,36896,36900,73729,73731,73732,73737,73744,73746,92161,92162,92164,92166,92168,92169]),(56,[18434,18464,36866,36872,36882,36896,36900,73730,73732,73736,73740,73744,73746,92161,92162,92163,92166,92168,92169]),(57,[18435,18440,18444,18450,18456,18464,18468,36867,36873,36888,36900,73729,73731,73734,73737,73740,73744,73746,92162,92163,92164,92166,92168,92169]),(58,[18433,18436,18441,18480,36868,36880,36888,36896,36900,73730,73732,73734,73740,73744,73746,92161,92163,92164,92168,92169,92172]),(59,[18434,18464,18480,36865,36896,36900,73731,73736,73746,92162,92164,92166,92168,92169,92172]),(60,[18435,18438,18468,18480,36866,36870,36876,36888,36896,36900,73732,73734,73736,73737,73740,73744,73746,92163,92166,92169,92172]),(61,[18436,18444,18448,18464,18468,18480,36867,73729,73737,73744,73752,92161,92164,92168,92172]),(62,[18440,18480,36868,36872,36888,36896,36900,73730,73734,73736,73744,73746,73752,92161,92162,92168,92169,92172,92176]),(63,[18438,18441,18450,18456,18468,18480,36873,36900,73731,73737,73740,73746,73752,92162,92163,92168,92169,92172,92176]),(64,[36865,36870,36880,36900,73732,73736,73740,73744,73746,73752,92161,92163,92164,92169,92176,92178]),(65,[18440,18448,18464,18468,18480,36866,36896,73737,73752,92162,92164,92168,92172,92176,92178]),(66,[18441,18444,18480,36867,36872,36876,36882,36888,36896,36900,73734,73740,73746,73752,92161,92163,92169,92172,92176,92178]),(67,[18450,18480,36865,36868,36873,36912,73729,73744,92162,92164,92166,92172,92176,92178]),(68,[36866,36896,36912,73730,73736,73744,73752,92163,92168,92178]),(69,[18444,18456,18468,18480,36867,36900,36912,73731,73737,73746,73752,73760,92164,92168,92169,92172,92176,92178]),(70,[18433,18448,36868,36876,36880,36896,36900,36912,73732,73744,73746,73752,73760,92161,92169,92176,92184]),(71,[18434,18464,36872,36912,73760,92162,92166,92168,92176,92178,92184]),(72,[18435,18450,18480,36870,36873,36882,36888,36900,36912,73734,73744,73746,73752,73760,92163,92169,92172,92178,92184]),(73,[18436,18448,18456,18480,73729,73760,73764,92164,92168,92172,92176,92184]),(74,[18496,36872,36880,36896,36900,36912,73730,73736,73746,73760,73764,92169,92184,147457]),(75,[18438,18450,18468,18480,18496,36873,36876,36912,73731,73737,73752,73764,92172,92184,147457,147458]),(76,[18496,36882,36912,73732,73744,73752,73760,73764,92161,92176,147457,147458,147459]),(77,[18440,18464,18480,18496,73729,73760,73764,92162,92168,92172,92176,92184,147457,147458,147459,147460]),(78,[18441,18456,18496,36876,36888,36900,36912,73730,73734,73746,73752,73760,73764,92163,92169,92184,92192,147457,147458,147459,147460]),(79,[18496,36865,36880,73731,92164,92176,92178,92184,92192,147457,147458,147459,147460,147462]),(80,[36866,36896,73732,73736,73752,73760,73764,92192,147458,147459,147460,147462]),(81,[18444,18456,18464,18468,18480,18496,36867,36912,73737,73764,92166,92172,92176,92184,92192,147457,147459,147460,147462,147464]),(82,[18433,18496,18504,36868,36880,36888,36912,73729,73734,73744,73764,92161,92192,92196,147457,147458,147460,147462,147464,147465]),(83,[18434,18496,18504,36928,73730,73760,92162,92168,92178,92192,92196,147457,147458,147459,147462,147464,147465]),(84,[18435,18504,36870,36882,36900,36912,36928,73731,73736,73752,73760,73764,92163,92169,92184,92196,147458,147459,147460,147462,147464,147465]),(85,[18436,18448,18468,18496,18504,36928,73729,73732,73737,73776,92164,92176,92184,92192,92196,147457,147459,147460,147464,147465,147468]),(86,[18464,18504,36872,36896,36912,36928,73730,73760,73776,92161,92192,92196,147458,147460,147462,147464,147465,147468]),(87,[18438,18450,18480,18504,36873,36888,36928,73731,73734,73764,73776,92162,92166,92172,92184,92192,92196,147459,147462,147465,147468]),(88,[18496,36928,73732,73740,73744,73760,73764,73776,92163,147457,147460,147462,147464,147468]),(89,[18440,18464,18496,18504,73736,73776,92164,92168,92184,92192,92196,147457,147458,147464,147465,147468,147472]),(90,[18433,18441,18468,18504,36876,36888,36896,36900,36912,36928,73734,73737,73752,73764,73776,92169,92196,147458,147459,147462,147464,147465,147468,147472]),(91,[18434,18496,18504,36865,36928,36936,92161,92166,92176,92196,147457,147459,147460,147465,147472,147474]),(92,[18435,36866,36928,36936,73736,73744,73760,73776,92162,92192,147458,147460,147464,147468,147472,147474,184321]),(93,[18436,18444,18456,18468,18480,18496,18504,36867,36936,73737,73740,73776,92163,92168,92172,92184,92192,92196,147457,147459,147462,147465,147468,147472,147474,184321,184322]),(94,[36868,36880,36900,36928,36936,73746,73776,92161,92164,92169,92208,147458,147460,147462,147468,147472,147474,184321,184322,184323]),(95,[18438,36896,36936,92162,92192,92208,147459,147464,147474,184321,184322,184323,184324]),(96,[18504,36870,36882,36912,36936,73752,73776,92163,92196,92208,147460,147462,147464,147465,147468,147472,147474,184321,184322,184323,184324]),(97,[18440,18448,18480,18496,18504,36928,73729,73744,92164,92172,92176,92192,92196,92208,147457,147465,147472,147480,184321,184322,184323,184324,184326]),(98,[18441,36872,36896,36928,36936,73730,73760,92168,92208,147458,147462,147464,147472,147474,147480,184322,184323,184324,184326]),(99,[18450,18504,36865,36873,36900,36936,73731,73776,92166,92169,92184,92196,92208,147459,147465,147468,147474,147480,184321,184323,184324,184326,184328]),(100,[18433,36866,36928,36936,73732,73744,73752,73776,147460,147464,147468,147472,147474,147480,184321,184322,184324,184326,184328,184329]),(101,[18434,18444,18464,18504,36867,73792,92168,92176,92192,92196,92208,147465,147480,184321,184322,184323,184326,184328,184329]),(102,[18435,18480,36868,36876,36888,36900,36912,36928,36936,73734,73746,73776,73792,92169,92172,92208,147462,147468,147474,147480,184322,184323,184324,184326,184328,184329]),(104,[36870,73736,73760,73776,73792,147458,147464,147468,147472,147480,184322,184324,184326,184328,184329,184332]),(105,[18438,18448,18456,18468,18480,18504,36936,73737,73752,73792,92172,92184,92196,92208,147459,147465,147474,147480,147488,184323,184326,184329,184332]),(107,[18440,18450,18528,36873,92162,92192,147488,184321,184322,184328,184329,184332,184336]),(108,[18441,18528,36882,36936,73740,73752,73760,73776,73792,92163,92208,147462,147468,147472,147474,147480,147488,184322,184323,184326,184328,184329,184332,184336]),(109,[18496,18528,36865,73729,73792,73800,92164,92176,92208,147457,147488,147492,184321,184323,184324,184329,184336,184338]),(110,[18528,36866,36876,36896,36936,73730,73792,73800,92224,147458,147464,147474,147488,147492,184322,184324,184328,184332,184336,184338]),(111,[18444,18504,18528,36867,36912,73731,73800,92166,92178,92196,92208,92224,147459,147465,147480,147492,184321,184323,184326,184329,184332,184336,184338]),(112,[36868,36928,73732,73744,73764,73792,73800,92224,147460,147472,147480,147488,147492,184322,184324,184326,184332,184336,184338]),(113,[18456,18464,18496,18528,73760,73800,92168,92192,92208,92224,147457,147488,147492,184323,184328,184338]),(114,[18528,36870,36880,36888,36900,36912,36936,73734,73746,73776,73800,92169,92224,147458,147462,147468,147474,147480,147488,147492,184324,184326,184328,184329,184332,184336,184338]),(116,[36872,36882,36960,73736,73760,73792,73800,147460,147464,147480,147488,147492,184322,184326,184328,184336,184338,184344]),(117,[18450,18468,18480,18504,18528,36873,36960,73729,73737,73764,73800,92172,92192,92196,92208,92224,147465,147492,184323,184329,184332,184338,184344]),(118,[18496,36928,36960,73730,73792,73800,92161,92224,92232,147457,147462,147472,147492,184324,184328,184332,184336,184338,184344]),(120,[18528,36876,36936,36960,73732,73740,73752,73776,73792,73800,92163,92232,147459,147464,147468,147480,147488,147492,184326,184332,184338,184344]),(121,[18464,18496,18504,18528,92164,92176,92196,92224,92232,147457,147460,147465,147504,184321,184336]),(123,[18456,18528,36960,73800,92166,92178,92208,92232,147459,147462,147492,147504,184323,184329,184338,184344,184352]),(124,[36880,36960,73736,73744,73776,73792,73800,92224,147460,147468,147472,147488,147492,147504,184324,184336,184338,184344,184352]),(126,[18504,36882,36900,36912,36936,36960,73800,92161,92169,92196,92232,147462,147465,147480,147492,147504,184326,184336,184338,184344,184352]),(128,[73730,73740,73760,73800,92163,147464,147472,147488,147492,147504,184322,184328,184338,184352,184356]),(129,[18480,18504,18528,36960,73731,73776,92164,92172,92196,92208,92224,92232,147465,147468,147504,184323,184329,184344,184356]),(130,[18433,36896,36928,36936,36960,73732,73792,147474,147504,184324,184336,184344,184352,184356]),(132,[18435,36888,36960,73734,73744,73752,73764,73776,73800,92232,147468,147480,147492,147504,184322,184326,184338,184344,184352,184356]),(138,[18441,36912,36936,36960,73800,73824,92163,92208,147462,147474,147492,147504,147520,184323,184328,184338,184344,184352,184356]),(140,[36866,36896,73752,73760,73792,73824,147464,147488,147504,147520,184322,184352,184368]),(141,[18444,18504,18528,36867,73824,92166,92176,92196,92208,92232,147465,147520,184323,184326,184356,184368]),(144,[36870,36900,36960,73746,73764,73776,73800,73824,92169,92256,147468,147488,147492,147504,147520,184329,184338,184344,184356,184368]),(147,[18450,18480,36873,73824,92172,92232,92256,147459,147528,184329,184332,184368,294913,294914]),(150,[18528,36876,36936,36960,73752,73824,92256,147462,147474,147504,147528,184344,184368,294913,294914,294915,294916]),(153,[18456,18496,18504,18528,73800,92178,92196,92208,92232,92256,147457,147465,147492,147528,184323,184338,184368,294913,294915,294916,294918,294920]),(154,[18433,18576,36880,36928,36960,92224,147458,147520,147528,184324,184336,184344,184368,294913,294914,294916,294918,294920,294921]),(156,[18435,18576,36882,36912,73776,73800,73824,92256,147460,147468,147492,147504,147520,147528,184338,184368,184384,294914,294915,294916,294918,294920,294921]),(158,[18576,73730,73760,147462,184328,184352,184368,184384,294914,294916,294918,294920,294921,294924]),(160,[73732,73792,147464,147472,147504,147520,147528,184384,294913,294916,294918,294920,294924]),(161,[18440,18464,18504,18576,92196,92256,147465,294913,294914,294920,294921,294924,294928]),(162,[18441,18576,36888,36928,36936,36960,73734,73824,147528,184332,184344,184352,184368,184384,294914,294915,294918,294920,294921,294924,294928]),(163,[18496,18576,36865,37008,147457,184321,184384,184392,294913,294915,294916,294921,294928,294930]),(165,[18444,18468,18528,18576,36867,37008,73737,92208,92256,147459,147504,184323,184392,294913,294915,294918,294921,294924,294928,294930]),(166,[36868,37008,92161,147460,147520,184324,184336,184356,184384,184392,294914,294916,294918,294924,294928,294930]),(168,[18576,36870,37008,73740,73800,73824,92163,147462,147472,147504,147528,184326,184338,184368,184392,294916,294918,294920,294921,294924,294928,294930]),(170,[36872,36896,36936,37008,147464,147474,147552,184328,184352,184384,184392,294914,294918,294920,294928,294930,294936]),(171,[18450,18504,18576,36873,37008,92166,92196,92256,147465,147552,184321,184329,184356,184392,294915,294921,294924,294930,294936]),(172,[36928,37008,73744,73792,73824,147520,147552,184322,184384,184392,294916,294920,294924,294928,294930,294936]),(174,[36876,36900,36960,37008,73746,73776,92169,147468,147528,147552,184324,184332,184344,184368,184384,184392,294918,294924,294930,294936]),(180,[36882,36936,37008,73752,73792,73800,73824,147474,147504,147528,147552,184338,184392,294918,294924,294928,294930,294936,294944]),(183,[18576,73731,73872,92178,92208,147552,184323,184368,294915,294921,294936,294948,368641,368642]),(186,[36888,36912,36960,37008,73734,73872,92256,147480,147552,184336,184344,184368,184392,294914,294918,294924,294930,294936,294944,294948,368641,368642,368643,368644]),(188,[73736,73760,73800,73872,147492,147552,184328,184338,184416,294916,294920,294936,294944,294948,368642,368643,368644,368646]),(190,[18433,73792,73872,92161,92304,184384,184416,294913,294918,294928,294948,368641,368642,368644,368646,368648,368649]),(192,[18435,37008,73740,73764,73824,73872,92163,92304,147504,147552,184392,184416,294915,294920,294924,294930,294936,294944,294948,368642,368643,368644,368646,368648,368649]),(193,[18436,18496,18576,92164,92304,147457,294913,294916,294921,294960,368641,368643,368644,368648,368649,368652]),(194,[36896,36960,92304,147458,147488,184344,184352,184384,184416,294914,294944,294960,368642,368644,368646,368648,368649,368652]),(196,[73744,73872,147460,147520,184336,184416,294916,294924,294928,294944,294948,294960,368641,368644,368646,368648,368652]),(198,[18441,18576,36900,37008,73746,73800,73872,92169,92304,147462,147552,184338,184368,184392,184416,294918,294921,294930,294936,294948,294960,368642,368643,368646,368648,368649,368652,368656]),(200,[36866,73872,147464,147504,294920,294928,294944,294948,294960,368642,368644,368648,368652,368656,368658]),(201,[18444,18480,18504,18576,36867,92172,92196,92256,92304,147465,184416,294921,294924,294960,368641,368643,368646,368649,368652,368656,368658]),(204,[18624,36870,36960,73752,73776,73824,73872,92304,147468,147552,184344,184416,294924,294936,294948,294960,368644,368646,368648,368649,368652,368656,368658]),(210,[18624,36876,36912,36936,37008,73872,147474,147504,184368,184392,184416,294918,294930,294948,294960,294976,368646,368652,368658,368664]),(216,[18624,36882,37056,73764,73872,147480,147520,147552,184326,184416,294924,294936,294944,294948,294960,294976,368646,368652,368656,368658,368664,368672]),(220,[37056,73732,73792,73872,147460,147600,294916,294928,294948,294976,294984,368644,368656,368664,368672,368676]),(222,[36888,37008,37056,73734,73824,147462,147600,184332,184392,184416,294918,294930,294960,294984,368642,368646,368652,368658,368664,368672,368676]),(225,[18468,18504,18528,18576,18624,37056,73737,73872,92196,92304,147465,147600,294913,294921,294948,294984,368649,368676]),(228,[37056,73740,73776,73800,73872,92163,147468,147492,147552,147600,184338,294916,294924,294936,294948,294960,294976,294984,368643,368648,368652,368658,368664,368672,368676]),(234,[36900,36936,36960,37008,37056,73746,73920,92169,92304,147474,147528,147600,184344,184384,184392,184416,294930,294984,368646,368649,368658,368664,368676,368688]),(240,[37056,73752,73872,73920,92352,147480,147504,147552,147600,184326,184464,294918,294928,294936,294960,294984,368652,368664,368676,368688]),(246,[18624,36912,37056,73920,92352,147600,184332,184356,184416,184464,294924,294984,295008,368646,368658,368676,368688,368704]),(252,[18435,37008,73764,73800,73824,73872,73920,92352,147600,184338,184392,184464,294930,294960,294984,295008,368652,368672,368676,368688,368704]),(288,[73740,73800,73920,92163,147492,147528,147552,147600,147648,184338,184512,294936,294976,294984,295008,368658,368676,368688,368712,368736]),(306,[18720,36912,37008,147600,184356,184392,184416,184464,184512,294984,295056,368646,368676,368736]),(396,[36882,37152,74016,147600,147744,184608,294924,295104,368676,368736,368784,368832,737286,737292,737296,737298,737304,737312]),(408,[73740,73920,92163,147552,147648,147744,184608,294936,295104,368688,368832,737283,737288,737292,737298,737304,737312,737316])]
private def k9_g1_1 : List (ℕ × List ℕ) := [(65,[92162,92164,92168,92172,92176,92178]),(67,[92162,92164,92166,92172,92176,92178]),(93,[92163,92168,92172,92178,92184,92192,92196,184321,184322]),(99,[92166,92169,92178,92184,92196,92208,184321,184323,184324,184326,184328]),(101,[92168,92176,92192,92196,92208,184321,184322,184323,184326,184328,184329]),(102,[92169,92172,92208,184322,184323,184324,184326,184328,184329]),(105,[92172,92184,92196,92208,184323,184326,184329,184332]),(107,[92162,92192,184321,184322,184328,184329,184332,184336]),(108,[92163,92178,92208,184322,184323,184326,184328,184329,184332,184336]),(109,[92164,92176,92184,92208,184321,184323,184324,184329,184336,184338]),(114,[92169,92184,92224,184324,184326,184328,184329,184332,184336,184338]),(117,[92172,92184,92192,92196,92208,92224,184323,184329,184332,184338,184344]),(122,[92192,92232,184322,184328,184332,184336,184344]),(126,[92161,92169,92196,92232,184326,184332,184336,184338,184344,184352]),(129,[92164,92172,92184,92196,92208,92224,92232,184323,184329,184344,184356]),(189,[92184,92224,92232,92256,184329,184416,368641,368643,368644,368646,368648]),(191,[92162,92304,184416,368641,368642,368643,368646,368648,368649]),(194,[92304,184344,184352,184384,184416,368642,368644,368646,368648,368649,368652]),(198,[92169,92304,184338,184356,184368,184392,184416,368642,368643,368646,368648,368649,368652,368656]),(201,[92172,92196,92256,92304,184416,368641,368643,368646,368649,368652,368656,368658]),(252,[92352,184338,184392,184464,368652,368664,368672,368676,368688,368704]),(369,[92304,92448,368649,368784,737281,737283,737284,737286,737288]),(373,[92448,368832,737281,737283,737284,737288,737289,737292]),(378,[92448,184368,184464,368832,737282,737283,737286,737288,737289,737292,737296]),(381,[92256,92352,92448,184608,368832,737281,737283,737286,737289,737292,737296,737298]),(388,[184608,368704,368832,737284,737288,737292,737296,737298,737304]),(396,[184608,368676,368712,368736,368784,368832,737286,737292,737296,737298,737304,737312]),(408,[92163,184608,368688,368832,737283,737288,737292,737298,737304,737312,737316])]
private def k9_g1_2 : List (ℕ × List ℕ) := [(149,[294913,294914,294915,294916]),(150,[294913,294914,294915,294916]),(151,[294913,294914,294915,294916,294918]),(152,[294914,294915,294916,294918]),(153,[294913,294915,294916,294918,294920]),(154,[294913,294914,294916,294918,294920,294921]),(155,[294913,294914,294915,294918,294920,294921]),(156,[294914,294915,294916,294918,294920,294921]),(157,[294913,294915,294916,294920,294921,294924]),(158,[294914,294916,294918,294920,294921,294924]),(159,[294915,294918,294921,294924]),(160,[294913,294916,294918,294920,294924]),(161,[294913,294914,294920,294921,294924,294928]),(162,[294914,294915,294918,294920,294921,294924,294928]),(163,[294913,294915,294916,294921,294928,294930]),(164,[294914,294916,294920,294924,294928,294930]),(165,[294913,294915,294918,294921,294924,294928,294930]),(166,[294914,294916,294918,294924,294928,294930]),(168,[294916,294918,294920,294921,294924,294928,294930]),(169,[294913,294921,294928,294936]),(170,[294914,294918,294920,294928,294930,294936]),(171,[294915,294921,294924,294930,294936]),(172,[294916,294920,294924,294928,294930,294936]),(174,[294918,294924,294930,294936]),(176,[294914,294920,294924,294928,294936]),(177,[294915,294921,294930,294936,294944]),(178,[294916,294928,294930,294936,294944]),(180,[294918,294924,294928,294930,294936,294944]),(182,[294914,294920,294930,294944,294948]),(183,[294915,294921,294936,294948]),(184,[294916,294928,294936,294944,294948]),(186,[294914,294918,294924,294930,294936,294944,294948]),(188,[294916,294920,294936,294944,294948]),(190,[294913,294918,294928,294948]),(192,[294915,294920,294924,294930,294936,294944,294948]),(196,[294916,294924,294928,294944,294948,294960]),(198,[294918,294921,294930,294936,294948,294960]),(200,[294920,294928,294944,294948,294960]),(208,[294916,294928,294936,294960]),(210,[294918,294930,294948,294960,294976]),(212,[294920,294944,294960,294976]),(216,[294924,294936,294944,294948,294960,294976]),(220,[294916,294928,294948,294976,294984]),(222,[294918,294930,294960,294984]),(224,[294920,294944,294976,294984]),(228,[294916,294924,294936,294948,294960,294976,294984]),(232,[294920,294928,294960,294976,294984]),(240,[294918,294928,294936,294948,294960,294984]),(248,[294936,294944,294976,295008]),(252,[294930,294948,294960,294984,295008]),(360,[294948,294984,295008,295056,295104]),(729,[295488,1474561,1474563,1474564,1474566,1474568]),(730,[295488,1474561,1474562,1474564,1474566,1474568,1474569]),(732,[295488,1474562,1474563,1474564,1474566,1474568,1474569]),(738,[295488,1474562,1474563,1474566,1474568,1474569,1474572,1474576]),(741,[1474561,1474563,1474566,1474569,1474572,1474576,1474578]),(744,[295488,1474564,1474566,1474568,1474569,1474572,1474576,1474578]),(762,[1474562,1474566,1474572,1474578,1474584,1474592,1474596]),(768,[295488,1474563,1474568,1474572,1474578,1474584,1474592,1474596]),(792,[295200,295488,1474572,1474584,1474592,1474596,1474608,1474624])]
private def k9_g1_3 : List (ℕ × List ℕ) := [(124,[32786,32804,32840,98340,98376,163876]),(156,[98322,98340,98376,163876,163912,294921]),(168,[32840,32912,98376,163912,294921,294930]),(232,[32804,32840,32912,98448,163912,163984,294984]),(240,[32912,98376,98448,163984,294948,294984]),(264,[98340,98376,98448,163984,294984,491529,491538]),(306,[33056,98322,294930,294984,295056,491538,491556])]
private def k9_g1_4 : List (ℕ × List ℕ) := [(83,[18496,36928]),(88,[18496,36928]),(97,[18496,36928]),(102,[36928,73792]),(110,[73792,92224]),(112,[36928,73792,92224]),(113,[18496,92224]),(118,[18496,36928,73792,92224]),(121,[18496,92224]),(127,[36928,92224]),(145,[18496,73792,92224,147520]),(154,[36928,92224,147520]),(160,[73792,147520,184384]),(162,[36928,184384]),(172,[36928,73792,147520,184384]),(202,[18624,36928,184384]),(211,[18624,37056,294976]),(213,[18624,37056,294976]),(214,[37056,184384,294976]),(216,[18624,37056,147520,294976]),(217,[18496,18624,294976]),(226,[36928,37056,147520,184384,294976]),(234,[37056,73920,184384]),(244,[73792,73920,184384,294976]),(246,[18624,37056,73920,92352,368704]),(249,[18624,92352,368704]),(252,[73920,92352,368704]),(253,[18496,92224,92352,294976,368704]),(268,[73920,147648,294976,368704]),(273,[18624,73920,92352,147648]),(280,[73792,147520,147648,294976,368704]),(288,[73920,147648,184512,294976]),(300,[37056,73920,147648,184512]),(354,[37056,147648,184512,295104]),(381,[18624,92352,295104,368832]),(408,[73920,147648,295104,368832]),(597,[19008,37440,92352,737472]),(624,[37440,74304,92736,147648,737472]),(630,[19008,37440,74304,92736]),(672,[74304,148032,184896,737472]),(738,[37440,148032,184896,295488]),(792,[74304,148032,295488,369216,737472,1474624])]
private def k9_g1_5 : List (ℕ × List ℕ) := [(582,[2624,4672,6720,8768,10816]),(583,[2624,4672,6720,8768,10816,12864]),(585,[2624,6720,8768,10816,12864,16960]),(586,[2624,4672,8768,10816,12864,16960,19008]),(587,[2624,4672,6720,10816,12864,16960,19008,21056]),(588,[4672,6720,8768,12864,16960,19008,21056]),(589,[2624,6720,8768,10816,16960,19008,21056,25152]),(590,[4672,8768,10816,12864,16960,19008,21056,25152]),(592,[2624,8768,12864,16960,21056,25152,31296]),(593,[2624,4672,10816,16960,19008,25152,31296,33344]),(594,[4672,6720,12864,16960,19008,21056,25152,31296,33344]),(595,[2624,6720,8768,19008,21056,31296,33344,37440]),(596,[4672,8768,10816,16960,21056,25152,31296,33344,37440]),(597,[2624,6720,10816,12864,19008,25152,31296,33344,37440,41536]),(598,[4672,8768,12864,21056,25152,33344,37440,41536]),(600,[8768,12864,16960,19008,25152,31296,33344,37440,41536]),(601,[2624,10816,19008,21056,31296,33344,41536,49728]),(602,[4672,12864,16960,21056,33344,37440,41536,49728]),(603,[6720,19008,25152,31296,37440,49728]),(604,[8768,16960,21056,25152,33344,37440,41536,49728]),(612,[12864,25152,33344,37440,41536,49728,62016]),(616,[8768,21056,33344,41536,49728,62016,74304]),(618,[4672,12864,25152,37440,49728,62016,74304,82496]),(622,[2624,12864,21056,33344,62016,74304,82496,92736]),(624,[6720,16960,25152,37440,49728,62016,74304,82496,92736]),(626,[4672,10816,21056,41536,62016,82496,92736,98880]),(630,[12864,19008,37440,49728,62016,74304,92736,98880]),(636,[25152,31296,41536,49728,62016,74304,82496,92736,98880]),(651,[6720,31296,62016,92736,123456,148032]),(660,[8768,25152,49728,74304,98880,123456,148032,164416]),(666,[21056,37440,62016,92736,123456,148032,164416]),(672,[12864,33344,49728,74304,98880,123456,148032,164416,184896]),(696,[62016,82496,98880,123456,148032,164416,184896])]
private def k9_g1_6 : List (ℕ × List ℕ) := [(37,[18444,36867]),(58,[18433,36888,73734]),(61,[18436,18468,73737]),(68,[36866,73744]),(69,[18444,36867,92168]),(70,[36868,36900,73746,92169]),(73,[18448,18480,92172]),(82,[36880,36912]),(84,[36882,73760]),(89,[18464,18496,147457]),(90,[18433,36888,73734,147458]),(91,[18434,147459]),(92,[18435,73736,147460]),(93,[18436,18468,73737,92192]),(96,[73740,92163,147464]),(97,[18440,18504,92164,92196,147465]),(98,[18441,36896,36928]),(100,[36866,73744,73776,147468]),(101,[18444,36867,92168]),(102,[36868,36900,73746,92169]),(105,[18448,18480,92172]),(106,[36872,36936,147474]),(107,[18450,36873,184321]),(108,[73752,184322]),(110,[36876,184324]),(114,[36880,36912,184328]),(117,[73729,92184]),(118,[73730,184332]),(121,[18464,18496,18528,147457]),(122,[36888,73734,147458,184336]),(124,[73736,73800,147460,147492,184338]),(125,[18468,73737,92192,92224]),(128,[73740,92163,147464]),(129,[18504,92164,92196,147465]),(130,[36896,36928,36960,184344]),(132,[73744,73776,147468]),(134,[36900,73746,92169]),(138,[36936,147474,184352]),(148,[73760,73792,73824]),(152,[73764,147488,147520]),(153,[18496,18528,147457]),(154,[18433,147458,184336,184368]),(156,[18435,73800,147460,147492,184338]),(157,[18436,92192,92224,92256]),(161,[18440,18504,92196,147465,294913]),(162,[18441,36928,36960,184344,294914]),(164,[36866,73776,147468,294916]),(165,[18444,36867,92232]),(168,[36870,147472,147504,294920]),(169,[18448,18576,294921]),(170,[36872,36936,147474,184352,184384]),(178,[36880,37008,184328,184392,294930]),(180,[36882,73792,73824]),(184,[73732,147488,147520,147552,294936]),(186,[36888,73734,184336,184368]),(188,[73736,73800,147492,184338]),(189,[18468,73737,92224,92256]),(192,[73740,92163,147528,294944]),(194,[36896,36960,184344,294914]),(196,[73744,73872,294916,294948]),(197,[92168,92232,368641]),(198,[36900,73746,92169,294918,368642]),(201,[18480,18576,92172,294921]),(202,[184352,184384,184416,368646]),(210,[36912,37008,184392,294930]),(216,[73764,147520,147552,294936]),(224,[147464,147528,294944,294976]),(228,[73776,73872,147468,294916,294948,368672]),(232,[147472,147600,294920,294984,368644,368676]),(234,[36936,147474,184384,184416,368646]),(236,[184322,294924,368648]),(237,[92208,92304,184323,368649]),(240,[147480,184326,294928,294960,368652]),(244,[73792,73920,368656,368688]),(252,[18435,73800,147492,184338,368664]),(258,[18441,36960,37056,184344]),(260,[36866,73872,294948,368672,368704]),(261,[18444,36867,92232,368641]),(264,[36870,147504,147600,294984,368644,368676]),(266,[36872,184352,184416,368646]),(276,[36882,73824,73920,368656,368688]),(280,[73732,147520,147648]),(282,[36888,73734,184368,184464]),(285,[18468,73737,92256,92352]),(288,[73740,92163,147528,294976,295008]),(292,[73744,294916,368672,368704,368736]),(294,[36900,73746,92169,294918]),(296,[147600,294920,294984,368676]),(297,[18480,18576,92172,294921]),(306,[36912,37008,184392,294930]),(312,[73764,147552,147648,294936]),(324,[73776,73872,147468,294948,368704,368736]),(330,[36936,147474,184416,184512,368646]),(333,[92208,92304,184323,368649]),(336,[147480,184326,294960,295056,368652]),(348,[73800,147492,184338,368664]),(372,[73824,73920,74016,368688,368784]),(388,[294916,368704,368832,737292]),(408,[147552,147648,147744,294936,737312]),(420,[73872,294948,368736,368832,737292]),(426,[184416,184512,184608,368646,737298]),(432,[294960,295056,368652,737304]),(448,[294976,295200,737288,737352]),(456,[147600,294984,368676,737296,737328]),(468,[73920,74016,368688,368784]),(772,[73744,369216,1474564,1474596]),(792,[73764,148032,737472,737568,1474584]),(800,[147464,295488,1474592,1474624]),(804,[73776,147468,369216,1474564,1474596]),(882,[37008,184392,294930,1474578])]
private def k9_g1_7 : List (ℕ × List ℕ) := [(62,[92161]),(63,[92162]),(70,[92169]),(73,[92172]),(77,[92176]),(93,[92192]),(95,[92162]),(97,[92164,92196]),(109,[92176,92208,184323]),(110,[184324]),(125,[92192,92224]),(129,[92164,92196]),(133,[92168,92232]),(141,[92176,92208,184323]),(142,[184324,184356]),(154,[184336,184368]),(157,[92192,92224,92256]),(170,[184352,184384]),(173,[92208,184323]),(174,[184324,184356]),(178,[184328,184392]),(186,[184336,184368]),(189,[92224,92256]),(197,[92168,92232,368641]),(198,[92169,368642]),(199,[368643]),(202,[184352,184384,184416,368646]),(205,[92176,92304,368649]),(232,[368644,368676]),(234,[184384,184416,368646]),(237,[92208,92304,184323,368649]),(242,[184328,184392]),(246,[184332,368658]),(261,[92232,368641]),(266,[184352,184416,368646]),(269,[92304,368649]),(285,[92256,92352]),(292,[368672,368704,368736]),(317,[92192,92352]),(330,[184416,184512,368646]),(332,[184322,368648,368712]),(333,[92208,92304,184323,368649]),(336,[184326,368652]),(348,[184338,368664]),(356,[368672,368736]),(362,[184352,184512]),(378,[184368,184464,737282]),(381,[92256,92352,92448]),(394,[184384,184608,737298]),(420,[368736,368832,737292]),(424,[368644,737296,737328]),(426,[184416,184512,184608,368646,737298]),(444,[368664,737284,737316]),(452,[368672,368832,737292]),(458,[184608,737298]),(472,[737312,737344,737376]),(516,[368736,368832,368928,737292]),(522,[184512,184608,737298]),(612,[368832,368928,737292]),(696,[737376,737472,737568]),(772,[369216,1474564,1474596]),(800,[1474592,1474624]),(816,[184326,1474576,1474608])]
private def k9_g1_8 : List (ℕ × List ℕ) := [(101,[18444,36867]),(107,[18450,36873]),(122,[36888,73734]),(125,[18468,73737]),(128,[73740,92163]),(134,[36900,73746,92169]),(137,[18480,92172]),(153,[18496,147457]),(161,[18504,92196,147465]),(188,[73800,147492,184338]),(233,[18576,294921]),(242,[37008,184392,294930]),(248,[147552,294936]),(260,[36866,73872,294948]),(261,[18444,36867,368641]),(288,[73740,92163,294976]),(296,[147600,294984,368676]),(321,[18504,92196,147465]),(324,[73776,147468,368704])]
private def k9_g2_0 : List (ℕ × List ℕ) := [(85,[129031,129038,129045]),(86,[129031,129038,129045]),(92,[129038,129045,129052]),(93,[129038,129045,129052]),(94,[129031,129045,129052]),(99,[129045,129052,129059]),(100,[129031,129045,129052,129059]),(102,[129031,129045,129059]),(103,[129052,129059]),(106,[129031,129052,129059,129066]),(107,[129038,129052,129059,129066]),(108,[129045,129059,129066]),(111,[129052,129066]),(114,[129045,129059,129066]),(115,[129031,129052,129066]),(122,[129038,129059,129080]),(125,[129038,129066,129080]),(127,[129052,129080,129087]),(128,[129059,129080,129087]),(129,[129045,129066,129080,129087]),(130,[129031,129059,129087]),(131,[129052,129080,129087]),(134,[129059,129080,129087,129094,258055]),(135,[129066,129080,129087,129094,258055]),(136,[129052,129087,129094,258055]),(137,[129038,129066,129080,129094,258055]),(138,[129059,129087,129094,258055]),(139,[129052,129080,129094,258055]),(141,[129066,129087,129094,258055,258062]),(142,[129031,129087,129094,258055,258062]),(143,[129059,129080,129094,258055,258062]),(146,[129059,129087,258062]),(148,[129094,129108,258055,258062,258069]),(149,[129038,129080,129094,129108,258055,258062,258069]),(150,[129031,129066,129087,129108,258062,258069]),(151,[129052,129080,129094,129108,258055,258069]),(153,[129066,129094,129108,258055,258069]),(155,[129080,129108,258062,258069,258076]),(156,[129045,129087,129108,258062,258069,258076]),(157,[129038,129094,129108,258055,258069,258076]),(158,[129059,129087,258062,258076]),(159,[129080,129108,258069,258076]),(162,[129087,129108,258069,258076,258083]),(163,[129052,129094,129108,258055,258069,258076,258083]),(164,[129045,129080,258062,258076,258083]),(165,[129066,129094,129108,258055,258069,258083]),(167,[129038,129080,129108,258069,258083]),(169,[129094,129129,258055,258076,258083,258090]),(170,[129059,129129,258062,258076,258083,258090]),(171,[129052,129087,129108,129129,258069,258083,258090]),(173,[129038,129094,129129,258055,258083,258090]),(174,[129045,129087,129129,258076,258090]),(176,[129129,129136,258062,258083,258090]),(177,[129066,129108,129129,129136,258069,258083,258090]),(178,[129059,129094,129129,129136,258055,258076,258090]),(179,[129080,129108,129136,258069,258083]),(180,[129045,129129,129136,258062,258090]),(181,[129052,129094,129136,258055,258083]),(183,[129108,129129,129136,258069,258090,258104]),(184,[129129,129136,258076,258090,258104]),(185,[129066,129136,258062,258083,258104]),(186,[129087,129129,258076,258090,258104]),(187,[129052,129108,129136,258069,258104]),(188,[129059,129129,258062,258090,258104]),(190,[129031,129136,129150,258076,258104,258111]),(191,[129080,129136,129150,258083,258104,258111]),(192,[129108,129129,129150,258069,258090,258104,258111]),(193,[129094,129136,129150,258055,258083,258111]),(194,[129059,129150,258076,258104,258111]),(195,[129066,129108,129136,129150,258069,258111]),(197,[129038,129150,258083,258104,258111,258118]),(198,[129087,129129,129150,258090,258104,258111,258118]),(199,[129080,129136,129150,258076,258111,258118]),(200,[129129,258062,258090,258104,258118]),(201,[129066,129150,258083,258111,258118]),(204,[129045,129129,129150,129164,258090,258111,258118]),(205,[129094,129136,129150,129164,258055,258111,258118]),(206,[129087,129164,258083,258104,258118]),(207,[129108,129136,129150,129164,258069,258111]),(213,[129094,129129,129150,129164,258055,258090,258111,258132]),(216,[129087,129129,258090,258118,258132]),(218,[129059,129164,258104,258132]),(219,[129108,129150,129164,258069,258111,258132]),(221,[129038,129150,129164,258083,258111]),(228,[129045,129129,258090,258118,258132]),(233,[129164,129192,258083,258153]),(234,[129150,129192,258076,258111,258132,258153]),(237,[129038,129108,129150,129192,258069,258111,258153]),(239,[129080,129164,129192,258153,258160]),(243,[129108,129164,129192,258069,258153,258160]),(249,[129066,129150,129192,258111,258153]),(258,[129059,129129,258090,258132,258160,258174]),(267,[129108,129192,258069,258153,258174,258188,516103,516110]),(268,[258118,258160,258174,258188,516103,516110]),(270,[129087,258132,258160,258174,258188,516110]),(271,[129052,129136,129192,258153,258188,516103,516110]),(274,[129234,258076,258160,258188,516103,516110,516117]),(275,[129164,129234,258188,516103,516110,516117]),(276,[129192,129234,258118,258153,258174,258188,516110,516117]),(278,[129059,129234,258104,258160,258188,516110,516117]),(279,[129080,129150,129192,129234,258111,258153,516103,516117]),(282,[129234,258174,258188,516110,516117,516124]),(288,[129129,129234,258090,258174,516117,516124,516131]),(291,[129108,129192,129234,258069,258153,516103,516117,516131]),(293,[129094,129164,129234,258055,516117,516131]),(296,[258188,258216,516110,516124,516131,516138]),(298,[258076,258160,258188,258216,516110,516124,516138]),(299,[129080,129164,258216,516103,516131,516138]),(300,[258062,258132,258174,258216,516124,516138]),(302,[258104,258188,258216,516110,516131,516138]),(303,[129192,129234,258153,258216,516117,516131,516138]),(306,[129087,258132,258188,258216,516110,516138]),(311,[129192,258153,258188,516110,516131,516152]),(312,[129129,258090,258174,258216,516124,516138,516152]),(314,[258076,258188,258216,516110,516138,516152]),(318,[129234,129276,258160,258216,516117,516138,516152,516159]),(321,[129192,129234,129276,258083,258153,516117,516159]),(323,[129164,129276,516131,516152,516159,516166,645127]),(324,[129045,129276,258216,516138,516152,516159,516166,645127]),(326,[258104,258188,258216,516110,516138,516152,516166,645127]),(327,[129108,129192,129276,258069,258153,516131,516159,516166,645127]),(330,[129276,258132,258216,516138,516159,516166,645127,645134]),(331,[129052,129276,516103,516159,516166,645127,645134]),(335,[129136,129276,516131,516159,645134]),(338,[129059,258188,258258,516110,516152,516166,516180,645127,645134,645141]),(339,[129276,258216,258258,516103,516138,516159,516180,645134,645141]),(342,[258104,258174,258216,258258,516138,516166,516180,645127,645141]),(344,[129304,258258,516152,516180,645134,645141,645148]),(345,[129066,129234,129276,129304,258258,516117,516159,516180,645134,645141,645148]),(346,[129304,258188,258258,516110,516166,516180,645127,645141,645148]),(348,[129129,129304,258090,258174,258258,516152,516180,645141,645148]),(351,[129192,129276,129304,258153,258258,516159,516180,645141,645148,645155]),(352,[129304,258258,516124,516166,516180,645127,645141,645148,645155]),(353,[129234,129304,516117,516152,645134,645148,645155]),(354,[258132,258216,258258,516138,516166,516180,645127,645141,645155]),(356,[258118,258188,258258,516110,516152,516180,645141,645155]),(358,[129031,129304,258160,516166,516201,645127,645148,645155,645162]),(359,[129080,129304,516131,516201,645134,645148,645155,645162]),(360,[129276,258258,516124,516159,516180,516201,645141,645155,645162]),(362,[258104,258188,516110,516166,516201,645127,645155,645162]),(363,[129164,129234,129276,129304,516117,516159,516201,645148,645162]),(366,[129087,258216,258258,516138,516180,516201,516208,645141,645155,645162]),(369,[129150,129234,258111,516117,516201,516208,645134,645162]),(372,[129045,258174,258258,516180,516201,516208,645141,645162,645176]),(373,[129094,129304,258055,516201,516208,645148,645162,645176]),(375,[129192,129276,129304,258153,516159,516201,645148,645162,645176]),(376,[258118,258258,516124,516180,516208,645141,645176]),(379,[129052,129304,129339,258300,516103,516208,516222,645148,645176,645183]),(380,[129339,258062,258300,516152,516208,516222,645155,645176,645183]),(381,[129339,258258,258300,516180,516201,516222,645141,645162,645176,645183]),(382,[129339,258160,258300,516166,516208,516222,645127,645155,645183]),(383,[129164,129304,129339,258300,516131,516222,645148,645176,645183]),(384,[129339,258216,258258,258300,516138,516180,516208,516222,645141,645183]),(386,[129059,129339,258188,258300,516110,516222,645155,645176,645183,645190]),(387,[129108,129276,129339,258069,258300,516159,516201,516222,645162,645176,645183,645190]),(388,[129304,129339,258300,516152,516208,516222,645148,645183,645190]),(390,[129339,258132,258216,258300,516138,516222,645155,645183,645190]),(393,[129066,129234,129339,258300,516117,516201,516222,516236,645162,645183,645190]),(394,[129339,258076,258300,516166,516208,516222,516236,645127,645183,645190]),(396,[129339,258174,258258,258300,516180,516208,516222,516236,645141,645183]),(402,[129339,129360,258300,516166,516201,516222,516236,645127,645162,645183,645204]),(405,[129276,129360,516159,516201,645162,645190,645204]),(408,[129129,129339,129360,258090,258300,258328,516180,516222,516236,645141,645183,645204]),(410,[129339,258188,258300,258328,516110,516222,516236,645155,645183]),(414,[129087,129339,129360,258216,258300,258328,516138,516222,645183,645204]),(418,[129339,258160,258300,258328,516166,516222,645127,645183]),(423,[129304,129339,129360,258300,516222,516264,645148,645183,645204,645225]),(426,[129339,258188,258258,258300,258328,516110,516180,516222,516264,645141,645183,645225]),(438,[129339,258216,258300,258328,516138,516222,516264,645183,645225]),(456,[129129,258090,258258,258363,516180,516264,645141,645225,645246,645260]),(465,[129066,258363,258384,516264,516306,645190,645225,645246,645260]),(498,[129339,129444,258132,258300,258384,516222,516306,645183,645288]),(540,[258174,516264,516348,516376,645225,645330,1032213,1032220,1032227]),(543,[129360,129444,645204,645288,645330,1032199,1032213,1032227]),(549,[129150,258111,258468,516348,645330,1032213,1032227,1032234]),(558,[129339,258300,258384,258468,516222,516306,645183,1032206,1032234]),(568,[129528,516124,516376,516411,645372,1032220,1032248,1032255]),(576,[129528,258258,258468,516180,516348,516411,645141,645372,1032234,1032248,1032255,1032262]),(579,[129360,129444,129528,516411,645204,645288,645372,1032227,1032255,1032262]),(582,[129528,258216,258384,258468,516138,516306,516411,645372,1032234,1032255,1032262]),(591,[129192,129528,258153,258468,516411,516432,645372,1032199,1032234,1032255,1032276]),(603,[129276,129444,129528,516159,516411,516432,645288,645372,645400,1032255,1032276]),(612,[129528,258174,516376,516411,516432,645372,1032220,1032255,1032276,1032297]),(618,[129339,258300,258468,516222,516432,645183,1032234,1032276,1032297,1032304]),(627,[129108,129444,129528,129584,258069,516411,645288,645372,645400,1032255,1032297]),(639,[129360,129528,129584,258552,516411,645204,645372,645435,1032255,1032297,1032318,1290247]),(648,[129129,258090,258552,516432,645435,1032276,1032304,1032318,1032332,1290254]),(654,[258216,258552,516138,645435,645456,1032262,1032297,1032318,1032332,1290254,1290261]),(660,[258552,516264,516432,645225,645435,645456,1032276,1032318,1032332,1290254,1290261,1290268]),(662,[258104,258552,645435,1032206,1032318,1032332,1290254,1290268]),(663,[129444,129528,129584,516411,645288,645372,645456,1032255,1290261,1290268]),(666,[129339,258300,258468,258552,516222,645183,645435,645456,1032234,1032318,1290261,1290268,1290275]),(669,[129150,258111,645330,645456,1032213,1032297,1290247,1290261,1290275]),(675,[129276,258552,516159,516516,645400,645435,645456,1032318,1032360,1290261,1290275,1290282]),(678,[258552,516432,516516,645435,1032206,1032276,1032318,1032360,1290268,1290282]),(687,[129360,129528,258608,516411,516516,645204,645372,645456,1032255,1032360,1290261,1290282,1290296]),(690,[258132,258468,258552,258608,516516,645435,1032234,1032318,1032360,1290268,1290282,1290296]),(696,[129654,258258,258608,516180,516516,645141,645456,1032304,1032360,1290261,1290282,1290296,1290303]),(702,[129654,258384,258608,516306,516516,645435,1032318,1032360,1290282,1290296,1290303,1290310]),(704,[258608,516516,1032248,1032332,1032360,1290254,1290282,1290296,1290310]),(708,[129654,516264,516432,516516,645225,1032276,1032360,1290282,1290303,1290310]),(711,[129192,129528,129654,258153,516411,645372,645456,1032255,1290261,1290303]),(717,[129654,516201,516516,645162,1032360,1032402,1290247,1290282,1290303,1290324]),(720,[258552,516516,645435,1032248,1032318,1032360,1032402,1290282,1290310,1290324]),(732,[258174,516432,516516,1032276,1032360,1032402,1290282,1290310,1290324]),(738,[129339,129654,258300,516222,645183,645540,1032402,1290268,1290303,1290324,1290345]),(747,[129528,516411,645372,645456,645540,1032255,1290261,1290345,1290352]),(759,[129360,258678,516600,645204,645540,1032402,1032444,1290324,1290345,1290366]),(762,[258678,516516,516600,1032360,1032402,1032444,1290282,1290324,1290352,1290366]),(765,[129654,258678,516600,645330,645540,1032213,1032444,1290303,1290345,1290366]),(766,[258328,258608,258678,516600,1032444,1290296,1290352,1290366]),(768,[258678,516432,516516,516600,1032276,1032360,1032444,1290282,1290366]),(771,[129444,258678,516600,645288,645456,645540,1032444,1290261,1290345,1290366,1290380]),(772,[258678,516376,516600,1032220,1032444,1290310,1290352,1290366,1290380]),(774,[258216,258552,258678,516138,516600,645435,1032318,1032402,1032444,1290324,1290352,1290366,1290380]),(780,[258678,516264,516600,645225,645540,1032444,1290310,1290345,1290366,1290380]),(786,[258468,258678,516600,1032234,1032402,1032444,1032472,1290324,1290366,1290380]),(790,[129031,258552,645435,1032318,1032472,1290310,1290352,1290380]),(792,[258678,516348,516516,516600,1032360,1032444,1032472,1290282,1290366]),(796,[258678,516600,1032304,1032444,1032472,1290310,1290366]),(804,[129045,258678,516600,1032332,1032402,1032444,1032472,1290254,1290324,1290366,1290408]),(816,[258258,258678,516180,516516,516600,516656,645141,1032360,1032444,1032472,1290282,1290366,1290408]),(825,[129066,645540,645624,1032507,1290275,1290345]),(828,[258678,516432,516600,516656,645624,1032276,1032444,1032507,1290366,1290408]),(830,[258608,516656,645155,1290296,1290380,1290408]),(846,[129087,258608,258678,516600,1032444,1032528,1290296,1290366,1290408,1290450]),(852,[258678,516516,516600,516656,1032360,1032444,1032528,1290282,1290366,1290450]),(855,[129528,516411,645372,645540,645624,1032255,1032507,1032528,1290345,1290450]),(860,[258062,516656,1032528,1290310,1290380,1290450]),(876,[258678,516432,516600,645680,1032276,1032444,1032528,1290366,1290450]),(879,[129360,645204,645540,645624,645680,1032507,1290345]),(884,[516656,516726,645680,1032332,1290254,1290492]),(886,[258328,516726,1290352,1290492]),(900,[258678,516264,516600,516726,645225,1032444,1032528,1290366,1290450,1290492]),(912,[129864,516516,516726,1032360,1032528,1290282,1290450,1290492,1290520]),(915,[129864,645540,645624,645680,1032507,1290345,1290520]),(916,[258118,258678,516600,1032444,1290366,1290520]),(927,[129528,129864,516411,516726,645372,1032255,1032612,1290492]),(930,[258132,516726,1032528,1032612,1290380,1290450,1290492,1290520]),(936,[258678,516600,1032444,1032528,1032612,1290366,1290450]),(954,[516726,645750,1032402,1032612,1290324,1290492,1290555]),(960,[516516,645750,1032360,1032528,1032612,1290282,1290450,1290555]),(972,[258174,258888,516656,516726,1032612,1290492,1290576]),(975,[129864,258888,645540,645750,1290345,1290555,1290576]),(984,[258888,516348,1032528,1032612,1290450,1290576]),(1023,[129864,645540,1032696,1290345,2064391,2064398]),(1026,[258468,258888,516726,1032234,1032696,1290576,2064398]),(1038,[258888,1032696,1290408,1290576,2064398,2064405,2064412]),(1042,[516166,516726,645127,1290492,2064398,2064412]),(1044,[258678,516600,1032444,1032612,1032696,1290366,2064405,2064412,2064419]),(1046,[258608,258888,1290296,1290576,2064398,2064412,2064419]),(1047,[129528,129864,516411,645372,1032255,2064391,2064405,2064419]),(1053,[129654,1032696,1290303,1290660,2064405,2064419,2064426]),(1054,[1032262,1290520,1290660,2064398,2064412,2064426]),(1056,[258258,258888,516180,645141,1032696,1290576,1290660,2064412,2064426]),(1068,[516432,1032276,1032612,1032696,1032752,1290660,2064412,2064426,2064440]),(1070,[645155,1032752,1290520,1290660,2064398,2064426,2064440]),(1074,[130032,1032402,1032752,1290324,1290660,2064405,2064426,2064440,2064447]),(1075,[130032,645400,2064391,2064419,2064447]),(1080,[130032,1032528,1032696,1032752,1290450,1290660,2064426,2064440,2064447,2064454]),(1084,[516208,1032612,1032752,2064412,2064440,2064454]),(1086,[130032,258888,1290408,1290576,1290660,2064426,2064447,2064454]),(1088,[1032696,1032752,2064419,2064440,2064454]),(1095,[130032,516936,645540,1290345,1290660,2064391,2064426,2064447,2064468]),(1096,[516936,1032304,1032752,2064412,2064440,2064454,2064468]),(1098,[129339,258300,516222,516936,645183,1032696,1290660,2064426,2064454,2064468]),(1100,[516656,516936,1032752,2064440,2064468]),(1110,[258552,258888,516936,645435,1032318,1290576,1290660,2064426,2064454,2064468]),(1116,[130032,258678,516600,516936,1032444,1290366,2064412,2064447,2064468,2064489]),(1122,[516726,516936,1290492,1290660,2064426,2064468,2064489,2064496]),(1124,[516936,1032332,1032752,1290254,2064440,2064468,2064496]),(1137,[259056,516936,1032822,1290744,2064468,2064489,2064510]),(1138,[259056,1032822,1290268,1290744,2064454,2064496,2064510]),(1140,[259056,516264,516936,645225,1032822,1290660,1290744,2064426,2064468,2064496,2064510]),(1143,[129864,130032,259056,1032822,1290744,2064447,2064489,2064510]),(1144,[259056,1032472,1032752,1032822,1290744,2064440,2064496,2064510]),(1146,[258888,259056,1032822,1290576,1290660,1290744,2064426,2064510]),(1150,[259056,1032822,1290520,1290744,2064454,2064496,2064510,2064524]),(1152,[259056,516516,516936,1032360,1032696,1032822,1290282,1290744,2064468,2064496,2064510,2064524]),(1158,[259056,645960,1032822,1290408,1290744,2064454,2064489,2064510,2064524]),(1164,[259056,516936,645960,1032612,1032822,1290744,2064468,2064510,2064524]),(1166,[258608,259056,1032822,1290296,1290744,2064398,2064510,2064524]),(1170,[259056,516726,645960,1032822,1290492,1290660,1290744,2064426,2064510]),(1182,[258384,259056,516306,516936,1032822,1290744,2064398,2064468,2064510,2064552]),(1194,[259056,1032402,1032822,1290324,1290660,1290744,1290800,2064426,2064510,2064552]),(1224,[259056,516348,1032752,1032822,1290744,2064440,2064510,2064552,2064594]),(1230,[259056,1032822,1290660,1290744,1290800,2064426,2064510,2064594]),(1236,[258678,516600,516936,1032444,1290366,2064468,2064552,2064594]),(1266,[258468,517104,1032234,1290870,2064552,2064594,2064636]),(1276,[517104,1290870,2064412,2064636,2580487,2580494]),(1278,[259056,517104,1032822,1290408,1290744,1290870,2064510,2064594,2064636,2580494]),(1284,[517104,1032612,1290870,2064636,2580494,2580501]),(1290,[517104,1290660,1290870,2064426,2064594,2064636,2064664,2580494,2580501,2580508]),(1292,[516656,517104,1290870,2064524,2064636,2064664,2580494,2580508]),(1294,[259056,1032262,1032822,1290744,2064510,2064664,2580494,2580508]),(1296,[517104,1290870,2064552,2064636,2064664,2580501,2580508,2580515]),(1297,[2064664,2580487,2580501,2580508,2580515]),(1299,[645624,645960,1032507,2580487,2580501,2580515]),(1300,[517104,1290870,2064496,2064636,2064664,2580508,2580515]),(1304,[1032752,2064440,2064664,2580494,2580508,2580515,2580522]),(1305,[517104,645750,1290555,1290870,2064636,2580501,2580515,2580522]),(1308,[516432,517104,1032276,1290870,2064524,2064594,2064636,2064664,2580508,2580522]),(1320,[517104,1032528,1290450,1290870,2064552,2064636,2064664,2580508,2580522,2580536]),(1324,[130284,646128,2064412,2064664,2064699,2580508,2580536,2580543]),(1326,[130284,258888,646128,1290576,2064699,2580501,2580522,2580536,2580543]),(1328,[130284,646128,2064524,2064664,2064699,2580508,2580536,2580543]),(1329,[130284,646128,1032297,2064699,2580501,2580543]),(1331,[130284,646128,2064419,2064699,2580515,2580536,2580543,2580550]),(1332,[130284,516936,517104,646128,1290870,2064468,2064636,2064699,2580522,2580536,2580543,2580550]),(1334,[1290800,2580494,2580522,2580536,2580550]),(1338,[130284,646128,1290660,2064426,2064594,2064699,2580522,2580543,2580550]),(1347,[130284,646128,1033032,2064699,2064720,2580487,2580522,2580543,2580564]),(1348,[1033032,2064664,2064720,2580508,2580536,2580550,2580564]),(1350,[258552,517104,645435,1032318,1033032,1290800,1290870,2064636,2064720,2580522,2580550,2580564]),(1352,[1032752,1033032,2064440,2064720,2580536,2580564]),(1353,[130284,646128,1033032,2064489,2064699,2064720,2580501,2580543,2580564]),(1355,[130284,645680,646128,2064699,2580515,2580543]),(1359,[130032,130284,646128,1033032,2064447,2064699,2064720,2580543,2580564]),(1360,[1033032,2064496,2064664,2064720,2580508,2580550,2580564]),(1362,[516726,1033032,1290492,2064594,2064720,2580522,2580550,2580564]),(1364,[1032332,1033032,1290254,2064720,2580494,2580536,2580564]),(1368,[130284,646128,1032696,1033032,2064664,2064699,2064720,2580508,2580543,2580564,2580585]),(1371,[130284,645456,646128,1290261,2064699,2580501,2580543,2580585]),(1374,[259056,1032822,1033032,1290744,2064510,2064720,2580522,2580564,2580585,2580592]),(1378,[1290268,2064594,2064664,2580508,2580550,2580592]),(1380,[516936,517104,1033032,1290870,2064468,2064636,2064720,2580564,2580585,2580592]),(1389,[259308,1033032,2064405,2064720,2580564,2580585,2580606]),(1390,[259308,1290520,2580550,2580592,2580606]),(1392,[259308,516516,1032360,1033032,1290282,2064720,2580522,2580564,2580592,2580606]),(1395,[130284,259308,645960,646128,2064699,2580543,2580585,2580606]),(1401,[259308,2064489,2580501,2580585,2580606,2580620]),(1404,[259308,1032612,1033032,1290870,2064636,2064720,2580564,2580592,2580606,2580620]),(1422,[259056,259308,1032822,1290744,2064510,2580522,2580606]),(1434,[259308,1032402,1033032,1290324,2064720,2064804,2580494,2580564,2580606,2580648])]
private def k9_g2_1 : List (ℕ × List ℕ) := [(1170,[645960,1290492,1290660,1290744]),(1179,[645624,645960,1290744]),(1194,[1290324,1290660,1290744,1290800]),(1270,[1290520,1290800,1290870,2580487]),(1275,[645960,1290870,2580487,2580494]),(1276,[1290870,2580487,2580494]),(1278,[1290408,1290744,1290870,2580494]),(1290,[1290660,1290870,2580494,2580501,2580508]),(1297,[2580487,2580501,2580508,2580515]),(1299,[645624,645960,2580487,2580501,2580515]),(1300,[1290870,2580508,2580515]),(1305,[645750,1290555,1290870,2580501,2580515,2580522]),(1320,[1290450,1290870,2580508,2580522,2580536]),(1326,[646128,1290576,2580501,2580522,2580536,2580543]),(1331,[646128,2580515,2580536,2580543,2580550]),(1332,[646128,1290870,2580522,2580536,2580543,2580550]),(1335,[645960,646128,2580515,2580543,2580550]),(1338,[646128,1290660,2580522,2580543,2580550]),(1347,[646128,2580487,2580522,2580543,2580564]),(1350,[645435,1290800,1290870,2580522,2580550,2580564]),(1362,[1290492,2580522,2580550,2580564]),(1364,[1290254,2580494,2580536,2580564]),(1368,[646128,2580508,2580543,2580564,2580585]),(1370,[1290800,2580494,2580550,2580585]),(1371,[645456,646128,1290261,2580501,2580543,2580585]),(1374,[1290744,2580522,2580564,2580585,2580592]),(1390,[1290520,2580550,2580592,2580606]),(1392,[1290282,2580522,2580564,2580592,2580606]),(1395,[645960,646128,2580543,2580585,2580606]),(1404,[1290870,2580564,2580592,2580606,2580620]),(1410,[1290660,2580550,2580585,2580606,2580620]),(1420,[1290310,1290870,2580550,2580592,2580620]),(1425,[645750,1290555,2580501,2580585]),(1446,[1290576,2580522,2580606,2580648])]
private def k9_g2_2 : List (ℕ × List ℕ) := [(102,[129059]),(104,[129059]),(108,[129059]),(110,[129059]),(114,[129059]),(116,[129059]),(118,[129059]),(122,[129059]),(128,[129059]),(130,[129059]),(134,[129059,129094]),(135,[129094]),(138,[129059,129094]),(141,[129094]),(142,[129094]),(143,[129059,129094]),(145,[129094]),(146,[129059]),(149,[129094]),(163,[129094,258083]),(165,[129094,258083]),(169,[129094,129129,258083]),(170,[129059,129129,258083]),(171,[129129,258083]),(173,[129094,129129,258083]),(176,[129129,258083]),(177,[129129,258083]),(178,[129059,129094,129129]),(181,[129094,258083]),(188,[129059,129129]),(197,[258083,258118]),(198,[129129,258118]),(200,[129129,258118]),(201,[258083,258118]),(204,[129129,129164,258118]),(205,[129094,129164,258118]),(206,[129164,258083,258118]),(208,[129129,129164,258118]),(209,[129164,258083]),(211,[129164,258118]),(212,[129164,258118]),(213,[129094,129129,129164]),(216,[129129,258118]),(218,[129059,129164]),(228,[129129,258118]),(233,[129164,258083,258153]),(241,[258083,258118,258153]),(248,[129129,129164]),(251,[129164,258083,258153]),(258,[129059,129129]),(275,[129164,129234,258188]),(276,[129234,258118,258153,258188]),(278,[129059,129234,258188]),(281,[129234,258083,258188]),(288,[129129,129234,516131]),(291,[129234,258153,516131]),(293,[129094,129164,129234,516131]),(303,[129234,258153,516131]),(305,[129234,258083,516131]),(321,[129234,258083,258153]),(338,[129059,258188,258258,516166]),(340,[258118,258258,516166]),(341,[258083,258258]),(345,[129234,129304,258258]),(346,[129304,258188,258258,516166]),(348,[129129,129304,258258]),(351,[129304,258153,258258,645155]),(352,[129304,258258,516166,645155]),(354,[258258,516166,645155]),(356,[258118,258188,258258,645155]),(358,[129304,516166,516201,645155]),(359,[129304,516131,516201,645155]),(360,[258258,516201,645155]),(362,[258188,516166,516201,645155]),(363,[129164,129234,129304,516201]),(366,[258258,516201,645155]),(367,[129304,516131,516166,516201]),(373,[129094,129304,516201]),(375,[129304,258153,516201]),(382,[129339,516166,645155]),(383,[129164,129304,129339,516131]),(386,[129059,129339,258188,645155,645190]),(393,[129234,129339,516201,516236,645190]),(394,[129339,516166,516236,645190]),(396,[129339,258258,516236]),(402,[129339,516166,516201,516236]),(408,[129129,129339,258258,258328,516236]),(410,[129339,258188,258328,516236,645155]),(415,[129304,258328,645190]),(417,[129234,516201,645190]),(421,[129094,258328,645190,645225]),(422,[258328,516236,645155,645225]),(426,[129339,258188,258258,258328,645225]),(430,[258328,645155,645190,645225]),(438,[129339,258328,645225]),(446,[258188,258328,258363,645155]),(456,[129129,258258,258363,645225,645260]),(458,[129059,129339,645260]),(465,[258363,516306,645190,645225,645260]),(471,[258153,258363,516306,645260]),(486,[129444,258328,258363,516306]),(540,[516376,645225,645330,1032227]),(552,[258468,516236,516306,516376]),(555,[129444,258468,645330,1032227]),(575,[516131,516411,645260,1032227,1032262]),(576,[258258,258468,516411,1032262]),(582,[258468,516306,516411,1032262]),(615,[516411,645260,645330,645400,1032297]),(627,[129444,129584,516411,645400,1032297]),(633,[129234,129584,645435,1032297]),(635,[129584,645260,645400,645435,1032227]),(645,[516201,645330,645435,1032297,1032332]),(646,[258328,645435,1032262,1032332]),(666,[129339,258468,645435,1290275]),(676,[258118,516376,516516,1032332]),(695,[129584,129654,258608,645260,1290275]),(702,[129654,258608,516306,516516,645435,1290310]),(704,[258608,516516,1032332,1290310]),(705,[129654,645330,1032297,1290275,1290310]),(708,[129654,516516,645225,1290310]),(710,[258608,645155,645435,1290275,1290310]),(720,[516516,645435,1032402,1290310]),(729,[129654,258363,1032297,1032402]),(734,[258608,1032262,1032332,1032402]),(738,[129339,129654,645540,1032402,1290345]),(750,[516306,645435,645540,1032402,1290345]),(753,[129234,129654,645540,1032297,1290345]),(765,[129654,258678,645330,645540,1290345]),(771,[129444,258678,645540,1290345,1290380]),(780,[258678,645225,645540,1290310,1290345,1290380]),(790,[645435,1032472,1290310,1290380]),(815,[516656,645260,645540,1290345,1290380]),(816,[258258,258678,516516,516656,1032472]),(844,[516656,1032472,1290310,1290450]),(855,[516411,645540,1032507,1290345,1290450]),(885,[516726,645330,645680,1290450]),(911,[129584,129864,645680,1290520]),(912,[129864,516516,516726,1290450,1290520]),(915,[129864,645540,645680,1032507,1290345,1290520]),(930,[516726,1032612,1290380,1290450,1290520]),(950,[645750,1290380,1290520,1290555]),(951,[129864,258153,645750,1290555]),(954,[516726,645750,1032402,1032612,1290555]),(955,[645400,645680,645750,1290520,1290555]),(960,[516516,645750,1032612,1290450,1290555]),(963,[129444,129864,645750,1032507,1290555]),(969,[258888,645750,1032297,1032612,1290555]),(975,[129864,258888,645540,645750,1290345,1290555]),(981,[129654,258888,645750,1290555]),(990,[258888,645435,645750,1290520,1290555]),(993,[129234,129864,645750,1290555]),(1047,[129864,516411,2064419]),(1053,[129654,1290660,2064419]),(1059,[1032507,1290660,2064419]),(1065,[645750,1032752,1290555,1290660]),(1070,[645155,1032752,1290520,1290660]),(1079,[1032752,2064419,2064454]),(1080,[1032752,1290450,1290660,2064454]),(1082,[1032752,1290660,2064454]),(1086,[258888,1290660,2064454]),(1095,[516936,645540,1290345,1290660]),(1096,[516936,1032752,2064454]),(1098,[129339,516936,1290660,2064454]),(1110,[258888,516936,645435,1290660,2064454]),(1122,[516726,516936,1290660,2064489]),(1125,[645750,1290555,2064489]),(1137,[516936,1032822,2064489]),(1140,[516936,645225,1032822,1290660]),(1146,[258888,1032822,1290660]),(1150,[1032822,1290520,2064454,2064524]),(1152,[516516,516936,1032822,2064524]),(1158,[645960,1032822,2064454,2064489,2064524]),(1160,[645960,1032752,2064524]),(1164,[516936,645960,1032612,1032822,2064524]),(1185,[645750,645960,1290555,2064489]),(1194,[1032402,1032822,1290660,1290800]),(1203,[129444,645960,2064419,2064489]),(1230,[1032822,1290660,1290800,2064594]),(1233,[645750,1290555,2064489,2064594]),(1238,[1290800,2064454,2064524,2064594]),(1263,[129864,1290870,2064594]),(1290,[1290660,1290870,2064594,2064664]),(1292,[516656,1290870,2064524,2064664]),(1305,[645750,1290555,1290870,2580515]),(1308,[1290870,2064524,2064594,2064664]),(1331,[130284,2064419,2064699,2580515,2580550]),(1332,[130284,516936,1290870,2064699,2580550]),(1333,[130284,2064664,2064699,2580550]),(1335,[130284,645960,2064699,2580515,2580550]),(1338,[130284,1290660,2064594,2064699,2580550]),(1343,[129584,130284,2064699,2580515]),(1350,[645435,1033032,1290800,1290870,2580550]),(1353,[130284,1033032,2064489,2064699]),(1355,[130284,645680,2064699,2580515]),(1362,[516726,1033032,2064594,2580550]),(1368,[130284,1033032,2064664,2064699,2580585]),(1383,[129864,130284,2064699,2580585]),(1395,[130284,259308,645960,2064699,2580585]),(1401,[259308,2064489,2580585,2580620]),(1404,[259308,1032612,1033032,1290870,2580620]),(1410,[259308,1290660,2580550,2580585,2580620]),(1413,[129654,130284,2064699,2580585]),(1420,[1290310,1290870,2580550,2580620]),(1434,[259308,1032402,1033032,2064804]),(1440,[1033032,1290870,2064804,2580620])]
private def k9_g2_3 : List (ℕ × List ℕ) := [(93,[28735,43071,57407]),(94,[14399,43071,57407]),(100,[14399,43071,57407,71743]),(106,[14399,57407,71743,86079]),(107,[28735,57407,71743,86079]),(108,[43071,71743,86079]),(120,[43071,86079,114751]),(123,[57407,86079,114751]),(129,[43071,86079,114751,129087]),(134,[14462,71743,114751,129087,143423]),(135,[14462,86079,114751,129087,143423]),(137,[14462,28735,86079,114751,143423]),(138,[14462,71743,129087,143423]),(141,[14462,28798,86079,129087,143423]),(142,[14399,14462,28798,129087,143423]),(149,[14462,28735,28798,43134,114751,143423,172095]),(150,[14399,28798,43134,86079,129087,172095]),(151,[14462,43134,57407,114751,143423,172095]),(156,[28798,43071,43134,57470,129087,172095]),(157,[14462,28735,43134,57470,143423,172095]),(163,[14462,43134,57407,57470,71806,143423,172095]),(165,[14462,43134,71806,86079,143423,172095]),(171,[43134,57407,71806,86142,129087,172095,215103]),(178,[14462,57470,71743,86142,143423,215103,229439]),(183,[43134,86142,114814,172095,215103,229439]),(192,[43134,86142,114814,129150,172095,215103,258111]),(195,[43134,86079,129150,172095,229439,258111]),(198,[86142,114814,129087,129150,143486,215103,258111]),(204,[43071,86142,129150,143486,215103,258111,286783]),(213,[14462,86142,129150,143423,172158,215103,258111,286783]),(228,[43071,86142,143486,172158,215103]),(237,[28735,43134,129150,172095,215166,258111,344127]),(267,[14588,28924,43134,172095,215166,258174,286846,344127]),(271,[14588,28924,57407,215166,229439,286846,344127]),(274,[14588,28924,43260,57470,229502,286846,430143]),(279,[14588,43260,114751,129150,215166,258111,344127,430143]),(288,[43260,57596,71932,86142,215103,258174,430143,458815]),(291,[14588,43134,43260,71932,172095,215166,344127,430143,458815]),(296,[28924,57596,71932,86268,286846,344190,458815]),(309,[43260,86268,114940,129150,258111,344190,430143]),(312,[57596,86142,86268,114940,215103,258174,344190]),(318,[43260,86268,114940,129276,229502,344190,430143,516159]),(327,[14651,43134,71932,129276,143612,172095,215166,344127,458815,516159]),(338,[14651,28924,28987,43323,71743,114940,143612,172284,286846,430206]),(342,[14651,43323,86268,114814,143612,172284,258174,344190,430206]),(345,[28987,43260,43323,57659,86079,129276,172284,430143,430206,516159,573503]),(351,[43323,57659,71995,129276,172284,215166,344127,430206,458878,516159,573503]),(354,[14651,43323,71995,86268,143612,172158,172284,344190,430206,458878]),(358,[14399,14651,57659,71995,86331,143612,215292,229502,458878,573503]),(360,[43323,57596,71995,86331,129276,172284,215292,430206,458878,516159]),(366,[43323,71995,86268,86331,129087,172284,215292,229628,430206,458878]),(372,[43071,43323,86331,115003,172284,215292,229628,258174,430206]),(383,[57659,71932,115003,129339,258300,286783,458815,516222,573503,645183]),(384,[43323,86268,129339,172284,229628,258300,344190,430206,516222,645183]),(386,[28924,71743,71995,115003,129339,143675,258300,286846,458878,516222,645183]),(393,[43260,86079,86331,129339,143675,215292,258300,286972,430143,516222,645183]),(398,[71995,114940,129339,229502,258300,286972,458878,516222,645183]),(402,[14651,86331,129339,143612,172347,215292,258300,286972,516222,645183,688191]),(408,[43323,86142,129339,172284,172347,215103,258300,286972,430206,516222,573566,645183,688191]),(410,[28924,71995,129339,258300,286846,286972,458878,516222,573566,645183]),(426,[28924,43323,129339,172284,215355,258300,286846,344316,430206,516222,573566,645183]),(456,[43323,86142,172284,215103,215355,258363,287035,344316,430206,645246]),(486,[129087,258363,344379,430332,459004,573566,645246,688254,860223]),(492,[215355,258174,344316,344379,430332,459004,688254,860223]),(498,[129339,172158,258300,344379,430332,516222,645183,688254,860223]),(507,[43134,172095,229691,344379,430332,516348,688254,860223]),(516,[14840,43323,172284,215355,344316,430206,459004,516348,917567]),(576,[43323,86520,115192,129528,143864,172284,430206,516348,516411,645372,860286,917630,1032255]),(579,[72184,129528,143864,172347,344379,459067,516411,645372,688191,860223,917630,1032255]),(666,[43638,57974,72310,86520,129339,258300,258552,516222,645183,645435,688443,860286,1032318]),(690,[57974,86520,86646,115318,172158,258552,344568,645435,860286,860412,1032318,1147006]),(696,[43323,43638,86646,115318,129654,172284,229880,344568,430206,688443,860412,1147006,1290303]),(738,[57974,129339,129654,172662,215670,258300,430584,459256,516222,645183,860475,1290303,1376319]),(759,[172347,172662,215670,258678,430584,516600,688191,860475,1032444,1290366,1376319]),(765,[43512,129654,215670,258678,430395,516600,860475,917819,1032444,1290303,1290366,1376319]),(771,[43638,215670,258678,287350,344379,516600,688443,860223,860475,917819,1032444,1290366,1376319]),(774,[86268,172662,230006,258552,258678,287350,344190,430584,516600,645435,1032318,1032444,1290366]),(804,[29302,43071,172662,258678,287224,344694,430584,516600,573944,1032444,1290366,1376382]),(816,[43323,86646,172284,258678,344568,344694,430206,516600,573944,860412,1032444,1147132,1290366,1376382]),(843,[344379,344694,430710,645624,688632,860223,917819,1032507,1376382]),(846,[115318,129087,258678,344694,430710,516600,688632,1032444,1147006,1290366,1376382]),(852,[86646,258678,344568,430710,516600,688632,860412,1032444,1147132,1290366]),(855,[129528,215670,430710,459382,516411,645372,645624,688632,860475,1032255,1032507,1376319]),(858,[129339,172662,258300,344694,430584,430710,459382,516222,645183,688632,1376382]),(870,[258552,344694,430710,459382,645435,688632,1032318,1376382]),(876,[172536,258678,430710,516600,688380,688632,1032444,1147195,1290366]),(888,[86142,215103,344694,430710,459256,516726,688632,1290492,1376382]),(900,[215355,258678,344316,430710,516600,516726,688632,1032444,1290366,1290492]),(912,[86646,344568,430710,516726,574070,688632,860412,1290492,1720383]),(915,[215670,574070,645624,860475,1032507,1147195,1376319,1720383]),(918,[258552,344694,516726,574070,645435,1290492,1376382,1720383]),(927,[129528,516411,516726,645372,860664,1032255,1290492,1376508,1720383]),(930,[172158,287350,430710,516726,574070,688632,860664,1290492,1376508]),(933,[129654,860664,1290303,1376508,1720383]),(939,[43638,645624,688443,860664,1032507,1376508,1720383]),(942,[344694,430332,516726,574070,688254,860664,1290492,1376382,1376508]),(948,[172536,645750,688380,860664,1290555,1376508,1720383]),(954,[172662,430584,516726,645750,860664,918008,1290492,1290555,1376508]),(960,[86646,344568,430710,645750,688632,860412,860664,918008,1290555,1376508,1835071]),(963,[344379,645624,645750,860223,1032507,1290555,1720383,1835071]),(972,[258174,516726,688758,860664,918008,1147132,1290492,1376508,1720446]),(975,[215670,645750,688758,860475,1290555,1376319,1720383,1720446,1835071]),(984,[430710,516348,688632,688758,860664,918008,1376508,1720446]),(990,[258552,574070,645435,645750,688758,1032318,1290555,1376571,1720446])]
private def k9_g2_4 : List (ℕ × List ℕ) := [(176,[129136]),(177,[129136]),(178,[129136]),(179,[129136]),(180,[129136]),(181,[129136]),(183,[129136]),(184,[129136]),(185,[129136]),(187,[129136]),(190,[129136]),(191,[129136]),(193,[129136]),(195,[129136]),(199,[129136]),(205,[129136]),(207,[129136]),(215,[129136]),(220,[129136]),(235,[129136]),(240,[258160]),(243,[258160]),(246,[258160]),(247,[129136,258160]),(255,[129136]),(258,[258160]),(270,[258160]),(382,[258160,516208]),(400,[129360,516208]),(404,[129360,516208]),(409,[129360,516208]),(415,[129136,129360]),(429,[129360,645232]),(431,[129360,645232]),(435,[129360,645232]),(439,[129360,645232]),(444,[129360,516208]),(447,[129360,645232]),(459,[129360,645232]),(463,[129136,258384,645232]),(471,[129360,258384]),(472,[258384,645232]),(478,[258160,258384]),(507,[258384,645232]),(606,[258384,516432]),(624,[129584,516432,1032304]),(639,[129360,129584]),(655,[129136,129584,645456]),(687,[129360,258608,645456]),(822,[258384,516656,1290352]),(844,[516208,516656,1032528]),(876,[516432,645680,1032528]),(1072,[130032,1032752]),(1080,[130032,1032528,1032752]),(1119,[129360,130032]),(1131,[130032,645456]),(1144,[259056,1032752,2064496]),(1200,[1032528,1290800,2064496]),(1206,[259056,1290576,1290800]),(1359,[130032,646128,2064720])]
private def k9_g2_5 : List (ℕ × List ℕ) := [(75,[129031]),(80,[129031]),(82,[129038]),(87,[129038]),(89,[129045]),(90,[129031]),(92,[129038]),(94,[129045]),(96,[129052]),(97,[129038]),(99,[129045]),(100,[129031]),(103,[129059]),(104,[129045]),(106,[129052]),(107,[129038]),(108,[129059]),(110,[129031,129066]),(115,[129031,129066]),(124,[129045,129080]),(129,[129045,129080]),(131,[129052,129087]),(136,[129052,129087]),(138,[129059,129094,258055]),(143,[129059,129094,258055]),(148,[129094,258055]),(150,[129031,129066,258062]),(152,[129108,258069]),(153,[129094,258055]),(157,[129038,129108,258069]),(159,[129080,258076]),(160,[129031,258062]),(162,[129108,258069]),(164,[129045,129080,258076]),(167,[129038,129108,258069]),(171,[129052,129087,258083]),(173,[129094,129129,258055,258090]),(174,[129045,258076]),(178,[129059,129094,129129,258055,258090]),(180,[129136,258062]),(183,[129129,258090]),(185,[129066,129136,258062]),(187,[129108,258069,258104]),(192,[129108,258069,258104]),(199,[129080,129150,258076,258111]),(204,[129045,129150,258111]),(207,[129108,258069]),(208,[129129,129164,258090]),(209,[129080,129150,258111]),(213,[129094,129129,129164,258055,258090]),(220,[129136,258062,258132]),(237,[129038,129108,258069]),(248,[129129,129164,258090,258160]),(251,[129052,129192,258083,258153]),(253,[129094,258055,258160]),(258,[129059,129129,258090,258160]),(267,[129108,258069,258174]),(271,[129052,129192,258153,258188,516110]),(276,[129192,258118,258153,258188,516110]),(278,[129059,129234,258160,516117]),(279,[129080,129150,258111,516103]),(283,[129164,129234,258160,516117]),(286,[129087,258118,258188,516110]),(288,[129129,129234,258090,516117]),(293,[129094,129164,129234,258055,516117]),(309,[129150,258111,258216,516138]),(313,[129094,129234,258055,516117,516152]),(318,[129234,258160,516117,516152]),(320,[129276,258062,516124,516159]),(324,[129045,258216,516138]),(327,[129108,258069,516131,516166,645127]),(332,[258174,516131,516166,645127]),(342,[258104,258174,516166,645127]),(346,[258188,258258,516110,516180,645141]),(348,[129129,129304,258090,516152,645148]),(351,[129192,258153,258258,516180,645141]),(353,[129234,129304,516117,516152,645148]),(356,[258118,258188,258258,516110,516180,645141]),(362,[258104,516166,516201,645127,645162]),(363,[129164,129234,129304,516117,645148]),(369,[129150,258111,516208,645134]),(376,[258118,258258,516180,645141,645176]),(383,[129164,129304,129339,258300,516222,645148,645183]),(387,[129108,258069,516201,645162]),(388,[129304,129339,258300,516152,516222,645148,645183]),(393,[129234,129339,258300,516117,516222,645183]),(398,[129339,258160,258300,516152,516222,645183]),(408,[129129,129339,258090,258300,516222,645183]),(412,[258174,516166,516236,645127]),(414,[129360,258216,516138,645204]),(418,[129339,258160,258300,516222,645183]),(419,[129360,516103,645134,645204]),(423,[129304,129339,258300,516222,645148,645183]),(426,[258188,258258,258328,516110,516180,645141]),(429,[129150,129360,258111,645204]),(430,[129031,516264,645155,645190,645225]),(438,[129339,258300,516222,645183]),(444,[129045,129360,516208,645204]),(446,[258188,258328,258363,516110,645246]),(456,[258258,258363,516180,645141,645246]),(465,[129066,516264,645190,645225,645260]),(468,[129339,258300,516152,516222,645183]),(498,[129339,129444,258300,516222,645183,645288]),(528,[129129,129444,258090,645288,1032206]),(538,[129339,258300,516222,645183,1032206])]
private def k9_g2_6 : List (ℕ × List ℕ) := [(180,[129136]),(185,[129136]),(190,[129136]),(195,[129136]),(205,[129136]),(215,[129136]),(220,[129136]),(235,[129136]),(243,[258160]),(248,[258160]),(253,[258160]),(255,[129136]),(258,[258160]),(265,[129136]),(268,[258160]),(278,[258160]),(283,[258160]),(295,[129136]),(298,[258160]),(318,[258160]),(328,[258160]),(355,[129136]),(358,[258160]),(369,[516208]),(404,[129360,516208]),(409,[129360,516208]),(429,[129360]),(439,[129360]),(444,[129360,516208]),(447,[645232]),(454,[516208]),(467,[258384,645232]),(472,[258384,645232]),(492,[258384]),(507,[258384,645232]),(598,[258160,516432])]
private def k9_g2_7 : List (ℕ × List ℕ) := [(102,[129031]),(130,[129059]),(165,[129094,258055]),(179,[129108,258069]),(200,[129129,258090]),(221,[129150,258111]),(229,[129094,258055]),(243,[129108,258069]),(263,[129192,258153]),(264,[129129,258090]),(285,[129150,258111]),(298,[258188,516110]),(305,[129234,516117]),(307,[129108,258069]),(327,[129192,258153]),(354,[516166,645127]),(362,[258188,516110]),(368,[258258,516180,645141]),(369,[129234,516117]),(375,[129304,645148]),(390,[258216,516138]),(410,[129339,258300,516222,645183]),(411,[129276,516159]),(432,[258258,516180,645141]),(435,[129108,258069]),(474,[129339,258300,516222,645183]),(538,[129339,258300,516222,645183]),(564,[129045,516376,1032220]),(599,[129080,129528,516411,645372,1032255]),(662,[258104,258552,645435,1032318]),(663,[129528,516411,645372,1032255]),(666,[129339,258300,516222,645183]),(727,[129528,516411,645372,1032255]),(746,[258188,516110,1032402,1290324]),(788,[258678,516152,516600,1032444,1290366]),(816,[258258,516180,645141,1032472]),(858,[129339,258300,516222,645183]),(1047,[129528,516411,645372,1032255,2064391]),(1068,[516432,1032276,2064412]),(1110,[258552,645435,1032318,2064454]),(1124,[516936,1032332,1290254,2064468]),(1166,[258608,259056,1032822,1290296,1290744,2064510]),(1355,[130284,645680,646128,2064699,2580543]),(1419,[130284,646128,2064699,2580543]),(1420,[517104,1290870,2064636])]
private def k9_g2_8 : List (ℕ × List ℕ) := [(130,[129059]),(165,[129094]),(193,[258083]),(194,[129059]),(200,[129129]),(228,[258118]),(229,[129094]),(235,[129164]),(257,[258083]),(258,[129059]),(263,[258153]),(264,[129129]),(292,[258118]),(293,[129094]),(298,[258188]),(305,[129234]),(321,[258083]),(327,[258153]),(354,[516166]),(356,[258118]),(362,[258188]),(363,[129164]),(369,[129234]),(375,[129304]),(382,[645155]),(386,[129059]),(417,[645190]),(418,[516166]),(426,[258188]),(432,[258258]),(438,[258328]),(447,[516131]),(453,[516201]),(456,[129129]),(474,[129339]),(484,[258118]),(510,[645155]),(552,[516236]),(561,[129234]),(578,[129059,258468]),(641,[258083,1032297]),(676,[258118,1032332]),(746,[258188,1032402]),(767,[516131,645540,1290345])]
private def k9_req_0 : Fin 9 → ℕ := ![7,7,9,16,1,9,1,7,63]
private def k9_opt_0 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 7 9 k9_req_0 k9_g0_0 k9_g1_6 k9_g2_0 [(7,[154692,165427]),(9,[164402,148556]),(10,[170511,159285]),(11,[149573,142432,164394,104044,135780,145500]),(16,[148548,157747]),(20,[157741,100460,101482]),(24,[100458,142428]),(26,[97899]),(29,[96362]),(30,[160271]),(32,[97897]),(37,[144963,93802]),(40,[150031]),(41,[142404]),(44,[90730,127579,132692,137290]),(49,[132676]),(50,[132675,127566,85613]),(51,[137267]),(58,[142346]),(59,[113250,112739,130602]),(61,[105063,109667]),(65,[107106]),(67,[114267]),(78,[97883]),(81,[100944]),(82,[105028]),(83,[94811,109624]),(85,[100938]),(87,[109612]),(88,[100419,97866]),(89,[101437]),(95,[83044]),(97,[88142,95274,77923,81506,90691]),(98,[78946]),(104,[85595]),(106,[83035]),(107,[81499,86606]),(109,[83028,72284]),(113,[64603,85576,86083,81998]),(117,[78410]),(118,[83011,73294,81989]),(119,[81475,85565,70734,66640,73290,38499,36452]),(121,[66638,77891,75844]),(122,[85557,69706,66126,76867,83007]),(124,[78909,65608]),(125,[85546,66629,80440,65607,68675,64584,63561,46683]),(127,[63556,64579,82989]),(129,[82986]),(133,[50254,57923,75308,64573,77866,66617,63551,67128,78377,64062,73264,66106,77355,83490,69173,68662,78888,38494,52298,51277,60481,41051]),(135,[72237,69682,73258,38491,50250]),(140,[82963]),(141,[64554,82954]),(143,[47171,25179]),(144,[80397,60461,61994,78353,71198,77843,81418,36436,46659,52285,17502,21595,19548]),(145,[78861,19547]),(146,[66590]),(148,[38478,63522,72211,33872,74253,54322,57898]),(150,[33870,78341,70159,72202,38474,50739]),(152,[63503]),(154,[17486,65540,40510,60426,31299,27207]),(155,[27717]),(156,[24644,38461,40504,17482,26179,14924,13390]),(157,[50206]),(159,[19523,17477]),(162,[40493,27197,38962]),(165,[36397,38442]),(167,[27699,35372]),(168,[27698,33834,17469,24627]),(174,[24108,38943,44557,26154,25643]),(175,[38430,17459,23596]),(176,[16947,25130,20018]),(180,[17964,19498,17453,11315]),(184,[27678,38927,14380]),(185,[27677,25121,36371,26654,24610,13868]),(188,[36362,22047,22558,35341,11305]),(191,[27151,17438]),(192,[16414]),(194,[25615,16924,27149]),(196,[23055,33797,24077]),(197,[22031,24586,25097,12318]),(201,[16911,19466,18445]),(202,[17933,25094,26117,14867]),(209,[14853])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_0 : checkCertOption 262144 1680 10081 k9_opt_0 = true := by decide +kernel
private theorem k9_cert_0 : ∀ B, 1680 ≤ B → B < 11761 → HasMomentWitness 9 1680 k9_req_0 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_0
private def k9_req_1 : Fin 9 → ℕ := ![7,7,9,1,1,9,32,7,63]
private def k9_opt_1 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 8 6 k9_req_1 k9_g0_0 k9_g1_0 k9_g2_7 [(6,[21632]),(10,[22607,22096]),(11,[22090]),(13,[22084]),(26,[21583]),(33,[21552]),(37,[21529]),(48,[21095,20605]),(57,[19069]),(59,[20050,21020]),(65,[19530]),(67,[19018]),(69,[19007]),(72,[18971]),(79,[17532]),(81,[18023]),(86,[17021]),(88,[18462]),(91,[17480,14982]),(96,[16447]),(100,[15954]),(104,[15417]),(107,[14876]),(108,[14413,12935]),(109,[14403]),(111,[14399]),(112,[14387]),(113,[12921,13896]),(117,[10886]),(122,[13354]),(125,[12876]),(127,[12866]),(131,[12848]),(133,[12836,11852,10845]),(135,[10837,12824,12351]),(137,[10834]),(141,[4743]),(143,[10807]),(144,[8789,11800,9300,9807,5247,4740,8281]),(146,[10784]),(147,[10782,8776]),(148,[10780,8774,9791,7762,11291,4736,9285,10288]),(149,[10771]),(150,[10768,4729,7752]),(154,[7225,7710,3697]),(156,[5204,6211]),(157,[6719,5704]),(159,[5189]),(162,[5180,4687]),(164,[4684]),(167,[4159,2151]),(168,[3658,4662]),(174,[3641,1133,4644,3143,2637,2141]),(175,[3141]),(178,[1125]),(180,[2128]),(184,[2120,2611]),(185,[3611,2118]),(187,[1616]),(188,[1112,3101]),(189,[1110]),(190,[1603,1103]),(192,[1599]),(194,[1098]),(195,[1096]),(196,[1091,2080,1589]),(197,[2078,1587]),(198,[1087,2076]),(200,[1077]),(201,[1075,2064]),(202,[1571,1073,594]),(203,[1072]),(204,[1563]),(205,[1562]),(206,[1561]),(207,[1054]),(208,[1045,82])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_1 : checkCertOption 262144 1680 10081 k9_opt_1 = true := by decide +kernel
private theorem k9_cert_1 : ∀ B, 1680 ≤ B → B < 11761 → HasMomentWitness 9 1680 k9_req_1 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_1
private def k9_req_2 : Fin 9 → ℕ := ![7,7,9,1,64,9,1,7,63]
private def k9_opt_2 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 6 9 k9_req_2 k9_g0_0 k9_g1_4 k9_g2_0 [(0,[164373,160279]),(2,[152606]),(4,[159253]),(5,[109609,154648,160275]),(7,[166414,154135,160271]),(8,[157713,157202]),(9,[150040]),(10,[148507,153621,162318]),(11,[119333,154131,148504,137251,115751,110632,104489,145952]),(12,[160270]),(18,[102953]),(20,[101417]),(21,[164871]),(22,[100905]),(27,[132642]),(29,[142368,96297]),(30,[145435]),(37,[93737,145427]),(38,[142363]),(39,[148487,140315,144405,137246,142359,141848]),(40,[137245]),(44,[90665,137752,132639]),(45,[131614]),(47,[101413,136723]),(50,[102948]),(53,[96293]),(54,[127509]),(60,[82985,90661]),(61,[81961]),(64,[119326]),(65,[76329,89125]),(66,[72233]),(68,[68649]),(70,[61481]),(73,[52777]),(74,[99874,50217]),(75,[98850,85542]),(76,[85029]),(78,[36393,72229]),(79,[78884]),(80,[100894]),(81,[74276,66597]),(82,[100382,103451]),(83,[25129,64037]),(84,[63525]),(90,[97813]),(95,[85539]),(97,[81443,85026]),(98,[78883,25125]),(110,[85532]),(111,[63521]),(113,[78366,80413]),(115,[81947,78876]),(116,[82968]),(117,[69662,63520,80919]),(118,[69150,77339,71709]),(119,[82963,60448,67101,65054,45602]),(120,[80917]),(121,[78357,72216,70171]),(122,[77845,61982,72215,82959,87050,80404,69658]),(123,[65563]),(124,[64024,70165]),(125,[63511,69141,72211,83470,55838,66582]),(126,[82958,61467]),(127,[60440]),(129,[63509,58904]),(131,[60949,51229]),(133,[47133,60435,58389,63503,78347,61457,75788,53783,52761]),(134,[52760]),(135,[77322,83463,55829,49691,51736]),(136,[82951]),(140,[63502]),(141,[75783,60942,36384,68106]),(144,[40477,36383,39454,48147]),(145,[44056]),(146,[61450,68615,33822]),(147,[67591,32798]),(148,[59914,32286,35357,28703]),(149,[40472]),(150,[63495,26654,19488,57354]),(153,[22043]),(154,[36371,11294,32277,24599,14365]),(155,[47114,31253]),(156,[16923,19480,26645,11292,31251,33296]),(157,[19479,26133]),(158,[12827]),(159,[25105,13336,20501]),(160,[19989,12824]),(161,[17429]),(162,[16917,9752]),(163,[16405]),(164,[19475]),(165,[11285,16912,5147,32270,6680]),(167,[10261]),(168,[26638,3608,7701]),(172,[24590,35850]),(174,[30730,24588,20494,26635]),(175,[19470,29706]),(176,[18958]),(177,[16398]),(178,[25610]),(179,[25098,36359]),(180,[23562,34823,533,17421]),(181,[11278,32263]),(184,[19978,30215,32773,16395]),(185,[18954,36355]),(186,[27143,17418]),(187,[25607]),(188,[24583,15370,11275,26629,27652]),(189,[23559,25605]),(190,[16905]),(191,[19463,9738]),(192,[3086,8714]),(193,[18439]),(194,[16904]),(195,[16903]),(196,[17413,16902,23042]),(197,[14855,16389,22018,3084,4619,7178,17412]),(198,[19459]),(199,[13319]),(201,[11269,16898,22016,9223]),(202,[2570,19457])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_2 : checkCertOption 262144 1680 10081 k9_opt_2 = true := by decide +kernel
private theorem k9_cert_2 : ∀ B, 1680 ≤ B → B < 11761 → HasMomentWitness 9 1680 k9_req_2 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_2
private def k9_req_3 : Fin 9 → ℕ := ![35,7,9,16,1,45,1,7,63]
private def k9_opt_3 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 6 9 k9_req_3 k9_g0_5 k9_g1_7 k9_g2_0 [(0,[159774]),(1,[164379,164890]),(2,[139827,157725,163866,156702,154656]),(3,[163354]),(4,[163351]),(5,[154654]),(6,[160282,159259,168464,165396]),(7,[161303]),(8,[154142,169485,159767]),(9,[150558,165392,155675,156698,170503,169992,158231,151581,167437,166926,157721]),(10,[135731,149533,145447,160275]),(11,[154650]),(12,[154647,162832]),(13,[148510,165389]),(14,[154138,105020,161296,137264,133171,153627,157716,133682,164366,168968,147997]),(15,[99902,147486,163341,165387]),(16,[143400,150554,127541,131123,100925,143911,146466,139820,155665,152087,161805,164874]),(17,[157712,166408,167943]),(18,[149527,165896]),(19,[148503]),(20,[156173]),(21,[100924,162312,127538,147482,127027]),(22,[145950,154637,132655,107067,157707,153104,160776,156172]),(23,[160264]),(24,[158728,149520,160263]),(25,[157192]),(26,[155144,146967,154122]),(27,[145438,135721,149517]),(28,[145946,95804,145436]),(29,[154120,154631,149004]),(30,[151048]),(31,[149512]),(32,[145434]),(33,[142366]),(34,[144922]),(35,[137250]),(36,[139806]),(37,[144411]),(38,[142875]),(39,[121907,96315]),(40,[142362]),(41,[136734]),(42,[140311]),(43,[135710]),(44,[119347]),(45,[137243,143376,133150]),(46,[136730,88124,112184,132636,132126,118835,142863]),(47,[109113,119344,142350,138768]),(48,[130078,142349]),(49,[144904]),(50,[116787,137233]),(51,[132635]),(52,[130074]),(53,[113715]),(54,[113203]),(55,[113202,126490]),(56,[83006,102456,112689,101433,109109]),(57,[132621]),(58,[111155]),(59,[108596,131597]),(60,[108083]),(61,[132616]),(62,[106547,116265]),(63,[106546,111664]),(64,[97848]),(65,[83004,110640]),(66,[105523]),(67,[101429]),(68,[101428]),(69,[99894]),(70,[112681]),(71,[98868]),(72,[97844]),(73,[100911]),(74,[65595]),(75,[91187,94254,113174,98855]),(76,[94761,92207]),(77,[90672,108058,113167,107035,99365,69690,101922]),(78,[100898]),(79,[99362]),(80,[92713]),(81,[97827,104983,98338,92712]),(82,[79928]),(83,[77880,97821,90152]),(84,[99867]),(85,[80439]),(86,[81969]),(87,[80947]),(88,[97293,85550]),(89,[72755,74289,89630]),(90,[64563]),(91,[92688]),(92,[73262,60467]),(93,[80424,54835]),(94,[76841]),(95,[71721,48179]),(96,[70185,26680]),(97,[69672,26168]),(98,[85534,44595]),(99,[84510,71717,49199,63526]),(100,[82974,57897,42035]),(101,[78878,36403]),(102,[74270,83482,51241,31283]),(103,[82970,30259,58917,50728,82459,73758,74781,65058,32817,31282]),(104,[23091]),(105,[77338,66590,75803,79383,67101,21043,38447,81430,53285]),(106,[69146]),(107,[25135]),(108,[39977,77328,56350,63514,67094,49186,56861,64536,21550,51233,6707,63003,38442,27693,33835]),(109,[82952,70672]),(110,[51230]),(111,[27177]),(112,[78856,22057]),(113,[19497]),(114,[65549,18473,46110]),(115,[16937,17448]),(116,[51226]),(117,[45598,50714,64013,63502,17447,77319,49691,52758,16424,32293]),(118,[47642,12841,38434,27685]),(119,[40478]),(120,[45594,52240,52751,40476,18469]),(121,[36382,60936,50704,24098,43546,17444]),(122,[28190]),(123,[27166]),(124,[27677,48653,39963]),(125,[40471,25630,38939]),(126,[23070,38935,37402,35867,53256,40470]),(127,[22046,36378,52744,45584,35355,11298]),(128,[17950]),(129,[16926]),(130,[17437,31767]),(131,[16925,27675,29210]),(132,[25626,27671,24603,44045,13342,14365,27160,38929,50695,41488,31254]),(133,[27159,12830,24091]),(134,[22042]),(135,[22039]),(136,[16923]),(137,[33808]),(138,[39949,17943,33296,15387,45064,27665,15898,17432,24596,26131,4639,6174]),(139,[16919,38925,44552,14363]),(140,[40459,37901,12827,19477]),(141,[13850,22036]),(142,[36877,29712,13338,11803,15383,36366,17942,4637,39948]),(143,[11799]),(144,[25616,42504,38922,1566,9242,19986,35852,19475,14358,37899,8219]),(145,[27149]),(146,[38920,19984]),(147,[25101]),(148,[16912]),(149,[34312,3098]),(150,[31240,36359,1562,13328,4630]),(151,[16909]),(152,[24584]),(153,[23560,11789,15372,11278]),(154,[22024,15371,10765]),(155,[21512,26119,14859,6672,13324]),(156,[25607,9741,12812]),(157,[18440,23047,12810,9740]),(158,[17928,22023,11786,4623,36352,10763,29700,4112,17417,23046,32770,35841,23557]),(159,[16904]),(160,[5133]),(161,[12808,16903]),(162,[11784,16902,25091,4109]),(163,[11272]),(164,[2061,13319,1550])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_3 : checkCertOption 262144 1680 10081 k9_opt_3 = true := by decide +kernel
private theorem k9_cert_3 : ∀ B, 1680 ≤ B → B < 11761 → HasMomentWitness 9 1680 k9_req_3 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_3
private def k9_req_4 : Fin 9 → ℕ := ![7,7,45,16,1,9,1,35,63]
private def k9_opt_4 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 7 8 k9_req_4 k9_g0_1 k9_g1_6 k9_g2_2 [(0,[96837,102445]),(1,[94789,95812,100914,101932]),(2,[103966]),(3,[100906]),(4,[100396,103454]),(6,[93764,102942,104463,96319]),(7,[95293]),(10,[97842]),(11,[95285,96819]),(12,[96307]),(13,[94771,89179,100889]),(14,[97834]),(15,[91726,95282]),(16,[96812,102409]),(17,[92228,95789,94766,96811,100881,90197]),(18,[94764,99870,100879]),(19,[88667,95274,87644,92733,94763,80482,100877,87134]),(20,[90190,91205,97310,96801]),(21,[85595,94250]),(22,[92722]),(23,[87637,98319]),(24,[97805,90184,83549]),(25,[87630,83035,89667,95242]),(26,[83534]),(30,[75355,74334,74844,78917,83512]),(31,[73308,77892,88604,89105,76885]),(32,[72795,80445,84010]),(33,[83500,75351,86556]),(34,[76878,74836,88079,79923,82476,78397]),(35,[80434]),(36,[78899,72277,73300,68705,86541,80940,86031,81451]),(37,[66151]),(38,[74828]),(39,[75336,74314,73292,72270,83476,84490]),(40,[74820]),(41,[79390,43626,63591,72776]),(42,[73284]),(43,[83461,68190]),(44,[60520,65122]),(46,[66144]),(51,[75277,70186,26218]),(52,[67140,71695]),(53,[66124,70687]),(54,[63556,57435]),(55,[55390,52834]),(57,[54366]),(58,[59453,53851]),(59,[62002,65055,59447,62508,63018]),(61,[58933]),(62,[52315]),(65,[61470,44132,56888,47202,41574]),(68,[56876,41571]),(69,[59405,50779]),(74,[47195,50259]),(76,[49232,44123,26215]),(78,[49226]),(79,[47182]),(80,[37979]),(81,[35419,41048]),(82,[42064]),(83,[47176,50238,43598,44107,49216,46665,41553,26721]),(85,[42058]),(86,[44611,41546,35410,32853,11368]),(87,[37966]),(88,[47165,44097,48691,37965,26207,17507,33360,43075]),(89,[35406,41541]),(90,[41538,44095,35914,51230,47157,49193,32846,40515,13925]),(91,[28757,33861,30286,21088]),(92,[47146,42040,41531,46124,26201,49694,30793,25179,32327]),(94,[44074,41523,44585,37950]),(96,[26190,44578,41513,35381,37427,17502,33848,27722,30783,41003,44067,32826,34359,47129,21595,33337,29255,45087,24149,22618]),(98,[37930]),(99,[35370,33836]),(100,[44045]),(101,[44042,18517,42004,21075,17494]),(102,[35358,40975,44549,36380,33825,35869,17488,21582,27705]),(103,[28725]),(104,[18510,26170,13909,39439,12376,26681]),(105,[37391,30748,25653,41478]),(106,[36367,41477,17482,26675,37901,35345,22595,26164,27696,38410,38921,21576,25149]),(107,[10832]),(108,[13902]),(109,[30735,24629,10831,23610,26667,11854,27177]),(110,[35845]),(111,[28700,11337,21054,17472,30221,26149,35329,6224,21565,25130,13894,15937,13383,22582]),(112,[13892]),(113,[26142,29199,18490,19001,17467]),(114,[17970,21037,26639,24606,7748,12351,25617,15411,13373,13884,6215,22059]),(115,[25615,13882,11327,17456,26126,18990,24604,6213,14901,20012,21546,24094]),(116,[11325,18477,17454]),(117,[10808]),(118,[11317]),(119,[10803,13873]),(121,[13869,11314]),(122,[10796,18462,23055,12331,18973,17951,13863,23561,6201,5179,12841,16418,16929,22547,19484,67,15907,10287,2113]),(124,[10793]),(125,[6195,13861,14880]),(126,[5171,14878,13860,17942,18453,20497,7729,2109,4149,7218]),(127,[18959,17937,7725]),(128,[13854,17935,12321,11299,21001,17424,18446,23044,5168,16403,6190,13343,14364,573,6700,8746]),(129,[11295,12317,5164]),(130,[11292,10781,5163,16906,6184,7718,12315]),(131,[9759,5161,14865,22021,13848,14358,17416,18439,3122]),(133,[17413,13327,12306,20994,10772,14349]),(134,[12303,11281,13836,10770,13325,16389,9750,8734,8223]),(135,[11279,7710,10768,6177]),(136,[11277,12298]),(137,[11274,9743,6173,10763,13831,554,7706,4642,5663,12808]),(138,[5149,9741]),(140,[12294,12805,13827,14849,13316,9231,2594,6167,1061]),(141,[11269,7695,6163]),(142,[6159,10245,5138]),(143,[11265]),(147,[7684,1555,3594]),(148,[6148,11264])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_4 : checkCertOption 262144 1680 10081 k9_opt_4 = true := by decide +kernel
private theorem k9_cert_4 : ∀ B, 1680 ≤ B → B < 11761 → HasMomentWitness 9 1680 k9_req_4 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_4
private def k9_req_5 : Fin 9 → ℕ := ![7,7,9,1,1,144,1,7,63]
private def k9_opt_5 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 6 9 k9_req_5 k9_g0_0 k9_g1_2 k9_g2_0 [(5,[109627]),(8,[166416,113203,112695]),(10,[165384,164366]),(11,[164359,157730,162320]),(14,[109623,160272]),(18,[157717]),(20,[157709]),(21,[157704]),(22,[100923]),(31,[100920]),(34,[94779]),(37,[145951,145449]),(39,[97844]),(43,[94774]),(44,[139821,144927]),(46,[88635,92725]),(47,[142866,143373]),(50,[91187,142343,132653]),(55,[135698,87610]),(63,[80955]),(73,[65590]),(79,[113170]),(81,[112658]),(88,[100397]),(92,[96301]),(94,[97827]),(95,[97810,95771,95263]),(97,[90669,94736,93218,95239]),(98,[94727,94226,92706]),(113,[85551]),(118,[82989]),(119,[81453,86546,82985,85540]),(121,[85535]),(124,[80418,78884,65583]),(125,[85511,83986,72233,78371]),(127,[82957]),(131,[78864,72223,78353]),(133,[66594,74256,75276,68639,78341,64548,77320,73234,78852,70683,77831,76809,60457,57901,71705,69660]),(135,[72205,71696,64543]),(138,[67088]),(140,[65552,63510,64530,66573,60447]),(141,[65540,61970,63499]),(143,[61458,63496]),(144,[58898,60429,59408,61959,46637,52260,55327,62470]),(148,[50210,56336,52251,57863]),(149,[47138]),(150,[52752,50203,52242,48159,51225]),(152,[47122]),(154,[36393,46599,31277,43039,44569]),(156,[44560,44050,38436]),(159,[36383,33826,19501]),(162,[40461]),(164,[38418,39952,33819]),(165,[36365,33810]),(167,[24607]),(168,[27668,19490,29712,33799,25113]),(172,[27152,19487,27663,17442]),(174,[23056,17435,25608,24076,27140,21522,23566,26119,13346]),(175,[22032,25096,19478,25606,3117]),(176,[22031,25095]),(177,[22024,17428,19982,11295,16917]),(179,[17936]),(180,[17421,16910,17932,19463,19974]),(181,[16904]),(184,[11282,12816]),(185,[11792,16898,12814,14857,11281,15368,13325,12303,13836,5666,6687,3109]),(187,[12805]),(188,[11269,3615,4636,1059]),(190,[4628]),(191,[4626]),(192,[5136,4625,3094]),(194,[5134,3602]),(196,[3085,4615,5126,2066]),(197,[4613,1042,3083,5124]),(198,[3081]),(201,[1029,12]),(202,[521])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_5 : checkCertOption 262144 1680 10081 k9_opt_5 = true := by decide +kernel
private theorem k9_cert_5 : ∀ B, 1680 ≤ B → B < 11761 → HasMomentWitness 9 1680 k9_req_5 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_5
private def k9_req_6 : Fin 9 → ℕ := ![7,7,9,1,1,9,1,112,63]
private def k9_opt_6 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 8 6 k9_req_6 k9_g0_0 k9_g1_0 k9_g2_4 [(29,[30271]),(50,[29768,27270]),(52,[29247]),(55,[29726,27254]),(56,[28748,25742]),(59,[27722,28223]),(60,[27222]),(62,[27212]),(63,[26706]),(65,[27199]),(71,[26247]),(74,[26233]),(75,[25223]),(76,[25221,26225]),(77,[25213]),(79,[25195]),(86,[25670]),(89,[25136]),(92,[25124]),(93,[25115]),(97,[24660,22653]),(98,[23153]),(99,[24650]),(100,[24639,23143]),(101,[24138]),(102,[24132]),(103,[24131]),(104,[23130]),(105,[24127]),(106,[23116,23615]),(107,[23106]),(108,[23094,24087]),(109,[23082,23579,22588]),(113,[18564]),(114,[20095]),(115,[20089]),(117,[14983]),(119,[22100]),(122,[13958,21598,20067,14465]),(125,[16485,20559,21070,18527]),(126,[20052,13949]),(128,[20042]),(130,[20031]),(131,[20027,19519]),(132,[20019]),(133,[19007,18498,20015,16463,17482,21536,17991,16973,20519]),(135,[17471,20003,20507,18486,16453,16963,18995]),(136,[20001]),(139,[19989]),(140,[19985]),(141,[14912,14404]),(142,[13906,15923]),(144,[16411,14900,16921,17429,14392,13897,15407,19970,12934,13442]),(145,[13892]),(146,[13884,15899,11909]),(147,[15897]),(148,[13880,15895,13437]),(150,[14362,12925,13430]),(151,[11901]),(152,[11895]),(154,[2183,12903,11375,10355]),(155,[11885]),(156,[11367]),(157,[11877]),(159,[13394]),(162,[11867,637,3193]),(164,[12882,2169]),(165,[11857,11346]),(166,[11855]),(167,[11853]),(168,[11847,12351,11336,2159]),(169,[11846]),(170,[11845]),(171,[11843]),(172,[11841]),(173,[11839]),(174,[11829,10300,613,11318,9294,102]),(175,[11827,9791,9292]),(179,[11815,7252]),(180,[11811,12315,8771,6740]),(182,[11804]),(183,[11803]),(184,[11801,4180]),(185,[11799,8255,10779,6730,3156,2134,8759,5198]),(187,[594]),(188,[6719,2124,11788,5699,591,3146,1102,8243,80,4679,5188]),(190,[3135]),(191,[2623]),(192,[1599,8731,66,4153]),(194,[575]),(196,[7707,1078,567,2100]),(197,[54,1076,7705]),(200,[5659]),(201,[2084,3616]),(202,[4635,3614,1060,5144,6165,2593,5655]),(203,[3102]),(206,[539,28])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_6 : checkCertOption 262144 1680 8401 k9_opt_6 = true := by decide +kernel
private theorem k9_cert_6 : ∀ B, 1680 ≤ B → B < 10081 → HasMomentWitness 9 1680 k9_req_6 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_6
private def k9_req_7 : Fin 9 → ℕ := ![7,7,45,1,1,144,1,35,63]
private def k9_opt_7 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 6 8 k9_req_7 k9_g0_1 k9_g1_2 k9_g2_2 [(0,[95279]),(2,[66618,101893,100878,96810,99363,101384]),(3,[96297]),(5,[98847]),(7,[99853]),(8,[96290]),(9,[94754,99846]),(10,[98832]),(11,[97809]),(12,[97806]),(13,[66099,65080,65590,98311,98821]),(14,[96786]),(15,[96783,95252]),(16,[94738,96271,96780]),(17,[96776,95246,94735,95757]),(19,[64054,94728,95239,96260,92708,94235,95750,93219,96769]),(20,[93709]),(21,[59449,94215]),(22,[93202]),(23,[93193]),(24,[59447,60470,90159,93186]),(25,[90658,89645]),(26,[87593,88615]),(27,[88611,90120]),(28,[54838,89106]),(29,[87579]),(30,[85005]),(31,[52788,83982]),(32,[83474,80420,83975]),(33,[83468,79906]),(34,[50235,78882,81933]),(35,[80404]),(36,[80398,79887,77347,80908,81416]),(41,[43579]),(44,[75300,74279,75810,76827]),(45,[75294]),(46,[44088,73762,76301]),(47,[75284]),(48,[70697]),(49,[41526]),(50,[73222,71195]),(51,[70660,69640]),(52,[29240,69133]),(54,[67589]),(55,[65570]),(56,[66054]),(57,[64018,64528]),(58,[60962]),(59,[61467,59935,59424]),(63,[60424]),(64,[55341]),(65,[57874,58377]),(69,[55314,54811,56331,55821]),(70,[56328]),(76,[53256,51746]),(78,[49201,51730]),(83,[47151,51227]),(84,[49186]),(86,[44589,48674,41521,49180,26674]),(88,[49170,44073,47140,48159]),(89,[49167]),(90,[47643,47134,48655,44581,42537,49157,41516]),(91,[42018,46095,44057]),(92,[47111,41507,44566,43547,46092,45584,34861,44055]),(93,[44043,43537,34345,41500,44553]),(94,[43533,44039,44549,41498]),(95,[41490]),(96,[41477,40968,33314,35358,34847,37913,39952,34336,36891,40457,27697]),(97,[35858,35348,37902]),(98,[37384]),(99,[35335]),(100,[32774]),(101,[30731,31241,26155,26666,31752]),(102,[27682]),(104,[29712,26658,28697]),(105,[28689,28178,29701]),(106,[28686,26139,27666,28176,26650,29188,22573,21551]),(111,[24590,17447,22559,15913,21540]),(114,[21005,17940]),(115,[17426,18959]),(122,[12296,10764,11275,10256,6178])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_7 : checkCertOption 262144 3360 8401 k9_opt_7 = true := by decide +kernel
private theorem k9_cert_7 : ∀ B, 3360 ≤ B → B < 11761 → HasMomentWitness 9 1680 k9_req_7 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_7
private def k9_req_8 : Fin 9 → ℕ := ![7,112,9,1,1,9,1,7,63]
private def k9_opt_8 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 5 8 9 k9_req_8 k9_g0_4 k9_g1_0 k9_g2_0 [(0,[131206]),(1,[144968]),(2,[131709]),(3,[142418]),(4,[142406,145436,139856,141896,135782,139346,144936,140876,144436]),(5,[142405,145435]),(6,[142399,139850]),(7,[128125,142398,139849,140870]),(8,[142368,137284,138300]),(9,[142363,137279]),(10,[139802,134727]),(11,[135739]),(12,[132671]),(13,[123474]),(14,[119399,122952]),(15,[121415,121924,119891,114813,123930,122430,116847,118370,124439]),(16,[109693,110201,115290,120347]),(17,[119329,116300,115284,115791,106623,105093,108665,106112,119829]),(18,[108607,97917]),(19,[96893]),(20,[97899]),(21,[90758,83085,99924]),(22,[94271,92756]),(23,[92735,91730]),(24,[91163,88639])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_8 : checkCertOption 262144 5040 5041 k9_opt_8 = true := by decide +kernel
private theorem k9_cert_8 : ∀ B, 5040 ≤ B → B < 10081 → HasMomentWitness 9 1680 k9_req_8 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_8
private def k9_req_9 : Fin 9 → ℕ := ![7,7,45,1,1,9,32,35,63]
private def k9_opt_9 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 8 6 k9_req_9 k9_g0_1 k9_g1_0 k9_g2_8 [(55,[22140]),(58,[21606]),(60,[22100]),(61,[22096]),(65,[22053]),(66,[22047]),(67,[21090]),(68,[20102,20589]),(69,[21523,20582]),(70,[21075]),(71,[21064]),(72,[21046]),(73,[20560]),(74,[20082,20557,21036]),(75,[21022]),(76,[20070,21018]),(77,[20066]),(81,[20040]),(83,[20026,19026,19530]),(86,[19998]),(88,[19984,14461,18514,17007]),(90,[13945,12422]),(91,[17487]),(92,[17484,9350,13421,16986]),(96,[14418,15935,16950,12902,11885,11377,14924,15432,16441,9334,17946]),(101,[5767,4744]),(102,[2698,4740]),(104,[9810,10316]),(106,[4733,10815,2694,5753,9288,10304,11827,9798,8796,5242]),(109,[5745]),(110,[1671,2182]),(111,[4711,2678,8255,8761,9756,10773,5732,7757,1667,6743]),(113,[7240,6220,3693]),(114,[5711,4692,641,6708,5200]),(115,[4690,5708,2658]),(116,[4175,2159,1651]),(118,[5692,1641]),(119,[1637]),(120,[4153,5171,2146]),(121,[3151,3658,129]),(122,[2632,621,5668,3143,4650,126,5157,2141,3649]),(123,[123]),(125,[118,3129]),(126,[2614,1621,4632,2128,4121,3125,3631,5650]),(128,[1612,2120,1101]),(129,[1096,109]),(130,[1603,602,3104,3610,106]),(131,[1600,2590,3607,600,3101,104,1089,4614]),(132,[1596]),(133,[1075,98,589]),(134,[586,2088,2573,1582,96]),(135,[584]),(136,[580]),(137,[1572,2078,93,577]),(138,[90,2074,1568,573]),(139,[1561]),(140,[563,83,1047,1558,2064]),(141,[78]),(142,[74,552,1037]),(144,[542,65]),(145,[59]),(146,[535,58]),(147,[52,529]),(148,[47]),(149,[522]),(150,[520]),(151,[30,515]),(152,[512]),(153,[17]),(154,[11]),(155,[4])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_9 : checkCertOption 262144 1680 5041 k9_opt_9 = true := by decide +kernel
private theorem k9_cert_9 : ∀ B, 1680 ≤ B → B < 6721 → HasMomentWitness 9 1680 k9_req_9 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_9
private def k9_req_10 : Fin 9 → ℕ := ![7,35,9,1,1,9,5,112,63]
private def k9_opt_10 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 7 8 6 k9_req_10 k9_g0_2 k9_g1_0 k9_g2_6 [(0,[18045]),(1,[12940]),(2,[14474]),(3,[16005,12427]),(4,[14473]),(5,[16505]),(6,[17511]),(7,[12938]),(8,[17947,12937,15991,16501]),(9,[14463,17503]),(10,[12423]),(11,[16487]),(12,[12420]),(13,[17492]),(14,[17482,14447]),(15,[12927,16479,14446,11402]),(17,[17456,15957,16465,14433,16959]),(18,[14426]),(19,[12390,14418]),(20,[14416]),(21,[14412,15927]),(22,[14402,15915,14911,13895,15416]),(23,[12374,15899]),(24,[12368,14378]),(25,[12364]),(26,[12343]),(27,[12340,12847,6278,13339]),(28,[12334,11855,6276,12841,9835]),(29,[12833,11346]),(30,[12324,12831,7801,4740]),(33,[5241,10812,10324,12300,8299,11321,6772,2184,3713]),(34,[4217,9812,12295,5748]),(37,[9288,8778,8276,1153,3693,9780]),(38,[128,6234,1147]),(39,[637]),(42,[9755,7747,6734,5718,6228,4190,1652,632,8254,2160,9263]),(46,[5695,6204,111,1637,4170,620]),(47,[5183,3663,1127]),(48,[5689]),(50,[8219,3158,3658,4163,5687,6196,5177,7210,1124]),(52,[3150,4153,7200,4660,6186,100,5167,5677,7702,6691,8209,1120,3649,8713]),(53,[2629,3136,4644,1113,604,2125]),(55,[1615,4636,5653]),(56,[2620]),(57,[596,2115,2617]),(58,[2108,1098,3614,590,1606,3117,4118]),(59,[1096,587]),(60,[575]),(61,[66,1587,3098,1080,573]),(62,[1075,2084,2586,568,61]),(63,[60,567,2585,3092]),(64,[55,1576,562]),(65,[2075,52,1066,559,1573,2577]),(66,[2073,1064,557,2575,1571,50,3083,3587]),(67,[47]),(68,[1060,2069,553,3585]),(69,[1052,545,1559,2062,3077,38]),(70,[1048,1555,34,541,2058]),(71,[540]),(72,[25,532,1039]),(73,[20,527,1545,1035]),(74,[19,1034]),(75,[15,523]),(76,[516]),(77,[5,514])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_10 : checkCertOption 262144 1680 3361 k9_opt_10 = true := by decide +kernel
private theorem k9_cert_10 : ∀ B, 1680 ≤ B → B < 5041 → HasMomentWitness 9 1680 k9_req_10 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_10
private def k9_req_11 : Fin 9 → ℕ := ![7,35,9,1,1,144,5,7,63]
private def k9_opt_11 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 7 6 7 k9_req_11 k9_g0_2 k9_g1_2 k9_g2_5 [(2,[51757,53257,52260,52754]),(6,[52240]),(8,[47150]),(9,[51227]),(11,[43055]),(12,[44077]),(13,[44585]),(14,[47647]),(15,[46114,44072,48667,49681,50191,45603,49174,50693,43051,45092,39984]),(16,[44067]),(17,[47117,43554,48646,44569,46609,41001,48135]),(19,[43536,43028]),(20,[43026]),(21,[43023,44037,39459,42003,42512]),(22,[37922,41992,43011,39454,41487,40473,36900,34858,32305,42500,35369]),(23,[39442]),(24,[38416,37906,29743,37396,38926,32301]),(26,[35853]),(27,[28205,34322,29735,32292,36357]),(28,[32290,34317,35844,33301,26670,34827,28203]),(29,[29731,31775]),(30,[33800,30242,32793,33292,32284]),(31,[29730]),(32,[25135]),(33,[31245,30737,25134,32264,27682,29207]),(34,[29199,30727,30216,28690,28185,25131,27166,29706,26148]),(35,[26637,19502]),(36,[26128]),(37,[19499,24098]),(38,[25109,22050,23067]),(39,[25108]),(40,[25106]),(41,[19492]),(42,[25101,22552,24593,25606,12334,23061,21536,20514,23570,15401]),(43,[18466,22545,25091]),(44,[22536]),(45,[19477,14882]),(46,[19476,13348,21006,21516,22023,22528,11815,16926,19986]),(47,[19474]),(48,[19471,13346]),(49,[19470,18450,12324,21509,20999]),(50,[19469,20998,16920,12834,13345,17939,9769,14877,15899,18961]),(51,[19461,16914,17424,13340,11299]),(52,[11810,18440,19459,13339,16913,17422,16402,18951,17930,15892,8746]),(53,[13327,14856,12309,11800,13837,14348,15877,16897,11290,10781]),(54,[13325]),(55,[11794,13319,12302,8739,14848,11284,12809,13829,10265,14340]),(56,[12301,13318]),(57,[8738]),(58,[11784,9243,10257,12291,10767,9749,6178,1574]),(59,[11781,9746,10254,11271,12288,6688]),(60,[8722]),(61,[9228,2591]),(62,[8716,9223,6162,7184,8206,2076,5653,3609]),(63,[9222,8715,2587]),(65,[8707,5645,4624,3602,4113,6665,7175,7686]),(66,[8705,3090,539,3601,6152,2580,4111,5132,4622,6663,7173,1050,2069,5643,7684,8195]),(70,[1037,527]),(71,[18])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_11 : checkCertOption 262144 1680 3361 k9_opt_11 = true := by decide +kernel
private theorem k9_cert_11 : ∀ B, 1680 ≤ B → B < 5041 → HasMomentWitness 9 1680 k9_req_11 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_11
private def k9_req_12 : Fin 9 → ℕ := ![7,63,1,1,576,1,1,63,7]
private def k9_opt_12 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 7 6 7 k9_req_12 k9_g0_3 k9_g1_5 k9_g2_3 [(0,[52749]),(1,[50201,52748]),(2,[52743,52236,49689]),(3,[51217]),(4,[51726,51216,52230]),(5,[51725]),(6,[50191]),(7,[50189]),(8,[46616]),(9,[50179,50689]),(10,[46614,49165,50178]),(11,[50177,46613,49163]),(12,[50176]),(13,[48143]),(14,[45081]),(15,[46611,47120,48646,45589,48136,49153]),(16,[42527,45078,46100,46610,47629]),(17,[46609,48135]),(18,[46605,44568,45076]),(19,[46604]),(20,[46599,47108,45585]),(21,[42013]),(22,[45069,45578]),(23,[44561,45063]),(24,[44557]),(25,[39967,42522,44047]),(26,[44548]),(27,[44045]),(28,[42520,40987,39966,44042]),(29,[39965,39455,41496,40986,43535]),(30,[38432,42004,40472,39964,43021]),(31,[39963]),(32,[40973]),(33,[39949]),(34,[39945]),(35,[39941]),(36,[39437]),(37,[37912,38422]),(38,[38925]),(39,[38413]),(40,[37901]),(41,[37386]),(42,[36883]),(43,[36877]),(44,[36366]),(45,[35852]),(46,[34336]),(47,[35347]),(48,[34840]),(49,[34317]),(50,[33293,29728]),(51,[32783]),(52,[32269]),(53,[31757]),(54,[30227]),(55,[26647]),(56,[27662]),(57,[23053,22035]),(58,[21514]),(59,[18968,21005]),(60,[18966,20493,14880]),(61,[19981]),(62,[17933,14367]),(63,[16397,12831,14365,16905,17415,14876,13854,15387]),(64,[14872]),(65,[15885,13851,14362]),(66,[14360]),(67,[14868,10781]),(68,[13848,8223,12826]),(69,[14861]),(70,[12815,13325]),(71,[12301,11793,9240]),(72,[11277,11783,8214,9236,7193]),(73,[11274,7701]),(74,[10765,8212]),(75,[9229,7699,10247,9740,8721,5142,4120,8210,5653]),(76,[10244,7696]),(77,[8205]),(78,[7688,8711,6671]),(79,[7686,6669]),(80,[5133,7681,5643]),(81,[1049]),(82,[4611,5122,5633,3597,3087,6144]),(83,[4609]),(84,[1553,2064]),(85,[2062,2573]),(86,[1036,2054]),(87,[1031,13,524])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_12 : checkCertOption 262144 3360 6720 k9_opt_12 = true := by decide +kernel
private theorem k9_cert_12 : ∀ B, 3360 ≤ B → B < 10080 → HasMomentWitness 9 1680 k9_req_12 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_12
private def k9_req_13 : Fin 9 → ℕ := ![7,63,1,1,9,16,1,63,7]
private def k9_opt_13 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 7 3 7 k9_req_13 k9_g0_3 k9_g1_3 k9_g2_3 [(68,[33798]),(82,[31237]),(84,[29190]),(87,[30725]),(88,[23558,28165]),(89,[25092]),(90,[23044]),(91,[29186,22019]),(92,[29697]),(93,[27137]),(94,[25090,26113,18436,19459]),(95,[24066,25601,28672]),(96,[25089]),(97,[24577]),(98,[27648]),(99,[22529])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_13 : checkCertOption 262144 3360 1681 k9_opt_13 = true := by decide +kernel
private theorem k9_cert_13 : ∀ B, 3360 ≤ B → B < 5041 → HasMomentWitness 9 1680 k9_req_13 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_13
private def k9_req_14 : Fin 9 → ℕ := ![7,7,9,80,1,9,1,7,315]
private def k9_opt_14 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 8 5 6 k9_req_14 k9_g0_0 k9_g1_8 k9_g2_1 [(1,[6670]),(2,[8715,13833,16901,9226]),(3,[7691]),(4,[7179]),(5,[5646]),(6,[12297,4621,6666,16389]),(7,[10761]),(8,[15875]),(9,[9737,14853,5642,3085,3596,15364]),(10,[1550,11784]),(11,[12295,13317]),(13,[15361,2059,14338]),(14,[1041]),(15,[9736]),(17,[9224,12805]),(18,[9735,530]),(19,[8200,10245]),(23,[4617,6664,9734]),(24,[1039]),(25,[9731,9220,11265]),(26,[7685,5640,16,3081]),(27,[5128]),(28,[6149]),(32,[7169]),(33,[4613,5636,7680,6657]),(34,[4101]),(35,[3589,4611]),(36,[5633]),(37,[2565]),(42,[2049])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_14 : checkCertOption 262144 10080 1681 k9_opt_14 = true := by decide +kernel
private theorem k9_cert_14 : ∀ B, 10080 ≤ B → B < 11761 → HasMomentWitness 9 1680 k9_req_14 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_14
private def k9_req_15 : Fin 9 → ℕ := ![35,7,288,1,1,45,1,7,63]
private def k9_opt_15 : Option (ℕ × ℕ) :=
  evalPoly9 262144 1680 4 5 9 k9_req_15 k9_g0_6 k9_g1_1 k9_g2_0 [(0,[135186]),(1,[130578]),(2,[129554]),(3,[142338,127507,128530,141315,140804,130063,117269,137230,139782]),(4,[137220,136711,125457,142336,138242,125968,134668,134158,136203]),(5,[112663,110618,109595,131592,132613,130061,130570,124946,121876,129038]),(6,[109590,107544,106009,126473,128004,132609]),(7,[117267,117778]),(8,[120845])]
set_option maxHeartbeats 4000000 in
private theorem k9_chk_15 : checkCertOption 262144 8400 1681 k9_opt_15 = true := by decide +kernel
private theorem k9_cert_15 : ∀ B, 8400 ≤ B → B < 10081 → HasMomentWitness 9 1680 k9_req_15 B :=
  checkCertOption_sound (fun _ _ h => evalPoly9_sound h) k9_chk_15
private def k9_creqs : List (Fin 9 → ℕ) := [![7,7,9,16,1,9,1,7,63],![7,7,9,1,1,9,32,7,63],![7,7,9,1,64,9,1,7,63],![35,7,9,16,1,45,1,7,63],![7,7,45,16,1,9,1,35,63],![7,7,9,1,1,144,1,7,63],![7,7,9,1,1,9,1,112,63],![7,7,45,1,1,144,1,35,63],![7,112,9,1,1,9,1,7,63],![7,7,45,1,1,9,32,35,63],![7,35,9,1,1,9,5,112,63],![7,35,9,1,1,144,5,7,63],![7,63,1,1,576,1,1,63,7],![7,63,1,1,9,16,1,63,7],![7,7,9,80,1,9,1,7,315],![35,7,288,1,1,45,1,7,63]]
private def k9_bounds : List (ℕ × ℕ) := [(1680,10081),(1680,10081),(1680,10081),(1680,10081),(1680,10081),(1680,10081),(1680,8401),(3360,8401),(5040,5041),(1680,5041),(1680,3361),(1680,3361),(3360,6720),(3360,1681),(10080,1681),(8400,1681)]
private def k9_qtab : List (ℕ × ℕ × Bool) := [(4,12,false),(5,12,false),(1,6,false),(2,6,false),(3,6,false),(4,6,false),(5,6,false),(1,1,true),(2,1,true),(3,1,true),(4,1,true),(5,1,true),(6,1,true),(2,13,false),(1,4,false),(2,4,false),(3,4,false),(4,4,false),(5,4,false),(6,4,false),(1,11,false),(2,11,false),(1,5,true),(2,5,true),(3,5,true),(4,5,true),(5,5,true),(6,5,true),(1,3,true),(2,3,true),(3,3,true),(4,3,true),(5,3,true),(6,3,true),(3,8,false),(4,8,false),(5,8,false),(1,2,true),(2,2,true),(3,2,true),(4,2,true),(5,2,true),(6,2,true),(6,14,false),(2,15,true),(2,7,false),(3,7,false),(4,7,false),(5,7,false),(6,7,false),(1,10,false),(2,10,false),(1,0,true),(2,0,true),(3,0,true),(4,0,true),(5,0,true),(6,0,true),(4,9,true),(1,9,false),(2,9,false),(3,9,false),(1,0,false),(2,0,false),(3,0,false),(4,0,false),(5,0,false),(6,0,false),(5,10,true),(6,10,true),(1,7,true),(2,7,true),(3,7,true),(4,7,true),(5,7,true),(5,15,false),(1,14,true),(1,2,false),(2,2,false),(3,2,false),(4,2,false),(5,2,false),(6,2,false),(2,8,true),(3,8,true),(4,8,true),(1,3,false),(2,3,false),(3,3,false),(4,3,false),(5,3,false),(6,3,false),(1,5,false),(2,5,false),(3,5,false),(4,5,false),(5,5,false),(6,5,false),(5,11,true),(6,11,true),(1,4,true),(2,4,true),(3,4,true),(4,4,true),(5,4,true),(6,4,true),(5,13,true),(1,1,false),(2,1,false),(3,1,false),(4,1,false),(5,1,false),(6,1,false),(2,6,true),(3,6,true),(4,6,true),(5,6,true),(6,6,true),(2,12,false),(3,12,false)]
private def k9_qtree : BTree (ℕ × ℕ × Bool) := (mkTree (0, 99, false) 7 k9_qtab).1
private def k9_creqTree : BTree (Fin 9 → ℕ) := (mkTree k9_req_0 4 k9_creqs).1
private def k9_bndTree : BTree (ℕ × ℕ) := (mkTree (0, 0) 4 k9_bounds).1
private def k9_checkQTab : ℕ → Bool
  | 0 => true
  | q' + 1 =>
    let q := q'
    let (c, ci, fl) := treeGet 7 q k9_qtree
    let creq := treeGet 4 ci k9_creqTree
    let (lo, len) := treeGet 4 ci k9_bndTree
    let r := (q + 120 - c) % 120
    let ok :=
      (c < 8) && (ci < 16) &&
      (List.finRange 9).all (fun i => cleanReq 9 r i.val == (if fl then creq (Fin.rev i) else creq i)) &&
      (if fl then
        (lo ≤ 8 * 1680 - (c * 1680 + 1680 - 1)) && (8 * 1680 - c * 1680 < lo + len)
       else
        (lo ≤ c * 1680) && (c * 1680 + 1680 ≤ lo + len))
    ok && k9_checkQTab q'

private theorem k9_qtab_ok : k9_checkQTab 120 = true := by decide +kernel

private lemma k9_checkQTab_sound :
    ∀ m, k9_checkQTab m = true → ∀ q < m,
      False ∨
      let (c, ci, fl) := treeGet 7 q k9_qtree
      let creq := treeGet 4 ci k9_creqTree
      let (lo, len) := treeGet 4 ci k9_bndTree
      let r := (q + 120 - c) % 120
      c < 8 ∧ ci < 16 ∧
      (∀ i : Fin 9, cleanReq 9 r i.val = (if fl then creq (Fin.rev i) else creq i)) ∧
      (if fl then lo ≤ 8 * 1680 - (c * 1680 + 1680 - 1) ∧ 8 * 1680 - c * 1680 < lo + len
       else lo ≤ c * 1680 ∧ c * 1680 + 1680 ≤ lo + len)
  | 0, _, _, hq => by omega
  | m + 1, h, q, hq => by
    unfold k9_checkQTab at h
    simp only [Bool.and_eq_true] at h
    by_cases heq : q = m
    · subst heq
      right
      have h1 := h.1
      rcases hqt : treeGet 7 q k9_qtree with ⟨c, ci, fl⟩
      rw [hqt] at h1
      dsimp only at h1 ⊢
      rcases hbt : treeGet 4 ci k9_bndTree with ⟨lo, len⟩
      rw [hbt] at h1
      dsimp only at h1 ⊢
      cases fl with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1 ⊢
        exact ⟨h1.1.1.1, h1.1.1.2, fun i => h1.1.2 i (List.mem_finRange i), h1.2⟩
      | true =>
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1 ⊢
        exact ⟨h1.1.1.1, h1.1.1.2, fun i => h1.1.2 i (List.mem_finRange i), h1.2⟩
    · exact k9_checkQTab_sound m h.2 q (by omega)

private theorem k9_cert_dispatch (ci : ℕ) (hci : ci < 16) :
    let (lo, len) := treeGet 4 ci k9_bndTree
    ∀ B, lo ≤ B → B < lo + len → HasMomentWitness 9 1680 (treeGet 4 ci k9_creqTree) B := by
  have hcreq : treeGet 4 ci k9_creqTree = k9_creqs[ci]'(by simp [k9_creqs]; omega) :=
    treeGet_mkTree_eq _ 4 k9_creqs ci (by omega) (by simp [k9_creqs]; omega)
  have hbnd : treeGet 4 ci k9_bndTree = k9_bounds[ci]'(by simp [k9_bounds]; omega) :=
    treeGet_mkTree_eq _ 4 k9_bounds ci (by omega) (by simp [k9_bounds]; omega)
  rw [hcreq, hbnd]
  interval_cases ci
  · exact k9_cert_0
  · exact k9_cert_1
  · exact k9_cert_2
  · exact k9_cert_3
  · exact k9_cert_4
  · exact k9_cert_5
  · exact k9_cert_6
  · exact k9_cert_7
  · exact k9_cert_8
  · exact k9_cert_9
  · exact k9_cert_10
  · exact k9_cert_11
  · exact k9_cert_12
  · exact k9_cert_13
  · exact k9_cert_14
  · exact k9_cert_15

private theorem k9_tail (n : ℕ) (hn : 15120 ≤ n) : sumWithLcm 9 n := by
  let Q := n / 1680
  let m := n % 1680
  have hQ : 9 ≤ Q := by dsimp [Q]; omega
  have hm : m < 1680 := Nat.mod_lt _ (by decide)
  have hsplit : Q * 1680 + m = n := by dsimp [Q, m]; omega
  rw [← hsplit]
  rcases k9_checkQTab_sound 120 k9_qtab_ok (Q % 120) (Nat.mod_lt _ (by decide)) with hpq | hsing
  ·
    exact False.elim hpq
  · rcases hq : treeGet 7 (Q % 120) k9_qtree with ⟨c, ci, fl⟩
    rw [hq] at hsing
    dsimp only at hsing
    obtain ⟨hc, hci, hreq, hbnd⟩ := hsing
    have hcert := k9_cert_dispatch ci hci
    rcases hb : treeGet 4 ci k9_bndTree with ⟨lo, len⟩
    rw [hb] at hbnd hcert
    dsimp only at hbnd hcert
    have hrmod : (Q % 120 + 120 - c) % 120 = (Q - c) % 120 := by omega
    rw [hrmod] at hreq
    cases fl with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hreq hbnd
      exact sumWithLcm_of_single_direct (by decide) (by decide) hQ (by omega) hm hreq hbnd.1 hbnd.2 hcert
    | true =>
      simp only [↓reduceIte] at hreq hbnd
      exact sumWithLcm_of_single_mirror (by decide) (by decide) hQ hc hm hreq hbnd.1 hbnd.2 hcert

private theorem lcm_9_above (n : ℕ) (hn : 226 ≤ n) : sumWithLcm 9 n := by
  by_cases hlt : n < 15120
  · exact k9_r1_init n hn hlt
  · exact k9_tail n (by omega)


end OMA.P_mo_507228_R2_H1_R2_H1

theorem OMA.solution : OMA.R_mo_507228_R2_H1_R2.H1 := by
  intro k hk3 hk9
  interval_cases k
  · exact ⟨6, by decide, by decide,
      OMA.P_mo_507228_R2_H1_R2_H1.exact_threshold_of_above 3 6 (by decide +kernel)
        OMA.P_mo_507228_R2_H1_R2_H1.lcm_3_above⟩
  · exact ⟨13, by decide, by decide,
      OMA.P_mo_507228_R2_H1_R2_H1.exact_threshold_of_above 4 13 (by decide +kernel)
        OMA.P_mo_507228_R2_H1_R2_H1.lcm_4_above⟩
  · exact ⟨18, by decide, by decide,
      OMA.P_mo_507228_R2_H1_R2_H1.exact_threshold_of_above 5 18 (by decide +kernel)
        OMA.P_mo_507228_R2_H1_R2_H1.lcm_5_above⟩
  · exact ⟨33, by decide, by decide,
      OMA.P_mo_507228_R2_H1_R2_H1.exact_threshold_of_above 6 33 (by decide +kernel)
        OMA.P_mo_507228_R2_H1_R2_H1.lcm_6_above⟩
  · exact ⟨40, by decide, by decide,
      OMA.P_mo_507228_R2_H1_R2_H1.exact_threshold_of_above 7 40 (by decide +kernel)
        OMA.P_mo_507228_R2_H1_R2_H1.lcm_7_above⟩
  · exact ⟨153, by decide, by decide,
      OMA.P_mo_507228_R2_H1_R2_H1.exact_threshold_of_above 8 153 (by decide +kernel)
        OMA.P_mo_507228_R2_H1_R2_H1.lcm_8_above⟩
  · exact ⟨226, by decide, by decide,
      OMA.P_mo_507228_R2_H1_R2_H1.exact_threshold_of_above 9 226 (by decide +kernel)
        OMA.P_mo_507228_R2_H1_R2_H1.lcm_9_above⟩

