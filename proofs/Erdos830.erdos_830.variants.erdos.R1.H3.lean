import OMAReductions.R_Erdos830_erdos_830_variants_erdos_R1
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Field

open Finset Filter
open scoped ArithmeticFunction.sigma Classical

namespace OMA.E830

private def num (S T : Finset ℕ) : ℕ := ∏ p ∈ S, if p ∈ T then p + 1 else p
private noncomputable def pRat (S T : Finset ℕ) : ℝ := ∏ p ∈ S, if p ∈ T then (p + 1 : ℝ) / p else 1
private noncomputable def ratio (n : ℕ) : ℝ := (σ 1 n : ℝ) / n

private lemma num_inj (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) {T U : Finset ℕ} (heq : num S T = num S U) :
    ∀ p ∈ S, p ∈ T ↔ p ∈ U := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hp := hS p (mem_insert_self ..); have hs (q : ℕ) (h : q ∈ S) := hS q (mem_insert_of_mem h)
    have hpS : p ∉ S := fun h => lt_irrefl p (hlt p h)
    have hn (A : Finset ℕ) : ¬ p ∣ num S A := by
      rw [num, Prime.dvd_finsetProd_iff hp.1.prime]; rintro ⟨q, hq, hd⟩
      have := (hs q hq).1.eq_two_or_odd.resolve_left (by have := (hs q hq).2; omega)
      have := hp.1.eq_two_or_odd.resolve_left (by omega); have := hlt q hq
      have hb : 0 < (if q ∈ A then q + 1 else q) ∧ (if q ∈ A then q + 1 else q) < p := by split <;> omega
      exact (not_le_of_gt hb.2) (Nat.le_of_dvd hb.1 hd)
    simp only [num, prod_insert hpS] at heq
    have hpd (A : Finset ℕ) : (p ∣ (if p ∈ A then p + 1 else p) * num S A) ↔ p ∉ A := by
      rw [hp.1.dvd_mul, or_iff_left (hn A)]
      split_ifs with hA
      · simp only [hA, not_true_eq_false, iff_false]; exact fun hd => hp.1.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).2 hd)
      · simp [hA]
    have hmem : p ∈ T ↔ p ∈ U := not_iff_not.1 ((hpd T).symm.trans (heq ▸ hpd U))
    have ht : (if p ∈ T then p + 1 else p) = (if p ∈ U then p + 1 else p) := if_congr hmem rfl rfl
    have hpos : 0 < (if p ∈ T then p + 1 else p) := by split <;> have := hp.1.pos <;> omega
    change (if p ∈ T then p + 1 else p) * num S T = (if p ∈ U then p + 1 else p) * num S U at heq
    rw [← ht] at heq; have hrest := ih hs (Nat.eq_of_mul_eq_mul_left hpos heq)
    intro q hq; rcases mem_insert.1 hq with rfl | hq
    · exact hmem
    · exact hrest q hq

private lemma pRat_sep (S T U : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) (hdiff : ∃ p ∈ S, ¬ (p ∈ T ↔ p ∈ U)) :
    ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹ ≤ |pRat S T - pRat S U| := by
  have hq (A : Finset ℕ) : pRat S A = (num S A : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
    rw [pRat, num, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).1.ne_zero
    split_ifs <;> simp [hp0]
  have hposR : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast prod_pos fun p h => (hS p h).1.pos
  have hn : num S T ≠ num S U := fun h => by obtain ⟨p, hp, hne⟩ := hdiff; exact hne (num_inj S hS h p hp)
  simp only [hq, ← sub_div, abs_div, abs_of_pos hposR, ← one_div]
  refine div_le_div_of_nonneg_right ?_ hposR.le
  rcases lt_or_gt_of_ne hn with h | h
  · have : (num S T : ℝ) + 1 ≤ num S U := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (num S U : ℝ) + 1 ≤ num S T := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma ratio_divisors {n : ℕ} (hn : 0 < n) : ratio n = ∑ d ∈ n.divisors, (1 : ℝ) / d := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ratio, ArithmeticFunction.sigma_one_apply, Nat.cast_sum, ← Nat.sum_div_divisors n fun d => (d : ℝ), sum_div]
  exact sum_congr rfl fun d hd => by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd']; field_simp

private lemma ratio_mul {m n : ℕ} (hc : m.Coprime n) : ratio (m * n) = ratio m * ratio n := by
  rw [ratio, ratio, ratio, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

private lemma gcd_mul {n a b : ℕ} (hc : a.Coprime b) : n.gcd (a * b) = n.gcd a * n.gcd b :=
  dvd_antisymm (Nat.gcd_mul_right_dvd_mul_gcd ..) (Nat.dvd_gcd
    ((hc.gcd_both n n).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..))
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)))

private lemma coprime_pow_prod (S : Finset ℕ) (hprime : ∀ q ∈ S, Nat.Prime q) {p : ℕ} (hp : p.Prime) (hn : p ∉ S) (k : ℕ → ℕ) (e : ℕ) :
    (p ^ e).Coprime (∏ q ∈ S, q ^ k q) := Nat.Coprime.prod_right fun q hq =>
  ((hp.coprime_iff_not_dvd.2 fun hd => (fun heq : p = q => hn (heq ▸ hq)) (((Nat.dvd_prime (hprime q hq)).1 hd).resolve_left hp.ne_one)).pow_left _).pow_right _

private lemma ratio_gcd_prod (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime) (n : ℕ) (hn : ∀ p ∈ S, ¬ p ^ 2 ∣ n) :
    ratio (n.gcd (∏ p ∈ S, p ^ 2)) = pRat S (S.filter fun p => p ∣ n) := by
  have h1 : ratio (n.gcd (∏ p ∈ S, p ^ 2)) = ∏ p ∈ S, ratio (n.gcd (p ^ 2)) := by
    clear hn; induction S using Finset.induction_on with
    | empty => simp [ratio]
    | @insert p S hpS ih =>
      have hS (q : ℕ) (h : q ∈ S) := hprime q (mem_insert_of_mem h)
      have hc := coprime_pow_prod S hS (hprime p (mem_insert_self ..)) hpS (fun _ => 2) 2
      rw [prod_insert hpS, prod_insert hpS, gcd_mul hc, ratio_mul (hc.gcd_both n n), ih hS]
  rw [h1]; refine prod_congr rfl fun p hp => ?_
  have hpr := hprime p hp; obtain ⟨i, hi, hg⟩ := (Nat.dvd_prime_pow hpr).1 (Nat.gcd_dvd_right n (p ^ 2))
  have hi2 : i ≠ 2 := fun h => hn p hp (h ▸ hg ▸ Nat.gcd_dvd_left _ _)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [pow_zero] at hg
    have hnd : ¬ p ∣ n := fun h => hpr.not_dvd_one (hg ▸ Nat.dvd_gcd h (dvd_pow_self p (by decide)))
    simp [hg, hnd, ratio, hp]
  · simp only [pow_one] at hg; have hd : p ∣ n := hg ▸ Nat.gcd_dvd_left _ _
    have hpp : σ 1 p = p + 1 := by simpa [sum_range_succ, add_comm] using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hpr
    simp [hg, hd, ratio, hpp, hp]

private def resCode (p : ℕ) (hp : p.Prime) (r : Fin (p ^ 2)) : Fin p × Fin (p - 1) :=
  (⟨r.val / p, (Nat.div_lt_iff_lt_mul hp.pos).2 (by simpa [pow_two] using r.isLt)⟩,
    ⟨if p ∣ r.val then 0 else r.val % p - 1, by split_ifs <;> [have := hp.two_le; have := Nat.mod_lt r.val hp.pos] <;> omega⟩)

private noncomputable def intervalGood (S : Finset ℕ) (R : ℕ) (t l : ℝ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n => (∀ p ∈ S, ¬ p ^ 2 ∣ n) ∧ t ≤ ratio (n.gcd (R * ∏ p ∈ S, p ^ 2)) ∧ ratio (n.gcd (R * ∏ p ∈ S, p ^ 2)) ≤ t + l

set_option maxHeartbeats 500000 in
private lemma intervalGood_bound (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime ∧ 2 < p) (R : ℕ) (hR : 0 < R)
    (hc : R.Coprime (∏ p ∈ S, p ^ 2)) (t l : ℝ) (hl : l < ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹) (N : ℕ) (hN : R * ∏ p ∈ S, p ^ 2 ≤ N) :
    ((intervalGood S R t l N).card : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) := by
  let Q := R * ∏ p ∈ S, p ^ 2; let A := R * ∏ p ∈ S, p * (p - 1); let good := intervalGood S R t l N
  let f : good → Fin (N / Q + 1) × Fin R × (∀ p : S, Fin p.val × Fin (p.val - 1)) := fun n =>
    (⟨n.val / Q, Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.1 (mem_filter.1 n.2).1).2)⟩,
      ⟨n.val % R, Nat.mod_lt _ hR⟩, fun p => resCode p (hp p p.2).1 ⟨n.val % p.val ^ 2, Nat.mod_lt _ (pow_pos (hp p p.2).1.pos _)⟩)
  have hf : Function.Injective f := fun a b hab => Subtype.ext (by
    have hdiv : a.val / Q = b.val / Q := congrArg (fun x => x.1.val) hab
    have hmodR : a.val % R = b.val % R := congrArg (fun x => x.2.1.val) hab
    have hgR : a.val.gcd R = b.val.gcd R := by rw [Nat.gcd_comm a.val R, Nat.gcd_comm b.val R, Nat.gcd_rec R a.val, Nat.gcd_rec R b.val, hmodR]
    obtain ⟨ha, halo, hahi⟩ := (mem_filter.1 a.2).2; obtain ⟨hb, hblo, hbhi⟩ := (mem_filter.1 b.2).2
    have hmul (n : ℕ) (hn : ∀ p ∈ S, ¬ p ^ 2 ∣ n) : ratio (n.gcd Q) = ratio (n.gcd R) * pRat S (S.filter fun p => p ∣ n) := by
      simp only [Q]; rw [gcd_mul hc, ratio_mul (hc.gcd_both n n), ratio_gcd_prod S (fun p h => (hp p h).1) n hn]
    have habs : |ratio (a.val.gcd Q) - ratio (b.val.gcd Q)| ≤ l := abs_le.2 ⟨by linarith, by linarith⟩
    have hge : 1 ≤ ratio (a.val.gcd R) := by
      have hg0 := Nat.gcd_pos_of_pos_right a.val hR; rw [ratio_divisors hg0]
      simpa using single_le_sum (f := fun d : ℕ => (1 : ℝ) / d) (fun _ _ => by positivity) (Nat.mem_divisors.2 ⟨one_dvd _, hg0.ne'⟩)
    rw [hmul _ ha, hmul _ hb, ← hgR, ← mul_sub, abs_mul, abs_of_pos (by linarith)] at habs
    have hclose : |pRat S (S.filter fun p => p ∣ a.val) - pRat S (S.filter fun p => p ∣ b.val)| ≤ l := (le_mul_of_one_le_left (abs_nonneg _) hge).trans habs
    have heq : ∀ p ∈ S, p ∣ a.val ↔ p ∣ b.val := fun p hpS => by
      by_contra hne; exact (not_le_of_gt hl) ((pRat_sep S _ _ hp ⟨p, hpS, by simpa [hpS] using hne⟩).trans hclose)
    have hmod (p : ℕ) (hpS : p ∈ S) : a.val ≡ b.val [MOD p ^ 2] := by
      have hpr := (hp p hpS).1; have hdp : p ∣ p ^ 2 := dvd_pow_self p (by decide)
      have hst : p ∣ a.val % p ^ 2 ↔ p ∣ b.val % p ^ 2 := by simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ hdp] at heq ⊢; exact heq p hpS
      have hrc := congrArg (fun x => x.2.2 ⟨p, hpS⟩) hab
      have hd' : a.val % p ^ 2 / p = b.val % p ^ 2 / p := congrArg (fun v => v.1.val) hrc
      have hm' : a.val % p ^ 2 % p = b.val % p ^ 2 % p := by
        by_cases hr : p ∣ a.val % p ^ 2
        · rw [Nat.mod_eq_zero_of_dvd hr, Nat.mod_eq_zero_of_dvd (hst.1 hr)]
        · have := Nat.dvd_iff_mod_eq_zero.not.1 hr; have := Nat.dvd_iff_mod_eq_zero.not.1 fun h => hr (hst.2 h)
          have hcode : a.val % p ^ 2 % p - 1 = b.val % p ^ 2 % p - 1 := by
            simpa [f, resCode, hr, show ¬ p ∣ b.val % p ^ 2 from fun h => hr (hst.2 h)] using congrArg (fun v => v.2.val) hrc
          omega
      change a.val % p ^ 2 = b.val % p ^ 2
      rw [← Nat.mod_add_div (a.val % p ^ 2) p, ← Nat.mod_add_div (b.val % p ^ 2) p, hd', hm']
    have hcong : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, a.val ≡ b.val [MOD p ^ 2]) → a.val ≡ b.val [MOD ∏ p ∈ T, p ^ 2] := fun T => by
      induction T using Finset.induction_on with
      | empty => intro _ _; simp [Nat.modEq_one]
      | @insert p T hpT ih =>
        intro hT hm; have hT' (q : ℕ) (hq : q ∈ T) := hT q (mem_insert_of_mem hq); rw [prod_insert hpT]
        exact (Nat.modEq_and_modEq_iff_modEq_mul (coprime_pow_prod T hT' (hT p (mem_insert_self ..)) hpT (fun _ => 2) 2)).1
          ⟨hm p (mem_insert_self ..), ih hT' fun q hq => hm q (mem_insert_of_mem hq)⟩
    have hmodQ : a.val % Q = b.val % Q := (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨hmodR, hcong S (fun p h => (hp p h).1) hmod⟩
    rw [← Nat.mod_add_div a.val Q, ← Nat.mod_add_div b.val Q, hdiv, hmodQ])
  have hcard := Fintype.card_le_of_injective _ hf
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi] at hcard
  rw [show (∏ p : S, p.val * (p.val - 1)) = ∏ p ∈ S, p * (p - 1) from prod_coe_sort (s := S) fun p : ℕ => p * (p - 1)] at hcard
  have hQ : 0 < Q := Nat.mul_pos hR (prod_pos fun p h => pow_pos (hp p h).1.pos _)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have ha : (A : ℝ) / Q ≤ Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) := calc
    (A : ℝ) / Q = ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
      have hRR : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
      simp only [A, Q, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, mul_div_mul_left _ _ hRR, ← prod_div_distrib]
      exact prod_congr rfl fun p h => by
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p h).1.ne_zero
        rw [Nat.cast_sub (hp p h).1.one_lt.le, Nat.cast_one]; field_simp
    _ ≤ ∏ p ∈ S, Real.exp (-((1 : ℝ) / p)) := prod_le_prod
        (fun p h => sub_nonneg.2 ((div_le_iff₀ (by exact_mod_cast (hp p h).1.pos)).2 (by rw [one_mul]; exact_mod_cast (hp p h).1.one_lt.le)))
        fun p _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-((1 : ℝ) / p))
    _ = _ := by rw [← Real.exp_sum, sum_neg_distrib]
  have hd : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / Q := (le_div_iff₀ hQR).2 (by exact_mod_cast Nat.div_mul_le_self N Q)
  have hQN : (Q : ℝ) ≤ N := by exact_mod_cast hN
  calc (good.card : ℝ) ≤ (((N / Q : ℕ) : ℝ) + 1) * (A : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul]; exact_mod_cast (by simpa [Q, A, Nat.mul_assoc] using hcard : good.card ≤ (N / Q + 1) * A)
    _ ≤ ((N : ℝ) / Q + 1) * A := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ((N : ℝ) + Q) * ((A : ℝ) / Q) := by field_simp
    _ ≤ ((N : ℝ) + Q) * Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma partial_le_gcd_ratio (S : Finset ℕ) (B n : ℕ) (hn : 0 < n) (hS : ∀ p ∈ S, ¬ p ^ 2 ∣ n) :
    (∑ d ∈ n.divisors.filter (· ≤ B), (1 : ℝ) / d) ≤ ratio (n.gcd ((∏ p ∈ ((range (B + 1)).filter Nat.Prime) \ S, p ^ B) * ∏ p ∈ S, p ^ 2)) := by
  let T := ((range (B + 1)).filter Nat.Prime) \ S; let R := ∏ p ∈ T, p ^ B; let P := ∏ p ∈ S, p ^ 2; let Q := R * P
  have hg : 0 < n.gcd Q := Nat.gcd_pos_of_pos_left _ hn
  change _ ≤ ratio (n.gcd Q); rw [ratio_divisors hg]
  refine sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
  have hdv := Nat.dvd_of_mem_divisors (mem_filter.1 hd).1; have hd0 := Nat.pos_of_mem_divisors (mem_filter.1 hd).1
  have hdB := (mem_filter.1 hd).2
  have dvdQ : d ∣ Q := by
    let e (p : ℕ) := if p ∈ S then 2 else B
    have hUprod : ∏ p ∈ S ∪ T, p ^ e p = Q := by
      have hps : ∏ p ∈ S, p ^ e p = P := prod_congr rfl fun p hp => by simp [e, hp]
      have hpt : ∏ p ∈ T, p ^ e p = R := prod_congr rfl fun p hp => by simp [e, (Finset.mem_sdiff.1 hp).2]
      rw [prod_union disjoint_sdiff_self_right, hps, hpt, mul_comm]
    have hsub : d.primeFactors ⊆ S ∪ T := fun p hp => by
      by_cases hs : p ∈ S
      · exact mem_union_left _ hs
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ((Nat.le_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)).trans hdB)),
          Nat.prime_of_mem_primeFactors hp⟩, hs⟩)
    rw [← hUprod, ← Nat.prod_factorization_pow_eq_self hd0.ne']
    refine (prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_).trans (prod_dvd_prod_of_subset _ _ _ hsub)
    have hprim := Nat.prime_of_mem_primeFactors hp
    by_cases hs : p ∈ S
    · have : ¬ 2 ≤ d.factorization p := fun hh => hS p hs (((hprim.pow_dvd_iff_le_factorization hd0.ne').2 hh).trans hdv)
      simpa [e, hs] using (show d.factorization p ≤ 2 by omega)
    · simp only [e, if_neg hs]; exact Nat.factorization_le_of_le_pow (hdB.trans (Nat.lt_pow_self hprim.one_lt).le)
  exact Nat.mem_divisors.2 ⟨Nat.dvd_gcd hdv dvdQ, hg.ne'⟩

private lemma divisorTail (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) : ∃ B : ℕ, ∀ᶠ N : ℕ in atTop,
    (((Icc 1 N).filter fun n => η ≤ ratio n - ∑ d ∈ n.divisors.filter (· ≤ B), (1 : ℝ) / d).card : ℝ) ≤ ε * N := by
  obtain ⟨B, hB⟩ := exists_nat_gt (max 1 (1 / (η * ε)))
  have hBpos : 0 < B := by exact_mod_cast zero_lt_one.trans ((le_max_left _ _).trans_lt hB)
  have hBinv : (B : ℝ)⁻¹ ≤ η * ε := by
    rw [← one_div]; exact (div_le_iff₀ (by exact_mod_cast hBpos)).2 (by simpa [mul_comm (η * ε)] using ((div_lt_iff₀ (mul_pos hη hε)).1 ((le_max_right _ _).trans_lt hB)).le)
  refine ⟨B, ?_⟩; filter_upwards [eventually_ge_atTop B] with N hN
  let U := Icc 1 N; let D := Ioc B N; let tail (n : ℕ) : ℝ := ratio n - ∑ d ∈ n.divisors.filter (· ≤ B), (1 : ℝ) / d
  let bad := U.filter fun n => η ≤ tail n; change (bad.card : ℝ) ≤ ε * N
  have htail (n : ℕ) (hn : n ∈ U) : tail n = ∑ d ∈ D.filter (· ∣ n), (1 : ℝ) / d := by
    have hnp : 0 < n := (mem_Icc.1 hn).1
    have hfilt : n.divisors.filter (fun d => ¬ d ≤ B) = D.filter (· ∣ n) := by
      ext d; simp only [mem_filter, Nat.mem_divisors, mem_Ioc, D, not_le]
      exact ⟨fun ⟨⟨hdiv, _⟩, hb⟩ => ⟨⟨hb, (Nat.le_of_dvd hnp hdiv).trans (mem_Icc.1 hn).2⟩, hdiv⟩, fun ⟨⟨hb, _⟩, hd⟩ => ⟨⟨hd, hnp.ne'⟩, hb⟩⟩
    dsimp [tail]; rw [ratio_divisors hnp, ← sum_filter_add_sum_filter_not _ (· ≤ B), add_sub_cancel_left, hfilt]
  have hcount (d : ℕ) : (U.filter (d ∣ ·)).card = N / d := by
    rw [show U = Ioc 0 N by ext n; simp [U, Nat.succ_le_iff], Nat.Ioc_filter_dvd_card_eq_div]
  have hsum : (∑ n ∈ U, tail n) ≤ (N : ℝ) * (B : ℝ)⁻¹ := calc
    _ = ∑ n ∈ U, ∑ d ∈ D, if d ∣ n then (1 : ℝ) / d else 0 := sum_congr rfl fun n hn => by rw [htail n hn, sum_filter]
    _ = ∑ d ∈ D, ∑ n ∈ U, if d ∣ n then (1 : ℝ) / d else 0 := sum_comm
    _ = ∑ d ∈ D, ((N / d : ℕ) : ℝ) * (1 / d) := sum_congr rfl fun d _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, hcount]
    _ ≤ ∑ d ∈ D, (N : ℝ) * ((d : ℝ) ^ 2)⁻¹ := sum_le_sum fun d _ => (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)).trans_eq (by rw [div_mul_div_comm, pow_two, div_eq_mul_inv, mul_one])
    _ = (N : ℝ) * ∑ d ∈ D, ((d : ℝ) ^ 2)⁻¹ := (mul_sum ..).symm
    _ ≤ (N : ℝ) * (B : ℝ)⁻¹ := mul_le_mul_of_nonneg_left ((sum_Ioc_inv_sq_le_sub hBpos.ne' hN).trans (sub_le_self _ (by positivity))) (by positivity)
  have hb : (bad.card : ℝ) * η ≤ (N : ℝ) * (η * ε) := calc
    _ = ∑ _n ∈ bad, η := by simp
    _ ≤ ∑ n ∈ bad, tail n := sum_le_sum fun _ hn => (mem_filter.1 hn).2
    _ ≤ ∑ n ∈ U, tail n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n hn _ => by rw [htail n hn]; positivity
    _ ≤ (N : ℝ) * (B : ℝ)⁻¹ := hsum
    _ ≤ (N : ℝ) * (η * ε) := mul_le_mul_of_nonneg_left hBinv (by positivity)
  exact le_of_mul_le_mul_right (by simpa [mul_assoc, mul_left_comm, mul_comm] using hb) hη

end OMA.E830

open OMA.E830

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_Erdos830_erdos_830_variants_erdos_R1.H3 := fun ε hε => by
  obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (1 / (ε / 3)))
  have hK2 : 2 ≤ K := by exact_mod_cast ((le_max_left _ _).trans_lt hK).le
  have hiK : (K : ℝ)⁻¹ ≤ ε / 3 := by
    rw [← one_div, div_le_iff₀ (by exact_mod_cast (show 0 < K by omega))]
    exact ((div_lt_iff₀ (by positivity : 0 < ε / 3)).1 ((le_max_right _ _).trans_lt hK)).le.trans (by rw [mul_comm])
  have ⟨S, hS, hsum⟩ : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ K < p) ∧ -Real.log (ε / 6) < ∑ p ∈ S, (1 : ℝ) / p := by
    let f (n : ℕ) : ℝ := if n.Prime then (1 : ℝ) / n else 0
    have hf : ¬ Summable f := fun h => not_summable_one_div_on_primes (h.congr fun n => by by_cases hn : n.Prime <;> simp [f, hn])
    have hf0 : 0 ≤ f := fun k => by unfold f; split <;> positivity
    obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, -Real.log (ε / 6) + ∑ p ∈ range (K + 1), f p < ∑ p ∈ T, f p := by by_contra! h; exact hf (summable_of_sum_le hf0 h)
    refine ⟨(T \ range (K + 1)).filter Nat.Prime, fun p hp => ⟨(mem_filter.1 hp).2, by have := (mem_sdiff.1 (mem_filter.1 hp).1).2; simpa [not_lt] using this⟩, ?_⟩
    have hsplit := sum_inter_add_sum_sdiff T (range (K + 1)) f
    have hsmall : ∑ p ∈ T ∩ range (K + 1), f p ≤ ∑ p ∈ range (K + 1), f p := sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => hf0 p
    simpa only [sum_filter, f] using (show -Real.log (ε / 6) < ∑ p ∈ T \ range (K + 1), f p by linarith)
  have hp : ∀ p ∈ S, p.Prime ∧ 2 < p := fun p h => ⟨(hS p h).1, hK2.trans_lt (hS p h).2⟩
  let P := ∏ p ∈ S, p; have hP : 0 < P := prod_pos fun p h => (hp p h).1.pos
  let η : ℝ := (P : ℝ)⁻¹ / 4; have hη : 0 < η := div_pos (inv_pos.2 (by exact_mod_cast hP)) (by norm_num)
  obtain ⟨B, hB⟩ := divisorTail η (ε / 3) hη (by positivity)
  let T := ((range (B + 1)).filter Nat.Prime) \ S; let R := ∏ p ∈ T, p ^ B; let Q := R * ∏ p ∈ S, p ^ 2
  have hR : 0 < R := prod_pos fun p h => pow_pos (mem_filter.1 (Finset.mem_sdiff.1 h).1).2.pos _
  have hc : R.Coprime (∏ p ∈ S, p ^ 2) := Nat.Coprime.prod_left fun p hpT =>
    coprime_pow_prod S (fun q h => (hp q h).1) (mem_filter.1 (Finset.mem_sdiff.1 hpT).1).2 (Finset.mem_sdiff.1 hpT).2 (fun _ => 2) B
  refine ⟨η, hη, ?_⟩; filter_upwards [hB, eventually_ge_atTop Q] with N htail hN
  let near := (Icc 1 N).filter fun n => 2 < ratio n ∧ ratio n ≤ 2 + η
  let sqBad := (Icc 1 N).filter fun n => ∃ p ∈ S, p ^ 2 ∣ n
  let largeTail := (Icc 1 N).filter fun n => η ≤ ratio n - ∑ d ∈ n.divisors.filter (· ≤ B), (1 : ℝ) / d
  let good := intervalGood S R (2 - η) (2 * η) N
  have hsub : near ⊆ (sqBad ∪ largeTail) ∪ good := fun n hn => by
    obtain ⟨hnN, hnlo, hnhi⟩ := mem_filter.1 hn
    by_cases hs : n ∈ sqBad
    · exact mem_union_left _ (mem_union_left _ hs)
    by_cases ht : n ∈ largeTail
    · exact mem_union_left _ (mem_union_right _ ht)
    have hnp : 0 < n := (mem_Icc.1 hnN).1
    have hsn : ∀ p ∈ S, ¬ p ^ 2 ∣ n := fun p hp hd => hs (mem_filter.2 ⟨hnN, p, hp, hd⟩)
    have htn : ratio n - ∑ d ∈ n.divisors.filter (· ≤ B), (1 : ℝ) / d < η := lt_of_not_ge fun h => ht (mem_filter.2 ⟨hnN, h⟩)
    have h := partial_le_gcd_ratio S B n hnp hsn
    have h' : ratio (n.gcd Q) ≤ ratio n := by
      have hg := Nat.gcd_pos_of_pos_left Q hnp; rw [ratio_divisors hg, ratio_divisors hnp]
      exact sum_le_sum_of_subset_of_nonneg (fun d hd => Nat.mem_divisors.2 ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left ..), hnp.ne'⟩) fun _ _ _ => by positivity
    exact mem_union_right _ (mem_filter.2 ⟨hnN, hsn, by change 2 - η ≤ ratio (n.gcd Q); linarith, by change ratio (n.gcd Q) ≤ (2 - η) + 2 * η; linarith⟩)
  have hb : (sqBad.card : ℝ) ≤ (N : ℝ) * (K : ℝ)⁻¹ := by
    have hU : sqBad = S.biUnion fun p => (Ioc 0 N).filter fun n => p ^ 2 ∣ n := by
      ext n; simp [sqBad, Nat.succ_le_iff, and_left_comm, and_assoc]; aesop
    rw [hU]; calc _ ≤ ∑ p ∈ S, (((Ioc 0 N).filter fun n => p ^ 2 ∣ n).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ p ∈ S, ((N / p ^ 2 : ℕ) : ℝ) := by simp [Nat.Ioc_filter_dvd_card_eq_div]
      _ ≤ ∑ p ∈ S, (N : ℝ) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum fun p hp => by
          have hpR : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_le K).trans_lt (hS p hp).2
          rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hpR 2), ← Nat.cast_pow]; exact_mod_cast Nat.div_mul_le_self N (p ^ 2)
      _ ≤ (N : ℝ) * (K : ℝ)⁻¹ := by
          rw [← mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub' : S ⊆ Ioc K (max K (S.sup id)) := fun p hp => mem_Ioc.2 ⟨(hS p hp).2, (le_sup (f := id) hp).trans (le_max_right ..)⟩
          exact (sum_le_sum_of_subset_of_nonneg hsub' fun _ _ _ => by positivity).trans
            ((sum_Ioc_inv_sq_le_sub (by omega) (le_max_left K (S.sup id))).trans (sub_le_self _ (by positivity)))
  have hgood := intervalGood_bound S hp R hR hc (2 - η) (2 * η) (by dsimp [η]; linarith [inv_pos.2 (by exact_mod_cast hP : (0 : ℝ) < P)]) N hN
  have hsmall : Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) ≤ ε / 6 := by rw [← Real.exp_log (by positivity : 0 < ε / 6), Real.exp_le_exp]; linarith
  change (near.card : ℝ) ≤ ε * N
  calc _ ≤ (sqBad.card : ℝ) + largeTail.card + good.card := by exact_mod_cast (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
    _ ≤ (N : ℝ) * (K : ℝ)⁻¹ + ε / 3 * N + 2 * N * Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) := add_le_add (add_le_add hb htail) hgood
    _ ≤ ε * N := by linarith [mul_le_mul_of_nonneg_left hiK (show (0 : ℝ) ≤ N by positivity), mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ 2 * N by positivity)]
