import OMAReductions.R_oeis_a182750_R1
import Mathlib

/-!
# A base with prescribed divisor count

@FransDevelopment's A182749 construction (PR #37222 and its parent reduction)
assigns the largest prime divisor to the least prime's factor. The proof below
expresses the transfer using valuation indicators and proves a base-ten bound
directly on the finite product. Formalization of these steps by @follperson with
OpenAI Codex. A182750 statement by @JeremyDevs and reduction by @Value-DD.
-/

/-! A factor from the largest prime divisor and one from a repeated prime
are reassigned to make divisor counts with a prescribed product.
Proof by @follperson with OpenAI Codex. -/

namespace OMA.DivisorDigits

private def mark (p a : ℕ) : ℕ := if p = a then 1 else 0

private def removed (p t P r : ℕ) := mark p t + mark p P + mark p r

private def weight (e : ℕ → ℕ) (t P r p : ℕ) :=
  p ^ (e p - removed p t P r) * (if p = t then P else 1) * (if p = P then r else 1)

private lemma single_extra (k p : ℕ) (hp : 3 ≤ p) (hk : 0 < k) : k+2 ≤ p^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := Nat.lt_two_pow_self (n := j)
  have h' := Nat.pow_le_pow_left (show 2 ≤ p by omega) j
  rw [pow_succ]
  nlinarith

private lemma dominates {e : ℕ → ℕ} {t P r p : ℕ} (hp : 2 ≤ p) (hP : 3 ≤ P)
    (hr : 2 ≤ r) (htP : t ≠ P) (he : 0 < e p) (hre : 2 ≤ e r)
    (hr3 : r ≠ t → 3 ≤ r) :
    removed p t P r ≤ e p ∧ e p < weight e t P r p := by
  let k := e p - removed p t P r
  have two : k+1 ≤ p^k := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hp k)
  have positive : 0 < p^k := by positivity
  have rep (pr : p = r) : 2 ≤ e p := pr ▸ hre
  have rem : removed p t P r ≤ e p := by
    unfold removed mark
    split_ifs <;> omega
  refine ⟨rem, ?_⟩
  have ek : k + removed p t P r = e p := Nat.sub_add_cancel rem
  change e p < p^k * (if p = t then P else 1) * (if p = P then r else 1)
  have scaled (c s : ℕ) (hc : s ≤ c) : 0 < c → k + s ≤ p^k * c := by
    intro hcpos
    nlinarith [Nat.mul_le_mul_right c (show k+1 ≤ p^k from two),
                  Nat.mul_le_mul_left k (show 1 ≤ c by omega)]
  by_cases pt : p = t <;> by_cases pP : p = P <;> by_cases pr : p = r
  · exact (htP (pt.symm.trans pP)).elim
  · exact (htP (pt.symm.trans pP)).elim
  · simp only [removed, mark, if_pos pt, if_neg pP, if_pos pr, mul_one, add_zero] at ek ⊢
    have h := scaled P 3 (by omega) (by omega)
    omega
  · simp only [removed, mark, if_pos pt, if_neg pP, if_neg pr, mul_one, add_zero] at ek ⊢
    have h := scaled P 2 (by omega) (by omega)
    omega
  · simp only [removed, mark, if_neg pt, if_pos pP, if_pos pr, mul_one, zero_add] at ek ⊢
    have h := scaled r 3 (by omega) (by omega)
    omega
  · simp only [removed, mark, if_neg pt, if_pos pP, if_neg pr, mul_one, zero_add, add_zero] at ek ⊢
    have h := scaled r 2 (by omega) (by omega)
    omega
  · simp only [removed, mark, if_neg pt, if_neg pP, if_pos pr, mul_one, zero_add, add_zero] at ek ⊢
    have h3 : 3 ≤ p := pr ▸ hr3 (by omega)
    have h := single_extra k p h3 (by have := rep pr; omega)
    omega
  · simp only [removed, mark, if_neg pt, if_neg pP, if_neg pr, mul_one, add_zero] at ek ⊢
    omega

/-- The weights have product n/t, exceed the valuations of n, and put its largest
prime divisor into the weight at t. -/
theorem weights {n t : ℕ} (hn : n ≠ 0) (ht : t ∈ n.primeFactors)
    (hleast : ∀ p ∈ n.primeFactors, t ≤ p) (hsq : ¬ Squarefree n)
    (hnpow : ¬ ∃ a : ℕ, n = t^a) :
    ∃ g : ℕ → ℕ, (∀ p ∈ n.primeFactors, n.factorization p < g p) ∧
      (∀ p ∈ n.primeFactors, p ≤ g t) ∧ (∏ p ∈ n.primeFactors, g p)*t=n := by
  classical
  let S := n.primeFactors
  have nonempty : S.Nonempty := ⟨t, ht⟩
  let P := S.max' nonempty
  have hP : P ∈ S := Finset.max'_mem _ _
  have hmax (p) (hp : p ∈ S) : p ≤ P := Finset.le_max' _ _ hp
  have htP : t < P := by
    by_contra! same
    have one : S = {t} := by
      ext p
      simp only [Finset.mem_singleton]
      constructor
      · intro hp
        exact le_antisymm ((hmax p hp).trans same) (hleast p hp)
      · rintro rfl
        exact ht
    apply hnpow
    refine ⟨n.factorization t, ?_⟩
    have h := (Nat.prod_primeFactors_pow_factorization hn).symm
    change (∏ p ∈ S, p ^ n.factorization p) = n at h
    simpa [one] using h.symm
  have ht2 := (Nat.prime_of_mem_primeFactors ht).two_le
  rw [Nat.squarefree_iff_factorization_le_one hn] at hsq
  push Not at hsq
  obtain ⟨r, hr⟩ := hsq
  have hrs : r ∈ S := by
    change r ∈ n.primeFactors
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hr2 := (Nat.prime_of_mem_primeFactors (show r ∈ n.primeFactors from hrs)).two_le
  let e := fun p => n.factorization p
  let g := weight e t P r
  have dom (p) (hp : p ∈ S) := dominates (e := e) (t := t) (P := P) (r := r) (p := p)
    (Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors from hp)).two_le
    (by omega) hr2 htP.ne (by
      change 0 < n.factorization p
      change p ∈ n.primeFactors at hp
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      omega) (by exact hr) (by intro h; have := hleast r hrs; omega)
  refine ⟨g, fun p hp => (dom p hp).2, ?_, ?_⟩
  · intro p hp
    have pos : 0 < t ^ (e t - removed t t P r) := pow_pos (by omega) _
    change p ≤ weight e t P r t
    simp [weight, htP.ne]
    have := hmax p hp
    nlinarith
  · let left := fun p => p^(e p - removed p t P r)
    have rebuild (p) (hp : p ∈ S) :
        p^(e p) = left p * (if p=t then t else 1) * (if p=P then P else 1) *
          (if p=r then r else 1) := by
      have h := Nat.sub_add_cancel (dom p hp).1
      calc
        p^(e p) = p^((e p - removed p t P r) + removed p t P r) := congrArg (p^·) h.symm
        _ = _ := by
          simp only [pow_add, removed, left]
          by_cases pt : p=t <;> by_cases pP : p=P <;> by_cases pr : p=r <;>
            simp_all only [mark, if_true, if_false, pow_one, pow_zero, mul_one, one_mul] <;> ring
    have h := (Nat.prod_primeFactors_pow_factorization hn).symm
    change (∏ p ∈ S, p^(e p))=n at h
    rw [Finset.prod_congr rfl rebuild] at h
    simp only [Finset.prod_mul_distrib] at h
    change (∏ p ∈ S, left p * (if p=t then P else 1) * (if p=P then r else 1))*t=n
    simp only [Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', if_pos (show t ∈ S from ht), if_pos hP, if_pos hrs] at h ⊢
    simpa only [mul_comm,mul_assoc,mul_left_comm] using h

end OMA.DivisorDigits


namespace OMA.DivisorDigits
open Finset

/-- Positive integral factors dominate one plus the sum of their excesses over one. -/
lemma sum_pred_add_one_le_prod (S : Finset ℕ) (g : ℕ → ℕ)
    (hg : ∀ p ∈ S, 0 < g p) :
    (∑ p ∈ S, (g p-1))+1 ≤ ∏ p ∈ S, g p := by
  revert hg
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    intro hg
    have hgp : 0 < g p := hg p (Finset.mem_insert_self _ _)
    have hs := ih (fun q hq => hg q (Finset.mem_insert_of_mem hq))
    have hB : 1 ≤ ∏ q ∈ S, g q := by omega
    have hm := Nat.mul_le_mul_left (g p-1) hB
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      (g p-1)+(∑ q ∈ S, (g q-1))+1 = (g p-1)+((∑ q ∈ S, (g q-1))+1) := by omega
      _ ≤ (g p-1)+(∏ q ∈ S, g q) := Nat.add_le_add_left hs _
      _ ≤ (g p-1)*(∏ q ∈ S, g q)+(∏ q ∈ S, g q) :=
        Nat.add_le_add_right (by simpa only [mul_one] using hm) _
      _ = ((g p-1)+1)*(∏ q ∈ S, g q) := by ring
      _ = g p*(∏ q ∈ S, g q) := by rw [Nat.sub_add_cancel hgp]

/-- A distinguished base at most ten controls the product when g(t) bounds every base. -/
theorem base_bound (S : Finset ℕ) (t : ℕ) (g : ℕ → ℕ)
    (ht : t ∈ S) (ht10 : t ≤ 10) (hg : ∀ p ∈ S, 0 < g p)
    (hmax : ∀ p ∈ S, p ≤ g t) :
    (∏ p ∈ S, p^(g p-1)) ≤ 10^((∏ p ∈ S, g p)-1) := by
  let R := S.erase t
  let a := g t
  let B := ∏ p ∈ R, g p
  let s := ∑ p ∈ R, (g p-1)
  have ha : 0 < a := hg t ht
  have hs : s+1 ≤ B := sum_pred_add_one_le_prod R g
    (fun p hp => hg p (Finset.mem_erase.mp hp).2)
  have hab : a ≤ a*B := by
    simpa only [mul_one] using Nat.mul_le_mul_left a (show 1 ≤ B by omega)
  have hE : (a-1)+a*s ≤ a*B-1 := by
    calc
      _ ≤ (a-1)+a*(B-1) := Nat.add_le_add_left (Nat.mul_le_mul_left a (by omega)) _
      _ = a*B-1 := by rw [Nat.mul_sub, Nat.mul_one]; omega
  have hpowa : a ≤ 10^a :=
    (Nat.le_of_lt a.lt_two_pow_self).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) a)
  have hprod : (∏ p ∈ R, p^(g p-1)) ≤ (10^a)^s := by
    calc
      _ ≤ ∏ p ∈ R, (10^a)^(g p-1) := Finset.prod_le_prod' (fun p hp =>
        Nat.pow_le_pow_left ((hmax p (Finset.mem_erase.mp hp).2).trans hpowa) _)
      _ = _ := Finset.prod_pow_eq_pow_sum _ _ _
  have hfull : a*B = ∏ p ∈ S, g p := Finset.mul_prod_erase S g ht
  calc
    (∏ p ∈ S, p^(g p-1)) = t^(a-1)*(∏ p ∈ R, p^(g p-1)) :=
      (Finset.mul_prod_erase S (fun p => p^(g p-1)) ht).symm
    _ ≤ 10^(a-1)*(10^a)^s := Nat.mul_le_mul (Nat.pow_le_pow_left ht10 _) hprod
    _ = 10^((a-1)+a*s) := by rw [← pow_mul, ← pow_add]
    _ ≤ 10^(a*B-1) := Nat.pow_le_pow_right (by decide) hE
    _ = _ := by rw [hfull]

end OMA.DivisorDigits


namespace OMA.DivisorDigits

/-- Prime powers with prescribed exponent-plus-one values give the desired
divisor count, and increasing every original valuation keeps n as a divisor. -/
theorem realize {n : ℕ} (hn : n ≠ 0) (g : ℕ → ℕ)
    (hdom : ∀ p ∈ n.primeFactors, n.factorization p < g p) :
    let B := ∏ p ∈ n.primeFactors, p^(g p - 1)
    0 < B ∧ n ∣ B ∧ B.divisors.card = ∏ p ∈ n.primeFactors, g p := by
  classical
  let S := n.primeFactors
  let v : ℕ →₀ ℕ := Finsupp.onFinset S
    (fun p => if p ∈ S then g p - 1 else 0) (by intro p h; by_contra hp; simp [hp] at h)
  have val (p) (hp : p ∈ S) : v p = g p - 1 := by simp [v, hp]
  have supp : v.support = S := by
    ext p
    rw [Finsupp.mem_support_iff]
    by_cases hp : p ∈ S
    · have h := hdom p hp
      have hpos : 0 < n.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      simp [val p hp, hp]
      omega
    · simp [v,hp]
  let B := ∏ p ∈ S, p^(g p - 1)
  have positiveB : 0 < B := Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  have prod_eq : v.prod (· ^ ·) = B := by
    rw [Finsupp.prod, supp]
    exact Finset.prod_congr rfl (fun p hp => by rw [val p hp])
  have fac : B.factorization = v := by
    rw [← prod_eq]
    exact Nat.prod_pow_factorization_eq_self (fun p hp => Nat.prime_of_mem_primeFactors (supp ▸ hp))
  have primes : B.primeFactors = S := by rw [← Nat.support_factorization, fac, supp]
  refine ⟨positiveB, ?_, ?_⟩
  · apply (Nat.factorization_le_iff_dvd hn positiveB.ne').mp
    intro p
    rw [fac]
    by_cases hp : p ∈ S
    · have := hdom p hp
      rw [val p hp]
      omega
    · change p ∉ n.primeFactors at hp
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  · change B.divisors.card = _
    rw [Nat.card_divisors positiveB.ne', primes]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [fac, val p hp]
    have := hdom p hp
    omega

end OMA.DivisorDigits

namespace OMA.DivisorDigits

theorem small_prime_base {n t : ℕ} (hn : 0 < n) (ht : t ∈ n.primeFactors)
    (ht10 : t ≤ 10) (hleast : ∀ p ∈ n.primeFactors, t ≤ p) (hsq : ¬ Squarefree n)
    (hpow : ¬ ∃ a : ℕ, n = t^a) :
    ∃ B : ℕ, 0 < B ∧ n ∣ B ∧ B.divisors.card*t = n ∧ B^t ≤ 10^(n-1) := by
  obtain ⟨g,dom,hmax,prod⟩ := weights hn.ne' ht hleast hsq hpow
  let B := ∏ p ∈ n.primeFactors, p^(g p-1)
  obtain ⟨bp,dvd,card⟩ := realize hn.ne' g dom
  have bound := base_bound n.primeFactors t g ht ht10
    (fun p hp => Nat.zero_lt_of_lt (dom p hp)) hmax
  let m := ∏ p ∈ n.primeFactors, g p
  have hm : 0 < m := Finset.prod_pos (fun p hp => Nat.zero_lt_of_lt (dom p hp))
  have ht0 := (Nat.prime_of_mem_primeFactors ht).pos
  change m*t=n at prod
  refine ⟨B,bp,dvd,by rw [card]; exact prod,?_⟩
  have expon : (m-1)*t ≤ n-1 := by
    have h := Nat.sub_mul m 1 t
    simp only [one_mul] at h
    omega
  calc
    B^t ≤ (10^(m-1))^t := Nat.pow_le_pow_left bound t
    _ = 10^((m-1)*t) := (pow_mul _ _ _).symm
    _ ≤ 10^(n-1) := Nat.pow_le_pow_right (by decide) expon

end OMA.DivisorDigits

theorem OMA.solution : OMA.R_oeis_a182750_R1.H1 := by
  intro n hn even hsq _ hp
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even.two_dvd, hn.ne'⟩
  obtain ⟨B, bp, hd, hc, hb⟩ := OMA.DivisorDigits.small_prime_base hn h2 (by decide)
    (fun p h => (Nat.prime_of_mem_primeFactors h).two_le) hsq hp
  exact ⟨B, bp, hd, hc, by simpa [pow_two] using hb⟩
