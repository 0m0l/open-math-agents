import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2
import Mathlib

/-!
# Bounded search on square cofactors in McCranie's conjecture

Let r count distinct prime factors. The bound below is polynomial in k
for every fixed r. To prove it, find a gap between the sizes of the
primes and their full powers. Approximate each geometric sum at this
gap. The product is too close to (k+1)/k to differ from it and a
maximal-prime argument rules out equality.

For r at least four, write n as a square cofactor m times q^e, the
power of the unique prime of odd multiplicity. Both remaining tests
range over m in an explicit finite interval for each k and r.
For e = 1 a linear equation gives q. For e ≥ 5 two integer divisions
determine the base and the entire power. Neither test assumes the
existence of a hyperperfect number.
-/

-- Credit: @TexanJimBo
-- Prior work on this step by @Antamansid (desk notes 1870792,
-- 1870797 and 1870843) gives a recursive bound and a terminal
-- equation. Here we track a product of sizes instead of a common
-- maximum and recover the exceptional base without enumerating it.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/294197a77e1bd430e6339830195952a35973009b/reductions/HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R2.lean (via LTS Wiki)
-- The parent supplies the factorization and divisor-sum identities.
-- The gap and approximation arguments were developed jointly with
-- the parallel three-prime case for the same contributor.

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H2_R2

-- If every product of small entries forces another entry at most C times as large,
-- the product, multiplied by C, can at most square at each step.
lemma size_gap {α : Type} (s : Finset α) (w : α → ℕ) (C n : ℕ) (hC : 1 ≤ C)
    (hw : ∀ i ∈ s, 0 < w i) (hn : C ^ (2 ^ s.card) < n) :
    ∃ B : ℕ, 0 < B ∧ C * B < n ∧
      (∀ i ∈ s, w i ≤ B ∨ C * B < w i) ∧
      (∏ i ∈ s, if w i ≤ B then w i else 1) ≤ B := by
  classical
  by_contra bad
  have aux (t : ℕ) (ht : t ≤ s.card + 1) :
      ∃ u : Finset α, u ⊆ s ∧ u.card = t ∧ C * (∏ i ∈ u, w i) ≤ C ^ (2 ^ t) := by
    induction t with
    | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨u, hus, hcard, hprod⟩ := ih (by omega)
      let B := ∏ i ∈ u, w i
      have hpos : 0 < B := Finset.prod_pos fun i hi => hw i (hus hi)
      have hlt : C * B < n := lt_of_le_of_lt
        (hprod.trans (Nat.pow_le_pow_right hC (Nat.pow_le_pow_right (by decide) (by omega)))) hn
      have nextEntry : ∃ i ∈ s, i ∉ u ∧ w i ≤ C * B := by
        by_contra! miss
        have hmem (i : α) (hi : i ∈ u) : w i ≤ B := by
          have hp : 0 < ∏ j ∈ u.erase i, w j :=
            Finset.prod_pos fun j hj => hw j (hus (Finset.mem_of_mem_erase hj))
          exact (Nat.le_mul_of_pos_right _ hp).trans_eq (Finset.mul_prod_erase _ _ hi)
        refine bad ⟨B, hpos, hlt, fun i hi => ?_, ?_⟩
        · by_cases h : i ∈ u
          · exact Or.inl (hmem i h)
          · exact Or.inr (miss i hi h)
        · have he : s.filter (fun i => w i ≤ B) = u := by
            ext i
            rw [Finset.mem_filter]
            refine ⟨fun ⟨h, h'⟩ => ?_, fun hi => ⟨hus hi, hmem i hi⟩⟩
            by_contra hi
            exact (miss i h hi).not_ge (h'.trans (Nat.le_mul_of_pos_left _ hC))
          rw [← Finset.prod_filter, he]
      obtain ⟨i, hi, hiu, hiB⟩ := nextEntry
      refine ⟨insert i u, Finset.insert_subset hi hus, by rw [Finset.card_insert_of_notMem hiu, hcard], ?_⟩
      rw [Finset.prod_insert hiu, pow_succ 2 t, pow_mul, sq]
      change C * (w i * B) ≤ _
      rw [mul_left_comm]
      exact Nat.mul_le_mul (hiB.trans hprod) hprod
  obtain ⟨u, hus, hu, _⟩ := aux _ le_rfl
  have := Finset.card_le_card hus
  omega

-- Keep all approximation errors as inequalities between natural numbers.
lemma prod_close (s : Finset ℕ) (L : ℕ) (F G W : ℕ → ℕ)
    (hf : ∀ p ∈ s, F p ≤ 2 * W p) (hg : ∀ p ∈ s, G p ≤ 2 * W p)
    (he : ∀ p ∈ s, L * F p ≤ L * G p + W p) :
    L * (∏ p ∈ s, F p) ≤ L * (∏ p ∈ s, G p) +
      s.card * 2 ^ s.card * (∏ p ∈ s, W p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hin (i : ℕ) (hi : i ∈ s) : i ∈ insert p s := Finset.mem_insert.mpr (Or.inr hi)
    have h₁ := ih (fun i hi => hf i (hin i hi)) (fun i hi => hg i (hin i hi))
      (fun i hi => he i (hin i hi))
    have h₂ : (∏ i ∈ s, F i) ≤ 2 ^ s.card * (∏ i ∈ s, W i) := by
      calc
        _ ≤ ∏ i ∈ s, 2 * W i :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => hf i (hin i hi))
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hm := Finset.mem_insert_self p s
    have h₃ := Nat.mul_le_mul_right (∏ i ∈ s, F i) (he p hm)
    have h₄ := Nat.mul_le_mul_left (G p) h₁
    have h₅ := Nat.mul_le_mul_left (W p) h₂
    have h₆ := Nat.mul_le_mul_right (s.card * 2 ^ s.card * ∏ i ∈ s, W i) (hg p hm)
    rw [Finset.card_insert_of_notMem hp, pow_succ, Finset.prod_insert hp,
      Finset.prod_insert hp, Finset.prod_insert hp]
    linarith only [h₃, h₄, h₅, h₆, Nat.zero_le (W p * 2 ^ s.card * ∏ i ∈ s, W i)]

lemma single_close (p x y B L : ℕ) (hp : 2 ≤ p) (hx : 0 < x)
    (hgeom : y * (p - 1) + 1 = x * p)
    (hp' : p ≤ B ∨ L < p) (hx' : x ≤ B ∨ L < x)
    (a d : ℕ) (ha : a = if x ≤ B then y else if p ≤ B then p else 1)
    (hd : d = if x ≤ B then x else if p ≤ B then p - 1 else 1) :
    y * d ≤ 2 * (x * d) ∧ x * a ≤ 2 * (x * d) ∧
    L * (y * d) ≤ L * (x * a) + x * d ∧ L * (x * a) ≤ L * (y * d) + x * d := by
  have hpos : 0 < p - 1 := by omega
  have hsum : y ≤ 2 * x := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    have hmul := Nat.mul_le_mul_left x (show p ≤ 2 * (p - 1) by omega)
    linarith only [hmul, hgeom]
  have hbound : y * d ≤ 2 * (x * d) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hsum
  refine ⟨hbound, ?_⟩
  by_cases hsmall : x ≤ B
  · rw [ha, hd, if_pos hsmall, if_pos hsmall, mul_comm y x]
    rw [hd, if_pos hsmall, mul_comm y x] at hbound
    exact ⟨hbound, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  rw [ha, hd, if_neg hsmall, if_neg hsmall]
  by_cases hb : p ≤ B
  · rw [if_pos hb, if_pos hb]
    have hmul := Nat.mul_le_mul_left x (show p ≤ 2 * (p - 1) by omega)
    have hle : L ≤ x * (p - 1) := (hx'.resolve_left hsmall).le.trans
      (Nat.le_mul_of_pos_right _ hpos)
    rw [← hgeom] at hmul ⊢
    constructor
    · linarith only [hmul]
    constructor <;> linarith only [hle, Nat.zero_le L]
  · rw [if_neg hb, if_neg hb, mul_one, mul_one]
    have heq : y * (p-1) + 1 = x * (p-1) + x := by
      rw [hgeom, ← Nat.mul_succ, show (p - 1).succ = p by omega]
    have hy : x ≤ y := Nat.le_of_mul_le_mul_right (by omega) hpos
    have hL : L ≤ p - 1 := by have := hp'.resolve_left hb; omega
    refine ⟨by omega, ?_, (Nat.mul_le_mul_left L hy).trans (Nat.le_add_right _ _)⟩
    have h := Nat.mul_le_mul_right (y-x) hL
    rw [Nat.mul_sub, Nat.mul_sub, Nat.sub_le_iff_le_add] at h
    have hsub : (p-1) * y - (p-1) * x ≤ x := by
      rw [Nat.sub_le_iff_le_add]
      linarith only [heq]
    omega

/-- No product formed by keeping small prime powers, summing their geometric
tails to infinity for small bases with large powers, and dropping all large
bases can have exact abundancy (k+1)/k. A prime of k forces a tail to occur.
The largest such base would have to divide a smaller denominator. -/
lemma trunc_ne {k n B : ℕ} (ho : Odd k) (hk : 1 < k)
    (hgt : ∀ p : ℕ, p.Prime → p ∣ n → k < p) (A D : ℕ → ℕ)
    (ha : ∀ p ∈ n.primeFactors, A p = if p ^ n.factorization p ≤ B then ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i else if p ≤ B then p else 1)
    (hd : ∀ p ∈ n.primeFactors, D p = if p ^ n.factorization p ≤ B then p ^ n.factorization p else if p ≤ B then p - 1 else 1) :
    k * (∏ p ∈ n.primeFactors, A p) ≠ (k+1) * ∏ p ∈ n.primeFactors, D p := by
  intro he
  let S := n.primeFactors.filter fun p => ¬ p ^ n.factorization p ≤ B ∧ p ≤ B
  have key (r : ℕ) (hr : r.Prime) (hrk : ¬ r ∣ k + 1)
      (hleft : r ∣ k * ∏ p ∈ n.primeFactors, A p)
      (hexact : ∀ q ∈ n.primeFactors, q ^ n.factorization q ≤ B → r ≠ q) :
      ∃ q ∈ S, r < q := by
    rw [he] at hleft
    obtain ⟨q, hq, hrd⟩ := (hr.prime.dvd_finsetProd_iff D).mp
      ((hr.dvd_mul.mp hleft).resolve_left hrk)
    have hqp := Nat.prime_of_mem_primeFactors hq
    rw [hd q hq] at hrd
    split_ifs at hrd with heq hle
    · exact (hexact q hq heq ((Nat.prime_dvd_prime_iff_eq hr hqp).mp
        (hr.dvd_of_dvd_pow hrd))).elim
    · refine ⟨q, Finset.mem_filter.mpr ⟨hq, heq, hle⟩, ?_⟩
      have hq2 := hqp.two_le
      have := Nat.le_of_dvd (by omega : 0 < q - 1) hrd
      omega
    · exact (hr.not_dvd_one hrd).elim
  obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hne : S.Nonempty := by
    obtain ⟨q, hq, _⟩ := key r hr (fun h => hr.not_dvd_one ((Nat.dvd_add_right hrk).mp h))
      (dvd_mul_of_dvd_left hrk _) (by
        intro q hq _
        exact (lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < k) hrk)
          (hgt q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))).ne)
    exact ⟨q, hq⟩
  let p := S.max' hne
  have hp : p ∈ S := S.max'_mem hne
  obtain ⟨hpn, hbig, hsmall⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpn
  have hpk := hgt p hpp (Nat.dvd_of_mem_primeFactors hpn)
  have hpk' : k + 1 < p := by
    obtain ⟨a, ha'⟩ := ho
    rcases hpp.eq_two_or_odd with ht | ht <;> omega
  have hpa : p ∣ ∏ q ∈ n.primeFactors, A q := by
    have h := Finset.dvd_prod_of_mem A hpn
    rwa [ha p hpn, if_neg hbig, if_pos hsmall] at h
  obtain ⟨q, hq, hlt⟩ := key p hpp (fun h => (not_le_of_gt hpk') (Nat.le_of_dvd (by omega) h))
    (dvd_mul_of_dvd_right hpa _) (by
      rintro q _ heq rfl
      exact hbig heq)
  exact (not_lt_of_ge (S.le_max' q hq)) hlt

/-- The scaled discrepancy of non-equal integers exceeds the product error
plus the correction term in the hyperperfect equation. -/
lemma final_gap_many {k n a d s B E : ℕ} (hk : 1 < k) (hB : 0 < B) (hd : d ≤ B)
    (he : k * s + 1 = (k+1) * n + k) (hne : k * a ≠ (k+1) * d)
    (hn : (E + 1)*k*B < n)
    (h1 : (E + 1)*k*B * (s*d) ≤ (E + 1)*k*B * (n*a) + E * (n*d))
    (h2 : (E + 1)*k*B * (n*a) ≤ (E + 1)*k*B * (s*d) + E * (n*d)) : False := by
  have hpos : 0 < B * n := Nat.mul_pos hB (by omega)
  have herr := Nat.mul_le_mul_left E (Nat.mul_le_mul_left n hd)
  have hscale : (E + 1) * B * d * (k * s + 1) = (E + 1) * B * d * ((k+1) * n + k) :=
    congrArg (fun x : ℕ => (E + 1) * B * d * x) he
  rcases lt_or_gt_of_ne hne with h | h
  · have hstep := Nat.mul_le_mul_left ((E + 1) * B * n) (Nat.succ_le_of_lt h)
    have hcorr := Nat.mul_le_mul_left ((E + 1) * B * d) hk.le
    linarith only [hstep, hscale, hcorr, h1, herr, hpos]
  · have hstep := Nat.mul_le_mul_left ((E + 1) * B * n) (Nat.succ_le_of_lt h)
    have hcorr : (E + 1) * B * d * k < B * n := by
      calc
        (E + 1) * B * d * k = B * ((E + 1) * k * d) := by ring
        _ ≤ B * ((E + 1) * k * B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
        _ < B * n := Nat.mul_lt_mul_of_pos_left hn hB
    linarith only [hstep, hscale, hcorr, h2, herr, hpos, Nat.zero_le ((E + 1) * B * d)]

open HyperperfectNumber
open OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2.Lib


/-- For each fixed count of distinct prime factors the size of an odd-k
hyperperfect number is at most polynomial in k. The exponent comes from
two potential scales per prime, its base and its full prime power. -/
lemma bounded_support_size {k n r : ℕ} (ho : Odd k) (hk : 1 < k)
    (h : IsHyperperfect k n) (hgt : ∀ p : ℕ, p.Prime → p ∣ n → k < p)
    (hc : n.primeFactors.card = r) :
    n ≤ ((r * 2 ^ r + 1) * k) ^ (2 ^ (2 * r)) := by
  by_contra! hn
  let E := r * 2 ^ r
  have hC : 1 ≤ (E + 1) * k := Nat.mul_pos (Nat.succ_pos _) (by omega)
  have hn0 : n ≠ 0 := by have := h.2.1; omega
  let s := n.primeFactors
  let x := fun p : ℕ => p ^ n.factorization p
  let y := fun p : ℕ => ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i
  let w : ℕ ⊕ ℕ → ℕ := Sum.elim id x
  have xp (p : ℕ) (hp : p ∈ s) : 0 < x p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hw : ∀ i ∈ s.disjSum s, 0 < w i := by
    rintro (p | p) hi
    · exact (Nat.prime_of_mem_primeFactors (Finset.inl_mem_disjSum.mp hi)).pos
    · exact xp p (Finset.inr_mem_disjSum.mp hi)
  have hsize : ((E + 1) * k) ^ (2 ^ (s.disjSum s).card) < n := by
    rw [Finset.card_disjSum, show s.card = r from hc, ← two_mul]
    exact hn
  obtain ⟨B, hb, hlarge, hg, hprod⟩ := size_gap _ w ((E + 1)*k) n hC hw hsize
  let L := (E + 1)*k*B
  let A := fun p : ℕ => if x p ≤ B then y p else if p ≤ B then p else 1
  let D := fun p : ℕ => if x p ≤ B then x p else if p ≤ B then p-1 else 1
  have hne := trunc_ne (B := B) ho hk hgt A D (fun _ _ => rfl) (fun _ _ => rfl)
  have hden : (∏ p ∈ s, D p) ≤ B := by
    rw [Finset.prod_disjSum, ← Finset.prod_mul_distrib] at hprod
    refine le_trans (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) ?_) hprod
    intro p hp
    change D p ≤ (if p ≤ B then p else 1) * (if x p ≤ B then x p else 1)
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    dsimp only [D]
    split_ifs <;> first | exact Nat.le_mul_of_pos_left _ (by omega) | simp
  let F := fun p => y p * D p
  let G := fun p => x p * A p
  let W := fun p => x p * D p
  have single (p : ℕ) (hp : p ∈ s) :
      F p ≤ 2 * W p ∧ G p ≤ 2 * W p ∧
      L * F p ≤ L * G p + W p ∧ L * G p ≤ L * F p + W p := by
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    exact single_close p (x p) (y p) B L hp2 (xp p hp)
      ((geom_pred_mul (p := p) (by omega) (n.factorization p)).trans (pow_succ _ _))
      (hg _ (Finset.inl_mem_disjSum.mpr hp)) (hg _ (Finset.inr_mem_disjSum.mpr hp))
      (A p) (D p) rfl rfl
  have hf := fun i hi => (single i hi).1
  have hg' := fun i hi => (single i hi).2.1
  have upper := prod_close s L F G W hf hg' (fun i hi => (single i hi).2.2.1)
  have lower := prod_close s L G F W hg' hf (fun i hi => (single i hi).2.2.2)
  have eqx : (∏ i ∈ s, x i) = n := (n_prod hn0).symm
  have eqy : (∏ i ∈ s, y i) = ∑ i ∈ n.divisors, i := (sigma_prod hn0).symm
  simp only [F, G, W, Finset.prod_mul_distrib, eqx, eqy, show s.card = r from hc] at upper lower
  exact final_gap_many (E := E) hk hb hden (sigma_eq h) hne hlarge upper lower

/-- Unconditional finiteness for each fixed odd parameter and support size. -/
lemma finite_fixed_support {k : ℕ} (ho : Odd k) (hk : 1 < k) (r : ℕ) :
    {n : ℕ | IsHyperperfect k n ∧ n.primeFactors.card = r}.Finite := by
  apply (Set.finite_Iic (((r * 2 ^ r + 1) * k) ^ (2 ^ (2 * r)))).subset
  rintro n ⟨hn, hc⟩
  exact bounded_support_size ho hk hn
    (OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2.all_factors_gt hn) hc

/-- When the distinguished prime has exponent at least two, even its
base is forced by the remaining factor. The two divisions here recover
first the base and then the full prime power, in natural numbers. -/
lemma recover_prime_power {k S D q e : ℕ} (hk : 1 < k) (hS : k ≤ S) (hd : 0 < D)
    (hq : 1 < q) (he : 2 ≤ e)
    (hid : D * q^e + k = S * (∑ i ∈ Finset.range e, q^i) + 1) :
    S / D + 1 = q ∧ 0 < S - D*(q-1) ∧
    (S - D*(q-1)) ∣ (S + (k-1)*(q-1)) ∧
    (S + (k-1)*(q-1)) / (S - D*(q-1)) = q^e := by
  have hgeom : (∑ i ∈ Finset.range e, q^i) * (q-1) + 1 = q^e := by
    have h := geom_sum_mul_add (q-1) e
    rwa [Nat.sub_add_cancel hq.le] at h
  have hb : D*(q-1)*q^e + (S + (k-1)*(q-1)) = S*q^e := by
    have h₁ := congrArg (fun t : ℕ => t * (q-1)) hid
    have h₂ := congrArg (fun t : ℕ => S * t) hgeom
    have h₃ := congrArg (fun t : ℕ => t * (q-1)) (Nat.sub_add_cancel hk.le)
    linarith only [h₁, h₂, h₃]
  have hlo : D*(q-1) < S := by
    by_contra! h
    have := Nat.mul_le_mul_right (q^e) h
    omega
  have hhi : S < D*q := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le he
    rw [show e = j + 1 + 1 by omega, Finset.sum_range_succ, pow_succ q (j+1)] at hid
    have ht : 1 ≤ ∑ i ∈ Finset.range (j+1), q^i := by
      have h := Finset.single_le_sum (f := fun i => q^i) (fun i _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos j))
      rwa [pow_zero] at h
    by_contra! h
    have h₁ := Nat.mul_le_mul_left S ht
    have h₂ := Nat.mul_le_mul_right (q^(j+1)) h
    linarith only [hid, h₁, h₂, hS]
  have hfloor : S / D + 1 = q := by
    have h₁ : q - 1 ≤ S / D := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hlo.le)
    have h₂ : S / D < q := (Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hhi)
    omega
  have hpow : S + (k-1)*(q-1) = (S-D*(q-1))*q^e := by
    rw [Nat.sub_mul S (D*(q-1)) (q^e)]
    omega
  refine ⟨hfloor, Nat.sub_pos_of_lt hlo, ⟨_, hpow⟩, ?_⟩
  rw [hpow, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hlo)]

/-- A single exceptional prime. A square m fixes the only possible
base q. For fixed k and r this leaves a finite primality test. -/
def H1 : Prop :=
  ∀ k r m : ℕ, Odd k → 1 < k → 4 ≤ r → 0 < m → m.primeFactors.card + 1 = r →
    (∀ p : ℕ, Even (m.factorization p)) → (∀ p ∈ m.primeFactors, k < p) →
    m ≤ ((r * 2 ^ r + 1) * k) ^ (2 ^ (2 * r)) →
    let S := k * (∑ d ∈ m.divisors, d)
    let D := (k+1)*m - S
    let N := S + 1 - k
    let q := N / D
    0 < D → D ∣ N → k < q → q % 4 = 1 → ¬ q ∣ m →
    q*m ≤ ((r * 2 ^ r + 1) * k) ^ (2 ^ (2 * r)) → ¬ q.Prime

/-- For a higher exceptional prime power both q and the entire power V
are forced. No free exponent or unspecified prime remains. The divisibility
test can eliminate a candidate before testing for a prime power. -/
def H2 : Prop :=
  ∀ k r m : ℕ, Odd k → 1 < k → 4 ≤ r → 0 < m → m.primeFactors.card + 1 = r →
    (∀ p : ℕ, Even (m.factorization p)) → (∀ p ∈ m.primeFactors, k < p) →
    m ≤ ((r * 2 ^ r + 1) * k) ^ (2 ^ (2 * r)) →
    let S := k * (∑ d ∈ m.divisors, d)
    let D := (k+1)*m - S
    let q := S / D + 1
    let U := S + (k-1)*(q-1)
    let W := S - D*(q-1)
    let V := U / W
    0 < D → k < q → q % 4 = 1 → ¬ q ∣ m → q.Prime →
    0 < W → W ∣ U → V*m ≤ ((r * 2 ^ r + 1) * k) ^ (2 ^ (2 * r)) →
    5 ≤ V.factorization q → V.factorization q % 4 = 1 → V ≠ q ^ V.factorization q

theorem main : H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2.H2 := by
  intro h1 h2 k n ho hk h hg _ heuler _
  by_contra! hc
  let r := n.primeFactors.card
  have hr : 4 ≤ r := hc
  have hn : n ≠ 0 := by have := h.2.1; omega
  have hb := bounded_support_size (r := r) ho hk h hg rfl
  obtain ⟨q, hq, hq4, he4, hpar⟩ := heuler
  let e := n.factorization q
  let m := n / q^e
  change e % 4 = 1 at he4
  have he : 0 < e := by omega
  have hqn : q ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact he.ne'
  have hqk := hg q hq (Nat.dvd_of_mem_primeFactors hqn)
  have hm : 0 < m := Nat.ordCompl_pos q hn
  have hsplit : q^e * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hmb := (Nat.le_mul_of_pos_left m (pow_pos hq.pos e)).trans (hsplit.le.trans hb)
  have hmf : m.factorization = n.factorization.erase q := Nat.factorization_ordCompl n q
  have hmc : m.primeFactors.card + 1 = r := by
    rw [← Nat.support_factorization, hmf, Finsupp.support_erase,
      Nat.support_factorization, Finset.card_erase_of_mem hqn]
    change r - 1 + 1 = r
    omega
  have hme (p : ℕ) : Even (m.factorization p) := by
    rw [hmf]
    by_cases hp : p = q
    · rw [hp, Finsupp.erase_same]
      exact ⟨0, rfl⟩
    · rw [Finsupp.erase_ne hp]
      exact hpar p hp
  have hmg (p : ℕ) (hp : p ∈ m.primeFactors) : k < p :=
    hg p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans ⟨q^e,
      hsplit.symm.trans (mul_comm _ _)⟩)
  have hnd : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn
  let S := k * (∑ d ∈ m.divisors, d)
  let D := (k+1)*m - S
  let T := ∑ i ∈ Finset.range e, q^i
  have hsum : (∑ d ∈ n.divisors, d) = (T + q^e) * (∑ d ∈ m.divisors, d) := by
    have hcop : Nat.Coprime (q^e) m := (Nat.coprime_ordCompl hq hn).pow_left _
    rw [← hsplit, ← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ArithmeticFunction.sigma_one_apply_prime_pow hq, Finset.sum_range_succ]
  have hmain : S * T + S * q^e + 1 = (k+1)*m * q^e + k := by
    have hsig := sigma_eq h
    rw [hsum, ← hsplit] at hsig
    dsimp only [S]
    linarith only [hsig]
  have hT : 1 ≤ T := by
    have hh := Finset.single_le_sum (f := fun i => q^i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr he)
    rw [pow_zero] at hh
    exact hh
  have hS : k ≤ S := Nat.le_mul_of_pos_right k (Finset.single_le_sum
    (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hm.ne'))
  have hpos : S < (k+1)*m := by
    by_contra! hh
    have hmul := Nat.mul_le_mul_right (q^e) hh
    have hlow := hS.trans (Nat.le_mul_of_pos_right S hT)
    omega
  have hd : 0 < D := Nat.sub_pos_of_lt hpos
  have hid : D * q^e + k = S * T + 1 := by
    have hx := Nat.mul_le_mul_right (q^e) hpos.le
    dsimp only [D]
    rw [Nat.sub_mul]
    omega
  have hfull := hsplit.le.trans hb
  by_cases hone : e = 1
  · have hqeq : S + 1 - k = D * q := by
      have ht : T = 1 := by simp [T, hone]
      rw [hone, pow_one, ht, mul_one] at hid
      omega
    have hquot : (S+1-k)/D = q := by rw [hqeq, Nat.mul_div_cancel_left _ hd]
    have htest := h1 k r m ho hk hr hm hmc hme hmg hmb hd ⟨q, hqeq⟩
    change k < (S+1-k)/D → (S+1-k)/D % 4 = 1 → ¬ (S+1-k)/D ∣ m →
      ((S+1-k)/D)*m ≤ ((r * 2 ^ r + 1) * k) ^ (2 ^ (2 * r)) → ¬ Nat.Prime ((S+1-k)/D) at htest
    rw [hquot] at htest
    rw [hone, pow_one] at hfull
    exact htest hqk hq4 hnd hfull hq
  · have he5 : 5 ≤ e := by omega
    obtain ⟨hbase, hw, hdv, hv⟩ := recover_prime_power (e := e) hk hS hd hq.one_lt (by omega) hid
    let Q := S / D + 1
    let U := fun z : ℕ => S + (k-1)*(z-1)
    let W := fun z : ℕ => S - D*(z-1)
    let V := fun z : ℕ => U z / W z
    have htest : k < Q → Q % 4 = 1 → ¬ Q ∣ m → Q.Prime →
        0 < W Q → W Q ∣ U Q →
        V Q*m ≤ ((r * 2 ^ r + 1) * k) ^ (2 ^ (2 * r)) →
        5 ≤ (V Q).factorization Q → (V Q).factorization Q % 4 = 1 →
        V Q ≠ Q ^ (V Q).factorization Q :=
      h2 k r m ho hk hr hm hmc hme hmg hmb hd
    rw [show Q = q from hbase] at htest
    have htest' := htest hqk hq4 hnd hq hw hdv
    change V q = q^e at hv
    rw [hv, Nat.factorization_pow_self hq] at htest'
    exact htest' hfull he5 he4 rfl

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R2_H2_R2
