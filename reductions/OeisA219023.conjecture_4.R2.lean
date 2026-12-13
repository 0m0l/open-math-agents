import FormalConjectures.OEIS.«219023»
import Mathlib

-- Reduction OeisA219023.conjecture_4.R2 of Primes $p < n$ with $n^2 - n + p$ and $n^2 + n - p$ prime — conjecture 4
-- Credit: @kumagi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A sieve and two Liouville moments for Sun's fourth conjecture

For p in (n,2n) write A = n²−n−p and B = n²+n+p. Sift pAB by
primes q with q⁶ ≤ n⁵. Every survivor has p prime and each of A
and B prime or semiprime. Hence the count of actual witnesses can
be recovered from the number of survivors and two signed moments.
We also count survivors on complete periods at arbitrary sieve levels.
-/

namespace OMA.R_OeisA219023_conjecture_4_R2

open Finset ArithmeticFunction

lemma interval_unique {b x y : ℕ} {P : Finset ℕ} (hp : ∀ q ∈ P, Nat.Prime q)
    (hx : x ∈ Ico b (b + ∏ q ∈ P, q)) (hy : y ∈ Ico b (b + ∏ q ∈ P, q))
    (h : ∀ q ∈ P, x % q = y % q) : x = y := by
  have aux (u v : ℕ) (hu : u ∈ Ico b (b + ∏ q ∈ P, q))
      (hv : v ∈ Ico b (b + ∏ q ∈ P, q)) (huv : u < v)
      (e : ∀ q ∈ P, u % q = v % q) : False := by
    have sub : P ⊆ (v-u).primeFactors := by
      intro q hq
      exact (hp q hq).mem_primeFactors
        ((Nat.modEq_iff_dvd' huv.le).mp (e q hq)) (by omega)
    have hd : (∏ q ∈ P, q) ∣ v-u :=
      dvd_trans (prod_dvd_prod_of_subset _ _ (fun q => q) sub) (Nat.prod_primeFactors_dvd _)
    have hle := Nat.le_of_dvd (by omega : 0 < v-u) hd
    rw [mem_Ico] at hu hv
    omega
  exact le_antisymm (le_of_not_gt fun e => aux y x hy hx e (fun q hq => (h q hq).symm))
    (le_of_not_gt fun e => aux x y hx hy e h)

/-- A complete period starting anywhere has the product of the
individual allowed counts, including in the presence of collisions
between forbidden residues. -/
lemma period_card (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    (G : ℕ → Finset ℕ) (hG : ∀ q ∈ P, G q ⊆ range q) (b : ℕ) :
    ((Ico b (b + ∏ q ∈ P, q)).filter fun m => ∀ q ∈ P, m % q ∈ G q).card =
    ∏ q ∈ P, (G q).card := by
  classical
  let S := (Ico b (b + ∏ q ∈ P, q)).filter fun m => ∀ q ∈ P, m % q ∈ G q
  let f : S → (∀ q : P, ↥(G q)) :=
    fun m q => ⟨m.val % q.val, (mem_filter.mp m.property).2 q q.property⟩
  have hi : Function.Injective f := by
    intro m n e
    apply Subtype.ext
    apply interval_unique hp (mem_filter.mp m.property).1 (mem_filter.mp n.property).1
    intro q hq
    exact congrArg Subtype.val (congrFun e ⟨q,hq⟩)
  have hs : Function.Surjective f := by
    intro r
    let a := fun q => if h : q ∈ P then (r ⟨q,h⟩).val + (q-b%q) else 0
    have hn : ∀ q ∈ P, q ≠ 0 := fun q h => (hp q h).ne_zero
    have hcop : Set.Pairwise (↑P : Set ℕ) (Function.onFun Nat.Coprime (fun q => q)) :=
      fun _ h _ h' hne => (Nat.coprime_primes (hp _ h) (hp _ h')).mpr hne
    let t := Nat.chineseRemainderOfFinset a (fun q => q) P hn hcop
    have ht : (t:ℕ) < ∏ q ∈ P, q := Nat.chineseRemainderOfFinset_lt_prod _ _ hn hcop
    have he (q : ℕ) (hq : q ∈ P) : (b+t.val) % q = (r ⟨q,hq⟩).val := by
      have e := (t.property q hq).add_left b
      have hl := Nat.mod_lt b (hp q hq).pos
      have ez : b + (q-b%q) ≡ 0 [MOD q] := by
        calc
          _ ≡ b%q + (q-b%q) [MOD q] := (Nat.mod_modEq _ _).symm.add_right _
          _ = q := by omega
          _ ≡ 0 [MOD q] := Nat.modulus_modEq_zero
      unfold a at e
      rw [dif_pos hq, add_left_comm] at e
      have hrem := e.trans (ez.add_left (r ⟨q,hq⟩).val)
      rw [add_zero] at hrem
      exact Eq.trans hrem (Nat.mod_eq_of_lt
        (mem_range.mp (hG q hq (r ⟨q,hq⟩).property)))
    have hm : b+t.val ∈ S := by
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, fun q hq => ?_⟩
      rw [he q hq]
      exact (r ⟨q,hq⟩).property
    refine ⟨⟨b+t.val, hm⟩, ?_⟩
    funext q
    exact Subtype.ext (he q q.property)
  have h := Fintype.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
  rw [Fintype.card_pi, Fintype.card_coe] at h
  simp only [Fintype.card_coe] at h
  exact h.trans (prod_coe_sort P (fun q => (G q).card))


lemma many_periods (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    (G : ℕ → Finset ℕ) (hG : ∀ q ∈ P, G q ⊆ range q) (b k : ℕ) :
    ((Ico b (b + k * ∏ q ∈ P, q)).filter fun m => ∀ q ∈ P, m % q ∈ G q).card =
      k * ∏ q ∈ P, (G q).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    let Q := ∏ q ∈ P, q
    rw [Nat.succ_mul, ← add_assoc, ← Ico_union_Ico_eq_Ico
      (show b ≤ b + k*Q by omega) (show b+k*Q ≤ b+k*Q+Q by omega),
      filter_union, card_union_of_disjoint (disjoint_filter_filter
        (Ico_disjoint_Ico_consecutive _ _ _)), ih, period_card P hp G hG, Nat.succ_mul]

lemma forbidden_sum (a p q : ℕ) (hq : 0 < q) :
    q ∣ a+p ↔ p % q = (q-a%q)%q := by
  have hz : a + (q-a%q) ≡ 0 [MOD q] := by
    calc
      _ ≡ a%q + (q-a%q) [MOD q] := (Nat.mod_modEq a q).symm.add_right _
      _ = q := by have := Nat.mod_lt a hq; omega
      _ ≡ 0 [MOD q] := Nat.modulus_modEq_zero
  rw [← Nat.modEq_zero_iff_dvd]
  change _ ↔ p ≡ q-a%q [MOD q]
  exact ⟨fun h => (Nat.ModEq.refl a).add_left_cancel (h.trans hz.symm),
    fun h => (h.add_left a).trans hz⟩

lemma local_test {n p q : ℕ} (hq : Nat.Prime q) (h : p ≤ n^2-n) :
    p % q ∈ range q \ {0, (n^2-n)%q, (q-(n^2+n)%q)%q} ↔
      ¬q ∣ p*(n^2-n-p)*(n^2+n+p) := by
  have h0 : q ∣ p ↔ p%q = 0 := Nat.dvd_iff_mod_eq_zero
  have h1 : q ∣ n^2-n-p ↔ p%q = (n^2-n)%q := (Nat.modEq_iff_dvd' h).symm
  simp only [mem_sdiff, mem_range, Nat.mod_lt p hq.pos, true_and, mem_insert,
    mem_singleton, hq.dvd_mul, forbidden_sum (n^2+n) p q hq.pos, h0, h1, or_assoc]

lemma local_size (n q : ℕ) (hq : q.Prime) :
    max 1 (q-3) ≤ (range q \ {0, (n^2-n)%q, (q-(n^2+n)%q)%q}).card := by
  let T : Finset ℕ := {0, (n^2-n)%q, (q-(n^2+n)%q)%q}
  have bound : q-3 ≤ (range q \ T).card := by
    have h : T.card ≤ 3 := by
      unfold T
      apply le_trans (card_insert_le _ _)
      exact Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))
    have hl := le_card_sdiff T (range q)
    rw [card_range] at hl
    omega
  refine max_le ?_ bound
  by_cases h : 4 ≤ q
  · exact le_trans (by omega : 1 ≤ q-3) bound
  have h2 := hq.two_le
  have he : n^2-n = n*(n-1) := by rw [Nat.mul_sub, mul_one, sq]
  rw [he]
  interval_cases q
  · apply card_pos.mpr
    refine ⟨1, ?_⟩
    simp only [mem_sdiff, mem_range, mem_insert, mem_singleton,
      Nat.mul_mod n (n-1) 2, Nat.add_mod (n^2) n 2, Nat.pow_mod n 2 2]
    rcases (by omega : n%2 = 0 ∨ n%2 = 1) with h | h <;> rw [h] <;> norm_num
    omega
  · apply card_pos.mpr
    by_cases h1 : n%3 = 1
    · refine ⟨2, ?_⟩
      simp only [mem_sdiff, mem_range, mem_insert, mem_singleton,
        Nat.mul_mod n (n-1) 3, Nat.add_mod (n^2) n 3, Nat.pow_mod n 2 3, h1]
      norm_num
      omega
    · refine ⟨1, ?_⟩
      simp only [mem_sdiff, mem_range, mem_insert, mem_singleton,
        Nat.mul_mod n (n-1) 3, Nat.add_mod (n^2) n 3, Nat.pow_mod n 2 3]
      rcases (by omega : n%3 = 0 ∨ n%3 = 2) with hr | hr <;> rw [hr] <;> norm_num
      omega


/-- Complete periods give an unconditional lower bound in the
original open interval for any chosen set of sieving primes. -/
lemma partial_sieve {n : ℕ} (hn : 4517 < n) (P : Finset ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) :
    ((n-1) / (∏ q ∈ P, q)) * (∏ q ∈ P, max 1 (q-3)) ≤
      ((Ioo n (2*n)).filter fun p => ∀ q ∈ P, ¬q ∣ p*(n^2-n-p)*(n^2+n+p)).card := by
  let G := fun q : ℕ => range q \ {0, (n^2-n)%q, (q-(n^2+n)%q)%q}
  let Q := ∏ q ∈ P, q
  let k := (n-1)/Q
  have hmul : k*Q ≤ n-1 := Nat.div_mul_le_self _ _
  have hG : ∀ q ∈ P, G q ⊆ range q := fun _ _ => sdiff_subset
  have hprod : (∏ q ∈ P, max 1 (q-3)) ≤ ∏ q ∈ P, (G q).card :=
    prod_le_prod' (fun q hq => local_size n q (hp q hq))
  refine (Nat.mul_le_mul_left k hprod).trans ?_
  rw [← many_periods P hp G hG (n+1) k]
  apply card_le_card
  intro p h
  obtain ⟨hi,hg⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  change p < n+1+k*Q at hu
  have ht : p < 2*n := by omega
  have hs : p ≤ n^2-n := by have : 3*n ≤ n^2 := by nlinarith
                            omega
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,ht⟩,
    fun q hq => (local_test (hp q hq) hs).mp (hg q hq)⟩

lemma small_wheel {n : ℕ} (hn : 4517 < n) :
    ((n-1)/2310)*64 ≤ ((Ioo n (2*n)).filter fun p =>
      ∀ q ∈ ({2,3,5,7,11} : Finset ℕ), ¬q ∣ p*(n^2-n-p)*(n^2+n+p)).card := by
  have hp : ∀ q ∈ ({2,3,5,7,11} : Finset ℕ), q.Prime := by decide
  have h := partial_sieve hn _ hp
  norm_num [prod_insert] at h ⊢
  exact h

lemma few_factors {m : ℕ} (hm : 1 < m) (hc : m < m.minFac^3) :
    m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r := by
  by_cases h : m.Prime
  · exact .inl h
  have hp := Nat.minFac_prime hm.ne'
  obtain ⟨d, he⟩ := Nat.minFac_dvd m
  have hd : 1 < d := by
    by_contra! hle
    interval_cases d
    · simp at he; omega
    · rw [mul_one] at he
      exact h (he.symm ▸ hp)
  refine .inr ⟨m.minFac, d, hp, ?_, he⟩
  by_contra hnp
  have hle := Nat.minFac_sq_le_self (by omega : 0 < d) hnp
  have hdiv : d.minFac ∣ m := (Nat.minFac_dvd d).trans ⟨m.minFac, he.trans (mul_comm _ _)⟩
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime hd.ne').two_le hdiv
  have hsq := (Nat.pow_le_pow_left hmin 2).trans hle
  exact hc.not_ge (calc
    m.minFac^3 = m.minFac * m.minFac^2 := by ring
    _ ≤ m.minFac * d := Nat.mul_le_mul_left _ hsq
    _ = m := he.symm)

lemma prime_sign {m : ℕ} (hm : m.Prime) : liouville m = -1 := by
  rw [liouville_apply hm.ne_zero, cardFactors_apply, Nat.primeFactorsList_prime hm]
  rfl

lemma rough_sign {m : ℕ} (hm : 1 < m) (hc : m < m.minFac^3) :
    1 - liouville m = if m.Prime then (2:ℤ) else 0 := by
  split_ifs with h
  · rw [prime_sign h]
    norm_num
  obtain ⟨q,r,hq,hr,he⟩ := (few_factors hm hc).resolve_left h
  rw [he, liouville_apply_mul, prime_sign hq, prime_sign hr]
  norm_num


lemma size_bounds {n p : ℕ} (hn : 4517 < n) (hp : p ∈ Ioo n (2*n)) :
    n < n^2-n-p ∧ n < n^2+n+p ∧ n^2-n-p ≤ 2*n^2 ∧ n^2+n+p ≤ 2*n^2 := by
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hp
  have : 5*n ≤ n^2 := by nlinarith
  omega

lemma inherit_cutoff {n m N : ℕ} (hm : 1 < m) (hd : m ∣ N)
    (hr : n^5 < N.minFac^6) : n^5 < m.minFac^6 :=
  hr.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd
    (Nat.minFac_prime hm.ne').two_le ((Nat.minFac_dvd m).trans hd)) 6)

lemma below_cube {n m : ℕ} (hn : 4517 < n) (hm : m ≤ 2*n^2)
    (hr : n^5 < m.minFac^6) : m < m.minFac^3 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    m^2 ≤ (2*n^2)^2 := Nat.pow_le_pow_left hm _
    _ = 4*n^4 := by ring
    _ ≤ n^5 := by rw [pow_succ' n 4]; exact Nat.mul_le_mul_right _ (by omega)
    _ < m.minFac^6 := hr
    _ = (m.minFac^3)^2 := by ring

lemma sifted {n p : ℕ} (hn : 4517 < n) (hp : p ∈ Ioo n (2*n))
    (hr : n^5 < (p*(n^2-n-p)*(n^2+n+p)).minFac^6) :
    p.Prime ∧ n^2-n-p < (n^2-n-p).minFac^3 ∧ n^2+n+p < (n^2+n+p).minFac^3 := by
  obtain ⟨ha,hb,ha',hb'⟩ := size_bounds hn hp
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hp
  refine ⟨?_, below_cube hn ha' (inherit_cutoff (by omega)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hr),
    below_cube hn hb' (inherit_cutoff (by omega) (dvd_mul_left _ _) hr)⟩
  have hrp := inherit_cutoff (by omega : 1 < p)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hr
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) h
  exact hrp.not_ge (calc
    p.minFac^6 = (p.minFac^2)^3 := by ring
    _ ≤ (2*n)^3 := Nat.pow_le_pow_left (hs.trans hu.le) _
    _ = 8*n^3 := by ring
    _ ≤ n^2*n^3 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n^5 := by ring)

lemma keep_witness {n p : ℕ} (hn : 4517 < n) (hp : p ∈ Ioo n (2*n))
    (h : p.Prime ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime) :
    n^5 < (p*(n^2-n-p)*(n^2+n+p)).minFac^6 := by
  let m := p*(n^2-n-p)*(n^2+n+p)
  obtain ⟨ha,hb,_,_⟩ := size_bounds hn hp
  have hl := (mem_Ioo.mp hp).1
  have hm : 1 < m := by
    unfold m
    exact one_lt_mul_of_lt_of_le
      (one_lt_mul_of_lt_of_le h.1.one_lt h.2.1.one_lt.le) h.2.2.one_lt.le
  have hq := Nat.minFac_prime hm.ne'
  have hgt : n < m.minFac := by
    have hd := Nat.minFac_dvd m
    unfold m at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · exact (h.1.dvd_iff_eq hq.ne_one).mp hd ▸ hl
      exact (h.2.1.dvd_iff_eq hq.ne_one).mp hd ▸ ha
    exact (h.2.2.dvd_iff_eq hq.ne_one).mp hd ▸ hb
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left hgt (by decide : 5 ≠ 0))
    (Nat.pow_le_pow_right hq.pos (by decide : 5 ≤ 6))


/-- The mixed moment tracks the sign of the product. In particular
two semiprimes have the same mixed sign as two primes. -/
lemma witness_identity {n : ℕ} (hn : 4517 < n) :
    let S := (Ioo n (2*n)).filter fun p => n^5 < (p*(n^2-n-p)*(n^2+n+p)).minFac^6
    let W := (Ioo n (2*n)).filter fun p => p.Prime ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime
    4 * (W.card : ℤ) = S.card -
      (∑ p ∈ S, (liouville (n^2-n-p) + liouville (n^2+n+p))) +
      (∑ p ∈ S, liouville ((n^2-n-p)*(n^2+n+p))) := by
  intro S W
  have he : W = S.filter fun p => p.Prime ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
    ext p
    simp only [S, W, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, keep_witness hn h.1 h.2⟩, h.2⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  rw [he, ← sum_boole, mul_sum]
  have hcard : (S.card : ℤ) = ∑ _p ∈ S, (1:ℤ) := by simp
  rw [hcard, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi, hr⟩ := mem_filter.mp hp
  obtain ⟨hprime, hca, hcb⟩ := sifted hn hi hr
  obtain ⟨ha,hb,_,_⟩ := size_bounds hn hi
  have hsa := rough_sign (by omega : 1 < n^2-n-p) hca
  have hsb := rough_sign (by omega : 1 < n^2+n+p) hcb
  rw [liouville_apply_mul]
  have hmul := congrArg₂ (fun a b : ℤ => a*b) hsa hsb
  by_cases h1 : (n^2-n-p).Prime <;> by_cases h2 : (n^2+n+p).Prime <;>
    simp only [hprime, h1, h2, true_and, false_and, if_true, if_false] at hmul ⊢ <;>
    linarith


/-- One intersection of local conditions has discrepancy bounded
by the number of residue tuples, regardless of the period length. -/
lemma intersection_error (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    (G : ℕ → Finset ℕ) (hG : ∀ q ∈ P, G q ⊆ range q) (b L : ℕ) :
    |((((Ico b (b+L)).filter fun m => ∀ q ∈ P, m%q ∈ G q).card : ℚ) -
      L * ∏ q ∈ P, ((G q).card : ℚ) / q)| ≤ ∏ q ∈ P, ((G q).card : ℚ) := by
  let Q := ∏ q ∈ P, q
  let D := ∏ q ∈ P, (G q).card
  let k := L/Q
  let C := fun u => ((Ico b (b+u)).filter fun m => ∀ q ∈ P, m%q ∈ G q).card
  have hQ : 0 < Q := prod_pos fun q hq => (hp q hq).pos
  have hmono {u v : ℕ} (h : u ≤ v) : C u ≤ C v := by
    apply card_le_card
    apply filter_subset_filter
    intro x hx
    rw [mem_Ico] at hx ⊢
    omega
  have hlo : k*Q ≤ L := Nat.div_mul_le_self _ _
  have hhi : L < (k+1)*Q := (Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self k)
  have h1 : k*D ≤ C L := (many_periods P hp G hG b k).symm.le.trans (hmono hlo)
  have h2 : C L ≤ (k+1)*D := (hmono hhi.le).trans (many_periods P hp G hG b (k+1)).le
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  change |(C L:ℚ) - L * ((D:ℚ) / Q)| ≤ (D:ℚ)
  have hQ' : (0:ℚ) < Q := by exact_mod_cast hQ
  have h3 : (k:ℚ) ≤ L / (Q:ℚ) := (le_div_iff₀ hQ').mpr (by exact_mod_cast hlo)
  have h4 : (L:ℚ)/Q ≤ (k:ℚ)+1 := (div_le_iff₀ hQ').mpr (by exact_mod_cast hhi.le)
  have h1' : (k:ℚ)*D ≤ C L := by exact_mod_cast h1
  have h2' : (C L:ℚ) ≤ (k+1:ℚ)*D := by exact_mod_cast h2
  rw [show (L:ℚ)*(D/Q) = (L:ℚ)/Q*D by ring]
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℚ) D)]
  · linarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℚ) D)]

lemma sieve_expansion (P I : Finset ℕ) (F : ℕ → Finset ℕ) :
    (((I.filter fun m => ∀ q ∈ P, m%q ∉ F q).card) : ℚ) =
      ∑ T ∈ P.powerset, (-1:ℚ)^T.card *
        ((I.filter fun m => ∀ q ∈ T, m%q ∈ F q).card : ℚ) := by
  rw [← sum_boole]
  calc
    _ = ∑ m ∈ I, ∏ q ∈ P, (1 + if m%q ∈ F q then (-1:ℚ) else 0) := by
      apply sum_congr rfl
      intro m _
      have he (q : ℕ) : (1 + if m%q ∈ F q then (-1:ℚ) else 0) =
          if m%q ∉ F q then 1 else 0 := by by_cases h : m%q ∈ F q <;> simp [h]
      simp_rw [he]
      rw [prod_ite_zero]
      simp
    _ = _ := by
      simp_rw [prod_one_add]
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      rw [← sum_boole, mul_sum]
      apply sum_congr rfl
      intro m _
      rw [prod_ite_zero, prod_const]
      split <;> simp

/-- Inclusion-exclusion pays for forbidden residue tuples,
not the potentially much larger product of the primes. -/
lemma sieve_error (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    (F : ℕ → Finset ℕ) (hF : ∀ q ∈ P, F q ⊆ range q) (b L : ℕ) :
    |((((Ico b (b+L)).filter fun m => ∀ q ∈ P, m%q ∉ F q).card : ℚ) -
      L * ∏ q ∈ P, (1 - ((F q).card : ℚ)/q))| ≤ ∏ q ∈ P, (1 + ((F q).card : ℚ)) := by
  rw [sieve_expansion]
  simp_rw [sub_eq_add_neg (1:ℚ)]
  rw [prod_one_add, prod_one_add, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro T hT
  have sub := mem_powerset.mp hT
  rw [prod_neg, mul_left_comm (L:ℚ), ← mul_sub, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]
  exact intersection_error T (fun q hq => hp q (sub hq)) F (fun q hq => hF q (sub hq)) b L


lemma local_ratio {q v : ℕ} (hq : q.Prime) (hv : v < q) (h3 : v ≤ 3) :
    (1:ℚ) + v ≤ 10 * (1 - (v:ℚ) / q) := by
  have hp : (0:ℚ) < q := by exact_mod_cast hq.pos
  have h : (1+v)*q + 10*v ≤ 10*q := by
    by_cases h5 : 5 ≤ q
    · nlinarith
    have h2 := hq.two_le
    interval_cases q
    · omega
    · omega
    · exact absurd hq (by decide)
  have h' : (1+(v:ℚ))*q + 10*v ≤ 10*q := by exact_mod_cast h
  field_simp
  linarith

/-- Any k selected primes can be simultaneously avoided in the
actual open interval as soon as n−1 > 10^k. There is no restriction
on their size or on their product. -/
lemma sparse_sieve {n : ℕ} (hn : 4517 < n) (P : Finset ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) (hlen : 10^P.card < n-1) :
    ∃ p ∈ Ioo n (2*n), ∀ q ∈ P, ¬q ∣ p*(n^2-n-p)*(n^2+n+p) := by
  let F := fun q : ℕ => ({0, (n^2-n)%q, (q-(n^2+n)%q)%q} : Finset ℕ)
  have hf (q : ℕ) (hq : q ∈ P) : F q ⊆ range q := by
    intro x hx
    simp only [F, mem_insert, mem_singleton] at hx
    rw [mem_range]
    rcases hx with rfl | rfl | rfl
    · exact (hp q hq).pos
    · exact Nat.mod_lt _ (hp q hq).pos
    · exact Nat.mod_lt _ (hp q hq).pos
  have bound (q : ℕ) (hq : q ∈ P) :
      1 + ((F q).card : ℚ) ≤ 10 * (1 - ((F q).card : ℚ) / q) := by
    have hpos : 1 ≤ (range q \ F q).card := (le_max_left _ _).trans (local_size n q (hp q hq))
    have he := card_sdiff_add_card_eq_card (hf q hq)
    rw [card_range] at he
    apply local_ratio (hp q hq) (by omega)
    unfold F
    exact (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  let D := ∏ q ∈ P, (1 - ((F q).card : ℚ) / q)
  have hD : 0 < D := prod_pos fun q hq => by
    have := bound q hq
    linarith [Nat.cast_nonneg (α := ℚ) (F q).card]
  have hprod := prod_le_prod (s := P)
    (fun q _ => by positivity : ∀ q ∈ P, 0 ≤ 1 + ((F q).card : ℚ)) bound
  rw [prod_mul_distrib, prod_const] at hprod
  have hlen' : (10:ℚ)^P.card < ↑(n-1 : ℕ) := by exact_mod_cast hlen
  have hsmall := hprod.trans_lt (mul_lt_mul_of_pos_right hlen' hD)
  have her := (abs_le.mp (sieve_error P hp F hf (n+1) (n-1))).1
  let T := (Ico (n+1) (n+1+(n-1))).filter fun p => ∀ q ∈ P, p%q ∉ F q
  have ht : 0 < (T.card : ℚ) := by
    unfold T
    linarith
  obtain ⟨p, hI, hgood⟩ := (show ∃ p, p ∈ Ico (n+1) (n+1+(n-1)) ∧
      ∀ q ∈ P, p%q ∉ F q by
    obtain ⟨p,h⟩ := card_pos.mp (show 0 < T.card by exact_mod_cast ht)
    exact ⟨p, mem_filter.mp h⟩)
  rw [mem_Ico] at hI
  refine ⟨p, mem_Ioo.mpr ⟨by omega, by omega⟩, fun q hq => ?_⟩
  have h : p ≤ n^2-n := by
    have : 3*n ≤ n^2 := by nlinarith
    omega
  exact (local_test (hp q hq) h).mp
    (mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt p (hp q hq).pos), hgood q hq⟩)


/-- The rough-triple problem at the indicated cutoff. The complete
period and inclusion-exclusion estimates above handle smaller sets
of moduli but do not reach this one. -/
def H1 : Prop :=
  ∀ n : ℕ, 4517 < n →
    ((Ioo n (2*n)).filter fun p => n^5 < (p*(n^2-n-p)*(n^2+n+p)).minFac^6).Nonempty

/-- Upper bound on the combined first moments. -/
def H2 : Prop :=
  ∀ n : ℕ, 4517 < n →
    let S := (Ioo n (2*n)).filter fun p => n^5 < (p*(n^2-n-p)*(n^2+n+p)).minFac^6
    5 * (∑ p ∈ S, (liouville (n^2-n-p) + liouville (n^2+n+p))) ≤ (S.card : ℤ)

/-- A lower bound on the two-point correlation. -/
def H3 : Prop :=
  ∀ n : ℕ, 4517 < n →
    let S := (Ioo n (2*n)).filter fun p => n^5 < (p*(n^2-n-p)*(n^2+n+p)).minFac^6
    (-3 : ℤ) * S.card ≤ 4 * (∑ p ∈ S, liouville ((n^2-n-p)*(n^2+n+p)))

/-- These two moment bounds would retain at least one witness per
eighty survivors, with no asymptotic error term. -/
lemma fraction (h₂ : H2) (h₃ : H3) {n : ℕ} (hn : 4517 < n) :
    let S := (Ioo n (2*n)).filter fun p => n^5 < (p*(n^2-n-p)*(n^2+n+p)).minFac^6
    let W := (Ioo n (2*n)).filter fun p => p.Prime ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime
    S.card ≤ 80 * W.card := by
  have he := witness_identity hn
  have hu := h₂ n hn
  have hl := h₃ n hn
  dsimp only at he hu hl ⊢
  omega

theorem main : H1 → H2 → H3 → type_of% @OeisA219023.conjecture_4 := by
  intro h₁ h₂ h₃ n hn
  have hs := card_pos.mpr (h₁ n hn)
  have hf := fraction h₂ h₃ hn
  dsimp only at hf
  let W := (Ioo n (2*n)).filter fun p => p.Prime ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime
  have hw : 0 < W.card := by unfold W; omega
  obtain ⟨p,hp⟩ := card_pos.mp hw
  obtain ⟨hi, hpr, ha, hb⟩ := mem_filter.mp hp
  exact ⟨p,hpr,(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2,ha,hb⟩

end OMA.R_OeisA219023_conjecture_4_R2
