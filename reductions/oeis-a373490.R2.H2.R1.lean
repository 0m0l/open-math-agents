import OMAReductions.R_oeis_a373490_R2

/-!
A sparse residue sieve for the odd branch. The omitted-prime parameter is
inspired by @jh005479-sudo (#164520) and @wzwzwz9394 (desk #2409801).
Here the modulus depends only on the cut. No enumeration of the support
above the cut is needed. `uniform_sieve` bounds the number of exceptional
residues simultaneously for an entire interval of largest primes.
-/
namespace OMA.R_oeis_a373490_R2_H2_R1
open Finset OMA.S_oeis_a373490

/-- A single finite sieve using only primes through 47 in the prefix. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 100000 →
    let t := min p 47
    let W := primorial t
    ∀ k ∈ W.divisors, Odd k → (p ≤ t → p ∣ k) → k.Coprime (ader k) →
      ∀ a ∈ Icc 2 (p^2 / 3 / (W/k)),
        ¬ ((primorial p / W) * ader k ≡ a * plog k [MOD k])

/-- For a larger prime, find a small cut where the interval product
avoids all the exceptional residues. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p →
    ∃ t : ℕ, t ≤ p ∧ t ≤ 8 * (Nat.log 2 p + 1) ∧
      let W := primorial t
      ∀ k ∈ W.divisors, Odd k → k.Coprime (ader k) →
        ∀ a ∈ Icc 2 (p^2 / 3 / (W/k)),
          ¬ ((primorial p / W) * ader k ≡ a * plog k [MOD k])


theorem prefix_budget (n p e M : ℕ) (hns : Squarefree n) (hno : Odd n)
    (hp : p ∈ n.primeFactors) (htop : ∀ q ∈ n.primeFactors, q ≤ p)
    (hm : n * M = primorial p) (he : ader n = e * plog n) :
    3 * (e * M) ≤ p ^ 2 := by
  have hfac (q : ℕ) (hq : q ∈ n.primeFactors) : n.factorization q = 1 :=
    Nat.factorization_eq_one_of_squarefree hns (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)
  have hcard : n.primeFactors.card ≤ p := calc
    _ ≤ (Icc 1 p).card := card_le_card fun q hq =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hq, htop q hq⟩
    _ = p := by simp
  have had : 3 * ader n ≤ p * n := by
    rw [ader, mul_sum]
    refine (sum_le_card_nsmul _ _ n ?_).trans (Nat.mul_le_mul_right n hcard)
    intro q hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hq3 : 3 ≤ q := by
      have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
      have hne : q ≠ 2 := fun h => hno.not_two_dvd_nat (h ▸ hd)
      omega
    rw [hfac q hq, one_mul]
    exact (Nat.mul_le_mul_right _ hq3).trans_eq (Nat.mul_div_cancel' hd)
  have hlog : primorial p ≤ plog n * p := by
    rw [primorial, prod_filter, prod_range_succ, if_pos (Nat.prime_of_mem_primeFactors hp),
      ← prod_filter]
    apply Nat.mul_le_mul_right
    have hterm := single_le_sum (f := fun q => n.factorization q *
      ∏ r ∈ (range q).filter Nat.Prime, r) (fun _ _ => Nat.zero_le _) hp
    rw [hfac p hp, one_mul] at hterm
    exact hterm
  apply Nat.le_of_mul_le_mul_right _ (primorial_pos p)
  calc
    _ ≤ 3 * (e * M) * (plog n * p) := Nat.mul_le_mul_left _ hlog
    _ = (3 * ader n) * M * p := by rw [he]; ac_rfl
    _ ≤ (p * n) * M * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ had)
    _ = p ^ 2 * primorial p := by rw [← hm, pow_two]; ac_rfl

theorem sparse_tail (W N : ℕ) (hw : 0 < W) :
    ((range W).filter fun x => ∃ k ∈ W.divisors, k.Coprime (ader k) ∧
      ∃ a ∈ Icc 2 (N / (W / k)), x * ader k ≡ a * plog k [MOD k]).card ≤
      W.divisors.card * N := by
  let t (k a : ℕ) := (range W).filter fun x =>
    k.Coprime (ader k) ∧ x * ader k ≡ a * plog k [MOD k]
  refine le_trans (card_le_card (t := W.divisors.biUnion fun k =>
    (Icc 2 (N / (W / k))).biUnion (t k)) ?_) ?_
  · intro x hx
    obtain ⟨hxW, k, hk, hc, a, ha, hxa⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨k, hk, mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hxW, hc, hxa⟩⟩⟩
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ N ?_).trans_eq (smul_eq_mul ..))
  intro k hk
  have hd := Nat.dvd_of_mem_divisors hk
  have hk0 := Nat.pos_of_dvd_of_pos hd hw
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (W / k) ?_).trans ?_)
  · intro a _
    refine le_trans (card_le_card_of_injOn (t := range (W / k)) (fun x => x / k) ?_ ?_)
      (card_range _).le
    · intro x hx
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul hk0, Nat.div_mul_cancel hd]
      exact mem_range.mp (mem_filter.mp hx).1
    · intro x hx y hy hdiv
      obtain ⟨_, hc, hxa⟩ := mem_filter.mp hx
      have hya := (mem_filter.mp hy).2.2
      have hmod : x % k = y % k :=
        Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one (hxa.trans hya.symm)
      change x / k = y / k at hdiv
      exact (Nat.mod_add_div x k).symm.trans (by rw [hmod, hdiv, Nat.mod_add_div])
  · rw [smul_eq_mul, Nat.card_Icc]
    have hcount : N / (W / k) + 1 - 2 ≤ N / (W / k) :=
      Nat.sub_le_iff_le_add.mpr (Nat.add_le_add le_rfl (by decide))
    exact (Nat.mul_le_mul_right _ hcount).trans (Nat.div_mul_le_self _ _)

private lemma prefix_congruences (n t : ℕ) (hs : Squarefree n) :
    let k := n.gcd (primorial t)
    ader n ≡ n / k * ader k [MOD k] ∧ plog n ≡ plog k [MOD k] := by
  intro k
  have hkn : k ∣ n := Nat.gcd_dvd_left ..
  have hkw : k ∣ primorial t := Nat.gcd_dvd_right ..
  have hk : Squarefree k := fun q h => hs q (h.trans hkn)
  have factors := Nat.primeFactors_filter_dvd_of_dvd hs.ne_zero hkn
  have he : n / k * k = n := Nat.div_mul_cancel hkn
  constructor
  · unfold ader
    rw [← factors, Finset.mul_sum, Finset.sum_filter]
    apply Nat.ModEq.sum
    intro q hq
    have hqn := Nat.dvd_of_mem_primeFactors hq
    have hp := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_eq_one_of_squarefree hs hp hqn, one_mul]
    split_ifs with h
    · rw [Nat.factorization_eq_one_of_squarefree hk hp h, one_mul,
          ← Nat.mul_div_assoc _ h, he]
    · exact Nat.modEq_zero_iff_dvd.mpr ((Nat.dvd_div_iff_mul_dvd hqn).mpr
        ((hp.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd hqn hkn))
  · unfold plog
    rw [← factors, Finset.sum_filter]
    apply Nat.ModEq.sum
    intro q hq
    have hqn := Nat.dvd_of_mem_primeFactors hq
    have hp := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_eq_one_of_squarefree hs hp hqn, one_mul]
    split_ifs with h
    · rw [Nat.factorization_eq_one_of_squarefree hk hp h, one_mul]
    · have htq : t < q := lt_of_not_ge fun hle =>
        h (Nat.dvd_gcd hqn (hp.dvd_primorial_iff.mpr hle))
      exact Nat.modEq_zero_iff_dvd.mpr (hkw.trans (Finset.prod_dvd_prod_of_subset
        _ _ id (fun r hr => by
          obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hr) htq), hpr⟩)))

private lemma divides_full (n p : ℕ) (hs : Squarefree n)
    (top : ∀ q ∈ n.primeFactors, q ≤ p) : n ∣ primorial p := by
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply Finset.prod_dvd_prod_of_subset _ _ id
  exact fun q hq => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (top q hq)), Nat.prime_of_mem_primeFactors hq⟩

/-- Any cut leaves a short multiplier and a congruence involving only the
initial support and the product of primes in the complementary interval. -/
theorem cut_condition (n p t e : ℕ) (hs : Squarefree n) (ho : Odd n)
    (hp : p ∈ n.primeFactors) (top : ∀ q ∈ n.primeFactors, q ≤ p)
    (he : 1 < e) (hc : n.Coprime e) (hl : n.Coprime (plog n))
    (eq : ader n = e * plog n) (ht : t ≤ p) :
    let W := primorial t
    let k := n.gcd W
    let U := primorial p / W
    k ∈ W.divisors ∧ Odd k ∧ (p ≤ t → p ∣ k) ∧ k.Coprime (ader k) ∧
    ∃ a ∈ Icc 2 (p^2 / 3 / (W/k)), U * ader k ≡ a * plog k [MOD k] := by
  intro W k U
  obtain ⟨M,hM⟩ := divides_full n p hs top
  have hW : 0 < W := primorial_pos _
  have hkn : k ∣ n := Nat.gcd_dvd_left ..
  have hkw : k ∣ W := Nat.gcd_dvd_right ..
  have hk : 0 < k := Nat.gcd_pos_of_pos_right n hW
  have hv : k * (n/k) = n := Nat.mul_div_cancel' hkn
  have hw : k * (W/k) = W := Nat.mul_div_cancel' hkw
  have hwpos : 0 < W/k := Nat.div_pos (Nat.le_of_dvd hW hkw) hk
  have hU : W * U = primorial p := Nat.mul_div_cancel' (primorial_dvd_primorial ht)
  have hrel : n/k * M = W/k * U := by
    apply Nat.mul_left_cancel hk
    rw [← mul_assoc, hv, ← hM, ← mul_assoc, hw, hU]
  have hcop : (n/k).Coprime (W/k) := Nat.coprime_div_gcd_div_gcd hk
  obtain ⟨b,hb⟩ := hcop.symm.dvd_of_dvd_mul_left
    (show W/k ∣ n/k * M from hrel.symm ▸ dvd_mul_right (W/k) U)
  have hbpos : 0 < b := by
    have h := primorial_pos p
    by_contra! h0
    rw [hM, hb, Nat.eq_zero_of_le_zero h0, mul_zero, mul_zero] at h
    omega
  have hvb : b * (n/k) = U := by
    apply Nat.mul_left_cancel hwpos
    rw [← mul_assoc, ← hb, mul_comm M, hrel]
  obtain ⟨hd,hL⟩ := prefix_congruences n t hs
  change ader n ≡ n/k * ader k [MOD k] at hd
  change plog n ≡ plog k [MOD k] at hL
  refine ⟨Nat.mem_divisors.mpr ⟨hkw,hW.ne'⟩, ?_, ?_, ?_, e*b, ?_, ?_⟩
  · exact Nat.not_even_iff_odd.mp fun h => Nat.not_even_iff_odd.mpr ho
      (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp h).trans hkn))
  · exact fun h => Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
      ((Nat.prime_of_mem_primeFactors hp).dvd_primorial_iff.mpr h)
  · have hco : k.Coprime (ader n) := by rw [eq]; exact (hc.mul_right hl).of_dvd_left hkn
    exact Nat.Coprime.of_dvd_right (dvd_mul_left _ (n/k))
      (show k.Coprime (n/k * ader k) by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← hd.gcd_eq]
        exact hco.symm)
  · refine mem_Icc.mpr ⟨le_trans he (Nat.le_mul_of_pos_right e hbpos), ?_⟩
    apply (Nat.le_div_iff_mul_le hwpos).mpr
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    rw [mul_comm _ 3, mul_assoc e, mul_comm b, ← hb]
    exact prefix_budget n p e M hs ho hp top hM.symm eq
  · have h := (hd.symm.trans (eq ▸ hL.mul_left e : ader n ≡ e * plog k [MOD k])).mul_left b
    rwa [← mul_assoc, hvb, ← mul_assoc, mul_comm b e] at h

/-- The same set of residues works simultaneously for every largest prime
in `[t,Y]`, without knowing the factors of `n` above `t`. -/
theorem uniform_sieve (t Y : ℕ) :
    let W := primorial t
    ∃ E : Finset ℕ, E ⊆ range W ∧ E.card ≤ W.divisors.card * (Y^2 / 3) ∧
      ∀ n p e : ℕ, Squarefree n → Odd n → p ∈ n.primeFactors →
        (∀ q ∈ n.primeFactors, q ≤ p) → 1 < e → n.Coprime e → n.Coprime (plog n) →
        ader n = e * plog n → t ≤ p → p ≤ Y → primorial p / W % W ∈ E := by
  intro W
  have hW : 0 < W := primorial_pos t
  refine ⟨_, filter_subset _ _, sparse_tail W (Y^2 / 3) hW, ?_⟩
  intro n p e hs ho hp top he hc hl eq ht hy
  obtain ⟨hk, _, _, hco, a, ha, ha'⟩ := cut_condition n p t e hs ho hp top he hc hl eq ht
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hW), n.gcd W, hk, hco, a, ?_, ?_⟩
  · obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨ha1, ha2.trans (Nat.div_le_div_right (Nat.div_le_div_right
      (Nat.pow_le_pow_left hy 2)))⟩
  · have hm := (Nat.mod_modEq (primorial p / W) W).of_dvd (Nat.gcd_dvd_right n W)
    exact (hm.mul_right _).trans ha'

theorem main : H1 → H2 → OMA.R_oeis_a373490_R2.H2 := by
  intro h1 h2 n hn hs ho _ e he hc hl eq
  have hne := Nat.nonempty_primeFactors.mpr (show 1 < n from hn)
  let p := n.primeFactors.max' hne
  have hp : p ∈ n.primeFactors := max'_mem _ _
  have pp := Nat.prime_of_mem_primeFactors hp
  have top : ∀ q ∈ n.primeFactors, q ≤ p := fun q hq => le_max' _ q hq
  have hp3 : 3 ≤ p := by
    by_contra! hlt
    have hp2 : p = 2 := le_antisymm (by omega) pp.two_le
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr
      (hp2 ▸ Nat.dvd_of_mem_primeFactors hp))
  by_cases h : p ≤ 100000
  · obtain ⟨hk,hodd,hd,hco,a,ha,hmod⟩ := cut_condition n p (min p 47) e hs ho hp top he hc hl eq
      (min_le_left _ _)
    exact h1 p pp hp3 h _ hk hodd hd hco a ha hmod
  · obtain ⟨t,ht,_,hx⟩ := h2 p pp (lt_of_not_ge h)
    obtain ⟨hk,hodd,_,hco,a,ha,hmod⟩ := cut_condition n p t e hs ho hp top he hc hl eq ht
    exact hx _ hk hodd hco a ha hmod

end OMA.R_oeis_a373490_R2_H2_R1

