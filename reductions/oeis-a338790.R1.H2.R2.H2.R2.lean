import OMAReductions.R_oeis_a338790_R1_H2_R2

-- Reduction oeis-a338790.R1.H2.R2.H2.R2 of step oeis-a338790.R1.H2.R2.H2
-- Credit: @connoranderson

/-!
# A cut inequality for De Koninck's equation

In the sigma graph send p to the prime divisors of sigma(p^e), where p^e
exactly divides n. Compare Yamada, On a problem of De Koninck, Theorem 1.2
and Section 3, https://arxiv.org/abs/1906.10001. We use the graph definition
in Section 3, so the first arrow out of a first-power prime uses p+1.

Here is a direct proof of a return path in the case 4 divides n. It bypasses
a classification of the cycles of the square vertices. Include the first-power
vertices in A and include all reachable square vertices in both A and B.
Include all higher powers in B only. If no edge leaves A for the complement
of B then the product of the local sums on A divides the product of the
squares on B. Multiplying by the full equation contradicts a strict inequality
at each vertex, grouping 2 with 3 if the exponent at 2 is three.

At most two square vertices are 1 modulo 3. This bounds the number of
intermediate vertices by four, with explicit endpoints in the four case.
No first-power prime is 3. A one-square path cannot return to its start.
The four remaining hypotheses concern specific arithmetic chains.
-/

namespace OMA.R_oeis_a338790_R1_H2_R2_H2_R2

open OMA.S_oeis_a338790 (rad)
open OMA.R_oeis_a338790_R1 (sigma_prod rad_sq sig_one sig_ge fact_pos)
open Finset ArithmeticFunction

-- The following product lemmas are by @jjbaloo2023.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/01cf26883af93b08376ceb3dfb00fb17ad71f932/reductions/oeis-a338790.R1.H2.R1.lean (via LTS Wiki)
lemma sigma_product {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) :=
  IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hn

lemma component_divides {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
  rw [sigma_product hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)

lemma two_components {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hdp : p ∣ n) (hdq : q ∣ n) (hne : p ≠ q) :
    sigma 1 (p ^ n.factorization p) * sigma 1 (q ^ n.factorization q) ∣ sigma 1 n := by
  classical
  rw [sigma_product hn]
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primeFactors.mpr ⟨hp, hdp, hn⟩
    · have heq : x = q := Finset.mem_singleton.mp hx
      subst x
      exact Nat.mem_primeFactors.mpr ⟨hq, hdq, hn⟩
  simpa [Finset.prod_pair hne] using
    Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors
      (fun t => sigma 1 (t ^ n.factorization t)) hsub

lemma three_components {n p q t : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hdp : p ∣ n) (hdq : q ∣ n) (hdt : t ∣ n)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) :
    sigma 1 (p ^ n.factorization p) * sigma 1 (q ^ n.factorization q) *
      sigma 1 (t ^ n.factorization t) ∣ sigma 1 n := by
  classical
  rw [sigma_product hn]
  have hsub : ({p, q, t} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hdp, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hdq, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨ht, hdt, hn⟩
  simpa [hpq, hpt, hqt, mul_assoc] using
    Finset.prod_dvd_prod_of_subset {p, q, t} n.primeFactors
      (fun a => sigma 1 (a ^ n.factorization a)) hsub

lemma no_prime_cube {r l : ℕ} (hr : Squarefree r) (hl : l.Prime) : ¬ l ^ 3 ∣ r ^ 2 := by
  intro hd
  have hsmall := hr.natFactorization_le_one l
  have hlarge := (hl.pow_dvd_iff_le_factorization (pow_ne_zero 2 hr.ne_zero)).mp hd
  simp only [Nat.factorization_pow, Finsupp.nsmul_apply, nsmul_eq_mul] at hlarge
  omega

lemma squarefree_prime_product (n : ℕ) : Squarefree (∏ p ∈ n.primeFactors, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqq := Nat.prime_of_mem_primeFactors hq
    apply Nat.coprime_iff_isRelPrime.mp
    exact hpp.coprime_iff_not_dvd.mpr (fun hd => hpq ((hqq.dvd_iff_eq hpp.ne_one).mp hd).symm)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).squarefree

lemma one_not_two {n p : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n)
    (he : n.factorization p = 1) : p ≠ 2 := by
  rintro rfl
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization hn (k := 2)).mp h4
  omega

lemma two_if_cube {n p : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) (h : rad n ^ 2 = sigma 1 n)
    (hw : ∃ w ∈ n.primeFactors, n.factorization w = 1)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 3) : p = 2 := by
  obtain ⟨w, hw, ew⟩ := hw
  obtain ⟨pw, dw, -⟩ := Nat.mem_primeFactors.mp hw
  obtain ⟨pp, dp, -⟩ := Nat.mem_primeFactors.mp hp
  rcases pp.eq_two_or_odd with hs | hs
  · exact hs
  have hwodd := pw.eq_two_or_odd.resolve_left (one_not_two hn h4 ew)
  have hne : p ≠ w := by rintro rfl; omega
  have hh := two_components hn pp pw dp dw hne
  rw [he, ew, sig_one pw, sigma_one_apply_prime_pow pp, ← h] at hh
  have hcp : (4 : ℕ) ∣ ∑ i ∈ range (3 + 1), p ^ i := by
    have ha : 2 ∣ (p+1) := by omega
    have hb : 2 ∣ (p^2+1) := by simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hs]
    rw [show (∑ i ∈ range (3 + 1), p ^ i) = (p+1)*(p^2+1) by
      simp [Finset.sum_range_succ]; ring]
    exact mul_dvd_mul ha hb
  have hcw : 2 ∣ (w + 1) := by omega
  exact False.elim (no_prime_cube (squarefree_prime_product n) Nat.prime_two
    ((mul_dvd_mul hcp hcw).trans hh))

lemma three_if_eight {n : ℕ} (hn : n ≠ 0) (h : rad n ^ 2 = sigma 1 n)
    (he : n.factorization 2 = 3) : 3 ∈ n.primeFactors := by
  have hd : 2 ∣ n := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hn (k := 1)).mpr (by omega)
  have hh := component_divides hn Nat.prime_two hd
  rw [he, sigma_one_apply_prime_pow Nat.prime_two, ← h] at hh
  have ht : 3 ∣ rad n ^ 2 := dvd_trans (by decide : 3 ∣ ∑ i ∈ range (3+1), 2^i) hh
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (Nat.prime_three.dvd_of_dvd_pow ht).trans (Nat.prod_primeFactors_dvd n), hn⟩

lemma sig_four {p e : ℕ} (hp : p.Prime) (he : 4 ≤ e) :
    1 + p ^ 3 + p ^ 4 ≤ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hs : range (4+1) ⊆ range (e+1) := range_mono (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset hs)
  simp only [sum_range_succ, sum_range_zero, pow_zero]
  omega

lemma local_gain {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hc : e ≠ 3)
    {A B : Prop} [Decidable A] [Decidable B]
    (h1 : e = 1 → A ∧ ¬B) (h2 : e = 2 → (B → A)) :
    p ^ 2 * (if B then p ^ 2 else 1) <
    sigma 1 (p ^ e) * (if A then sigma 1 (p ^ e) else 1) := by
  rcases show e = 1 ∨ e = 2 ∨ 4 ≤ e by omega with h | h | h
  · obtain ⟨ha,hb⟩ := h1 h
    rw [if_neg hb, if_pos ha, h, sig_one hp, mul_one, ← sq]
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  · have hs := sig_ge hp (show 2 ≤ e by omega)
    by_cases hb : B
    · rw [if_pos hb, if_pos (h2 h hb), ← sq, ← sq]
      exact Nat.pow_lt_pow_left hs (by decide)
    · rw [if_neg hb, mul_one]
      split
      · exact lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ (by omega))
      · simpa
  · have hs := sig_four hp h
    have ht : p ^ 2 * (if B then p ^ 2 else 1) ≤ p ^ 4 := by
      have pp := hp.pos
      calc
        _ ≤ p ^ 2 * p ^ 2 := Nat.mul_le_mul_left _ (by split; exact le_rfl; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
        _ = _ := by ring
    refine lt_of_lt_of_le (show p ^ 2 * (if B then p ^ 2 else 1) < sigma 1 (p ^ e) by omega) ?_
    exact Nat.le_mul_of_pos_right _ (by split <;> omega)

lemma gain_at_three {e : ℕ} (he : 1 ≤ e) (hc : e ≠ 3)
    {A B : Prop} [Decidable A] [Decidable B]
    (h1 : e = 1 → A ∧ ¬B) (h2 : e = 2 → (B → A)) :
    16 * (3 ^ 2 * (if B then 3 ^ 2 else 1)) <
    15 * (sigma 1 (3 ^ e) * (if A then sigma 1 (3 ^ e) else 1)) := by
  rcases show e = 1 ∨ e = 2 ∨ 4 ≤ e by omega with h | h | h
  · obtain ⟨ha,hb⟩ := h1 h
    rw [if_neg hb, if_pos ha, h, sig_one Nat.prime_three]
    norm_num
  · rw [h, sigma_one_apply_prime_pow Nat.prime_three]
    by_cases hb : B
    · rw [if_pos hb, if_pos (h2 h hb)]
      norm_num [sum_range_succ]
    · rw [if_neg hb]
      split <;> norm_num [sum_range_succ]
  · have hs := sig_four Nat.prime_three h
    have ht : 109 ≤ sigma 1 (3 ^ e) := by norm_num at hs; omega
    have hu : 109 ≤ sigma 1 (3 ^ e) * (if A then sigma 1 (3 ^ e) else 1) :=
      ht.trans (Nat.le_mul_of_pos_right _ (by split <;> omega))
    split_ifs at hu ⊢ <;> norm_num <;> omega

lemma paired_product {S : Finset ℕ} {f g : ℕ → ℕ}
    (h2 : 2 ∈ S) (h3 : 3 ∈ S)
    (hf : ∀ p ∈ S, 0 < f p)
    (hp : f 2 * f 3 < g 2 * g 3)
    (hh : ∀ p ∈ S, p ≠ 2 → f p < g p) :
    ∏ p ∈ S, f p < ∏ p ∈ S, g p := by
  have h3' : 3 ∈ S.erase 2 := mem_erase.mpr ⟨by decide, h3⟩
  have hs : (S.erase 2).erase 3 ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hle : ∏ p ∈ (S.erase 2).erase 3, f p ≤ ∏ p ∈ (S.erase 2).erase 3, g p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h =>
      (hh p (hs h) (mem_erase.mp (mem_erase.mp h).2).1).le)
  have hpos : 0 < ∏ p ∈ (S.erase 2).erase 3, f p := prod_pos (fun p h => hf p (hs h))
  rw [← prod_erase_mul _ f h2, ← prod_erase_mul _ g h2,
      ← prod_erase_mul _ f h3', ← prod_erase_mul _ g h3',
      mul_assoc, mul_assoc, mul_comm (f 3), mul_comm (g 3)]
  exact (Nat.mul_lt_mul_of_pos_left hp hpos).trans_le (Nat.mul_le_mul_right _ hle)

/-- A multiplicative cut. A includes all exponent-one vertices. Every square in B
must also belong to A, and B must omit all exponent-one vertices. Some component
based in A then has a prime factor outside B. -/
lemma cut {n : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) (h : rad n ^ 2 = sigma 1 n)
    (hw : ∃ w ∈ n.primeFactors, n.factorization w = 1)
    (A B : ℕ → Prop)
    (h1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 → A p ∧ ¬ B p)
    (h2 : ∀ p ∈ n.primeFactors, n.factorization p = 2 → B p → A p) :
    ∃ p ∈ n.primeFactors, A p ∧ ∃ q ∈ n.primeFactors, ¬ B q ∧
      q ∣ sigma 1 (p ^ n.factorization p) := by
  classical
  let S := n.primeFactors
  let d (p : ℕ) := sigma 1 (p ^ n.factorization p)
  let f (p : ℕ) := p ^ 2 * (if B p then p ^ 2 else 1)
  let g (p : ℕ) := d p * (if A p then d p else 1)
  have hf : ∀ p ∈ S, 0 < f p := by
    intro p hp
    have hp' := (Nat.prime_of_mem_primeFactors hp).pos
    unfold f
    split <;> positivity
  have hgain : ∀ p ∈ S, n.factorization p ≠ 3 → f p < g p :=
    fun p hp hc => local_gain (Nat.prime_of_mem_primeFactors hp) (fact_pos hp) hc
      (h1 p hp) (h2 p hp)
  have ht : ∏ p ∈ S, f p < ∏ p ∈ S, g p := by
    by_cases hc : n.factorization 2 = 3
    · have hm : 2 ∈ S := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 4) h4, hn⟩
      have hr : 3 ∈ S := three_if_eight hn h hc
      have hl : ∀ p ∈ S, p ≠ 2 → n.factorization p ≠ 3 :=
        fun p hp hne he => hne (two_if_cube hn h4 h hw hp he)
      apply paired_product hm hr hf _ (fun p hp hne => hgain p hp (hl p hp hne))
      have hsmall : f 2 ≤ 16 := by unfold f; split <;> decide
      have hbig : 15 ≤ g 2 := by
        unfold g d
        rw [hc, sigma_one_apply_prime_pow Nat.prime_two]
        split <;> decide
      have h3 : 16 * f 3 < 15 * g 3 := gain_at_three (fact_pos hr)
        (hl 3 hr (by decide)) (h1 _ hr) (h2 _ hr)
      exact (Nat.mul_le_mul_right _ hsmall).trans_lt
        (h3.trans_le (Nat.mul_le_mul_right _ hbig))
    · obtain ⟨w, hw', -⟩ := id hw
      apply prod_lt_prod_of_nonempty hf _ ⟨w, hw'⟩
      intro p hp
      apply hgain p hp
      intro he
      exact hc ((two_if_cube hn h4 h hw hp he) ▸ he)
  have hrad : (∏ p ∈ S, p ^ 2) = ∏ p ∈ S, d p :=
    (rad_sq n).symm.trans (h.trans (sigma_prod hn))
  have hb : (∏ p ∈ S, p ^ 2) * (∏ p ∈ S with B p, p ^ 2) <
      (∏ p ∈ S, d p) * (∏ p ∈ S with A p, d p) := by
    rw [prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
    exact ht
  rw [hrad] at hb
  have hlt := Nat.lt_of_mul_lt_mul_left hb
  by_contra! hall
  have hdiv : (∏ p ∈ S with A p, d p) ∣ ∏ p ∈ S, p ^ 2 := by
    rw [hrad]
    exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  rw [← prod_filter_mul_prod_filter_not S B] at hdiv
  have hcop : Nat.Coprime (∏ p ∈ S with A p, d p) (∏ p ∈ S with ¬ B p, p ^ 2) := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hp, ha⟩ := mem_filter.mp hp
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hq, hb'⟩ := mem_filter.mp hq
    exact Nat.Coprime.pow_right 2 ((Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr
      (hall p hp ha q hq hb')).symm
  exact (not_le.mpr hlt) (Nat.le_of_dvd
    (prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _))
    (hcop.dvd_of_dvd_mul_right hdiv))

/-- A simple chain from a first-power prime to a first-power prime, possibly
the same one. The list runs backwards, omitting the endpoints. -/
lemma return_chain {n : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) (h : rad n ^ 2 = sigma 1 n)
    (hw : ∃ w ∈ n.primeFactors, n.factorization w = 1) :
    ∃ x ∈ n.primeFactors, n.factorization x = 1 ∧
    ∃ y ∈ n.primeFactors, n.factorization y = 1 ∧ ∃ l : List ℕ, l.Nodup ∧
      (∀ w ∈ l, w ∈ n.primeFactors ∧ n.factorization w = 2) ∧
      (y :: (l ++ [x])).IsChain (fun q p => q ∣ sigma 1 (p ^ n.factorization p)) := by
  let R := fun q p : ℕ => q ∣ sigma 1 (p ^ n.factorization p)
  let T := fun p : ℕ => p ∈ n.primeFactors ∧ n.factorization p = 2
  let A := fun p : ℕ => n.factorization p = 1 ∨
    ∃ x ∈ n.primeFactors, n.factorization x = 1 ∧ ∃ l : List ℕ,
      (p :: l).Nodup ∧ (∀ w ∈ p :: l, T w) ∧ ((p :: l) ++ [x]).IsChain R
  let B := fun p : ℕ => 3 ≤ n.factorization p ∨ (n.factorization p = 2 ∧ A p)
  obtain ⟨p, hp, ha, q, hq, hb, hd⟩ := cut hn h4 h hw A B
    (fun _ _ e => ⟨Or.inl e, by simp [B,e]⟩)
    (fun _ _ e b => (b.resolve_left (by omega)).2)
  obtain ⟨x,hx,ex,l,hnd,ht,hc,hl⟩ :
      ∃ x ∈ n.primeFactors, n.factorization x = 1 ∧ ∃ l : List ℕ,
        l.Nodup ∧ (∀ w ∈ l, T w) ∧ (q :: (l ++ [x])).IsChain R ∧
        (∀ w ∈ l, A w) := by
    rcases ha with e | ⟨x,hx,ex,l,hnd,ht,hc⟩
    · exact ⟨p,hp,e,[],List.nodup_nil,by simp,
        List.isChain_cons_cons.mpr ⟨hd, by simp⟩, by simp⟩
    refine ⟨x,hx,ex,p::l,hnd,ht,List.isChain_cons_cons.mpr ⟨hd,hc⟩,?_⟩
    intro w hm
    obtain ⟨u,v,he⟩ := List.mem_iff_append.mp hm
    rw [he] at hnd ht hc
    rw [List.append_assoc] at hc
    exact Or.inr ⟨x,hx,ex,v,hnd.of_append_right,
      fun z hz => ht z (List.mem_append.mpr (Or.inr hz)),(List.isChain_append.mp hc).2.1⟩
  have hlow := fact_pos hq
  have hhigh : ¬ 3 ≤ n.factorization q := fun e => hb (Or.inl e)
  have eq : n.factorization q = 1 := by
    by_contra he
    have e : n.factorization q = 2 := by omega
    have hna : ¬ A q := fun hq' => hb (Or.inr ⟨e,hq'⟩)
    apply hna
    refine Or.inr ⟨x,hx,ex,l,List.nodup_cons.mpr ⟨fun hm => hna (hl q hm), hnd⟩,?_,hc⟩
    simpa only [List.forall_mem_cons] using And.intro (show T q from ⟨hq,e⟩) ht
  exact ⟨x,hx,ex,q,hq,eq,l,hnd,ht,hc⟩

lemma sigma_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = p^2 + p + 1 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [sum_range_succ]
  ring

lemma three_direction {p q : ℕ} (hq : q.Prime) (hd : q ∣ p^2 + p + 1) :
    q = 3 ∨ q % 3 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q)^2 + p + 1 = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hh
    exact hh
  have hp : (p : ZMod q) ≠ 0 := by
    intro h0
    simp [h0] at hz
  by_cases ho : (p : ZMod q) = 1
  · left
    rw [ho] at hz
    have h3 : (3 : ZMod q) = 0 := by linear_combination hz
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h3)
    exact ((Nat.prime_three.dvd_iff_eq hq.ne_one).mp hq3).symm
  have hpow : (p : ZMod q)^3 = 1 := by linear_combination ((p : ZMod q)-1) * hz
  have ht := Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hpow)
  rcases ht with ht | ht
  · exact False.elim (ho (orderOf_eq_one_iff.mp ht))
  have hd' := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hp)
  rw [ht] at hd'
  have hpos := hq.pos
  right
  omega

lemma no_short_loop {x q : ℕ} (hx : x.Prime) (hq : q.Prime) (ho : x % 2 = 1)
    (h8 : ¬ 8 ∣ x + 1) (hd : q ∣ x + 1) (he : x ∣ q^2 + q + 1) : False := by
  rcases hq.eq_two_or_odd with rfl | hqo
  · have h7 : x ∣ 7 := by simpa using he
    have h : 7 = x := ((by decide : Nat.Prime 7).dvd_iff_eq hx.ne_one).mp h7
    omega
  have hq2 := hq.two_le
  by_cases hq3 : q = 3
  · subst q
    have h13 : x ∣ 13 := by simpa using he
    have h : 13 = x := ((by decide : Nat.Prime 13).dvd_iff_eq hx.ne_one).mp h13
    omega
  have hq5 : 5 ≤ q := by omega
  have hxq : 2 * q ≤ x + 1 := by
    obtain ⟨u,hu⟩ := hd
    rcases u with _|_|u
    · simp at hu
    · simp at hu; omega
    · rw [hu, mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨t,ht⟩ := he
  have hs : q ∣ t + 1 := by
    have h1 : q ∣ (x+1)*t := dvd_mul_of_dvd_left hd _
    have h2 : q ∣ q^2 + q := dvd_add (dvd_pow_self _ (by decide)) (dvd_refl _)
    rw [add_mul, one_mul, ← ht, add_assoc, add_comm 1 t] at h1
    exact (Nat.dvd_add_right h2).mp h1
  have hle := Nat.le_of_dvd (show 0 < t+1 by omega) hs
  have hxpos := hx.pos
  nlinarith [Nat.mul_le_mul hxq hle, Nat.mul_le_mul_left x (show q ≤ t + 1 by omega),
    Nat.mul_le_mul_right q hxq, Nat.mul_le_mul_left q hq5]

lemma distinct_one {n x y : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) (h : rad n ^ 2 = sigma 1 n)
    (hx : x ∈ n.primeFactors) (hy : y ∈ n.primeFactors)
    (ex : n.factorization x = 1) (ey : n.factorization y = 1) (hne : x ≠ y) :
    x % 4 = 1 := by
  obtain ⟨px,dx,-⟩ := Nat.mem_primeFactors.mp hx
  obtain ⟨py,dy,-⟩ := Nat.mem_primeFactors.mp hy
  have ox := px.eq_two_or_odd.resolve_left (one_not_two hn h4 ex)
  have oy := py.eq_two_or_odd.resolve_left (one_not_two hn h4 ey)
  have hh := two_components hn px py dx dy hne
  rw [ex, ey, sig_one px, sig_one py, ← h] at hh
  by_contra hm
  have hd : 4 ∣ x+1 := by omega
  have he : 2 ∣ y+1 := by omega
  exact no_prime_cube (squarefree_prime_product n) Nat.prime_two ((mul_dvd_mul hd he).trans hh)

lemma incoming {n a b : ℕ}
    (ha : a ∈ n.primeFactors ∧ n.factorization a = 2)
    (hb : b ∈ n.primeFactors ∧ n.factorization b = 2)
    (hd : a ∣ sigma 1 (b ^ n.factorization b)) : a = 3 ∨ a % 3 = 1 := by
  rw [hb.2,sigma_sq (Nat.prime_of_mem_primeFactors hb.1)] at hd
  exact three_direction (Nat.prime_of_mem_primeFactors ha.1) hd

lemma sends_three {n a : ℕ}
    (ha : a ∈ n.primeFactors ∧ n.factorization a = 2)
    (hm : a % 3 = 1) : 3 ∣ sigma 1 (a ^ n.factorization a) := by
  rw [ha.2,sigma_sq (Nat.prime_of_mem_primeFactors ha.1)]
  simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hm]

lemma no_three {n a b c : ℕ} (hn : n ≠ 0) (h : rad n ^ 2 = sigma 1 n)
    (ha : a ∈ n.primeFactors ∧ n.factorization a = 2)
    (hb : b ∈ n.primeFactors ∧ n.factorization b = 2)
    (hc : c ∈ n.primeFactors ∧ n.factorization c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ma : a % 3 = 1) (mb : b % 3 = 1) (mc : c % 3 = 1) : False := by
  obtain ⟨pa,da,-⟩ := Nat.mem_primeFactors.mp ha.1
  obtain ⟨pb,db,-⟩ := Nat.mem_primeFactors.mp hb.1
  obtain ⟨pc,dc,-⟩ := Nat.mem_primeFactors.mp hc.1
  have hh := three_components hn pa pb pc da db dc hab hac hbc
  rw [← h] at hh
  exact no_prime_cube (squarefree_prime_product n) Nat.prime_three
    ((mul_dvd_mul (mul_dvd_mul (sends_three ha ma) (sends_three hb mb)) (sends_three hc mc)).trans hh)

lemma four_tail {n a b c d : ℕ} (hn : n ≠ 0) (h : rad n ^ 2 = sigma 1 n)
    (ha : a ∈ n.primeFactors ∧ n.factorization a = 2)
    (hb : b ∈ n.primeFactors ∧ n.factorization b = 2)
    (hc : c ∈ n.primeFactors ∧ n.factorization c = 2)
    (hd : d ∈ n.primeFactors ∧ n.factorization d = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (da : a ∣ sigma 1 (b ^ n.factorization b))
    (db : b ∣ sigma 1 (c ^ n.factorization c))
    (dc : c ∣ sigma 1 (d ^ n.factorization d)) : a = 3 ∨ b = 3 := by
  by_contra! hne
  have ma := (incoming ha hb da).resolve_left hne.1
  have mb := (incoming hb hc db).resolve_left hne.2
  rcases incoming hc hd dc with h3|mc
  · rw [h3, hd.2, sigma_sq (Nat.prime_of_mem_primeFactors hd.1)] at dc
    have md : d % 3 = 1 := by
      have hr : d%3 = 0 ∨ d%3 = 1 ∨ d%3 = 2 := by omega
      rcases hr with hr | hr | hr <;>
        simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hr] at dc ⊢
    exact no_three hn h ha hb hd hab had hbd ma mb md
  · exact no_three hn h ha hb hc hab hac hbc ma mb mc

lemma divides_from {n a q : ℕ} (hn : n ≠ 0) (h : rad n ^ 2 = sigma 1 n)
    (ha : a ∈ n.primeFactors) (hq : q.Prime) (hd : q ∣ sigma 1 (a ^ n.factorization a)) :
    q ∈ n.primeFactors := by
  obtain ⟨pa,da,-⟩ := Nat.mem_primeFactors.mp ha
  have hh := hd.trans (component_divides hn pa da)
  rw [← h] at hh
  exact Nat.mem_primeFactors.mpr
    ⟨hq,(hq.dvd_of_dvd_pow hh).trans (Nat.prod_primeFactors_dvd n),hn⟩

lemma no_single_three {n : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) (h : rad n ^ 2 = sigma 1 n)
    (hm : 3 ∈ n.primeFactors) (he : n.factorization 3 = 1) : False := by
  have hall (p : ℕ) (hp : p ∈ n.primeFactors) (hne : p ≠ 3) : 2 ≤ n.factorization p := by
    have hlow := fact_pos hp
    by_contra hl
    have := distinct_one hn h4 h hm hp he (by omega) (Ne.symm hne)
    omega
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) (hne : p ≠ 3) : n.factorization p = 2 := by
    have hg := hall p hp hne
    by_contra he'
    have hsub : range (3+1) ⊆ range (n.factorization p + 1) := range_mono (by omega)
    have pp := Nat.prime_of_mem_primeFactors hp
    have hl : 3 * p^2 ≤ sigma 1 (p ^ n.factorization p) := by
      rw [sigma_one_apply_prime_pow pp]
      refine le_trans ?_ (sum_le_sum_of_subset hsub)
      simp only [sum_range_succ, sum_range_zero, pow_one, pow_zero]
      nlinarith [Nat.mul_le_mul_right (p^2) pp.two_le]
    let S := n.primeFactors.erase 3
    let d := fun z : ℕ => sigma 1 (z ^ n.factorization z)
    have hp' : p ∈ S := mem_erase.mpr ⟨hne,hp⟩
    have hh : (∏ z ∈ S.erase p, z^2) ≤ ∏ z ∈ S.erase p, d z := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro z hz
      obtain ⟨hz3, hz⟩ := mem_erase.mp (mem_erase.mp hz).2
      exact (sig_ge (Nat.prime_of_mem_primeFactors hz) (hall z hz hz3)).le
    have hr : 0 < ∏ z ∈ S.erase p, z^2 := prod_pos (fun z hz =>
      pow_pos (Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_erase.mp hz).2).2).pos _)
    have ht : (∏ z ∈ n.primeFactors, z^2) = ∏ z ∈ n.primeFactors, d z :=
      (rad_sq n).symm.trans (h.trans (sigma_prod hn))
    rw [← prod_erase_mul _ _ hm, ← prod_erase_mul _ d hm,
      ← prod_erase_mul _ _ hp', ← prod_erase_mul _ d hp', mul_assoc, mul_assoc] at ht
    have h3 : d 3 = 4 := by unfold d; rw [he,sig_one Nat.prime_three]
    have hc : p^2 * 3^2 < d p * d 3 := by
      rw [h3]
      change p^2 * 3^2 < sigma 1 (p ^ n.factorization p) * 4
      nlinarith [pow_pos pp.pos 2]
    exact (ne_of_lt ((Nat.mul_lt_mul_of_pos_left hc hr).trans_le
      (Nat.mul_le_mul_right _ hh))) ht
  have step {a q : ℕ} (ha : a ∈ n.primeFactors) (na : a ≠ 3)
      (hq : q.Prime) (hd : q ∣ a^2 + a + 1) : q ∈ n.primeFactors :=
    divides_from hn h ha hq (by rw [hs a ha na, sigma_sq (Nat.prime_of_mem_primeFactors ha)]; exact hd)
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 4) h4, hn⟩
  have h7 := step (q := 7) h2 (by decide) (by decide) (by decide)
  have h19 := step (q := 19) h7 (by decide) (by decide) (by decide)
  have h127 := step (q := 127) h19 (by decide) (by decide) (by decide)
  exact no_three hn h ⟨h7,hs _ h7 (by decide)⟩ ⟨h19,hs _ h19 (by decide)⟩
    ⟨h127,hs _ h127 (by decide)⟩ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

lemma end_three {n a b y : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) (h : rad n ^ 2 = sigma 1 n)
    (ha : a ∈ n.primeFactors ∧ n.factorization a = 2)
    (hb : b ∈ n.primeFactors ∧ n.factorization b = 2)
    (hy : y ∈ n.primeFactors) (ey : n.factorization y = 1)
    (hd : y ∣ sigma 1 (a ^ n.factorization a)) (he : a ∣ sigma 1 (b ^ n.factorization b))
    (hor : a = 3 ∨ b = 3) :
    (a = 3 ∧ y = 13) ∨ (b = 3 ∧ a = 13 ∧ y = 61) := by
  have py := Nat.prime_of_mem_primeFactors hy
  have pa := Nat.prime_of_mem_primeFactors ha.1
  rw [ha.2, sigma_sq pa] at hd
  rcases hor with h3|h3
  · rw [h3] at hd
    exact Or.inl ⟨h3, (((by decide : Nat.Prime 13).dvd_iff_eq py.ne_one).mp hd).symm⟩
  · rw [hb.2,sigma_sq (Nat.prime_of_mem_primeFactors hb.1),h3] at he
    have h13 := (((by decide : Nat.Prime 13).dvd_iff_eq pa.ne_one).mp he).symm
    rw [h13] at hd
    have hne : y ≠ 3 := by rintro rfl; exact no_single_three hn h4 h hy ey
    have hv := py.dvd_mul.mp (show y ∣ 3 * 61 by exact hd)
    have h61 := hv.resolve_left (fun hh => hne ((Nat.prime_three.dvd_iff_eq py.ne_one).mp hh).symm)
    exact Or.inr ⟨h3,h13,(((by decide : Nat.Prime 61).dvd_iff_eq py.ne_one).mp h61).symm⟩

lemma long_chain {n y a b c d : ℕ} {l : List ℕ}
    (hn : n ≠ 0) (h4 : 4 ∣ n) (h : rad n ^ 2 = sigma 1 n)
    (hy : y ∈ n.primeFactors) (ey : n.factorization y = 1)
    (nd : (a :: b :: c :: d :: l).Nodup)
    (ht : ∀ w ∈ a :: b :: c :: d :: l, w ∈ n.primeFactors ∧ n.factorization w = 2)
    {x : ℕ} (hh : (y :: ((a :: b :: c :: d :: l) ++ [x])).IsChain
      (fun q p => q ∣ sigma 1 (p ^ n.factorization p))) :
    l = [] ∧ ((a = 3 ∧ y = 13) ∨ (b = 3 ∧ a = 13 ∧ y = 61)) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  simp only [List.forall_mem_cons] at ht
  simp only [List.cons_append, List.isChain_cons_cons] at hh
  obtain ⟨⟨ab,ac,ad,al⟩,⟨bc,bd,bl⟩,⟨cd,cl⟩,dl,-⟩ := nd
  obtain ⟨ha,hb,hc,hd,hl⟩ := ht
  obtain ⟨dy,da,db,dc,hrest⟩ := hh
  have hor := four_tail hn h ha hb hc hd ab ac bc ad bd da db dc
  refine ⟨?_,end_three hn h4 h ha hb hy ey dy da hor⟩
  cases l with
  | nil => rfl
  | cons e l =>
    have he := hl e (by simp)
    have de := (List.isChain_cons_cons.mp hrest).1
    have mc := incoming hc hd dc
    have md := incoming hd he de
    exfalso
    rcases hor with h3|h3
    · exact no_three hn h hb hc hd bc bd cd
        ((incoming hb hc db).resolve_left (by omega)) (mc.resolve_left (by omega))
        (md.resolve_left (by omega))
    · exact no_three hn h ha hc hd ac ad cd
        ((incoming ha hb da).resolve_left (by omega)) (mc.resolve_left (by omega))
        (md.resolve_left (by omega))

lemma two_or_more {n a b : ℕ} (hn : n ≠ 0) (h4 : 4 ∣ n) (h : rad n ^ 2 = sigma 1 n)
    (ha : a ∈ n.primeFactors ∧ n.factorization a = 2)
    (hb : b ∈ n.primeFactors ∧ n.factorization b = 2)
    (hd : a ∣ sigma 1 (b ^ n.factorization b)) : 9 ∣ n := by
  have hm : 3 ∈ n.primeFactors := by
    rcases incoming ha hb hd with h3|h3
    · exact h3 ▸ ha.1
    · exact divides_from hn h ha.1 Nat.prime_three (sends_three ha h3)
  have he := fact_pos hm
  have hh : n.factorization 3 ≠ 1 := no_single_three hn h4 h hm
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hn (k := 2)).mpr (by omega)

/-- A direct arrow between two different first-power primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → x ≠ y → x % 4 = 1 → y % 4 = 1 → y ∣ x + 1 →
    rad n ^ 2 ≠ sigma 1 n

/-- One intermediate square between two different first-power primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → x ≠ y → x % 4 = 1 → y % 4 = 1 →
    y % 3 = 1 → ∀ a ∈ n.primeFactors, n.factorization a = 2 →
    a ∣ x + 1 → y ∣ a^2 + a + 1 →
    rad n ^ 2 ≠ sigma 1 n

/-- Two or three intermediate squares. The endpoints may coincide. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → 9 ∣ n → y % 3 = 1 →
    ∀ a b : ℕ, a ∈ n.primeFactors → b ∈ n.primeFactors →
    n.factorization a = 2 → n.factorization b = 2 → a ≠ b →
    a ∣ x + 1 → b ∣ a^2 + a + 1 →
    (y ∣ b^2 + b + 1 ∨ ∃ c ∈ n.primeFactors, n.factorization c = 2 ∧
      c ≠ a ∧ c ≠ b ∧ c ∣ b^2 + b + 1 ∧ y ∣ c^2 + c + 1) →
    rad n ^ 2 ≠ sigma 1 n

/-- Four intermediate squares, forcing the small endpoint 13 or 61. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → 5 ≤ n.primeFactors.card →
    ∀ x y : ℕ, x ∈ n.primeFactors → y ∈ n.primeFactors →
    n.factorization x = 1 → n.factorization y = 1 → 9 ∣ n →
    ∀ a b c d : ℕ, a ∈ n.primeFactors → b ∈ n.primeFactors →
    c ∈ n.primeFactors → d ∈ n.primeFactors →
    n.factorization a = 2 → n.factorization b = 2 →
    n.factorization c = 2 → n.factorization d = 2 → [d,c,b,a].Nodup →
    a ∣ x + 1 → b ∣ a^2 + a + 1 → c ∣ b^2 + b + 1 →
    d ∣ c^2 + c + 1 → y ∣ d^2 + d + 1 →
    ((d = 3 ∧ y = 13) ∨ (c = 3 ∧ d = 13 ∧ y = 61)) →
    rad n ^ 2 ≠ sigma 1 n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a338790_R1_H2_R2.H2 := by
  intro h0 h1 h23 hlong n hn0 h4 hw hcard h
  have hn := hn0.ne'
  obtain ⟨w,pw,dw,nw⟩ := hw
  have hw' : w ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨pw,dw,hn⟩
  have ew : n.factorization w = 1 := by
    have hpos := fact_pos hw'
    rw [pw.pow_dvd_iff_le_factorization hn] at nw
    omega
  obtain ⟨x,hx,ex,y,hy,ey,l,nd,ht,hc⟩ := return_chain hn h4 h ⟨w,hw',ew⟩
  have px := Nat.prime_of_mem_primeFactors hx
  have py := Nat.prime_of_mem_primeFactors hy
  have sx : sigma 1 (x ^ n.factorization x) = x + 1 := by rw [ex,sig_one px]
  have ss {p : ℕ} (hp : p ∈ n.primeFactors ∧ n.factorization p = 2) :
      sigma 1 (p ^ n.factorization p) = p^2 + p + 1 := by
    rw [hp.2,sigma_sq (Nat.prime_of_mem_primeFactors hp.1)]
  have ny : y ≠ 3 := by rintro rfl; exact no_single_three hn h4 h hy ey
  have diff (hne : x ≠ y) : x % 4 = 1 ∧ y % 4 = 1 :=
    ⟨distinct_one hn h4 h hx hy ex ey hne,distinct_one hn h4 h hy hx ey ex hne.symm⟩
  cases l with
  | nil =>
    have hd := (List.isChain_cons_cons.mp hc).1
    rw [sx] at hd
    have hne : x ≠ y := by
      rintro rfl
      exact px.not_dvd_one ((Nat.dvd_add_right (dvd_refl x)).mp hd)
    exact h0 n hn0 h4 hcard x y hx hy ex ey hne (diff hne).1 (diff hne).2 hd h
  | cons a l =>
    have ha := ht a (by simp)
    have hd := (List.isChain_cons_cons.mp hc).1
    rw [ss ha] at hd
    have my := (three_direction py hd).resolve_left ny
    cases l with
    | nil =>
      have dh := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
      rw [sx] at dh
      have hne : x ≠ y := by
        rintro rfl
        have h8 : ¬ 8 ∣ x + 1 := by
          intro h8
          have hh := component_divides hn px (Nat.mem_primeFactors.mp hx).2.1
          rw [sx,← h] at hh
          exact no_prime_cube (squarefree_prime_product n) Nat.prime_two (h8.trans hh)
        exact no_short_loop px (Nat.prime_of_mem_primeFactors ha.1)
          (px.eq_two_or_odd.resolve_left (one_not_two hn h4 ex)) h8 dh hd
      exact h1 n hn0 h4 hcard x y hx hy ex ey hne (diff hne).1 (diff hne).2
        my a ha.1 ha.2 dh hd h
    | cons b l =>
      have hb := ht b (by simp)
      have da := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
      have h9 := two_or_more hn h4 h ha hb da
      cases l with
      | nil =>
        simp only [List.cons_append, List.nil_append,List.isChain_cons_cons,sx,ss hb] at hc
        have hnab : b ≠ a := by simpa [ne_comm] using nd
        exact h23 n hn0 h4 hcard x y hx hy ex ey h9 my b a hb.1 ha.1 hb.2 ha.2 hnab
          hc.2.2.1 hc.2.1 (Or.inl hd) h
      | cons c l =>
        have hcc := ht c (by simp)
        cases l with
        | nil =>
          simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,sx,ss hb,ss hcc] at hc
          simp only [List.nodup_cons,List.mem_cons,not_or] at nd
          exact h23 n hn0 h4 hcard x y hx hy ex ey h9 my c b hcc.1 hb.1 hcc.2 hb.2
            (Ne.symm nd.2.1.1) hc.2.2.2.1 hc.2.2.1
            (Or.inr ⟨a,ha.1,ha.2,nd.1.2.1,nd.1.1,hc.2.1,hd⟩) h
        | cons d l =>
          have hdd := ht d (by simp)
          obtain ⟨rfl,he⟩ := long_chain hn h4 h hy ey nd ht hc
          simp only [List.cons_append,List.nil_append,List.isChain_cons_cons,sx,ss hb,ss hcc,ss hdd] at hc
          exact hlong n hn0 h4 hcard x y hx hy ex ey h9 d c b a hdd.1 hcc.1 hb.1 ha.1
            hdd.2 hcc.2 hb.2 ha.2 nd hc.2.2.2.2.1 hc.2.2.2.1 hc.2.2.1 hc.2.1 hd he h

end OMA.R_oeis_a338790_R1_H2_R2_H2_R2
