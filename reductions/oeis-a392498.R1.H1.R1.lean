import OMAReductions.R_oeis_a392498_R1
import Mathlib

-- Reduction oeis-a392498.R1.H1.R1
-- Credit: @para1lel
-- Parent by @jh005479-sudo (#148409), following @jarrettbranch,
-- @perturbedmuffin, Marcus Buffett, @swaymun and @romechenko.
-- The radical iteration adapts our #280761 and @dk8827 via Wiki #19566.
-- The paired residue argument is from our complementary A392498 H2
-- reduction. The valuation computation uses LTE as in our #271943.
namespace OMA.R_oeis_a392498_R1_H1_R1
open Finset ArithmeticFunction

-- Keep the full 3-part, even if 3 occurs only once in the root.
set_option maxHeartbeats 650000 in
private lemma split_core {w : ℕ} (hw : 0<w) :
    ∃ h t : ℕ, 0<h ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧ w=h*t ∧
      ∀ q ∈ h.primeFactors, q=3 ∨ q^2 ∣ h := by
  let S := w.primeFactors.filter fun q => q ≠ 3 ∧ ¬ q^2 ∣ w
  obtain ⟨h,he⟩ : (∏ q ∈ S, q) ∣ w :=
    (prod_dvd_prod_of_subset S w.primeFactors (fun q => q)
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd w)
  have hd : h ∣ w := ⟨_, he.trans (mul_comm _ _)⟩
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hco : h.Coprime (∏ q ∈ S, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨_, _, hn⟩ := Finset.mem_filter.mp hq
    apply Nat.Coprime.symm
    apply (hp q hq).coprime_iff_not_dvd.mpr
    intro hqh
    apply hn
    rw [sq, he]
    exact mul_dvd_mul (dvd_prod_of_mem (fun p => p) hq) hqh
  refine ⟨h,_,Nat.pos_of_dvd_of_pos hd hw,?_,?_,hco,he.trans (mul_comm _ _),?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p h q k hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h) (hp q k)).mpr hne))
      (fun p h => (hp p h).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    exact fun q hq => (Nat.coprime_primes Nat.prime_three (hp q hq)).mpr (mem_filter.mp hq).2.1.symm
  intro q hq
  obtain ⟨hpr,hqh,_⟩ := Nat.mem_primeFactors.mp hq
  have hqt := hco.of_dvd_left hqh
  refine or_iff_not_imp_left.mpr fun hne => ?_
  apply (hqt.pow_left 2).dvd_of_dvd_mul_left
  rw [← he]
  by_contra hn
  have hqs : q ∈ S := mem_filter.mpr ⟨hpr.mem_primeFactors (hqh.trans hd) hw.ne',hne,hn⟩
  exact hpr.coprime_iff_not_dvd.mp hqt (dvd_prod_of_mem (fun p => p) hqs)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega


set_option maxHeartbeats 650000 in
private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

set_option maxHeartbeats 650000 in
private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega


set_option maxHeartbeats 650000 in
private lemma terminal {s : ℕ} (hs : Squarefree s) (h3 : ¬3 ∣ s)
    (hd : s^2 ∣ sigma 1 (s^2)) : s = 1 := by
  have hprod : sigma 1 (s^2) = ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    have h := phi_product s.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  rw [hprod] at hd
  have h1 (p) (hp : p ∈ s.primeFactors) : p%3=1 := by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn := mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr ((dvd_pow hpd two_ne_zero).trans hd))
    rw [Nat.coprime_prod_right_iff] at hn
    push Not at hn
    obtain ⟨q,_,hq⟩ := hn
    exact (cyclotomic_prime_mod_three (Nat.prime_of_mem_primeFactors hp)
      (not_not.mp (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq))).resolve_left
        (fun he => h3 (he ▸ hpd))
  have hv : 3^s.primeFactors.card ∣ ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    rw [← Finset.prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,h1 p hp]
  have hle := (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _).pow_right 2).mul_dvd_of_dvd_of_dvd hv hd
  by_contra hn
  have hne := Nat.nonempty_primeFactors.mpr (show 1<s by have := hs.ne_zero;omega)
  have hlt : ∏ p ∈ s.primeFactors, (p^2+p+1) < ∏ p ∈ s.primeFactors, 3*p^2 := by
    refine prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => ?_) hne
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  rw [prod_mul_distrib,prod_const,prod_pow,Nat.prod_primeFactors_of_squarefree hs] at hlt
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos fun _ _ => by positivity) hle)

-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
set_option maxHeartbeats 650000 in
private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm

/- Iterating the radical of the reduced numerator recovers the squarefree tail. -/
set_option maxHeartbeats 650000 in
private lemma recover_tail {t C N a : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0 < N)
    (h : C*sigma 1 (t^2) = N*t^2) (hk : t.primeFactors.card ≤ a) :
    (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a] 1 = t := by
  let g := fun x : ℕ => (C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N
  let f := fun x : ℕ => ∏ p ∈ (g x).primeFactors, p
  have hgt : g t = t^2 := by
    unfold g
    rw [h, Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hn]
  have hft : f t = t := by
    unfold f
    rw [hgt, Nat.primeFactors_pow t (by decide : 2 ≠ 0), Nat.prod_primeFactors_of_squarefree hs]
  have hsplit (x s : ℕ) (hxs : Squarefree (x*s)) :
      sigma 1 ((x*s)^2) = sigma 1 (x^2)*sigma 1 (s^2) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_of_squarefree_mul hxs).pow_left 2).pow_right 2)]
  have gmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : g x ∣ g y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 (x^2) ∣ C*sigma 1 ((x*z)^2) := by
      rw [hsplit x z sy]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have gdvd (x : ℕ) (dx : x ∣ t) : g x ∣ t^2 :=
    (gmono x t dx (dvd_refl t)).trans (dvd_of_eq hgt)
  have gnz (x : ℕ) (dx : x ∣ t) : g x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hs.ne_zero) (gdvd x dx)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (Nat.primeFactors_mono (gmono x y d dy) (gnz y dy))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := (show ∃ s, t = x*s from dx)
    have hsf : Squarefree (x*s) := he ▸ hs
    have hcop : (g x).Coprime s := by
      refine Nat.coprime_of_dvd' fun p hp hpg hps => ?_
      have hpx : p ∣ x := by
        have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpg,gnz x dx⟩
        exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem).trans (dvd_of_eq e)
      simpa only [(Nat.coprime_of_squarefree_mul hsf).gcd_eq_one] using Nat.dvd_gcd hpx hps
    have hd : C*sigma 1 (x^2) ∣ N*x^2 := by
      apply (strip_divides hn).mp
      apply (hcop.pow_right 2).dvd_of_dvd_mul_right
      rw [← mul_pow, ← he]
      exact gdvd x dx
    have hdiv : s^2 ∣ sigma 1 (s^2) := by
      apply Nat.dvd_of_mul_dvd_mul_left (mul_pos hn (pow_pos (Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero) 2))
      rw [he, hsplit x s hsf, mul_pow, ← mul_assoc, ← mul_assoc] at h
      rw [← h]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    have hst : s ∣ t := by rw [he]; exact dvd_mul_left _ _
    rw [he, terminal hsf.of_mul_right (fun d => h3 (d.trans hst)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n] 1 ∣ t ∧ f^[n] 1 ∣ f (f^[n] 1) ∧
      (f^[n] 1 = t ∨ n ≤ (f^[n] 1).primeFactors.card) := by
    induction n with
    | zero => exact ⟨one_dvd _, one_dvd _, Or.inr (Nat.zero_le _)⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n] 1
      have dt : f x ∣ t := (hmono x t dx (dvd_refl t)).trans (dvd_of_eq hft)
      rw [Function.iterate_succ_apply']
      refine ⟨dt,hmono x (f x) df dt,?_⟩
      rcases ih with he|he
      · exact Or.inl (by rw [he,hft])
      by_cases eq : f x = x
      · exact Or.inl (eq.trans (fixed x dx eq))
      right
      have sy := hs.squarefree_of_dvd dt
      have sx := hs.squarefree_of_dvd dx
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,_,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))

-- Prime splitting argument of @para1lel (#270161, #269578) and @dk8827 (LTS Wiki #19566).
set_option maxHeartbeats 650000 in
private lemma tail_budget {t C N : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hc : 0 < C)
    (hn : 0 < N) (h : C * sigma 1 (t^2) = N * t^2) :
    t.primeFactors.card ≤ C.primeFactors.card + N.factorization 3 := by
  have hphi := phi_product t.primeFactors (fun _ hq => (Nat.mem_primeFactors.mp hq).1)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hphi
  rw [hphi] at h
  let A := t.primeFactors.filter (fun q => q % 3 = 1)
  let B := t.primeFactors.filter (fun q => ¬q % 3 = 1)
  have hB : B ⊆ C.primeFactors := by
    intro q hq
    obtain ⟨hmem, hres⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hcop : q.Coprime (∏ r ∈ t.primeFactors, (r^2+r+1)) := by
      refine Nat.coprime_prod_right_iff.mpr fun r _ => hp.coprime_iff_not_dvd.mpr fun hr => ?_
      rcases cyclotomic_prime_mod_three hp hr with he | he
      · exact h3 (he ▸ hd)
      · exact hres he
    refine Nat.mem_primeFactors.mpr ⟨hp, hcop.dvd_of_dvd_mul_right ?_, hc.ne'⟩
    rw [h, sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd t) N
  have hA : 3^A.card ∣ ∏ q ∈ A, (q^2+q+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hres := (Finset.mem_filter.mp hq).2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (q^2), Nat.pow_mod, hres]
  have hpow : 3^A.card ∣ N * t^2 := by
    rw [← h]
    exact dvd_mul_of_dvd_right (hA.trans (Finset.prod_dvd_prod_of_subset A t.primeFactors
      (fun q => q^2+q+1) (Finset.filter_subset _ _))) C
  have hcop := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2).pow_left A.card
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp
    (hcop.dvd_of_dvd_mul_right hpow)
  rw [← Finset.card_filter_add_card_filter_not (fun q => q % 3 = 1), Nat.add_comm]
  exact Nat.add_le_add (Finset.card_le_card hB) hval

set_option maxHeartbeats 650000 in
private lemma sigpos105 {w : ℕ} (hw : 0<w) : 0<sigma 1 w := by
  rw [sigma_one_apply]
  exact lt_of_lt_of_le Nat.one_pos (single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.one_mem_divisors.mpr hw.ne'))

set_option maxHeartbeats 650000 in
private lemma split107 {s : ℕ} (hs : Squarefree s) (h3 : ¬3 ∣ s) :
    ∃ u v : ℕ, s=u*v ∧ Squarefree u ∧ Squarefree v ∧
      (∀ r ∈ u.primeFactors, r%3=1) ∧ (∀ r ∈ v.primeFactors, r%3=2) ∧
      u.primeFactors.card=(s.primeFactors.filter fun r => r%3=1).card := by
  let A := s.primeFactors.filter (fun r => r%3=1)
  let B := s.primeFactors.filter (fun r => ¬r%3=1)
  let u := ∏ r ∈ A,r
  let v := ∏ r ∈ B,r
  have he : s=u*v := by
    unfold u A v B
    rw [prod_filter_mul_prod_filter_not,Nat.prod_primeFactors_of_squarefree hs]
  have hp (T : Finset ℕ) (ht : T ⊆ s.primeFactors) : (∏ r ∈ T,r).primeFactors=T := by
    have hsub : ∏ r ∈ T,r ∣ s := (prod_dvd_prod_of_subset T s.primeFactors (fun r => r) ht).trans
      (Nat.prod_primeFactors_dvd s)
    ext r
    constructor
    · intro hr
      have hpr := Nat.prime_of_mem_primeFactors hr
      by_contra hnot
      apply hpr.coprime_iff_not_dvd.mp _ (Nat.dvd_of_mem_primeFactors hr)
      exact Nat.coprime_prod_right_iff.mpr fun p hp =>
        (Nat.coprime_primes hpr (Nat.prime_of_mem_primeFactors (ht hp))).mpr
          (fun hh => hnot (hh.symm ▸ hp))
    · intro hr
      exact (Nat.prime_of_mem_primeFactors (ht hr)).mem_primeFactors
        (dvd_prod_of_mem (fun r => r) hr) (ne_zero_of_dvd_ne_zero hs.ne_zero hsub)
  have hu : u.primeFactors=A := hp A (filter_subset _ _)
  have hv : v.primeFactors=B := hp B (filter_subset _ _)
  have hsf : Squarefree (u*v) := he ▸ hs
  refine ⟨u,v,he,hsf.of_mul_left,hsf.of_mul_right,?_,?_,congrArg card hu⟩
  · rw [hu];exact fun _ hr => (mem_filter.mp hr).2
  rw [hv]
  intro r hr
  obtain ⟨hr,hn⟩ := mem_filter.mp hr
  have hn0 : r%3≠0 := fun hd => h3 ((Nat.dvd_iff_mod_eq_zero.mpr hd).trans (Nat.dvd_of_mem_primeFactors hr))
  omega

set_option maxHeartbeats 650000 in
private lemma inert107 {r s : ℕ} (hr : r.Prime) (hres : r%3=2) (hs : Squarefree s) :
    r.Coprime (sigma 1 (s^2)) := by
  have hφ := phi_product s.primeFactors (fun _ ht => Nat.prime_of_mem_primeFactors ht)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hφ
  rw [hφ]
  refine Nat.coprime_prod_right_iff.mpr fun p _ => hr.coprime_iff_not_dvd.mpr fun hd => ?_
  rcases cyclotomic_prime_mod_three hr hd with h|h <;> omega

set_option maxHeartbeats 650000 in
private lemma quotient107 {C N v : ℕ} (hn : 0<N) (hv : Squarefree v)
    (hi : ∀ r ∈ v.primeFactors, r%3=2) (he : C*sigma 1 (v^2)=N*v^2) :
    v^2=C/Nat.gcd C N ∧ sigma 1 (v^2) ∣ N := by
  have hc : (v^2).Coprime (sigma 1 (v^2)) := by
    apply Nat.Coprime.pow_left
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hv]
    exact Nat.coprime_prod_left_iff.mpr fun r hr => inert107 (Nat.prime_of_mem_primeFactors hr) (hi r hr) hv
  refine ⟨Nat.dvd_antisymm ?_ ((strip_divides hn).mpr (he ▸ dvd_mul_right _ _)),
    hc.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_left _ _)⟩
  apply hc.dvd_of_dvd_mul_right
  rw [← Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_right C hn),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left C N),he]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_right C N) (dvd_refl _)

set_option maxHeartbeats 650000 in
private lemma pure106 {q r j E : ℕ} (hr : r.Prime) (hs : q^j = r^2+r+1)
    (hp : q^E ≡ 1 [MOD r^2]) : r ∣ E := by
  have hbase : q^j ≡ r+1 [MOD r^2] := by
    rw [hs, add_assoc]
    simpa only [zero_add] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (r^2))).add_right (r+1)
  have hlin (n : ℕ) : (q^j)^n ≡ n*r+1 [MOD r^2] := by
    induction n with
    | zero => simp [Nat.ModEq.refl]
    | succ n ih =>
      rw [pow_succ]
      refine (ih.mul hbase).trans ?_
      rw [show (n*r+1)*(r+1) = r^2*n + ((n+1)*r+1) by ring]
      simpa only [zero_add] using
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (r^2) n)).add_right ((n+1)*r+1)
  have hpow : (q^j)^E ≡ 1 [MOD r^2] := by
    rw [pow_right_comm]
    simpa only [one_pow] using hp.pow j
  have hdiv := (Nat.modEq_iff_dvd' (Nat.le_add_left 1 (E*r))).mp (hpow.symm.trans (hlin E))
  rw [Nat.add_sub_cancel, pow_two] at hdiv
  exact Nat.dvd_of_mul_dvd_mul_right hr.pos hdiv

set_option maxHeartbeats 650000 in
private lemma geom106 {q r e : ℕ} (hq : q.Prime) (hd : r^2 ∣ sigma 1 (q^e)) :
    q^(e+1) ≡ 1 [MOD r^2] := by
  rw [sigma_one_apply_prime_pow hq] at hd
  have hsum := geom_sum_mul_add (q-1) (e+1)
  rw [Nat.sub_add_cancel hq.one_le] at hsum
  rw [← hsum]
  simpa only [zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right_of_dvd hd (q-1))).add_right 1

set_option maxHeartbeats 650000 in
private lemma approx106 (j E B : ℕ) (he : 0 < E) (hb : 0 < B) :
    ∃ i d : ℕ, 0 < i ∧ i ≤ B ∧ d ≤ E / B ∧ (i * j ≡ d [MOD E] ∨ i * j + d ≡ 0 [MOD E]) := by
  let w := E / B + 1
  let r (n : ℕ) := n * j % E
  let f (n : ℕ) := r n / w
  have hw : 0 < w := Nat.succ_pos _
  have hE : E < B * w := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  have hf : Set.MapsTo f (range (B + 1)) (range B) := by
    intro n _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr ((Nat.mod_lt (n * j) he).trans hE))
  obtain ⟨a, b, hab, hB, heq⟩ : ∃ a b : ℕ, a < b ∧ b ≤ B ∧ f a = f b := by
    obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp only [card_range, Nat.lt_succ_self]) hf
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, Nat.le_of_lt_succ (mem_range.mp hy), h⟩
    · exact ⟨y, x, hgt, Nat.le_of_lt_succ (mem_range.mp hx), h.symm⟩
  have ha : r a % w + w * f a = r a := Nat.mod_add_div _ _
  have hb' : r b % w + w * f b = r b := Nat.mod_add_div _ _
  rw [heq] at ha
  have hma := Nat.mod_lt (r a) hw
  have hmb := Nat.mod_lt (r b) hw
  have hdiff : r a + (b - a) * j ≡ r b [MOD E] := calc
    _ ≡ a * j + (b - a) * j [MOD E] := (Nat.mod_modEq _ _).add_right _
    _ = b * j := by rw [← Nat.add_mul, Nat.add_sub_of_le hab.le]
    _ ≡ r b [MOD E] := (Nat.mod_modEq _ _).symm
  rcases le_total (r a) (r b) with h | h
  · refine ⟨b - a, r b - r a, Nat.sub_pos_of_lt hab, (Nat.sub_le _ _).trans hB, by omega, .inl ?_⟩
    apply Nat.ModEq.add_left_cancel' (r a)
    rw [Nat.add_sub_of_le h]
    exact hdiff
  · refine ⟨b - a, r a - r b, Nat.sub_pos_of_lt hab, (Nat.sub_le _ _).trans hB, by omega, .inr ?_⟩
    apply Nat.ModEq.add_left_cancel' (r a)
    rw [← Nat.add_assoc, Nat.add_zero]
    simpa only [Nat.add_sub_of_le h] using hdiff.add_right (r a - r b)

set_option maxHeartbeats 650000 in
private lemma mixed106 {q r c j E B : ℕ} (hq : q.Prime) (hc : 1 < c) (hqc : ¬q ∣ c)
    (hs : q^j*c = r^2+r+1) (hp : q^E ≡ 1 [MOD r])
    (ha : ∃ i d : ℕ, 0 < i ∧ i ≤ B ∧ d ≤ E/B ∧
      (i*j ≡ d [MOD E] ∨ i*j+d ≡ 0 [MOD E])) : r ≤ c^B*q^(E/B) := by
  obtain ⟨i, d, hi, hiB, hd, hcase⟩ := ha
  have hred (t : ℕ) : q^t ≡ q^(t % E) [MOD r] := by
    calc
      q^t = q^(t % E) * (q^E)^(t / E) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ q^(t % E) [MOD r] := by
        simpa only [one_pow, mul_one] using (hp.pow (t / E)).mul_left (q^(t % E))
  have hmove {a b : ℕ} (hab : a ≡ b [MOD E]) : q^a ≡ q^b [MOD r] := by
    have heq : a % E = b % E := hab
    exact (hred a).trans (by rw [heq]; exact (hred b).symm)
  have hbase : q^j*c ≡ 1 [MOD r] := by
    have hz : r^2+r ≡ 0 [MOD r] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_pow_self r (by decide)) (dvd_refl r))
    rw [hs]
    simpa only [zero_add] using hz.add_right 1
  have hpow : q^(i*j) * c^i ≡ 1 [MOD r] := by
    simpa only [mul_pow, ← pow_mul, mul_comm j i, one_pow] using hbase.pow i
  by_contra! hr
  have hprod : q^d * c^i < r := by
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hiB)
      (Nat.pow_le_pow_right hq.pos hd)) hr
  have hci : 1 < c^i := Nat.one_lt_pow hi.ne' hc
  have hleft := Nat.le_mul_of_pos_left (c^i) (pow_pos hq.pos d)
  rcases hcase with hplus | hminus
  · have hm := ((hmove hplus).symm.mul_right (c^i)).trans hpow
    have hbig := lt_of_lt_of_le hci hleft
    exact hbig.ne' (hm.eq_of_lt_of_lt hprod (hbig.trans hprod))
  · have hz : q^(i*j+d) ≡ 1 [MOD r] := by simpa only [pow_zero] using hmove hminus
    have hm : c^i ≡ q^d [MOD r] := by
      calc
        c^i ≡ q^(i*j+d) * c^i [MOD r] := by simpa only [one_mul] using hz.symm.mul_right (c^i)
        _ = q^(i*j) * c^i * q^d := by rw [pow_add, mul_right_comm]
        _ ≡ q^d [MOD r] := by simpa only [one_mul] using hpow.mul_right (q^d)
    have hright := Nat.le_mul_of_pos_right (q^d) (lt_trans Nat.zero_lt_one hci)
    have heq := hm.eq_of_lt_of_lt (lt_of_le_of_lt hleft hprod) (lt_of_le_of_lt hright hprod)
    by_cases hd0 : d = 0
    · exact hci.ne' (by simpa only [hd0, pow_zero] using heq)
    · exact hqc (hq.dvd_of_dvd_pow (heq.symm ▸ dvd_pow_self q hd0 : q ∣ c^i))

-- Pay for exceptional primes once, by their product rather than their count.
set_option maxHeartbeats 650000 in
private lemma parts106 {q e s S H B : ℕ} (hq : q.Prime) (hs : Squarefree s)
    (hS : 0 < S) (hH : 0 < H) (hb : 0 < B)
    (hin : s^2 ∣ sigma 1 (q^e)*S) (hout : sigma 1 (s^2) ∣ q^e*H) :
    s ≤ S*(e+1)*(H^B*q^((e+1)/B*Nat.log 2 H)) := by
  let R := s.primeFactors.filter (fun r => r ∣ S*(e+1))
  let T := s.primeFactors.filter (fun r => ¬r ∣ S*(e+1))
  let f := fun r : ℕ => r^2+r+1
  let c := fun r => ordCompl[q] (f r)
  have hp (r) (hr : r ∈ s.primeFactors) := Nat.prime_of_mem_primeFactors hr
  have hleft : ∏ r ∈ R, r ≤ S*(e+1) := by
    apply Nat.le_of_dvd (by positivity)
    refine (prod_dvd_prod_of_subset R (S*(e+1)).primeFactors (fun r => r) ?_).trans
      (Nat.prod_primeFactors_dvd _)
    intro r hr
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    exact (hp r hr).mem_primeFactors hd (by positivity)
  have hprod : ∏ r ∈ T, c r ∣ H := by
    have hc : q.Coprime (∏ r ∈ T, c r) :=
      Nat.coprime_prod_right_iff.mpr fun r _ => Nat.coprime_ordCompl hq (by unfold f;omega)
    apply (hc.symm.pow_right e).dvd_of_dvd_mul_left
    refine dvd_trans ?_ hout
    rw [← Nat.prod_primeFactors_of_squarefree hs,phi_product _ hp]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset T s.primeFactors f (filter_subset _ _))
    refine prod_dvd_prod_of_dvd _ _ fun r _ => ?_
    exact ⟨_,(Nat.ordProj_mul_ordCompl_eq_self (f r) q).symm.trans (mul_comm _ _)⟩
  have hsmall := Nat.le_of_dvd hH hprod
  have hstep (r) (hr : r ∈ T) : 1 < c r ∧ r ≤ c r ^ B * q^((e+1)/B) := by
    obtain ⟨hr,hno⟩ := mem_filter.mp hr
    have hrp := hp r hr
    have hrd : r^2 ∣ sigma 1 (q^e) := by
      have hco : r.Coprime S := hrp.coprime_iff_not_dvd.mpr fun h => hno (dvd_mul_of_dvd_left h _)
      exact (hco.pow_left 2).dvd_of_dvd_mul_right ((pow_dvd_pow_of_dvd
        (Nat.dvd_of_mem_primeFactors hr) 2).trans hin)
    have hcon := geom106 hq hrd
    have hf : q^((f r).factorization q)*c r = r^2+r+1 := Nat.ordProj_mul_ordCompl_eq_self (f r) q
    have hcr : 1 < c r := by
      have hpos : 0 < c r := Nat.ordCompl_pos _ (by unfold f;omega)
      by_contra! hle
      rw [show c r = 1 by omega,mul_one] at hf
      exact hno (dvd_mul_of_dvd_right (pure106 hrp hf hcon) _)
    exact ⟨hcr,mixed106 hq hcr (hq.coprime_iff_not_dvd.mp
      (Nat.coprime_ordCompl hq (by unfold f;omega))) hf
      (hcon.of_dvd (dvd_pow_self r two_ne_zero)) (approx106 _ _ _ (by omega) hb)⟩
  have hcount : T.card ≤ Nat.log 2 H := by
    apply Nat.le_log_of_pow_le (by decide)
    apply le_trans _ hsmall
    simpa using prod_le_prod' (s := T) (f := fun _ => (2:ℕ)) (g := c)
      fun r hr => (hstep r hr).1
  have hright : ∏ r ∈ T, r ≤ H^B*q^((e+1)/B*Nat.log 2 H) := by
    have hw : (∏ r ∈ T,r) ≤ ∏ r ∈ T, (c r ^ B * q ^ ((e+1)/B)) :=
      prod_le_prod' fun r hr => (hstep r hr).2
    rw [prod_mul_distrib,prod_pow,prod_const,← pow_mul] at hw
    exact hw.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hsmall _) (Nat.pow_le_pow_right
      hq.pos (Nat.mul_le_mul_left _ hcount)))
  have hfin := Nat.mul_le_mul hleft hright
  unfold R T at hfin
  rw [prod_filter_mul_prod_filter_not,Nat.prod_primeFactors_of_squarefree hs] at hfin
  exact hfin

set_option maxHeartbeats 650000 in
private lemma growth106 {q : ℕ} (hq : 13 ≤ q) (e : ℕ) : (e+1)^8 ≤ 5^8*q^e := by
  have hq0 : 0<q := by omega
  by_cases he : e ≤ 4
  · exact (Nat.pow_le_pow_left (show e+1 ≤ 5 by omega) 8).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hq0 _))
  replace he : 4 ≤ e := by omega
  induction e, he using Nat.le_induction with
  | base => exact Nat.le_mul_of_pos_right _ (pow_pos hq0 _)
  | succ e he ih =>
    have h := Nat.pow_le_pow_left (show 5*(e+1+1) ≤ 6*(e+1) by omega) 8
    rw [mul_pow,mul_pow] at h
    have hstep : (e+1+1)^8 ≤ (e+1)^8*13 := by omega
    rw [pow_succ q,← mul_assoc]
    exact hstep.trans (Nat.mul_le_mul ih hq)

set_option maxHeartbeats 650000 in
private lemma height106 {q e s S H : ℕ} (hq : q.Prime) (hq13 : 13 ≤ q)
    (he : 1 ≤ e) (hs : Squarefree s) (hS : 0<S) (hH : 0<H)
    (hin : s^2 ∣ sigma 1 (q^e)*S) (hout : sigma 1 (s^2) ∣ q^e*H)
    (hsize : q^e ≤ H*s^2) :
    let B := 16*(Nat.log 2 H+1)
    q^e ≤ 5^4*(H*(S*H^B)^2)^2 := by
  intro B
  let m := (e+1)/B*Nat.log 2 H
  let D := H*(S*H^B)^2
  have hb : 0<B := by unfold B;positivity
  have hp := parts106 hq hs hS hH hb hin hout
  have hm : m*8 ≤ e := by
    have hx := (Nat.le_div_iff_mul_le hb).mp (le_refl ((e+1)/B))
    change (e+1)/B*(16*(Nat.log 2 H+1)) ≤ e+1 at hx
    unfold m
    nlinarith [Nat.zero_le ((e+1)/B)]
  have hu : q^e ≤ D*(e+1)^2*(q^m)^2 := by
    apply (hsize.trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left hp 2))).trans
    unfold D m
    exact le_of_eq (by ring)
  have hq0 := hq.pos
  have h4 : (q^e)^4 ≤ (5^4*D^2)^2*(q^e)^2 := by
    calc
      _ ≤ (D*(e+1)^2*(q^m)^2)^4 := Nat.pow_le_pow_left hu 4
      _ = D^4*(e+1)^8*q^(m*8) := by rw [pow_mul];ring
      _ ≤ D^4*(5^8*q^e)*q^e := Nat.mul_le_mul (Nat.mul_le_mul_left _
        (growth106 hq13 e)) (Nat.pow_le_pow_right hq0 hm)
      _ = _ := by ring
  have h2 : (q^e)^2 ≤ (5^4*D^2)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<(q^e)^2 by positivity)
    rw [← pow_add]
    exact h4
  exact le_of_not_gt fun h => (Nat.not_lt_of_ge h2) (Nat.pow_lt_pow_left h two_ne_zero)

set_option maxHeartbeats 650000 in
private lemma one106 {q s S : ℕ} (hq : q.Prime) (h13 : 13 ≤ q) (hS : 0<S)
    (hs : Squarefree s) (hin : s^2 ∣ sigma 1 (q^1)*S) (hout : q ∣ S*sigma 1 (s^2)) :
    q ≤ S^2+S+1 := by
  rcases hq.dvd_mul.mp hout with h|h
  · have := Nat.le_of_dvd hS h;omega
  have hphi := phi_product s.primeFactors (fun _ hr => Nat.prime_of_mem_primeFactors hr)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hphi
  rw [hphi] at h
  obtain ⟨r,hr,hd⟩ : ∃ r ∈ s.primeFactors, q ∣ r^2+r+1 := by
    by_contra! hn
    exact hq.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr
      fun r hr => hq.coprime_iff_not_dvd.mpr (hn r hr)) h
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hle := Nat.le_of_dvd (by positivity : 0<r^2+r+1) hd
  have hr3 : 3 ≤ r := by nlinarith
  have hrS : r ∣ S := by
    by_contra hno
    have hdiv := ((hrp.coprime_iff_not_dvd.mpr hno).pow_left 2).dvd_of_dvd_mul_right
      ((pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr) 2).trans hin)
    rw [sigma_one_apply_prime_pow hq] at hdiv
    simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at hdiv
    have hq1 := Nat.le_of_dvd (by omega : 0 < 1+q) hdiv
    have hlt : r^2+r+1 < 2*q := by nlinarith
    obtain ⟨m,hm⟩ := hd
    have h1 : m=1 := by nlinarith
    rw [h1,mul_one] at hm
    have hx := (dvd_pow_self r two_ne_zero).trans hdiv
    rw [← hm,show 1+(r^2+r+1)=r*(r+1)+2 by ring] at hx
    have h2 := (Nat.dvd_add_right (dvd_mul_right r (r+1))).mp hx
    have := Nat.le_of_dvd (by decide : 0<2) h2
    omega
  have := Nat.le_of_dvd hS hrS
  nlinarith

-- The conversion of LTE to factorization follows @para1lel #271943 (geom_cube).
set_option maxHeartbeats 650000 in
private lemma euler107 {q e : ℕ} (hq : q.Prime) (h3 : ¬ 3 ∣ q) (he : e % 4 = 1) :
    (sigma 1 (q^e)).factorization 3 = (q+1).factorization 3 + (e+1).factorization 3 := by
  simp only [sigma_apply_prime_pow hq, mul_one]
  let n := (e + 1) / 2
  have hn : n ≠ 0 := by unfold n; omega
  have hd : 2 * n = e + 1 := by unfold n; omega
  have half : n.factorization 3 = (e + 1).factorization 3 := by
    rw [← hd, Nat.factorization_mul (by decide) hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by decide), zero_add]
  have hsq : 1 < q^2 := Nat.one_lt_pow (by decide) hq.one_lt
  have hdiv : 3 ∣ q^2 - 1 := by
    apply (Nat.modEq_iff_dvd' hsq.le).mp
    rw [Nat.dvd_iff_mod_eq_zero] at h3
    change 1 % 3 = q^2 % 3
    rw [Nat.pow_mod]
    rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h <;> rw [h]
  have hlte := padicValNat.pow_sub_pow (show Odd 3 from ⟨1, rfl⟩) hsq hdiv
    (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)) hn
  rw [← pow_mul, hd, one_pow, ← Nat.factorization_def _ Nat.prime_three,
    ← Nat.factorization_def _ Nat.prime_three, ← Nat.factorization_def _ Nat.prime_three, half] at hlte
  have hs : 0 < ∑ i ∈ range (e + 1), q^i := by
    rw [geom_sum_succ]
    exact Nat.succ_pos _
  have hp : 1 < q^(e+1) := Nat.one_lt_pow (Nat.succ_ne_zero e) hq.one_lt
  have hpair : (q^2 - 1) * (∑ i ∈ range (e + 1), q^i) = (q + 1) * (q^(e+1) - 1) := by
    have hdiff : q^2 - 1 = (q + 1) * (q - 1) := by
      rw [Nat.mul_sub, mul_one, Nat.add_mul, one_mul, pow_two]
      omega
    rw [hdiff, mul_assoc, mul_comm (q - 1), geom_sum_mul_of_one_le hq.one_lt.le]
  have hv := congrArg (fun m : ℕ => m.factorization 3) hpair
  rw [Nat.factorization_mul (by omega) hs.ne', Nat.factorization_mul (Nat.succ_ne_zero q)
    (by omega), Finsupp.add_apply, Finsupp.add_apply, hlte, add_left_comm] at hv
  exact Nat.add_left_cancel hv


-- Uses phi_product from @para1lel #280761.
set_option maxHeartbeats 650000 in
private lemma count107 {t : ℕ} (ht : Squarefree t) :
    (sigma 1 (t^2)).factorization 3 = (t.primeFactors.filter (fun p => p%3=1)).card := by
  have hprod := phi_product t.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [Nat.prod_primeFactors_of_squarefree ht] at hprod
  rw [hprod, Nat.factorization_prod_apply (fun _ _ => by positivity)]
  calc
    _ = ∑ p ∈ t.primeFactors, if p % 3 = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with h
      · obtain ⟨k, hk⟩ : ∃ k, p = 3*k + 1 := ⟨p/3, by omega⟩
        have he : p^2+p+1 = 3 * (3 * (k^2+k) + 1) := by rw [hk]; ring
        rw [he, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.prime_three.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 3 * (k^2+k) + 1 by omega),
          add_zero]
      · apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (p^2), Nat.pow_mod]
        rcases (show p % 3 = 0 ∨ p % 3 = 2 by omega) with hp | hp <;> rw [hp] <;> decide
    _ = _ := by rw [Finset.sum_boole, Nat.cast_id]

set_option maxHeartbeats 650000 in
private lemma budget107 {q e h s : ℕ} (hq : q.Prime) (hq3 : ¬3 ∣ q) (he : e%4=1)
    (hh : 0<h) (hs : Squarefree s) (h3 : ¬3 ∣ s)
    (hp : sigma 1 (q^e)*sigma 1 (h^2)*sigma 1 (s^2)=2*(q^e*h^2)*s^2) :
    (q+1).factorization 3 + (e+1).factorization 3 + (sigma 1 (h^2)).factorization 3 +
      (s.primeFactors.filter (fun p => p%3=1)).card = 2*h.factorization 3 := by
  have hq0 := hq.pos
  have hs0 := hs.ne_zero
  have hq' := sigpos105 (show 0<q^e by positivity)
  have hh' := sigpos105 (show 0<h^2 by positivity)
  have hs' := sigpos105 (show 0<s^2 by positivity)
  have hv := congrArg (fun x : ℕ => x.factorization 3) hp
  rw [Nat.factorization_mul (by positivity) hs'.ne',Nat.factorization_mul hq'.ne' hh'.ne',
      Nat.factorization_mul (by positivity) (pow_ne_zero 2 hs0),
      Nat.factorization_mul two_ne_zero (by positivity),Nat.factorization_mul (pow_ne_zero e hq.ne_zero)
      (pow_ne_zero 2 hh.ne'),Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_pow] at hv
  simpa only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hq3,
    Nat.factorization_eq_zero_of_not_dvd h3,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),
    euler107 hq hq3 he,count107 hs,mul_zero,zero_add,add_zero] using hv

-- If the Euler prime is inert, its entire power divides S. The number
-- of simple primes 1 mod 3 is determined before reconstructing them.
def H1 : Prop := ∀ h : ℕ, 0<h → 3 ∣ h → Odd h → (∀ r ∈ h.primeFactors, r=3 ∨ r^2 ∣ h) →
  let S := sigma 1 (h^2)
  ∀ q e : ℕ, q.Prime → q%12=5 → e%4=1 → q^e ∣ S →
  let C := sigma 1 (q^e)*S
  let N := 2*(q^e*h^2)
  let j := C.primeFactors.card + N.factorization 3
  let s := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2))/Nat.gcd (C*sigma 1 (x^2)) N).primeFactors,p)^[j] 1
  Squarefree s → h.Coprime s → ¬3 ∣ s → ¬q ∣ h*s →
  (q+1).factorization 3 + (e+1).factorization 3 + S.factorization 3 +
    (s.primeFactors.filter (fun p => p%3=1)).card = 2*h.factorization 3 →
  C*sigma 1 (s^2) ≠ N*s^2

-- In the split case also retain u, the product of the simple primes
-- 1 mod 3. At fixed h,u we have just a bounded Euler-power search.
def H2 : Prop := ∀ h : ℕ, 0<h → 3 ∣ h → Odd h → (∀ r ∈ h.primeFactors, r=3 ∨ r^2 ∣ h) →
  ∀ u : ℕ, Squarefree u → h.Coprime u → (∀ r ∈ u.primeFactors, r%3=1) →
  let S := sigma 1 ((h*u)^2)
  let H := 2*(h*u)^2
  let B := 16*(Nat.log 2 H+1)
  ∀ q e : ℕ, q.Prime → q%12=1 → e%4=1 →
  (q+1).factorization 3 + (e+1).factorization 3 + (sigma 1 (h^2)).factorization 3 +
    u.primeFactors.card = 2*h.factorization 3 →
  q^e ≤ 5^4*(H*(S*H^B)^2)^2 → (e=1 → q ≤ S^2+S+1) →
  let C := sigma 1 (q^e)*S
  let N := 2*(q^e*(h*u)^2)
  let v := Nat.sqrt (C/Nat.gcd C N)
  Squarefree v → (h*u).Coprime v → ¬q ∣ h*u*v → (∀ r ∈ v.primeFactors, r%3=2) →
  C*sigma 1 (v^2) ≠ N*v^2

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_oeis_a392498_R1.H1 := by
  intro h1 h2 q e b t hq h4 he hb hqb h3 _ _ _ _ _ ht hsigma
  have hq0 := hq.pos
  have he1 : 1 ≤ e := by omega
  have hq3 : ¬3 ∣ q := fun hd => by have := hq.eq_one_or_self_of_dvd 3 hd;omega
  obtain ⟨h,s,hh,hs,h3s,hco,rfl,hcore⟩ := split_core hb.pos
  have hh3 := (Nat.prime_three.dvd_mul.mp h3).resolve_right h3s
  have ho := hb.of_dvd_nat (dvd_mul_right h s)
  let C := sigma 1 (q^e)*sigma 1 (h^2)
  let N := 2*(q^e*h^2)
  have hN : 0<N := by unfold N;positivity
  have hC : 0<C := mul_pos (sigpos105 (by positivity)) (sigpos105 (by positivity))
  rw [← sigma_one_apply_prime_pow hq,mul_pow,← mul_assoc] at ht
  rw [← sigma_one_apply,mul_pow,isMultiplicative_sigma.map_mul_of_coprime
    ((hco.pow_left 2).pow_right 2)] at hsigma
  have hp : C*sigma 1 (s^2) = N*s^2 := by
    unfold C N
    rw [mul_assoc,hsigma,← mul_assoc,mul_comm (sigma 1 (q^e)),mul_assoc,ht];ring
  have hv3 := budget107 hq hq3 he hh hs h3s hp
  by_cases hres : q%3=2
  · have hd : q^e ∣ sigma 1 (h^2) := ((inert107 hq hres hs).pow_left e).dvd_of_dvd_mul_right
      (hsigma.symm ▸ dvd_mul_right _ _)
    have h12 : q%12=5 := by omega
    have hr := recover_tail hs h3s hN hp (tail_budget hs h3s hC hN hp)
    have htest := h1 h hh hh3 ho hcore q e hq h12 he hd
    dsimp only at htest
    unfold C N at hr
    rw [hr] at htest
    exact htest hs hco h3s hqb hv3 hp
  have h12 : q%12=1 := by rw [Nat.dvd_iff_mod_eq_zero] at hq3;omega
  have h13 : 13≤q := by have := hq.two_le;omega
  obtain ⟨u,v,rfl,hu,hv,hu1,hv2,hcard⟩ := split107 hs h3s
  rw [← hcard] at hv3
  have hhu := hco.of_dvd_right (dvd_mul_right u v)
  have hcv := (hco.of_dvd_right (dvd_mul_left v u)).mul_left (Nat.coprime_of_squarefree_mul hs)
  let S := sigma 1 ((h*u)^2)
  let H := 2*(h*u)^2
  let A := sigma 1 (q^e)*S
  let D := 2*(q^e*(h*u)^2)
  have hu0 := hu.ne_zero
  have hS : 0<S := sigpos105 (by positivity)
  have hH : 0<H := by unfold H;positivity
  have hD : 0<D := by unfold D;positivity
  have hσ : S*sigma 1 (v^2) = q^e*t := by
    unfold S
    rw [← isMultiplicative_sigma.map_mul_of_coprime ((hcv.pow_left 2).pow_right 2),← mul_pow,
      mul_assoc, mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((hco.pow_left 2).pow_right 2)]
    exact hsigma
  rw [mul_pow,show 2*h^2*(u^2*v^2)=H*v^2 by unfold H;ring] at ht
  have hp' : A*sigma 1 (v^2) = D*v^2 := by
    unfold A D
    rw [mul_assoc,hσ,← mul_assoc,mul_comm (sigma 1 (q^e)),mul_assoc,ht];unfold H;ring
  obtain ⟨hrec,hout⟩ := quotient107 hD hv hv2 hp'
  have hin : v^2 ∣ A := by rw [hrec];exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hroot : Nat.sqrt (A/Nat.gcd A D)=v := by rw [← hrec,sq,Nat.sqrt_eq]
  have hsize : q^e ≤ H*v^2 := by
    have ht0 : 0<t := by
      by_contra! hz
      rw [show t=0 by omega,mul_zero] at ht
      exact (Nat.ne_of_gt (by have := hv.ne_zero; positivity : 0 < H*v^2)) ht.symm
    rw [← ht]
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ ht0)
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ (by positivity))
  rw [show D=q^e*H by unfold D H;ring] at hout
  have hbound := height106 hq h13 he1 hv hS hH hin hout hsize
  have hsharp (h1 : e=1) : q ≤ S^2+S+1 := by
    subst e
    exact one106 hq h13 hS hv hin (by rw [hσ,pow_one];exact dvd_mul_right _ _)
  have htest := h2 h hh hh3 ho hcore u hu hhu hu1 q e hq h12 he hv3 hbound hsharp
  change let z := Nat.sqrt (A / Nat.gcd A D); Squarefree z → (h*u).Coprime z → ¬ q ∣ h*u*z →
    (∀ r ∈ z.primeFactors, r%3=2) → A*sigma 1 (z^2) ≠ D*z^2 at htest
  rw [hroot] at htest
  exact htest hv hcv (by rwa [mul_assoc]) hv2 hp'

end OMA.R_oeis_a392498_R1_H1_R1

