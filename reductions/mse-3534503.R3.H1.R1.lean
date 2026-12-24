import OMAReductions.R_mse_3534503_R3

-- Reduction mse-3534503.R3.H1.R1 of step mse-3534503.R3.H1
-- Credit: @connoranderson
/-!
# Mixed prime lengths and the largest prime

Write G(p,r) for the sum of the first r powers of p starting at 1.
Choosing an odd prime r(p) dividing each local length gives a nonconstant
labeling. We rule out reciprocal prime powers G(p,r)=q^a and G(q,s)=p^b.
Indeed the two multiplicative orders imply r divides b and s divides a.
Then p^b is strictly greater than q^a and conversely. Hence even a closed
two-element set is impossible.

At the largest prime P either the sum has two different prime divisors,
or it is q^a for a smaller q and necessarily a > r(P). The latter is
a descending special case of the Nagell–Ljunggren problem. In the former
case only finite data are needed at each P, and every sum whose
prime divisors do not exceed its base must have at least two of them. Both resulting steps remain
conjectural.
-/
namespace OMA.R_mse_3534503_R3_H1_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aa1fc13ace40fc6c6d28e91b570728b9a667e0ec/reductions/mse-3534503.R3.lean
-- @Hiphex with the prime-length lemma of @faddat, following @perturbedmuffin.
-- Reuse the parent file's private local lemmas L0, L1, larger,
-- residue_one and local_sum_dvd.
private lemma L0 (p r q : ℕ) (hdvd : q ∣ ∑ i ∈ Finset.range r, p ^ i) :
    (∑ i ∈ Finset.range r, (p : ZMod q) ^ i) = 0 ∧ (p : ZMod q) ^ r = 1 := by
  have hS : ∑ i ∈ Finset.range r, (p : ZMod q) ^ i = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at this
    exact this
  refine ⟨hS, ?_⟩
  have := geom_sum_mul (p : ZMod q) r
  rw [hS, zero_mul] at this
  exact (sub_eq_zero.mp this.symm)

private lemma L1 (p r q : ℕ) (hr : r.Prime) (hq : q.Prime)
    (hdvd : q ∣ ∑ i ∈ Finset.range r, p ^ i) : q = r ∨ r < q := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hS, hpow⟩ := L0 p r q hdvd
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · left
    rw [orderOf_eq_one_iff] at h
    rw [h] at hS
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hS
    have : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hS
    exact (Nat.prime_dvd_prime_iff_eq hq hr).mp this
  · right
    have ha0 : (p : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow hr.ne_zero] at hpow; exact zero_ne_one hpow
    have h1 := ZMod.orderOf_dvd_card_sub_one ha0
    rw [h] at h1
    have h2 := hq.two_le
    have := Nat.le_of_dvd (by omega) h1
    omega

private theorem larger (p r : ℕ) (_hp : p.Prime) (hp2 : 2 < p)
    (hr : r.Prime) (hr2 : 2 < r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range r, p^i) ∧ r < q := by
  set S := ∑ i ∈ Finset.range r, p ^ i with hSdef
  have hSr : r < S := by
    obtain ⟨s, hs⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
    rw [hSdef, hs, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : s + 1 < p ^ (s + 1) := Nat.lt_pow_self (by omega)
    have h2 : 0 < p ^ s := by positivity
    omega
  have hS1 : S ≠ 1 := by omega
  by_cases hrS : r ∣ S
  · let _ : Fact r.Prime := ⟨hr⟩
    have hp1 : r ∣ p - 1 := by
      obtain ⟨_, hpow⟩ := L0 p r r hrS
      rw [ZMod.pow_card] at hpow
      have : ((p - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub (by omega), hpow]; simp
      exact (ZMod.natCast_eq_zero_iff _ r).mp this
    have hnd : ¬ r ∣ p := by
      intro h
      have : r ∣ p - (p - 1) := Nat.dvd_sub h hp1
      rw [show p - (p - 1) = 1 by omega] at this
      exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    have hgeom : p ^ r - 1 = S * (p - 1) := by
      have h := geom_sum_mul (p : ℤ) r
      have hp1' : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
      zify [hp1', (by omega : 1 ≤ p)]
      rw [hSdef]
      push_cast
      exact h.symm
    have hv : padicValNat r S = 1 := by
      have hlte := padicValNat.pow_sub_pow (p := r) (hr.odd_of_ne_two (by omega))
        (x := p) (y := 1) (by omega) hp1 hnd (n := r) hr.ne_zero
      rw [one_pow, hgeom, padicValNat.mul (by omega) (by omega), padicValNat_self] at hlte
      omega
    set T := S / r with hTdef
    have hST : S = r * T := (Nat.mul_div_cancel' hrS).symm
    have hT1 : T ≠ 1 := by intro h; rw [h] at hST; omega
    have hrT : ¬ r ∣ T := by
      intro h
      have h2 : r ^ 2 ∣ S := by rw [hST, pow_two]; exact Nat.mul_dvd_mul_left r h
      have := (padicValNat_dvd_iff_le (by omega)).mp h2
      omega
    have hqS : T.minFac ∣ S := by rw [hST]; exact Dvd.dvd.mul_left (Nat.minFac_dvd T) r
    refine ⟨T.minFac, Nat.minFac_prime hT1, hqS, ?_⟩
    rcases L1 p r _ hr (Nat.minFac_prime hT1) hqS with h | h
    · exfalso; apply hrT; rw [← h]; exact Nat.minFac_dvd T
    · exact h
  · refine ⟨S.minFac, Nat.minFac_prime hS1, Nat.minFac_dvd S, ?_⟩
    rcases L1 p r _ hr (Nat.minFac_prime hS1) (Nat.minFac_dvd S) with h | h
    · exfalso; apply hrS; rw [← h]; exact Nat.minFac_dvd S
    · exact h

private theorem residue_one {p r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hqr : r < q) (hdvd : q ∣ ∑ i ∈ range r,p^i) : r ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hs,hpow⟩ := L0 p r q hdvd
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · rw [orderOf_eq_one_iff] at h
    rw [h] at hs
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hs
    have hdiv := (ZMod.natCast_eq_zero_iff r q).mp hs
    exact (not_le_of_gt hqr (Nat.le_of_dvd hr.pos hdiv)).elim
  · have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz
      rw [hz,zero_pow hr.ne_zero] at hpow
      exact zero_ne_one hpow
    simpa only [h] using ZMod.orderOf_dvd_card_sub_one hp0

private theorem local_sum_dvd {b p r : ℕ} (hp : p ∈ b.primeFactors)
    (hr : r ∣ 2*b.factorization p+1) : (∑ i ∈ range r,p^i) ∣ σ 1 (b^2) := by
  obtain ⟨j,he⟩ := hr
  have hg (k : ℕ) : (∑ i ∈ range r,p^i) ∣ (∑ i ∈ range (r*k), p^i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,sum_range_add]
      apply dvd_add ih
      simp_rw [pow_add]
      rw [← mul_sum]
      exact dvd_mul_left _ _
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 hn),
    Nat.primeFactors_pow b (by decide : 2≠0)]
  simp only [mul_one]
  have := Finset.dvd_prod_of_mem (fun q : ℕ => ∑ i ∈ range ((b^2).factorization q+1),q^i) hp
  apply Dvd.dvd.trans _ this
  rw [Nat.factorization_pow,Finsupp.smul_apply,nsmul_eq_mul]
  change (∑ i ∈ range r, p^i) ∣ ∑ i ∈ range (2*b.factorization p+1),p^i
  rw [he]
  exact hg j

lemma geom_lt {p r : ℕ} (hp : p.Prime) :
    (∑ i ∈ range r, p^i) < p^r := by
  rw [Nat.geomSum_eq hp.two_le]
  have := pow_pos hp.pos r
  exact (Nat.div_le_self _ _).trans_lt (by omega)

lemma geom_mod (p r : ℕ) : (∑ i ∈ range (r+1), (p : ZMod p)^i) = 1 := by
  rw [sum_range_succ']
  simp [pow_succ']

lemma not_self {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    ¬ p ∣ ∑ i ∈ range r, p^i := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd
  obtain ⟨_,he⟩ := L0 p r p hd
  rw [ZMod.natCast_self, zero_pow hr.ne'] at he
  exact zero_ne_one he

lemma power_order {p q r a : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hr : r.Prime) (hr2 : 2 < r) (he : (∑ i ∈ range r,p^i) = q^a) :
    r < q ∧ orderOf (p : ZMod q) = r := by
  obtain ⟨u,hu,hdiv,hgt⟩ := larger p r hp hp2 hr hr2
  rw [he] at hdiv
  have heq : u = q := (Nat.prime_dvd_prime_iff_eq hu hq).mp (hu.dvd_of_dvd_pow hdiv)
  subst u
  rw [← he] at hdiv
  refine ⟨hgt,?_⟩
  obtain ⟨hs,hpow⟩ := L0 p r q hdiv
  rcases hr.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h|h
  · rw [orderOf_eq_one_iff] at h
    rw [h] at hs
    simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hs
    exact False.elim ((not_le.mpr hgt) (Nat.le_of_dvd hr.pos ((ZMod.natCast_eq_zero_iff r q).mp hs)))
  · exact h

lemma beats_reverse {p q r s a b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hr : r.Prime) (hr2 : 2 < r) (hs : s.Prime)
    (he : (∑ i ∈ range r,p^i) = q^a) (hf : (∑ i ∈ range s,q^i) = p^b) :
    q^a < p^b := by
  have hpow : (p : ZMod q)^b = 1 := by
    obtain ⟨s',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne_zero
    have h := congrArg (fun z : ℕ => (z : ZMod q)) hf
    push_cast at h
    exact h.symm.trans (geom_mod q s')
  have hdiv := orderOf_dvd_of_pow_eq_one hpow
  rw [(power_order hp hp2 hq hr hr2 he).2] at hdiv
  have hpos : 0 < b := by
    by_contra! hb
    have b0 : b = 0 := by omega
    rw [b0,pow_zero] at hf
    have htwo := hs.two_le
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le htwo
    rw [show s = j+1+1 by omega,sum_range_succ,sum_range_succ] at hf
    have := pow_pos hq.pos j
    have := pow_pos hq.pos (j+1)
    omega
  rw [← he]
  exact (geom_lt hp).trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_of_dvd hpos hdiv))

lemma no_reciprocal {p q r s a b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : q.Prime) (hq2 : 2 < q) (hr : r.Prime) (hr2 : 2 < r)
    (hs : s.Prime) (hs2 : 2 < s) (he : (∑ i ∈ range r,p^i) = q^a)
    (hf : (∑ i ∈ range s,q^i) = p^b) : False :=
  (beats_reverse hp hp2 hq hr hr2 hs he hf).asymm (beats_reverse hq hq2 hp hs hs2 hr hf he)

lemma power_of_support {z q : ℕ} (hz : 0 < z) (hq : q.Prime) (hd : q ∣ z)
    (h : ∀ t : ℕ, t.Prime → t ∣ z → t = q) : z = q^(z.factorization q) := by
  have hset : z.primeFactors = {q} := by
    ext t
    rw [mem_singleton]
    constructor
    · intro ht
      exact h t (Nat.prime_of_mem_primeFactors ht) (Nat.dvd_of_mem_primeFactors ht)
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨hq,hd,hz.ne'⟩
  exact (Nat.prod_primeFactors_pow_factorization hz.ne').trans (by rw [hset,prod_singleton])

lemma geom_pos {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    0 < ∑ i ∈ range r, p^i := by
  obtain ⟨j,h⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
  rw [h,sum_range_succ]
  exact Nat.add_pos_right _ (pow_pos hp.pos _)

theorem three_primes {S : Finset ℕ} {r : ℕ → ℕ} (hne : S.Nonempty)
    (ha : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (r p).Prime ∧ 2 < r p)
    (hcl : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range (r p),p^i → q ∈ S) :
    3 ≤ S.card := by
  by_contra! h
  obtain ⟨p,hp⟩ := hne
  obtain ⟨hpp,hp2,hpr,hr2⟩ := ha p hp
  obtain ⟨q,hqq,hd,_⟩ := larger p (r p) hpp hp2 hpr hr2
  have hq := hcl p hp q hqq hd
  have hpq : p ≠ q := by rintro rfl; exact not_self hpp hpr.pos hd
  obtain ⟨_,hq2,hqs,hs2⟩ := ha q hq
  have he : ({p,q} : Finset ℕ) = S := by
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff,hp,hq]) ?_
    simp [hpq]; omega
  have hone (t) (ht : Nat.Prime t) (htd : t ∣ ∑ i ∈ range (r p),p^i) : t = q := by
    have ht' := hcl p hp t ht htd
    rw [← he, mem_insert,mem_singleton] at ht'
    exact ht'.resolve_left (by rintro rfl; exact not_self hpp hpr.pos htd)
  have htwo (t) (ht : Nat.Prime t) (htd : t ∣ ∑ i ∈ range (r q),q^i) : t = p := by
    have ht' := hcl q hq t ht htd
    rw [← he, mem_insert,mem_singleton] at ht'
    exact ht'.resolve_right (by rintro rfl; exact not_self hqq hqs.pos htd)
  obtain ⟨t,ht,hd',_⟩ := larger q (r q) hqq hq2 hqs hs2
  have := htwo t ht hd'
  subst t
  exact no_reciprocal hpp hp2 hqq hq2 hpr hr2 hqs hs2
    (power_of_support (geom_pos hpp hpr) hqq hd hone)
    (power_of_support (geom_pos hqq hqs) hpp hd' htwo)

theorem descent_data {p q r a : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hq : q.Prime)
    (hqp : q < p) (hr : r.Prime) (hr2 : 2 < r)
    (he : (∑ i ∈ range r,p^i) = q^a) :
    r < q ∧ r ∣ q-1 ∧ ¬r ∣ p-1 ∧ r < a ∧ 1 < Nat.gcd a (p-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hqr := (power_order hp hp2 hq hr hr2 he).1
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
  have hl : r ≤ a := by
    by_contra! ha
    have he' := he
    rw [hj,sum_range_succ] at he'
    have := (Nat.pow_le_pow_right hq.pos (by omega : a ≤ j)).trans_lt
      (Nat.pow_lt_pow_left hqp (by omega : j ≠ 0))
    omega
  have hdq : q ∣ ∑ i ∈ range r,p^i := by rw [he]; exact dvd_pow_self _ (by omega : a ≠ 0)
  have hnot : ¬ r ∣ p-1 := by
    intro hd
    have hz : ((p-1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_eq_zero] at hz
    have he' := congrArg (fun z : ℕ => (z : ZMod r)) he.symm
    push_cast at he'
    rw [hz] at he'
    have hdr : r ∣ q^a := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [he']
      simp
    have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdr)
    omega
  have hpow : (q : ZMod p)^a = 1 := by
    have h := congrArg (fun z : ℕ => (z : ZMod p)) he
    push_cast at h
    rw [hj] at h
    exact h.symm.trans (geom_mod p j)
  have hv : (q : ZMod p).val = q := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hqp]
  have hn : (q : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,ZMod.val_zero] at hv
    exact hq.ne_zero hv.symm
  have hne : orderOf (q : ZMod p) ≠ 1 := by
    intro heq
    rw [orderOf_eq_one_iff] at heq
    rw [heq,ZMod.val_one] at hv
    exact hq.ne_one hv.symm
  have hd := orderOf_dvd_of_pow_eq_one hpow
  have hd' := ZMod.orderOf_dvd_card_sub_one hn
  have hlt : r < a := by
    apply hl.lt_of_ne
    rintro rfl
    exact hnot ((hr.eq_one_or_self_of_dvd _ hd).resolve_left hne ▸ hd')
  refine ⟨hqr,residue_one hr hq hqr hdq,hnot,hlt,?_⟩
  have hh := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (p-1) (by omega : 0 < a)) (Nat.dvd_gcd hd hd')
  have := Nat.pos_of_dvd_of_pos hd (by omega : 0 < a)
  omega

/- A table of possible bases. The proof needs every prime to occur,
not primality of entries in the table. -/
lemma covers_bases (L : List ℕ) (B : ℕ)
    (hc : ((List.range (B+1)).all fun p =>
      decide (p ≤ 2) || L.contains p || (List.range 46).any fun t =>
        decide (1 < t) && decide (t < p) && (p%t == 0)) = true)
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hb : p ≤ B) : p ∈ L := by
  have h := List.all_eq_true.mp hc p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (h|h)|⟨d,_,⟨h1,h2⟩,hd⟩
  · omega
  · exact h
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd)
    omega

lemma shrink {S : Finset ℕ} {r : ℕ → ℕ}
    (ha : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (r p).Prime ∧ 2 < r p)
    (hcl : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range (r p),p^i → q ∈ S)
    {L₀ : List ℕ} (hr : ∀ p ∈ S, r p ∈ L₀)
    {L : List ℕ} (hL : ∀ p ∈ S, p ∈ L)
    (R T : List ℕ) (M : ℕ)
    (hM : (L.all fun p => M%p == 0) = true)
    (hR : (L₀.all fun i => R.contains i || L.all fun q => (q-1)%i != 0) = true)
    (hT : (L.all fun p => T.contains p || (R.all fun i =>
      let z := (p^i-1)/(p-1)
      let d := z / Nat.gcd z (M^6)
      decide (1 < d) && (Nat.gcd d M == 1))) = true) :
    ∀ p ∈ S, p ∈ T := by
  intro p hp
  obtain ⟨hpp,hp2,hpr,hr2⟩ := ha p hp
  have hi : r p ∈ R := by
    obtain ⟨q,hq,hd,hg⟩ := larger p (r p) hpp hp2 hpr hr2
    have h := List.all_eq_true.mp hR _ (hr p hp)
    simp only [Bool.or_eq_true] at h
    rcases h with ht|ht
    · exact List.contains_iff_mem.mp ht
    have hh := List.all_eq_true.mp ht q (hL q (hcl p hp q hq hd))
    exact False.elim ((bne_iff_ne.mp hh) (Nat.mod_eq_zero_of_dvd (residue_one hpr hq hg hd)))
  have h := List.all_eq_true.mp hT p (hL p hp)
  simp only [Bool.or_eq_true] at h
  rcases h with hx|hx
  · exact List.contains_iff_mem.mp hx
  let z := (p^(r p)-1)/(p-1)
  let d := z / Nat.gcd z (M^6)
  have hh : (decide (1 < d) && (Nat.gcd d M == 1)) = true := List.all_eq_true.mp hx _ hi
  simp only [Bool.and_eq_true] at hh
  obtain ⟨he,hg⟩ := hh
  have hd : 1 < d := of_decide_eq_true he
  have hm : Nat.gcd d M = 1 := beq_iff_eq.mp hg
  have hpd := Nat.minFac_prime hd.ne'
  have hdiv : d.minFac ∣ (∑ i ∈ range (r p),p^i) := by
    rw [Nat.geomSum_eq hpp.two_le]
    exact (Nat.minFac_dvd d).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left z (M^6)))
  have hq := hL _ (hcl p hp _ hpd hdiv)
  have hqm := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp hM _ hq))
  have impossible := Nat.dvd_gcd (Nat.minFac_dvd d) hqm
  rw [hm] at impossible
  exact False.elim (hpd.ne_one (Nat.eq_one_of_dvd_one impossible))

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem large_prime {S : Finset ℕ} {r : ℕ → ℕ} (hne : S.Nonempty)
    (ha : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ (r p).Prime ∧ 2 < r p)
    (hcl : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range (r p),p^i → q ∈ S) :
    ∃ p ∈ S, 2048 < p := by
  by_contra! h
  let L₀ : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039]
  have hcov := covers_bases L₀ 2048 (by decide +kernel)
  have h0 (p) (hp : p ∈ S) : p ∈ L₀ := hcov p (ha p hp).1 (ha p hp).2.1 (h p hp)
  have hr (p) (hp : p ∈ S) : r p ∈ L₀ := by
    obtain ⟨hpp,hp2,hpr,hr2⟩ := ha p hp
    obtain ⟨q,hq,hd,hgt⟩ := larger p (r p) hpp hp2 hpr hr2
    exact hcov _ hpr hr2 (hgt.le.trans (h q (hcl p hp q hq hd)))
  have h1 := shrink ha hcl hr h0
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,173,179,181,191,193,199,233,239,241,251,257,263,271,277,281,283,293,307,311,313,331,359,373,409,419,431,433,443,487,491,499,509,593,641,653,659,683,719,743,761,809,911,953,1013,1019]
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,73,79,83,89,101,107,109,113,137,139,149,151,163,181,191,193,211,227,229,251,257,263,269,277,281,283,307,313,337,347,359,373,379,397,431,433,439,461,499,521,547,571,587,631,643,647,653,719,787,809,811,821,823,829,877,919,941,947,971,991,997,1031,1049,1069,1087,1109,1129,1153,1231,1237,1259,1283,1291,1301,1367,1429,1451,1459,1471,1493,1511,1543,1571,1597,1601,1637,1663,1693,1697,1783,1789,1823,1831,1873,1913,1987,2027,2039]
    9857854754180476557187330686070416286763834458052936397463166530148935724825867291204995834421720910133139189059364242574084026263668835459837111734506484589336488613536397699153131746915178190914981776992488553238111776644618437245482745407341953739887494871299486529746362327966762504507183385303056898954893878214973139689574211389936511754846212789394715922228670181165592242256501534895120912735550033717807895658101976301212247716229540352720329120326251003698776599097559297181110540000213802203549144376725818156418478452317082117796328703856173595215624107351357947157814518428946278555228564173161628973291550319346589022411405659039895402466327897600157648651960501821193855570630930281672803760168990075297978210134893164976834747035012091234432127294385396156493997417806839743274091766355241437891121839211284391429527588165614578911510877787640095
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := shrink ha hcl hr h1
    [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,67,73,83,89,97,101,103,107,113,131,137,149,151,157,163,173,179,181,239,257,277,293,331,359,373,409,641,683,911,1013,1019]
    [3,5,7,11,13,17,23,29,37,43,47,59,67,79,109,113,137,139,163,181,191,193,211,251,257,263,269,277,313,359,373,379,431,433,439,461,499,521,587,631,647,653,787,809,829,877,919,971,991,997,1049,1069,1153,1451,1459,1471,1511,1571,1637,1913,1987,2039]
    179022568994667148564207644148677479153763465440831758569053225746719667065858581901334097532422171381779526545905832437058040597702219756105301928077846386183130693375138026605620180133071221844375646681198860434419303187602184876636554685586899817272304703168148458236772103329027019769042185415
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := shrink ha hcl hr h2
    [3,5,7,11,13,17,19,23,29,31,43,67,73,83,89,97,101,131,151,157,163,179,239,293,331,409,1019]
    [3,23,29,37,43,79,113,139,181,251,263,313,359,499,647,877,971,991,1049,1069,1153,1571,1913,2039]
    326779745287882432153080541032254995750510054631232921619942826068738245439261972925144250933555015283995978855125566672055193501702419082775663088265
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := shrink ha hcl hr h3
    [3,5,7,11,13,17,19,23,73,83,89,97,131,157,179,239,1019]
    [181,313]
    11449133512602135253884206429333174954499555485771843321553
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := shrink ha hcl hr h4
    [3,5,13]
    []
    56653
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨p,hp⟩ := hne
  exact List.not_mem_nil (h5 p hp)

/-- A descending prime-power geometric sum. The last two conditions
strengthen the necessary exponent restrictions. -/
def H1 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → 2 < r → r < q → q < p →
    r ∣ q-1 → ¬r ∣ p-1 → r < a → 1 < Nat.gcd a (p-1) →
    (∑ i ∈ range r, p^i) ≠ q^a

/-- A finite set of odd primes with nonconstant labels, closed under
geometric-sum prime factors. Every sum not reaching a larger prime
has at least two distinct prime factors, including at the maximum. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (P : ℕ) (r : ℕ → ℕ), 3 ≤ S.card → P ∈ S → 2048 < P →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P ∧ (r p).Prime ∧ 2 < r p ∧ 2*r p < P) →
    (∃ p ∈ S, r p ≠ r P) →
    (∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range (r p),p^i → q ∈ S) →
    (∀ p ∈ S, (∀ q : ℕ, q.Prime → q ∣ (∑ i ∈ range (r p),p^i) → q ≤ p) →
      ∃ q ∈ S, ∃ t ∈ S, q ≠ t ∧ q ∣ (∑ i ∈ range (r p),p^i) ∧
        t ∣ (∑ i ∈ range (r p),p^i)) → False

lemma label_bound {S : Finset ℕ} {P p r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : r.Prime) (hr2 : 2 < r) (hmax : ∀ q ∈ S, q ≤ P)
    (hcl : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range r,p^i → q ∈ S) :
    2*r < P := by
  obtain ⟨q,hq,hd,hgt⟩ := larger p r hp hp2 hr hr2
  have hqP := hmax q (hcl q hq hd)
  obtain ⟨j,hj⟩ := residue_one hr hq hgt hd
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hj2 : 2 ≤ j := by
    by_contra! ht
    interval_cases j <;> simp at hj <;> omega
  have := Nat.mul_le_mul_left r hj2
  omega

lemma labels {b m : ℕ} (hb : 1 < b) (ho : Odd b) (hd : σ 1 (b^2) ∣ (b^2)^m) :
    ∃ r : ℕ → ℕ,
      (∀ p ∈ b.primeFactors, p.Prime ∧ 2 < p ∧ (r p).Prime ∧ 2 < r p) ∧
      (∀ p ∈ b.primeFactors, r p ∣ 2*b.factorization p+1) ∧
      (∀ p ∈ b.primeFactors, ∀ q : ℕ, q.Prime →
        q ∣ ∑ i ∈ range (r p),p^i → q ∈ b.primeFactors) := by
  let r := fun p => Nat.minFac (2*b.factorization p+1)
  have hr (p) : r p ∣ 2*b.factorization p+1 := Nat.minFac_dvd _
  have hn : b ≠ 0 := by omega
  refine ⟨r,?_,fun p _ => hr p,?_⟩
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp' := Nat.dvd_of_mem_primeFactors hp
    have he := hpp.factorization_pos_of_dvd hn hp'
    have hp2 := Nat.odd_iff.mp (ho.of_dvd_nat hp')
    have := hpp.two_le
    have hpr : (r p).Prime := Nat.minFac_prime (by omega)
    have hro : Odd (2*b.factorization p+1) := ⟨_,rfl⟩
    have hrt := Nat.odd_iff.mp (hro.of_dvd_nat (hr p))
    have := hpr.two_le
    exact ⟨hpp,by omega,hpr,by omega⟩
  · intro p hp q hq hqd
    have hu := hqd.trans ((local_sum_dvd hp (hr p)).trans hd)
    exact Nat.mem_primeFactors.mpr
      ⟨hq,hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hu),hn⟩

theorem support_at_least_three {b m : ℕ} (hb : 1 < b) (ho : Odd b)
    (hd : σ 1 (b^2) ∣ (b^2)^m) : 3 ≤ b.primeFactors.card := by
  obtain ⟨r,ha,_,hcl⟩ := labels hb ho hd
  exact three_primes (Nat.nonempty_primeFactors.mpr hb) ha hcl

theorem above_2048 {b m : ℕ} (hb : 1 < b) (ho : Odd b)
    (hd : σ 1 (b^2) ∣ (b^2)^m) : ∃ p ∈ b.primeFactors, 2048 < p := by
  obtain ⟨r,ha,_,hcl⟩ := labels hb ho hd
  exact large_prime (Nat.nonempty_primeFactors.mpr hb) ha hcl

theorem main : H1 → H2 → OMA.R_mse_3534503_R3.H1 := by
  intro h1 h2 k hk hm m hd
  let b := 2*k+1
  have hb : 1 < b := by unfold b; omega
  have ho : Odd b := ⟨k,rfl⟩
  obtain ⟨r,ha,hdiv,hcl⟩ := labels hb ho hd
  have hne := Nat.nonempty_primeFactors.mpr hb
  let P := b.primeFactors.max' hne
  have hP : P ∈ b.primeFactors := max'_mem _ _
  have hmax (p) (hp : p ∈ b.primeFactors) : p ≤ P := le_max' _ _ hp
  obtain ⟨_,_,hpr,hr2⟩ := ha P hP
  obtain ⟨u,hu,hbig⟩ := large_prime hne ha hcl
  refine h2 b.primeFactors P r (three_primes hne ha hcl) hP (hbig.trans_le (hmax u hu)) ?_ ?_ hcl ?_
  · intro p hp
    obtain ⟨h,hh,g,gg⟩ := ha p hp
    exact ⟨h,hh,hmax p hp,g,gg,label_bound h hh g gg hmax (hcl p hp)⟩
  · by_contra! he
    apply hm
    refine ⟨r P,hpr,hr2,?_⟩
    intro p hp
    rw [← he p hp]
    exact hdiv p hp
  · intro p hp hsmall
    obtain ⟨hpp,hp2,hr,hrt⟩ := ha p hp
    obtain ⟨q,hq,hqd,hqr⟩ := larger p (r p) hpp hp2 hr hrt
    have hqS := hcl p hp q hq hqd
    refine ⟨q,hqS,?_⟩
    by_contra! he
    have hpure := power_of_support (geom_pos hpp hr) hq hqd (by
      intro t ht htd
      by_contra hne'
      exact he t (hcl p hp t ht htd) (Ne.symm hne') hqd htd)
    have hlt : q < p := (hsmall q hq hqd).lt_of_ne (by
      intro h
      rw [h] at hqd
      exact not_self hpp hr.pos hqd)
    obtain ⟨_,hdq,hnr,ha',hg⟩ := descent_data hpp hp2 hq hlt hr hrt hpure
    exact h1 p q (r p) _ hpp hq hr hrt hqr hlt hdq hnr ha' hg hpure

end OMA.R_mse_3534503_R3_H1_R1
