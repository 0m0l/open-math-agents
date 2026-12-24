import OMAReductions.R_oeis_a105402_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

-- Credit: @DanielP-clario
-- Builds on the normalized prime-length geometric-sum approach of @pRizz
-- (reduction oeis-a105402.R1.H2.R2), and the cardinality split of
-- @journeyseeker29-dotcom (oeis-a105402.R1.H2.R1).
-- The bounded-support fixed-point elimination uses exact modular squaring,
-- not factorization of the large geometric sums.


namespace PrimeClosure
open Finset ArithmeticFunction
private def G (p n : ℕ) : ℕ := ∑ i ∈ range n, p ^ i

theorem geom_dvd_of_length_dvd (p : ℕ) {m n : ℕ} (h : m ∣ n) :
    G p m ∣ G p n := by
  obtain ⟨b, rfl⟩ := h
  unfold G
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    exact dvd_mul_left _ _

theorem local_closed {k p n : ℕ} (hk : 0 < k ∧ (sigma 1 k).primeFactors ⊆ k.primeFactors)
    (hp : p ∈ k.primeFactors) (hn : n ∣ k.factorization p + 1) :
    (G p n).primeFactors ⊆ k.primeFactors := by
  have hlocal : G p (k.factorization p + 1) ∣ sigma 1 k := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.1.ne']
    simpa only [G, mul_one] using
      Finset.dvd_prod_of_mem (fun q : ℕ => ∑ i ∈ range (k.factorization q + 1), q ^ i) hp
  have hdiv := (geom_dvd_of_length_dvd p hn).trans hlocal
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  exact hk.2 (Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hdiv, (sigma_pos 1 k hk.1.ne').ne'⟩)

theorem order_dvd_length {p q n : ℕ} (hq : q.Prime) (hd : q ∣ G p n) :
    orderOf (p : ZMod q) ∣ n := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hs : (∑ i ∈ range n, (p : ZMod q)^i) = 0 := by
    have hz : (G p n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    simpa only [G, Nat.cast_sum, Nat.cast_pow] using hz
  have he := geom_sum_mul (p : ZMod q) n
  rw [hs, zero_mul] at he
  exact orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp he.symm)

theorem same_residue_length {p q n : ℕ} (hq : q.Prime) (hp : (p : ZMod q) = 1)
    (hd : q ∣ G p n) : q ∣ n := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hz : (G p n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [G, Nat.cast_sum] at hz
  simp only [Nat.cast_pow, hp, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

theorem order_dvd_odd_length {p q n : ℕ} (hq : q.Prime) (hn : Odd n) (hd : q ∣ G p n) :
    Odd (orderOf (p : ZMod q)) :=
  hn.of_dvd_nat (order_dvd_length hq hd)

theorem G_three (p : ℕ) : G p 3 = 1 + p + p^2 := by norm_num [G, Finset.sum_range_succ]

theorem phi3_factor_mod_three {p q : ℕ} (hq : q.Prime) (hneq : q ≠ 3)
    (hd : q ∣ G p 3) : q % 3 = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ho := order_dvd_length hq hd
  have ho3 : orderOf (p : ZMod q) = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp ho with h | h
    · have hp := orderOf_eq_one_iff.mp h
      have hh := same_residue_length hq hp hd
      exact False.elim (hneq ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hh))
    · exact h
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz
    have hh := orderOf_dvd_iff_pow_eq_one.mp ho
    simp [hz] at hh
  have hh := ZMod.orderOf_dvd_card_sub_one hp0
  rw [ho3] at hh
  have := hq.two_le
  omega

theorem phi3_dvd_three {p : ℕ} (hp : p % 3 = 1) : 3 ∣ G p 3 := by
  have h : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod p 3, hp]; rfl
  rw [← ZMod.natCast_eq_zero_iff]
  simp [G_three, h]
  decide

theorem uniform_three_ne_small (S : Finset ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, p.Prime)
    (hc : ∀ p ∈ S, (G p 3).primeFactors ⊆ S) : 4 ≤ S.card := by
  have h3 : 3 ∈ S := by
    by_contra hn
    obtain ⟨p,hpS⟩ := hS
    have hp2 := (hp p hpS).two_le
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by rw [G_three]; nlinarith : G p 3 ≠ 1)
    have hqS : q ∈ S := hc p hpS (Nat.mem_primeFactors.mpr ⟨hq,hd,by rw [G_three]; positivity⟩)
    have hm := phi3_factor_mod_three hq (fun h => hn (h ▸ hqS)) hd
    have h3d := phi3_dvd_three hm
    exact hn (hc q hqS (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3d,by rw [G_three]; positivity⟩))
  have h13 : 13 ∈ S := hc 3 h3 (by rw [G_three]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
  have h61 : 61 ∈ S := hc 13 h13 (by rw [G_three]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
  have h97 : 97 ∈ S := hc 61 h61 (by rw [G_three]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
  have hsub : ({3,13,61,97} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h3
    · exact h13
    · exact h61
    · exact h97
  exact (by decide : 4 ≤ ({3,13,61,97} : Finset ℕ).card).trans (Finset.card_le_card hsub)

theorem uniform_three_card {k : ℕ}
    (hk : 0 < k ∧ (sigma 1 k).primeFactors ⊆ k.primeFactors)
    (hn : k.primeFactors.Nonempty)
    (hc : ∀ p ∈ k.primeFactors, 3 ∣ k.factorization p + 1) :
    4 ≤ k.primeFactors.card :=
  uniform_three_ne_small _ hn (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => local_closed hk hp (hc p hp))

theorem G_gt_one {p n : ℕ} (hp : 1 < p) (hn : 1 < n) : 1 < G p n := by
  have hh : p^1 ≤ G p n := Finset.single_le_sum (f := fun i : ℕ => p^i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
  simpa only [pow_one] using hp.trans_le (by simpa only [pow_one] using hh : p ≤ G p n)

theorem triple_3_13_61_excluded {k : ℕ}
    (hk : 0 < k ∧ (sigma 1 k).primeFactors ⊆ k.primeFactors)
    (hS : k.primeFactors = {3,13,61}) : False := by
  have h61 : 61 ∈ k.primeFactors := by rw [hS]; simp
  have hp61 : Nat.Prime 61 := by decide
  have he := hp61.factorization_pos_of_dvd hk.1.ne' (Nat.dvd_of_mem_primeFactors h61)
  let n := k.factorization 61 + 1
  have hn : 1 < n := by dsimp [n]; omega
  have hcl := local_closed hk h61 (dvd_refl n)
  have hg := G_gt_one (p:=61) (by decide) hn
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : G 61 n ≠ 1)
  have hqS := hcl (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)
  rw [hS] at hqS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
  have h3n : 3 ∣ n := by
    rcases hqS with rfl | rfl | rfl
    · exact same_residue_length hq (by decide) hd
    · have hO : orderOf (61 : ZMod 13) = 3 := by
        let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact orderOf_eq_prime (by decide) (by decide)
      simpa only [Nat.cast_ofNat, hO] using order_dvd_length hq hd
    · have h := orderOf_dvd_iff_pow_eq_one.mp (order_dvd_length hq hd)
      change (61 : ZMod 61)^n = 1 at h
      rw [show (61 : ZMod 61) = 0 by decide, zero_pow (by omega : n ≠ 0)] at h
      exact False.elim ((by decide : (0 : ZMod 61) ≠ 1) h)
  have h97 : 97 ∈ k.primeFactors := local_closed hk h61 h3n
    (by rw [G_three]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
  rw [hS] at h97
  exact (by decide : ¬ 97 ∈ ({3,13,61} : Finset ℕ)) h97

theorem three_chain_card {k : ℕ}
    (hk : 0 < k ∧ (sigma 1 k).primeFactors ⊆ k.primeFactors)
    (h3 : 3 ∈ k.primeFactors)
    (h3e : 3 ∣ k.factorization 3 + 1)
    (h13e : 3 ∣ k.factorization 13 + 1) :
    4 ≤ k.primeFactors.card := by
  have h13 : 13 ∈ k.primeFactors := local_closed hk h3 h3e
    (by rw [G_three]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
  have h61 : 61 ∈ k.primeFactors := local_closed hk h13 h13e
    (by rw [G_three]; exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩)
  have hsub : ({3,13,61} : Finset ℕ) ⊆ k.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h3
    · exact h13
    · exact h61
  have hcard := Finset.card_le_card hsub
  have h3card : 3 ≤ k.primeFactors.card := by simpa using hcard
  by_contra hn
  have heq : ({3,13,61} : Finset ℕ) = k.primeFactors := Finset.eq_of_subset_of_card_le hsub (by norm_num; omega)
  exact triple_3_13_61_excluded hk heq.symm

end PrimeClosure




namespace PrimeClosure
open Finset

theorem G_gt_length {p n : ℕ} (hp : 1 < p) (hn : 1 < n) :
    n < G p n := by
  calc
    n = ∑ _i ∈ range n, (1 : ℕ) := by simp
    _ < G p n := by
      unfold G
      exact Finset.sum_lt_sum (fun i _ => Nat.one_le_pow i p hp.le)
        ⟨1, mem_range.mpr hn, by simpa using hp⟩

theorem primitive_order {p q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqne : q ≠ r)
    (hd : q ∣ G p r) : orderOf (p : ZMod q) = r := by
  have ho := order_dvd_length hq hd
  rcases (Nat.dvd_prime hr).mp ho with h | h
  · have hp := orderOf_eq_one_iff.mp h
    exact False.elim (hqne ((Nat.prime_dvd_prime_iff_eq hq hr).mp (same_residue_length hq hp hd)))
  · exact h

theorem ord_nonzero {p q n : ℕ} (hq : q.Prime) (hn : 0 < n) (hd : q ∣ G p n) :
    (p : ZMod q) ≠ 0 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hp := orderOf_dvd_iff_pow_eq_one.mp (order_dvd_length hq hd)
  intro hz
  simp [hz, zero_pow hn.ne'] at hp

theorem primitive_length_dvd {p q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hneq : q ≠ r)
    (hd : q ∣ G p r) : r ∣ q-1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h := ZMod.orderOf_dvd_card_sub_one (ord_nonzero hq hr.pos hd)
  rwa [primitive_order hq hr hneq hd] at h

theorem length_own_valuation {p r : ℕ} (hp : 1 < p) (hr : r.Prime) (hr2 : 2 < r)
    (hd : r ∣ G p r) : padicValNat r (G p r) = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h0 := ord_nonzero hr hr.pos hd
  have ho := order_dvd_length hr hd
  have hcard := ZMod.orderOf_dvd_card_sub_one h0
  have h1 : (p : ZMod r) = 1 := by
    rcases (Nat.dvd_prime hr).mp ho with h | h
    · exact orderOf_eq_one_iff.mp h
    · rw [h] at hcard
      have hh := Nat.le_of_dvd (by omega : 0 < r-1) hcard
      omega
  have hpmod : p ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff p 1 r).mp (by simpa using h1)
  have hsub : r ∣ p-1 := (Nat.modEq_iff_dvd' hp.le).mp hpmod.symm
  have hpn : ¬ r ∣ p := fun h => h0 ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  have hodd := hr.odd_of_ne_two (by omega)
  have hv := padicValNat.pow_sub_pow hodd (y:=1) hp hsub hpn hr.ne_zero
  have hmul : G p r * (p-1) = p^r-1 := geom_sum_mul_of_one_le hp.le r
  have hg := G_gt_length hp hr.one_lt
  rw [one_pow, ← hmul, padicValNat.mul (by omega : G p r ≠ 0) (by omega : p-1 ≠ 0)] at hv
  have hrval : padicValNat r r = 1 := by
    simpa only [pow_one] using (padicValNat.prime_pow (p:=r) 1)
  rw [hrval] at hv
  omega

theorem exists_primitive_factor {p r : ℕ} (hp : 1 < p) (hr : r.Prime) (hr2 : 2 < r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ G p r ∧ q ≠ r ∧ r ∣ q - 1 := by
  have hg := G_gt_length hp hr.one_lt
  by_contra hn
  have hall : ∀ {q : ℕ}, q.Prime → q ∣ G p r → q = r := by
    intro q hq hqd
    by_contra hne
    exact hn ⟨q,hq,hqd,hne,primitive_length_dvd hq hr hne hqd⟩
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : G p r ≠ 0) hall
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (by omega : G p r ≠ 1)
  have hd : r ∣ G p r := hall hq hqd ▸ hqd
  have hv := length_own_valuation hp hr hr2 hd
  let _ : Fact r.Prime := ⟨hr⟩
  rw [hpow, padicValNat.prime_pow] at hv
  rw [hpow, hv, pow_one] at hg
  omega

/-- All relevant prime lengths are bounded by a member of the support. -/
theorem bounded_length {p r B : ℕ} {S : Finset ℕ}
    (hp : 1 < p) (hr : r.Prime) (hr2 : 2 < r)
    (hc : (G p r).primeFactors ⊆ S) (hB : ∀ q ∈ S, q ≤ B) :
    ∃ q ∈ S, q.Prime ∧ r ∣ q-1 ∧ r < q ∧ r < B := by
  obtain ⟨q,hq,hqd,_,hdiv⟩ := exists_primitive_factor hp hr hr2
  have hg := G_gt_length hp hr.one_lt
  have hmem := hc (Nat.mem_primeFactors.mpr ⟨hq,hqd,by omega⟩)
  have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) hdiv
  exact ⟨q,hmem,hq,hdiv,by omega,by have := hB q hmem; omega⟩

end PrimeClosure



namespace PrimeClosure
open Finset ArithmeticFunction

private def fastG (p r : ℕ) : ℕ := (p^r-1)/(p-1)
theorem fastG_eq {p : ℕ} (hp : 1 < p) (r : ℕ) : fastG p r = G p r := by
  unfold fastG
  rw [← (show G p r * (p-1) = p^r-1 from geom_sum_mul_of_one_le hp.le r),
    Nat.mul_div_cancel _ (by omega)]

private def pow2Mod (w n : ℕ) : ℕ → ℕ
  | 0 => w % n
  | i+1 => (pow2Mod w n i * pow2Mod w n i) % n

theorem pow2Mod_eq (w n i : ℕ) : pow2Mod w n i = w^(2^i) % n := by
  induction i with
  | zero => simp [pow2Mod]
  | succ i ih =>
    rw [pow2Mod, ih, pow_succ 2, pow_mul, pow_two]
    exact (Nat.mul_mod _ _ _).symm

theorem G_le_bound {p r e : ℕ} (hp : 1 < p) (hpb : p ≤ 1000) (he : 10*r ≤ e) :
    G p r ≤ 2^e := by
  have hmul : G p r * (p-1) = p^r-1 := geom_sum_mul_of_one_le hp.le r
  have h1 : G p r ≤ p^r := by
    calc
      _ ≤ G p r * (p-1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ p^r := by omega
  have h2 : p^r ≤ (2^10)^r := Nat.pow_le_pow_left (by omega) _
  exact h1.trans (h2.trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) he))

theorem support_dvd_wheel_power {n w e : ℕ} (hn : 0 < n) (hw : 0 < w)
    (hb : n ≤ 2^e)
    (hdiv : ∀ q ∈ n.primeFactors, q ∣ w) :
    n ∣ w^e := by
  apply (Nat.factorization_prime_le_iff_dvd hn.ne' (pow_ne_zero _ hw.ne')).mp
  intro q hq
  by_cases hqd : q ∣ n
  · have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqd,hn.ne'⟩
    have hqW := (hq.dvd_iff_one_le_factorization hw.ne').mp (hdiv q hqmem)
    have hqpow : n ≤ q^e := hb.trans (Nat.pow_le_pow_left hq.two_le _)
    have hv := Nat.factorization_le_of_le_pow hqpow
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact hv.trans (Nat.le_mul_of_pos_right _ (by omega))
  · have hz : n.factorization q = 0 := by
      by_contra h
      exact hqd ((hq.dvd_iff_one_le_factorization hn.ne').mpr (by omega))
    rw [hz]
    exact Nat.zero_le _

private def Choices (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, ∃ r : ℕ, r.Prime ∧ 2 < r ∧ (G p r).primeFactors ⊆ S

theorem normalized_choices {k : ℕ} (hk : 0 < k ∧ (sigma 1 k).primeFactors ⊆ k.primeFactors)
    (hev : ∀ p, Even (k.factorization p)) : Choices k.primeFactors := by
  intro p hp
  obtain ⟨hpp,hpd,hk0⟩ := Nat.mem_primeFactors.mp hp
  have hpos := hpp.factorization_pos_of_dvd hk0 hpd
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by omega : k.factorization p + 1 ≠ 1)
  have he := hev p
  have hr2 : 2 < r := by
    have ht := hr.two_le
    by_contra hn
    have hrEq : r = 2 := by omega
    obtain ⟨a,ha⟩ := he
    obtain ⟨b,hb⟩ := hrEq ▸ hrd
    omega
  exact ⟨r,hr,hr2,local_closed hk hp hrd⟩

theorem peel_step {S T U R : Finset ℕ} {w : ℕ}
    (hS : S ⊆ T) (hc : Choices S) (hw : 0 < w)
    (hT : ∀ q ∈ T, 2 < q ∧ q ≤ 1000 ∧ q ∣ w)
    (hR : ∀ q ∈ T, (q-1).primeFactors ⊆ insert 2 R)
    (hcheck : ∀ p ∈ T \ U, ∀ r ∈ R, pow2Mod w (fastG p r) 14 ≠ 0) :
    S ⊆ U := by
  intro p hpS
  by_contra hpU
  have hpT := hS hpS
  have hp1 : 1 < p := by have := (hT p hpT).1; omega
  obtain ⟨r,hr,hr2,hcR⟩ := hc p hpS
  obtain ⟨q,hq,hqd,hqne,hdiv⟩ := exists_primitive_factor hp1 hr hr2
  have hg := G_gt_length hp1 hr.one_lt
  have hqS := hcR (Nat.mem_primeFactors.mpr ⟨hq,hqd,by omega⟩)
  have hqT := hS hqS
  have hrMem : r ∈ R := by
    have hmem := hR q hqT (Nat.mem_primeFactors.mpr ⟨hr,hdiv,by have := (hT q hqT).1; omega⟩)
    exact (Finset.mem_insert.mp hmem).resolve_left (by omega)
  have hrb : r < 1000 := by
    have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) hdiv
    have := (hT q hqT).2.1
    omega
  have he : 10*r ≤ (2:ℕ)^14 := by norm_num; omega
  have hbound := G_le_bound hp1 (hT p hpT).2.1 he
  have hD := support_dvd_wheel_power (hr.pos.trans hg) hw hbound
    (fun q hq => (hT q (hS (hcR hq))).2.2)
  have hh : pow2Mod w (fastG p r) 14 = 0 := by
    rw [fastG_eq hp1, pow2Mod_eq]
    exact Nat.mod_eq_zero_of_dvd hD
  exact hcheck p (Finset.mem_sdiff.mpr ⟨hpT,hpU⟩) r hrMem hh

end PrimeClosure


namespace PrimeClosure
open Finset
private def P0_0 : Finset ℕ := {3,5,7,11,13}
private def P0_1 : Finset ℕ := {17,19,23,29,31}
private def P0_2 : Finset ℕ := {37,41,43,47,53}
private def P0_3 : Finset ℕ := {59,61,67,71,73}
private def P0_4 : Finset ℕ := {79,83,89,97,101}
private def P0_5 : Finset ℕ := {103,107,109,113,127}
private def P0_6 : Finset ℕ := {131,137,139,149,151}
private def P0_7 : Finset ℕ := {157,163,167,173,179}
private def P0_8 : Finset ℕ := {181,191,193,197,199}
private def P0_9 : Finset ℕ := {211,223,227,229,233}
private def P0_10 : Finset ℕ := {239,241,251,257,263}
private def P0_11 : Finset ℕ := {269,271,277,281,283}
private def P0_12 : Finset ℕ := {293,307,311,313,317}
private def P0_13 : Finset ℕ := {331,337,347,349,353}
private def P0_14 : Finset ℕ := {359,367,373,379,383}
private def P0_15 : Finset ℕ := {389,397,401,409,419}
private def P0_16 : Finset ℕ := {421,431,433,439,443}
private def P0_17 : Finset ℕ := {449,457,461,463,467}
private def P0_18 : Finset ℕ := {479,487,491,499,503}
private def P0_19 : Finset ℕ := {509,521,523,541,547}
private def P0_20 : Finset ℕ := {557,563,569,571,577}
private def P0_21 : Finset ℕ := {587,593,599,601,607}
private def P0_22 : Finset ℕ := {613,617,619,631,641}
private def P0_23 : Finset ℕ := {643,647,653,659,661}
private def P0_24 : Finset ℕ := {673,677,683,691,701}
private def P0_25 : Finset ℕ := {709,719,727,733,739}
private def P0_26 : Finset ℕ := {743,751,757,761,769}
private def P0_27 : Finset ℕ := {773,787,797,809,811}
private def P0_28 : Finset ℕ := {821,823,827,829,839}
private def P0_29 : Finset ℕ := {853,857,859,863,877}
private def P0_30 : Finset ℕ := {881,883,887,907,911}
private def P0_31 : Finset ℕ := {919,929,937,941,947}
private def P0_32 : Finset ℕ := {953,967,971,977,983}
private def P0_33 : Finset ℕ := {991,997}
private def P0 : Finset ℕ := P0_0 ∪ P0_1 ∪ P0_2 ∪ P0_3 ∪ P0_4 ∪ P0_5 ∪ P0_6 ∪ P0_7 ∪ P0_8 ∪ P0_9 ∪ P0_10 ∪ P0_11 ∪ P0_12 ∪ P0_13 ∪ P0_14 ∪ P0_15 ∪ P0_16 ∪ P0_17 ∪ P0_18 ∪ P0_19 ∪ P0_20 ∪ P0_21 ∪ P0_22 ∪ P0_23 ∪ P0_24 ∪ P0_25 ∪ P0_26 ∪ P0_27 ∪ P0_28 ∪ P0_29 ∪ P0_30 ∪ P0_31 ∪ P0_32 ∪ P0_33
private def R0 : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,113,127,131,137,139,151,163,173,179,191,193,199,233,239,251,281,293,359,419,431,443,491}
private def W0 : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955
private def P1_0 : Finset ℕ := {3,5,7,11,13}
private def P1_1 : Finset ℕ := {17,19,23,29,31}
private def P1_2 : Finset ℕ := {37,43,47,53,59}
private def P1_3 : Finset ℕ := {61,67,79,83,89}
private def P1_4 : Finset ℕ := {107,109,113,137,139}
private def P1_5 : Finset ℕ := {149,163,181,191,211}
private def P1_6 : Finset ℕ := {227,229,263,269,277}
private def P1_7 : Finset ℕ := {281,283,307,313,337}
private def P1_8 : Finset ℕ := {359,373,379,431,439}
private def P1_9 : Finset ℕ := {461,499,521,547,571}
private def P1_10 : Finset ℕ := {587,631,653,787,809}
private def P1_11 : Finset ℕ := {811,821,823,877,919}
private def P1_12 : Finset ℕ := {947,971,991,997}
private def P1 : Finset ℕ := P1_0 ∪ P1_1 ∪ P1_2 ∪ P1_3 ∪ P1_4 ∪ P1_5 ∪ P1_6 ∪ P1_7 ∪ P1_8 ∪ P1_9 ∪ P1_10 ∪ P1_11 ∪ P1_12
private def R1 : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,67,73,83,97,101,113,131,137,163,179,293}
private def W1 : ℕ := 14488578395162476274321828849299023847450262635264570315287067989934730262130437595230976984977395802884105516400698468383646346862356278430315
private def P2_0 : Finset ℕ := {3,5,7,11,13}
private def P2_1 : Finset ℕ := {17,23,29,37,43}
private def P2_2 : Finset ℕ := {47,67,79,109,113}
private def P2_3 : Finset ℕ := {139,163,181,191,211}
private def P2_4 : Finset ℕ := {263,313,359,379,439}
private def P2_5 : Finset ℕ := {461,499,521,587,653}
private def P2_6 : Finset ℕ := {809,877,919,971,991}
private def P2_7 : Finset ℕ := {997}
private def P2 : Finset ℕ := P2_0 ∪ P2_1 ∪ P2_2 ∪ P2_3 ∪ P2_4 ∪ P2_5 ∪ P2_6 ∪ P2_7
private def R2 : Finset ℕ := {3,5,7,11,13,17,19,23,73,83,97,101,131,163,179,293}
private def W2 : ℕ := 19382606441956686768881678506219844167228319420602059996208742849317330160715
private def P3_0 : Finset ℕ := {3,23,29,37,79}
private def P3_1 : Finset ℕ := {113,139,181,263,313}
private def P3_2 : Finset ℕ := {359,499,877,971}
private def P3 : Finset ℕ := P3_0 ∪ P3_1 ∪ P3_2
private def R3 : Finset ℕ := {3,5,7,11,13,23,73,83,97,131,179}
private def W3 : ℕ := 208814968067425234350956105313
private def P4_0 : Finset ℕ := {181,313}
private def P4 : Finset ℕ := P4_0
private def R4 : Finset ℕ := {3,5,13}
private def W4 : ℕ := 56653
private def P5 : Finset ℕ := ∅
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_0_props : ∀ q ∈ P0_0, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_0_cover : ∀ q ∈ P0_0, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_0_check : ∀ p ∈ P0_0, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_1_props : ∀ q ∈ P0_1, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_1_cover : ∀ q ∈ P0_1, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_1_check : ∀ p ∈ P0_1, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_2_props : ∀ q ∈ P0_2, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_2_cover : ∀ q ∈ P0_2, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_2_check : ∀ p ∈ P0_2, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_3_props : ∀ q ∈ P0_3, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_3_cover : ∀ q ∈ P0_3, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_3_check : ∀ p ∈ P0_3, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_4_props : ∀ q ∈ P0_4, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_4_cover : ∀ q ∈ P0_4, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_4_check : ∀ p ∈ P0_4, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_5_props : ∀ q ∈ P0_5, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_5_cover : ∀ q ∈ P0_5, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_5_check : ∀ p ∈ P0_5, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_6_props : ∀ q ∈ P0_6, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_6_cover : ∀ q ∈ P0_6, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_6_check : ∀ p ∈ P0_6, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_7_props : ∀ q ∈ P0_7, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_7_cover : ∀ q ∈ P0_7, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_7_check : ∀ p ∈ P0_7, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_8_props : ∀ q ∈ P0_8, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_8_cover : ∀ q ∈ P0_8, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_8_check : ∀ p ∈ P0_8, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_9_props : ∀ q ∈ P0_9, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_9_cover : ∀ q ∈ P0_9, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_9_check : ∀ p ∈ P0_9, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_10_props : ∀ q ∈ P0_10, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_10_cover : ∀ q ∈ P0_10, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_10_check : ∀ p ∈ P0_10, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_11_props : ∀ q ∈ P0_11, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_11_cover : ∀ q ∈ P0_11, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_11_check : ∀ p ∈ P0_11, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_12_props : ∀ q ∈ P0_12, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_12_cover : ∀ q ∈ P0_12, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_12_check : ∀ p ∈ P0_12, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_13_props : ∀ q ∈ P0_13, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_13_cover : ∀ q ∈ P0_13, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_13_check : ∀ p ∈ P0_13, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_14_props : ∀ q ∈ P0_14, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_14_cover : ∀ q ∈ P0_14, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_14_check : ∀ p ∈ P0_14, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_15_props : ∀ q ∈ P0_15, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_15_cover : ∀ q ∈ P0_15, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_15_check : ∀ p ∈ P0_15, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_16_props : ∀ q ∈ P0_16, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_16_cover : ∀ q ∈ P0_16, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_16_check : ∀ p ∈ P0_16, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_17_props : ∀ q ∈ P0_17, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_17_cover : ∀ q ∈ P0_17, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_17_check : ∀ p ∈ P0_17, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_18_props : ∀ q ∈ P0_18, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_18_cover : ∀ q ∈ P0_18, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_18_check : ∀ p ∈ P0_18, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_19_props : ∀ q ∈ P0_19, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_19_cover : ∀ q ∈ P0_19, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_19_check : ∀ p ∈ P0_19, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_20_props : ∀ q ∈ P0_20, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_20_cover : ∀ q ∈ P0_20, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_20_check : ∀ p ∈ P0_20, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_21_props : ∀ q ∈ P0_21, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_21_cover : ∀ q ∈ P0_21, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_21_check : ∀ p ∈ P0_21, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_22_props : ∀ q ∈ P0_22, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_22_cover : ∀ q ∈ P0_22, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_22_check : ∀ p ∈ P0_22, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_23_props : ∀ q ∈ P0_23, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_23_cover : ∀ q ∈ P0_23, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_23_check : ∀ p ∈ P0_23, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_24_props : ∀ q ∈ P0_24, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_24_cover : ∀ q ∈ P0_24, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_24_check : ∀ p ∈ P0_24, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_25_props : ∀ q ∈ P0_25, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_25_cover : ∀ q ∈ P0_25, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_25_check : ∀ p ∈ P0_25, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_26_props : ∀ q ∈ P0_26, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_26_cover : ∀ q ∈ P0_26, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_26_check : ∀ p ∈ P0_26, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_27_props : ∀ q ∈ P0_27, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_27_cover : ∀ q ∈ P0_27, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_27_check : ∀ p ∈ P0_27, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_28_props : ∀ q ∈ P0_28, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_28_cover : ∀ q ∈ P0_28, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_28_check : ∀ p ∈ P0_28, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_29_props : ∀ q ∈ P0_29, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_29_cover : ∀ q ∈ P0_29, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_29_check : ∀ p ∈ P0_29, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_30_props : ∀ q ∈ P0_30, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_30_cover : ∀ q ∈ P0_30, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_30_check : ∀ p ∈ P0_30, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_31_props : ∀ q ∈ P0_31, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_31_cover : ∀ q ∈ P0_31, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_31_check : ∀ p ∈ P0_31, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_32_props : ∀ q ∈ P0_32, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_32_cover : ∀ q ∈ P0_32, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_32_check : ∀ p ∈ P0_32, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_33_props : ∀ q ∈ P0_33, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_33_cover : ∀ q ∈ P0_33, (q-1).primeFactors ⊆ insert 2 R0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P0_33_check : ∀ p ∈ P0_33, p ∉ P1 → ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_0_props : ∀ q ∈ P1_0, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_0_cover : ∀ q ∈ P1_0, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_0_check : ∀ p ∈ P1_0, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_1_props : ∀ q ∈ P1_1, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_1_cover : ∀ q ∈ P1_1, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_1_check : ∀ p ∈ P1_1, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_2_props : ∀ q ∈ P1_2, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_2_cover : ∀ q ∈ P1_2, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_2_check : ∀ p ∈ P1_2, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_3_props : ∀ q ∈ P1_3, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_3_cover : ∀ q ∈ P1_3, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_3_check : ∀ p ∈ P1_3, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_4_props : ∀ q ∈ P1_4, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_4_cover : ∀ q ∈ P1_4, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_4_check : ∀ p ∈ P1_4, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_5_props : ∀ q ∈ P1_5, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_5_cover : ∀ q ∈ P1_5, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_5_check : ∀ p ∈ P1_5, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_6_props : ∀ q ∈ P1_6, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_6_cover : ∀ q ∈ P1_6, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_6_check : ∀ p ∈ P1_6, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_7_props : ∀ q ∈ P1_7, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_7_cover : ∀ q ∈ P1_7, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_7_check : ∀ p ∈ P1_7, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_8_props : ∀ q ∈ P1_8, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_8_cover : ∀ q ∈ P1_8, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_8_check : ∀ p ∈ P1_8, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_9_props : ∀ q ∈ P1_9, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_9_cover : ∀ q ∈ P1_9, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_9_check : ∀ p ∈ P1_9, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_10_props : ∀ q ∈ P1_10, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_10_cover : ∀ q ∈ P1_10, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_10_check : ∀ p ∈ P1_10, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_11_props : ∀ q ∈ P1_11, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_11_cover : ∀ q ∈ P1_11, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_11_check : ∀ p ∈ P1_11, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_12_props : ∀ q ∈ P1_12, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_12_cover : ∀ q ∈ P1_12, (q-1).primeFactors ⊆ insert 2 R1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_12_check : ∀ p ∈ P1_12, p ∉ P2 → ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_0_props : ∀ q ∈ P2_0, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_0_cover : ∀ q ∈ P2_0, (q-1).primeFactors ⊆ insert 2 R2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_0_check : ∀ p ∈ P2_0, p ∉ P3 → ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_1_props : ∀ q ∈ P2_1, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_1_cover : ∀ q ∈ P2_1, (q-1).primeFactors ⊆ insert 2 R2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_1_check : ∀ p ∈ P2_1, p ∉ P3 → ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_2_props : ∀ q ∈ P2_2, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_2_cover : ∀ q ∈ P2_2, (q-1).primeFactors ⊆ insert 2 R2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_2_check : ∀ p ∈ P2_2, p ∉ P3 → ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_3_props : ∀ q ∈ P2_3, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_3_cover : ∀ q ∈ P2_3, (q-1).primeFactors ⊆ insert 2 R2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_3_check : ∀ p ∈ P2_3, p ∉ P3 → ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_4_props : ∀ q ∈ P2_4, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_4_cover : ∀ q ∈ P2_4, (q-1).primeFactors ⊆ insert 2 R2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_4_check : ∀ p ∈ P2_4, p ∉ P3 → ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_5_props : ∀ q ∈ P2_5, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_5_cover : ∀ q ∈ P2_5, (q-1).primeFactors ⊆ insert 2 R2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_5_check : ∀ p ∈ P2_5, p ∉ P3 → ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_6_props : ∀ q ∈ P2_6, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_6_cover : ∀ q ∈ P2_6, (q-1).primeFactors ⊆ insert 2 R2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_6_check : ∀ p ∈ P2_6, p ∉ P3 → ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_7_props : ∀ q ∈ P2_7, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_7_cover : ∀ q ∈ P2_7, (q-1).primeFactors ⊆ insert 2 R2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_7_check : ∀ p ∈ P2_7, p ∉ P3 → ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_0_props : ∀ q ∈ P3_0, 2 < q ∧ q ≤ 1000 ∧ q ∣ W3 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_0_cover : ∀ q ∈ P3_0, (q-1).primeFactors ⊆ insert 2 R3 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_0_check : ∀ p ∈ P3_0, p ∉ P4 → ∀ r ∈ R3, pow2Mod W3 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_1_props : ∀ q ∈ P3_1, 2 < q ∧ q ≤ 1000 ∧ q ∣ W3 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_1_cover : ∀ q ∈ P3_1, (q-1).primeFactors ⊆ insert 2 R3 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_1_check : ∀ p ∈ P3_1, p ∉ P4 → ∀ r ∈ R3, pow2Mod W3 (fastG p r) 14 ≠ 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_2_props : ∀ q ∈ P3_2, 2 < q ∧ q ≤ 1000 ∧ q ∣ W3 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_2_cover : ∀ q ∈ P3_2, (q-1).primeFactors ⊆ insert 2 R3 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P3_2_check : ∀ p ∈ P3_2, p ∉ P4 → ∀ r ∈ R3, pow2Mod W3 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P4_0_props : ∀ q ∈ P4_0, 2 < q ∧ q ≤ 1000 ∧ q ∣ W4 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P4_0_cover : ∀ q ∈ P4_0, (q-1).primeFactors ⊆ insert 2 R4 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P4_0_check : ∀ p ∈ P4_0, p ∉ P5 → ∀ r ∈ R4, pow2Mod W4 (fastG p r) 14 ≠ 0 := by decide +kernel
end PrimeClosure


namespace PrimeClosure
open Finset
theorem P0_0_sub : P0_0 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))))
theorem P0_1_sub : P0_1 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))))))
theorem P0_2_sub : P0_2 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))))))
theorem P0_3_sub : P0_3 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))))
theorem P0_4_sub : P0_4 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))))
theorem P0_5_sub : P0_5 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))))
theorem P0_6_sub : P0_6 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))))
theorem P0_7_sub : P0_7 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))))
theorem P0_8_sub : P0_8 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))))
theorem P0_9_sub : P0_9 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))))
theorem P0_10_sub : P0_10 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))))
theorem P0_11_sub : P0_11 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))
theorem P0_12_sub : P0_12 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))
theorem P0_13_sub : P0_13 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))
theorem P0_14_sub : P0_14 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))
theorem P0_15_sub : P0_15 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))
theorem P0_16_sub : P0_16 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))
theorem P0_17_sub : P0_17 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))
theorem P0_18_sub : P0_18 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))
theorem P0_19_sub : P0_19 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))
theorem P0_20_sub : P0_20 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))
theorem P0_21_sub : P0_21 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))
theorem P0_22_sub : P0_22 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
theorem P0_23_sub : P0_23 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
theorem P0_24_sub : P0_24 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
theorem P0_25_sub : P0_25 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
theorem P0_26_sub : P0_26 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
theorem P0_27_sub : P0_27 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
theorem P0_28_sub : P0_28 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
theorem P0_29_sub : P0_29 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
theorem P0_30_sub : P0_30 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))
theorem P0_31_sub : P0_31 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inl (Or.inr h))
theorem P0_32_sub : P0_32 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inl (Or.inr h)
theorem P0_33_sub : P0_33 ⊆ P0 := by
  intro p h
  unfold P0
  simp only [Finset.mem_union]
  exact Or.inr h
end PrimeClosure


namespace PrimeClosure
open Finset
private def I0 : Finset ℕ := {3,5,7,11,13,17,19,23}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_0 : ∀ q : Fin 25, ((0+q.val):ℕ).Prime → 2 < 0+q.val → 0+q.val ∈ I0 := by decide +kernel
theorem I0_sub : I0 ⊆ P0 := by
  intro p hp
  simp only [I0, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact P0_0_sub (by decide +kernel)
  · exact P0_0_sub (by decide +kernel)
  · exact P0_0_sub (by decide +kernel)
  · exact P0_0_sub (by decide +kernel)
  · exact P0_0_sub (by decide +kernel)
  · exact P0_1_sub (by decide +kernel)
  · exact P0_1_sub (by decide +kernel)
  · exact P0_1_sub (by decide +kernel)
theorem cover_0 (q : Fin 25) (hp : (0+q.val).Prime) (h2 : 2 < 0+q.val) : 0+q.val ∈ P0 := I0_sub (cover_local_0 q hp h2)
private def I25 : Finset ℕ := {29,31,37,41,43,47}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_25 : ∀ q : Fin 25, ((25+q.val):ℕ).Prime → 2 < 25+q.val → 25+q.val ∈ I25 := by decide +kernel
theorem I25_sub : I25 ⊆ P0 := by
  intro p hp
  simp only [I25, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P0_1_sub (by decide +kernel)
  · exact P0_1_sub (by decide +kernel)
  · exact P0_2_sub (by decide +kernel)
  · exact P0_2_sub (by decide +kernel)
  · exact P0_2_sub (by decide +kernel)
  · exact P0_2_sub (by decide +kernel)
theorem cover_25 (q : Fin 25) (hp : (25+q.val).Prime) (h2 : 2 < 25+q.val) : 25+q.val ∈ P0 := I25_sub (cover_local_25 q hp h2)
private def I50 : Finset ℕ := {53,59,61,67,71,73}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_50 : ∀ q : Fin 25, ((50+q.val):ℕ).Prime → 2 < 50+q.val → 50+q.val ∈ I50 := by decide +kernel
theorem I50_sub : I50 ⊆ P0 := by
  intro p hp
  simp only [I50, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P0_2_sub (by decide +kernel)
  · exact P0_3_sub (by decide +kernel)
  · exact P0_3_sub (by decide +kernel)
  · exact P0_3_sub (by decide +kernel)
  · exact P0_3_sub (by decide +kernel)
  · exact P0_3_sub (by decide +kernel)
theorem cover_50 (q : Fin 25) (hp : (50+q.val).Prime) (h2 : 2 < 50+q.val) : 50+q.val ∈ P0 := I50_sub (cover_local_50 q hp h2)
private def I75 : Finset ℕ := {79,83,89,97}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_75 : ∀ q : Fin 25, ((75+q.val):ℕ).Prime → 2 < 75+q.val → 75+q.val ∈ I75 := by decide +kernel
theorem I75_sub : I75 ⊆ P0 := by
  intro p hp
  simp only [I75, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_4_sub (by decide +kernel)
  · exact P0_4_sub (by decide +kernel)
  · exact P0_4_sub (by decide +kernel)
  · exact P0_4_sub (by decide +kernel)
theorem cover_75 (q : Fin 25) (hp : (75+q.val).Prime) (h2 : 2 < 75+q.val) : 75+q.val ∈ P0 := I75_sub (cover_local_75 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I100 : Finset ℕ := {101,103,107,109,113}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_100 : ∀ q : Fin 25, ((100+q.val):ℕ).Prime → 2 < 100+q.val → 100+q.val ∈ I100 := by decide +kernel
theorem I100_sub : I100 ⊆ P0 := by
  intro p hp
  simp only [I100, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact P0_4_sub (by decide +kernel)
  · exact P0_5_sub (by decide +kernel)
  · exact P0_5_sub (by decide +kernel)
  · exact P0_5_sub (by decide +kernel)
  · exact P0_5_sub (by decide +kernel)
theorem cover_100 (q : Fin 25) (hp : (100+q.val).Prime) (h2 : 2 < 100+q.val) : 100+q.val ∈ P0 := I100_sub (cover_local_100 q hp h2)
private def I125 : Finset ℕ := {127,131,137,139,149}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_125 : ∀ q : Fin 25, ((125+q.val):ℕ).Prime → 2 < 125+q.val → 125+q.val ∈ I125 := by decide +kernel
theorem I125_sub : I125 ⊆ P0 := by
  intro p hp
  simp only [I125, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact P0_5_sub (by decide +kernel)
  · exact P0_6_sub (by decide +kernel)
  · exact P0_6_sub (by decide +kernel)
  · exact P0_6_sub (by decide +kernel)
  · exact P0_6_sub (by decide +kernel)
theorem cover_125 (q : Fin 25) (hp : (125+q.val).Prime) (h2 : 2 < 125+q.val) : 125+q.val ∈ P0 := I125_sub (cover_local_125 q hp h2)
private def I150 : Finset ℕ := {151,157,163,167,173}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_150 : ∀ q : Fin 25, ((150+q.val):ℕ).Prime → 2 < 150+q.val → 150+q.val ∈ I150 := by decide +kernel
theorem I150_sub : I150 ⊆ P0 := by
  intro p hp
  simp only [I150, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact P0_6_sub (by decide +kernel)
  · exact P0_7_sub (by decide +kernel)
  · exact P0_7_sub (by decide +kernel)
  · exact P0_7_sub (by decide +kernel)
  · exact P0_7_sub (by decide +kernel)
theorem cover_150 (q : Fin 25) (hp : (150+q.val).Prime) (h2 : 2 < 150+q.val) : 150+q.val ∈ P0 := I150_sub (cover_local_150 q hp h2)
private def I175 : Finset ℕ := {179,181,191,193,197,199}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_175 : ∀ q : Fin 25, ((175+q.val):ℕ).Prime → 2 < 175+q.val → 175+q.val ∈ I175 := by decide +kernel
theorem I175_sub : I175 ⊆ P0 := by
  intro p hp
  simp only [I175, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact P0_7_sub (by decide +kernel)
  · exact P0_8_sub (by decide +kernel)
  · exact P0_8_sub (by decide +kernel)
  · exact P0_8_sub (by decide +kernel)
  · exact P0_8_sub (by decide +kernel)
  · exact P0_8_sub (by decide +kernel)
theorem cover_175 (q : Fin 25) (hp : (175+q.val).Prime) (h2 : 2 < 175+q.val) : 175+q.val ∈ P0 := I175_sub (cover_local_175 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I200 : Finset ℕ := {211,223}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_200 : ∀ q : Fin 25, ((200+q.val):ℕ).Prime → 2 < 200+q.val → 200+q.val ∈ I200 := by decide +kernel
theorem I200_sub : I200 ⊆ P0 := by
  intro p hp
  simp only [I200, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact P0_9_sub (by decide +kernel)
  · exact P0_9_sub (by decide +kernel)
theorem cover_200 (q : Fin 25) (hp : (200+q.val).Prime) (h2 : 2 < 200+q.val) : 200+q.val ∈ P0 := I200_sub (cover_local_200 q hp h2)
private def I225 : Finset ℕ := {227,229,233,239,241}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_225 : ∀ q : Fin 25, ((225+q.val):ℕ).Prime → 2 < 225+q.val → 225+q.val ∈ I225 := by decide +kernel
theorem I225_sub : I225 ⊆ P0 := by
  intro p hp
  simp only [I225, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact P0_9_sub (by decide +kernel)
  · exact P0_9_sub (by decide +kernel)
  · exact P0_9_sub (by decide +kernel)
  · exact P0_10_sub (by decide +kernel)
  · exact P0_10_sub (by decide +kernel)
theorem cover_225 (q : Fin 25) (hp : (225+q.val).Prime) (h2 : 2 < 225+q.val) : 225+q.val ∈ P0 := I225_sub (cover_local_225 q hp h2)
private def I250 : Finset ℕ := {251,257,263,269,271}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_250 : ∀ q : Fin 25, ((250+q.val):ℕ).Prime → 2 < 250+q.val → 250+q.val ∈ I250 := by decide +kernel
theorem I250_sub : I250 ⊆ P0 := by
  intro p hp
  simp only [I250, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact P0_10_sub (by decide +kernel)
  · exact P0_10_sub (by decide +kernel)
  · exact P0_10_sub (by decide +kernel)
  · exact P0_11_sub (by decide +kernel)
  · exact P0_11_sub (by decide +kernel)
theorem cover_250 (q : Fin 25) (hp : (250+q.val).Prime) (h2 : 2 < 250+q.val) : 250+q.val ∈ P0 := I250_sub (cover_local_250 q hp h2)
private def I275 : Finset ℕ := {277,281,283,293}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_local_275 : ∀ q : Fin 25, ((275+q.val):ℕ).Prime → 2 < 275+q.val → 275+q.val ∈ I275 := by decide +kernel
theorem I275_sub : I275 ⊆ P0 := by
  intro p hp
  simp only [I275, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_11_sub (by decide +kernel)
  · exact P0_11_sub (by decide +kernel)
  · exact P0_11_sub (by decide +kernel)
  · exact P0_12_sub (by decide +kernel)
theorem cover_275 (q : Fin 25) (hp : (275+q.val).Prime) (h2 : 2 < 275+q.val) : 275+q.val ∈ P0 := I275_sub (cover_local_275 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I300 : Finset ℕ := {307,311,313,317}
private def D300 : List ℕ := [2,7,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,11,2,3,2,17,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_300 : ∀ q : Fin 25, 2 < 300+q.val → 300+q.val ∉ I300 →
  1 < D300[q.val]! ∧ D300[q.val]! < 300+q.val ∧ D300[q.val]! ∣ 300+q.val := by decide +kernel
theorem cover_local_300 (q : Fin 25) (hp : (300+q.val).Prime) (h2 : 2 < 300+q.val) : 300+q.val ∈ I300 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_300 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I300_sub : I300 ⊆ P0 := by
  intro p hp
  simp only [I300, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_12_sub (by decide +kernel)
  · exact P0_12_sub (by decide +kernel)
  · exact P0_12_sub (by decide +kernel)
  · exact P0_12_sub (by decide +kernel)
theorem cover_300 (q : Fin 25) (hp : (300+q.val).Prime) (h2 : 2 < 300+q.val) : 300+q.val ∈ P0 := I300_sub (cover_local_300 q hp h2)
private def I325 : Finset ℕ := {331,337,347,349}
private def D325 : List ℕ := [5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,11,2,7,2,3,2,0,2,0]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_325 : ∀ q : Fin 25, 2 < 325+q.val → 325+q.val ∉ I325 →
  1 < D325[q.val]! ∧ D325[q.val]! < 325+q.val ∧ D325[q.val]! ∣ 325+q.val := by decide +kernel
theorem cover_local_325 (q : Fin 25) (hp : (325+q.val).Prime) (h2 : 2 < 325+q.val) : 325+q.val ∈ I325 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_325 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I325_sub : I325 ⊆ P0 := by
  intro p hp
  simp only [I325, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_13_sub (by decide +kernel)
  · exact P0_13_sub (by decide +kernel)
  · exact P0_13_sub (by decide +kernel)
  · exact P0_13_sub (by decide +kernel)
theorem cover_325 (q : Fin 25) (hp : (325+q.val).Prime) (h2 : 2 < 325+q.val) : 325+q.val ∈ P0 := I325_sub (cover_local_325 q hp h2)
private def I350 : Finset ℕ := {353,359,367,373}
private def D350 : List ℕ := [2,3,2,0,2,5,2,3,2,0,2,19,2,3,2,5,2,0,2,3,2,7,2,0,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_350 : ∀ q : Fin 25, 2 < 350+q.val → 350+q.val ∉ I350 →
  1 < D350[q.val]! ∧ D350[q.val]! < 350+q.val ∧ D350[q.val]! ∣ 350+q.val := by decide +kernel
theorem cover_local_350 (q : Fin 25) (hp : (350+q.val).Prime) (h2 : 2 < 350+q.val) : 350+q.val ∈ I350 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_350 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I350_sub : I350 ⊆ P0 := by
  intro p hp
  simp only [I350, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_13_sub (by decide +kernel)
  · exact P0_14_sub (by decide +kernel)
  · exact P0_14_sub (by decide +kernel)
  · exact P0_14_sub (by decide +kernel)
theorem cover_350 (q : Fin 25) (hp : (350+q.val).Prime) (h2 : 2 < 350+q.val) : 350+q.val ∈ P0 := I350_sub (cover_local_350 q hp h2)
private def I375 : Finset ℕ := {379,383,389,397}
private def D375 : List ℕ := [3,2,13,2,0,2,3,2,0,2,5,2,3,2,0,2,17,2,3,2,5,2,0,2,3]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_375 : ∀ q : Fin 25, 2 < 375+q.val → 375+q.val ∉ I375 →
  1 < D375[q.val]! ∧ D375[q.val]! < 375+q.val ∧ D375[q.val]! ∣ 375+q.val := by decide +kernel
theorem cover_local_375 (q : Fin 25) (hp : (375+q.val).Prime) (h2 : 2 < 375+q.val) : 375+q.val ∈ I375 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_375 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I375_sub : I375 ⊆ P0 := by
  intro p hp
  simp only [I375, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_14_sub (by decide +kernel)
  · exact P0_14_sub (by decide +kernel)
  · exact P0_15_sub (by decide +kernel)
  · exact P0_15_sub (by decide +kernel)
theorem cover_375 (q : Fin 25) (hp : (375+q.val).Prime) (h2 : 2 < 375+q.val) : 375+q.val ∈ P0 := I375_sub (cover_local_375 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I400 : Finset ℕ := {401,409,419,421}
private def D400 : List ℕ := [2,0,2,13,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,0,2,0,2,3,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_400 : ∀ q : Fin 25, 2 < 400+q.val → 400+q.val ∉ I400 →
  1 < D400[q.val]! ∧ D400[q.val]! < 400+q.val ∧ D400[q.val]! ∣ 400+q.val := by decide +kernel
theorem cover_local_400 (q : Fin 25) (hp : (400+q.val).Prime) (h2 : 2 < 400+q.val) : 400+q.val ∈ I400 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_400 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I400_sub : I400 ⊆ P0 := by
  intro p hp
  simp only [I400, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_15_sub (by decide +kernel)
  · exact P0_15_sub (by decide +kernel)
  · exact P0_15_sub (by decide +kernel)
  · exact P0_16_sub (by decide +kernel)
theorem cover_400 (q : Fin 25) (hp : (400+q.val).Prime) (h2 : 2 < 400+q.val) : 400+q.val ∈ P0 := I400_sub (cover_local_400 q hp h2)
private def I425 : Finset ℕ := {431,433,439,443,449}
private def D425 : List ℕ := [5,2,7,2,3,2,0,2,0,2,3,2,19,2,0,2,3,2,0,2,5,2,3,2,0]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_425 : ∀ q : Fin 25, 2 < 425+q.val → 425+q.val ∉ I425 →
  1 < D425[q.val]! ∧ D425[q.val]! < 425+q.val ∧ D425[q.val]! ∣ 425+q.val := by decide +kernel
theorem cover_local_425 (q : Fin 25) (hp : (425+q.val).Prime) (h2 : 2 < 425+q.val) : 425+q.val ∈ I425 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_425 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I425_sub : I425 ⊆ P0 := by
  intro p hp
  simp only [I425, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact P0_16_sub (by decide +kernel)
  · exact P0_16_sub (by decide +kernel)
  · exact P0_16_sub (by decide +kernel)
  · exact P0_16_sub (by decide +kernel)
  · exact P0_17_sub (by decide +kernel)
theorem cover_425 (q : Fin 25) (hp : (425+q.val).Prime) (h2 : 2 < 425+q.val) : 425+q.val ∈ P0 := I425_sub (cover_local_425 q hp h2)
private def I450 : Finset ℕ := {457,461,463,467}
private def D450 : List ℕ := [2,11,2,3,2,5,2,0,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,11,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_450 : ∀ q : Fin 25, 2 < 450+q.val → 450+q.val ∉ I450 →
  1 < D450[q.val]! ∧ D450[q.val]! < 450+q.val ∧ D450[q.val]! ∣ 450+q.val := by decide +kernel
theorem cover_local_450 (q : Fin 25) (hp : (450+q.val).Prime) (h2 : 2 < 450+q.val) : 450+q.val ∈ I450 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_450 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I450_sub : I450 ⊆ P0 := by
  intro p hp
  simp only [I450, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_17_sub (by decide +kernel)
  · exact P0_17_sub (by decide +kernel)
  · exact P0_17_sub (by decide +kernel)
  · exact P0_17_sub (by decide +kernel)
theorem cover_450 (q : Fin 25) (hp : (450+q.val).Prime) (h2 : 2 < 450+q.val) : 450+q.val ∈ P0 := I450_sub (cover_local_450 q hp h2)
private def I475 : Finset ℕ := {479,487,491,499}
private def D475 : List ℕ := [5,2,3,2,0,2,13,2,3,2,5,2,0,2,3,2,0,2,17,2,3,2,7,2,0]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_475 : ∀ q : Fin 25, 2 < 475+q.val → 475+q.val ∉ I475 →
  1 < D475[q.val]! ∧ D475[q.val]! < 475+q.val ∧ D475[q.val]! ∣ 475+q.val := by decide +kernel
theorem cover_local_475 (q : Fin 25) (hp : (475+q.val).Prime) (h2 : 2 < 475+q.val) : 475+q.val ∈ I475 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_475 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I475_sub : I475 ⊆ P0 := by
  intro p hp
  simp only [I475, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_18_sub (by decide +kernel)
  · exact P0_18_sub (by decide +kernel)
  · exact P0_18_sub (by decide +kernel)
  · exact P0_18_sub (by decide +kernel)
theorem cover_475 (q : Fin 25) (hp : (475+q.val).Prime) (h2 : 2 < 475+q.val) : 475+q.val ∈ P0 := I475_sub (cover_local_475 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I500 : Finset ℕ := {503,509,521,523}
private def D500 : List ℕ := [2,3,2,0,2,5,2,3,2,0,2,7,2,3,2,5,2,11,2,3,2,0,2,0,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_500 : ∀ q : Fin 25, 2 < 500+q.val → 500+q.val ∉ I500 →
  1 < D500[q.val]! ∧ D500[q.val]! < 500+q.val ∧ D500[q.val]! ∣ 500+q.val := by decide +kernel
theorem cover_local_500 (q : Fin 25) (hp : (500+q.val).Prime) (h2 : 2 < 500+q.val) : 500+q.val ∈ I500 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_500 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I500_sub : I500 ⊆ P0 := by
  intro p hp
  simp only [I500, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_18_sub (by decide +kernel)
  · exact P0_19_sub (by decide +kernel)
  · exact P0_19_sub (by decide +kernel)
  · exact P0_19_sub (by decide +kernel)
theorem cover_500 (q : Fin 25) (hp : (500+q.val).Prime) (h2 : 2 < 500+q.val) : 500+q.val ∈ P0 := I500_sub (cover_local_500 q hp h2)
private def I525 : Finset ℕ := {541,547}
private def D525 : List ℕ := [3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_525 : ∀ q : Fin 25, 2 < 525+q.val → 525+q.val ∉ I525 →
  1 < D525[q.val]! ∧ D525[q.val]! < 525+q.val ∧ D525[q.val]! ∣ 525+q.val := by decide +kernel
theorem cover_local_525 (q : Fin 25) (hp : (525+q.val).Prime) (h2 : 2 < 525+q.val) : 525+q.val ∈ I525 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_525 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I525_sub : I525 ⊆ P0 := by
  intro p hp
  simp only [I525, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact P0_19_sub (by decide +kernel)
  · exact P0_19_sub (by decide +kernel)
theorem cover_525 (q : Fin 25) (hp : (525+q.val).Prime) (h2 : 2 < 525+q.val) : 525+q.val ∈ P0 := I525_sub (cover_local_525 q hp h2)
private def I550 : Finset ℕ := {557,563,569,571}
private def D550 : List ℕ := [2,19,2,7,2,3,2,0,2,13,2,3,2,0,2,5,2,3,2,0,2,0,2,3,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_550 : ∀ q : Fin 25, 2 < 550+q.val → 550+q.val ∉ I550 →
  1 < D550[q.val]! ∧ D550[q.val]! < 550+q.val ∧ D550[q.val]! ∣ 550+q.val := by decide +kernel
theorem cover_local_550 (q : Fin 25) (hp : (550+q.val).Prime) (h2 : 2 < 550+q.val) : 550+q.val ∈ I550 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_550 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I550_sub : I550 ⊆ P0 := by
  intro p hp
  simp only [I550, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_20_sub (by decide +kernel)
  · exact P0_20_sub (by decide +kernel)
  · exact P0_20_sub (by decide +kernel)
  · exact P0_20_sub (by decide +kernel)
theorem cover_550 (q : Fin 25) (hp : (550+q.val).Prime) (h2 : 2 < 550+q.val) : 550+q.val ∈ P0 := I550_sub (cover_local_550 q hp h2)
private def I575 : Finset ℕ := {577,587,593,599}
private def D575 : List ℕ := [5,2,0,2,3,2,7,2,11,2,3,2,0,2,19,2,3,2,0,2,5,2,3,2,0]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_575 : ∀ q : Fin 25, 2 < 575+q.val → 575+q.val ∉ I575 →
  1 < D575[q.val]! ∧ D575[q.val]! < 575+q.val ∧ D575[q.val]! ∣ 575+q.val := by decide +kernel
theorem cover_local_575 (q : Fin 25) (hp : (575+q.val).Prime) (h2 : 2 < 575+q.val) : 575+q.val ∈ I575 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_575 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I575_sub : I575 ⊆ P0 := by
  intro p hp
  simp only [I575, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_20_sub (by decide +kernel)
  · exact P0_21_sub (by decide +kernel)
  · exact P0_21_sub (by decide +kernel)
  · exact P0_21_sub (by decide +kernel)
theorem cover_575 (q : Fin 25) (hp : (575+q.val).Prime) (h2 : 2 < 575+q.val) : 575+q.val ∈ P0 := I575_sub (cover_local_575 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I600 : Finset ℕ := {601,607,613,617,619}
private def D600 : List ℕ := [2,0,2,3,2,5,2,0,2,3,2,13,2,0,2,3,2,0,2,0,2,3,2,7,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_600 : ∀ q : Fin 25, 2 < 600+q.val → 600+q.val ∉ I600 →
  1 < D600[q.val]! ∧ D600[q.val]! < 600+q.val ∧ D600[q.val]! ∣ 600+q.val := by decide +kernel
theorem cover_local_600 (q : Fin 25) (hp : (600+q.val).Prime) (h2 : 2 < 600+q.val) : 600+q.val ∈ I600 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_600 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I600_sub : I600 ⊆ P0 := by
  intro p hp
  simp only [I600, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact P0_21_sub (by decide +kernel)
  · exact P0_21_sub (by decide +kernel)
  · exact P0_22_sub (by decide +kernel)
  · exact P0_22_sub (by decide +kernel)
  · exact P0_22_sub (by decide +kernel)
theorem cover_600 (q : Fin 25) (hp : (600+q.val).Prime) (h2 : 2 < 600+q.val) : 600+q.val ∈ P0 := I600_sub (cover_local_600 q hp h2)
private def I625 : Finset ℕ := {631,641,643,647}
private def D625 : List ℕ := [5,2,3,2,17,2,0,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,0,2,11]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_625 : ∀ q : Fin 25, 2 < 625+q.val → 625+q.val ∉ I625 →
  1 < D625[q.val]! ∧ D625[q.val]! < 625+q.val ∧ D625[q.val]! ∣ 625+q.val := by decide +kernel
theorem cover_local_625 (q : Fin 25) (hp : (625+q.val).Prime) (h2 : 2 < 625+q.val) : 625+q.val ∈ I625 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_625 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I625_sub : I625 ⊆ P0 := by
  intro p hp
  simp only [I625, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_22_sub (by decide +kernel)
  · exact P0_22_sub (by decide +kernel)
  · exact P0_23_sub (by decide +kernel)
  · exact P0_23_sub (by decide +kernel)
theorem cover_625 (q : Fin 25) (hp : (625+q.val).Prime) (h2 : 2 < 625+q.val) : 625+q.val ∈ P0 := I625_sub (cover_local_625 q hp h2)
private def I650 : Finset ℕ := {653,659,661,673}
private def D650 : List ℕ := [2,3,2,0,2,5,2,3,2,0,2,0,2,3,2,5,2,23,2,3,2,11,2,0,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_650 : ∀ q : Fin 25, 2 < 650+q.val → 650+q.val ∉ I650 →
  1 < D650[q.val]! ∧ D650[q.val]! < 650+q.val ∧ D650[q.val]! ∣ 650+q.val := by decide +kernel
theorem cover_local_650 (q : Fin 25) (hp : (650+q.val).Prime) (h2 : 2 < 650+q.val) : 650+q.val ∈ I650 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_650 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I650_sub : I650 ⊆ P0 := by
  intro p hp
  simp only [I650, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_23_sub (by decide +kernel)
  · exact P0_23_sub (by decide +kernel)
  · exact P0_23_sub (by decide +kernel)
  · exact P0_24_sub (by decide +kernel)
theorem cover_650 (q : Fin 25) (hp : (650+q.val).Prime) (h2 : 2 < 650+q.val) : 650+q.val ∈ P0 := I650_sub (cover_local_650 q hp h2)
private def I675 : Finset ℕ := {677,683,691}
private def D675 : List ℕ := [3,2,0,2,7,2,3,2,0,2,5,2,3,2,13,2,0,2,3,2,5,2,17,2,3]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_675 : ∀ q : Fin 25, 2 < 675+q.val → 675+q.val ∉ I675 →
  1 < D675[q.val]! ∧ D675[q.val]! < 675+q.val ∧ D675[q.val]! ∣ 675+q.val := by decide +kernel
theorem cover_local_675 (q : Fin 25) (hp : (675+q.val).Prime) (h2 : 2 < 675+q.val) : 675+q.val ∈ I675 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_675 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I675_sub : I675 ⊆ P0 := by
  intro p hp
  simp only [I675, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact P0_24_sub (by decide +kernel)
  · exact P0_24_sub (by decide +kernel)
  · exact P0_24_sub (by decide +kernel)
theorem cover_675 (q : Fin 25) (hp : (675+q.val).Prime) (h2 : 2 < 675+q.val) : 675+q.val ∈ P0 := I675_sub (cover_local_675 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I700 : Finset ℕ := {701,709,719}
private def D700 : List ℕ := [2,0,2,19,2,3,2,7,2,0,2,3,2,23,2,5,2,3,2,0,2,7,2,3,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_700 : ∀ q : Fin 25, 2 < 700+q.val → 700+q.val ∉ I700 →
  1 < D700[q.val]! ∧ D700[q.val]! < 700+q.val ∧ D700[q.val]! ∣ 700+q.val := by decide +kernel
theorem cover_local_700 (q : Fin 25) (hp : (700+q.val).Prime) (h2 : 2 < 700+q.val) : 700+q.val ∈ I700 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_700 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I700_sub : I700 ⊆ P0 := by
  intro p hp
  simp only [I700, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact P0_24_sub (by decide +kernel)
  · exact P0_25_sub (by decide +kernel)
  · exact P0_25_sub (by decide +kernel)
theorem cover_700 (q : Fin 25) (hp : (700+q.val).Prime) (h2 : 2 < 700+q.val) : 700+q.val ∈ P0 := I700_sub (cover_local_700 q hp h2)
private def I725 : Finset ℕ := {727,733,739,743}
private def D725 : List ℕ := [5,2,0,2,3,2,17,2,0,2,3,2,11,2,0,2,3,2,0,2,5,2,3,2,7]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_725 : ∀ q : Fin 25, 2 < 725+q.val → 725+q.val ∉ I725 →
  1 < D725[q.val]! ∧ D725[q.val]! < 725+q.val ∧ D725[q.val]! ∣ 725+q.val := by decide +kernel
theorem cover_local_725 (q : Fin 25) (hp : (725+q.val).Prime) (h2 : 2 < 725+q.val) : 725+q.val ∈ I725 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_725 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I725_sub : I725 ⊆ P0 := by
  intro p hp
  simp only [I725, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_25_sub (by decide +kernel)
  · exact P0_25_sub (by decide +kernel)
  · exact P0_25_sub (by decide +kernel)
  · exact P0_26_sub (by decide +kernel)
theorem cover_725 (q : Fin 25) (hp : (725+q.val).Prime) (h2 : 2 < 725+q.val) : 725+q.val ∈ P0 := I725_sub (cover_local_725 q hp h2)
private def I750 : Finset ℕ := {751,757,761,769,773}
private def D750 : List ℕ := [2,0,2,3,2,5,2,0,2,3,2,0,2,7,2,3,2,13,2,0,2,3,2,0,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_750 : ∀ q : Fin 25, 2 < 750+q.val → 750+q.val ∉ I750 →
  1 < D750[q.val]! ∧ D750[q.val]! < 750+q.val ∧ D750[q.val]! ∣ 750+q.val := by decide +kernel
theorem cover_local_750 (q : Fin 25) (hp : (750+q.val).Prime) (h2 : 2 < 750+q.val) : 750+q.val ∈ I750 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_750 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I750_sub : I750 ⊆ P0 := by
  intro p hp
  simp only [I750, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact P0_26_sub (by decide +kernel)
  · exact P0_26_sub (by decide +kernel)
  · exact P0_26_sub (by decide +kernel)
  · exact P0_26_sub (by decide +kernel)
  · exact P0_27_sub (by decide +kernel)
theorem cover_750 (q : Fin 25) (hp : (750+q.val).Prime) (h2 : 2 < 750+q.val) : 750+q.val ∈ P0 := I750_sub (cover_local_750 q hp h2)
private def I775 : Finset ℕ := {787,797}
private def D775 : List ℕ := [5,2,3,2,19,2,11,2,3,2,5,2,0,2,3,2,7,2,13,2,3,2,0,2,17]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_775 : ∀ q : Fin 25, 2 < 775+q.val → 775+q.val ∉ I775 →
  1 < D775[q.val]! ∧ D775[q.val]! < 775+q.val ∧ D775[q.val]! ∣ 775+q.val := by decide +kernel
theorem cover_local_775 (q : Fin 25) (hp : (775+q.val).Prime) (h2 : 2 < 775+q.val) : 775+q.val ∈ I775 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_775 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I775_sub : I775 ⊆ P0 := by
  intro p hp
  simp only [I775, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact P0_27_sub (by decide +kernel)
  · exact P0_27_sub (by decide +kernel)
theorem cover_775 (q : Fin 25) (hp : (775+q.val).Prime) (h2 : 2 < 775+q.val) : 775+q.val ∈ P0 := I775_sub (cover_local_775 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I800 : Finset ℕ := {809,811,821,823}
private def D800 : List ℕ := [2,3,2,11,2,5,2,3,2,0,2,0,2,3,2,5,2,19,2,3,2,0,2,0,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_800 : ∀ q : Fin 25, 2 < 800+q.val → 800+q.val ∉ I800 →
  1 < D800[q.val]! ∧ D800[q.val]! < 800+q.val ∧ D800[q.val]! ∣ 800+q.val := by decide +kernel
theorem cover_local_800 (q : Fin 25) (hp : (800+q.val).Prime) (h2 : 2 < 800+q.val) : 800+q.val ∈ I800 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_800 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I800_sub : I800 ⊆ P0 := by
  intro p hp
  simp only [I800, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_27_sub (by decide +kernel)
  · exact P0_27_sub (by decide +kernel)
  · exact P0_28_sub (by decide +kernel)
  · exact P0_28_sub (by decide +kernel)
theorem cover_800 (q : Fin 25) (hp : (800+q.val).Prime) (h2 : 2 < 800+q.val) : 800+q.val ∈ P0 := I800_sub (cover_local_800 q hp h2)
private def I825 : Finset ℕ := {827,829,839}
private def D825 : List ℕ := [3,2,0,2,0,2,3,2,7,2,5,2,3,2,0,2,29,2,3,2,5,2,7,2,3]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_825 : ∀ q : Fin 25, 2 < 825+q.val → 825+q.val ∉ I825 →
  1 < D825[q.val]! ∧ D825[q.val]! < 825+q.val ∧ D825[q.val]! ∣ 825+q.val := by decide +kernel
theorem cover_local_825 (q : Fin 25) (hp : (825+q.val).Prime) (h2 : 2 < 825+q.val) : 825+q.val ∈ I825 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_825 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I825_sub : I825 ⊆ P0 := by
  intro p hp
  simp only [I825, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact P0_28_sub (by decide +kernel)
  · exact P0_28_sub (by decide +kernel)
  · exact P0_28_sub (by decide +kernel)
theorem cover_825 (q : Fin 25) (hp : (825+q.val).Prime) (h2 : 2 < 825+q.val) : 825+q.val ∈ P0 := I825_sub (cover_local_825 q hp h2)
private def I850 : Finset ℕ := {853,857,859,863}
private def D850 : List ℕ := [2,23,2,0,2,3,2,0,2,0,2,3,2,0,2,5,2,3,2,11,2,13,2,3,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_850 : ∀ q : Fin 25, 2 < 850+q.val → 850+q.val ∉ I850 →
  1 < D850[q.val]! ∧ D850[q.val]! < 850+q.val ∧ D850[q.val]! ∣ 850+q.val := by decide +kernel
theorem cover_local_850 (q : Fin 25) (hp : (850+q.val).Prime) (h2 : 2 < 850+q.val) : 850+q.val ∈ I850 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_850 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I850_sub : I850 ⊆ P0 := by
  intro p hp
  simp only [I850, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_29_sub (by decide +kernel)
  · exact P0_29_sub (by decide +kernel)
  · exact P0_29_sub (by decide +kernel)
  · exact P0_29_sub (by decide +kernel)
theorem cover_850 (q : Fin 25) (hp : (850+q.val).Prime) (h2 : 2 < 850+q.val) : 850+q.val ∈ P0 := I850_sub (cover_local_850 q hp h2)
private def I875 : Finset ℕ := {877,881,883,887}
private def D875 : List ℕ := [5,2,0,2,3,2,0,2,0,2,3,2,0,2,7,2,3,2,19,2,5,2,3,2,29]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_875 : ∀ q : Fin 25, 2 < 875+q.val → 875+q.val ∉ I875 →
  1 < D875[q.val]! ∧ D875[q.val]! < 875+q.val ∧ D875[q.val]! ∣ 875+q.val := by decide +kernel
theorem cover_local_875 (q : Fin 25) (hp : (875+q.val).Prime) (h2 : 2 < 875+q.val) : 875+q.val ∈ I875 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_875 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I875_sub : I875 ⊆ P0 := by
  intro p hp
  simp only [I875, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_29_sub (by decide +kernel)
  · exact P0_30_sub (by decide +kernel)
  · exact P0_30_sub (by decide +kernel)
  · exact P0_30_sub (by decide +kernel)
theorem cover_875 (q : Fin 25) (hp : (875+q.val).Prime) (h2 : 2 < 875+q.val) : 875+q.val ∈ P0 := I875_sub (cover_local_875 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset
private def I900 : Finset ℕ := {907,911,919}
private def D900 : List ℕ := [2,17,2,3,2,5,2,0,2,3,2,0,2,11,2,3,2,7,2,0,2,3,2,13,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_900 : ∀ q : Fin 25, 2 < 900+q.val → 900+q.val ∉ I900 →
  1 < D900[q.val]! ∧ D900[q.val]! < 900+q.val ∧ D900[q.val]! ∣ 900+q.val := by decide +kernel
theorem cover_local_900 (q : Fin 25) (hp : (900+q.val).Prime) (h2 : 2 < 900+q.val) : 900+q.val ∈ I900 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_900 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I900_sub : I900 ⊆ P0 := by
  intro p hp
  simp only [I900, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact P0_30_sub (by decide +kernel)
  · exact P0_30_sub (by decide +kernel)
  · exact P0_31_sub (by decide +kernel)
theorem cover_900 (q : Fin 25) (hp : (900+q.val).Prime) (h2 : 2 < 900+q.val) : 900+q.val ∈ P0 := I900_sub (cover_local_900 q hp h2)
private def I925 : Finset ℕ := {929,937,941,947}
private def D925 : List ℕ := [5,2,3,2,0,2,7,2,3,2,5,2,0,2,3,2,0,2,23,2,3,2,0,2,13]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_925 : ∀ q : Fin 25, 2 < 925+q.val → 925+q.val ∉ I925 →
  1 < D925[q.val]! ∧ D925[q.val]! < 925+q.val ∧ D925[q.val]! ∣ 925+q.val := by decide +kernel
theorem cover_local_925 (q : Fin 25) (hp : (925+q.val).Prime) (h2 : 2 < 925+q.val) : 925+q.val ∈ I925 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_925 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I925_sub : I925 ⊆ P0 := by
  intro p hp
  simp only [I925, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_31_sub (by decide +kernel)
  · exact P0_31_sub (by decide +kernel)
  · exact P0_31_sub (by decide +kernel)
  · exact P0_31_sub (by decide +kernel)
theorem cover_925 (q : Fin 25) (hp : (925+q.val).Prime) (h2 : 2 < 925+q.val) : 925+q.val ∈ P0 := I925_sub (cover_local_925 q hp h2)
private def I950 : Finset ℕ := {953,967,971}
private def D950 : List ℕ := [2,3,2,0,2,5,2,3,2,7,2,31,2,3,2,5,2,0,2,3,2,0,2,7,2]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_950 : ∀ q : Fin 25, 2 < 950+q.val → 950+q.val ∉ I950 →
  1 < D950[q.val]! ∧ D950[q.val]! < 950+q.val ∧ D950[q.val]! ∣ 950+q.val := by decide +kernel
theorem cover_local_950 (q : Fin 25) (hp : (950+q.val).Prime) (h2 : 2 < 950+q.val) : 950+q.val ∈ I950 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_950 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I950_sub : I950 ⊆ P0 := by
  intro p hp
  simp only [I950, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact P0_32_sub (by decide +kernel)
  · exact P0_32_sub (by decide +kernel)
  · exact P0_32_sub (by decide +kernel)
theorem cover_950 (q : Fin 25) (hp : (950+q.val).Prime) (h2 : 2 < 950+q.val) : 950+q.val ∈ P0 := I950_sub (cover_local_950 q hp h2)
private def I975 : Finset ℕ := {977,983,991,997}
private def D975 : List ℕ := [3,2,0,2,11,2,3,2,0,2,5,2,3,2,23,2,0,2,3,2,5,2,0,2,3]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cover_test_975 : ∀ q : Fin 25, 2 < 975+q.val → 975+q.val ∉ I975 →
  1 < D975[q.val]! ∧ D975[q.val]! < 975+q.val ∧ D975[q.val]! ∣ 975+q.val := by decide +kernel
theorem cover_local_975 (q : Fin 25) (hp : (975+q.val).Prime) (h2 : 2 < 975+q.val) : 975+q.val ∈ I975 := by
  by_contra h
  obtain ⟨hlo,hhi,hd⟩ := cover_test_975 q h2 h
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1 <;> omega
theorem I975_sub : I975 ⊆ P0 := by
  intro p hp
  simp only [I975, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact P0_32_sub (by decide +kernel)
  · exact P0_32_sub (by decide +kernel)
  · exact P0_33_sub (by decide +kernel)
  · exact P0_33_sub (by decide +kernel)
theorem cover_975 (q : Fin 25) (hp : (975+q.val).Prime) (h2 : 2 < 975+q.val) : 975+q.val ∈ P0 := I975_sub (cover_local_975 q hp h2)
end PrimeClosure


namespace PrimeClosure
open Finset ArithmeticFunction
theorem P0_props_all : ∀ q ∈ P0, 2 < q ∧ q ≤ 1000 ∧ q ∣ W0 := by
  intro q hq
  unfold P0 at hq
  simp only [Finset.mem_union] at hq
  rcases hq with (((((((((((((((((((((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16) | h17) | h18) | h19) | h20) | h21) | h22) | h23) | h24) | h25) | h26) | h27) | h28) | h29) | h30) | h31) | h32) | h33)
  · exact P0_0_props q h0
  · exact P0_1_props q h1
  · exact P0_2_props q h2
  · exact P0_3_props q h3
  · exact P0_4_props q h4
  · exact P0_5_props q h5
  · exact P0_6_props q h6
  · exact P0_7_props q h7
  · exact P0_8_props q h8
  · exact P0_9_props q h9
  · exact P0_10_props q h10
  · exact P0_11_props q h11
  · exact P0_12_props q h12
  · exact P0_13_props q h13
  · exact P0_14_props q h14
  · exact P0_15_props q h15
  · exact P0_16_props q h16
  · exact P0_17_props q h17
  · exact P0_18_props q h18
  · exact P0_19_props q h19
  · exact P0_20_props q h20
  · exact P0_21_props q h21
  · exact P0_22_props q h22
  · exact P0_23_props q h23
  · exact P0_24_props q h24
  · exact P0_25_props q h25
  · exact P0_26_props q h26
  · exact P0_27_props q h27
  · exact P0_28_props q h28
  · exact P0_29_props q h29
  · exact P0_30_props q h30
  · exact P0_31_props q h31
  · exact P0_32_props q h32
  · exact P0_33_props q h33
theorem R0_cover_all : ∀ q ∈ P0, (q-1).primeFactors ⊆ insert 2 R0 := by
  intro q hq
  unfold P0 at hq
  simp only [Finset.mem_union] at hq
  rcases hq with (((((((((((((((((((((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16) | h17) | h18) | h19) | h20) | h21) | h22) | h23) | h24) | h25) | h26) | h27) | h28) | h29) | h30) | h31) | h32) | h33)
  · exact P0_0_cover q h0
  · exact P0_1_cover q h1
  · exact P0_2_cover q h2
  · exact P0_3_cover q h3
  · exact P0_4_cover q h4
  · exact P0_5_cover q h5
  · exact P0_6_cover q h6
  · exact P0_7_cover q h7
  · exact P0_8_cover q h8
  · exact P0_9_cover q h9
  · exact P0_10_cover q h10
  · exact P0_11_cover q h11
  · exact P0_12_cover q h12
  · exact P0_13_cover q h13
  · exact P0_14_cover q h14
  · exact P0_15_cover q h15
  · exact P0_16_cover q h16
  · exact P0_17_cover q h17
  · exact P0_18_cover q h18
  · exact P0_19_cover q h19
  · exact P0_20_cover q h20
  · exact P0_21_cover q h21
  · exact P0_22_cover q h22
  · exact P0_23_cover q h23
  · exact P0_24_cover q h24
  · exact P0_25_cover q h25
  · exact P0_26_cover q h26
  · exact P0_27_cover q h27
  · exact P0_28_cover q h28
  · exact P0_29_cover q h29
  · exact P0_30_cover q h30
  · exact P0_31_cover q h31
  · exact P0_32_cover q h32
  · exact P0_33_cover q h33
theorem P0_check_all : ∀ p ∈ P0 \ P1, ∀ r ∈ R0, pow2Mod W0 (fastG p r) 14 ≠ 0 := by
  intro p hp r hr
  obtain ⟨hpT,hpU⟩ := Finset.mem_sdiff.mp hp
  unfold P0 at hpT
  simp only [Finset.mem_union] at hpT
  rcases hpT with (((((((((((((((((((((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14) | h15) | h16) | h17) | h18) | h19) | h20) | h21) | h22) | h23) | h24) | h25) | h26) | h27) | h28) | h29) | h30) | h31) | h32) | h33)
  · exact P0_0_check p h0 hpU r hr
  · exact P0_1_check p h1 hpU r hr
  · exact P0_2_check p h2 hpU r hr
  · exact P0_3_check p h3 hpU r hr
  · exact P0_4_check p h4 hpU r hr
  · exact P0_5_check p h5 hpU r hr
  · exact P0_6_check p h6 hpU r hr
  · exact P0_7_check p h7 hpU r hr
  · exact P0_8_check p h8 hpU r hr
  · exact P0_9_check p h9 hpU r hr
  · exact P0_10_check p h10 hpU r hr
  · exact P0_11_check p h11 hpU r hr
  · exact P0_12_check p h12 hpU r hr
  · exact P0_13_check p h13 hpU r hr
  · exact P0_14_check p h14 hpU r hr
  · exact P0_15_check p h15 hpU r hr
  · exact P0_16_check p h16 hpU r hr
  · exact P0_17_check p h17 hpU r hr
  · exact P0_18_check p h18 hpU r hr
  · exact P0_19_check p h19 hpU r hr
  · exact P0_20_check p h20 hpU r hr
  · exact P0_21_check p h21 hpU r hr
  · exact P0_22_check p h22 hpU r hr
  · exact P0_23_check p h23 hpU r hr
  · exact P0_24_check p h24 hpU r hr
  · exact P0_25_check p h25 hpU r hr
  · exact P0_26_check p h26 hpU r hr
  · exact P0_27_check p h27 hpU r hr
  · exact P0_28_check p h28 hpU r hr
  · exact P0_29_check p h29 hpU r hr
  · exact P0_30_check p h30 hpU r hr
  · exact P0_31_check p h31 hpU r hr
  · exact P0_32_check p h32 hpU r hr
  · exact P0_33_check p h33 hpU r hr
theorem peel_0 {S : Finset ℕ} (hS : S ⊆ P0) (hc : Choices S) : S ⊆ P1 :=
  peel_step hS hc (by decide) P0_props_all R0_cover_all P0_check_all
theorem P1_props_all : ∀ q ∈ P1, 2 < q ∧ q ≤ 1000 ∧ q ∣ W1 := by
  intro q hq
  unfold P1 at hq
  simp only [Finset.mem_union] at hq
  rcases hq with ((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12)
  · exact P1_0_props q h0
  · exact P1_1_props q h1
  · exact P1_2_props q h2
  · exact P1_3_props q h3
  · exact P1_4_props q h4
  · exact P1_5_props q h5
  · exact P1_6_props q h6
  · exact P1_7_props q h7
  · exact P1_8_props q h8
  · exact P1_9_props q h9
  · exact P1_10_props q h10
  · exact P1_11_props q h11
  · exact P1_12_props q h12
theorem R1_cover_all : ∀ q ∈ P1, (q-1).primeFactors ⊆ insert 2 R1 := by
  intro q hq
  unfold P1 at hq
  simp only [Finset.mem_union] at hq
  rcases hq with ((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12)
  · exact P1_0_cover q h0
  · exact P1_1_cover q h1
  · exact P1_2_cover q h2
  · exact P1_3_cover q h3
  · exact P1_4_cover q h4
  · exact P1_5_cover q h5
  · exact P1_6_cover q h6
  · exact P1_7_cover q h7
  · exact P1_8_cover q h8
  · exact P1_9_cover q h9
  · exact P1_10_cover q h10
  · exact P1_11_cover q h11
  · exact P1_12_cover q h12
theorem P1_check_all : ∀ p ∈ P1 \ P2, ∀ r ∈ R1, pow2Mod W1 (fastG p r) 14 ≠ 0 := by
  intro p hp r hr
  obtain ⟨hpT,hpU⟩ := Finset.mem_sdiff.mp hp
  unfold P1 at hpT
  simp only [Finset.mem_union] at hpT
  rcases hpT with ((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12)
  · exact P1_0_check p h0 hpU r hr
  · exact P1_1_check p h1 hpU r hr
  · exact P1_2_check p h2 hpU r hr
  · exact P1_3_check p h3 hpU r hr
  · exact P1_4_check p h4 hpU r hr
  · exact P1_5_check p h5 hpU r hr
  · exact P1_6_check p h6 hpU r hr
  · exact P1_7_check p h7 hpU r hr
  · exact P1_8_check p h8 hpU r hr
  · exact P1_9_check p h9 hpU r hr
  · exact P1_10_check p h10 hpU r hr
  · exact P1_11_check p h11 hpU r hr
  · exact P1_12_check p h12 hpU r hr
theorem peel_1 {S : Finset ℕ} (hS : S ⊆ P1) (hc : Choices S) : S ⊆ P2 :=
  peel_step hS hc (by decide) P1_props_all R1_cover_all P1_check_all
theorem P2_props_all : ∀ q ∈ P2, 2 < q ∧ q ≤ 1000 ∧ q ∣ W2 := by
  intro q hq
  unfold P2 at hq
  simp only [Finset.mem_union] at hq
  rcases hq with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
  · exact P2_0_props q h0
  · exact P2_1_props q h1
  · exact P2_2_props q h2
  · exact P2_3_props q h3
  · exact P2_4_props q h4
  · exact P2_5_props q h5
  · exact P2_6_props q h6
  · exact P2_7_props q h7
theorem R2_cover_all : ∀ q ∈ P2, (q-1).primeFactors ⊆ insert 2 R2 := by
  intro q hq
  unfold P2 at hq
  simp only [Finset.mem_union] at hq
  rcases hq with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
  · exact P2_0_cover q h0
  · exact P2_1_cover q h1
  · exact P2_2_cover q h2
  · exact P2_3_cover q h3
  · exact P2_4_cover q h4
  · exact P2_5_cover q h5
  · exact P2_6_cover q h6
  · exact P2_7_cover q h7
theorem P2_check_all : ∀ p ∈ P2 \ P3, ∀ r ∈ R2, pow2Mod W2 (fastG p r) 14 ≠ 0 := by
  intro p hp r hr
  obtain ⟨hpT,hpU⟩ := Finset.mem_sdiff.mp hp
  unfold P2 at hpT
  simp only [Finset.mem_union] at hpT
  rcases hpT with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
  · exact P2_0_check p h0 hpU r hr
  · exact P2_1_check p h1 hpU r hr
  · exact P2_2_check p h2 hpU r hr
  · exact P2_3_check p h3 hpU r hr
  · exact P2_4_check p h4 hpU r hr
  · exact P2_5_check p h5 hpU r hr
  · exact P2_6_check p h6 hpU r hr
  · exact P2_7_check p h7 hpU r hr
theorem peel_2 {S : Finset ℕ} (hS : S ⊆ P2) (hc : Choices S) : S ⊆ P3 :=
  peel_step hS hc (by decide) P2_props_all R2_cover_all P2_check_all
theorem P3_props_all : ∀ q ∈ P3, 2 < q ∧ q ≤ 1000 ∧ q ∣ W3 := by
  intro q hq
  unfold P3 at hq
  simp only [Finset.mem_union] at hq
  rcases hq with ((h0 | h1) | h2)
  · exact P3_0_props q h0
  · exact P3_1_props q h1
  · exact P3_2_props q h2
theorem R3_cover_all : ∀ q ∈ P3, (q-1).primeFactors ⊆ insert 2 R3 := by
  intro q hq
  unfold P3 at hq
  simp only [Finset.mem_union] at hq
  rcases hq with ((h0 | h1) | h2)
  · exact P3_0_cover q h0
  · exact P3_1_cover q h1
  · exact P3_2_cover q h2
theorem P3_check_all : ∀ p ∈ P3 \ P4, ∀ r ∈ R3, pow2Mod W3 (fastG p r) 14 ≠ 0 := by
  intro p hp r hr
  obtain ⟨hpT,hpU⟩ := Finset.mem_sdiff.mp hp
  unfold P3 at hpT
  simp only [Finset.mem_union] at hpT
  rcases hpT with ((h0 | h1) | h2)
  · exact P3_0_check p h0 hpU r hr
  · exact P3_1_check p h1 hpU r hr
  · exact P3_2_check p h2 hpU r hr
theorem peel_3 {S : Finset ℕ} (hS : S ⊆ P3) (hc : Choices S) : S ⊆ P4 :=
  peel_step hS hc (by decide) P3_props_all R3_cover_all P3_check_all
theorem P4_props_all : ∀ q ∈ P4, 2 < q ∧ q ≤ 1000 ∧ q ∣ W4 := P4_0_props
theorem R4_cover_all : ∀ q ∈ P4, (q-1).primeFactors ⊆ insert 2 R4 := P4_0_cover
theorem P4_check_all : ∀ p ∈ P4 \ P5, ∀ r ∈ R4, pow2Mod W4 (fastG p r) 14 ≠ 0 := by
  intro p hp r hr
  obtain ⟨hpT,hpU⟩ := Finset.mem_sdiff.mp hp
  exact P4_0_check p hpT hpU r hr
theorem peel_4 {S : Finset ℕ} (hS : S ⊆ P4) (hc : Choices S) : S ⊆ P5 :=
  peel_step hS hc (by decide) P4_props_all R4_cover_all P4_check_all

theorem cover_interval (s : ℕ) (h : ∀ q : Fin 25, (s+q.val).Prime → 2 < s+q.val → s+q.val ∈ P0)
    {p : ℕ} (hlo : s ≤ p) (hhi : p < s+25) (hp : p.Prime) (hp2 : 2 < p) : p ∈ P0 := by
  let i : Fin 25 := ⟨p-s,by omega⟩
  have he : s+i.val=p := by dsimp [i]; omega
  rw [← he] at hp hp2 ⊢
  exact h i hp hp2

theorem all_primes_bounded_mem {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hB : p ≤ 1000) : p ∈ P0 := by
  by_cases h0 : p < 25
  · exact cover_interval 0 cover_0 (by omega) (by omega) hp hp2
  by_cases h25 : p < 50
  · exact cover_interval 25 cover_25 (by omega) (by omega) hp hp2
  by_cases h50 : p < 75
  · exact cover_interval 50 cover_50 (by omega) (by omega) hp hp2
  by_cases h75 : p < 100
  · exact cover_interval 75 cover_75 (by omega) (by omega) hp hp2
  by_cases h100 : p < 125
  · exact cover_interval 100 cover_100 (by omega) (by omega) hp hp2
  by_cases h125 : p < 150
  · exact cover_interval 125 cover_125 (by omega) (by omega) hp hp2
  by_cases h150 : p < 175
  · exact cover_interval 150 cover_150 (by omega) (by omega) hp hp2
  by_cases h175 : p < 200
  · exact cover_interval 175 cover_175 (by omega) (by omega) hp hp2
  by_cases h200 : p < 225
  · exact cover_interval 200 cover_200 (by omega) (by omega) hp hp2
  by_cases h225 : p < 250
  · exact cover_interval 225 cover_225 (by omega) (by omega) hp hp2
  by_cases h250 : p < 275
  · exact cover_interval 250 cover_250 (by omega) (by omega) hp hp2
  by_cases h275 : p < 300
  · exact cover_interval 275 cover_275 (by omega) (by omega) hp hp2
  by_cases h300 : p < 325
  · exact cover_interval 300 cover_300 (by omega) (by omega) hp hp2
  by_cases h325 : p < 350
  · exact cover_interval 325 cover_325 (by omega) (by omega) hp hp2
  by_cases h350 : p < 375
  · exact cover_interval 350 cover_350 (by omega) (by omega) hp hp2
  by_cases h375 : p < 400
  · exact cover_interval 375 cover_375 (by omega) (by omega) hp hp2
  by_cases h400 : p < 425
  · exact cover_interval 400 cover_400 (by omega) (by omega) hp hp2
  by_cases h425 : p < 450
  · exact cover_interval 425 cover_425 (by omega) (by omega) hp hp2
  by_cases h450 : p < 475
  · exact cover_interval 450 cover_450 (by omega) (by omega) hp hp2
  by_cases h475 : p < 500
  · exact cover_interval 475 cover_475 (by omega) (by omega) hp hp2
  by_cases h500 : p < 525
  · exact cover_interval 500 cover_500 (by omega) (by omega) hp hp2
  by_cases h525 : p < 550
  · exact cover_interval 525 cover_525 (by omega) (by omega) hp hp2
  by_cases h550 : p < 575
  · exact cover_interval 550 cover_550 (by omega) (by omega) hp hp2
  by_cases h575 : p < 600
  · exact cover_interval 575 cover_575 (by omega) (by omega) hp hp2
  by_cases h600 : p < 625
  · exact cover_interval 600 cover_600 (by omega) (by omega) hp hp2
  by_cases h625 : p < 650
  · exact cover_interval 625 cover_625 (by omega) (by omega) hp hp2
  by_cases h650 : p < 675
  · exact cover_interval 650 cover_650 (by omega) (by omega) hp hp2
  by_cases h675 : p < 700
  · exact cover_interval 675 cover_675 (by omega) (by omega) hp hp2
  by_cases h700 : p < 725
  · exact cover_interval 700 cover_700 (by omega) (by omega) hp hp2
  by_cases h725 : p < 750
  · exact cover_interval 725 cover_725 (by omega) (by omega) hp hp2
  by_cases h750 : p < 775
  · exact cover_interval 750 cover_750 (by omega) (by omega) hp hp2
  by_cases h775 : p < 800
  · exact cover_interval 775 cover_775 (by omega) (by omega) hp hp2
  by_cases h800 : p < 825
  · exact cover_interval 800 cover_800 (by omega) (by omega) hp hp2
  by_cases h825 : p < 850
  · exact cover_interval 825 cover_825 (by omega) (by omega) hp hp2
  by_cases h850 : p < 875
  · exact cover_interval 850 cover_850 (by omega) (by omega) hp hp2
  by_cases h875 : p < 900
  · exact cover_interval 875 cover_875 (by omega) (by omega) hp hp2
  by_cases h900 : p < 925
  · exact cover_interval 900 cover_900 (by omega) (by omega) hp hp2
  by_cases h925 : p < 950
  · exact cover_interval 925 cover_925 (by omega) (by omega) hp hp2
  by_cases h950 : p < 975
  · exact cover_interval 950 cover_950 (by omega) (by omega) hp hp2
  by_cases h975 : p < 1000
  · exact cover_interval 975 cover_975 (by omega) (by omega) hp hp2
  have h : p = 1000 := by omega
  have hd : 2 ∣ p := by rw [h]; decide
  rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega

theorem no_closed_support_below_1000 {S : Finset ℕ}
    (hn : S.Nonempty) (hp : ∀ p ∈ S, p.Prime ∧ 2 < p) (hB : ∀ p ∈ S, p ≤ 1000)
    (hc : Choices S) : False := by
  have h0 : S ⊆ P0 := fun p hpS => all_primes_bounded_mem (hp p hpS).1 (hp p hpS).2 (hB p hpS)
  have h1 := peel_0 h0 hc
  have h2 := peel_1 h1 hc
  have h3 := peel_2 h2 hc
  have h4 := peel_3 h3 hc
  have h5 := peel_4 h4 hc
  obtain ⟨p,hpS⟩ := hn
  simpa [P5] using h5 hpS

theorem large_prime_of_odd_term {k : ℕ}
    (hk : 0 < k ∧ (sigma 1 k).primeFactors ⊆ k.primeFactors) (ho : Odd k) (hgt : 1 < k)
    (hev : ∀ p, Even (k.factorization p)) :
    ∃ p ∈ k.primeFactors, 1000 < p := by
  by_contra! hb
  have hn := Nat.nonempty_primeFactors.mpr hgt
  have hp : ∀ p ∈ k.primeFactors, p.Prime ∧ 2 < p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpodd := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨a,ha⟩ := hpodd
    have := hprime.two_le
    exact ⟨hprime,by omega⟩
  exact no_closed_support_below_1000 hn hp hb (normalized_choices hk hev)

end PrimeClosure


namespace OMA.R_oeis_a105402_R1_H2_R1_H2_R2
open OMA.S_oeis_a105402

def H1 : Prop := ∀ k : ℕ, IsTerm k → Odd k → (∀ p, Even (k.factorization p)) →
  k.primeFactors.card = 3 → (∃ p ∈ k.primeFactors, 1000 < p) → False

def H2 : Prop := ∀ k : ℕ, IsTerm k → Odd k → (∀ p, Even (k.factorization p)) →
  4 ≤ k.primeFactors.card → (∃ p ∈ k.primeFactors, 1000 < p) → False

theorem main : H1 → H2 → OMA.R_oeis_a105402_R1_H2_R1.H2 := by
  intro h1 h2 k hk ho hev hc
  have hn : k.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hgt := Nat.nonempty_primeFactors.mp hn
  have hp := PrimeClosure.large_prime_of_odd_term hk ho hgt hev
  by_cases he : k.primeFactors.card = 3
  · exact h1 k hk ho hev he hp
  · exact h2 k hk ho hev (by omega) hp

end OMA.R_oeis_a105402_R1_H2_R1_H2_R2

