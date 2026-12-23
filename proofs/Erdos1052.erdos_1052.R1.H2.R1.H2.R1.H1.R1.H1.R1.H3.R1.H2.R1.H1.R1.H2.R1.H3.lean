import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Bound the F6 valuation by counting signed-order markers in the repeated support. -/

open Finset

namespace Erdos1052F6Valuation

/-- The ternary supply permits at most one simple marker and forces the extra prime to repeat. -/
private def TernarySupply : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), n ≠ 0 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z) → 3 ∣ n →
    n.factorization 3 = 1 ∧
    (∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n) ∧
    (∀ r s : ℕ, r.Prime → r ≠ 2 → r ∣ n → r % 3 = 2 → r ∉ S →
      s.Prime → s ≠ 2 → s ∣ n → s % 3 = 2 → s ∉ S → r = s) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → 11 * 113 ∣ q + 1 → q ∈ S)

/-- Odd-prime LTE strips the inherited prime. The remaining factor gives a marker of full signed order. -/
private def LayerMarker : Prop :=
  ∀ x l j : ℕ, 1 < x → x % 3 = 1 → l.Prime → l ≠ 2 → l % 3 = 2 →
    l ∣ x + 1 →
    let C := (x ^ (l ^ (j + 1)) + 1) / (x ^ (l ^ j) + 1)
    C.factorization l = 1 ∧
      ∃ r : ℕ, r.Prime ∧ r ∣ C / l ∧ r ∣ x ^ (l ^ (j + 1)) + 1 ∧
        r % 3 = 2 ∧ orderOf (x : ZMod r) = 2 * l ^ (j + 1) ∧
        2 * l ^ (j + 1) < r

/-- Primality and modular certificates at the F6 anchor and the third layer. -/
private def ThirdLayerCertificate : Prop :=
  let l : ℕ := 67280421310721
  let d := 64 * l ^ 3
  let q : ℕ := 2105085968878237992762993515514981726273215233
  l.Prime ∧ l % 3 = 2 ∧ l ∣ 2 ^ 64 + 1 ∧ q.Prime ∧
    Nat.ModEq q (2 ^ d) (q - 1) ∧ q % 3 = 1 ∧ 11 * 113 ∣ q + 1

/-- Count the disjoint repeated primes, allowing one missing marker. -/
private def RepeatedSupportCount : Prop :=
  ∀ M U E S : Finset ℕ, (M \ S).card ≤ 1 → U ⊆ S → E ⊆ S →
    Disjoint U E → Disjoint M U → Disjoint M E →
    M.card + U.card + E.card ≤ S.card + 1

private lemma ternary_supply : TernarySupply := by
  intro n S hn hbal hS hmin hthree
  have shift (p : ℕ) (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem _ hp
  have single {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hpS : p ∉ S) :
      n.factorization p = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hlo := one_le_padicValNat_of_dvd (p := p) hn hpn
    have hn2 : ¬p ^ 2 ∣ n := fun hd => hpS ((hS p).mpr ⟨hp, hp2, hd⟩)
    rw [padicValNat_dvd_iff_le hn] at hn2
    rw [Nat.factorization_def n hp]
    omega
  have h3S : 3 ∉ S := fun hm => by have := hmin 3 hm; omega
  have h3Single : n.factorization 3 = 1 := single (by decide) (by decide) hthree h3S
  have noNine : ¬9 ∣ 2 * n := by
    intro hd
    have hnine : 3 ^ 2 ∣ n :=
      (by norm_num : Nat.Coprime 9 2).dvd_of_dvd_mul_left hd
    exact h3S ((hS 3).mpr ⟨by decide, by decide, hnine⟩)
  have unique (r s : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n)
      (hr3 : r % 3 = 2) (hrS : r ∉ S)
      (hs : s.Prime) (hs2 : s ≠ 2) (hsn : s ∣ n) (hs3 : s % 3 = 2) (hsS : s ∉ S) :
      r = s := by
    by_contra hne
    let f := fun p : ℕ => 1 + p ^ n.factorization p
    have hsub : {r, s} ⊆ n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn⟩
      · exact Nat.mem_primeFactors.mpr ⟨hs, hsn, hn⟩
    have hprod := Finset.prod_dvd_prod_of_subset _ _ f hsub
    rw [Finset.prod_pair hne, hbal] at hprod
    apply noNine
    apply dvd_trans _ hprod
    have hrd : 3 ∣ f r := by
      dsimp [f]
      rw [single hr hr2 hrn hrS, pow_one]
      omega
    have hsd : 3 ∣ f s := by
      dsimp [f]
      rw [single hs hs2 hsn hsS, pow_one]
      omega
    exact Nat.mul_dvd_mul hrd hsd
  refine ⟨h3Single, shift, unique, ?_⟩
  intro q hq hq2 hqn hqd
  by_contra hqS
  have hshift := shift q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn⟩)
  rw [single hq hq2 hqn hqS, pow_one, Nat.add_comm] at hshift
  have eleven : 11 ∣ n :=
    (by norm_num : Nat.Coprime 11 2).dvd_of_dvd_mul_left
      ((dvd_mul_right 11 113).trans (hqd.trans hshift))
  have oneThirteen : 113 ∣ n :=
    (by norm_num : Nat.Coprime 113 2).dvd_of_dvd_mul_left
      ((dvd_mul_left 113 11).trans (hqd.trans hshift))
  have h11 : 11 ∉ S := fun hm => by have := hmin 11 hm; omega
  have h113 : 113 ∉ S := fun hm => by have := hmin 113 hm; omega
  exact (by decide : (11 : ℕ) ≠ 113)
    (unique 11 113 (by norm_num) (by decide) eleven (by decide) h11
      (by norm_num) (by decide) oneThirteen (by decide) h113)

private lemma prime_two_mod_three_dvd {a : ℕ} (ha : a % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a ∧ r % 3 = 2 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    by_cases hres : p % 3 = 2
    · exact ⟨p, hp, hpa, hres⟩
    have he : p * (a / p) = a := Nat.mul_div_cancel' hpa
    have hmod := congrArg (· % 3) he
    rw [Nat.mul_mod, ha] at hmod
    have hp3 : p % 3 = 1 := by
      have hlt := Nat.mod_lt p (by decide : 0 < 3)
      by_contra h
      have hz : p % 3 = 0 := by omega
      simp [hz] at hmod
    have hquot : (a / p) % 3 = 2 := by simpa [hp3] using hmod
    have hlt := Nat.div_lt_self (show 0 < a by omega) hp.one_lt
    obtain ⟨r, hr, hrd, hr3⟩ := ih (a / p) hlt hquot
    exact ⟨r, hr, hrd.trans (Nat.div_dvd_of_dvd hpa), hr3⟩

private lemma alternating_sum {y l C : ℕ} (hl : Odd l)
    (hC : C * (y + 1) = y ^ l + 1) :
    (C : ℤ) = ∑ i ∈ range l, (-(y : ℤ)) ^ i := by
  have hg := geom_sum_mul (-(y : ℤ)) l
  rw [hl.neg_pow] at hg
  have hZ : (C : ℤ) * ((y : ℤ) + 1) = (y : ℤ) ^ l + 1 := by exact_mod_cast hC
  have he : (C : ℤ) * ((y : ℤ) + 1) =
      (∑ i ∈ range l, (-(y : ℤ)) ^ i) * ((y : ℤ) + 1) := by nlinarith only [hg, hZ]
  exact mul_right_cancel₀ (by positivity) he

private lemma layer_cast_at_neg_one {p y l C : ℕ}
    (hsum : (C : ℤ) = ∑ i ∈ range l, (-(y : ℤ)) ^ i)
    (hy : (y : ZMod p) = -1) : (C : ZMod p) = (l : ZMod p) := by
  have he := congrArg (Int.castRingHom (ZMod p)) hsum
  simpa [hy] using he

private lemma signed_order {r l j : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hl : l.Prime)
    {z : ZMod r} (htop : z ^ (l ^ (j + 1)) = -1)
    (hprev : z ^ (l ^ j) ≠ -1) : orderOf z = 2 * l ^ (j + 1) := by
  have : Fact r.Prime := ⟨hr⟩
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact h)))
  have hsign : (-1 : ZMod r) ≠ 1 := by
    intro h
    apply htwo
    calc
      (2 : ZMod r) = 1 + 1 := by norm_num
      _ = 1 + (-1) := congrArg (1 + ·) h.symm
      _ = 0 := add_neg_cancel 1
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos (by decide) (pow_pos hl.pos _))
  · rw [mul_comm 2, pow_mul, htop]
    simp
  intro p hp hpd
  rcases hp.dvd_mul.mp hpd with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), htop]
    exact hsign
  · have he := (Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow h)
    subst p
    rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hl.pos, mul_comm 2, pow_mul]
    intro hsq
    rcases sq_eq_one_iff.mp (by simpa only [sq] using hsq : (z ^ (l ^ j)) ^ 2 = 1) with h1 | hm
    · apply hsign
      rw [pow_succ, pow_mul, h1, one_pow] at htop
      exact htop.symm
    · exact hprev hm

private lemma layer_marker : LayerMarker := by
  intro x l j hx hx3 hl hl2 hl3 hld
  dsimp only
  have : Fact l.Prime := ⟨hl⟩
  let y := x ^ (l ^ j)
  let C := (y ^ l + 1) / (y + 1)
  have hlo := hl.odd_of_ne_two hl2
  have hyld : l ∣ y + 1 := hld.trans (by
    simpa [y] using (hlo.pow : Odd (l ^ j)).nat_add_dvd_pow_add_pow x 1)
  have hC : C * (y + 1) = y ^ l + 1 := by
    exact Nat.div_mul_cancel (by simpa using hlo.nat_add_dvd_pow_add_pow y 1)
  have hC0 : C ≠ 0 := by
    intro hz
    simp [hz] at hC
  have hb : ¬ l ∣ y := by
    intro hd
    exact hl.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hyld)
  have hval := padicValNat.pow_add_pow hlo hyld hb hlo
  rw [one_pow, padicValNat_self, ← hC, padicValNat.mul hC0 (by positivity)] at hval
  have hvalC : padicValNat l C = 1 := by omega
  have hLC : l ∣ C := dvd_of_one_le_padicValNat (by omega)
  have hsum := alternating_sum hlo hC
  have hy3 : (y : ZMod 3) = 1 := by
    have hxZ : (x : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' x 1 3).mpr (by simpa using hx3)
    simp [y, hxZ]
  have hC3 : C % 3 = 1 := by
    have hm := congrArg (Nat.castRingHom (ZMod 3)) hC
    simp [hy3] at hm
    have he : (C : ZMod 3) = 1 := mul_right_cancel₀ (by decide : (1 + 1 : ZMod 3) ≠ 0)
      (by simpa using hm)
    simpa using (ZMod.natCast_eq_natCast_iff' C 1 3).mp he
  have hB3 : (C / l) % 3 = 2 := by
    have he := congrArg (· % 3) (Nat.mul_div_cancel' hLC)
    rw [Nat.mul_mod, hl3, hC3] at he
    have hbnd := Nat.mod_lt (C / l) (by decide : 0 < 3)
    omega
  obtain ⟨r, hr, hrB, hr3⟩ := prime_two_mod_three_dvd hB3
  have hrC := hrB.trans (Nat.div_dvd_of_dvd hLC)
  have hrl : r ≠ l := by
    intro he
    subst r
    have hd : l ^ 2 ∣ C := by
      rw [pow_two, ← Nat.mul_div_cancel' hLC]
      exact Nat.mul_dvd_mul_left _ hrB
    have := (padicValNat_dvd_iff_le hC0).mp hd
    omega
  have hrd : r ∣ y ^ l + 1 := hC ▸ hrC.trans (dvd_mul_right C (y + 1))
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    by_cases hye : 2 ∣ y
    · exact (by decide : ¬ (2 : ℕ) ∣ 1)
        ((Nat.dvd_add_iff_right (dvd_pow hye hl.ne_zero)).mpr hrd)
    · have hyZ : (y : ZMod 2) = -1 := by
        have hy1 : (y : ZMod 2) = 1 :=
          (ZMod.natCast_eq_natCast_iff' y 1 2).mpr (by omega)
        rw [hy1]
        decide
      have hcz := (ZMod.natCast_eq_zero_iff C 2).mpr hrC
      rw [layer_cast_at_neg_one hsum hyZ, ZMod.natCast_eq_zero_iff] at hcz
      exact hl2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp hcz).symm
  have : Fact r.Prime := ⟨hr⟩
  have htop : (x : ZMod r) ^ (l ^ (j + 1)) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hrd
    push_cast at hz
    rw [pow_succ, pow_mul]
    exact eq_neg_of_add_eq_zero_left (by simpa only [y, Nat.cast_pow] using hz)
  have hprev : (x : ZMod r) ^ (l ^ j) ≠ -1 := by
    intro hy
    have hcz := (ZMod.natCast_eq_zero_iff C r).mpr hrC
    rw [layer_cast_at_neg_one hsum (by simpa only [y, Nat.cast_pow] using hy),
      ZMod.natCast_eq_zero_iff] at hcz
    exact hrl ((Nat.prime_dvd_prime_iff_eq hr hl).mp hcz)
  have horder := signed_order hr hr2 hl htop hprev
  have hx0 : (x : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ hl.ne_zero)] at htop
    exact neg_ne_zero.mpr one_ne_zero htop.symm
  have hdvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  rw [horder] at hdvd
  have hbound := Nat.le_of_dvd (show 0 < r - 1 by have := hr.two_le; omega) hdvd
  rw [show x ^ (l ^ (j + 1)) = y ^ l by rw [pow_succ, pow_mul]]
  exact ⟨by rw [Nat.factorization_def C hl, hvalC], r, hr, hrB, hrd, hr3, horder, by omega⟩

-- Radix-16 modular powering from the merged finite search certificates.
private def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, a, e => (modPower m f a (e / 16)) ^ 16 * a ^ (e % 16) % m

private lemma modPower_eq (m : ℕ) : ∀ f a e : ℕ, e < 16 ^ f → modPower m f a e = a ^ e % m
  | 0, a, e, h => by
    have he : e = 0 := by simpa using h
    rw [he, pow_zero]
    rfl
  | f + 1, a, e, h => by
    have hlt : e / 16 < 16 ^ f := by
      rw [pow_succ] at h
      omega
    unfold modPower
    rw [modPower_eq m f a (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private lemma order_of_third_layer {p l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hl : l.Prime) (hsign : (2 : ZMod p) ^ (64 * l ^ 3) = -1)
    (hprev : (2 : ZMod p) ^ (64 * l ^ 2) ≠ -1) :
    orderOf (2 : ZMod p) = 128 * l ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact h)))
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply htwo
    calc
      (2 : ZMod p) = 1 + 1 := by norm_num
      _ = 1 + (-1) := congrArg (1 + ·) h.symm
      _ = 0 := add_neg_cancel 1
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos (by decide) (pow_pos hl.pos _))
  · rw [show 128 * l ^ 3 = (64 * l ^ 3) * 2 by ring, pow_mul, hsign]
    simp
  intro r hr hrd
  rcases hr.dvd_mul.mp hrd with h | h
  · have h128 : 128 = (2 : ℕ) ^ 7 := by norm_num
    have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      (hr.dvd_of_dvd_pow (h128 ▸ h))
    subst r
    rw [show 128 * l ^ 3 = (64 * l ^ 3) * 2 by ring, Nat.mul_div_cancel _ (by decide), hsign]
    exact hneg
  · have he := (Nat.prime_dvd_prime_iff_eq hr hl).mp (hr.dvd_of_dvd_pow h)
    subst r
    rw [show 128 * l ^ 3 = (128 * l ^ 2) * l by ring,
      Nat.mul_div_cancel _ hl.pos, show 128 * l ^ 2 = (64 * l ^ 2) * 2 by ring, pow_mul]
    intro hsq
    rcases sq_eq_one_iff.mp (by simpa only [sq] using hsq :
      ((2 : ZMod p) ^ (64 * l ^ 2)) ^ 2 = 1) with h1 | hm
    · apply hneg
      rw [show 64 * l ^ 3 = (64 * l ^ 2) * l by ring, pow_mul, h1, one_pow] at hsign
      exact hsign.symm
    · exact hprev hm

private lemma third_layer_certificate : ThirdLayerCertificate := by
  let l : ℕ := 67280421310721
  let q : ℕ := 2105085968878237992762993515514981726273215233
  let b : ℕ := 145173339473145177606693809411018816192646258
  have hl : l.Prime :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.prime_67280421310721
  have hq0 : q ≠ 0 := by norm_num [q]
  have hqmod : Nat.ModEq q (2 ^ (64 * l ^ 3)) (q - 1) := by
    have hr : modPower q 36 2 (64 * l ^ 3) = (q - 1) % q := by
      dsimp only [q, l]
      decide +kernel
    rw [modPower_eq q 36 2 _ (by norm_num [l])] at hr
    exact hr
  have hsign : (2 : ZMod q) ^ (64 * l ^ 3) = -1 := by
    have he := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr hqmod
    rw [Nat.cast_pow, Nat.cast_ofNat] at he
    have hc : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
      rw [← Nat.cast_one (R := ZMod q), ← Nat.cast_add,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0), ZMod.natCast_self]
    exact he.trans (eq_neg_of_add_eq_zero_left hc)
  have hprev : (2 : ZMod q) ^ (64 * l ^ 2) = (b : ZMod q) := by
    have hr : modPower q 25 2 (64 * l ^ 2) = b % q := by
      dsimp only [q, l, b]
      decide +kernel
    rw [modPower_eq q 25 2 _ (by norm_num [l])] at hr
    have he := (ZMod.natCast_eq_natCast_iff' (2 ^ (64 * l ^ 2)) b q).mpr hr
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using he
  have hGcd : q.gcd (b + 1) = 1 := by norm_num [q, b]
  have hq : q.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by norm_num [q], ?_⟩
    intro m hm hms hmq
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hpq := hpm.trans hmq
    have hps := (Nat.le_of_dvd (show 0 < m by omega) hpm).trans hms
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      exact (by norm_num [q] : ¬2 ∣ q) hpq
    have : Fact p.Prime := ⟨hp⟩
    let f := ZMod.castHom hpq (ZMod p)
    have hsignp : (2 : ZMod p) ^ (64 * l ^ 3) = -1 := by
      have he := congrArg f hsign
      simpa only [map_pow, map_ofNat, map_neg, map_one] using he
    have hprevp : (2 : ZMod p) ^ (64 * l ^ 2) ≠ -1 := by
      intro he
      have hc : (2 : ZMod p) ^ (64 * l ^ 2) = (b : ZMod p) := by
        have hpv := congrArg f hprev
        simpa only [map_pow, map_ofNat, map_natCast] using hpv
      have hz : ((b + 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, ← hc, he, neg_add_cancel]
      have hg := Nat.dvd_gcd hpq ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      rw [hGcd] at hg
      exact hp.not_dvd_one hg
    have ho := order_of_third_layer hp hp2 hl hsignp hprevp
    have hne : (2 : ZMod p) ≠ 0 := by
      intro he
      rw [he, zero_pow (Nat.mul_pos (by decide) (pow_pos hl.pos _)).ne'] at hsignp
      exact neg_ne_zero.mpr one_ne_zero hsignp.symm
    have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
    rw [ho] at hd
    have hlow := Nat.le_of_dvd (show 0 < p - 1 by have := hp.two_le; omega) hd
    have hsqrt : q.sqrt < 128 * l ^ 3 + 1 := Nat.sqrt_lt'.mpr (by norm_num [q, l])
    omega
  exact ⟨hl, by norm_num [l], by norm_num [l], hq, hqmod, by norm_num [q], by norm_num [q]⟩

private lemma repeated_support_count : RepeatedSupportCount := by
  intro M U E S hmissing hU hE hUE hMU hME
  have hi : Disjoint (M ∩ S) U := hMU.mono_left Finset.inter_subset_left
  have he : Disjoint ((M ∩ S) ∪ U) E := by
    rw [Finset.disjoint_union_left]
    exact ⟨hME.mono_left Finset.inter_subset_left, hUE⟩
  have hsub : (M ∩ S) ∪ U ∪ E ⊆ S :=
    Finset.union_subset (Finset.union_subset Finset.inter_subset_right hU) hE
  have hcap := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint he, Finset.card_union_of_disjoint hi] at hcap
  have hparts := Finset.card_sdiff_add_card_inter M S
  omega

private lemma oddPrime_dvd_of_dvd_twice {r n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (h : r ∣ 2 * n) : r ∣ n := by
  exact (hr.dvd_mul.mp h).resolve_left
    (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd))

private lemma binary_shift {a d r : ℕ} (h : r ∣ 2 ^ d + 1)
    (ha : d ∣ a) (hod : Odd (a / d)) : r ∣ 1 + 2 ^ a := by
  have hpow := hod.nat_add_dvd_pow_add_pow (2 ^ d) 1
  rw [← pow_mul, Nat.mul_div_cancel' ha, one_pow] at hpow
  exact h.trans (by simpa [Nat.add_comm] using hpow)

private lemma valuation_bound :
    TernarySupply → LayerMarker → ThirdLayerCertificate → RepeatedSupportCount →
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro ledger layers cert count n hn S hS hmin hphase h3 _ hcap p hp hpS hsmallS hlS
  let a := padicValNat 2 n
  let l : ℕ := 67280421310721
  let q : ℕ := 2105085968878237992762993515514981726273215233
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hl, hl3, hlbase, hq, hqmod, hq3, hqshift⟩ := cert
  have : Fact l.Prime := ⟨hl⟩
  have ha : 64 * (a / 64) = a := Nat.mul_div_cancel' (by omega)
  have hm : (a / 64) % 2 = 1 := by omega
  have hm0 : a / 64 ≠ 0 := by omega
  change padicValNat l (a / 64) ≤ 15
  by_contra! hval
  have h16 : l ^ 16 ∣ a / 64 := (padicValNat_dvd_iff_le hm0).mpr hval
  obtain ⟨_, hshifts, hone, hextra⟩ := ledger n S hn0
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn) hS hmin h3
  have h2n : 2 ∣ n := by
    exact dvd_of_one_le_padicValNat (p := 2) (n := n) (by change 1 ≤ a; omega)
  have hbinary : 1 + 2 ^ a ∣ 2 * n := by
    simpa only [Nat.factorization_def n Nat.prime_two] using
      hshifts 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩)
  have support (r j : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hj : j ≤ 16)
      (hd : r ∣ 2 ^ (64 * l ^ j) + 1) : r ∣ n := by
    have hjd : l ^ j ∣ a / 64 := (pow_dvd_pow l hj).trans h16
    have had : 64 * l ^ j ∣ a := by
      rw [← ha]
      exact Nat.mul_dvd_mul_left _ hjd
    have hodd : Odd (a / (64 * l ^ j)) := by
      have heq : l ^ j * (a / (64 * l ^ j)) = a / 64 := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 64)
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' had, ha]
      have hoddm : Odd (a / 64) := Nat.odd_iff.mpr hm
      rw [← heq, Nat.odd_mul] at hoddm
      exact hoddm.2
    exact oddPrime_dvd_of_dvd_twice hr hr2
      ((binary_shift hd had hodd).trans hbinary)
  have markers (i : Fin 16) :
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ n ∧ r % 3 = 2 ∧
        orderOf ((2 ^ (64 : ℕ) : ℕ) : ZMod r) = 2 * l ^ (i.val + 1) ∧ l < r := by
    obtain ⟨_, r, hr, _, hd, hr3, horder, hbound⟩ :=
      layers (2 ^ 64) l i.val (by norm_num) (by norm_num) hl
        (by change 67280421310721 ≠ 2; norm_num) hl3 hlbase
    have hlarge : l < r := by
      have hel : l ≤ l ^ (i.val + 1) := by
        simpa using (Nat.pow_le_pow_right hl.pos (show 1 ≤ i.val + 1 by omega))
      omega
    have hr2 : r ≠ 2 := by change 67280421310721 < r at hlarge; omega
    have hdn : r ∣ n := support r (i.val + 1) hr hr2 (by omega)
      (by simpa only [pow_mul] using hd)
    exact ⟨r, hr, hr2, hdn, hr3, horder, hlarge⟩
  choose r hr hr2 hrn hr3 horder hlarge using markers
  have hinj : Function.Injective r := by
    intro i j hij
    apply Fin.ext
    have he : 2 * l ^ (i.val + 1) = 2 * l ^ (j.val + 1) := by
      rw [← horder i, ← horder j, hij]
    have he' : l ^ (i.val + 1) = l ^ (j.val + 1) := by omega
    have := (pow_right_strictMono₀ hl.one_lt).injective he'
    omega
  have hq2 : q ≠ 2 := by change 2105085968878237992762993515514981726273215233 ≠ 2; norm_num
  have hqd : q ∣ 2 ^ (64 * l ^ 3) + 1 := by
    have he := hqmod.add_right 1
    have hqpos : 0 < q := hq.pos
    rw [Nat.sub_add_cancel hqpos] at he
    exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hqS : q ∈ S := hextra q hq hq2 (support q 3 hq hq2 (by norm_num) hqd) hqshift
  let M := (univ : Finset (Fin 16)).image r
  let U : Finset ℕ := {p, 274177, l}
  let E : Finset ℕ := {q}
  have hpHi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hpl : p < l := by change p < 67280421310721; omega
  have hlarger : 274177 < l := by change 274177 < 67280421310721; norm_num
  have hql : l < q := by
    change 67280421310721 < 2105085968878237992762993515514981726273215233
    norm_num
  have hMc : M.card = 16 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hUc : U.card = 3 := by
    have hpSmall : p ≠ 274177 := by omega
    simp [U, hpSmall, hpl.ne, hlarger.ne]
  have hEc : E.card = 1 := Finset.card_singleton q
  have hmissing : (M \ S).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hb).1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hc).1
    exact hone (r i) (r j) (hr i) (hr2 i) (hrn i) (hr3 i)
      (Finset.mem_sdiff.mp hb).2 (hr j) (hr2 j) (hrn j) (hr3 j) (Finset.mem_sdiff.mp hc).2
  have hU : U ⊆ S := by
    intro z hz
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hpS
    · exact hsmallS
    · exact hlS
  have hE : E ⊆ S := Finset.singleton_subset_iff.mpr hqS
  have hUle {z : ℕ} (hz : z ∈ U) : z ≤ l := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> omega
  have hUE : Disjoint U E := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzE
    have heq : z = q := Finset.mem_singleton.mp hzE
    exact (hUle hz).not_gt (heq.symm ▸ hql)
  have hMU : Disjoint M U := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hUle hzU).not_gt (hlarge i)
  have hME : Disjoint M E := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzE
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    have heq : r i = q := Finset.mem_singleton.mp hzE
    have hres := hr3 i
    rw [heq, hq3] at hres
    omega
  have h := count M U E S hmissing hU hE hUE hMU hME
  omega

end Erdos1052F6Valuation

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 :=
  Erdos1052F6Valuation.valuation_bound Erdos1052F6Valuation.ternary_supply
    Erdos1052F6Valuation.layer_marker Erdos1052F6Valuation.third_layer_certificate
    Erdos1052F6Valuation.repeated_support_count
