import OMAStatements.S_oeis_a335081
import Mathlib

open Finset
open OMA.S_oeis_a335081

namespace OMA.P_oeis_a335081

private def HasSpectralBasis (N : ℕ) (S : Finset ℕ) : Prop :=
  1 < N.primeFactors.card ∧
    ∃ e : ℕ → ℕ, S = N.primeFactors.image e ∧
      ∀ p ∈ N.primeFactors, e p < N ∧
        ∀ q ∈ N.primeFactors,
          e p ≡ (if p = q then 1 else 0) [MOD q ^ N.factorization q]

private lemma modEq_of_primePowers {N a b : ℕ} (hN : N ≠ 0)
    (h : ∀ p ∈ N.primeFactors, a ≡ b [MOD p ^ N.factorization p]) : a ≡ b [MOD N] := by
  apply Nat.modEq_of_dvd
  have hprod : (∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℤ)) = (N : ℤ) := by
    rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hN]
  rw [← hprod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    exact (Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq).isCoprime
  · intro p hp
    exact (h p hp).dvd

private lemma primePower_one_lt {N p : ℕ} (hN : N ≠ 0) (hp : p ∈ N.primeFactors) :
    1 < p ^ N.factorization p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact one_lt_pow₀ hprime.one_lt
    (hprime.factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors hp)).ne'

private lemma primePower_idempotent {p a e : ℕ} (hp : p.Prime)
    (h : e * e ≡ e [MOD p ^ a]) : e ≡ 0 [MOD p ^ a] ∨ e ≡ 1 [MOD p ^ a] := by
  by_cases he : e = 0
  · subst e
    exact Or.inl rfl
  have hmul : p ^ a ∣ e * (e - 1) := by
    simpa only [Nat.mul_sub, Nat.mul_one] using h.symm.dvd'
  by_cases hpe : p ∣ e
  · have hpne : ¬p ∣ e - 1 := by
      intro hdiv
      have h₁ := Nat.dvd_sub hpe hdiv
      have heq : e - (e - 1) = 1 := by omega
      exact hp.not_dvd_one (heq ▸ h₁)
    exact Or.inl (Nat.modEq_zero_iff_dvd.mpr
      ((hp.coprime_pow_of_not_dvd hpne).symm.dvd_of_dvd_mul_right hmul))
  · have hdiv := (hp.coprime_pow_of_not_dvd hpe).symm.dvd_of_dvd_mul_left hmul
    exact Or.inr (Nat.modEq_of_dvd' (show 1 ≤ e by omega) hdiv).symm

private lemma basis_eq {N : ℕ} {S : Finset ℕ} (hS : HasSpectralBasis N S) :
    spectralBasis N = S := by
  classical
  obtain ⟨hcard, e, rfl, he⟩ := hS
  have hN : N ≠ 0 := by rintro rfl; simp at hcard
  ext x
  simp only [spectralBasis, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    IsPrimitiveIdempotent]
  constructor
  · rintro ⟨hx, _, hidem, hcard⟩
    change x * x ≡ x [MOD N] at hidem
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hp' : p ∈ N.primeFactors ∧ x % (p ^ N.factorization p) = 1 := by
      have hm : p ∈ N.factorization.support.filter
          (fun q => x % (q ^ N.factorization q) = 1) := by rw [hp]; simp
      exact Finset.mem_filter.mp hm
    refine ⟨p, hp'.1, ?_⟩
    suffices hcong : e p ≡ x [MOD N] by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (he p hp'.1).1, Nat.mod_eq_of_lt hx] using hcong
    apply modEq_of_primePowers hN
    intro q hq
    refine ((he p hp'.1).2 q hq).trans ?_
    by_cases hpq : p = q
    · subst q
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (primePower_one_lt hN hp'.1)] using hp'.2.symm
    · rw [if_neg hpq]
      have hid : x * x ≡ x [MOD q ^ N.factorization q] :=
        hidem.of_dvd (Nat.ordProj_dvd N q)
      rcases primePower_idempotent (Nat.prime_of_mem_primeFactors hq) hid with h₀ | h₁
      · exact h₀.symm
      · have hqmem : q ∈ N.factorization.support.filter
            (fun r => x % (r ^ N.factorization r) = 1) := by
          apply Finset.mem_filter.mpr
          refine ⟨hq, ?_⟩
          simpa only [Nat.ModEq, Nat.mod_eq_of_lt (primePower_one_lt hN hq)] using h₁
        rw [hp, Finset.mem_singleton] at hqmem
        exact (hpq hqmem.symm).elim
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(he p hp).1, (he p hp).1, modEq_of_primePowers hN ?_, ?_⟩
    · intro q hq
      have hc := (he p hp).2 q hq
      have heq : (if p = q then (1 : ℕ) else 0) * (if p = q then 1 else 0) =
          (if p = q then 1 else 0) := by
        by_cases hpq : p = q <;> simp [hpq]
      have hsq := hc.mul hc
      rw [heq] at hsq
      exact hsq.trans hc.symm
    · have hfilter : (N.factorization.support.filter
          (fun q => e p % (q ^ N.factorization q) = 1)) = {p} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, hqone⟩
          by_contra hqp
          have hc := (he p hp).2 q hq
          rw [if_neg (Ne.symm hqp)] at hc
          have hzero : e p % (q ^ N.factorization q) = 0 := by simpa [Nat.ModEq] using hc
          omega
        · intro hqp
          subst q
          have hc := (he p hp).2 p hp
          simpa [Nat.ModEq, Nat.mod_eq_of_lt (primePower_one_lt hN hp)] using And.intro hp hc
      rw [hfilter, Finset.card_singleton]

/-- Pick a coefficient just below one rth of the prime power, avoiding multiples of p. -/
private lemma choose_coefficient {p Q r n : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hn : 0 < n) (hQ : 3 * r * n < Q) :
    ∃ t : ℕ, 0 < t ∧ ¬p ∣ t ∧ r * t < Q ∧ n * Q < Q + r * n * t := by
  let f := Q / r
  have hbase : r * f ≤ Q := by simpa [f, mul_comm] using Nat.div_mul_le_self Q r
  have hnext : Q < r * (f + 1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hr).mp (by simp [f])
  have hf : 3 ≤ f := by
    exact (Nat.le_div_iff_mul_le hr).mpr (by nlinarith)
  have interval : ∃ t : ℕ, ¬p ∣ t ∧ f - 2 ≤ t ∧ t < f := by
    by_cases hd : p ∣ f - 1
    · refine ⟨f - 2, ?_, le_rfl, by omega⟩
      intro hd'
      have h := Nat.dvd_sub hd hd'
      have he : f - 1 - (f - 2) = 1 := by omega
      exact hp.not_dvd_one (he ▸ h)
    · exact ⟨f - 1, hd, by omega, by omega⟩
  obtain ⟨t, ht, hlow, hhigh⟩ := interval
  refine ⟨t, by omega, ht, (Nat.mul_lt_mul_of_pos_left hhigh hr).trans_le hbase, ?_⟩
  have hm := Nat.mul_lt_mul_of_pos_left hnext hn
  have hmul := Nat.mul_le_mul_left (n * r) (show f + 1 ≤ t + 3 by omega)
  nlinarith

/-- A prime larger than the given bound can invert any unit modulo B. -/
private lemma prime_multiplier {B T : ℕ} (hB : B ≠ 0) (hT : T.Coprime B) (bound : ℕ) :
    ∃ q : ℕ, bound < q ∧ q.Prime ∧ q * T ≡ 1 [MOD B] := by
  let _ : NeZero B := ⟨hB⟩
  let u := ZMod.unitOfCoprime T hT
  obtain ⟨q, hq, hprime, hcong⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (u⁻¹).isUnit bound
  refine ⟨q, hq, hprime, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul, Nat.cast_one, hcong, ← ZMod.coe_unitOfCoprime T hT]
  exact u.inv_mul

private lemma enough_primes (n : ℕ) :
    n < ((Nat.nth Nat.Prime n).factorial).primeFactors.card := by
  let s := (range (n + 1)).image (Nat.nth Nat.Prime)
  have hcard : s.card = n + 1 := by
    simp [s, card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime)]
  have hsub : s ⊆ ((Nat.nth Nat.Prime n).factorial).primeFactors := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    have hle : i ≤ n := by simpa using mem_range.mp hi
    have hprime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    exact hprime.mem_primeFactors
      (Nat.dvd_factorial hprime.pos (Nat.nth_monotone Nat.infinite_setOfPred_prime hle))
      (Nat.factorial_ne_zero _)
  have := card_le_card hsub
  omega

private lemma same_basis_on_divisors {N n : ℕ} {e : ℕ → ℕ} (hN : 0 < N)
    (hcard : 1 < N.primeFactors.card)
    (hsmall : ∀ p ∈ N.primeFactors, n * e p < N)
    (hmod : ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors,
      e p ≡ (if p = q then 1 else 0) [MOD q ^ N.factorization q])
    (hsum : ∑ p ∈ N.primeFactors, e p = N + 1)
    {k : ℕ} (hkn : k ≤ n) (hkd : k ∣ N)
    (hfac : (N / k).primeFactors = N.primeFactors) :
    k ∣ N ∧ HasSpectralBasis (N / k) (N.primeFactors.image e) ∧
      (N.primeFactors.image e).sum id = k * (N / k) + 1 := by
  have hmul : k * (N / k) = N := Nat.mul_div_cancel' hkd
  refine ⟨hkd, ⟨hfac ▸ hcard, e, by rw [hfac], ?_⟩, ?_⟩
  · intro p hp
    rw [hfac] at hp
    refine ⟨?_, ?_⟩
    · have hlt := lt_of_le_of_lt (Nat.mul_le_mul_right (e p) hkn) (hsmall p hp)
      rw [← hmul] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
    · intro q hq
      rw [hfac] at hq
      exact (hmod p hp q hq).of_dvd
        (Nat.ordProj_dvd_ordProj_of_dvd hN.ne' (Nat.div_dvd_of_dvd hkd) q)
  · have hinj : Set.InjOn e (↑N.primeFactors : Set ℕ) := by
      intro p hp q hq he
      have hp' : p ∈ N.primeFactors := hp
      have hq' : q ∈ N.primeFactors := hq
      by_contra hne
      have h1 : e p ≡ 1 [MOD p ^ N.factorization p] := by
        simpa using hmod p hp' p hp'
      have h0 := hmod q hq' p hp'
      have hqp : q ≠ p := fun hpq => hne hpq.symm
      rw [if_neg hqp, ← he] at h0
      have hdiv := Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0)
      exact (Nat.prime_of_mem_primeFactors hp').not_dvd_one
        ((dvd_pow_self _ (Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hp') hN.ne' (Nat.dvd_of_mem_primeFactors hp')).ne').trans hdiv)
    rw [Finset.sum_image hinj, hmul]
    exact hsum

theorem exists_chain (n : ℕ) (hn : 0 < n) :
    ∃ (N : ℕ) (S : Finset ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ n →
      k ∣ N ∧ HasSpectralBasis (N / k) S ∧ S.sum id = k * (N / k) + 1 := by
  let M := (Nat.nth Nat.Prime n).factorial
  let P := M.primeFactors
  let r := P.card
  let E := 3 * r * n + 2
  let B := M ^ E
  let Q (p : ℕ) := p ^ B.factorization p
  let W (p : ℕ) := B / Q p
  have hM : 0 < M := Nat.factorial_pos _
  have hB : 0 < B := pow_pos hM _
  have hP : B.primeFactors = P := Nat.primeFactors_pow M (by simp [E])
  have hrn : n < r := enough_primes n
  have hr : 0 < r := hn.trans hrn
  have hneP : P.Nonempty := card_pos.mp hr
  have primeP {p : ℕ} (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have factorP {p : ℕ} (hp : p ∈ P) : 0 < M.factorization p :=
    (primeP hp).factorization_pos_of_dvd hM.ne' (Nat.dvd_of_mem_primeFactors hp)
  have largeQ {p : ℕ} (hp : p ∈ P) : 3 * r * n < Q p := by
    have hE : E ≤ B.factorization p := by
      change E ≤ (M ^ E).factorization p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact Nat.le_mul_of_pos_right _ (factorP hp)
    calc
      3 * r * n < 2 ^ E := (show 3 * r * n ≤ E by simp [E]).trans_lt E.lt_two_pow_self
      _ ≤ p ^ E := Nat.pow_le_pow_left (primeP hp).two_le _
      _ ≤ Q p := Nat.pow_le_pow_right (primeP hp).pos hE
  have Qdvd (p : ℕ) : Q p ∣ B := Nat.ordProj_dvd B p
  have Wpos (p : ℕ) : 0 < W p := Nat.ordCompl_pos p hB.ne'
  have Qmul (p : ℕ) : Q p * W p = B := Nat.ordProj_mul_ordCompl_eq_self B p
  have ownW {p : ℕ} (hp : p ∈ P) : ¬p ∣ W p := Nat.not_dvd_ordCompl (primeP hp) hB.ne'
  have otherW {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (hne : p ≠ q) : Q q ∣ W p := by
    apply Nat.dvd_ordCompl_of_dvd_not_dvd (Qdvd q)
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq (primeP hp) (primeP hq)).mp
      ((primeP hp).dvd_of_dvd_pow h))

  have hcoeff : ∀ p : ℕ, ∃ t : ℕ, p ∈ P →
      0 < t ∧ ¬p ∣ t ∧ r * t < Q p ∧ n * Q p < Q p + r * n * t := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨t, ht⟩ := choose_coefficient (primeP hp) hr hn (largeQ hp)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using hcoeff
  let v (p : ℕ) := W p * t p
  let T := ∑ p ∈ P, v p
  have hupper (p : ℕ) (hp : p ∈ P) : r * v p < B := by
    have h := Nat.mul_lt_mul_of_pos_right (ht p hp).2.2.1 (Wpos p)
    simpa [v, Qmul p, mul_assoc, mul_comm, mul_left_comm] using h
  have hlower (p : ℕ) (hp : p ∈ P) : n * B < B + r * n * v p := by
    have h := Nat.mul_lt_mul_of_pos_right (ht p hp).2.2.2 (Wpos p)
    calc
      n * B = (n * Q p) * W p := by rw [mul_assoc, Qmul]
      _ < (Q p + r * n * t p) * W p := h
      _ = B + r * n * v p := by rw [add_mul, Qmul]; dsimp [v]; ring
  have hTlt : T < B := by
    have h := Finset.sum_lt_sum_of_nonempty hneP hupper
    simp only [← mul_sum, sum_const, smul_eq_mul] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hTlow : n * B < B + n * T := by
    have h := Finset.sum_lt_sum_of_nonempty hneP hlower
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    simpa only [mul_add, mul_assoc] using h
  have otherV {i p : ℕ} (hi : i ∈ P) (hp : p ∈ P) (hne : i ≠ p) : v i ≡ 0 [MOD Q p] :=
    Nat.modEq_zero_iff_dvd.mpr ((otherW hi hp hne).trans (dvd_mul_right _ _))
  have sumV {p : ℕ} (hp : p ∈ P) : T ≡ v p [MOD Q p] :=
    Nat.sum_modEq_single (fun h => (h hp).elim) (fun _ hi hne => otherV hi hp hne)
  have coprimeT : T.Coprime B := by
    by_contra h
    obtain ⟨p, hpprime, hdT, hdB⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hp : p ∈ P := hP ▸ hpprime.mem_primeFactors hdB hB.ne'
    have hpQ : p ∣ Q p :=
      dvd_pow_self _ (hpprime.factorization_pos_of_dvd hB.ne' hdB).ne'
    have hv : p ∣ v p := Nat.modEq_zero_iff_dvd.mp
      (((sumV hp).of_dvd hpQ).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdT))
    exact ((hpprime.dvd_mul.mp hv).elim (ownW hp) (ht p hp).2.1)
  obtain ⟨q, hqgt, hqprime, hqinv⟩ := prime_multiplier hB.ne' coprimeT (max B n)
  have hqB : B < q := (le_max_left _ _).trans_lt hqgt
  have hqn : n < q := (le_max_right _ _).trans_lt hqgt
  have hqnd : ¬q ∣ B := fun h => hqB.not_ge (Nat.le_of_dvd hB h)
  have hqP : q ∉ P := by
    rw [← hP]
    exact fun h => hqnd (Nat.dvd_of_mem_primeFactors h)
  let N := q * B
  let w := N + 1 - q * T
  let e (p : ℕ) := if p = q then w else q * v p
  have hN : 0 < N := Nat.mul_pos hqprime.pos hB
  have hNfac : N.primeFactors = insert q P := by
    have hsingle : q.primeFactors = {q} := by simpa using Nat.primeFactors_prime_pow (k := 1) (by decide) hqprime
    simp [N, Nat.primeFactors_mul hqprime.ne_zero hB.ne', hsingle, hP]
  have hcard : 1 < N.primeFactors.card := by
    rw [hNfac, card_insert_of_notMem hqP]
    omega
  have hTw : q * T < N := Nat.mul_lt_mul_of_pos_left hTlt hqprime.pos
  have hwadd : w + q * T = N + 1 := Nat.sub_add_cancel (by omega)
  have hwsmall : n * w < N := by
    have h := Nat.mul_le_mul_left q (show n * B + 1 ≤ B + n * T by omega)
    have heq := congrArg (n * ·) hwadd
    dsimp [N] at heq ⊢
    nlinarith
  have hsmall : ∀ p ∈ N.primeFactors, n * e p < N := by
    intro p hp
    rw [hNfac, mem_insert] at hp
    rcases hp with rfl | hp
    · simpa [e] using hwsmall
    · have hpq : p ≠ q := by rintro rfl; exact hqP hp
      rw [show e p = q * v p by simp [e, hpq]]
      have hv := (Nat.mul_le_mul_right (v p) hrn.le).trans_lt (hupper p hp)
      calc
        n * (q * v p) = q * (n * v p) := by ring
        _ < N := Nat.mul_lt_mul_of_pos_left hv hqprime.pos
  have hqzero : q * T ≡ 0 [MOD q] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hwq : w ≡ 1 [MOD q] := by
    apply hqzero.add_right_cancel
    rw [hwadd, add_zero]
    exact Nat.ModEq.modulus_mul_add
  have hwB : w ≡ 0 [MOD B] := by
    apply hqinv.add_right_cancel
    rw [hwadd, zero_add]
    simpa only [N, mul_comm q B] using (Nat.ModEq.modulus_mul_add (m := B) (a := q) (b := 1))

  have hmod : ∀ p ∈ N.primeFactors, ∀ j ∈ N.primeFactors,
      e p ≡ (if p = j then 1 else 0) [MOD j ^ N.factorization j] := by
    intro p hp j hj
    rw [hNfac, mem_insert] at hp hj
    rcases hj with hj | hj
    · subst j
      have heq : q ^ N.factorization q = q := by
        simp [N, Nat.factorization_mul hqprime.ne_zero hB.ne',
          Nat.Prime.factorization_self hqprime, Nat.factorization_eq_zero_of_not_dvd hqnd]
      rw [heq]
      by_cases hpq : p = q
      · simpa [e, hpq] using hwq
      · simp only [e, if_neg hpq]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    · have hjq : j ≠ q := by rintro rfl; exact hqP hj
      have heq : j ^ N.factorization j = Q j := by
        simp [N, Q, Nat.factorization_mul hqprime.ne_zero hB.ne', hqprime.factorization, hjq.symm]
      rw [heq]
      rcases hp with rfl | hp
      · simpa [e, hjq.symm] using hwB.of_dvd (Qdvd j)
      · have hpq : p ≠ q := by rintro rfl; exact hqP hp
        by_cases hpj : p = j
        · subst p
          simpa [e, hjq] using
            (((sumV hj).mul_left q).symm.trans (hqinv.of_dvd (Qdvd j)))
        · simpa [e, hpq, hpj] using (otherV hp hj hpj).mul_left q
  have hsume : ∑ p ∈ N.primeFactors, e p = N + 1 := by
    rw [hNfac, sum_insert hqP]
    have he : ∑ p ∈ P, e p = q * T := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have hpq : p ≠ q := by rintro rfl; exact hqP hp
      simp [e, hpq]
    rw [he]
    simpa [e] using hwadd

  refine ⟨N, N.primeFactors.image e, ?_⟩
  intro k hk hkn
  have hcut : n ≤ Nat.nth Nat.Prime n :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
  have hkM : k ∣ M := Nat.dvd_factorial (by omega) (hkn.trans hcut)
  have hM2 : M * M ∣ B := by
    rw [← pow_two]
    exact pow_dvd_pow _ (by simp [E])
  have hkN : k ∣ N := by
    exact hkM.trans ((dvd_mul_right M M).trans (hM2.trans (dvd_mul_left _ _)))
  have hD : 0 < N / k := Nat.div_pos (Nat.le_of_dvd hN hkN) (by omega)
  have hsplit : N / k * k = N := Nat.div_mul_cancel hkN
  have hqD : q ∣ N / k := by
    have hqNd : q ∣ N := dvd_mul_right _ _
    rw [← hsplit] at hqNd
    exact (hqprime.dvd_mul.mp hqNd).resolve_right
      (fun h => (hkn.trans_lt hqn).not_ge (Nat.le_of_dvd (by omega) h))
  have hMD : M ∣ N / k := by
    obtain ⟨l, hl⟩ := hkM
    obtain ⟨b, hb⟩ := hM2
    have hEq : N / k * k = (M * (q * (l * b))) * k := by
      rw [hsplit, show N = q * B by rfl, hb]
      calc
        q * (M * M * b) = q * (M * (k * l) * b) :=
          congrArg (fun x => q * (M * x * b)) hl
        _ = (M * (q * (l * b))) * k := by ring
    exact ⟨q * (l * b), Nat.eq_of_mul_eq_mul_right (by omega) hEq⟩
  have hfac : (N / k).primeFactors = N.primeFactors := by
    apply le_antisymm (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hkN) hN.ne')
    rw [hNfac]
    exact insert_subset (hqprime.mem_primeFactors hqD hD.ne') (Nat.primeFactors_mono hMD hD.ne')
  exact same_basis_on_divisors hN hcard hsmall hmod hsume hkn hkN hfac

end OMA.P_oeis_a335081

theorem OMA.solution : type_of% @OMA.S_oeis_a335081.main := by
  intro n hn
  obtain ⟨N, S, h⟩ := OMA.P_oeis_a335081.exists_chain n hn
  have hN : spectralBasis N = S := by
    simpa using OMA.P_oeis_a335081.basis_eq (h 1 (by decide) hn).2.1
  refine ⟨N, ?_⟩
  intro k hk
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hd, hS, hsum⟩ := h k h₁ h₂
  have hb := OMA.P_oeis_a335081.basis_eq hS
  refine ⟨hd, hb.trans hN.symm, ?_⟩
  simpa [HasIndex, spectralSum, hb] using hsum
