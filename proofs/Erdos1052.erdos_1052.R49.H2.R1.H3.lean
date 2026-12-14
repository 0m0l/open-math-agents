import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1
import Mathlib

/-!
# Kernel-checked elimination of the phantom case `z = 167772161`, `v_2(v_2(n)) = 23`

Proves `OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H3`: no unitary perfect number `n` has `z = 167772161`
as its unique repeated odd prime factor together with `padicValNat 2 (padicValNat 2 n) = 23`.

Proof architecture:
1. Unitary-divisor product formula: writing `a = padicValNat 2 n`, `e = n.factorization z`, and
   `P = (n.primeFactors.erase 2).erase z`, we prove `2 ∈ n.primeFactors`, `z ∈ n.primeFactors`,
   `2 ≤ e`, `60 ≤ a`, and `(2 ^ a + 1) * (z ^ e + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * z ^ e * ∏ p ∈ P, p`.
2. Parity of `e` and product sandwich: `z + 1 = 2 * 3 * 27962027` with `27962027 % 3 = 2` forces `e`
   to be even (otherwise `3 ^ 2 ∣ n`), giving `((2 * z ^ 2 - 1 : ℕ) : ℚ) / (z ^ 2 + 1) < ∏ p ∈ P, (p + 1) / p < 2`.
3. Graham path-bound framework: letting `g p` be the least odd prime `≠ z` dividing `p + 1` (or `0`),
   every root `g p = 0` in `P` lies either in the explicit `9`-element root set `R₀` (using kernel-checked
   composite divisors for `2 ^ k - 1` (`k ≤ 60`) and `2 ^ (2 * m) * z - 1` (`m ≤ 21`)) or in three geometric
   tails whose combined `B`-product is bounded by `TAIL_NUM / TAIL_DEN`.
4. Certified branch-and-bound refutation: a pure `Bool` verifier `checkCert` checks a `189`-node search
   certificate (`decide +kernel`), whose soundness theorem `checkCert_sound` closes every branch and yields `False`.
-/

namespace OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H3

open Finset
open scoped BigOperators

private def zVal : ℕ := 167772161

private lemma zVal_prime : Nat.Prime zVal := by unfold zVal; norm_num

private lemma zVal_ne_two : zVal ≠ 2 := by decide

private lemma zVal_ge_four : 4 ≤ zVal := by decide

private lemma zVal_sq_ge_four : 4 ≤ zVal ^ 2 := by unfold zVal; norm_num

private lemma prod_primeFactors_pow_self {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma one_le_prod_rat {α : Type*} (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := h a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma coprime_two_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : Nat.Coprime 2 q :=
  Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm

private lemma contains_eq_false_iff {α : Type*} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    (l.contains a = false) ↔ a ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

private lemma frac_mono_rat {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (x + 1) ≤ y / (y + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma mul_lt_two_rat {x y : ℚ} (hx0 : 0 < x) (hx1 : x < 1) (hy1 : y < 1) :
    2 * x * y < 2 := by
  nlinarith

/- Section 1: Unitary perfect product identity and basic structural facts -/

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := hn
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private lemma two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  by_contra h2not
  have h2ndvd : ¬ 2 ∣ n := fun hd => h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have hne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hbal
    simp at hbal
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact hpo.pow.add_one
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hbal, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard_le1 : n.primeFactors.card ≤ 1 := by
    by_contra hge2
    have h4 : 2 ^ 2 ∣ 2 * n := (Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.primeFactors.card)).trans hdvd
    have h2 : 2 ∣ n := by rcases h4 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    exact h2ndvd h2
  have hcard1 : n.primeFactors.card = 1 := by
    have := Finset.card_pos.mpr hpf_ne
    omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hn_eq : n = p ^ n.factorization p := by
    have hself := prod_primeFactors_pow_self hpos.ne'
    rw [hp_eq, Finset.prod_singleton] at hself
    exact hself.symm
  rw [hp_eq, Finset.prod_singleton] at hbal
  have hpe : p ^ n.factorization p = 1 := by rw [← hn_eq] at hbal ⊢; omega
  exact hne1 (hn_eq.trans hpe)

private lemma exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

structure H3Data (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal
  closed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p + 1 → q ∈ P
  sqfree : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → ¬ q ^ 2 ∣ p + 1
  uniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
    ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂
  mod3 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂
  prod_lt : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < 2
  prod_gt : (((2 * zVal ^ 2 - 1 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ)) <
    ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))

private lemma extract_H3Data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = zVal)
    (ht : padicValNat 2 (padicValNat 2 n) = 23) :
    ∃ P : Finset ℕ, H3Data P := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have h2mem : 2 ∈ n.primeFactors := two_mem_primeFactors hn
  have hz_all : zVal.Prime ∧ zVal ≠ 2 ∧ zVal ^ 2 ∣ n := (hrep zVal).mpr rfl
  have hz_dvd : zVal ∣ n := (dvd_pow_self zVal (by decide : 2 ≠ 0)).trans hz_all.2.2
  have hzmem : zVal ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz_all.1, hz_dvd, hpos.ne'⟩
  have hzmem_e2 : zVal ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hz_all.2.1, hzmem⟩
  let a : ℕ := n.factorization 2
  let e : ℕ := n.factorization zVal
  let P : Finset ℕ := (n.primeFactors.erase 2).erase zVal
  have ha_eq : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_ge : 60 ≤ a := by
    have h23 : 2 ^ 23 ∣ padicValNat 2 n := by
      rw [← ht]
      exact pow_padicValNat_dvd
    have ha_pos : 0 < padicValNat 2 n := by
      by_contra h0
      have h0' : padicValNat 2 n = 0 := by omega
      rw [h0', padicValNat_zero_right] at ht
      omega
    have hle := Nat.le_of_dvd ha_pos h23
    omega
  have he_ge2 : 2 ≤ e := by
    have := (zVal_prime.pow_dvd_iff_le_factorization hpos.ne').mp hz_all.2.2
    exact this
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal := by
    intro p hp
    have hp1 := Finset.mem_erase.mp hp
    have hp2 := Finset.mem_erase.mp hp1.2
    exact ⟨Nat.prime_of_mem_primeFactors hp2.2, hp2.1, hp1.1⟩
  have hP_fac1 : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hpp, hp2, hpz⟩ := hP_prime p hp
    have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hge1 : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hpos.ne').mp
      (Nat.dvd_of_mem_primeFactors hpm)
    have hlt2 : ¬ 2 ≤ n.factorization p := by
      intro h2
      have hd2 : p ^ 2 ∣ n := (hpp.pow_dvd_iff_le_factorization hpos.ne').mpr h2
      exact hpz ((hrep p).mp ⟨hpp, hp2, hd2⟩)
    omega
  have hn_prod : n = 2 ^ a * zVal ^ e * ∏ p ∈ P, p := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
      ← Finset.insert_erase hzmem_e2, Finset.prod_insert (Finset.notMem_erase zVal _)] at hself
    rw [← mul_assoc] at hself
    have hPeq : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one]
    rw [hPeq] at hself
    exact hself
  have hbal' : (2 ^ a + 1) * (zVal ^ e + 1) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * zVal ^ e * ∏ p ∈ P, p := by
    have hb := hbal
    rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
      ← Finset.insert_erase hzmem_e2, Finset.prod_insert (Finset.notMem_erase zVal _)] at hb
    rw [← mul_assoc] at hb
    have hPeq : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p + 1) :=
      Finset.prod_congr rfl fun p hp => by rw [hP_fac1 p hp, pow_one, add_comm]
    rw [hPeq, add_comm 1 (2 ^ a), add_comm 1 (zVal ^ e)] at hb
    rw [hb, hn_prod]
    ring
  have hdvd_rhs_mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      q ∣ 2 ^ (a + 1) * zVal ^ e * ∏ p ∈ P, p → q ∈ P := by
    intro q hq hq2 hqz hd
    have hqn : q ∣ n := by
      have h2n : q ∣ 2 * n := by
        rw [hn_prod]
        convert hd using 1
        ring
      rcases hq.dvd_mul.mp h2n with hq_2 | hq_n
      · exact (hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hq_2) hq.two_le)).elim
      · exact hq_n
    exact Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩⟩⟩
  have hnot_sq_rhs : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      ¬ q ^ 2 ∣ 2 ^ (a + 1) * zVal ^ e * ∏ p ∈ P, p := by
    intro q hq hq2 hqz hq2d
    have h2n : q ^ 2 ∣ 2 * n := by
      rw [hn_prod]
      convert hq2d using 1
      ring
    have hcop : Nat.Coprime (q ^ 2) 2 := (hq.coprime_iff_not_dvd.mpr fun h =>
      hq2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hq.two_le)).pow_left 2
    have hqn : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h2n
    exact hqz ((hrep q).mp ⟨hq, hq2, hqn⟩)
  have hclosed : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p + 1 → q ∈ P := by
    intro p hp q hq hq2 hqz hd
    refine hdvd_rhs_mem q hq hq2 hqz ?_
    rw [← hbal']
    exact hd.trans ((Finset.dvd_prod_of_mem (fun x => x + 1) hp).trans (dvd_mul_left _ _))
  have hsqfree : ∀ p ∈ P, ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → ¬ q ^ 2 ∣ p + 1 := by
    intro p hp q hq hq2 hqz hd
    refine hnot_sq_rhs q hq hq2 hqz ?_
    rw [← hbal']
    exact hd.trans ((Finset.dvd_prod_of_mem (fun x => x + 1) hp).trans (dvd_mul_left _ _))
  have huniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal →
      ∀ p₁ ∈ P, ∀ p₂ ∈ P, q ∣ p₁ + 1 → q ∣ p₂ + 1 → p₁ = p₂ := by
    intro q hq hq2 hqz p₁ hp₁ p₂ hp₂ hd1 hd2
    by_contra hne
    refine hnot_sq_rhs q hq hq2 hqz ?_
    rw [← hbal']
    have hp₂' : p₂ ∈ P.erase p₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂⟩
    have hprod_eq : ∏ p ∈ P, (p + 1) = (p₁ + 1) * ((p₂ + 1) * ∏ p ∈ (P.erase p₁).erase p₂, (p + 1)) := by
      rw [← Finset.mul_prod_erase P (fun x => x + 1) hp₁,
        ← Finset.mul_prod_erase (P.erase p₁) (fun x => x + 1) hp₂']
    have hq2d : q ^ 2 ∣ (p₁ + 1) * (p₂ + 1) := by
      rw [sq]
      exact mul_dvd_mul hd1 hd2
    have hprod_dvd : (p₁ + 1) * (p₂ + 1) ∣ ∏ p ∈ P, (p + 1) := by
      rw [hprod_eq, ← mul_assoc]
      exact dvd_mul_right _ _
    exact (hq2d.trans hprod_dvd).trans (dvd_mul_left _ _)
  have hmod3 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ % 3 = 2 → p₂ % 3 = 2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ h1 h2
    exact huniq 3 (by norm_num) (by decide) (by decide) p₁ hp₁ p₂ hp₂ (by omega) (by omega)
  have hprod_pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (hP_prime p hp).1.pos
  have hprod_eq_rat : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
      2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) * (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) := by
    have hbal_q : ((2 ^ a + 1 : ℕ) : ℚ) * ((zVal ^ e + 1 : ℕ) : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) =
        2 * ((2 ^ a : ℕ) : ℚ) * ((zVal ^ e : ℕ) : ℚ) * (∏ p ∈ P, (p : ℚ)) := by
      have hcast : (((2 ^ a + 1) * (zVal ^ e + 1) * ∏ p ∈ P, (p + 1) : ℕ) : ℚ) =
          (((2 ^ (a + 1) * zVal ^ e * ∏ p ∈ P, p : ℕ) : ℚ)) := by exact_mod_cast hbal'
      push_cast at hcast ⊢
      rw [pow_succ] at hcast
      linarith
    rw [Finset.prod_div_distrib]
    have h1 : (0 : ℚ) < ((2 ^ a + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h2 : (0 : ℚ) < ((zVal ^ e + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    field_simp [hprod_pos.ne', h1.ne', h2.ne']
    linarith
  have hprod_lt : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) < 2 := by
    rw [hprod_eq_rat]
    have h1 : (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (Nat.succ_pos _))]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have h2 : (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr (Nat.succ_pos _))]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    have h1p : 0 < (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) :=
      div_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide))) (Nat.cast_pos.mpr (Nat.succ_pos _))
    exact mul_lt_two_rat h1p h1 h2
  have hprod_gt : (((2 * zVal ^ 2 - 1 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ)) <
      ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
    rw [hprod_eq_rat]
    have h2a_ge : (2 : ℕ) ^ 60 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha_ge
    have hze_ge : zVal ^ 2 ≤ zVal ^ e := Nat.pow_le_pow_right (by have := zVal_ge_four; omega) he_ge2
    have h2a_q : ((2 ^ 60 : ℕ) : ℚ) / ((2 ^ 60 + 1 : ℕ) : ℚ) ≤
        ((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact frac_mono_rat (Nat.cast_nonneg _) (by exact_mod_cast h2a_ge)
    have hze_q : ((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ) ≤
        ((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact frac_mono_rat (Nat.cast_nonneg _) (by exact_mod_cast hze_ge)
    have hnum_lt : (((2 * zVal ^ 2 - 1 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ)) <
        2 * (((2 ^ 60 : ℕ) : ℚ) / ((2 ^ 60 + 1 : ℕ) : ℚ)) *
          (((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ)) := by
      norm_num [zVal]
    have hmul_le : 2 * (((2 ^ 60 : ℕ) : ℚ) / ((2 ^ 60 + 1 : ℕ) : ℚ)) *
          (((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ)) ≤
        2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) *
          (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) := by
      have hpos1 : (0 : ℚ) ≤ 2 * (((2 ^ 60 : ℕ) : ℚ) / ((2 ^ 60 + 1 : ℕ) : ℚ)) :=
        mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hpos2 : (0 : ℚ) ≤ ((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc
        2 * (((2 ^ 60 : ℕ) : ℚ) / ((2 ^ 60 + 1 : ℕ) : ℚ)) *
            (((zVal ^ 2 : ℕ) : ℚ) / ((zVal ^ 2 + 1 : ℕ) : ℚ))
          ≤ 2 * (((2 ^ 60 : ℕ) : ℚ) / ((2 ^ 60 + 1 : ℕ) : ℚ)) *
            (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_left hze_q hpos1
        _ ≤ 2 * (((2 ^ a : ℕ) : ℚ) / ((2 ^ a + 1 : ℕ) : ℚ)) *
            (((zVal ^ e : ℕ) : ℚ) / ((zVal ^ e + 1 : ℕ) : ℚ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_q (by norm_num)) hpos2
    exact lt_of_lt_of_le hnum_lt hmul_le
  exact ⟨P, ⟨hP_prime, hclosed, hsqfree, huniq, hmod3, hprod_lt, hprod_gt⟩⟩

/- Section 2: Graham path bound, tail bounds, and classification of roots -/

private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private lemma B_pos {p : ℕ} (hp : 2 ≤ p) : 0 < B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

private lemma one_le_B {p : ℕ} (hp : 2 ≤ p) : 1 ≤ B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [one_le_div (by linarith)]
  linarith

private lemma one_add_le_B {p : ℕ} (hp : 2 ≤ p) : ((p : ℚ) + 1) / (p : ℚ) ≤ B p := by
  dsimp only [B]
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : B b ≤ B a := by
  dsimp only [B]
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (((c : ℚ) + 1) / (c : ℚ)) * B p ≤ B c := by
  dsimp only [B]
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hp
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private lemma path_bound (g : ℕ → ℕ) (S : Finset ℕ)
    (hge2 : ∀ p ∈ S, 2 ≤ p)
    (hstep : ∀ p ∈ S, g p ∈ S → 2 * g p ≤ p + 1)
    (hinj : ∀ p ∈ S, ∀ p' ∈ S, g p ∈ S → g p = g p' → p = p') :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ q ∈ S.filter (fun q => g q ∉ S), B q := by
  classical
  let A := S.filter (fun p => g p ∈ S)
  let I := A.image g
  let W : ℕ → ℚ := fun p => ((p : ℚ) + 1) / (p : ℚ)
  have hI_sub : I ⊆ S := by
    rintro _ h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2
  have hInjOn : Set.InjOn g (A : Set ℕ) := fun p hp q hq eq =>
    hinj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hp).2 eq
  have hW_pos : ∀ p ∈ S, 0 ≤ W p := fun p hp => by
    dsimp only [W]
    have : (2 : ℚ) ≤ p := by exact_mod_cast hge2 p hp
    positivity
  have hB_pos : ∀ p ∈ S, 0 < B p := fun p hp => B_pos (hge2 p hp)
  have hedges : (∏ q ∈ I, W q) * (∏ p ∈ A, B p) ≤ ∏ q ∈ I, B q := by
    rw [show I = A.image g from rfl, Finset.prod_image hInjOn, Finset.prod_image hInjOn,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => mul_nonneg (hW_pos _ (Finset.mem_filter.mp hp).2)
      (hB_pos p (Finset.mem_filter.mp hp).1).le) ?_
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hgpS := (Finset.mem_filter.mp hp).2
    exact B_step (hge2 (g p) hgpS) (hstep p hpS hgpS)
  have hends : ∏ p ∈ S \ I, W p ≤ ∏ p ∈ S \ I, B p :=
    Finset.prod_le_prod (fun p hp => hW_pos p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => one_add_le_B (hge2 p (Finset.mem_sdiff.mp hp).1))
  have hE := mul_le_mul hends hedges
    (mul_nonneg (Finset.prod_nonneg fun p hp => hW_pos p (hI_sub hp))
      (Finset.prod_nonneg fun p hp => (hB_pos p (Finset.mem_filter.mp hp).1).le))
    (Finset.prod_nonneg fun p hp => (hB_pos p (Finset.mem_sdiff.mp hp).1).le)
  rw [← mul_assoc, Finset.prod_sdiff hI_sub, Finset.prod_sdiff hI_sub,
    ← Finset.prod_filter_mul_prod_filter_not S (fun p => g p ∈ S) B,
    mul_comm (∏ p ∈ A, B p)] at hE
  exact le_of_mul_le_mul_right hE (Finset.prod_pos fun p hp => hB_pos p (Finset.mem_filter.mp hp).1)

private lemma tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a →
    (∀ q ∈ Q, a ≤ q) → (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, B q ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let q : ℕ := Q.min' hne
    have hqQ : q ∈ Q := Finset.min'_mem Q hne
    have hqmin : ∀ p ∈ Q, q ≤ p := fun p hp => Finset.min'_le Q p hp
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1)
      (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl) (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    rw [← Finset.mul_prod_erase Q B hqQ]
    have hq' : (4 : ℚ) ≤ q := by exact_mod_cast (ha.trans haq)
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hstep : B q * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) ≤
        ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
      dsimp only [B]
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left ih' (B_pos (by omega : 2 ≤ q)).le
    exact hmul.trans hstep

private lemma tail_bound_z2 (z : ℕ) (hz4 : 4 ≤ z) :
    ∀ (n : ℕ) (J : Finset ℕ) (a : ℕ), J.card = n → 2 ≤ a →
    (∀ j ∈ J, a ≤ j) →
    ∏ j ∈ J, ((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2) ≤
      (((z ^ a : ℕ) : ℚ) + 2) / (((z ^ a : ℕ) : ℚ) - 2) := by
  have hzsq : 4 ≤ z ^ 2 := by nlinarith
  have hz1 : 1 ≤ z := by omega
  intro n
  induction n with
  | zero =>
    intro J a hJ ha _
    rw [Finset.card_eq_zero.mp hJ, Finset.prod_empty]
    have hz : (4 : ℚ) ≤ ((z ^ a : ℕ) : ℚ) := by
      have : 4 ≤ z ^ a := hzsq.trans (Nat.pow_le_pow_right hz1 ha)
      exact_mod_cast this
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro J a hcard ha hge
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    let j : ℕ := J.min' hne
    have hjJ : j ∈ J := Finset.min'_mem J hne
    have haj : a ≤ j := hge j hjJ
    have ih' := ih (J.erase j) (j + 1)
      (by rw [Finset.card_erase_of_mem hjJ, hcard]; rfl) (by omega)
      (fun x hx => by
        have hxJ := Finset.mem_of_mem_erase hx
        have hle := Finset.min'_le J x hxJ
        have hne' := (Finset.ne_of_mem_erase hx).symm
        omega)
    rw [← Finset.mul_prod_erase J (fun i => ((z ^ i : ℕ) : ℚ) / (((z ^ i : ℕ) : ℚ) - 2)) hjJ]
    have hzj_ge : (4 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) := by
      have : 4 ≤ z ^ j := hzsq.trans (Nat.pow_le_pow_right hz1 (by omega))
      exact_mod_cast this
    have hza_ge : (4 : ℚ) ≤ ((z ^ a : ℕ) : ℚ) := by
      have : 4 ≤ z ^ a := hzsq.trans (Nat.pow_le_pow_right hz1 ha)
      exact_mod_cast this
    have hza_le : ((z ^ a : ℕ) : ℚ) ≤ ((z ^ j : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right hz1 haj
    have hzq : (4 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz4
    have hstep1 : (((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2)) *
        ((((z ^ (j + 1) : ℕ) : ℚ) + 2) / (((z ^ (j + 1) : ℕ) : ℚ) - 2)) ≤
        (((z ^ j : ℕ) : ℚ) + 2) / (((z ^ j : ℕ) : ℚ) - 2) := by
      have hpow : ((z ^ (j + 1) : ℕ) : ℚ) = (z : ℚ) * ((z ^ j : ℕ) : ℚ) := by
        rw [pow_succ, Nat.cast_mul]; ring
      rw [hpow, div_mul_div_comm]
      rw [div_le_div_iff₀ (mul_pos (by linarith) (by nlinarith)) (by linarith)]
      have hcore : ((z ^ j : ℕ) : ℚ) * ((z : ℚ) * ((z ^ j : ℕ) : ℚ) + 2) ≤
          (((z ^ j : ℕ) : ℚ) + 2) * ((z : ℚ) * ((z ^ j : ℕ) : ℚ) - 2) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hcore (show (0 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) - 2 by linarith)
      linarith
    have hstep2 : (((z ^ j : ℕ) : ℚ) + 2) / (((z ^ j : ℕ) : ℚ) - 2) ≤
        (((z ^ a : ℕ) : ℚ) + 2) / (((z ^ a : ℕ) : ℚ) - 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hpos : (0 : ℚ) ≤ ((z ^ j : ℕ) : ℚ) / (((z ^ j : ℕ) : ℚ) - 2) :=
      div_nonneg (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left ih' hpos).trans (hstep1.trans hstep2)

private noncomputable def gFunc (p : ℕ) : ℕ :=
  let s := ((p + 1).primeFactors.erase 2).erase zVal
  if h : s.Nonempty then s.min' h else 0

private lemma gFunc_ne_zero {p : ℕ} (hg : gFunc p ≠ 0) :
    (gFunc p).Prime ∧ gFunc p ≠ 2 ∧ gFunc p ≠ zVal ∧ gFunc p ∣ p + 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ zVal → q ∣ p + 1 → gFunc p ≤ q := by
  unfold gFunc at hg ⊢
  dsimp only at hg ⊢
  split_ifs at hg ⊢ with h
  · have hmem := Finset.min'_mem _ h
    have h1 := Finset.mem_erase.mp hmem
    have h2 := Finset.mem_erase.mp h1.2
    refine ⟨Nat.prime_of_mem_primeFactors h2.2, h2.1, h1.1, Nat.dvd_of_mem_primeFactors h2.2, ?_⟩
    intro q hq hq2 hqz hqd
    refine Finset.min'_le _ q ?_
    exact Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hq2,
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩⟩⟩
  · exact (hg rfl).elim

private lemma gFunc_eq_zero_form {p : ℕ} (hg : gFunc p = 0) :
    p + 1 = 2 ^ ((p + 1).factorization 2) * zVal ^ ((p + 1).factorization zVal) := by
  have hempty : ((p + 1).primeFactors.erase 2).erase zVal = ∅ := by
    by_contra hne
    have hnon : (((p + 1).primeFactors.erase 2).erase zVal).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hne
    have hg_eq : gFunc p = (((p + 1).primeFactors.erase 2).erase zVal).min' hnon := by
      unfold gFunc; exact dif_pos hnon
    have hmem := Finset.min'_mem _ hnon
    have hp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2
    have hpos := hp.pos
    omega
  have hsub : (p + 1).primeFactors ⊆ {2, zVal} := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    have hmem : q ∈ ((p + 1).primeFactors.erase 2).erase zVal :=
      Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hq⟩⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty q hmem
  have hself := (prod_primeFactors_pow_self (by omega : p + 1 ≠ 0)).symm
  conv_lhs => rw [hself]
  have hdisj : (2 : ℕ) ∉ ({zVal} : Finset ℕ) := by simp [zVal]
  have hprod_big : ∏ q ∈ ({2, zVal} : Finset ℕ), q ^ (p + 1).factorization q =
      2 ^ (p + 1).factorization 2 * zVal ^ (p + 1).factorization zVal := by
    rw [Finset.prod_insert hdisj, Finset.prod_singleton]
  rw [← hprod_big]
  refine Finset.prod_subset hsub ?_
  intro q _ hq_not
  have hz : (p + 1).factorization q = 0 := by
    by_contra hne0
    exact hq_not (Nat.support_factorization (p + 1) ▸ Finsupp.mem_support_iff.mpr hne0)
  rw [hz, pow_zero]

private def R0List : List ℕ :=
  [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2748779085823]

private def tailNum : ℕ := 2 ^ 59 * (2 ^ 42 * zVal) * (zVal ^ 2 + 2)
private def tailDen : ℕ := (2 ^ 59 - 1) * (2 ^ 42 * zVal - 1) * (zVal ^ 2 - 2)
private def lowNum : ℕ := 2 * zVal ^ 2 - 1
private def lowDen : ℕ := zVal ^ 2 + 1

private def verifiedPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 61, 67, 71, 73, 89, 101, 103, 127,
   173, 223, 241, 257, 269, 349, 461, 467, 631, 701, 3967, 8191, 155383]

private lemma verifiedPrimes_prime : ∀ r ∈ verifiedPrimes, r.Prime ∧ r ≠ 2 ∧ r ≠ zVal := by
  intro r hr
  simp only [verifiedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    refine ⟨by norm_num, by decide, by decide⟩

private def checkMersenneWits (wits : List (ℕ × ℕ)) : Bool :=
  (List.range 61).all fun k =>
    if k < 2 || [2, 3, 5, 7, 13, 17, 19, 31].contains k then true
    else
      match wits.find? (fun x => x.1 == k) with
      | some (_, d) =>
        let v := 2 ^ k - 1
        decide (1 < d ∧ d < v ∧ v % d = 0)
      | none => false

private lemma checkMersenneWits_sound (wits : List (ℕ × ℕ))
    (hok : checkMersenneWits wits = true) {k : ℕ} (hk2 : 2 ≤ k) (hk60 : k ≤ 60)
    (hp : (2 ^ k - 1).Prime) : 2 ^ k - 1 ∈ R0List := by
  have hall := List.all_eq_true.mp hok k (List.mem_range.mpr (by omega))
  by_cases hmem : k ∈ ([2, 3, 5, 7, 13, 17, 19, 31] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exfalso
    have hcond : (k < 2 || [2, 3, 5, 7, 13, 17, 19, 31].contains k) = false := by
      simp [show ¬ k < 2 by omega, hmem]
    rw [hcond, if_neg (by decide)] at hall
    cases hfind : wits.find? (fun x => x.1 == k) with
    | none => rw [hfind] at hall; simp at hall
    | some xd =>
      rw [hfind] at hall
      rcases xd with ⟨_, d⟩
      simp only [decide_eq_true_eq] at hall
      have hdvd : d ∣ 2 ^ k - 1 := Nat.dvd_of_mod_eq_zero hall.2.2
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private def checkZ1Wits (wits : List (ℕ × ℕ)) : Bool :=
  (List.range 22).all fun m =>
    if m == 0 || m == 7 then true
    else
      match wits.find? (fun x => x.1 == m) with
      | some (_, d) =>
        let v := 2 ^ (2 * m) * zVal - 1
        decide (1 < d ∧ d < v ∧ v % d = 0)
      | none => false

private lemma checkZ1Wits_sound (wits : List (ℕ × ℕ))
    (hok : checkZ1Wits wits = true) {m : ℕ} (hm1 : 1 ≤ m) (hm21 : m ≤ 21)
    (hp : (2 ^ (2 * m) * zVal - 1).Prime) : 2 ^ (2 * m) * zVal - 1 ∈ R0List := by
  have hall := List.all_eq_true.mp hok m (List.mem_range.mpr (by omega))
  by_cases h7 : m = 7
  · subst h7; decide
  · exfalso
    have hcond : (m == 0 || m == 7) = false := by
      simp [show m ≠ 0 by omega, h7]
    rw [hcond, if_neg (by decide)] at hall
    cases hfind : wits.find? (fun x => x.1 == m) with
    | none => rw [hfind] at hall; simp at hall
    | some xd =>
      rw [hfind] at hall
      rcases xd with ⟨_, d⟩
      simp only [decide_eq_true_eq] at hall
      have hdvd : d ∣ 2 ^ (2 * m) * zVal - 1 := Nat.dvd_of_mod_eq_zero hall.2.2
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma tail_prod_le {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ zVal)
    (hg0 : ∀ p ∈ S, gFunc p = 0)
    (hnotR0 : ∀ p ∈ S, p ∉ R0List)
    (mwits zwits : List (ℕ × ℕ))
    (hmok : checkMersenneWits mwits = true)
    (hzok : checkZ1Wits zwits = true) :
    ∏ p ∈ S, B p ≤ (tailNum : ℚ) / (tailDen : ℚ) := by
  let TM : Finset ℕ := S.filter (fun p => (p + 1).factorization zVal = 0)
  let TZ1 : Finset ℕ := S.filter (fun p => (p + 1).factorization zVal = 1)
  let TZ2 : Finset ℕ := S.filter (fun p => 2 ≤ (p + 1).factorization zVal)
  have hpart : S = TM ∪ (TZ1 ∪ TZ2) := by
    ext p
    simp only [TM, TZ1, TZ2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases Nat.eq_zero_or_pos ((p + 1).factorization zVal) with h0 | hpos
      · exact Or.inl ⟨hp, h0⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hge2
        · exact Or.inr (Or.inl ⟨hp, h1.symm⟩)
        · exact Or.inr (Or.inr ⟨hp, hge2⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint TM (TZ1 ∪ TZ2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h0 := (Finset.mem_filter.mp hp1).2
    rcases Finset.mem_union.mp hp2 with h | h <;> have := (Finset.mem_filter.mp h).2 <;> omega
  have hd2 : Disjoint TZ1 TZ2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2]
  have hTM_le : ∏ p ∈ TM, B p ≤ ((2 ^ 59 : ℕ) : ℚ) / ((2 ^ 59 - 1 : ℕ) : ℚ) := by
    have hform : ∀ p ∈ TM, ∃ k : ℕ, 61 ≤ k ∧ p = 2 ^ k - 1 := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hj0 := (Finset.mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj0, pow_zero, mul_one] at hfeq
      set k := (p + 1).factorization 2
      have hpeq : p = 2 ^ k - 1 := by omega
      have hpp := (hPrime p hpS).1
      have hp3 : 3 ≤ p := by
        have := hpp.two_le
        have := (hPrime p hpS).2.1
        omega
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have : k = 0 ∨ k = 1 := by omega
        rcases this with hk | hk <;> rw [hk] at hpeq <;> omega
      have hk61 : 61 ≤ k := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq ▸ checkMersenneWits_sound mwits hmok hk2 (by omega) (hpeq ▸ hpp))
      exact ⟨k, hk61, hpeq⟩
    have htb := tail_bound TM.card TM (2 ^ 61 - 1) rfl (by decide)
      (fun p hp => by
        obtain ⟨k, hk, rfl⟩ := hform p hp
        have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
        omega)
      (fun p hp q hq hlt => by
        obtain ⟨kp, hkp, rfl⟩ := hform p hp
        obtain ⟨kq, hkq, rfl⟩ := hform q hq
        have hklt : kp < kq := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : kq ≤ kp)
          omega
        have hpow : 2 * 2 ^ kp ≤ 2 ^ kq := by
          calc 2 * 2 ^ kp = 2 ^ (kp + 1) := by ring
            _ ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide) hklt
        omega)
    refine htb.trans_eq ?_
    norm_num
  have hTZ1_le : ∏ p ∈ TZ1, B p ≤ ((2 ^ 42 * zVal : ℕ) : ℚ) / ((2 ^ 42 * zVal - 1 : ℕ) : ℚ) := by
    have hform : ∀ p ∈ TZ1, ∃ m : ℕ, 22 ≤ m ∧ p = 2 ^ (2 * m) * zVal - 1 := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hj1 := (Finset.mem_filter.mp hp).2
      have hfeq := gFunc_eq_zero_form (hg0 p hpS)
      rw [hj1, pow_one] at hfeq
      set k := (p + 1).factorization 2
      have hpeq : p = 2 ^ k * zVal - 1 := by omega
      have hpp := (hPrime p hpS).1
      have hk1 : 1 ≤ k := by
        have h2d : 2 ∣ p + 1 := by
          rcases hpp.eq_two_or_odd with h2 | hodd
          · exact ((hPrime p hpS).2.1 h2).elim
          · omega
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
      have hkeven : k % 2 = 0 := by
        by_contra hodd
        have h2mod : 2 ^ k % 3 = 2 := by
          obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
          rw [ht, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
          norm_num
        have hzmod : zVal % 3 = 2 := by decide
        have hp_gt3 : 3 < p := by
          have h1 : 2 * zVal ≤ 2 ^ k * zVal :=
            Nat.mul_le_mul_right zVal (Nat.le_self_pow (by omega) 2)
          have hz4 := zVal_ge_four
          omega
        have h3d : 3 ∣ p := by
          apply Nat.dvd_of_mod_eq_zero
          have hmul : (2 ^ k * zVal) % 3 = 1 := by rw [Nat.mul_mod, h2mod, hzmod]
          have hpos : 1 ≤ 2 ^ k * zVal :=
            Nat.mul_pos (Nat.pow_pos (by decide)) (by have := zVal_ge_four; omega)
          omega
        rcases hpp.eq_one_or_self_of_dvd 3 h3d with h1 | h2 <;> omega
      obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hpeq' : p = 2 ^ (2 * m) * zVal - 1 := by rw [← hm]; exact hpeq
      have hm22 : 22 ≤ m := by
        by_contra hlt
        exact hnotR0 p hpS (hpeq' ▸ checkZ1Wits_sound zwits hzok hm1 (by omega) (hpeq' ▸ hpp))
      exact ⟨m, hm22, hpeq'⟩
    have hz1_ge4 : 4 ≤ 2 ^ 44 * zVal - 1 := by unfold zVal; norm_num
    have htb := tail_bound TZ1.card TZ1 (2 ^ 44 * zVal - 1) rfl hz1_ge4
      (fun p hp => by
        obtain ⟨m, hm, rfl⟩ := hform p hp
        have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 44 ≤ 2 * m)
        have hmul := Nat.mul_le_mul_right zVal hle
        omega)
      (fun p hp q hq hlt => by
        obtain ⟨mp, hmp, rfl⟩ := hform p hp
        obtain ⟨mq, hmq, rfl⟩ := hform q hq
        have hmlt : mp < mq := by
          by_contra hge
          have := Nat.mul_le_mul_right zVal (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 * mq ≤ 2 * mp))
          omega
        have hpow : 2 * 2 ^ (2 * mp) ≤ 2 ^ (2 * mq) := by
          calc 2 * 2 ^ (2 * mp) = 2 ^ (2 * mp + 1) := by ring
            _ ≤ 2 ^ (2 * mq) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul := Nat.mul_le_mul_right zVal hpow
        have hre : 2 * (2 ^ (2 * mp) * zVal) ≤ 2 ^ (2 * mq) * zVal := by
          simpa [mul_assoc] using hmul
        have hpos : 1 ≤ 2 ^ (2 * mp) * zVal :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (by have := zVal_ge_four; omega)
        omega)
    refine htb.trans_eq ?_
    have h44 : 1 ≤ 2 ^ 44 * zVal := by unfold zVal; norm_num
    have h42 : 1 ≤ 2 ^ 42 * zVal := by unfold zVal; norm_num
    rw [Nat.cast_sub h44, Nat.cast_sub h42]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hz1 : (4 : ℚ) ≤ (zVal : ℚ) := by exact_mod_cast zVal_ge_four
    have hd1 : (2 : ℚ) ^ 44 * (zVal : ℚ) - 1 - 3 ≠ 0 := by linarith
    have hd2 : (2 : ℚ) ^ 42 * (zVal : ℚ) - 1 ≠ 0 := by linarith
    field_simp [hd1, hd2]
    ring
  have hTZ2_le : ∏ p ∈ TZ2, B p ≤ ((zVal ^ 2 + 2 : ℕ) : ℚ) / ((zVal ^ 2 - 2 : ℕ) : ℚ) := by
    set J : Finset ℕ := TZ2.image (fun p => (p + 1).factorization zVal)
    rw [← Finset.prod_fiberwise_of_maps_to (s := TZ2) (t := J)
      (g := fun p => (p + 1).factorization zVal) (f := B)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    have hfib : ∀ j ∈ J,
        ∏ p ∈ TZ2.filter (fun p => (p + 1).factorization zVal = j), B p ≤
          ((zVal ^ j : ℕ) : ℚ) / (((zVal ^ j : ℕ) : ℚ) - 2) := by
      intro j hj
      obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hj
      have hj2 : 2 ≤ (p₀ + 1).factorization zVal := (Finset.mem_filter.mp hp₀).2
      let Fj := TZ2.filter (fun p => (p + 1).factorization zVal = (p₀ + 1).factorization zVal)
      have hform : ∀ p ∈ Fj, ∃ k : ℕ, 1 ≤ k ∧ p = 2 ^ k * zVal ^ ((p₀ + 1).factorization zVal) - 1 := by
        intro p hp
        have hpTZ2 := (Finset.mem_filter.mp hp).1
        have hpS := (Finset.mem_filter.mp hpTZ2).1
        have hj_eq := (Finset.mem_filter.mp hp).2
        have hfeq := gFunc_eq_zero_form (hg0 p hpS)
        rw [hj_eq] at hfeq
        have hpp := (hPrime p hpS).1
        have hk1 : 1 ≤ (p + 1).factorization 2 := by
          have h2d : 2 ∣ p + 1 := by
            rcases hpp.eq_two_or_odd with h2 | hodd
            · exact ((hPrime p hpS).2.1 h2).elim
            · omega
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2d
        exact ⟨(p + 1).factorization 2, hk1, by omega⟩
      set Z := zVal ^ ((p₀ + 1).factorization zVal)
      have hZ_ge4 : 4 ≤ Z := zVal_sq_ge_four.trans (Nat.pow_le_pow_right (by have := zVal_ge_four; omega) hj2)
      have hzj_ge4 : 4 ≤ 2 * Z - 1 := by omega
      have htb := tail_bound Fj.card Fj (2 * Z - 1) rfl hzj_ge4
        (fun p hp => by
          obtain ⟨k, hk, hp_eq⟩ := hform p hp
          have h2le : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by ring
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
          have := Nat.mul_le_mul_right Z h2le
          omega)
        (fun p hp q hq hlt => by
          obtain ⟨kp, hkp, hp_eq⟩ := hform p hp
          obtain ⟨kq, hkq, hq_eq⟩ := hform q hq
          have hklt : kp < kq := by
            by_contra hge
            have := Nat.mul_le_mul_right Z
              (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : kq ≤ kp))
            omega
          have hpow : 2 * 2 ^ kp ≤ 2 ^ kq := by
            calc 2 * 2 ^ kp = 2 ^ (kp + 1) := by ring
              _ ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide) hklt
          have hmul := Nat.mul_le_mul_right Z hpow
          have hre : 2 * (2 ^ kp * Z) ≤ 2 ^ kq * Z := by
            simpa [mul_assoc] using hmul
          have hpos : 1 ≤ 2 ^ kp * Z :=
            Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
          omega)
      refine htb.trans_eq ?_
      have hposz : 1 ≤ 2 * Z := by omega
      rw [Nat.cast_sub hposz, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hz4 : (4 : ℚ) ≤ (Z : ℚ) := by exact_mod_cast hZ_ge4
      have hdiv : (2 * (Z : ℚ) - 1 + 1) / (2 * (Z : ℚ) - 1 - 3) = (Z : ℚ) / ((Z : ℚ) - 2) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]
        ring
      exact hdiv
    have htb2 := tail_bound_z2 zVal zVal_ge_four J.card J 2 rfl (le_refl 2) (fun j hj => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hp).2)
    have heq2 : (((zVal ^ 2 : ℕ) : ℚ) + 2) / (((zVal ^ 2 : ℕ) : ℚ) - 2) =
        ((zVal ^ 2 + 2 : ℕ) : ℚ) / ((zVal ^ 2 - 2 : ℕ) : ℚ) := by
      have h2 : 2 ≤ zVal ^ 2 := by have := zVal_sq_ge_four; omega
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_ofNat]
    refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun p hp =>
      (B_pos (hPrime p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.two_le).le) hfib).trans
      (htb2.trans_eq heq2)
  have h1p : 0 ≤ ∏ p ∈ TM, B p :=
    Finset.prod_nonneg fun p hp => (B_pos (hPrime p (Finset.mem_filter.mp hp).1).1.two_le).le
  have h2p : 0 ≤ ∏ p ∈ TZ1, B p :=
    Finset.prod_nonneg fun p hp => (B_pos (hPrime p (Finset.mem_filter.mp hp).1).1.two_le).le
  have h3p : 0 ≤ ∏ p ∈ TZ2, B p :=
    Finset.prod_nonneg fun p hp => (B_pos (hPrime p (Finset.mem_filter.mp hp).1).1.two_le).le
  have hTM_nn : (0 : ℚ) ≤ ((2 ^ 59 : ℕ) : ℚ) / ((2 ^ 59 - 1 : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hTZ1_nn : (0 : ℚ) ≤ ((2 ^ 42 * zVal : ℕ) : ℚ) / ((2 ^ 42 * zVal - 1 : ℕ) : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmul := mul_le_mul hTM_le (mul_le_mul hTZ1_le hTZ2_le h3p hTZ1_nn)
    (mul_nonneg h2p h3p) hTM_nn
  refine hmul.trans_eq ?_
  rw [div_mul_div_comm, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, ← mul_assoc]
  rfl

/- Section 3: Pure-Bool certificate verifier and soundness theorem -/

private inductive LinearWit where
  | ez
  | ip
  | m3
  | cp (d : ℕ)
  | so (r : ℕ)
  | uo (r : ℕ)
  | sq (r : ℕ)
  | sn (r : ℕ)
  deriving Repr

private inductive Cert where
  | ovf
  | udf
  | dr (m : ℕ) (cOut : Cert)
  | br (m : ℕ) (cIn cOut : Cert)
  | rf (q pf : ℕ) (nxt : Cert)
  | rd (q newLB pf : ℕ) (wits : List (ℕ × ℕ)) (nxt : Cert)
  | rl (q newLB pf k0 : ℕ) (lwits : List LinearWit) (nxt : Cert)
  | bp (q pm : ℕ) (extra : List ℕ) (cIn cOut : Cert)

private structure State where
  pIn : List ℕ
  used : List ℕ
  hasMod2 : Bool
  roots : List ℕ
  lbs : List (ℕ × ℕ)

private def prodNum : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x + 1) * prodNum xs

private def prodDen : List ℕ → ℕ
  | [] => 1
  | x :: xs => x * prodDen xs

private def prodBNum : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x + 1) * prodBNum xs

private def prodBDen : List ℕ → ℕ
  | [] => 1
  | x :: xs => (x - 1) * prodBDen xs

private def lookupLB : List (ℕ × ℕ) → ℕ → ℕ
  | [], q => 2 * q - 1
  | (k, v) :: rest, q => if k == q then v else lookupLB rest q

private def addUnique (xs acc : List ℕ) : List ℕ :=
  xs.foldl (fun a x => if a.contains x then a else x :: a) acc

private def genDs (limit q : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | r :: rs =>
    let rest := genDs limit q rs
    rest ++ (rest.map (· * r)).filter (fun d => decide (2 * d * q - 1 < limit))

private def checkKilled (st : State) (wits : List (ℕ × ℕ)) (p : ℕ) : Bool :=
  if p == zVal || st.pIn.contains p || (st.hasMod2 && p % 3 == 2) then true
  else
    match wits.find? (fun x => x.1 == p) with
    | some (_, d) => decide (1 < d ∧ d < p ∧ p % d = 0)
    | none => false

private def checkPow2 (st : State) (oldLB newLB : ℕ) (wits : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => false
  | cur, fuel + 1 =>
    if newLB ≤ cur - 1 then true
    else
      let ok := if cur - 1 < oldLB then true else checkKilled st wits (cur - 1)
      ok && checkPow2 st oldLB newLB wits (2 * cur) fuel

private def checkLinearWit (st : State) (q pf k : ℕ) : LinearWit → Bool
  | .ez => k * q - 1 == zVal
  | .ip => st.pIn.contains (k * q - 1)
  | .m3 => st.hasMod2 && (k * q - 1) % 3 == 2
  | .cp d =>
    let p := k * q - 1
    decide (1 < d ∧ d < p ∧ p % d = 0)
  | .so r => verifiedPrimes.contains r && decide (r < q ∧ k % r = 0)
  | .uo r => st.used.contains r && decide (k % r = 0)
  | .sq r => verifiedPrimes.contains r && decide (r ≠ zVal ∧ (k * q) % (r * r) = 0)
  | .sn r => verifiedPrimes.contains r && decide (r ≠ zVal ∧ k % r = 0 ∧ r < pf) && !(st.pIn.contains r)

private def checkLinear (st : State) (q newLB pf : ℕ) : ℕ → List LinearWit → Bool
  | k, [] => decide (newLB ≤ k * q - 1)
  | k, w :: ws => checkLinearWit st q pf k w && checkLinear st q newLB pf (k + 2) ws

private def checkCert : Cert → State → Bool
  | .ovf, st => decide (2 * prodDen st.pIn ≤ prodNum st.pIn)
  | .udf, st =>
    let openQs := st.pIn.filter (fun q => !(st.used.contains q))
    let openLBs := openQs.map (lookupLB st.lbs)
    if !(openLBs.all (fun x => decide (2 ≤ x))) || !(st.roots.all (fun m => decide (2 ≤ m))) then false
    else
      let num := prodNum st.pIn * prodBNum st.roots * prodBNum openLBs * tailNum
      let den := prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen
      decide (num * lowDen ≤ den * lowNum)
  | .dr m cOut, st =>
    if !(st.roots.contains m) || st.pIn.contains m || m == 0 then false
    else if !(decide (2 * prodDen st.pIn * m ≤ prodNum st.pIn * (m + 1))) then false
    else checkCert cOut { st with roots := st.roots.filter (fun x => x != m) }
  | .br m cIn cOut, st =>
    if !(st.roots.contains m) || st.pIn.contains m then false
    else
      let stIn := { st with
        pIn := m :: st.pIn
        hasMod2 := st.hasMod2 || (m % 3 == 2)
        roots := st.roots.filter (fun x => x != m) }
      let stOut := { st with roots := st.roots.filter (fun x => x != m) }
      checkCert cIn stIn && checkCert cOut stOut
  | .rf q pf nxt, st =>
    if pf < 2 then false
    else if !(decide (2 * prodDen st.pIn * (pf - 1) ≤ prodNum st.pIn * pf)) then false
    else checkCert nxt { st with lbs := (q, pf) :: st.lbs }
  | .rd q newLB pf wits nxt, st =>
    if !(st.pIn.contains q) || q < 2 || pf < 2 then false
    else
      let oldLB := lookupLB st.lbs q
      if newLB < oldLB then false
      else if !(decide (2 * prodDen st.pIn * (pf - 1) ≤ prodNum st.pIn * pf)) then false
      else if !(decide (newLB ≤ 2 * q * min pf zVal - 1)) then false
      else
        let openAbove := st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r))
        let Ds := genDs newLB q openAbove
        let fuel := Nat.log2 newLB + 3
        if !(Ds.all (fun d => checkPow2 st oldLB newLB wits (2 * d * q) fuel)) then false
        else checkCert nxt { st with lbs := (q, newLB) :: st.lbs }
  | .rl q newLB pf k0 lwits nxt, st =>
    if !(st.pIn.contains q) || q < 2 || pf < 2 then false
    else
      let oldLB := lookupLB st.lbs q
      if newLB < oldLB then false
      else if !(decide (2 * prodDen st.pIn * (pf - 1) ≤ prodNum st.pIn * pf)) then false
      else if k0 < 2 || k0 % 2 != 0 then false
      else if !(k0 == 2 || decide ((k0 - 2) * q - 1 < oldLB)) then false
      else if !(checkLinear st q newLB pf k0 lwits) then false
      else checkCert nxt { st with lbs := (q, newLB) :: st.lbs }
  | .bp q pm extra cIn cOut, st =>
    if !(st.pIn.contains q) || st.used.contains q || st.pIn.contains pm || pm == zVal || pm < 2 then false
    else if (pm + 1) % q != 0 then false
    else if lookupLB st.lbs q != pm then false
    else if !(extra.all (fun r => verifiedPrimes.contains r && decide (r ≠ zVal ∧ (pm + 1) % r = 0))) then false
    else
      let stIn := { st with
        pIn := addUnique (pm :: extra) st.pIn
        used := q :: (extra ++ st.used)
        hasMod2 := st.hasMod2 || (pm % 3 == 2) || extra.any (fun r => r % 3 == 2) }
      let stOut := { st with lbs := (q, pm + 1) :: st.lbs }
      checkCert cIn stIn && checkCert cOut stOut

private def StateValid (P : Finset ℕ) (st : State) : Prop :=
  st.pIn.Nodup ∧
  (∀ p ∈ st.pIn, p ∈ P) ∧
  (∀ q ∈ st.used, ∀ p ∈ P, p ∉ st.pIn → ¬ q ∣ p + 1) ∧
  (st.hasMod2 = true → ∀ p ∈ P, p ∉ st.pIn → p % 3 ≠ 2) ∧
  (∀ r ∈ R0List, r ∈ P → r ∈ st.pIn ∨ r ∈ st.roots) ∧
  (∀ x ∈ st.lbs, ∀ p ∈ P, p ∉ st.pIn → gFunc p = x.1 → x.2 ≤ p)

private lemma prodNum_div_prodDen : ∀ (xs : List ℕ), xs.Nodup → (∀ x ∈ xs, 0 < x) →
    ∏ x ∈ xs.toFinset, (((x : ℚ) + 1) / (x : ℚ)) = (prodNum xs : ℚ) / (prodDen xs : ℚ) := by
  intro xs
  induction xs with
  | nil => intro _ _; simp [prodNum, prodDen]
  | cons a rest ih =>
    intro hnd hpos
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_r⟩
    have hmem : a ∉ rest.toFinset := by simpa using ha_not
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (hpos a List.mem_cons_self)
    have hden_pos : 0 < prodDen rest := by
      clear ih hnd hnd_r ha_not hmem hpos ha_pos
      induction rest with
      | nil => decide
      | cons b bs ihb =>
        exact Nat.mul_pos (hrest_pos b List.mem_cons_self)
          (ihb (fun x hx => hrest_pos x (List.mem_cons_of_mem b hx)))
    rw [List.toFinset_cons, Finset.prod_insert hmem, ih hnd_r hrest_pos]
    simp only [prodNum, prodDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [div_mul_div_comm]

private lemma prodDen_pos : ∀ (xs : List ℕ), (∀ x ∈ xs, 0 < x) → 0 < prodDen xs := by
  intro xs
  induction xs with
  | nil => intro _; decide
  | cons a rest ih =>
    intro h
    exact Nat.mul_pos (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma prodBDen_pos : ∀ (xs : List ℕ), (∀ x ∈ xs, 2 ≤ x) → 0 < prodBDen xs := by
  intro xs
  induction xs with
  | nil => intro _; decide
  | cons a rest ih =>
    intro h
    have ha := h a List.mem_cons_self
    exact Nat.mul_pos (by omega) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma prodB_list_ge : ∀ (xs : List ℕ), (∀ x ∈ xs, 2 ≤ x) →
    ∏ x ∈ xs.toFinset, B x ≤ (prodBNum xs : ℚ) / (prodBDen xs : ℚ) := by
  intro xs
  induction xs with
  | nil => intro _; simp [prodBNum, prodBDen]
  | cons a rest ih =>
    intro hge
    have ha : 2 ≤ a := hge a List.mem_cons_self
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hih := ih hrest
    have hden : 0 < prodBDen rest := prodBDen_pos rest hrest
    have hBa : B a = ((a + 1 : ℕ) : ℚ) / ((a - 1 : ℕ) : ℚ) := by
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    have hsplit : (prodBNum (a :: rest) : ℚ) / (prodBDen (a :: rest) : ℚ) =
        B a * ((prodBNum rest : ℚ) / (prodBDen rest : ℚ)) := by
      simp only [prodBNum, prodBDen, Nat.cast_mul, hBa]
      rw [div_mul_div_comm]
    rw [hsplit, List.toFinset_cons]
    by_cases hmem : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem hmem]
      calc ∏ x ∈ rest.toFinset, B x
          ≤ 1 * ((prodBNum rest : ℚ) / (prodBDen rest : ℚ)) := by rw [one_mul]; exact hih
        _ ≤ B a * ((prodBNum rest : ℚ) / (prodBDen rest : ℚ)) :=
            mul_le_mul_of_nonneg_right (one_le_B ha) (by positivity)
    · rw [Finset.prod_insert hmem]
      exact mul_le_mul_of_nonneg_left hih (B_pos ha).le

private lemma prodB_map_ge : ∀ (xs : List ℕ) (f : ℕ → ℕ), xs.Nodup → (∀ x ∈ xs, 2 ≤ f x) →
    ∏ x ∈ xs.toFinset, B (f x) = (prodBNum (xs.map f) : ℚ) / (prodBDen (xs.map f) : ℚ) := by
  intro xs f
  induction xs with
  | nil => intro _ _; simp [prodBNum, prodBDen]
  | cons a rest ih =>
    intro hnd hge
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_r⟩
    have hmem : a ∉ rest.toFinset := by simpa using ha_not
    have ha : 2 ≤ f a := hge a List.mem_cons_self
    have hrest : ∀ x ∈ rest, 2 ≤ f x := fun x hx => hge x (List.mem_cons_of_mem a hx)
    have hBa : B (f a) = ((f a + 1 : ℕ) : ℚ) / ((f a - 1 : ℕ) : ℚ) := by
      dsimp only [B]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ f a), Nat.cast_one]
    rw [List.toFinset_cons, Finset.prod_insert hmem, ih hnd_r hrest]
    simp only [List.map_cons, prodBNum, prodBDen, Nat.cast_mul, hBa]
    rw [div_mul_div_comm]

private lemma prod_subset_le {P S : Finset ℕ} (hSP : S ⊆ P) (hP : ∀ p ∈ P, 0 < p) :
    ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
  rw [← Finset.prod_sdiff hSP]
  have h1 : 1 ≤ ∏ p ∈ P \ S, (((p : ℚ) + 1) / (p : ℚ)) :=
    one_le_prod_rat _ _ fun p hp => by
      have hp' : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hP p (Finset.mem_sdiff.mp hp).1)
      rw [one_le_div hp']
      linarith
  have h2 : 0 ≤ ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hP p (hSP hp))
      positivity
  calc ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))
      = 1 * ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) := (one_mul _).symm
    _ ≤ (∏ p ∈ P \ S, (((p : ℚ) + 1) / (p : ℚ))) * ∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ)) :=
        mul_le_mul_of_nonneg_right h1 h2

private lemma floor_valid {P : Finset ℕ} (hD : H3Data P) {st : State} (hV : StateValid P st)
    {pf : ℕ} (hpf2 : 2 ≤ pf) (hchk : 2 * prodDen st.pIn * (pf - 1) ≤ prodNum st.pIn * pf) :
    ∀ p ∈ P, p ∉ st.pIn → pf ≤ p := by
  intro p hpP hpNot
  by_contra hlt
  have hp_le : p ≤ pf - 1 := by omega
  have hp_pos : 0 < p := (hD.prime p hpP).1.pos
  have hsub : insert p st.pIn.toFinset ⊆ P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hpP
    · exact hV.2.1 x (List.mem_toFinset.mp hx')
  have hp_nmem : p ∉ st.pIn.toFinset := by simpa using hpNot
  have hprod_le := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
  rw [Finset.prod_insert hp_nmem,
    prodNum_div_prodDen st.pIn hV.1 (fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)] at hprod_le
  have hstep : ((pf : ℚ) / ((pf - 1 : ℕ) : ℚ)) ≤ ((p : ℚ) + 1) / (p : ℚ) := by
    have h1 : (0 : ℚ) < ((pf - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
    rw [div_le_div_iff₀ h1 h2]
    have hple : (p : ℚ) ≤ ((pf - 1 : ℕ) : ℚ) := by exact_mod_cast hp_le
    have hpf_eq : (pf : ℚ) = ((pf - 1 : ℕ) : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ pf)]; push_cast; ring
    nlinarith
  have h2le : (2 : ℚ) ≤ ((pf : ℚ) / ((pf - 1 : ℕ) : ℚ)) * ((prodNum st.pIn : ℚ) / (prodDen st.pIn : ℚ)) := by
    have hden_pos : (0 : ℚ) < (prodDen st.pIn : ℚ) :=
      Nat.cast_pos.mpr (prodDen_pos st.pIn fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)
    have hpfm : (0 : ℚ) < ((pf - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hpfm hden_pos)]
    have hcast : ((2 * prodDen st.pIn * (pf - 1) : ℕ) : ℚ) ≤ ((prodNum st.pIn * pf : ℕ) : ℚ) := by
      exact_mod_cast hchk
    push_cast at hcast
    linarith
  have hnum_nn : (0 : ℚ) ≤ (prodNum st.pIn : ℚ) / (prodDen st.pIn : ℚ) := by positivity
  have h2le' : (2 : ℚ) ≤ (((p : ℚ) + 1) / (p : ℚ)) * ((prodNum st.pIn : ℚ) / (prodDen st.pIn : ℚ)) :=
    h2le.trans (mul_le_mul_of_nonneg_right hstep hnum_nn)
  linarith [hD.prod_lt]

private lemma lookupLB_valid {P : Finset ℕ} (hD : H3Data P) {st : State} (hV : StateValid P st)
    (q : ℕ) : ∀ p ∈ P, p ∉ st.pIn → gFunc p = q → lookupLB st.lbs q ≤ p := by
  have aux : ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, ∀ p ∈ P, p ∉ st.pIn → gFunc p = x.1 → x.2 ≤ p) →
      ∀ p ∈ P, p ∉ st.pIn → gFunc p = q → lookupLB l q ≤ p := by
    intro l
    induction l with
    | nil =>
      intro _ p hpP _ hgp
      dsimp only [lookupLB]
      by_cases hq0 : q = 0
      · subst hq0; omega
      · have hg := gFunc_ne_zero (hgp.symm ▸ hq0)
        rw [hgp] at hg
        have h2d : 2 ∣ p + 1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime p hpP).2.1 h2).elim
          · omega
        have hcop : Nat.Coprime 2 q := coprime_two_of_prime hg.1 hg.2.1
        have h2q : 2 * q ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1
        have hle := Nat.le_of_dvd (by omega) h2q
        omega
    | cons kv rest ih =>
      intro hl p hpP hpNot hgp
      rcases kv with ⟨k, v⟩
      dsimp only [lookupLB]
      split_ifs with hk
      · have hkeq : k = q := by simpa using hk
        exact hl (k, v) List.mem_cons_self p hpP hpNot (hgp.trans hkeq.symm)
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) p hpP hpNot hgp
  exact aux st.lbs hV.2.2.2.2.2

private lemma addUnique_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (addUnique xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; exact h
  | cons x rest ih =>
    intro acc h
    dsimp only [addUnique, List.foldl_cons]
    refine ih _ ?_
    split_ifs with hc
    · exact h
    · refine List.nodup_cons.mpr ⟨?_, h⟩
      intro hm
      exact hc (List.contains_iff_mem.mpr hm)

private lemma mem_addUnique : ∀ (xs acc : List ℕ) (y : ℕ),
    y ∈ addUnique xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [addUnique]
  | cons x rest ih =>
    intro acc y
    rw [addUnique, List.foldl_cons]
    change y ∈ addUnique rest (if acc.contains x then acc else x :: acc) ↔ y ∈ x :: rest ∨ y ∈ acc
    rw [ih]
    split_ifs with hc
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      simp only [List.mem_cons]
      constructor
      · rintro (hr | ha)
        · exact Or.inl (Or.inr hr)
        · exact Or.inr ha
      · rintro ((rfl | hr) | ha)
        · exact Or.inr hx
        · exact Or.inl hr
        · exact Or.inr ha
    · simp only [List.mem_cons]
      tauto

private lemma genDs_complete (limit q : ℕ) : ∀ (rs : List ℕ) (T : Finset ℕ),
    T ⊆ rs.toFinset → (∀ r ∈ rs, 1 ≤ r) → 2 * (∏ r ∈ T, r) * q - 1 < limit →
    (∏ r ∈ T, r) ∈ genDs limit q rs := by
  intro rs
  induction rs with
  | nil =>
    intro T hT _ _
    have hTe : T = ∅ := Finset.subset_empty.mp (by simpa using hT)
    subst hTe
    simp [genDs]
  | cons r rest ih =>
    intro T hT hpos hlt
    dsimp only [genDs]
    rw [List.mem_append]
    by_cases hrT : r ∈ T
    · right
      rw [List.mem_filter, List.mem_map]
      have hsub : T.erase r ⊆ rest.toFinset := by
        intro x hx
        have hxm := Finset.mem_erase.mp hx
        have hxin := hT hxm.2
        rw [List.toFinset_cons, Finset.mem_insert] at hxin
        exact hxin.resolve_left hxm.1
      have hmul_eq : (∏ x ∈ T.erase r, x) * r = ∏ x ∈ T, x := by
        rw [mul_comm, Finset.mul_prod_erase T (fun x => x) hrT]
      have hle : ∏ x ∈ T.erase r, x ≤ ∏ x ∈ T, x := by
        rw [← hmul_eq]
        exact Nat.le_mul_of_pos_right _ (hpos r List.mem_cons_self)
      have hlt' : 2 * (∏ x ∈ T.erase r, x) * q - 1 < limit := by
        have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hle)
        omega
      refine ⟨⟨∏ x ∈ T.erase r, x,
        ih (T.erase r) hsub (fun x hx => hpos x (List.mem_cons_of_mem r hx)) hlt',
        hmul_eq⟩, ?_⟩
      simp [hlt]
    · left
      have hsub : T ⊆ rest.toFinset := by
        intro x hx
        have hxin := hT hx
        rw [List.toFinset_cons, Finset.mem_insert] at hxin
        exact hxin.resolve_left (fun heq => hrT (heq ▸ hx))
      exact ih T hsub (fun x hx => hpos x (List.mem_cons_of_mem r hx)) hlt

private lemma checkPow2_sound (st : State) (oldLB newLB : ℕ) (wits : List (ℕ × ℕ)) :
    ∀ (fuel cur : ℕ), checkPow2 st oldLB newLB wits cur fuel = true →
      ∀ m : ℕ, oldLB ≤ 2 ^ m * cur - 1 → 2 ^ m * cur - 1 < newLB →
        checkKilled st wits (2 ^ m * cur - 1) = true := by
  intro fuel
  induction fuel with
  | zero => intro cur h; simp [checkPow2] at h
  | succ fuel ih =>
    intro cur h m hlo hhi
    unfold checkPow2 at h
    by_cases hge : newLB ≤ cur - 1
    · have h1 : cur ≤ 2 ^ m * cur := Nat.le_mul_of_pos_left cur (Nat.pow_pos (by decide))
      omega
    · rw [if_neg hge, Bool.and_eq_true] at h
      cases m with
      | zero =>
        simp only [pow_zero, one_mul] at hlo hhi ⊢
        have hok := h.1
        rw [if_neg (by omega)] at hok
        exact hok
      | succ m' =>
        have heq : 2 ^ (m' + 1) * cur = 2 ^ m' * (2 * cur) := by ring
        rw [heq] at hlo hhi ⊢
        exact ih (2 * cur) h.2 m' hlo hhi

private lemma checkKilled_contradiction {P : Finset ℕ} (hD : H3Data P) {st : State}
    (hV : StateValid P st) {wits : List (ℕ × ℕ)} {p : ℕ}
    (hpP : p ∈ P) (hpNot : p ∉ st.pIn) (hk : checkKilled st wits p = true) : False := by
  unfold checkKilled at hk
  by_cases h1 : (p == zVal || st.pIn.contains p || (st.hasMod2 && p % 3 == 2)) = true
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
    rcases h1 with (rfl | hin) | ⟨hm2, hmod⟩
    · exact (hD.prime zVal hpP).2.2 rfl
    · exact hpNot hin
    · exact hV.2.2.2.1 hm2 p hpP hpNot hmod
  · rw [if_neg h1] at hk
    cases hfind : wits.find? (fun x => x.1 == p) with
    | none => rw [hfind] at hk; simp at hk
    | some xd =>
      rw [hfind] at hk
      rcases xd with ⟨_, d⟩
      simp only [decide_eq_true_eq] at hk
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hk.2.2
      rcases (hD.prime p hpP).1.eq_one_or_self_of_dvd d hdvd with h1' | h2' <;> omega

private lemma checkLinear_sound (st : State) (q newLB pf : ℕ) :
    ∀ (ws : List LinearWit) (k0 : ℕ), k0 % 2 = 0 →
      checkLinear st q newLB pf k0 ws = true →
      ∀ k : ℕ, k % 2 = 0 → k0 ≤ k → k * q - 1 < newLB →
        ∃ w, checkLinearWit st q pf k w = true := by
  intro ws
  induction ws with
  | nil =>
    intro k0 _ h k _ hk hlt
    simp only [checkLinear, decide_eq_true_eq] at h
    have := Nat.mul_le_mul_right q hk
    omega
  | cons w ws ih =>
    intro k0 hk0 h k hk hle hlt
    simp only [checkLinear, Bool.and_eq_true] at h
    by_cases heq : k = k0
    · subst heq; exact ⟨w, h.1⟩
    · exact ih (k0 + 2) (by omega) h.2 k hk (by omega) hlt

private lemma checkLinearWit_contradiction {P : Finset ℕ} (hD : H3Data P) {st : State}
    (hV : StateValid P st) {q pf k : ℕ} (hqP : q ∈ P) (hpf2 : 2 ≤ pf)
    (hpf_chk : 2 * prodDen st.pIn * (pf - 1) ≤ prodNum st.pIn * pf)
    {p : ℕ} (hpP : p ∈ P) (hpNot : p ∉ st.pIn) (hgp : gFunc p = q) (hpk : p + 1 = k * q)
    {w : LinearWit} (hw : checkLinearWit st q pf k w = true) : False := by
  have hp_eq : k * q - 1 = p := by omega
  cases w with
  | ez =>
    simp only [checkLinearWit, hp_eq, beq_iff_eq] at hw
    exact (hD.prime p hpP).2.2 hw
  | ip =>
    simp only [checkLinearWit, hp_eq, List.contains_iff_mem] at hw
    exact hpNot hw
  | m3 =>
    simp only [checkLinearWit, hp_eq, Bool.and_eq_true, beq_iff_eq] at hw
    exact hV.2.2.2.1 hw.1 p hpP hpNot hw.2
  | cp d =>
    simp only [checkLinearWit, hp_eq, decide_eq_true_eq] at hw
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hw.2.2
    rcases (hD.prime p hpP).1.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  | so r =>
    simp only [checkLinearWit, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw
    obtain ⟨hrp, hr2, hrz⟩ := verifiedPrimes_prime r hw.1
    have hrd : r ∣ p + 1 := by rw [hpk]; exact (Nat.dvd_of_mod_eq_zero hw.2.2).trans (dvd_mul_right k q)
    have hq_ne0 : gFunc p ≠ 0 := by rw [hgp]; exact (hD.prime q hqP).1.ne_zero
    have hle := (gFunc_ne_zero hq_ne0).2.2.2.2 r hrp hr2 hrz hrd
    omega
  | uo r =>
    simp only [checkLinearWit, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw
    have hrd : r ∣ p + 1 := by rw [hpk]; exact (Nat.dvd_of_mod_eq_zero hw.2).trans (dvd_mul_right k q)
    exact hV.2.2.1 r hw.1 p hpP hpNot hrd
  | sq r =>
    simp only [checkLinearWit, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw
    obtain ⟨hrp, hr2, hrz⟩ := verifiedPrimes_prime r hw.1
    have hrd : r ^ 2 ∣ p + 1 := by rw [hpk, sq]; exact Nat.dvd_of_mod_eq_zero hw.2.2
    exact hD.sqfree p hpP r hrp hr2 hrz hrd
  | sn r =>
    simp only [checkLinearWit, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      decide_eq_true_eq, contains_eq_false_iff] at hw
    obtain ⟨hrp, hr2, hrz⟩ := verifiedPrimes_prime r hw.1.1
    have hrd : r ∣ p + 1 := by rw [hpk]; exact (Nat.dvd_of_mod_eq_zero hw.1.2.2.1).trans (dvd_mul_right k q)
    have hrP : r ∈ P := hD.closed p hpP r hrp hr2 hrz hrd
    have hge := floor_valid hD hV hpf2 hpf_chk r hrP hw.2
    omega

private lemma ite_false_eq_true {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hp : P
  · rw [if_pos hp] at h; exact (Bool.false_ne_true h).elim
  · rw [if_neg hp] at h; exact ⟨hp, h⟩

private lemma checkCert_sound {P : Finset ℕ} (hD : H3Data P)
    (mwits zwits : List (ℕ × ℕ))
    (hmok : checkMersenneWits mwits = true) (hzok : checkZ1Wits zwits = true) :
    ∀ (c : Cert) (st : State), checkCert c st = true → StateValid P st → False := by
  intro c
  induction c with
  | ovf =>
    intro st hchk hV
    simp only [checkCert, decide_eq_true_eq] at hchk
    have hsub : st.pIn.toFinset ⊆ P := fun x hx => hV.2.1 x (List.mem_toFinset.mp hx)
    have hle := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
    rw [prodNum_div_prodDen st.pIn hV.1 (fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)] at hle
    have hden_pos : (0 : ℚ) < (prodDen st.pIn : ℚ) :=
      Nat.cast_pos.mpr (prodDen_pos st.pIn fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)
    have h2le : (2 : ℚ) ≤ (prodNum st.pIn : ℚ) / (prodDen st.pIn : ℚ) := by
      rw [le_div_iff₀ hden_pos]
      have hcast : ((2 * prodDen st.pIn : ℕ) : ℚ) ≤ (prodNum st.pIn : ℚ) := by exact_mod_cast hchk
      push_cast at hcast
      linarith
    linarith [hD.prod_lt]
  | udf =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    let openQs := st.pIn.filter (fun q => !(st.used.contains q))
    let openLBs := openQs.map (lookupLB st.lbs)
    have hcond : (!(openLBs.all (fun x => decide (2 ≤ x))) || !(st.roots.all (fun m => decide (2 ≤ m)))) = false := by
      by_contra hne
      have ht : (!(openLBs.all (fun x => decide (2 ≤ x))) || !(st.roots.all (fun m => decide (2 ≤ m)))) = true :=
        Bool.eq_true_of_not_eq_false hne
      rw [if_pos ht] at hchk
      exact Bool.false_ne_true hchk
    rw [if_neg (by rw [hcond]; decide)] at hchk
    simp only [decide_eq_true_eq] at hchk
    have hopen_ge2 : ∀ q ∈ openQs, 2 ≤ lookupLB st.lbs q := by
      intro q hq
      have hall : openLBs.all (fun x => decide (2 ≤ x)) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
        exact hcond.1
      have hm : lookupLB st.lbs q ∈ openLBs := List.mem_map_of_mem hq
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hm)
    have hroots_ge2 : ∀ m ∈ st.roots, 2 ≤ m := by
      intro m hm
      have hall : st.roots.all (fun m => decide (2 ≤ m)) = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
        exact hcond.2
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall m hm)
    classical
    let S_in : Finset ℕ := st.pIn.toFinset
    have hSin_sub : S_in ⊆ P := fun x hx => hV.2.1 x (List.mem_toFinset.mp hx)
    let P' : Finset ℕ := P \ S_in
    have hP_split : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
        (∏ p ∈ S_in, (((p : ℚ) + 1) / (p : ℚ))) * (∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) := by
      rw [mul_comm, Finset.prod_sdiff hSin_sub]
    have hP'_bound : ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ)) ≤
        ∏ r ∈ P'.filter (fun r => gFunc r ∉ P'), B r := by
      refine path_bound gFunc P' ?_ ?_ ?_
      · intro p hp; exact (hD.prime p (Finset.mem_sdiff.mp hp).1).1.two_le
      · intro p hp hgp
        have hpP := (Finset.mem_sdiff.mp hp).1
        have hgpP := (Finset.mem_sdiff.mp hgp).1
        have hg_ne0 : gFunc p ≠ 0 := (hD.prime (gFunc p) hgpP).1.ne_zero
        have hg := gFunc_ne_zero hg_ne0
        have h2d : 2 ∣ p + 1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2 | hodd
          · exact ((hD.prime p hpP).2.1 h2).elim
          · omega
        have hcop : Nat.Coprime 2 (gFunc p) := coprime_two_of_prime hg.1 hg.2.1
        exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1)
      · intro p hp p' hp' hgp heq
        have hpP := (Finset.mem_sdiff.mp hp).1
        have hp'P := (Finset.mem_sdiff.mp hp').1
        have hgpP := (Finset.mem_sdiff.mp hgp).1
        have hg_ne0 : gFunc p ≠ 0 := (hD.prime (gFunc p) hgpP).1.ne_zero
        have hg := gFunc_ne_zero hg_ne0
        have hg' := gFunc_ne_zero (heq ▸ hg_ne0)
        exact hD.uniq (gFunc p) hg.1 hg.2.1 hg.2.2.1 p hpP p' hp'P hg.2.2.2.1 (heq ▸ hg'.2.2.2.1)
    let R_all := P'.filter (fun r => gFunc r ∉ P')
    let R_true := R_all.filter (fun r => gFunc r = 0)
    let R_att := R_all.filter (fun r => gFunc r ≠ 0)
    have hR_split : ∏ r ∈ R_all, B r = (∏ r ∈ R_true, B r) * (∏ r ∈ R_att, B r) :=
      (Finset.prod_filter_mul_prod_filter_not R_all (fun r => gFunc r = 0) B).symm
    let R_exp := R_true.filter (fun r => r ∈ R0List)
    let R_tail := R_true.filter (fun r => r ∉ R0List)
    have hRt_split : ∏ r ∈ R_true, B r = (∏ r ∈ R_exp, B r) * (∏ r ∈ R_tail, B r) :=
      (Finset.prod_filter_mul_prod_filter_not R_true (fun r => r ∈ R0List) B).symm
    have hRexp_le : ∏ r ∈ R_exp, B r ≤ (prodBNum st.roots : ℚ) / (prodBDen st.roots : ℚ) := by
      have hsub : R_exp ⊆ st.roots.toFinset := by
        intro r hr
        have hrRt := (Finset.mem_filter.mp hr).1
        have hrR0 := (Finset.mem_filter.mp hr).2
        have hrP' := (Finset.mem_filter.mp (Finset.mem_filter.mp hrRt).1).1
        have hrP := (Finset.mem_sdiff.mp hrP').1
        have hrNot : r ∉ st.pIn := fun h => (Finset.mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        exact List.mem_toFinset.mpr ((hV.2.2.2.2.1 r hrR0 hrP).resolve_left hrNot)
      have hle1 : ∏ r ∈ R_exp, B r ≤ ∏ r ∈ st.roots.toFinset, B r := by
        rw [← Finset.prod_sdiff hsub]
        have h1 : 1 ≤ ∏ r ∈ st.roots.toFinset \ R_exp, B r :=
          one_le_prod_rat _ _ fun r hr => one_le_B (hroots_ge2 r (List.mem_toFinset.mp (Finset.mem_sdiff.mp hr).1))
        have h2 : 0 ≤ ∏ r ∈ R_exp, B r :=
          Finset.prod_nonneg fun r hr => (B_pos (hroots_ge2 r (List.mem_toFinset.mp (hsub hr)))).le
        nlinarith
      exact hle1.trans (prodB_list_ge st.roots hroots_ge2)
    have hRtail_le : ∏ r ∈ R_tail, B r ≤ (tailNum : ℚ) / (tailDen : ℚ) :=
      tail_prod_le
        (fun r hr => hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1)
        (fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2)
        (fun r hr => (Finset.mem_filter.mp hr).2)
        mwits zwits hmok hzok
    have hRatt_le : ∏ r ∈ R_att, B r ≤ (prodBNum openLBs : ℚ) / (prodBDen openLBs : ℚ) := by
      have hmaps : ∀ r ∈ R_att, gFunc r ∈ openQs.toFinset := by
        intro r hr
        have hrRall := (Finset.mem_filter.mp hr).1
        have hne0 := (Finset.mem_filter.mp hr).2
        have hrP' := (Finset.mem_filter.mp hrRall).1
        have hnotP' := (Finset.mem_filter.mp hrRall).2
        have hrP := (Finset.mem_sdiff.mp hrP').1
        have hrNot : r ∉ st.pIn := fun h => (Finset.mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        have hg := gFunc_ne_zero hne0
        have hgrP : gFunc r ∈ P := hD.closed r hrP (gFunc r) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
        have hgr_in : gFunc r ∈ st.pIn := by
          by_contra hnot
          exact hnotP' (Finset.mem_sdiff.mpr ⟨hgrP, fun hm => hnot (List.mem_toFinset.mp hm)⟩)
        have hgr_nused : gFunc r ∉ st.used := fun hu => hV.2.2.1 (gFunc r) hu r hrP hrNot hg.2.2.2.1
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hgr_in, by simp [hgr_nused]⟩
      have hinj : Set.InjOn gFunc (R_att : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have hne0 := (Finset.mem_filter.mp hr₁).2
        have hr₁P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1).1
        have hr₂P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1).1
        have hg1 := gFunc_ne_zero hne0
        have hg2 := gFunc_ne_zero (heq ▸ hne0)
        exact hD.uniq (gFunc r₁) hg1.1 hg1.2.1 hg1.2.2.1 r₁ hr₁P r₂ hr₂P hg1.2.2.2.1 (heq ▸ hg2.2.2.2.1)
      have hle1 : ∏ r ∈ R_att, B r ≤ ∏ r ∈ R_att, B (lookupLB st.lbs (gFunc r)) := by
        refine Finset.prod_le_prod (fun r hr =>
          (B_pos (hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1.two_le).le) ?_
        intro r hr
        have hq := hmaps r hr
        have hlb_ge2 := hopen_ge2 (gFunc r) (List.mem_toFinset.mp hq)
        have hrP' := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hrP := (Finset.mem_sdiff.mp hrP').1
        have hrNot : r ∉ st.pIn := fun h => (Finset.mem_sdiff.mp hrP').2 (List.mem_toFinset.mpr h)
        exact B_anti hlb_ge2 (lookupLB_valid hD hV (gFunc r) r hrP hrNot rfl)
      have hle2 : ∏ r ∈ R_att, B (lookupLB st.lbs (gFunc r)) ≤
          ∏ q ∈ openQs.toFinset, B (lookupLB st.lbs q) := by
        have himg := Finset.prod_image (f := fun q => B (lookupLB st.lbs q)) hinj
        rw [← himg]
        have hsub : R_att.image gFunc ⊆ openQs.toFinset := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
          exact hmaps r hr
        rw [← Finset.prod_sdiff hsub]
        have h1 : 1 ≤ ∏ q ∈ openQs.toFinset \ R_att.image gFunc, B (lookupLB st.lbs q) :=
          one_le_prod_rat _ _ fun q hq =>
            one_le_B (hopen_ge2 q (List.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1))
        have h2 : 0 ≤ ∏ q ∈ R_att.image gFunc, B (lookupLB st.lbs q) :=
          Finset.prod_nonneg fun q hq => (B_pos (hopen_ge2 q (List.mem_toFinset.mp (hsub hq)))).le
        nlinarith
      have hopen_nd : openQs.Nodup := hV.1.filter _
      have heq3 := prodB_map_ge openQs (lookupLB st.lbs) hopen_nd hopen_ge2
      exact (hle1.trans hle2).trans_eq heq3
    have hSin_eq := prodNum_div_prodDen st.pIn hV.1 (fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)
    have hP_le : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) ≤
        ((prodNum st.pIn * prodBNum st.roots * prodBNum openLBs * tailNum : ℕ) : ℚ) /
        ((prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen : ℕ) : ℚ) := by
      have hSin_nn : 0 ≤ ∏ p ∈ S_in, (((p : ℚ) + 1) / (p : ℚ)) :=
        Finset.prod_nonneg fun p hp => by
          have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hD.prime p (hSin_sub hp)).1.pos
          positivity
      have hRexp_nn : 0 ≤ ∏ r ∈ R_exp, B r :=
        Finset.prod_nonneg fun r hr =>
          (B_pos (hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1).1.two_le).le
      have hRtail_nn : 0 ≤ ∏ r ∈ R_tail, B r :=
        Finset.prod_nonneg fun r hr =>
          (B_pos (hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1).1.two_le).le
      have hRatt_nn : 0 ≤ ∏ r ∈ R_att, B r :=
        Finset.prod_nonneg fun r hr =>
          (B_pos (hD.prime r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1.two_le).le
      have hRt_nn : (0 : ℚ) ≤ ((prodBNum st.roots : ℚ) / (prodBDen st.roots : ℚ)) * ((tailNum : ℚ) / (tailDen : ℚ)) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hRt_le := mul_le_mul hRexp_le hRtail_le hRtail_nn (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hRall_le := mul_le_mul hRt_le hRatt_le hRatt_nn hRt_nn
      have hcomb : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) ≤
          ((prodNum st.pIn : ℚ) / (prodDen st.pIn : ℚ)) *
          ((((prodBNum st.roots : ℚ) / (prodBDen st.roots : ℚ)) * ((tailNum : ℚ) / (tailDen : ℚ))) *
            ((prodBNum openLBs : ℚ) / (prodBDen openLBs : ℚ))) := by
        rw [hP_split, hSin_eq]
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        exact hP'_bound.trans (by rw [hR_split, hRt_split]; exact hRall_le)
      refine hcomb.trans_eq ?_
      simp only [Nat.cast_mul]
      ring
    have hden_pos : (0 : ℚ) < ((prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen : ℕ) : ℚ) := by
      have h1 := prodDen_pos st.pIn fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos
      have h2 := prodBDen_pos st.roots hroots_ge2
      have h3 := prodBDen_pos openLBs (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hopen_ge2 q hq)
      have h4 : 0 < tailDen := by
        dsimp only [tailDen]
        refine Nat.mul_pos (Nat.mul_pos (by decide) ?_) ?_
        · unfold zVal; norm_num
        · unfold zVal; norm_num
      exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4)
    have hlow_pos : (0 : ℚ) < (lowDen : ℚ) := by norm_num [lowDen, zVal]
    have hrat_le : ((prodNum st.pIn * prodBNum st.roots * prodBNum openLBs * tailNum : ℕ) : ℚ) /
        ((prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen : ℕ) : ℚ) ≤
        (lowNum : ℚ) / (lowDen : ℚ) := by
      rw [div_le_div_iff₀ hden_pos hlow_pos]
      have hcast : (((prodNum st.pIn * prodBNum st.roots * prodBNum openLBs * tailNum) * lowDen : ℕ) : ℚ) ≤
          (((prodDen st.pIn * prodBDen st.roots * prodBDen openLBs * tailDen) * lowNum : ℕ) : ℚ) := by
        exact_mod_cast hchk
      simp only [Nat.cast_mul] at hcast ⊢
      linarith
    have hgt := hD.prod_gt
    change (lowNum : ℚ) / (lowDen : ℚ) < ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) at hgt
    linarith
  | dr m cOut ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, beq_iff_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
    have hmNotP : m ∉ P := by
      intro hmP
      have hsub : insert m st.pIn.toFinset ⊆ P := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmP
        · exact hV.2.1 x (List.mem_toFinset.mp hx')
      have hm_nmem : m ∉ st.pIn.toFinset := by simpa using h1.1.2
      have hle := prod_subset_le hsub (fun x hx => (hD.prime x hx).1.pos)
      rw [Finset.prod_insert hm_nmem,
        prodNum_div_prodDen st.pIn hV.1 (fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)] at hle
      have hden_pos : (0 : ℚ) < (prodDen st.pIn : ℚ) :=
        Nat.cast_pos.mpr (prodDen_pos st.pIn fun x hx => (hD.prime x (hV.2.1 x hx)).1.pos)
      have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
      have h2le : (2 : ℚ) ≤ (((m : ℚ) + 1) / (m : ℚ)) * ((prodNum st.pIn : ℚ) / (prodDen st.pIn : ℚ)) := by
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos hm_pos hden_pos)]
        have hcast : ((2 * prodDen st.pIn * m : ℕ) : ℚ) ≤ ((prodNum st.pIn * (m + 1) : ℕ) : ℚ) := by
          exact_mod_cast h2
        push_cast at hcast
        linarith
      linarith [hD.prod_lt]
    refine ih { st with roots := st.roots.filter (fun x => x != m) } hchk
      ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, ?_, hV.2.2.2.2.2⟩
    intro r hrR0 hrP
    rcases hV.2.2.2.2.1 r hrR0 hrP with hin | hrt
    · exact Or.inl hin
    · right
      exact List.mem_filter.mpr ⟨hrt, by simp [show r ≠ m from fun heq => hmNotP (heq ▸ hrP)]⟩
  | br m cIn cOut ihIn ihOut =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    rw [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, not_or, not_not] at h1
    by_cases hmP : m ∈ P
    · refine ihIn _ hchk.1 ⟨List.nodup_cons.mpr ⟨h1.2, hV.1⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hmP
        · exact hV.2.1 p hp'
      · intro q hq p hpP hpNot
        exact hV.2.2.1 q hq p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm))
      · intro hm2 p hpP hpNot
        simp only [Bool.or_eq_true, beq_iff_eq] at hm2
        rcases hm2 with hm2' | hm_mod
        · exact hV.2.2.2.1 hm2' p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm))
        · intro hp_mod
          exact hpNot ((hD.mod3 p hpP m hmP hp_mod hm_mod).symm ▸ List.mem_cons_self)
      · intro r hrR0 hrP
        by_cases hrm : r = m
        · subst hrm; exact Or.inl List.mem_cons_self
        · rcases hV.2.2.2.2.1 r hrR0 hrP with hin | hrt
          · exact Or.inl (List.mem_cons_of_mem m hin)
          · exact Or.inr (List.mem_filter.mpr ⟨hrt, by simp [hrm]⟩)
      · intro x hx p hpP hpNot hgp
        exact hV.2.2.2.2.2 x hx p hpP (fun hm => hpNot (List.mem_cons_of_mem m hm)) hgp
    · refine ihOut _ hchk.2 ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, ?_, hV.2.2.2.2.2⟩
      intro r hrR0 hrP
      rcases hV.2.2.2.2.1 r hrR0 hrP with hin | hrt
      · exact Or.inl hin
      · exact Or.inr (List.mem_filter.mpr ⟨hrt, by simp [show r ≠ m from fun heq => hmP (heq ▸ hrP)]⟩)
  | rf q pf nxt ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
    refine ih _ hchk ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, ?_⟩
    intro x hx p hpP hpNot hgp
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact floor_valid hD hV (by omega) h2 p hpP hpNot
    · exact hV.2.2.2.2.2 x hx' p hpP hpNot hgp
  | rd q newLB pf wits nxt ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h3, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h4, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h5, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      decide_eq_true_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h3 h4
    have hall : (genDs newLB q (st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r)))).all
        (fun d => checkPow2 st (lookupLB st.lbs q) newLB wits (2 * d * q) (Nat.log2 newLB + 3)) = true := by
      simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using h5
    refine ih _ hchk ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, ?_⟩
    intro x hx p hpP hpNot hgp
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_contra hlt
      have hp_lt : p < newLB := by omega
      have hp_ge_old : lookupLB st.lbs q ≤ p := lookupLB_valid hD hV q p hpP hpNot hgp
      have hqP : q ∈ P := hV.2.1 q h1.1.1
      have hqp : q.Prime := (hD.prime q hqP).1
      have hq2 : q ≠ 2 := (hD.prime q hqP).2.1
      have hqz : q ≠ zVal := (hD.prime q hqP).2.2
      have hg_ne0 : gFunc p ≠ 0 := by rw [hgp]; exact hqp.ne_zero
      have hg := gFunc_ne_zero hg_ne0
      rw [hgp] at hg
      -- Show every odd prime factor r of p + 1 other than q lies in openAbove
      let openAbove := st.pIn.filter (fun r => !(st.used.contains r) && decide (q < r))
      let T : Finset ℕ := ((p + 1).primeFactors.erase 2).erase q
      have hT_sub : T ⊆ openAbove.toFinset := by
        intro r hr
        have hr1 := Finset.mem_erase.mp hr
        have hr2 := Finset.mem_erase.mp hr1.2
        have hrp := Nat.prime_of_mem_primeFactors hr2.2
        have hrd := Nat.dvd_of_mem_primeFactors hr2.2
        have hrz : r ≠ zVal := by
          intro hrz_eq
          subst hrz_eq
          have h2d : 2 ∣ p + 1 := by
            rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
            · exact ((hD.prime p hpP).2.1 h2p).elim
            · omega
          have hcop1 : Nat.Coprime 2 q := coprime_two_of_prime hqp hq2
          have h2q : 2 * q ∣ p + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1
          have hcop2 : Nat.Coprime (2 * q) zVal :=
            ((coprime_two_of_prime zVal_prime zVal_ne_two).mul_left
              ((hqp.coprime_iff_not_dvd).mpr fun h => hqz ((Nat.prime_dvd_prime_iff_eq hqp zVal_prime).mp h)))
          have hle := Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd h2q hrd)
          have hmin : min pf zVal ≤ zVal := min_le_right pf zVal
          have hmul := Nat.mul_le_mul_left (2 * q) hmin
          omega
        have hrP : r ∈ P := hD.closed p hpP r hrp hr2.1 hrz hrd
        have hqr : q < r := lt_of_le_of_ne (hg.2.2.2.2 r hrp hr2.1 hrz hrd) hr1.1.symm
        have hr_nused : r ∉ st.used := fun hu => hV.2.2.1 r hu p hpP hpNot hrd
        have hr_in : r ∈ st.pIn := by
          by_contra hr_not
          have hpf_le := floor_valid hD hV (by omega) h3 r hrP hr_not
          have h2d : 2 ∣ p + 1 := by
            rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
            · exact ((hD.prime p hpP).2.1 h2p).elim
            · omega
          have hcop1 : Nat.Coprime 2 q := coprime_two_of_prime hqp hq2
          have h2q : 2 * q ∣ p + 1 := hcop1.mul_dvd_of_dvd_of_dvd h2d hg.2.2.2.1
          have hcop2 : Nat.Coprime (2 * q) r :=
            ((coprime_two_of_prime hrp hr2.1).mul_left
              ((hqp.coprime_iff_not_dvd).mpr fun h => (ne_of_lt hqr) ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp h)))
          have hle := Nat.le_of_dvd (by omega) (hcop2.mul_dvd_of_dvd_of_dvd h2q hrd)
          have hmin : min pf zVal ≤ pf := min_le_left pf zVal
          have hmul := Nat.mul_le_mul_left (2 * q) (hmin.trans hpf_le)
          omega
        rw [List.mem_toFinset]
        exact List.mem_filter.mpr ⟨hr_in, by simp [hr_nused, hqr]⟩
      -- Factor p + 1 = 2 ^ m * (∏ r ∈ T, r) * q with m ≥ 1
      have h2mem : 2 ∈ (p + 1).primeFactors := by
        have h2d : 2 ∣ p + 1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
          · exact ((hD.prime p hpP).2.1 h2p).elim
          · omega
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, by omega⟩
      have hqmem : q ∈ (p + 1).primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqp, hg.2.2.2.1, by omega⟩⟩
      have hfac_eq1 : ∀ r ∈ T, (p + 1).factorization r = 1 := by
        intro r hr
        have hr_in := hT_sub hr
        rw [List.mem_toFinset] at hr_in
        have hrP := hV.2.1 r (List.mem_filter.mp hr_in).1
        obtain ⟨hrp, hr2, hrz⟩ := hD.prime r hrP
        have hrd : r ∣ p + 1 := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
        have hge1 := (hrp.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp hrd
        have hlt2 : ¬ 2 ≤ (p + 1).factorization r := fun h2 =>
          hD.sqfree p hpP r hrp hr2 hrz ((hrp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
        omega
      have hq_fac1 : (p + 1).factorization q = 1 := by
        have hge1 := (hqp.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp hg.2.2.2.1
        have hlt2 : ¬ 2 ≤ (p + 1).factorization q := fun h2 =>
          hD.sqfree p hpP q hqp hq2 hqz ((hqp.pow_dvd_iff_le_factorization (by omega)).mpr h2)
        omega
      have h2_ge1 : 1 ≤ (p + 1).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp (Nat.dvd_of_mem_primeFactors h2mem)
      set D := ∏ r ∈ T, r
      have hp1_eq : p + 1 = 2 ^ ((p + 1).factorization 2) * D * q := by
        have hself := (prod_primeFactors_pow_self (by omega : p + 1 ≠ 0)).symm
        rw [← Finset.insert_erase h2mem, Finset.prod_insert (Finset.notMem_erase 2 _),
          ← Finset.insert_erase hqmem, Finset.prod_insert (Finset.notMem_erase q _)] at hself
        rw [hq_fac1, pow_one] at hself
        have hTprod : ∏ r ∈ T, r ^ (p + 1).factorization r = D :=
          Finset.prod_congr rfl fun r hr => by rw [hfac_eq1 r hr, pow_one]
        rw [hTprod] at hself
        exact hself.trans (by ring)
      have hD_le : 2 * D * q - 1 < newLB := by
        have h2le : 2 ≤ 2 ^ ((p + 1).factorization 2) := by
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ ((p + 1).factorization 2) := Nat.pow_le_pow_right (by decide) h2_ge1
        have hmul := Nat.mul_le_mul_right q (Nat.mul_le_mul_right D h2le)
        omega
      have hD_mem : D ∈ genDs newLB q openAbove :=
        genDs_complete newLB q openAbove T hT_sub
          (fun r hr => (hD.prime r (hV.2.1 r (List.mem_filter.mp hr).1)).1.pos) hD_le
      have hpow_ok := List.all_eq_true.mp hall D hD_mem
      set m := (p + 1).factorization 2 - 1
      have hm_eq : 2 ^ m * (2 * D * q) - 1 = p := by
        have h1 : 2 ^ m * (2 * D * q) = 2 ^ (m + 1) * D * q := by rw [pow_succ]; ring
        have h2 : m + 1 = (p + 1).factorization 2 := Nat.sub_add_cancel h2_ge1
        rw [h1, h2]
        omega
      have hkilled := checkPow2_sound st (lookupLB st.lbs q) newLB wits (Nat.log2 newLB + 3)
        (2 * D * q) hpow_ok m (hm_eq.symm ▸ hp_ge_old) (hm_eq.symm ▸ hp_lt)
      rw [hm_eq] at hkilled
      exact checkKilled_contradiction hD hV hpP hpNot hkilled
    · exact hV.2.2.2.2.2 x hx' p hpP hpNot hgp
  | rl q newLB pf k0 lwits nxt ih =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h3, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h4, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h5, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h6, hchk⟩ := ite_false_eq_true hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      decide_eq_true_eq, not_or, not_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h3
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_lt, not_ne_iff] at h4
    have hk0_cond : k0 = 2 ∨ (k0 - 2) * q - 1 < lookupLB st.lbs q := by
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not, not_and, not_not] at h5
      by_cases hk2 : k0 = 2
      · exact Or.inl hk2
      · exact Or.inr (h5 hk2)
    have hlin_ok : checkLinear st q newLB pf k0 lwits = true := by
      simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using h6
    refine ih _ hchk ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, ?_⟩
    intro x hx p hpP hpNot hgp
    rcases List.mem_cons.mp hx with rfl | hx'
    · by_contra hlt
      have hp_lt : p < newLB := by omega
      have hp_ge_old : lookupLB st.lbs q ≤ p := lookupLB_valid hD hV q p hpP hpNot hgp
      have hqP : q ∈ P := hV.2.1 q h1.1.1
      have hqp : q.Prime := (hD.prime q hqP).1
      have hq2 : q ≠ 2 := (hD.prime q hqP).2.1
      have hg := gFunc_ne_zero (by rw [hgp]; exact hqp.ne_zero)
      rw [hgp] at hg
      obtain ⟨k, hk⟩ := hg.2.2.2.1
      have hpk : p + 1 = k * q := by rw [hk, mul_comm]
      have hk_even : k % 2 = 0 := by
        have h2d : 2 ∣ p + 1 := by
          rcases (hD.prime p hpP).1.eq_two_or_odd with h2p | hodd
          · exact ((hD.prime p hpP).2.1 h2p).elim
          · omega
        rw [hpk] at h2d
        rcases Nat.prime_two.dvd_mul.mp h2d with h2k | h2q
        · exact Nat.mod_eq_zero_of_dvd h2k
        · exact (hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2q).symm).elim
      have hk_pos : 2 ≤ k := by
        have h0 : 0 < k := by
          by_contra h
          have : k = 0 := by omega
          rw [this, zero_mul] at hpk
          omega
        omega
      have hk_ge_k0 : k0 ≤ k := by
        rcases hk0_cond with rfl | hkm2
        · exact hk_pos
        · by_contra hlt_k
          have hk_le : k ≤ k0 - 2 := by omega
          have := Nat.mul_le_mul_right q hk_le
          omega
      obtain ⟨w, hw⟩ := checkLinear_sound st q newLB pf lwits k0 h4.2 hlin_ok k hk_even hk_ge_k0 (by omega)
      exact checkLinearWit_contradiction hD hV hqP (by omega) h3 hpP hpNot hgp hpk hw
    · exact hV.2.2.2.2.2 x hx' p hpP hpNot hgp
  | bp q pm extra cIn cOut ihIn ihOut =>
    intro st hchk hV
    dsimp only [checkCert] at hchk
    obtain ⟨h1, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h2, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h3, hchk⟩ := ite_false_eq_true hchk
    obtain ⟨h4, hchk⟩ := ite_false_eq_true hchk
    rw [Bool.and_eq_true] at hchk
    simp only [Bool.or_eq_true, Bool.not_eq_true', contains_eq_false_iff,
      List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq, not_or, not_not, not_lt] at h1
    have hq_dvd : q ∣ pm + 1 := Nat.dvd_of_mod_eq_zero (by simpa [bne_iff_ne] using h2)
    have hlb_eq : lookupLB st.lbs q = pm := by simpa [bne_iff_ne] using h3
    have hextra_ok : ∀ r ∈ extra, r ∈ verifiedPrimes ∧ r ≠ zVal ∧ r ∣ pm + 1 := by
      intro r hr
      have ha : extra.all (fun r => verifiedPrimes.contains r && decide (r ≠ zVal ∧ (pm + 1) % r = 0)) = true := by
        simpa only [Bool.not_eq_true', Bool.eq_false_iff, not_not] using h4
      have hmr := List.all_eq_true.mp ha r hr
      simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hmr
      exact ⟨hmr.1, hmr.2.1, Nat.dvd_of_mod_eq_zero hmr.2.2⟩
    by_cases hpmP : pm ∈ P
    · refine ihIn _ hchk.1 ⟨addUnique_nodup (pm :: extra) st.pIn hV.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases (mem_addUnique (pm :: extra) st.pIn p).mp hp with h1' | h2'
        · rcases List.mem_cons.mp h1' with rfl | hre
          · exact hpmP
          · obtain ⟨hrv, hrz, hrd⟩ := hextra_ok p hre
            obtain ⟨hrp, hr2, _⟩ := verifiedPrimes_prime p hrv
            exact hD.closed pm hpmP p hrp hr2 hrz hrd
        · exact hV.2.1 p h2'
      · intro r hr p hpP hpNot hrd
        have hp_not_old : p ∉ st.pIn := fun hm =>
          hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr (Or.inr hm))
        have hp_ne_pm : p ≠ pm := fun heq =>
          hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr (Or.inl (heq ▸ List.mem_cons_self)))
        rcases List.mem_cons.mp hr with rfl | hr'
        · have hqP := hV.2.1 r h1.1.1.1.1
          obtain ⟨hqp, hq2, hqz⟩ := hD.prime r hqP
          exact hp_ne_pm (hD.uniq r hqp hq2 hqz p hpP pm hpmP hrd hq_dvd)
        · rcases List.mem_append.mp hr' with hre | hru
          · obtain ⟨hrv, hrz, hrd_pm⟩ := hextra_ok r hre
            obtain ⟨hrp, hr2, _⟩ := verifiedPrimes_prime r hrv
            exact hp_ne_pm (hD.uniq r hrp hr2 hrz p hpP pm hpmP hrd hrd_pm)
          · exact hV.2.2.1 r hru p hpP hp_not_old hrd
      · intro hm2 p hpP hpNot hp_mod
        have hp_not_old : p ∉ st.pIn := fun hm =>
          hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr (Or.inr hm))
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hm2
        rcases hm2 with (hm2' | hpm_mod) | ⟨r, hre, hr_mod⟩
        · exact hV.2.2.2.1 hm2' p hpP hp_not_old hp_mod
        · exact hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr
            (Or.inl ((hD.mod3 p hpP pm hpmP hp_mod hpm_mod).symm ▸ List.mem_cons_self)))
        · obtain ⟨hrv, hrz, hrd_pm⟩ := hextra_ok r hre
          obtain ⟨hrp, hr2, _⟩ := verifiedPrimes_prime r hrv
          have hrP : r ∈ P := hD.closed pm hpmP r hrp hr2 hrz hrd_pm
          exact hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr
            (Or.inl ((hD.mod3 p hpP r hrP hp_mod hr_mod).symm ▸ List.mem_cons_of_mem pm hre)))
      · intro r hrR0 hrP
        rcases hV.2.2.2.2.1 r hrR0 hrP with hin | hrt
        · exact Or.inl ((mem_addUnique (pm :: extra) st.pIn r).mpr (Or.inr hin))
        · exact Or.inr hrt
      · intro x hx p hpP hpNot hgp
        exact hV.2.2.2.2.2 x hx p hpP
          (fun hm => hpNot ((mem_addUnique (pm :: extra) st.pIn p).mpr (Or.inr hm))) hgp
    · refine ihOut _ hchk.2 ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, ?_⟩
      intro x hx p hpP hpNot hgp
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hle := lookupLB_valid hD hV q p hpP hpNot hgp
        rw [hlb_eq] at hle
        have hne : p ≠ pm := fun heq => hpmP (heq ▸ hpP)
        omega
      · exact hV.2.2.2.2.2 x hx' p hpP hpNot hgp

/- Section 4: Certificate data and kernel verification -/
private def mersenneCompWits : List (ℕ × ℕ) :=
  [(4,3), (6,3), (8,3), (9,7), (10,3), (11,23), (12,3), (14,3), (15,7), (16,3), (18,3), (20,3), (21,7), (22,3), (23,47), (24,3), (25,31), (26,3), (27,7), (28,3), (29,233), (30,3), (32,3), (33,7), (34,3), (35,31), (36,3), (37,223), (38,3), (39,7), (40,3), (41,13367), (42,3), (43,431), (44,3), (45,7), (46,3), (47,2351), (48,3), (49,127), (50,3), (51,7), (52,3), (53,6361), (54,3), (55,23), (56,3), (57,7), (58,3), (59,179951), (60,3)]

private def z1CompWits : List (ℕ × ℕ) :=
  [(1,1483), (2,5), (3,85121), (4,5), (5,7), (6,5), (8,5), (9,5903), (10,5), (11,7), (12,5), (13,62119), (14,5), (15,37), (16,5), (17,7), (18,5), (19,23), (20,5), (21,1193)]

private def myCert : Cert :=
  (.br 3
    (.bp 3 5 []
      (.rd 5 19 5 [(9,3)] (.br 7
        (.bp 7 13 []
          (.dr 31 (.rf 5 65 (.rd 5 79 65 [] (.rf 13 65 (.rd 13 103 65 [] (.bp 5 79 []
            (.dr 127 (.rf 13 342 (.rd 13 1663 342 [(415,5),(831,3)] (.rf 79 342 (.rd 79 631 342 [] (.bp 79 631 []
              (.rd 631 940189 745 [(1261,13),(2523,3),(5047,7),(10095,3),(20191,61),(40383,3),(80767,17),(161535,3),(323071,7),(646143,3)] (.rl 631 955333 745 1490 [.so 5,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 43,.cp 3,.m3] (.bp 13 1663 []
                (.rd 631 1703699 1350 [(1292287,653)] (.rl 631 1826113 1350 2700 [.m3,.so 7,.cp 3,.m3,.cp 673,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 59,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 127,.cp 3,.m3,.so 173,.cp 3,.m3,.cp 157,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 349,.cp 3,.m3,.cp 19,.cp 3,.m3,.sn 701,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 409,.cp 3,.m3,.so 13,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 607,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 13,.cp 3,.m3] (.rd 1663 3405823 1350 [(3325,5),(6651,3),(13303,53),(26607,3),(53215,5),(106431,3),(212863,7),(425727,3),(851455,5),(1702911,3)] .udf)))
                (.rd 13 19369 745 [(3327,3),(6655,5),(13311,3),(16405,5)] (.rl 13 19681 745 1490 [.cp 7,.cp 3,.m3,.so 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.sq 13,.cp 3,.m3] .udf)))))
              (.rd 79 10111 342 [(1263,3),(2527,7),(5055,3)] .udf)))))))
            (.rd 5 649 65 [(159,3),(319,11),(639,3),(129,3),(259,7),(519,3)] (.rl 5 709 65 130 [.cp 11,.m3,.cp 3,.cp 7,.m3,.cp 3] (.bp 13 103 []
              (.dr 127 (.rd 5 1279 171 [(1029,3)] (.rd 103 823 171 [(205,5),(411,3)] .udf)))
              (.rd 13 1663 65 [(207,3),(415,5),(831,3)] (.br 127
                (.rd 5 1039 131 [] (.rd 127 33273 131 [(253,11),(507,3),(1015,5),(2031,3),(4063,17),(8127,3),(16255,5),(32511,3)] (.rl 127 39877 131 262 [.cp 3,.m3,.cp 11,.cp 3,.m3,.so 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 71,.cp 3,.m3,.cp 13,.cp 3,.m3,.so 37,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3] .udf)))
                .udf)))))))))))
          (.rd 7 153 11 [(27,3),(55,5),(111,3)] (.rl 7 181 11 22 [.cp 3,.m3] (.bp 5 19 []
            (.rd 7 223 26 [] (.br 31
              (.dr 127 (.rf 19 152 (.rd 19 607 152 [(303,3)] (.rf 31 152 (.rd 31 991 152 [(247,13),(495,3)] (.bp 7 223 []
                (.rf 223 477 (.rd 223 1783 477 [(891,3)] (.bp 19 607 []
                  (.rf 31 2223 (.rd 31 3967 2223 [] (.rf 223 2223 (.rd 223 991457 2223 [(3567,3),(7135,5),(14271,3),(28543,17),(57087,3),(114175,5),(228351,3),(456703,13),(913407,3),(270721,11),(541443,3)] (.rl 223 1011973 2223 4446 [.m3,.cp 11,.cp 3,.m3,.so 17,.cp 3,.m3,.sq 223,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 37,.cp 3,.m3,.so 19,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 139,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 47,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 41,.cp 3,.m3,.cp 5,.cp 3,.m3] (.rf 607 2223 (.rd 607 19423 2223 [(2427,3),(4855,5),(9711,3)] (.bp 31 3967 []
                    (.rd 223 1769281 5057 [(1082887,13)] (.bp 3967 7933 []
                      (.dr 8191 (.rd 223 6220361 13947 [(1826815,5),(3653631,3),(2165775,3),(4331551,7),(3538117,11)] (.rd 7933 63463 13947 [(15865,5),(31731,3)] (.bp 607 19423 []
                        (.rd 223 8662657 49468 [(7307263,17),(7076235,3)] (.rf 19423 49468 (.rd 19423 155383 49468 [(77691,3)] (.bp 7933 63463 []
                          (.dr 131071 (.rf 19423 224320 (.rd 19423 636452863 224320 [(310767,3),(621535,5),(1243071,3),(2486143,11),(4972287,3),(9944575,5),(19889151,3),(39778303,2693),(79556607,3),(159113215,5),(318226431,3)] (.rf 63463 224320 (.rd 63463 28472040319 224320 [(253851,3),(507703,7),(1015407,3),(2030815,5),(4061631,3),(8123263,17),(16246527,3),(32493055,5),(64986111,3),(129972223,373),(259944447,3),(519888895,5),(1039777791,3),(2079555583,7),(4159111167,3),(8318222335,5),(16636444671,3)] .udf)))))
                          (.rd 7933 1015423 49468 [(126927,3),(253855,5),(507711,3)] (.br 131071
                            (.rd 131071 4194271 79456 [(262141,11),(524283,3),(1048567,13),(2097135,3)] (.bp 19423 155383 []
                              (.rd 223 72521829 162605 [(14614527,3),(29229055,5),(58458111,3),(14152471,991),(28304943,3),(56609887,43),(58457665,5),(69300817,23)] (.rd 155383 5091590143 162605 [(310765,5),(621531,3),(1243063,89),(2486127,3),(4972255,5),(9944511,3),(19889023,7),(39778047,3),(79556095,5),(159112191,3),(318224383,37),(636448767,3),(1272897535,5),(2545795071,3)] (.br 524287
                                (.rd 223 105125767 235708 [] (.bp 7933 1015423 []
                                  (.rd 223 116916223 306963 [(116915331,3)] (.rd 1015423 8123383 306963 [(2030845,5),(4061691,3)] .udf))
                                  (.rd 7933 3739743127 235708 [(2030847,3),(4061695,5),(8123391,3),(16246783,7),(32493567,3),(64987135,5),(129974271,3),(259948543,67),(519897087,3),(1039794175,5),(2079588351,3),(2079572485,5),(2465306677,19)] .udf)))
                                .udf)))
                              (.rd 19423 636452863 79456 [(310767,3),(621535,5),(1243071,3),(2486143,11),(4972287,3),(9944575,5),(19889151,3),(39778303,2693),(79556607,3),(159113215,5),(318226431,3)] .udf)))
                            .udf))))))
                        (.rd 607 9630661 13947 [(38847,3),(77695,5),(155391,3),(310783,11),(621567,3),(1243135,5),(2486271,3),(4972543,29)] .udf)))))
                      (.rd 3967 126943 5057 [(15867,3),(31735,5),(63471,3)] (.br 8191
                        (.bp 8191 16381 []
                          (.rf 607 68378 (.rd 607 19886533 68378 [(77695,5),(155391,3),(310783,11),(621567,3),(1243135,5),(2486271,3),(4972543,29),(9945087,3),(4815937,7),(9631875,3),(19263751,13)] (.rf 16381 68378 (.rd 16381 33548287 68378 [(131047,7),(262095,3),(524191,19),(1048383,3),(2096767,233),(4193535,3),(8387071,7),(16774143,3)] (.bp 3967 126943 []
                            (.dr 131071 (.rd 223 17326207 148213 [(1826815,5),(3653631,3),(7307263,17),(14614527,3),(2165775,3),(4331551,7),(8663103,3),(7305925,5),(14611851,3)] (.rd 126943 16248703 148213 [(253885,5),(507771,3),(1015543,211),(2031087,3),(4062175,5),(8124351,3)] .udf)))
                            (.rd 3967 2031103 68378 [(253887,3),(507775,5),(1015551,3)] (.br 131071
                              (.rd 131071 4194271 142956 [(262141,11),(524283,3),(1048567,13),(2097135,3)] .udf)
                              .udf)))))))
                          (.rd 8191 262111 13215 [(32763,3),(65527,7),(131055,3)] (.bp 607 19423 []
                            (.rf 19423 41348 (.rd 19423 155383 41348 [(77691,3)] (.bp 3967 126943 []
                              (.rd 223 8662657 61322 [(1826815,5),(3653631,3),(7307263,17),(3653185,5),(7306371,3)] (.rd 126943 16248703 61322 [(253885,5),(507771,3),(1015543,211),(2031087,3),(4062175,5),(8124351,3)] (.br 131071
                                (.rd 131071 4194271 115233 [(262141,11),(524283,3),(1048567,13),(2097135,3)] (.bp 19423 155383 []
                                  (.rd 223 116916223 445957 [(14614527,3),(29229055,5),(58458111,3),(14612743,37),(29225487,3),(58450975,5),(116901951,3),(56616577,59),(113233155,3),(58457665,5),(116915331,3),(69300817,23)] (.rf 8191 445957 (.rd 8191 1048447 445957 [(524223,3)] (.rf 155383 445957 (.rd 155383 5091590143 445957 [(621531,3),(1243063,89),(2486127,3),(4972255,5),(9944511,3),(19889023,7),(39778047,3),(79556095,5),(159112191,3),(318224383,37),(636448767,3),(1272897535,5),(2545795071,3)] (.br 524287
                                    (.rf 8191 2984891 (.rd 8191 2147205121 2984891 [(4193791,7),(8387583,3),(16775167,1531),(33550335,3),(67100671,11),(134201343,3),(268402687,7),(536805375,3),(1073610751,19),(2079580225,5)] (.rf 524287 2984891 (.rd 524287 16777183 2984891 [(4194295,5),(8388591,3)] (.bp 131071 4194271 []
                                      (.rd 8191 169585628517 10351949 [(2147221503,3),(4294443007,33601),(8588886015,3),(17177772031,7),(34355544063,3),(68711088127,11),(137422176255,3),(4159160451,3),(8318320903,53),(16636641807,3),(33273283615,5),(66546567231,3),(133093134463,1879),(2545484305,5),(5090968611,3),(10181937223,227),(20363874447,3),(40727748895,5),(81455497791,3),(162910995583,7),(8588869633,1447),(17177739267,3),(34355478535,5),(68710957071,3),(137421914143,7817),(68710547521,7),(137421095043,3)] (.rf 4194271 10351949 (.rd 4194271 33554167 10351949 [(16777083,3)] (.bp 126943 16248703 []
                                        (.rd 8191 467298876243 28525142 [(274844352511,23),(325821991167,3),(274843828287,3),(274842190087,347),(266186252545,5)] (.rf 524287 28525142 (.rd 524287 17037967499521 28525142 [(33554367,3),(67108735,5),(134217471,3),(268434943,7),(536869887,3),(1073739775,5),(2147479551,3),(4294959103,59),(8589918207,3),(17179836415,5),(34359672831,3),(68719345663,20897),(137438691327,3),(274877382655,5),(549754765311,3),(1099509530623,7),(2199019061247,3),(4398038122495,5),(8796076244991,3),(4398003519553,7),(8796007039107,3)] (.rd 16248703 2079833983 28525142 [(32497405,5),(64994811,3),(129989623,2239),(259979247,3),(519958495,5),(1039916991,3)] (.bp 4194271 33554167 []
                                          (.rf 223 190322618 (.rd 223 233803903 190322618 [] (.rd 8191 1064745010183 190322618 [(549688705023,3),(651643982335,5),(549687656575,5),(532372505091,3),(549684363793,5669)] (.rf 33554167 190322618 (.rd 33554167 1073733343 190322618 [(268433335,5),(536866671,3)] (.bp 223 233803903 [8191]
                                            (.rf 233803903 1023386746 (.rd 233803903 478830393343 1023386746 [(1870431223,47),(3740862447,3),(7481724895,5),(14963449791,3),(29926899583,7),(59853799167,3),(119707598335,5),(239415196671,3)] (.bp 33554167 1073733343 []
                                              (.dr 2147483647 (.rf 155383 21825595593 (.rd 155383 52137883385325 21825595593 [(40732721151,3),(81465442303,7),(162930884607,3),(325861769215,5),(651723538431,3),(1303447076863,47),(2606894153727,3),(5213788307455,5),(10427576614911,3),(20855153229823,11),(41710306459647,3),(162930573841,7),(325861147683,3),(651722295367,11),(1303444590735,3),(2606889181471,1392851),(5213778362943,3),(10427556725887,7),(20855113451775,3),(41710226903551,67),(5049544436497,11),(10099088872995,3),(20198177745991,7),(40396355491983,3)] (.rf 16248703 21825595593 (.rd 16248703 2180863999606783 21825595593 [(33277343743,7),(66554687487,3),(133109374975,5),(266218749951,3),(532437499903,3697),(1064874999807,3),(2129749999615,5),(4259499999231,3),(8518999998463,23),(17037999996927,3),(34075999993855,5),(68151999987711,3),(136303999975423,7),(272607999950847,3),(545215999901695,5),(1090431999803391,3)] (.rf 1073733343 21825595593 (.rd 1073733343 35184094183423 21825595593 [(34359466975,5),(68718933951,3),(137437867903,7),(274875735807,3),(549751471615,5),(1099502943231,3),(2199005886463,17),(4398011772927,3),(8796023545855,5),(17592047091711,3)] .udf)))))))
                                              (.rd 33554167 11258910216289773 1023386746 [(2147466687,3),(4294933375,5),(8589866751,3),(17179733503,17),(34359467007,3),(68718934015,5),(137437868031,3),(274875736063,79),(549751472127,3),(1099502944255,5),(2199005888511,3),(4398011777023,17),(8796023554047,3),(17592047108095,5),(35184094216191,3),(70368188432383,73523),(140736376864767,3),(281472753729535,5),(562945507459071,3),(1125891014918143,17),(2251782029836287,3),(4503564059672575,5),(9007128119345151,3)] (.bp 16248703 2079833983 []
                                                (.rd 524287 175921525948413 2014747597 [(17592152489983,67),(35184304979967,3),(70368609959935,5),(140737219919871,3),(35184027107857,61),(70368054215715,3),(140736108431431,137)] (.rd 2079833983 4259499997183 2014747597 [(4159667965,5),(8319335931,3),(16638671863,11),(33277343727,3),(66554687455,5),(133109374911,3),(266218749823,13),(532437499647,3),(1064874999295,5),(2129749998591,3)] (.br 2147483647
                                                  (.rf 155383 32595798269 (.rd 155383 52137883385325 32595798269 [(40732721151,3),(81465442303,7),(162930884607,3),(325861769215,5),(651723538431,3),(1303447076863,47),(2606894153727,3),(5213788307455,5),(10427576614911,3),(20855153229823,11),(41710306459647,3),(162930573841,7),(325861147683,3),(651722295367,11),(1303444590735,3),(2606889181471,1392851),(5213778362943,3),(10427556725887,7),(20855113451775,3),(41710226903551,67),(10427494261921,11),(20854988523843,3),(41709977047687,13)] (.rf 2147483647 32595798269 (.rd 2147483647 720575944338702333 32595798269 [(34359738351,3),(68719476703,17),(137438953407,3),(274877906815,5),(549755813631,3),(1099511627263,7),(2199023254527,3),(4398046509055,5),(8796093018111,3),(17592186036223,17),(35184372072447,3),(70368744144895,5),(140737488289791,3),(281474976579583,19),(562949953159167,3),(1125899906318335,5),(2251799812636671,3),(4503599625273343,7),(9007199250546687,3),(18014398501093375,5),(36028797002186751,3),(72057594004373503,31),(144115188008747007,3),(288230376017494015,5),(576460752034988031,3)] .udf))))
                                                  .udf)))
                                                (.rd 16248703 2180863999606783 1023386746 [(4159667967,3),(8319335935,5),(16638671871,3),(33277343743,7),(66554687487,3),(133109374975,5),(266218749951,3),(532437499903,3697),(1064874999807,3),(2129749999615,5),(4259499999231,3),(8518999998463,23),(17037999996927,3),(34075999993855,5),(68151999987711,3),(136303999975423,7),(272607999950847,3),(545215999901695,5),(1090431999803391,3),(1090423387990801,17),(2180846775981603,3)] (.br 2147483647
                                                  (.rd 2147483647 720575944338702333 1955086167 [(4294967293,9241),(8589934587,3),(17179869175,5),(34359738351,3),(68719476703,17),(137438953407,3),(274877906815,5),(549755813631,3),(1099511627263,7),(2199023254527,3),(4398046509055,5),(8796093018111,3),(17592186036223,17),(35184372072447,3),(70368744144895,5),(140737488289791,3),(281474976579583,19),(562949953159167,3),(1125899906318335,5),(2251799812636671,3),(4503599625273343,7),(9007199250546687,3),(18014398501093375,5),(36028797002186751,3),(72057594004373503,31),(144115188008747007,3),(288230376017494015,5),(576460752034988031,3)] .udf)
                                                  .udf)))))))
                                            (.rd 223 1108813087 190322618 [(233832447,3),(467664895,5),(935329791,3),(467607807,3),(935215615,5),(277203271,31),(554406543,3),(233832001,13),(467664003,3),(935328007,113)] (.bp 33554167 1073733343 []
                                              (.rd 1073733343 35184094183423 231325855 [(2147466685,5),(4294933371,3),(8589866743,17),(17179733487,3),(34359466975,5),(68718933951,3),(137437867903,7),(274875735807,3),(549751471615,5),(1099502943231,3),(2199005886463,17),(4398011772927,3),(8796023545855,5),(17592047091711,3)] .udf)
                                              (.rd 33554167 11258910216289773 190322618 [(2147466687,3),(4294933375,5),(8589866751,3),(17179733503,17),(34359467007,3),(68718934015,5),(137437868031,3),(274875736063,79),(549751472127,3),(1099502944255,5),(2199005888511,3),(4398011777023,17),(8796023554047,3),(17592047108095,5),(35184094216191,3),(70368188432383,73523),(140736376864767,3),(281472753729535,5),(562945507459071,3),(1125891014918143,17),(2251782029836287,3),(4503564059672575,5),(9007128119345151,3)] .udf)))))))))
                                          (.rd 4194271 137437872127 28525142 [(67108335,3),(134216671,367),(268433343,3),(536866687,7),(1073733375,3),(2147466751,31),(4294933503,3),(8589867007,43),(17179734015,3),(34359468031,7),(68718936063,3)] .udf))))))
                                        (.rd 126943 259979263 10351949 [(32497407,3),(64994815,5),(129989631,3)] (.bp 524287 16777183 []
                                          (.rd 8191 442811750687 27030384 [(274844352511,23),(266186268927,3),(325821991167,3),(274842190087,347),(274843811905,5)] (.rd 16777183 906987397856543 27030384 [(33554365,5),(67108731,3),(134217463,19),(268434927,3),(536869855,5),(1073739711,3),(2147479423,17),(4294958847,3),(8589917695,5),(17179835391,3),(34359670783,33773),(68719341567,3),(137438683135,5),(274877366271,3),(549754732543,17),(1099509465087,3),(2199018930175,5),(4398037860351,3),(8796075720703,47),(17592151441407,3),(35184302882815,5),(70368605765631,3),(140737211531263,17),(281474423062527,3),(562948846125055,5)] (.bp 4194271 33554167 []
                                            (.rf 223 139026994 (.rd 223 233803903 139026994 [(226466311,3041)] (.rd 8191 2277540215707 139026994 [(549688705023,3),(1099377410047,7),(2198754820095,3),(532372537855,5),(1064745075711,3),(2129490151423,79),(651643982335,5),(1303287964671,3),(549687623811,3),(1099375247623,61),(2198750495247,3),(549684363793,5669),(1099368727587,3),(2198737455175,5)] (.rd 16777183 4664962640555803 139026994 [(1125897692250111,3),(2251795384500223,43),(4503590769000447,3),(1125888800343121,251),(2251777600686243,3),(4503555201372487,13)] (.rf 33554167 139026994 (.rd 33554167 1073733343 139026994 [(268433335,5),(536866671,3)] (.bp 223 233803903 [8191]
                                              (.rf 126943 342963849 (.rd 126943 4159668223 342963849 [(519958527,3),(1039917055,5),(2079834111,3)] (.rd 16777183 5629488494804925 342963849 [] (.rd 233803903 478830393343 342963849 [(467607805,5),(935215611,3),(1870431223,47),(3740862447,3),(7481724895,5),(14963449791,3),(29926899583,7),(59853799167,3),(119707598335,5),(239415196671,3)] (.bp 33554167 1073733343 []
                                                (.rd 1073733343 35184094183423 503923224 [(2147466685,5),(4294933371,3),(8589866743,17),(17179733487,3),(34359466975,5),(68718933951,3),(137437867903,7),(274875735807,3),(549751471615,5),(1099502943231,3),(2199005886463,17),(4398011772927,3),(8796023545855,5),(17592047091711,3)] .udf)
                                                (.rd 33554167 11258910216289773 342963849 [(2147466687,3),(4294933375,5),(8589866751,3),(17179733503,17),(34359467007,3),(68718934015,5),(137437868031,3),(274875736063,79),(549751472127,3),(1099502944255,5),(2199005888511,3),(4398011777023,17),(8796023554047,3),(17592047108095,5),(35184094216191,3),(70368188432383,73523),(140736376864767,3),(281472753729535,5),(562945507459071,3),(1125891014918143,17),(2251782029836287,3),(4503564059672575,5),(9007128119345151,3)] .udf))))))
                                              (.rd 223 1108813087 139026994 [(233832447,3),(467664895,5),(935329791,3),(467607807,3),(935215615,5),(452932623,3),(905865247,7),(277203271,31),(554406543,3)] (.bp 126943 259979263 []
                                                (.rd 8191 2748443541501 298829740 [(2606575929343,71)] (.rd 16777183 5629488494804925 298829740 [] (.rd 259979263 33277345663 298829740 [(519958525,5),(1039917051,3),(2079834103,4021),(4159668207,3),(8319336415,5),(16638672831,3)] (.bp 33554167 1073733343 []
                                                  (.rd 1073733343 35184094183423 414068866 [(2147466685,5),(4294933371,3),(8589866743,17),(17179733487,3),(34359466975,5),(68718933951,3),(137437867903,7),(274875735807,3),(549751471615,5),(1099502943231,3),(2199005886463,17),(4398011772927,3),(8796023545855,5),(17592047091711,3)] (.bp 223 1108813087 [155383]
                                                    (.rd 1108813087 567712300543 660854690 [(2217626173,7),(4435252347,3),(8870504695,5),(17741009391,3),(35482018783,28201),(70964037567,3),(141928075135,5),(283856150271,3)] .udf)
                                                    (.rd 223 74826383805 414068866 [(1870659583,13),(3741319167,3),(7482638335,5),(14965276671,3),(29930553343,439),(59861106687,3),(1870431231,3),(3740862463,13),(7481724927,3),(14963449855,5),(29926899711,3),(59853799423,11),(2217626175,3),(4435252351,19379),(8870504703,3),(17741009407,11),(35482018815,3),(70964037631,19),(7482623617,7),(14965247235,3),(29930494471,37),(59860988943,3)] .udf)))
                                                  (.rd 33554167 11258910216289773 298829740 [(2147466687,3),(4294933375,5),(8589866751,3),(17179733503,17),(34359467007,3),(68718934015,5),(137437868031,3),(274875736063,79),(549751472127,3),(1099502944255,5),(2199005888511,3),(4398011777023,17),(8796023554047,3),(17592047108095,5),(35184094216191,3),(70368188432383,73523),(140736376864767,3),(281472753729535,5),(562945507459071,3),(1125891014918143,17),(2251782029836287,3),(4503564059672575,5),(9007128119345151,3)] .udf)))))
                                                (.rd 126943 4159668223 139026994 [(519958527,3),(1039917055,5),(2079834111,3)] .udf))))))))))
                                            (.rd 4194271 137437872127 27030384 [(67108335,3),(134216671,367),(268433343,3),(536866687,7),(1073733375,3),(2147466751,31),(4294933503,3),(8589867007,43),(17179734015,3),(34359468031,7),(68718936063,3)] .udf))))
                                          (.rd 524287 10854784570725 10351949 [(33554367,3),(67108735,5),(134217471,3),(268434943,7),(536869887,3),(1073739775,5),(2147479551,3),(4294959103,59),(8589918207,3),(17179836415,5),(34359672831,3),(68719345663,20897),(137438691327,3),(274877382655,5),(549754765311,3),(1099509530623,7),(2199019061247,3),(4398038122495,5),(8796076244991,3),(4398003519553,7),(8796007039107,3)] .udf)))))))
                                      (.rd 131071 67108351 2984891 [(8388543,3),(16777087,71),(33554175,3)] .udf))))))
                                    (.bp 8191 1048447 []
                                      (.bp 1048447 2096893 []
                                        (.rd 2096893 5166773708501 1232007 [(4193785,5),(8387571,3),(16775143,7),(33550287,3),(67100575,5),(134201151,3),(268402303,13),(536804607,3),(1073609215,5),(2147218431,3),(4294436863,21407),(8588873727,3),(17177747455,5),(34355494911,3),(68710989823,7),(137421979647,3),(274843959295,5),(549687918591,3),(1099375837183,13),(2198751674367,3),(4397503348735,5)] .udf)
                                        (.rd 1048447 8588877823 776048 [(4193787,3),(8387575,5),(16775151,3),(33550303,29),(67100607,3),(134201215,5),(268402431,3),(536804863,7),(1073609727,3),(2147219455,5),(4294438911,3)] .udf))
                                      (.rd 8191 2147205121 445957 [(2096895,3),(4193791,7),(8387583,3),(16775167,1531),(33550335,3),(67100671,11),(134201343,3),(268402687,7),(536805375,3),(1073610751,19),(2079580225,5)] .udf))))))))
                                  (.rd 19423 636452863 115233 [(310767,3),(621535,5),(1243071,3),(2486143,11),(4972287,3),(9944575,5),(19889151,3),(39778303,2693),(79556607,3),(159113215,5),(318226431,3)] (.bp 8191 262111 []
                                    (.bp 262111 524221 []
                                      (.rd 524221 274842779647 338375 [(1048441,17),(2096883,3),(4193767,41),(8387535,3),(16775071,1447),(33550143,3),(67100287,29),(134200575,3),(268401151,17),(536802303,3),(1073604607,43),(2147209215,3),(4294418431,37),(8588836863,3),(17177673727,73),(34355347455,3),(68710694911,17),(137421389823,3)] (.br 524287
                                        (.bp 524287 1048573 []
                                          (.rf 223 10607501 (.rd 223 116916223 10607501 [(14614527,3),(29229055,5),(58458111,3),(17325315,3),(34650631,97),(69301263,3),(56616577,59),(113233155,3),(58457665,5),(116915331,3)] (.rf 131071 10607501 (.rd 131071 67108351 10607501 [(16777087,71),(33554175,3)] (.rf 1048573 10607501 (.rd 1048573 2147477503 10607501 [(16777167,3),(33554335,5),(67108671,3),(134217343,13),(268434687,3),(536869375,5),(1073738751,3)] (.bp 126943 16248703 []
                                            (.rd 16248703 2079833983 30553438 [(32497405,5),(64994811,3),(129989623,2239),(259979247,3),(519958495,5),(1039916991,3)] (.bp 131071 67108351 []
                                              (.rd 67108351 536866807 56090706 [(134216701,31),(268433403,3)] (.bp 223 116916223 []
                                                (.rd 116916223 25210684917005819 107815170 [(233832445,5),(467664891,3),(935329783,17),(1870659567,3),(3741319135,5),(7482638271,3),(14965276543,7),(29930553087,3),(59861106175,5),(119722212351,3),(239444424703,11),(478888849407,3),(957777698815,5),(1915555397631,3),(3831110795263,19),(7662221590527,3),(15324443181055,5),(30648886362111,3),(61297772724223,7),(122595545448447,3),(245191090896895,5),(490382181793791,3),(980764363587583,12041),(1961528727175167,3),(3923057454350335,5),(7846114908700671,3),(15692229817401343,17)] (.bp 67108351 536866807 []
                                                  (.rd 116916223 31545806594699593 134907739 [(31384459634802687,3)] (.rd 536866807 70368206127103 134907739 [(1073733613,29),(2147467227,3),(4294934455,5),(8589868911,3),(17179737823,59),(34359475647,3),(68718951295,5),(137437902591,3),(274875805183,7),(549751610367,3),(1099503220735,5),(2199006441471,3),(4398012882943,3299),(8796025765887,3),(17592051531775,5),(35184103063551,3)] .udf))
                                                  (.rd 67108351 2199006445567 107815170 [(1073733615,3),(2147467231,7),(4294934463,3),(8589868927,761),(17179737855,3),(34359475711,11),(68718951423,3),(137437902847,7),(274875805695,3),(549751611391,18583),(1099503222783,3)] .udf)))
                                                (.rd 223 554410111 56090706 [(233832447,3),(467664895,5),(138602527,7),(277205055,3),(233802565,5),(467605131,3),(467663557,17)] .udf)))
                                              (.rd 131071 68718952447 30553438 [(134216703,3),(268433407,11),(536866815,3),(1073733631,8941),(2147467263,3),(4294934527,13),(8589869055,3),(17179738111,61),(34359476223,3)] .udf)))
                                            (.rd 126943 259979263 10607501 [(32497407,3),(64994815,5),(129989631,3)] .udf))))))))
                                          (.rd 524287 16777183 954244 [(2097147,3),(4194295,5),(8388591,3)] .udf))
                                        .udf))
                                      (.rd 262111 107800487857 205639 [(1048443,3),(2096887,13),(4193775,3),(8387551,137),(16775103,3),(33550207,761),(67100415,3),(134200831,41),(268401663,3),(536803327,5197),(1073606655,3),(2147213311,71),(4294426623,3),(8588853247,13),(17177706495,3),(34355412991,131),(68710825983,3)] .udf))
                                    (.rd 8191 1048447 115233 [(524223,3)] .udf)))))
                                (.bp 19423 155383 []
                                  (.rd 223 45179353 101299 [(14614527,3),(29229055,5),(14612743,37),(29225487,3)] (.rd 155383 5091590143 101299 [(310765,5),(621531,3),(1243063,89),(2486127,3),(4972255,5),(9944511,3),(19889023,7),(39778047,3),(79556095,5),(159112191,3),(318224383,37),(636448767,3),(1272897535,5),(2545795071,3)] (.bp 8191 262111 []
                                    (.rd 223 73638167 165108 [(58458111,3),(56616577,59),(69300817,23)] (.bp 262111 524221 []
                                      (.rd 223 107494919 241020 [] (.rd 524221 252695490839 241020 [(1048441,17),(2096883,3),(4193767,41),(8387535,3),(16775071,1447),(33550143,3),(67100287,29),(134200575,3),(268401151,17),(536802303,3),(1073604607,43),(2147209215,3),(4294418431,37),(8588836863,3),(17177673727,73),(34355347455,3),(68710694911,17),(137421389823,3)] .udf))
                                      (.rd 262111 86553245975 165108 [(1048443,3),(2096887,13),(4193775,3),(8387551,137),(16775103,3),(33550207,761),(67100415,3),(134200831,41),(268401663,3),(536803327,5197),(1073606655,3),(2147213311,71),(4294426623,3),(8588853247,13),(17177706495,3),(34355412991,131),(68710825983,3)] .udf)))
                                    (.rd 8191 1048447 101299 [(524223,3)] .udf))))
                                  (.rd 19423 636452863 61322 [(310767,3),(621535,5),(1243071,3),(2486143,11),(4972287,3),(9944575,5),(19889151,3),(39778303,2693),(79556607,3),(159113215,5),(318226431,3)] .udf)))))
                              (.rd 3967 2031103 41348 [(253887,3),(507775,5),(1015551,3)] (.br 131071
                                (.rd 131071 4194271 60403 [(262141,11),(524283,3),(1048567,13),(2097135,3)] (.bp 19423 155383 []
                                  (.rd 155383 5091590143 98815 [(310765,5),(621531,3),(1243063,89),(2486127,3),(4972255,5),(9944511,3),(19889023,7),(39778047,3),(79556095,5),(159112191,3),(318224383,37),(636448767,3),(1272897535,5),(2545795071,3)] (.bp 8191 262111 []
                                    (.bp 262111 524221 []
                                      (.rd 524221 238437728081 227421 [(1048441,17),(2096883,3),(4193767,41),(8387535,3),(16775071,1447),(33550143,3),(67100287,29),(134200575,3),(268401151,17),(536802303,3),(1073604607,43),(2147209215,3),(4294418431,37),(8588836863,3),(17177673727,73),(34355347455,3),(68710694911,17),(137421389823,3)] (.br 524287
                                        (.rd 524221 274842779647 401642 [] (.bp 524287 1048573 []
                                          (.rd 1048573 2147477503 650998 [(2097145,5),(4194291,3),(8388583,7),(16777167,3),(33554335,5),(67108671,3),(134217343,13),(268434687,3),(536869375,5),(1073738751,3)] (.bp 223 1769281 [3967]
                                            (.rd 1769281 14154247 1029970 [(3538561,13),(7077123,3)] .udf)
                                            (.rd 223 7077127 650998 [(1826815,5),(3653631,3),(3538563,3)] (.bp 3967 2031103 []
                                              (.rd 223 116916223 958074 [(7307263,17),(14614527,3),(29229055,5),(58458111,3),(58457665,5),(116915331,3),(69300817,23)] (.rd 2031103 16248823 958074 [(4062205,5),(8124411,3)] .udf))
                                              (.rd 3967 519962623 650998 [(4062207,3),(8124415,5),(16248831,3),(32497663,11),(64995327,3),(129990655,5),(259981311,3)] .udf)))))
                                          (.rd 524287 16777183 401642 [(2097147,3),(4194295,5),(8388591,3)] (.bp 223 1769281 [3967]
                                            (.rd 1769281 14154247 519594 [(3538561,13),(7077123,3)] .udf)
                                            (.rd 223 7077127 401642 [(1826815,5),(3653631,3),(3538563,3)] .udf)))))
                                        .udf))
                                      (.rd 262111 83147375641 158611 [(1048443,3),(2096887,13),(4193775,3),(8387551,137),(16775103,3),(33550207,761),(67100415,3),(134200831,41),(268401663,3),(536803327,5197),(1073606655,3),(2147213311,71),(4294426623,3),(8588853247,13),(17177706495,3),(34355412991,131),(68710825983,3)] (.br 524287
                                        (.rd 262111 119212800797 227409 [] (.bp 524287 1048573 []
                                          (.rd 262111 152226729691 290386 [(137421651967,28627)] (.rd 1048573 2147477503 290386 [(2097145,5),(4194291,3),(8388583,7),(16777167,3),(33554335,5),(67108671,3),(134217343,13),(268434687,3),(536869375,5),(1073738751,3)] .udf))
                                          (.rd 524287 16777183 227409 [(2097147,3),(4194295,5),(8388591,3)] .udf)))
                                        .udf)))
                                    (.rd 8191 1048447 98815 [(524223,3)] .udf)))
                                  (.rd 19423 636452863 60403 [(310767,3),(621535,5),(1243071,3),(2486143,11),(4972287,3),(9944575,5),(19889151,3),(39778303,2693),(79556607,3),(159113215,5),(318226431,3)] .udf)))
                                (.bp 19423 155383 []
                                  (.rd 155383 5091590143 56340 [(310765,5),(621531,3),(1243063,89),(2486127,3),(4972255,5),(9944511,3),(19889023,7),(39778047,3),(79556095,5),(159112191,3),(318224383,37),(636448767,3),(1272897535,5),(2545795071,3)] .udf)
                                  (.rd 19423 636452863 41348 [(310767,3),(621535,5),(1243071,3),(2486143,11),(4972287,3),(9944575,5),(19889151,3),(39778303,2693),(79556607,3),(159113215,5),(318226431,3)] .udf)))))))
                            (.rd 607 9943873 13215 [(38847,3),(77695,5),(155391,3),(310783,11),(621567,3),(1243135,5),(2486271,3),(4972543,29),(4815937,7),(9631875,3)] .udf))))
                        .udf))))
                    (.rd 31 37633 2223 [(7935,3),(15871,59),(31743,3),(13825,5),(27651,3)] .udf)))))))))
                  (.rd 19 18125 477 [(1215,3),(2431,11),(4863,3),(9727,71),(1177,11),(2355,3),(4711,7),(9423,3),(8473,37),(16947,3)] (.rl 19 23293 477 954 [.m3,.cp 41,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 53,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 43,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 47,.cp 3,.m3,.cp 67,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 97,.cp 3,.m3,.so 7,.cp 3,.m3,.sn 257,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3,.sq 23,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 29,.cp 3,.m3,.sn 269,.cp 3,.m3,.cp 61,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 37,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 113,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.so 11,.cp 3,.m3,.cp 7,.cp 3,.m3,.sq 19,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 41,.cp 3,.m3,.cp 59,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 13,.cp 3,.m3] (.bp 31 991 []
                    (.rd 19 34959 920 [(33895,5)] (.rl 19 37657 920 1840 [.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 197,.cp 3,.m3,.cp 17,.cp 3,.m3,.sn 467,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 103,.cp 3,.m3,.so 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 59,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 29,.cp 3,.m3,.so 7,.cp 3,.m3,.sn 61,.cp 3,.m3,.so 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3] (.rd 991 7927 920 [(1981,7),(3963,3)] (.bp 223 1783 []
                      (.rd 1783 228223 1899 [(3565,5),(7131,3),(14263,17),(28527,3),(57055,5),(114111,3)] (.bp 991 7927 []
                        (.rd 19 94885 2497 [(38911,167),(77823,3),(67753,7)] (.rl 19 98533 2497 4994 [.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 419,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 67,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 13,.cp 3,.m3,.sn 631,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 127,.cp 3,.m3,.cp 101,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 97,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 37,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 281,.cp 3,.m3,.cp 41,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 163,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 149,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3] (.rd 7927 39587437 2497 [(15853,83),(31707,3),(63415,5),(126831,3),(253663,29),(507327,3),(1014655,5),(2029311,3),(4058623,2969),(8117247,3),(16234495,5),(32468991,3)] .udf)))
                        (.rd 991 2029567 1899 [(15855,3),(31711,19),(63423,3),(126847,7),(253695,3),(507391,67),(1014783,3)] .udf)))
                      (.rd 223 410319 920 [(3567,3),(7135,5),(14271,3),(28543,17),(57087,3),(114175,5),(228351,3)] (.rl 223 487477 920 1840 [.cp 3,.m3,.sn 461,.cp 3,.m3,.cp 673,.cp 3,.m3,.so 29,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 73,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 151,.cp 3,.m3,.cp 281,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 191,.cp 3,.m3,.cp 5,.cp 3,.m3,.sn 241,.cp 3,.m3,.cp 19,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 677,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 79,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 83,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 653,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 727,.cp 3,.m3,.cp 601,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 103,.cp 3,.m3,.cp 23,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 149,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 53,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 17,.cp 3,.m3,.cp 197,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 67,.cp 3,.m3,.cp 263,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 167,.cp 3,.m3,.so 5,.cp 3,.m3] .udf))))))
                    (.rd 31 3967 477 [(1983,3)] .udf)))))))
                (.rd 7 433 152 [(265,5)] (.bp 7 433 [31]
                  (.rd 433 3463 235 [(865,5),(1731,3)] .udf)
                  (.rd 7 1063 152 [(447,3),(895,5),(531,3),(867,3)] (.bp 19 607 []
                    (.rd 7 2841 203 [(1791,3),(1735,5)] (.rl 7 2953 203 406 [.cp 3,.m3,.cp 19,.cp 3,.m3,.cp 41,.cp 3,.m3] .udf))
                    (.rd 19 5775 152 [(1215,3),(2431,11),(4863,3),(1177,11),(2355,3),(4711,7)] (.rl 19 7333 152 304 [.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 61,.cp 3,.m3,.sn 89,.cp 3,.m3,.cp 13,.cp 3,.m3,.sn 23,.cp 3,.m3,.cp 5,.cp 3,.m3,.sq 19,.cp 3,.m3] .udf))))))))))))
              (.bp 19 37 []
                (.rf 37 86 (.rd 37 6363 86 [(147,3),(295,5),(591,3),(1183,7),(2367,3),(4735,5)] (.rl 37 7177 86 172 [.cp 3,.m3,.cp 17,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3] (.br 127
                  (.rf 7 263 (.rd 7 1777 263 [(447,3),(895,5),(517,11),(1035,3)] (.rd 37 9397 263 [] (.rf 127 263 (.rd 127 66801 263 [(507,3),(1015,5),(2031,3),(4063,17),(8127,3),(16255,5),(32511,3),(65023,7)] (.rl 127 71881 263 526 [.cp 3,.m3,.cp 11,.cp 3,.m3,.so 67,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 5,.cp 3,.m3] .udf))))))
                  .udf))))
                (.rd 19 151 26 [(75,3)] .udf))))
            (.rd 5 79 11 [(39,3),(69,3)] (.br 31
              (.rd 7 223 17 [] (.bp 31 61 []
                (.rd 61 487 24 [(121,11),(243,3)] (.bp 5 79 []
                  (.br 127
                    (.rd 127 11937 47 [(253,11),(507,3),(1015,5),(2031,3),(4063,17),(8127,3)] (.rl 127 39877 47 94 [.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 47,.cp 3,.m3,.cp 61,.cp 3,.m3,.so 29,.cp 3,.m3,.so 61,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 23,.cp 3,.m3,.so 73,.cp 3,.m3,.cp 97,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 59,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 71,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 103,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 73,.cp 3,.m3,.cp 5,.cp 3,.m3,.sq 127,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 71,.cp 3,.m3,.cp 13,.cp 3,.m3,.so 37,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3] (.bp 79 157 []
                      (.bp 7 223 []
                        (.rd 223 1783 97 [(445,5),(891,3)] (.bp 157 313 []
                          (.rl 127 53593 140 314 [.uo 157,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 19,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 11,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 101,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 23,.cp 3,.m3] (.rd 313 2503 140 [(625,5),(1251,3)] .udf))
                          (.rd 157 5023 97 [(627,3),(1255,5),(2511,3)] .udf)))
                        (.rd 7 853 67 [(447,3)] .udf))
                      (.rd 79 631 47 [(315,3)] .udf))))
                    .udf)
                  (.rd 5 139 24 [] (.br 127
                    (.rd 127 7619 30 [(253,11),(507,3),(1015,5),(2031,3),(4063,17)] (.rl 127 39877 30 60 [.m3,.so 31,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 37,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 67,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 47,.cp 3,.m3,.cp 61,.cp 3,.m3,.so 29,.cp 3,.m3,.so 61,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 23,.cp 3,.m3,.so 73,.cp 3,.m3,.cp 97,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 59,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 71,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 103,.cp 3,.m3,.cp 13,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 7,.cp 3,.m3,.so 5,.cp 3,.m3,.cp 17,.cp 3,.m3,.cp 73,.cp 3,.m3,.cp 5,.cp 3,.m3,.sq 127,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 11,.cp 3,.m3,.so 17,.cp 3,.m3,.cp 5,.cp 3,.m3,.so 71,.cp 3,.m3,.cp 13,.cp 3,.m3,.so 37,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 5,.cp 3,.m3] .udf))
                    .udf))))
                (.rd 31 991 17 [(123,3),(247,13),(495,3)] .udf)))
              .udf))))))
        .udf))
      (.rd 3 11 3 [] (.br 7
        (.bp 3 11 []
          (.rd 11 43 5 [(21,3)] (.bp 7 13 []
            (.rd 13 103 9 [(25,5),(51,3)] (.br 31
              (.bp 11 43 []
                (.rd 43 1547 18 [(85,5),(171,3),(343,7),(687,3),(1375,5)] (.rl 43 5503 18 36 [.m3,.cp 23,.cp 3,.m3,.cp 31,.cp 3,.m3,.cp 7,.cp 3,.m3,.cp 29,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 37,.cp 3,.m3,.so 37,.cp 3,.m3,.cp 19,.cp 3,.m3,.sq 43,.cp 3,.m3,.cp 5,.cp 3,.m3,.cp 11,.cp 3,.m3,.cp 17,.cp 3,.m3,.so 5,.cp 3,.m3,.so 29,.cp 3,.m3,.cp 5,.cp 3,.m3] (.bp 31 61 []
                  (.rd 61 487 25 [(121,11),(243,3)] (.bp 13 103 []
                    (.rd 103 823 33 [(205,5),(411,3)] .udf)
                    (.rd 13 649 25 [(207,3),(415,5)] (.rl 13 1117 25 50 [.cp 11,.cp 3,.m3,.so 7,.cp 3,.m3,.cp 5,.cp 3,.m3,.sn 17,.cp 3,.m3,.cp 31,.cp 3,.m3,.so 5,.cp 3,.m3] .udf))))
                  (.rd 31 991 18 [(123,3),(247,13),(495,3)] .udf))))
                (.rd 11 285 13 [(87,3),(175,5)] (.rl 11 373 13 26 [.cp 3,.so 7,.m3,.cp 3] .udf)))
              .udf))
            (.rd 7 69 5 [(27,3),(55,5)] (.rl 7 181 5 10 [.cp 3,.m3,.sq 7,.cp 3,.m3,.so 5,.cp 3,.m3] .udf))))
          (.rd 3 23 4 [] (.bp 7 13 []
            (.rd 13 103 5 [(25,5),(51,3)] .udf)
            (.rd 7 55 4 [(27,3)] (.rl 7 181 4 8 [.cp 5,.cp 3,.so 3,.sq 7,.cp 3,.cp 5,.so 5,.cp 3,.so 3] .udf)))))
        .udf)))
    .udf)

private def initState : State :=
  { pIn := [], used := [], hasMod2 := false, roots := R0List, lbs := [] }

private theorem mersenneWits_ok : checkMersenneWits mersenneCompWits = true := by
  decide +kernel

private theorem z1Wits_ok : checkZ1Wits z1CompWits = true := by
  decide +kernel

private theorem cert_ok : checkCert myCert initState = true := by
  decide +kernel

end OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H3

open OMA.P_Erdos1052_erdos_1052_R49_H2_R1_H3 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H3 := by
  intro n hn hrep ht
  obtain ⟨P, hD⟩ := extract_H3Data hn hrep ht
  have hInit : StateValid P initState :=
    ⟨List.nodup_nil, by simp [initState], by simp [initState], by simp [initState],
      fun r hr _ => Or.inr hr, by simp [initState]⟩
  exact checkCert_sound hD mersenneCompWits z1CompWits mersenneWits_ok z1Wits_ok
    myCert initState cert_ok hInit
