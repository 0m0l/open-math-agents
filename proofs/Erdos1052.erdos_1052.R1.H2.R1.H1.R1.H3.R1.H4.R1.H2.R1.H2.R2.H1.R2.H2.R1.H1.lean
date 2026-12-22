import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1
import Mathlib

/-! Three repeated odd primes cannot realize the registered external 17-supplier branch.
The smooth-shift geometric bound extends the two-repeat proof by futurum-dev,
which draws on adammcarter and pwamsley2015. The first 17-adic component
witnesses come from honggyu420 in merged PR #52300. -/

/- With 19 repeated, the four-mod-eight external-17 branch requires at least four repeats.
The modulo-17 residue test is from the merged parent PR #52300. -/

namespace External17Three

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src fact_pos)

private theorem exponent_residue {q k e : ℕ} (hk : 0 < k)
    (period : (q : ZMod 17) ^ (2 * k) = 1)
    (unique_residue : ∀ r : Fin (2 * k), 1 + (q : ZMod 17) ^ r.val = 0 → r.val = k)
    (hd : 17 ∣ 1 + q ^ e) : e % (2 * k) = k := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hpow : (q : ZMod 17) ^ e = (q : ZMod 17) ^ (e % (2 * k)) := by
    conv_lhs => rw [← Nat.mod_add_div e (2 * k)]
    rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [hpow] at hz
  exact unique_residue ⟨_, Nat.mod_lt _ (by omega)⟩ hz


private theorem simple {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (hm : p ∈ n.primeFactors) (h2 : p ≠ 2) (h : p ∉ S) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hm
  have one := fact_pos hm
  by_contra ne
  exact h ((hS p).mpr ⟨pp, h2, (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem next_prime {n p t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : p ∈ n.primeFactors) (pr : t.Prime) (cop : t.Coprime 2)
    (hd : t ∣ 1 + p^n.factorization p) : t ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pr, cop.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hm hd), hn.2.ne'⟩

private theorem mem_factors {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n) (h : p ∈ S) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨((hS p).mp h).1,
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hS p).mp h).2.2, hn.2.ne'⟩

/- An external supplier of 17 cannot coexist with 19 as the third and final repeated prime. -/
theorem four_of_nineteen {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (even : ∀ t ∈ n.primeFactors, t % 3 = 2 → n.factorization t % 2 = 0)
    (h17 : 17 ∈ S) (h19 : 19 ∈ S) (hbig : 41761 ∈ n.primeFactors)
    (external : ∃ q ∈ S, q ≠ 17 ∧ q ≠ 5 ∧ q ≠ 19 ∧ q ≠ 41761 ∧
      17 ∣ 1 + q^n.factorization q) : 4 ≤ S.card := by
  obtain ⟨q, hq, q17, q5, q19, qbig, supply⟩ := external
  by_contra! small
  have sub : ({17, 19, q} : Finset ℕ) ⊆ S := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro h17 (And.intro h19 hq)
  have triple : ({17, 19, q} : Finset ℕ).card = 3 := by simp [q17.symm, q19.symm]
  have eqS : S = {17, 19, q} := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  have outside {p : ℕ} (n17 : p ≠ 17) (n19 : p ≠ 19) (nq : q ≠ p) : p ∉ S := by
    simp [eqS, n17, n19, nq.symm]
  have no5 : 5 ∉ n.primeFactors := by
    intro h
    have s := simple hn hS h (by decide) (outside (by decide) (by decide) q5)
    have e := even 5 h (by decide)
    omega
  have qm := mem_factors hn hS hq
  by_cases q157 : q = 157
  · subst q
    have res := exponent_residue (q := 157) (k := 2) (by decide) (by decide) (by decide) supply
    exact no5 (next_prime hn qm (by decide) (by decide)
      ((by decide : 5 ∣ 1 + 157^2).trans (one_add_pow_dvd_of_odd_mul res)))
  by_cases q79 : q = 79
  · subst q
    have res := exponent_residue (q := 79) (k := 8) (by decide) (by decide) (by decide) supply
    have m97 := next_prime hn qm (by norm_num : Nat.Prime 97) (by decide)
      ((by decide : 97 ∣ 1 + 79^8).trans (one_add_pow_dvd_of_odd_mul res))
    have s97 := simple hn hS m97 (by decide) (outside (by decide) (by decide) (by decide))
    have h49 : 7^2 ∣ n := (by decide : Nat.Coprime (7^2) 2).dvd_of_dvd_mul_left
      (dvd_two_mul_of_src hn m97 (by rw [s97]; decide))
    exact outside (p := 7) (by decide) (by decide) (by decide)
      ((hS 7).mpr ⟨by decide, by decide, h49⟩)
  have ebig := simple hn hS hbig (by decide) (outside (by decide) (by decide) qbig)
  have m157 := next_prime hn hbig (by norm_num : Nat.Prime 157) (by decide)
    (by rw [ebig]; decide)
  have e157 := simple hn hS m157 (by decide) (outside (by decide) (by decide) q157)
  have m79 := next_prime hn m157 (by norm_num : Nat.Prime 79) (by decide)
    (by rw [e157]; decide)
  have e79 := simple hn hS m79 (by decide) (outside (by decide) (by decide) q79)
  exact no5 (next_prime hn m79 (by decide) (by decide) (by rw [e79]; decide))

private theorem prime_17273021 : Nat.Prime 17273021 := by
  refine lucas_primality 17273021 (2 : ZMod 17273021) (by reduce_mod_char) (fun t ht hd => ?_)
  have fac : 17273021 - 1 = [2^2, 5^1, 17^1, 101^1, 503^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, d⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq ht (by norm_num)).mp (ht.dvd_of_dvd_pow d)]
    reduce_mod_char
    decide

private theorem prime_89455004423659313 : Nat.Prime 89455004423659313 := by
  refine lucas_primality 89455004423659313 (3 : ZMod 89455004423659313) (by reduce_mod_char) (fun t ht hd => ?_)
  have fac : 89455004423659313 - 1 = [2^4, 97^1, 1279^1, 2609^1, 17273021^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x, hx, d⟩ := (Prime.dvd_prod_iff ht.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  · rw [(Nat.prime_dvd_prime_iff_eq ht (by first | exact prime_17273021 | norm_num)).mp (ht.dvd_of_dvd_pow d)]
    reduce_mod_char
    decide


private theorem lift_test {x k r : ℕ} (hk : 0 < k)
    (per : (x : ZMod 17) ^ (2*k) = 1)
    (only : ∀ e : Fin (2*k), 1 + (x : ZMod 17)^e.val = 0 → e.val = k)
    (d : r ∣ 1+x^k) {e : ℕ} (supp : 17 ∣ 1+x^e) : r ∣ 1+x^e :=
  d.trans (one_add_pow_dvd_of_odd_mul (exponent_residue hk per only supp))

/- The first row of each chain is the witness from the parent reduction. The
second row supplies a fresh inert prime whenever that witness itself supplies 17. -/
private theorem named_chains {w : ℕ} (name : w = 5 ∨ w = 19 ∨ w = 41761) :
    ∃ r M : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ≠ w ∧ r % 3 = 2 ∧
      M % 3 = 2 ∧ ¬ 2 ∣ M ∧ ¬ 17 ∣ M ∧ ¬ w ∣ M ∧ ¬ r ∣ M ∧
      (∀ e : ℕ, 17 ∣ 1 + w^e → r ∣ 1+w^e) ∧
      (∀ e : ℕ, 17 ∣ 1 + r^e → M ∣ 1+r^e) := by
  rcases name with rfl | rfl | rfl
  · refine ⟨11489, 8928508542206678973825111106673, by norm_num,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, ?_, ?_⟩
    · intro e hd
      exact lift_test (k := 8) (by decide) (by decide) (by decide) (by decide +kernel) hd
    · intro e hd
      exact lift_test (k := 8) (by decide) (by decide) (by decide) (by decide +kernel) hd
  · refine ⟨3833, 6348576540833, by norm_num,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, ?_, ?_⟩
    · intro e hd
      exact lift_test (k := 4) (by decide) (by decide) (by decide) (by decide +kernel) hd
    · intro e hd
      exact lift_test (k := 4) (by decide) (by decide) (by decide) (by decide +kernel) hd
  · refine ⟨89455004423659313, 1883387349805517837093555006299676370496624283779449861868792435793, prime_89455004423659313,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, ?_, ?_⟩
    · intro e hd
      exact lift_test (k := 4) (by decide) (by decide) (by decide) (by decide +kernel) hd
    · intro e hd
      exact lift_test (k := 4) (by decide) (by decide) (by decide) (by decide +kernel) hd

private theorem inert_mem {n s : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (even : ∀ t ∈ n.primeFactors, t % 3 = 2 → n.factorization t % 2 = 0)
    (sm : s ∈ n.primeFactors) (s2 : s ≠ 2) (mod3 : s % 3 = 2) : s ∈ S := by
  by_contra h
  have h1 := simple hn hS sm s2 h
  have he := even s sm mod3
  omega

/- With just three repeats, the member of {5,19,41761} cannot also supply the external donor's 17. -/
theorem four_of_both_suppliers {n w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n)
    (even : ∀ t ∈ n.primeFactors, t % 3 = 2 → n.factorization t % 2 = 0)
    (h17 : 17 ∈ S) (hw : w ∈ S) (name : w = 5 ∨ w = 19 ∨ w = 41761)
    (wsupp : 17 ∣ 1 + w^n.factorization w)
    (external : ∃ q ∈ S, q ≠ 17 ∧ q ≠ 5 ∧ q ≠ 19 ∧ q ≠ 41761 ∧
      17 ∣ 1 + q^n.factorization q) : 4 ≤ S.card := by
  obtain ⟨q, hq, q17, q5, q19, qbig, qsupp⟩ := external
  obtain ⟨r, M, pr, r2, r17, rw', rmod, Mmod, M2, M17, Mw, Mr, first, second⟩ :=
    named_chains name
  have w17 : w ≠ 17 := by rcases name with rfl | rfl | rfl <;> decide
  have qw : q ≠ w := by rcases name with rfl | rfl | rfl <;> assumption
  have rmem := next_prime hn (mem_factors hn hS hw) pr (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp d).symm)).symm (first _ wsupp)
  have rs := inert_mem hn hS even rmem r2 rmod
  by_contra! small
  have sub : ({17,w,q} : Finset ℕ) ⊆ S := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro h17 (And.intro hw hq)
  have card : ({17,w,q} : Finset ℕ).card = 3 := by simp [qw.symm, q17.symm, w17.symm]
  have eqS : S = {17,w,q} := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  have rq : r = q := by simpa [eqS, r17, rw'] using rs
  subst q
  obtain ⟨s, ps, sd, smod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 M Mmod
  have s2 : s ≠ 2 := by rintro rfl; exact M2 sd
  have smem := next_prime hn rmem ps (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun d => s2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ps).mp d).symm)).symm
    (sd.trans (second _ qsupp))
  have ss := inert_mem hn hS even smem s2 smod
  have s17 : s ≠ 17 := by rintro rfl; exact M17 sd
  have sw : s ≠ w := by rintro rfl; exact Mw sd
  have sr : s ≠ r := by rintro rfl; exact Mr sd
  simp [eqS, s17, sw, sr] at ss

end External17Three

/- Orders of the external 17-supplier in an exact three-repeat support. -/
namespace External17DonorOrder
open Finset OMA.R_Erdos1052_erdos_1052_R1


set_option maxHeartbeats 1600000 in
private theorem reduced {q e m d : ℕ} (hm : 1 < m) (e0 : e≠0) (hd : m∣1+q^e)
    (table : ∀ i : Fin m, i.val ≠ 0 → i.val^d % m = 1) :
    (q%m)^(e%d)%m=m-1 := by
  have r := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt hm] at r
  have hr := Nat.mod_lt (q^e) (by omega : 0 < m)
  have last : q^e%m=m-1 := by
    by_contra h
    have small : 1+q^e%m < m := by omega
    rw [Nat.mod_eq_of_lt small] at r
    omega
  have q0 : q%m≠0 := by
    intro h
    rw [Nat.pow_mod,h,zero_pow e0,Nat.zero_mod] at last
    omega
  have per : q^d ≡ 1 [MOD m] := by
    change q^d%m=1%m
    rw [Nat.mod_eq_of_lt hm,Nat.pow_mod]
    exact table ⟨_,Nat.mod_lt _ (by omega)⟩ q0
  have eq : q^e ≡ q^(e%d) [MOD m] := by
    conv_lhs => rw [← Nat.mod_add_div e d]
    rw [pow_add,pow_mul]
    simpa using (Nat.ModEq.refl (q^(e%d))).mul (per.pow (e/d))
  change q^e%m=q^(e%d)%m at eq
  rw [← Nat.pow_mod, ←eq,last]

set_option maxHeartbeats 1600000 in
private theorem order_17 {q e : ℕ} (e0 : e≠0) (supply : 17∣1+q^e) :
    (Odd e → q%17=16) ∧ (e%4=2 → q%17=4 ∨ q%17=13) := by
  have short := reduced (m:=17) (d:=16) (by decide) e0 supply (by decide +kernel)
  have tab : ∀ i : Fin 17, ∀ j : Fin 16, i.val^j.val%17=16 →
      (j.val%2=1 → i.val=16) ∧ (j.val%4=2 → i.val=4 ∨ i.val=13) := by decide +kernel
  have sol := tab ⟨q%17,Nat.mod_lt _ (by decide)⟩ ⟨e%16,Nat.mod_lt _ (by decide)⟩ short
  change (e%16%2=1 → q%17=16) ∧ (e%16%4=2 → q%17=4 ∨ q%17=13) at sol
  exact ⟨fun h => sol.1 (by obtain ⟨i,hi⟩ := h; omega), fun h => sol.2 (by omega)⟩

set_option maxHeartbeats 1600000 in
private theorem order_5 {q e : ℕ} (ee : Even e) (e0 : e≠0) (supply : 5∣1+q^e) :
    e%4=2 ∧ (q%5=2 ∨ q%5=3) := by
  have short := reduced (m:=5) (d:=4) (by decide) e0 supply (by decide +kernel)
  have tab : ∀ i : Fin 5, ∀ j : Fin 4, i.val^j.val%5=4 → j.val%2=0 →
      j.val=2 ∧ (i.val=2 ∨ i.val=3) := by decide +kernel
  apply tab ⟨q%5,Nat.mod_lt _ (by decide)⟩ ⟨e%4,Nat.mod_lt _ (by decide)⟩ short
  change e%4%2=0
  obtain ⟨i,hi⟩ := ee
  omega

/- Complete parity and residue alternatives for the external donor in the three-repeat branch. -/
set_option maxHeartbeats 1600000 in
theorem alternatives {n q t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n)
    (hS : ∀ p, p ∈ ({17,t,q} : Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (inert : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (named : t=5 ∨ t=19 ∨ t=41761) (q5 : q≠5)
    (odd17 : Odd ((1+q^n.factorization q).factorization 17)) :
    (Odd (n.factorization q) ∧ q%17=16) ∨
    (t=5 ∧ 5∣1+q^n.factorization q ∧ n.factorization q%4=2 ∧
      (q%5=2 ∨ q%5=3) ∧ (q%17=4 ∨ q%17=13)) := by
  let e := n.factorization q
  let m := 1+q^e
  obtain ⟨pq,q2,qsq⟩ := (hS q).mp (by simp)
  have e2 : 2≤e := (pq.pow_dvd_iff_le_factorization hn.2.ne').mp qsq
  have e0 : e≠0 := by omega
  have qn : q∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨pq,(dvd_pow_self q (by decide : (2:ℕ)≠0)).trans qsq,hn.2.ne'⟩
  have cd : m∣2*n := by
    rw [← prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun p => 1+p^n.factorization p) qn
  have m0 : m≠0 := by dsimp [m]; omega
  have d17 : 17∣m := by
    by_contra h
    have hz := Nat.factorization_eq_zero_of_not_dvd h
    obtain ⟨i,hi⟩ := odd17
    change m.factorization 17=2*i+1 at hi
    omega
  have order := order_17 e0 d17
  rcases Nat.even_or_odd e with ee|oe
  swap
  · exact Or.inl ⟨oe,order.1 oe⟩
  have q3nz : q%3≠0 := fun z => no3 ((Nat.dvd_of_mod_eq_zero z).trans (Nat.dvd_of_mem_primeFactors qn))
  have qe3 : q^e%3=1 := by
    obtain ⟨k,hk⟩ := ee
    have eq : e=2*k := by omega
    have sq : q^2%3=1 := by
      rw [Nat.pow_mod]
      rcases (show q%3=1 ∨ q%3=2 by omega) with h|h <;> rw [h]
    rw [eq,pow_mul,Nat.pow_mod,sq,one_pow]
    decide
  have m3 : m%3=2 := by dsimp [m]; omega
  have qe4 : q^e%4=1 := by
    obtain ⟨k,hk⟩ := ee
    have eq : e=2*k := by omega
    have oq := Nat.odd_iff.mp (pq.odd_of_ne_two q2)
    have sq : q^2%4=1 := by
      rw [Nat.pow_mod]
      rcases (show q%4=1 ∨ q%4=3 by omega) with h|h <;> rw [h]
    rw [eq,pow_mul,Nat.pow_mod,sq,one_pow]
    decide
  have d2 : 2∣m := by dsimp [m]; omega
  have val2 : m.factorization 2 = 1 := by
    have pos := Nat.prime_two.factorization_pos_of_dvd m0 d2
    by_contra ne
    have four : 4∣m := (Nat.prime_two.pow_dvd_iff_le_factorization m0).mpr
      (by omega : 2 ≤ m.factorization 2)
    dsimp [m] at four
    omega
  have memn {p : ℕ} (pp : p.Prime) (p2 : p≠2) (dm : p∣m) : p∈n.primeFactors := by
    have d := pp.dvd_mul.mp (dm.trans cd)
    exact Nat.mem_primeFactors.mpr ⟨pp,d.resolve_left (fun h =>
      p2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left pp.ne_one)),hn.2.ne'⟩
  have in_repeats {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (r : p%3=2) :
      p∈({17,t,q}:Finset ℕ) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have par := inert p hp r
    exact (hS p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have dq : ¬q∣m := fun d => pq.not_dvd_one (by
    simpa [m] using Nat.dvd_sub d (dvd_pow_self q e0))
  have d5 : 5∣m := by
    by_contra absent
    have evenv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1.Supplier.component_parity m0 d2 m3 (fun p hp p2 p17 => ?_) odd17
    · obtain ⟨i,hi⟩ := evenv
      omega
    have pp := Nat.prime_of_mem_primeFactors hp
    have dm := Nat.dvd_of_mem_primeFactors hp
    have pn := memn pp p2 dm
    have z : p%3≠0 := fun h => no3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors pn))
    by_contra h
    have p3 : p%3=2 := by omega
    have mem := in_repeats pn p2 p3
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with eq|eq|eq
    · exact p17 eq
    · rcases named with h|h|h <;> subst p <;> subst t <;> first | exact absent dm | omega
    · exact dq (eq ▸ dm)
  have five := in_repeats (memn (by decide : Nat.Prime 5) (by decide) d5) (by decide) (by decide)
  have t5 : t=5 := by
    simp only [mem_insert,mem_singleton] at five
    exact ((five.resolve_left (by decide)).resolve_right q5.symm).symm
  have o5 := order_5 ee e0 d5
  exact Or.inr ⟨t5,d5,o5.1,o5.2,order.2 o5.1⟩

/- For the registered three-repeat hypotheses, every external supplier is the given odd donor. -/
set_option maxHeartbeats 1600000 in
theorem registered {n q t : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (no3 : ¬3∣n)
    (inert : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (card : S.card≤3) (h17 : 17∈S) (ht : t∈S) (named : t=5 ∨ t=19 ∨ t=41761)
    (hq : q∈S) (q17 : q≠17) (q5 : q≠5) (q19 : q≠19) (qbig : q≠41761)
    (sup : 17∣1+q^n.factorization q)
    (source : ∃ w∈S, w≠17 ∧ n.factorization w%16≠0 ∧
      Odd ((1+w^n.factorization w).factorization 17)) :
    S={17,t,q} ∧ Odd ((1+q^n.factorization q).factorization 17) ∧
      q%17 ∈ ({4,13,16} : Finset ℕ) ∧
      ((Odd (n.factorization q) ∧ q%17=16) ∨
        (t=5 ∧ 5∣1+q^n.factorization q ∧ n.factorization q%4=2 ∧
          (q%5=2 ∨ q%5=3) ∧ (q%17=4 ∨ q%17=13))) := by
  have ext : ∃ p∈S, p≠17 ∧ p≠5 ∧ p≠19 ∧ p≠41761 ∧ 17∣1+p^n.factorization p :=
    ⟨q,hq,q17,q5,q19,qbig,sup⟩
  have no_named : ¬17∣1+t^n.factorization t := fun hd =>
    (by have := External17Three.four_of_both_suppliers hn hS inert h17 ht named hd ext; omega)
  have qt : q≠t := by rcases named with rfl|rfl|rfl <;> assumption
  have t17 : t≠17 := by rcases named with rfl|rfl|rfl <;> decide
  have sub : ({17,t,q}:Finset ℕ) ⊆ S := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro h17 (And.intro ht hq)
  have triple : ({17,t,q}:Finset ℕ).card=3 := by simp [q17.symm,qt.symm,t17.symm]
  have eq := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  obtain ⟨w,hw,w17,-,ov⟩ := source
  have wd : 17∣1+w^n.factorization w := by
    by_contra nd
    have hz := Nat.factorization_eq_zero_of_not_dvd nd
    obtain ⟨k,hk⟩ := ov
    omega
  have wq : w=q := by
    rw [eq] at hw
    simp only [mem_insert,mem_singleton] at hw
    exact (hw.resolve_left w17).resolve_left (fun h => no_named (h ▸ wd))
  subst w
  have data := alternatives hn no3 (fun p => by simpa only [← eq] using hS p) inert named q5 ov
  refine ⟨eq,ov,?_,data⟩
  rcases data with ⟨-,d⟩ | ⟨-,-,-,-,d|d⟩ <;> simp [d]


end External17DonorOrder

/- Three-repeat versions of the retained smooth-shift estimates in the merged proof
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.H2`. We use its finite reciprocal
mass and Graham path arguments. That proof credits adammcarter and pwamsley2015,
including desk notes #221580, #221583, and #222829. -/

namespace ExternalThreeMass
open Finset

def invNat (x : ℕ) : ℚ := 1 / (x:ℚ)
def lossInv (x : ℕ) : ℚ := (x:ℚ)/((x:ℚ)-2)
def geom (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
    n = ∏ p∈S,p^n.factorization p := by
  calc
    n = ∏ p∈n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_subset hs
      intro p _ hp
      have he : n.factorization p = 0 := by
        by_contra h
        exact hp ((Nat.support_factorization n) ▸ (Finsupp.mem_support_iff.mpr h))
      simp [he]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem mass {S X : Finset ℕ} (hb : ∀ p ∈ S, 2 ≤ p)
    (hs : ∀ n∈X, n≠0 ∧ n.primeFactors ⊆ S) :
    ∑ n∈X, invNat n ≤ ∏ p∈S, geom p := by
  classical
  let m := X.sup (fun n => S.sup (fun p => n.factorization p))
  let f := fun (n : ℕ) (p : S) => n.factorization p.val
  let w := fun (g : S → ℕ) => ∏ p : S,(1/(p.val:ℚ))^(g p)
  have val (n : ℕ) (hn : n∈X) : w (f n) = invNat n := by
    rw [show w (f n) = ∏ p∈S,(1/(p:ℚ))^n.factorization p from
      Finset.prod_coe_sort S (fun p => (1/(p:ℚ))^n.factorization p)]
    simp_rw [one_div,inv_pow,Finset.prod_inv_distrib]
    have ex := congrArg (fun k : ℕ => (k:ℚ)) (expand (hs n hn).1 (hs n hn).2)
    push_cast at ex
    simp [invNat,←ex]
  have inj : Set.InjOn f X := by
    intro x hx y hy heq
    have eqs (p : ℕ) (hp : p∈S) : x.factorization p=y.factorization p := congrFun heq ⟨p,hp⟩
    rw [expand (hs _ hx).1 (hs _ hx).2,expand (hs _ hy).1 (hs _ hy).2]
    exact prod_congr rfl (fun p hp => by rw [eqs p hp])
  let box := Fintype.piFinset (fun _ : S => range (m+1))
  have sub : X.image f ⊆ box := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Fintype.mem_piFinset.mpr
    intro p
    have h := (Finset.le_sup (f:=fun z => n.factorization z) p.property).trans
      (Finset.le_sup (f:=fun z => S.sup (fun r => z.factorization r)) hn)
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have geo (p k : ℕ) (hp : 2≤p) : ∑ i∈range k, (1/(p:ℚ))^i ≤ geom p := by
    have hpos : (0:ℚ)<p := by exact_mod_cast (by omega : 0<p)
    have big : (1:ℚ)<p := by exact_mod_cast (by omega : 1<p)
    have eq := geom_sum_mul (1/(p:ℚ)) k
    have pos : 0 ≤ (1/(p:ℚ))^k := by positivity
    unfold geom
    apply (le_div_iff₀ (by linarith)).mpr
    let z := ∑ i∈range k, (1/(p:ℚ))^i
    change z * ((p:ℚ)-1) ≤ p
    change z * (1/(p:ℚ)-1) = _ at eq
    have aux : z * ((p:ℚ)-1) = (p:ℚ) - p*(1/(p:ℚ))^k := by
      calc _ = -((p:ℚ) * (z*(1/(p:ℚ)-1))) := by field_simp; ring
           _ = _ := by rw [eq]; ring
    nlinarith [mul_nonneg hpos.le pos]
  calc
    ∑ n∈X, invNat n = ∑ g∈X.image f,w g := by rw [sum_image inj]; exact sum_congr rfl (fun n hn => (val n hn).symm)
    _ ≤ ∑ g∈box,w g := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p : S, ∑ i∈range (m+1),(1/(p.val:ℚ))^i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ p : S, geom p.val := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun p _ => geo _ _ (hb _ p.property))
    _ = _ := Finset.prod_coe_sort S geom


set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem even_mass {S X : Finset ℕ} (h2 : 2 ∉ S) (hs : ∀ p ∈ S, 2 ≤ p)
    (hx : ∀ t∈X, 0 < t ∧ 2 ∣ t ∧ (t/2).primeFactors ⊆ insert 2 S) :
    ∑ t∈X, invNat t ≤ ∏ p∈S, geom p := by
  classical
  let Y := X.image (fun t => t/2)
  have scale (t : ℕ) (h : t ∈ X) : 2*(t/2)=t := Nat.mul_div_cancel' (hx t h).2.1
  have inj : Set.InjOn (fun t : ℕ => t/2) X := by
    intro s hs t ht eq
    change s/2=t/2 at eq
    have := scale s hs; have := scale t ht; omega
  have tot := mass (S:=insert 2 S) (X:=Y) (fun p hp => by
    rcases mem_insert.mp hp with rfl | h
    · decide
    · exact hs p h) (fun t ht => by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact ⟨by have := scale z hz; have := (hx z hz).1; omega,(hx z hz).2.2⟩)
  have eq : (∑ t∈Y, invNat t) = 2*∑ t∈X, invNat t := by
    dsimp only [Y]
    rw [sum_image inj,mul_sum]
    apply sum_congr rfl
    intro t ht
    have et := congrArg (fun k : ℕ => (k:ℚ)) (scale t ht)
    push_cast at et
    unfold invNat
    rw [←et]
    ring
  rw [eq, prod_insert h2, show geom 2 = 2 by norm_num [geom]] at tot
  linarith
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem retained (T : Finset ℕ) (hT : ∀ t∈T, 2<t) :
    1 - 2 * ∑ t∈T, invNat t ≤ ∏ t∈T, (1-2*invNat t) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have gt := hT t (mem_insert_self t T)
    have hq : (2:ℚ)<t := by exact_mod_cast gt
    have pos : 0 ≤ 1-2*invNat t := by
      unfold invNat; rw [mul_one_div]; exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hq.le)
    have ih' := ih fun z hz => hT z (mem_insert_of_mem hz)
    have mul := mul_le_mul_of_nonneg_left ih' pos
    have s : 0 ≤ ∑ z∈T, invNat z := sum_nonneg fun z _ => by unfold invNat; positivity
    have v : 0 ≤ invNat t := by unfold invNat; positivity
    rw [sum_insert ht,prod_insert ht]
    nlinarith [mul_nonneg v s]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem certificate (K G X : Finset ℕ) (C M : ℚ)
    (hc : 0 ≤ C) (mass : ∑ t∈X∪K, invNat t ≤ M)
    (hx : ∀ t∈X, 2<t) (hg : ∀ t∈G, 2<t) (hnear : X∩K ⊆ G)
    (numeric : C * G.prod lossInv < 2*(1-2*(M- ∑ t∈K,invNat t))) :
    C*X.prod lossInv < 2 := by
  classical
  let T := X \ K
  have dis : Disjoint T K := disjoint_sdiff_self_left
  have unionEq : T ∪ K = X∪K := by ext t; simp [T]
  rw [←unionEq,sum_union dis] at mass
  have pos (t : ℕ) (h : 2<t) : 1 ≤ lossInv t := by
    have qt : (2:ℚ)<t := by exact_mod_cast h
    unfold lossInv; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have gpos : 0 ≤ G.prod lossInv := prod_nonneg fun t ht => (zero_le_one.trans (pos t (hg t ht)))
  have tpos (t : ℕ) (h : t∈T) : 2<t := hx t (mem_sdiff.mp h).1
  have ret := retained T tpos
  let r := ∏ t∈T, (1-2*invNat t)
  have rpos : 0 < r := by
    change _ < ∏ t∈T,(1-2*invNat t)
    exact prod_pos fun t ht => by
      have qt : (2:ℚ)<t := by exact_mod_cast tpos t ht
      unfold invNat; rw [mul_one_div]; exact sub_pos.mpr ((div_lt_one (by linarith)).mpr qt)
  have identity : T.prod lossInv * r = 1 := by
    unfold r
    rw [←prod_mul_distrib]
    apply prod_eq_one
    intro t ht
    have qt : (2:ℚ)<t := by exact_mod_cast tpos t ht
    unfold lossInv invNat
    field_simp [show (t:ℚ)-2≠0 by linarith,show (t:ℚ)≠0 by linarith]
  have nears := prod_le_prod_of_subset_of_one_le (f:=lossInv) hnear
    (fun t ht => zero_le_one.trans (pos t (hg t (hnear ht)))) (fun t ht _ => pos t (hg t ht))
  have upper : C*X.prod lossInv*r ≤ C*G.prod lossInv := by
    rw [←prod_inter_mul_prod_sdiff X K lossInv]
    change C * ((X∩K).prod lossInv * T.prod lossInv) * r ≤ _
    calc C * ((X∩K).prod lossInv * T.prod lossInv) * r =
          C * (X∩K).prod lossInv * (T.prod lossInv * r) := by ring
      _ ≤ _ := by rw [identity,mul_one]; exact mul_le_mul_of_nonneg_left nears hc
  by_contra! bad
  have lower := mul_le_mul_of_nonneg_right bad rpos.le
  change 1-2*(∑ t∈T,invNat t) ≤ r at ret
  linarith

def coreFactor (u : ℕ) : ℚ := 1+1/(u:ℚ)^2

private def coeff (S : Finset ℕ) : ℚ := (1025/1024) * ∏ p∈S, coreFactor p

private def admissible (S X : Finset ℕ) : Prop := ∀ t∈X,
  2<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 S ∧ (t-1).Prime ∧ (t-1)%3=1 ∧ t-1∉S

private def near (B K : Finset ℕ) := K.filter (fun t =>
  (t-1).Prime ∧ (t-1)%3=1 ∧ t-1∉B)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem test {S B K X : Finset ℕ} {C M : ℚ} (h2 : 2 ∉ S) (hs : ∀ p∈S, 2 ≤ p)
    (Bsub : B ⊆ S) (smooth : ∀ t∈K, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 B)
    (core : coeff S ≤ C) (hc : 0 ≤ C) (geo : (∏ p∈S,geom p) ≤ M) (hx : admissible S X)
    (numeric : C * (near B K).prod lossInv < 2*(1-2*(M - ∑ t∈K, invNat t))) :
    coeff S * X.prod lossInv < 2 := by
  have mass := (even_mass (X:=X∪K) h2 hs (fun t ht => by
    rcases mem_union.mp ht with h | h
    · obtain ⟨gt,ev,sub,_⟩ := hx t h
      exact ⟨by omega,ev,sub⟩
    · obtain ⟨gt,ev,sub⟩ := smooth t h
      exact ⟨gt,ev,sub.trans (Finset.insert_subset_insert _ Bsub)⟩)).trans geo
  have bound := certificate K (near B K) X C M hc mass (fun t ht => (hx t ht).1)
    (fun t ht => by have := (mem_filter.mp ht).2.1.two_le; omega)
    (fun t ht => by
      obtain ⟨h,k⟩ := mem_inter.mp ht
      obtain ⟨_,_,_,pr,m3,nS⟩ := hx t h
      exact mem_filter.mpr ⟨k,pr,m3,fun h => nS (Bsub h)⟩) numeric
  have xp : 0 ≤ X.prod lossInv := prod_nonneg fun t ht => by
    have gt : (2:ℚ) < t := by exact_mod_cast (hx t ht).1
    unfold lossInv
    exact div_nonneg (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_right core xp).trans_lt bound

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem binary_bound {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬3 ∣ n) (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (localBound : ∀ X, admissible S X → coeff S * X.prod lossInv < 2) : padicValNat 2 n ≤ 9 := by
  classical
  let T := n.primeFactors.erase 2
  let P := T.filter (fun p => p∉S)
  let a := n.factorization 2
  have source (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p≠2 ∧ p^2 ∣ n := (hS p).mp hp
  have zpf (p : ℕ) (hp : p ∈ S) : p ∈ T := by
    obtain ⟨pr,h2,sq⟩ := source p hp
    exact mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩⟩
  have hs (r : ℕ) (hr : r ∈ n.primeFactors) (h2 : r≠2) (nr : r∉S) : n.factorization r=1 := by
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra other
    exact nr ((hS r).mpr ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have actual : T.filter (fun r => r ∈ S)=S := by ext r; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨zpf r h,h⟩⟩
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
  change a ≤ 9
  by_contra! large
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (show a ≠ 0 by omega)
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance hn h2 hs
  change (2^a+1)*(∏ z ∈ T.filter (fun r => r ∈ S),(1+z^n.factorization z))*(∏ p ∈ P,(p+1))=
    2^(a+1)*(∏ z ∈ T.filter (fun r => r ∈ S),z^n.factorization z)*(∏ p ∈ P,p) at E
  rw [actual] at E
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ ∏ p ∈ S,p^n.factorization p) : c ∈ S := by
    obtain ⟨r,hr,d⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hc (source r hr).1).mp (hc.dvd_of_dvd_pow d)) ▸ hr
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p≠2 := by
    have h := (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase h),ne_of_mem_erase h⟩
  have Kpos := Finset.prod_pos (s:=S) (f:=fun p => p^n.factorization p) fun p hp => pow_pos (source p hp).1.pos _
  let beta := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)
  have hpβ (p : ℕ) (hp : p ∈ P) : 1+1/(p:ℚ) ≤ beta p ∧ beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1) :=
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (pp p hp).1.two_le,le_rfl⟩
  obtain ⟨L,sub,term,bound⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen
    pp hK Kpos E beta hpβ (fun _ _ _ _ _ _ contra => False.elim (contra rfl))
  let X := L.image (fun p => p+1)
  have xin : admissible S X := by
    intro t ht
    obtain ⟨p,pl,rfl⟩ := mem_image.mp ht
    simp only [Nat.add_sub_cancel]
    have pm := sub pl
    have pr := pp p pm
    have odd := Nat.odd_iff.mp (pr.1.odd_of_ne_two pr.2)
    have pf := mem_of_mem_erase (mem_filter.mp pm).1
    have no := (mem_filter.mp pm).2
    have ep := hs p pf pr.2 no
    have dv := Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) pf
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn,ep,pow_one,add_comm 1 p] at dv
    have prime3 : ¬3 ∣ p := fun d => h3 (d.trans (Nat.dvd_of_mem_primeFactors pf))
    have shift3 : ¬3 ∣ p+1 := fun d => h3 ((Nat.prime_three.dvd_mul.mp (d.trans dv)).resolve_left (by decide))
    have low := pr.1.two_le
    have ev : 2 ∣ p+1 := by omega
    refine ⟨by omega,ev,?_,pr.1,by omega,no⟩
    intro r hr
    by_cases e : r=2
    · simp [e]
    · exact mem_insert_of_mem (term p pl r (Nat.prime_of_mem_primeFactors hr) e
        ((Nat.dvd_of_mem_primeFactors hr).trans (Nat.div_dvd_of_dvd ev)))
  have num := localBound X xin
  have same : X.prod lossInv = L.prod beta := by
    dsimp only [X]
    rw [prod_image (fun p _ q _ eq => by change p+1=q+1 at eq; omega)]
    apply prod_congr rfl
    intro p _
    dsimp [lossInv,beta]; push_cast; ring_nf
  rw [same] at num
  have power (z : ℕ) (hz : z ∈ S) : (1+(z:ℚ)^n.factorization z)/(z:ℚ)^n.factorization z ≤ coreFactor z := by
    obtain ⟨pr,_,sq⟩ := source z hz
    have e := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    have one : (1:ℚ) ≤ z := by exact_mod_cast pr.one_lt.le
    have zp : (0:ℚ) < z := by linarith
    have h := one_div_le_one_div_of_le (sq_pos_of_pos zp) (pow_le_pow_right₀ one e)
    rw [add_div,div_self (pow_pos zp _).ne']
    unfold coreFactor
    linarith
  have ratio : ((∏ p ∈ S,(1+p^n.factorization p) : ℕ):ℚ)/((∏ p ∈ S,p^n.factorization p : ℕ):ℚ) ≤
      ∏ p∈S, coreFactor p := by
    push_cast
    rw [←Finset.prod_div_distrib]
    exact prod_le_prod (fun p _ => by positivity) power
  have b2 : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    have e : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2^10) e
    norm_num at h ⊢
    linarith
  have nonneg : 0 ≤ L.prod beta := prod_nonneg fun p hp => by
    have lo : (2:ℚ) ≤ p := by exact_mod_cast (pp p (sub hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bd := mul_le_mul_of_nonneg_right (mul_le_mul b2 ratio (by positivity) (by norm_num)) nonneg
  unfold coeff at num
  linarith [bound,bd]



set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem geom_pos {m : ℕ} (hm : 5 ≤ m) : 0 ≤ geom m := by
  unfold geom
  have le : (1:ℚ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  exact div_nonneg (by positivity) (by linarith)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem geom_anti {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) : geom n ≤ geom m := by
  have mpos : (1:ℚ) < m := by exact_mod_cast (by omega : 1 < m)
  have npos : (1:ℚ) < n := by exact_mod_cast (by omega : 1 < n)
  have le : (m:ℚ) ≤ n := by exact_mod_cast hmn
  unfold geom
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem core_pos (m : ℕ) : 0 ≤ coreFactor m := by unfold coreFactor; positivity

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem core_anti {m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) : coreFactor n ≤ coreFactor m := by
  have mp : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have le : (m:ℚ) ≤ n := by exact_mod_cast hmn
  have h := one_div_le_one_div_of_le (sq_pos_of_pos mp) (pow_le_pow_left₀ mp.le le 2)
  unfold coreFactor; linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem triple_prod {w q : ℕ} (w17 : w ≠ 17) (q17 : q ≠ 17) (qw : q ≠ w)
    (f : ℕ → ℚ) : (∏ p∈({17,w,q} : Finset ℕ), f p) = f 17 * f w * f q := by
  rw [prod_insert (by simp [w17.symm, q17.symm]), prod_insert (by simpa using qw.symm), prod_singleton]
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem row {n w q Q : ℕ} {B K : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (hS : ∀ z, z ∈ ({17,w,q}:Finset ℕ) ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (w17 : w ≠ 17) (q17 : q ≠ 17) (qw : q ≠ w)
    (hw : 5 ≤ w) (hQ : 5 ≤ Q) (ql : Q ≤ q) (bs : B ⊆ ({17,w,q}:Finset ℕ))
    (smooth : ∀ t∈K, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 B)
    (num : ((1025/1024 : ℚ)*(coreFactor 17*coreFactor w*coreFactor Q)) * (near B K).prod lossInv <
      2*(1-2*((geom 17*geom w*geom Q) - ∑ t∈K, invNat t))) :
    padicValNat 2 n ≤ 9 := by
  apply binary_bound hn h3 hS
  intro X hx
  apply test (K:=K) (B:=B) (C:=(1025/1024)*(coreFactor 17*coreFactor w*coreFactor Q))
    (M:=geom 17*geom w*geom Q) (by simp; omega) _ bs smooth _ _ _ hx num
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  · rw [coeff, triple_prod w17 q17 qw]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (core_anti hQ ql)
      (mul_nonneg (core_pos 17) (core_pos w))) (by norm_num)
  · exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (core_pos 17) (core_pos w)) (core_pos Q))
  · rw [triple_prod w17 q17 qw]
    exact mul_le_mul_of_nonneg_left (geom_anti hQ ql)
      (mul_nonneg (geom_pos (by decide)) (geom_pos hw))

private def largeFiveKeys : Finset ℕ := {2,4,8,10,16,20,32,34,40,50,64,68,80,100,128,136,160,170,200,250,256,272,320,340,400,500,512,544,578,640,680,800,850,1000,1024}
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem largeFiveSmooth : ∀ t∈largeFiveKeys, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 ({5,17}:Finset ℕ) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem largeFiveNumeric :
    ((1025/1024:ℚ)*(coreFactor 17*coreFactor 5*coreFactor 45))*
      (near ({5,17}:Finset ℕ) largeFiveKeys).prod lossInv <
    2*(1-2*((geom 17*geom 5*geom 45) - ∑ t∈largeFiveKeys, invNat t)) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem largeFive {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (hS : ∀ z, z ∈ ({17,5,q}:Finset ℕ) ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (q17 : q ≠ 17) (qw : q ≠ 5) (hq : 45 ≤ q) : padicValNat 2 n ≤ 9 := by
  apply row hn h3 hS (by decide) q17 qw (by decide) (by decide) hq _ largeFiveSmooth largeFiveNumeric
  intro p hp
  simp only [mem_insert, mem_singleton] at hp ⊢
  tauto

private def thirteenFiveKeys : Finset ℕ := {2,4,8,10,16,20,26,32,34,40,50,52,64,68,80,100,104,128,130,136,160,170,200,208,250,256,260,272,320,338,340,400,416,442,500,512,520,544,578,640,650,676,680,800,832,850,884,1000,1024,1040,1088,1156,1250,1280,1300,1352,1360,1600,1664,1690,1700,1768,2000,2048}
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem thirteenFiveSmooth : ∀ t∈thirteenFiveKeys, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 ({5,13,17}:Finset ℕ) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem thirteenFiveNumeric :
    ((1025/1024:ℚ)*(coreFactor 17*coreFactor 5*coreFactor 13))*
      (near ({5,13,17}:Finset ℕ) thirteenFiveKeys).prod lossInv <
    2*(1-2*((geom 17*geom 5*geom 13) - ∑ t∈thirteenFiveKeys, invNat t)) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem thirteenFive {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (hS : ∀ z, z ∈ ({17,5,13}:Finset ℕ) ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) : padicValNat 2 n ≤ 9 :=
  row hn h3 hS (by decide) (by decide) (by decide) (by decide) (by decide) (le_refl 13)
    (by decide) thirteenFiveSmooth thirteenFiveNumeric

private def large41761Keys : Finset ℕ := {2,4,8,16,32,34,64,68,128,136,256}
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem large41761Smooth : ∀ t∈large41761Keys, 0<t ∧ 2∣t ∧ (t/2).primeFactors ⊆ insert 2 ({17}:Finset ℕ) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem large41761Numeric :
    ((1025/1024:ℚ)*(coreFactor 17*coreFactor 41761*coreFactor 11))*
      (near ({17}:Finset ℕ) large41761Keys).prod lossInv <
    2*(1-2*((geom 17*geom 41761*geom 11) - ∑ t∈large41761Keys, invNat t)) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem large41761 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬3 ∣ n)
    (hS : ∀ z, z ∈ ({17,41761,q}:Finset ℕ) ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (q17 : q ≠ 17) (qw : q ≠ 41761) (hq : 11 ≤ q) : padicValNat 2 n ≤ 9 := by
  apply row hn h3 hS (by decide) q17 qw (by decide) (by decide) hq _ large41761Smooth large41761Numeric
  intro p hp
  simp only [mem_insert, mem_singleton] at hp ⊢
  tauto

end ExternalThreeMass

/- Exclude three repeated odd primes in the branch with a second repeated supplier of 17. -/

namespace External17Triple

open Finset

/- Every instance of the external 17-supplier branch with binary exponent at least ten has
at least four repeated odd primes. -/
theorem four_repeats {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (no3 : ¬3 ∣ n)
    (large : 10 ≤ padicValNat 2 n)
    (inert : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h17 : 17 ∈ S) (big : 41761 ∈ n.primeFactors)
    (named : 41761 ∈ S ∨ 19 ∈ S ∨ 5 ∈ S)
    (source : ∃ w ∈ S, w ≠ 17 ∧ n.factorization w % 16 ≠ 0 ∧
      Odd ((1+w^n.factorization w).factorization 17))
    (external : ∃ q ∈ S, q ≠ 17 ∧ q ≠ 5 ∧ q ≠ 19 ∧ q ≠ 41761 ∧
      17 ∣ 1+q^n.factorization q) : 4 ≤ S.card := by
  by_contra! small
  have no19 : 19 ∉ S := fun h19 =>
    (Nat.not_le_of_gt small) (External17Three.four_of_nineteen hn hS inert h17 h19 big external)
  obtain ⟨q, hq, q17, q5, q19, qbig, supply⟩ := external
  have pick : ∃ t ∈ S, t = 5 ∨ t = 41761 := by
    rcases named with hb | h19 | h5
    · exact ⟨41761,hb,Or.inr rfl⟩
    · exact (no19 h19).elim
    · exact ⟨5,h5,Or.inl rfl⟩
  obtain ⟨t, ht, cases⟩ := pick
  have names : t=5 ∨ t=19 ∨ t=41761 := cases.elim Or.inl (fun h => Or.inr (Or.inr h))
  obtain ⟨tri, _, mod17, _⟩ := External17DonorOrder.registered hn hS no3 inert
    (by omega) h17 ht names hq q17 q5 q19 qbig supply source
  have primes : q.Prime := ((hS q).mp hq).1
  have smallprime : ∀ z : Fin 45, z.val.Prime → z.val%17 ∈ ({4,13,16} : Finset ℕ) →
      z.val=13 := by decide +kernel
  have reduce (hq45 : q < 45) : q=13 := smallprime ⟨q,hq45⟩ primes mod17
  rw [tri] at hS
  rcases cases with rfl | rfl
  · by_cases hq45 : 45 ≤ q
    · have := ExternalThreeMass.largeFive hn no3 hS q17 q5 hq45
      omega
    · have eq := reduce (by omega)
      subst q
      have := ExternalThreeMass.thirteenFive hn no3 hS
      omega
  · have hq11 : 11 ≤ q := by
      by_contra! lt
      have := reduce (by omega)
      omega
    have := ExternalThreeMass.large41761 hn no3 hS q17 qbig hq11
    omega

end External17Triple

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2_H2_R1.H1 := by
  intro n S
  exact @External17Triple.four_repeats n S
