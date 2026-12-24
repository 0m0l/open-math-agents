import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/- The two products and the residue argument generalize the quartic
proof by @sashaMSU in https://github.com/lefttosolve2/open-math-agents/pull/285136.
Here the second power can be any sufficiently large u with u = p modulo 3. -/
namespace OddSupport
open Finset

private lemma large {p u : ℕ} {S : Finset ℕ}
    (pos : ∀ q ∈ S, 1 ≤ q)
    (h : 2 * (∏ q ∈ S, q) = u*p + 1)
    (k : 2 * (∏ q ∈ S, (q-1)) + u = u*p + 2)
    (q : ℕ) (hq : q ∈ S) : p < q := by
  let v := ∏ t ∈ S.erase q, t
  have he : 2 * (q * v) = u*p + 1 := by
    simpa only [v, mul_prod_erase S (fun t => t) hq] using h
  have hb : (∏ t ∈ S.erase q, (t-1)) ≤ v :=
    prod_le_prod' fun _ _ => Nat.sub_le _ _
  rw [← mul_prod_erase S (fun t => t-1) hq] at k
  have ha := Nat.mul_le_mul_left (q-1) hb
  have ht : q * v = (q-1) * v + v := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel (pos q hq)]
    ring
  have hv : 2*v < u := by omega
  by_contra! hsmall
  have hh := Nat.mul_le_mul hsmall hv.le
  nlinarith only [he, hh]

private lemma support {p u : ℕ} {S : Finset ℕ}
    (hp : 11 ≤ p) (hu : p^3 ≤ u)
    (hu3 : (u : ZMod 3) = (p : ZMod 3)) (hp3 : (p : ZMod 3) ≠ 0)
    (pos : ∀ q ∈ S, 1 ≤ q)
    (h : 2 * (∏ q ∈ S, q) = u*p + 1)
    (k : 2 * (∏ q ∈ S, (q-1)) + u = u*p + 2) :
    p % 3 = 1 ∧ 4 ≤ S.card ∧ ∀ q ∈ S, p < q ∧ q % 3 = 2 := by
  have big := large pos h k
  have ha := congrArg (Nat.cast : ℕ → ZMod 3) h
  have hb := congrArg (Nat.cast : ℕ → ZMod 3) k
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_prod, Nat.cast_one, Nat.cast_ofNat, hu3] at ha hb
  have one : (∏ q ∈ S, (q : ZMod 3)) = 1 :=
    (show ∀ x y : ZMod 3, x ≠ 0 → 2*y = x*x+1 → y = 1 by decide) p _ hp3 ha
  have nz : (∏ q ∈ S, ((q-1 : ℕ) : ZMod 3)) ≠ 0 :=
    (show ∀ x y : ZMod 3, x ≠ 0 → 2*y+x = x*x+2 → y ≠ 0 by decide) p _ hp3 hb
  have two (q : ℕ) (hq : q ∈ S) : (q : ZMod 3) = 2 := by
    have ne0 : (q : ZMod 3) ≠ 0 := by
      intro hz
      exact one_ne_zero (one.symm.trans (prod_eq_zero (f := fun t : ℕ => (t : ZMod 3)) hq hz))
    have ne1 : (q : ZMod 3) ≠ 1 := by
      intro hz
      apply nz
      apply prod_eq_zero hq
      rw [Nat.cast_sub (pos q hq), Nat.cast_one, hz, sub_self]
    exact (show ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → x = 2 by decide) q ne0 ne1
  have prod : (∏ q ∈ S, ((q-1 : ℕ) : ZMod 3)) = 1 := by
    apply prod_eq_one
    intro q hq
    rw [Nat.cast_sub (pos q hq), Nat.cast_one, two q hq]
    decide
  rw [prod] at hb
  have ep : (p : ZMod 3) = 1 :=
    (show ∀ x : ZMod 3, x ≠ 0 → 2*1+x = x*x+2 → x = 1 by decide) p hp3 hb
  refine ⟨?_, ?_, fun q hq => ⟨big q hq, ?_⟩⟩
  · simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val ep
  · have parity : (2 : ZMod 3)^S.card = 1 := by
      rw [← one, ← prod_const]
      exact prod_congr rfl fun q hq => (two q hq).symm
    by_contra! small
    have card2 : S.card = 2 := by
      have hn : S.card ≠ 0 := by
        intro he
        rw [card_eq_zero.mp he, prod_empty] at h
        nlinarith [Nat.pow_le_pow_left hp 3]
      rcases (show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega) with e|e|e
      · rw [e] at parity
        exact False.elim ((by decide : (2 : ZMod 3)^1 ≠ 1) parity)
      · exact e
      · rw [e] at parity
        exact False.elim ((by decide : (2 : ZMod 3)^3 ≠ 1) parity)
    obtain ⟨q,r,hqr,rfl⟩ := card_eq_two.mp card2
    have hq := big q (by simp)
    have hr := big r (by simp)
    simp only [prod_insert (by simpa using hqr : q ∉ ({r} : Finset ℕ)), prod_singleton] at h k
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ q by omega)
    obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ r by omega)
    rw [ea,eb] at h k
    rw [show p+1+a-1 = p+a by omega, show p+1+b-1 = p+b by omega] at k
    have sum : 2*a + 2*b + 4*p + 3 = u := by nlinarith only [h,k]
    have strict : 2*p^2 + 3*p + 2 < u := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
    nlinarith only [congrArg (fun z : ℕ => p * z) sum, k, strict, Nat.zero_le (a*b)]
  · simpa only [ZMod.val_natCast, show (2 : ZMod 3).val = 2 by decide] using congrArg ZMod.val (two q hq)

end OddSupport

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p b pri pm b2 sf he
  have hp : 11 ≤ p := by omega
  have hp3 : (p : ZMod 3) ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime pri).mp ((ZMod.natCast_eq_zero_iff p 3).mp h) with h'|h' <;> omega
  have h2 : 2 ∈ (p^(2*b+2)+1).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, by positivity⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, show p%2 = 1 by omega, one_pow]
    decide
  let S := (p^(2*b+2)+1).primeFactors.erase 2
  have left : 2 * (∏ q ∈ S, q) = p^(2*b+1)*p + 1 := by
    rw [← pow_succ]
    exact (Finset.mul_prod_erase _ (fun t => t) h2).trans (Nat.prod_primeFactors_of_squarefree sf)
  have right : 2 * (∏ q ∈ S, (q-1)) + p^(2*b+1) = p^(2*b+1)*p + 2 := by
    rw [← Finset.mul_prod_erase _ (fun t => t-1) h2, show 2-1 = 1 by decide, one_mul] at he
    rw [Nat.mul_sub_one] at he
    have := Nat.le_mul_of_pos_right (p^(2*b+1)) pri.pos
    unfold S
    omega
  have pow3 : ((p^(2*b+1) : ℕ) : ZMod 3) = (p : ZMod 3) := by
    rw [Nat.cast_pow, pow_succ, pow_mul,
      (show ∀ x : ZMod 3, x ≠ 0 → x^2 = 1 by decide) p hp3, one_pow, one_mul]
  obtain ⟨r,c,h⟩ := OddSupport.support hp (Nat.pow_le_pow_right pri.pos (by omega : 3 ≤ 2*b+1))
    pow3 hp3 (fun _ hq => (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).pos) left right
  exact ⟨r,c,fun q pr hn hd => h q (Finset.mem_erase.mpr ⟨hn,
    Nat.mem_primeFactors.mpr ⟨pr,hd,by positivity⟩⟩)⟩
