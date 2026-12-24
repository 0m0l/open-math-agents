import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace UnitaryOdd401

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem prime_40507 : Nat.Prime 40507 := L _ 2 [2, 3, 43, 157]
@[simp] theorem prime_304612639 : Nat.Prime 304612639 := L _ 7 [2, 3, 11, 37, 124739]
@[simp] theorem prime_18885983617 : Nat.Prime 18885983617 := L _ 15 [2, 2, 2, 2, 2, 2, 2, 3, 3, 401, 40883]

/-- An odd multiple of 401 in the binary exponent forces a repeated odd prime
in a set of five, regardless of the other prime powers of the number. -/
theorem repeated_prime {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 802 = 401) :
    ∃ p ∈ ({5,19,40507,304612639,18885983617} : Finset ℕ), p.Prime ∧ p^2 ∣ n := by
  classical
  by_contra! absent
  have hn := h.2.ne'
  let f (p : ℕ) := 1+p^n.factorization p
  have balance : ∏ p ∈ n.primeFactors, f p = 2*n := prod_eq_two_mul h
  have member {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  have carry {p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q.Prime) (hne : q ≠ 2)
      (hd : q ∣ f p) : q ∣ n := by
    have into := hd.trans (Finset.dvd_prod_of_mem f hp)
    rw [balance] at into
    exact (hq.dvd_mul.mp into).resolve_left
      (fun hq2 => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2))
  have simple {p : ℕ} (hp : p.Prime) (hd : p ∣ n)
      (hs : p ∈ ({5,19,40507,304612639,18885983617} : Finset ℕ)) : f p = 1+p := by
    have pos := hp.factorization_pos_of_dvd hn hd
    have lt : ¬ 2 ≤ n.factorization p := fun hle => absent p hs hp ((hp.pow_dvd_iff_le_factorization hn).mpr hle)
    simp [f, show n.factorization p = 1 by omega]
  have pq : Nat.Prime 18885983617 := prime_18885983617
  have pr : Nat.Prime 304612639 := prime_304612639
  have pt : Nat.Prime 40507 := prime_40507
  have p19 : Nat.Prime 19 := by decide
  have seed : 18885983617 ∣ f 2 := by
    dsimp [f]
    rw [Nat.factorization_def n Nat.prime_two, add_comm]
    let k := padicValNat 2 n / 802
    have hexp : padicValNat 2 n = 401*(2*k+1) := by dsimp [k]; omega
    rw [hexp,pow_mul]
    exact (show 18885983617 ∣ (2:ℕ)^401+1 by decide).trans
      (by simpa only [one_pow] using
        (Odd.nat_add_dvd_pow_add_pow ((2:ℕ)^401) 1 (n:=2*k+1) ⟨k,rfl⟩))
  have two : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]
    omega)
  have dq := carry (member Nat.prime_two two) pq (by decide) seed
  have dr := carry (member pq dq) pr (by decide) (by rw [simple pq dq (by decide)]; decide)
  have dt := carry (member pr dr) pt (by decide) (by rw [simple pr dr (by decide)]; decide)
  have d19 := carry (member pt dt) p19 (by decide) (by rw [simple pt dt (by decide)]; decide)
  have h₁ : 5 ∣ f 304612639 := by rw [simple pr dr (by decide)]; decide
  have h₂ : 5 ∣ f 19 := by rw [simple p19 d19 (by decide)]; decide
  have hpair : f 304612639 * f 19 ∣ ∏ p ∈ n.primeFactors, f p := by
    rw [← Finset.mul_prod_erase n.primeFactors f (member pr dr)]
    exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem f (mem_erase.mpr ⟨by decide, member p19 d19⟩))
  have h25 := ((Nat.mul_dvd_mul h₁ h₂).trans hpair)
  rw [balance] at h25
  have dvd25 : 25 ∣ n :=
    (show Nat.Coprime 25 2 by decide).dvd_of_dvd_mul_left h25
  exact absent 5 (by decide) (by decide) dvd25

end UnitaryOdd401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R2_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h unique _ _ _ _ _ _ hc
  intro _ _ _ _ _ _ _ _ _
  obtain ⟨p,hp,prime,square⟩ := UnitaryOdd401.repeated_prime h hc
  have odd_ne : p ≠ 2 := fun he =>
    (by decide : (2 : ℕ) ∉ ({5,19,40507,304612639,18885983617} : Finset ℕ)) (he ▸ hp)
  have eq := (unique p).mp ⟨prime,odd_ne,square⟩
  exact ((by decide : (3 : ℕ) ∉ ({5,19,40507,304612639,18885983617} : Finset ℕ)) (eq ▸ hp)).elim
