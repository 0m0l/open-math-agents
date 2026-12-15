import OMAReductions.R_oeis_a000978_R1
import Mathlib

/-!
For the record conjecture, an odd composite exponent has a smaller odd prime factor whose
Wagstaff number divides its own. Also, if k < 2p - 1 and W k is composite, its least prime
factor is at most W p by the square-root bound. The remaining exclusions are therefore about
prime exponents k ≥ 2p - 1 before the next Wagstaff prime. This refines the record part of
the existing split while leaving the separate Vrba–Reix sufficiency hypothesis explicit.

Source: https://oeis.org/A000978
Credit: @francescog91
-/

namespace OMA.R_oeis_a000978_R1_H2_R2

open OMA.S_oeis_a000978

private theorem three_dvd_pow_add_one {k : ℕ} (hk : Odd k) : 3 ∣ 2 ^ k + 1 := by
  obtain ⟨j, rfl⟩ := hk
  have hx : (2 ^ 2 : ℕ) ≡ 1 [MOD 3] := by decide
  apply Nat.modEq_zero_iff_dvd.mp
  have hy : ((2 ^ 2) ^ j * 2 + 1 : ℕ) ≡ 3 [MOD 3] := by
    simpa only [one_pow, one_mul] using ((hx.pow j).mul_right 2).add_right 1
  simpa only [pow_add, pow_mul, pow_one] using hy.trans (show (3 : ℕ) ≡ 0 [MOD 3] by decide)

private theorem three_mul_W {k : ℕ} (hk : Odd k) : 3 * W k = 2 ^ k + 1 := by
  rw [W, Nat.mul_div_cancel' (three_dvd_pow_add_one hk)]

private theorem W_mono : Monotone W := by
  intro i j hij
  exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hij) _)

private theorem W_le_iff {i j : ℕ} (hi : Odd i) (hj : Odd j) : W i ≤ W j ↔ i ≤ j := by
  constructor
  · intro h
    have := Nat.mul_le_mul_left 3 h
    rw [three_mul_W hi, three_mul_W hj] at this
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).le_iff_le.mp (by omega)
  · exact fun h => W_mono h

private theorem W_dvd_of_odd_mul {d t : ℕ} (hd : Odd d) (ht : Odd t) :
    W d ∣ W (d * t) := by
  have h := ht.nat_add_dvd_pow_add_pow (x := 2 ^ d) (y := 1)
  rw [← three_mul_W hd, one_pow, ← pow_mul] at h
  exact Nat.dvd_div_of_mul_dvd h

private theorem W_nontrivial {k : ℕ} (hk : 3 ≤ k) : 2 ≤ W k :=
  (by decide : 2 ≤ W 3).trans (W_mono hk)

private theorem exponents_at_least_three {k : ℕ} (hk : IsWagstaffExp k) : 3 ≤ k := by
  by_contra! h
  interval_cases k <;> norm_num [IsWagstaffExp, W] at hk

private theorem composite_W_nearby {p k : ℕ} (hp : IsWagstaffExp p) (hk : Odd k)
    (hk₃ : 3 ≤ k) (hcomp : ¬ (W k).Prime) (hnear : k + 1 < 2 * p) :
    (W k).minFac ≤ W p := by
  have hpos : 0 < W k := by have := W_nontrivial hk₃; omega
  have h₀ : (W k).minFac ^ 2 ≤ W k := Nat.minFac_sq_le_self hpos hcomp
  have h₁ : 2 ^ (k + 2) ≤ (2 : ℕ) ^ (p + p) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add, pow_add] at h₁
  have h₂ : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have h₃ : 3 * W p = 2 ^ p + 1 := three_mul_W hp.1
  have h₄ : 3 * W k = 2 ^ k + 1 := three_mul_W hk
  have h₅ : (W k : ℕ) ≤ W p ^ 2 := by
    have hposp : (1 : ℕ) ≤ 2 ^ p := Nat.one_le_pow _ _ (by decide)
    nlinarith [congrArg (fun y : ℕ => y ^ 2) h₃]
  by_contra! h
  exact (not_le_of_gt (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))) (h₀.trans h₅)

private theorem minFac_exp_odd {k : ℕ} (hk : Odd k) : Odd k.minFac := by
  have hnot : ¬ 2 ∣ k := fun h => (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr h)
  have hnot' : ¬ 2 ∣ k.minFac := fun h => hnot (h.trans (Nat.minFac_dvd k))
  exact Nat.not_even_iff_odd.mp (fun h => hnot' h.two_dvd)

private theorem divisors_preserve_minFac {d k : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (ht : ∃ t, Odd t ∧ k = d * t) : (W k).minFac ≤ (W d).minFac := by
  obtain ⟨t, hodd_t, rfl⟩ := ht
  have hdvd := W_dvd_of_odd_mul hodd hodd_t
  have hp := Nat.minFac_prime (by have := W_nontrivial hd; omega : W d ≠ 1)
  exact Nat.minFac_le_of_dvd hp.two_le ((Nat.minFac_dvd _).trans hdvd)

private theorem wagstaff_records
    (hinf : (Set.ofPred IsWagstaffExp).Infinite)
    (hfar : ∀ p k, IsWagstaffExp p → p < k → k.Prime → ¬ (W k).Prime →
      (∀ j, p < j → j ≤ k → ¬ IsWagstaffExp j) →
      2 * p ≤ k + 1 → (W k).minFac ≤ W p) :
    a 1 = 3 ∧ ∀ n : ℕ, 0 < n →
      IsLeast {k : ℕ | 3 ≤ k ∧ Odd k ∧ (W (a n)).minFac < (W k).minFac} (a (n + 1)) := by
  constructor
  · have hmin := Nat.isLeast_nth_of_infinite hinf 0
    have h3 : IsWagstaffExp 3 := by norm_num [IsWagstaffExp, W]
    have h3in : 3 ∈ {x | IsWagstaffExp x ∧ ∀ k < 0, Nat.nth IsWagstaffExp k < x} :=
      ⟨h3, by omega⟩
    change Nat.nth IsWagstaffExp 0 = 3
    exact le_antisymm (hmin.2 h3in) (exponents_at_least_three (hmin.1).1)
  intro n hn
  let p := a n
  let q := a (n + 1)
  have hp : IsWagstaffExp p := Nat.nth_mem_of_infinite hinf _
  have hq : IsWagstaffExp q := Nat.nth_mem_of_infinite hinf _
  have hpq : p < q := by
    apply Nat.nth_strictMono hinf
    omega
  have hWp : (W p).minFac = W p := hp.2.minFac_eq
  have hq₃ := exponents_at_least_three hq
  have hq_min : (W p).minFac < (W q).minFac := by
    rw [hWp, hq.2.minFac_eq]
    exact lt_of_not_ge (fun h => (not_le_of_gt hpq) ((W_le_iff hq.1 hp.1).mp h))
  refine ⟨⟨hq₃, hq.1, hq_min⟩, ?_⟩
  intro k hk
  by_contra! hkq
  have no_wagstaff {j : ℕ} (hpj : p < j) (hjq : j < q) : ¬ IsWagstaffExp j := by
    intro hj
    have he := Nat.le_nth_of_lt_nth_succ (p := IsWagstaffExp) (k := n - 1)
      (by change j < Nat.nth IsWagstaffExp n at hjq; rwa [show n - 1 + 1 = n by omega]) hj
    exact (not_le_of_gt hpj) he
  have hnone : ∀ s < q, 3 ≤ s → Odd s → (W s).minFac ≤ W p := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hsq hs₃ hsodd
      by_cases hsp : s ≤ p
      · exact (Nat.minFac_le (by have := W_nontrivial hs₃; omega)).trans (W_mono hsp)
      have hps : p < s := Nat.lt_of_not_ge hsp
      have hcomp : ¬ (W s).Prime := fun hs => no_wagstaff hps hsq ⟨hsodd, hs⟩
      by_cases hnear : s + 1 < 2 * p
      · exact composite_W_nearby hp hsodd hs₃ hcomp hnear
      by_cases hsprime : s.Prime
      · exact hfar p s hp hps hsprime hcomp
          (fun j hjp hjs => no_wagstaff hjp (hjs.trans_lt hsq)) (by omega)
      have hsne : s ≠ 1 := by omega
      let d := s.minFac
      have hdp : d.Prime := Nat.minFac_prime hsne
      have hdo : Odd d := minFac_exp_odd hsodd
      have hd₃ : 3 ≤ d := by have := hdp.two_le; rw [Nat.odd_iff] at hdo; omega
      have hds : d < s := lt_of_le_of_ne (Nat.minFac_le (by omega))
        (fun h => hsprime (h ▸ hdp))
      obtain ⟨t, ht⟩ := Nat.minFac_dvd s
      have hto : Odd t := by
        rw [ht, Nat.odd_mul] at hsodd
        exact hsodd.2
      exact (divisors_preserve_minFac hd₃ hdo ⟨t, hto, ht⟩).trans
        (ih d hds (hds.trans hsq) hd₃ hdo)
  exact (not_le_of_gt (by rw [← hWp]; exact hk.2.2)) (hnone k hkq hk.1 hk.2.1)

/-- The outstanding sufficiency part of the Vrba–Reix test. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → S (W p) (p - 1) = S (W p) 0 → (W p).Prime

/-- Wagstaff primes occur at infinitely many exponents. -/
def H2 : Prop :=
  (Set.ofPred IsWagstaffExp).Infinite

/-- The remaining record obstruction uses only prime exponents far enough above the previous
Wagstaff prime. Smaller exponents and composite exponents are handled by the proof. -/
def H3 : Prop :=
  ∀ p k, IsWagstaffExp p → p < k → k.Prime → ¬ (W k).Prime →
    (∀ j, p < j → j ≤ k → ¬ IsWagstaffExp j) →
    2 * p ≤ k + 1 → (W k).minFac ≤ W p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000978_R1.H2 := by
  intro htest hinfinite hfar
  exact ⟨htest, wagstaff_records hinfinite hfar⟩

end OMA.R_oeis_a000978_R1_H2_R2
