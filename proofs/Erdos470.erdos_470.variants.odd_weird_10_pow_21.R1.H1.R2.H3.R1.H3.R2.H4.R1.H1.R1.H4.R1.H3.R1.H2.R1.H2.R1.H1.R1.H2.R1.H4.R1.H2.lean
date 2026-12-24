import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier (blob f3c7a9c08ff0442c633828ca778bfc6954c4ee4f);
-- adapted from our checked cutoff-433 sibling (R1.H1.R1.H3.R1.H2.R1.H1);
-- pure symbolic interval-coverage proof (zero enumeration, zero DFS):
-- Δ ≡ 6 (mod 12) with Δ < 1230 is closed unconditionally by D315 ∪ {409, p₁, p₂} (zero gaps),
-- continuous seed [1230, 4354] on D315 ∪ {409, p₁, p₂, 3*409, 3*p₁, 3*p₂} extends via a 34-divisor
-- chain to [1230, 2 * 409 * p₁ * p₂] inside (315 * 409 * p₁ * p₂).properDivisors, and five
-- multiplicative lifts (409^(e-1), p₁^(a₁-1), p₂^(a₂-1), p₃^a₃, p₄^a₄) reach 2 * n / 315 > Δ(n).

/-!
# Box Closure (`3^2, 5^1, 7^1, 409^(≥1)` and Four Primes `≥ 411`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2`:
no odd weird `n < 10^21` with prime-power factorization
`[(3, 2), (5, 1), (7, 1), (409, e), (p₁, a₁), (p₂, a₂), (p₃, a₃), (p₄, a₄)]`
and odd primes `411 ≤ p₁ < p₂ < p₃ < p₄` exists.

## Proof structure (pure symbolic coverage, zero DFS)
1. **Abundance bounds on tail primes & excess:**
   From `411 ≤ p₁ < p₂ < p₃ < p₄` prime, we obtain `419 ≤ p₁`, `421 ≤ p₂`, `431 ≤ p₃`, `433 ≤ p₄`.
   Multiplicative abundance `2 * n < σ(n)` forces strict ordered tail caps
   `p₁ < 560`, `p₂ < 633`, `p₃ < 850`, `p₄ < 32282`, and `218 * Δ(n) < n`.
2. **Congruence & low-excess closure (`Δ < 1230`):**
   Since `4 ∣ 624 ∣ σ(n)`, `3 ∣ 624 ∣ σ(n)`, `3 ∣ 315 ∣ n`, and `Odd n`, we have `Δ(n) ≡ 6 (mod 12)`.
   Thus `Δ(n) ≤ 306` is covered by `D315`, and `318 ≤ Δ(n) ≤ 1224` with `Δ(n) % 12 = 6` is covered
   unconditionally by `D315 ∪ {409, p₁, p₂}` (with `p₂ + D315` closing `726` and zero gaps across all `(p₁, p₂)`).
3. **Unconditional seed `[1230, 4354]` & 34-divisor chain:**
   `S₀ = D315 ∪ {409, p₁, p₂, 3*409, 3*p₁, 3*p₂}` covers `[1230, 4354]`.
   A 34-divisor chain `L1 ++ L2 ++ L3` covers `[1230, 2 * 409 * p₁ * p₂]` inside
   `(315 * 409 * p₁ * p₂).properDivisors`.
4. **Five multiplicative lifts (`409^(e-1)`, `p₁^(a₁-1)`, `p₂^(a₂-1)`, `p₃^a₃`, `p₄^a₄`):**
   `cover_mul_pair_633` (width `633`, `L = 1230`) lifts `409^(e-1)`, `p₁^(a₁-1)`, `p₂^(a₂-1)`, and
   `cover_mul_prime_pow_gen` directly with `B = m₃.properDivisors` and `B = m₄.properDivisors` (`L₀ = 1230`)
   lifts `p₃^a₃` and `p₄^a₄`, reaching `[1230, 2 * n / 315]` inside `n.properDivisors`.
   Since `218 * Δ(n) < n` gives `436 * Δ(n) < 2 * n = 315 * U_final ≤ 436 * U_final`,
   we get `Δ(n) ≤ U_final` and `n.Pseudoperfect`, contradicting `n.Weird`.
-/

namespace Erdos470Box411P409H2

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and abundance inequalities -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma ratio_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : b * (a - 1) + b = b * a := by
    have : b * (a - 1) + b * 1 = b * ((a - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel ha] using this
  have h2 : a * (b - 1) + a = a * b := by
    have : a * (b - 1) + a * 1 = a * ((b - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel (le_trans ha hab)] using this
  have h3 : b * a = a * b := Nat.mul_comm b a
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt (by omega) e
  have h2 : p * (b - 1) ≤ b * (p - 1) := ratio_le_of_le (by omega) hbp
  have h3 : (sigmaPE p e * (b - 1)) * (p - 1) < (p ^ e * b) * (p - 1) := by
    calc (sigmaPE p e * (b - 1)) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (b - 1) := by ring
      _ < (p * p ^ e) * (b - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * (p * (b - 1)) := by ring
      _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = (p ^ e * b) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ b ∈ L, a.Coprime b) → a.Coprime L.prod
  | [], _ => Nat.coprime_one_right a
  | b :: rest, h => by
    rw [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right (fun c hc => h c (List.mem_cons_of_mem _ hc)))

private lemma sum_divisors_pair_list :
    ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.1 < b.1) → (∀ x ∈ L, x.1.Prime) →
      ∑ d ∈ (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
        (L.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: rest, hpw, hp => by
    rw [List.pairwise_cons] at hpw
    have hp0 : p.Prime := hp (p, e) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hcop : (p ^ e).Coprime (rest.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, eq⟩, hq, rfl⟩
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp0 (hrest (q, eq) hq)).mpr (ne_of_lt (hpw.1 (q, eq) hq))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hp0,
      sum_divisors_pair_list rest hpw.2 hrest]

private lemma pseudoperfect_of_complement {n : ℕ} (hnpos : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    have h1 : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hnpos.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega



private lemma abundance_product_bound {e p1 a1 p2 a2 p3 a3 p4 a4 b1 b2 b3 b4 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4)
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) (h4 : b4 ≤ p4) :
    (624 * sigmaPE 409 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (315 * 408 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
    (315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (624 * 409 * b1 * b2 * b3 * b4) := by
  have he := sigmaPE_mul_sub_lt_of_le (b := 409) (by decide) le_rfl e
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le hb4 h4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt he ht1) ht2) ht3) ht4
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 624 * 315)
  calc (624 * sigmaPE 409 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (315 * 408 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
      = (624 * 315) * (((((sigmaPE 409 e * 408) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (624 * 315) * (((((409 ^ e * 409) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hsc
    _ = (315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (624 * 409 * b1 * b2 * b3 * b4) := by ring

private lemma tail_bounds_of_abundant {e p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_419 : 419 ≤ p1) (hp2_421 : 421 ≤ p2) (hp3_431 : 431 ≤ p3) (hp4_433 : 433 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 409 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 560 ∧ p2 < 633 ∧ p3 < 850 ∧ p4 < 32282 ∧
    218 * (624 * sigmaPE 409 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  set n := 315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 624 * sigmaPE 409 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 560) (b2 := 562) (b3 := 564) (b4 := 566) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
    have hconst : 624 * 409 * 560 * 562 * 564 * 566 ≤ 2 * (315 * 408 * 559 * 561 * 563 * 565) := by norm_num
    have hlt : sn * (315 * 408 * 559 * 561 * 563 * 565) < (2 * n) * (315 * 408 * 559 * 561 * 563 * 565) := by
      calc sn * (315 * 408 * 559 * 561 * 563 * 565)
          < n * (624 * 409 * 560 * 562 * 564 * 566) := hprod
        _ ≤ n * (2 * (315 * 408 * 559 * 561 * 563 * 565)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 408 * 559 * 561 * 563 * 565) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 419) (b2 := 633) (b3 := 635) (b4 := 637) (by decide) (by decide) (by decide) (by decide)
      hp1_419 (by omega) (by omega) (by omega)
    have hconst : 624 * 409 * 419 * 633 * 635 * 637 ≤ 2 * (315 * 408 * 418 * 632 * 634 * 636) := by norm_num
    have hlt : sn * (315 * 408 * 418 * 632 * 634 * 636) < (2 * n) * (315 * 408 * 418 * 632 * 634 * 636) := by
      calc sn * (315 * 408 * 418 * 632 * 634 * 636)
          < n * (624 * 409 * 419 * 633 * 635 * 637) := hprod
        _ ≤ n * (2 * (315 * 408 * 418 * 632 * 634 * 636)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 408 * 418 * 632 * 634 * 636) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 419) (b2 := 421) (b3 := 850) (b4 := 852) (by decide) (by decide) (by decide) (by decide)
      hp1_419 hp2_421 (by omega) (by omega)
    have hconst : 624 * 409 * 419 * 421 * 850 * 852 ≤ 2 * (315 * 408 * 418 * 420 * 849 * 851) := by norm_num
    have hlt : sn * (315 * 408 * 418 * 420 * 849 * 851) < (2 * n) * (315 * 408 * 418 * 420 * 849 * 851) := by
      calc sn * (315 * 408 * 418 * 420 * 849 * 851)
          < n * (624 * 409 * 419 * 421 * 850 * 852) := hprod
        _ ≤ n * (2 * (315 * 408 * 418 * 420 * 849 * 851)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 408 * 418 * 420 * 849 * 851) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 419) (b2 := 421) (b3 := 431) (b4 := 32282) (by decide) (by decide) (by decide) (by norm_num)
      hp1_419 hp2_421 hp3_431 (by omega)
    have hconst : 624 * 409 * 419 * 421 * 431 * 32282 ≤ 2 * (315 * 408 * 418 * 420 * 430 * 32281) := by norm_num
    have hlt : sn * (315 * 408 * 418 * 420 * 430 * 32281) < (2 * n) * (315 * 408 * 418 * 420 * 430 * 32281) := by
      calc sn * (315 * 408 * 418 * 420 * 430 * 32281)
          < n * (624 * 409 * 419 * 421 * 431 * 32282) := hprod
        _ ≤ n * (2 * (315 * 408 * 418 * 420 * 430 * 32281)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 408 * 418 * 420 * 430 * 32281) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 419) (b2 := 421) (b3 := 431) (b4 := 433) (by decide) (by decide) (by decide) (by decide)
      hp1_419 hp2_421 hp3_431 hp4_433
    have hconst : 218 * (624 * 409 * 419 * 421 * 431 * 433) ≤
        437 * (315 * 408 * 418 * 420 * 430 * 432) := by norm_num
    have hlt : (218 * sn) * (315 * 408 * 418 * 420 * 430 * 432) <
        (437 * n) * (315 * 408 * 418 * 420 * 430 * 432) := by
      calc (218 * sn) * (315 * 408 * 418 * 420 * 430 * 432)
          = 218 * (sn * (315 * 408 * 418 * 420 * 430 * 432)) := by ring
        _ < 218 * (n * (624 * 409 * 419 * 421 * 431 * 433)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (218 * (624 * 409 * 419 * 421 * 431 * 433)) := by ring
        _ ≤ n * (437 * (315 * 408 * 418 * 420 * 430 * 432)) := Nat.mul_le_mul_left n hconst
        _ = (437 * n) * (315 * 408 * 418 * 420 * 430 * 432) := by ring
    have h218 : 218 * sn < 437 * n := Nat.lt_of_mul_lt_mul_right hlt
    have hmul : 218 * (sn - 2 * n) + 218 * (2 * n) = 218 * sn := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hAb)]
    have h437 : 437 * n = n + 218 * (2 * n) := by ring
    exact Nat.lt_of_add_lt_add_right (by rw [hmul, ← h437]; exact h218)

/- ### Part 2: Subset-sum interval coverage and multiplicative lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: rest => if iv.1 ≤ x.1 then iv :: x :: rest else x :: insertIv iv rest

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | b :: rest =>
    if cur.1 ≤ b.1 && b.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 b.2) rest
    else
      cur :: coalesceGo b rest

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: rest => coalesceGo a rest

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: rest => stepIvs x (buildIvs rest)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t)
    (h : ValidIvs L ivs) : ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hiv
  | cons y rest ih =>
    intro x hx; simp only [insertIv] at hx; split at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hiv
      · exact h x hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact h x (List.mem_cons_self ..)
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (rest : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t) →
      ValidIvs L rest → ValidIvs L (coalesceGo cur rest)
  | [], cur, hcur, _ => by
    intro x hx; simp only [coalesceGo, List.mem_singleton] at hx; subst hx; exact hcur
  | b :: rest, cur, hcur, hrest => by
    simp only [coalesceGo]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      apply validIvs_coalesceGo rest (cur.1, max cur.2 b.2)
      · intro t ht1 ht2
        by_cases htb : t ≤ cur.2
        · exact hcur t ht1 htb
        · have ht_lo : b.1 ≤ t := by omega
          have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
          exact hrest b (List.mem_cons_self ..) t ht_lo ht_hi
      · exact fun z hz => hrest z (List.mem_cons_of_mem _ hz)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hcur
      · exact validIvs_coalesceGo rest b
          (hrest b (List.mem_cons_self ..))
          (fun z hz => hrest z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesce {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)), ValidIvs L ivs → ValidIvs L (coalesce ivs)
  | [], _ => fun _ hx => by simp [coalesce] at hx
  | a :: rest, h =>
    validIvs_coalesceGo rest a
      (h a (List.mem_cons_self ..)) (fun z hz => h z (List.mem_cons_of_mem _ hz))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro iv hiv t ht1 ht2
    rcases List.mem_singleton.mp hiv with rfl
    have ht0 : t = 0 := by omega
    subst ht0; exact ⟨[], List.Sublist.slnil, rfl⟩
  | x :: rest => by
    have ih := validIvs_buildIvs rest
    have hcons : ValidIvs (x :: rest) (buildIvs rest) := by
      intro iv hiv t ht1 ht2
      obtain ⟨sub, hsub, hsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨sub, List.Sublist.cons x hsub, hsum⟩
    have hfold : ∀ (src acc : List (ℕ × ℕ)),
        ValidIvs rest src → ValidIvs (x :: rest) acc →
        ValidIvs (x :: rest) (src.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro src
      induction src with
      | nil => intro acc _ hacc; exact hacc
      | cons iv src' ihs =>
        intro acc hsrc hacc
        apply ihs _ (fun z hz => hsrc z (List.mem_cons_of_mem _ hz))
        apply validIvs_insertIv _ hacc
        intro t ht1 ht2
        obtain ⟨sub, hsub, hsum⟩ := hsrc iv (List.mem_cons_self ..) (t - x) (by omega) (by omega)
        refine ⟨x :: sub, List.Sublist.cons_cons x hsub, ?_⟩
        simp only [List.sum_cons]; omega
    exact validIvs_coalesce _ (hfold (buildIvs rest) (buildIvs rest) ih hcons)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  rw [coversInterval, List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨sub, hsub, hsum⟩ := validIvs_buildIvs L iv hiv_mem t
    (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨sub.toFinset, fun x hx => by rw [List.mem_toFinset] at hx ⊢; exact hsub.subset hx, ?_⟩
  simpa [hsum] using List.sum_toFinset id (hnd.sublist hsub)

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  exact ⟨dvd_trans hd.1 hab, lt_of_lt_of_le hd.2 (Nat.le_of_dvd hb hab)⟩

private lemma cover_insert_step {D : Finset ℕ} {x lo hi : ℕ}
    (hx : x ∉ D) (hle : lo + x ≤ hi + 1)
    (hcov : ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∀ t, lo ≤ t → t ≤ hi + x → ∃ T ⊆ insert x D, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle' : t ≤ hi
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hle'
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x D), hs⟩
  · obtain ⟨T, hT, hs⟩ := hcov (t - x) (by omega) (by omega)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert (fun hxT => hx (hT hxT)), hs]; omega

private def ChainOk (lo : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | hi, x :: rest => lo + x ≤ hi + 1 ∧ ChainOk lo (hi + x) rest

private lemma cover_extend_list {lo : ℕ} :
    ∀ (L : List ℕ) (D : Finset ℕ) (hi : ℕ),
      L.Nodup → (∀ x ∈ L, x ∉ D) → ChainOk lo hi L →
      (∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ D, ∑ d ∈ T, d = t) →
      ∀ t, lo ≤ t → t ≤ hi + L.sum → ∃ T ⊆ D ∪ L.toFinset, ∑ d ∈ T, d = t
  | [], D, hi, _, _, _, hcov, t, ht1, ht2 => by
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at ht2 ⊢
    exact hcov t ht1 ht2
  | x :: rest, D, hi, hnd, hdisj, hch, hcov, t, ht1, ht2 => by
    rw [List.nodup_cons] at hnd
    have hxD : x ∉ D := hdisj x (List.mem_cons_self ..)
    have hstep := cover_insert_step hxD hch.1 hcov
    have hdisj' : ∀ y ∈ rest, y ∉ insert x D := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyD
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem _ hy) hyD
    have ht2' : t ≤ (hi + x) + rest.sum := by simp only [List.sum_cons] at ht2; omega
    obtain ⟨T, hT, hs⟩ := cover_extend_list rest (insert x D) (hi + x) hnd.2 hdisj' hch.2 hstep t ht1 ht2'
    refine ⟨T, Finset.Subset.trans hT ?_, hs⟩
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hz ⊢
    tauto

private lemma cover_mul_prime_pow_gen {m q L U L0 : ℕ} {B : Finset ℕ}
    (hm : 0 < m) (hq : 2 ≤ q)
    (hB_sub : ∀ b ∈ B, b ∣ m ∧ ¬ q ∣ b)
    (hB_cov : ∀ r, L0 ≤ r → r ≤ L0 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r)
    (hU_lo : L0 + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    intro t ht1 ht2; simp only [pow_zero, mul_one] at ht2 ⊢; exact hcov t ht1 ht2
  | succ j ih =>
    set m' := m * q ^ j
    set U' := U * q ^ j
    have hm'_pos : 0 < m' := Nat.mul_pos hm (pow_pos (by omega) j)
    have hmq_eq : m * q ^ (j + 1) = m' * q := by dsimp only [m']; rw [pow_succ]; ring
    have hUq_eq : U * q ^ (j + 1) = U' * q := by dsimp only [U']; rw [pow_succ]; ring
    have hU_le_U' : U ≤ U' := Nat.le_mul_of_pos_right U (pow_pos (by omega) j)
    rw [hmq_eq, hUq_eq]
    intro t ht1 ht2
    by_cases hle : t ≤ U'
    · obtain ⟨T, hT, hsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm'_pos (by omega)) ⟨q, rfl⟩), hsum⟩
    · have ht_gt : U' + 1 ≤ t := by omega
      have ht_ge_L0 : L0 + q * L ≤ t := le_trans hU_lo (le_trans (Nat.add_le_add_right hU_le_U' 1) ht_gt)
      set b := (t - L0) / q
      set r := t - q * b
      have hqb_le : q * b ≤ t - L0 := Nat.mul_div_le (t - L0) q
      have hr_lo : L0 ≤ r := by omega
      have hr_hi : r ≤ L0 + q - 1 := by
        have hmod := Nat.div_add_mod (t - L0) q
        have hmlt : (t - L0) % q < q := Nat.mod_lt _ (by omega)
        have : r = L0 + (t - L0) % q := by dsimp only [r, b]; omega
        omega
      have hb_lo : L ≤ b := by
        have h1 : q * L ≤ t - L0 := by omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by simpa [mul_comm] using h1)
      have hb_hi : b ≤ U' := by
        have h1 : t - L0 ≤ U' * q := by omega
        exact Nat.div_le_of_le_mul (by simpa [mul_comm] using h1)
      obtain ⟨T1, hT1B, hT1sum⟩ := hB_cov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m' * q).properDivisors := by
        intro x hx
        have hxb := hB_sub x (hT1B hx)
        have hxm' : x ∣ m' := dvd_trans hxb.1 ⟨q ^ j, rfl⟩
        have hx_le : x ≤ m' := Nat.le_of_dvd hm'_pos hxm'
        exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxm' ⟨q, rfl⟩, by nlinarith⟩
      have hT2'_sub : T2' ⊆ (m' * q).properDivisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hxm := Nat.mem_properDivisors.mp (hT2m hx)
        exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hxm.1 q, Nat.mul_lt_mul_of_pos_right hxm.2 (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
        exact (hB_sub _ (hT1B hx1)).2 ⟨y, mul_comm y q⟩
      have hT2'_sum : ∑ d ∈ T2', d = q * b := by
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega



/- ### Part 3: Base `315.divisors`, low-excess `[318, 1224]` (`≡ 6 mod 12`), seed `[1230, 4354]`, 34-divisor chain, and pair lift -/

private def divList315 : List ℕ :=
  [315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1]

private def D315 : Finset ℕ := divList315.toFinset

private lemma divList315_nodup : divList315.Nodup := by decide

private lemma mem_D315_dvd_le {d : ℕ} (hd : d ∈ D315) : d ∣ 315 ∧ d ≤ 315 := by
  have hall : divList315.all (fun x => decide (315 % x == 0) && decide (x ≤ 315)) = true := by decide
  have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma D315_cov_lo : ∀ t, 3 ≤ t → t ≤ 306 → ∃ T ⊆ D315, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval divList315_nodup (by decide : coversInterval divList315 3 306 = true)

private lemma D315_cov_hi : ∀ t, 318 ≤ t → t ≤ 621 → ∃ T ⊆ D315, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval divList315_nodup (by decide : coversInterval divList315 318 621 = true)

private lemma not_mem_D315_of_gt {x : ℕ} (hx : 315 < x) : x ∉ D315 :=
  fun h => by have := (mem_D315_dvd_le h).2; omega

private lemma cov_small_mid {p1 p2 : ℕ}
    (hp1_lo : 419 ≤ p1) (hp1_hi : p1 < 560)
    (hp2_lo : 421 ≤ p2) (hp2_hi : p2 < 633) (hp12 : p1 + 2 ≤ p2) :
    ∀ t, 318 ≤ t → t ≤ 1224 → t % 12 = 6 →
      ∃ T ⊆ insert p2 (insert p1 (insert 409 D315)), ∑ d ∈ T, d = t := by
  intro t ht1 ht2 htmod
  let S : Finset ℕ := insert p2 (insert p1 (insert 409 D315))
  have hD_sub : D315 ⊆ S := by
    intro z hz; simp only [S, Finset.mem_insert]; right; right; right; exact hz
  by_cases h1 : t ≤ 621
  · obtain ⟨T, hT, hs⟩ := D315_cov_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT hD_sub, hs⟩
  · by_cases h2 : t ≤ 715
    · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - 409) (by omega) (by omega)
      have h0_n : 409 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
      refine ⟨insert 409 T, ?_, by rw [Finset.sum_insert h0_n, hs]; omega⟩
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
      · simp
      · exact hD_sub (hT hzT)
    · by_cases h3 : t ≤ 726
      · have ht_eq : t = 726 := by omega
        obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - p2) (by omega) (by omega)
        have hp2_n : p2 ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
        refine ⟨insert p2 T, ?_, by rw [Finset.sum_insert hp2_n, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp
        · exact hD_sub (hT hzT)
      · by_cases h4 : t ≤ 1030
        · obtain ⟨T, hT, hs⟩ := D315_cov_hi (t - 409) (by omega) (by omega)
          have h0_n : 409 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
          refine ⟨insert 409 T, ?_, by rw [Finset.sum_insert h0_n, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp
          · exact hD_sub (hT hzT)
        · by_cases h5 : t ≤ 409 + p1 + 306
          · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - (409 + p1)) (by omega) (by omega)
            have h0_n : 409 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
            have hp1_n : p1 ∉ insert 409 T := fun h => by
              rcases Finset.mem_insert.mp h with hEq | hT2
              · omega
              · exact not_mem_D315_of_gt (by omega) (hT hT2)
            refine ⟨insert p1 (insert 409 T), ?_, by rw [Finset.sum_insert hp1_n, Finset.sum_insert h0_n, hs]; omega⟩
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
            · simp
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · simp
              · exact hD_sub (hT hz2)
          · by_cases h6 : t ≤ 409 + p2 + 306
            · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - (409 + p2)) (by omega) (by omega)
              have h0_n : 409 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
              have hp2_n : p2 ∉ insert 409 T := fun h => by
                rcases Finset.mem_insert.mp h with hEq | hT2
                · omega
                · exact not_mem_D315_of_gt (by omega) (hT hT2)
              refine ⟨insert p2 (insert 409 T), ?_, by rw [Finset.sum_insert hp2_n, Finset.sum_insert h0_n, hs]; omega⟩
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
              · simp
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · simp
                · exact hD_sub (hT hz2)
            · by_cases h7 : t ≤ p1 + p2 + 306
              · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - (p1 + p2)) (by omega) (by omega)
                have hp1_n : p1 ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
                have hp2_n : p2 ∉ insert p1 T := fun h => by
                  rcases Finset.mem_insert.mp h with hEq | hT2
                  · omega
                  · exact not_mem_D315_of_gt (by omega) (hT hT2)
                refine ⟨insert p2 (insert p1 T), ?_, by rw [Finset.sum_insert hp2_n, Finset.sum_insert hp1_n, hs]; omega⟩
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
                · simp
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · simp
                  · exact hD_sub (hT hz2)
              · obtain ⟨T, hT, hs⟩ := D315_cov_hi (t - (409 + p1)) (by omega) (by omega)
                have h0_n : 409 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
                have hp1_n : p1 ∉ insert 409 T := fun h => by
                  rcases Finset.mem_insert.mp h with hEq | hT2
                  · omega
                  · exact not_mem_D315_of_gt (by omega) (hT hT2)
                refine ⟨insert p1 (insert 409 T), ?_, by rw [Finset.sum_insert hp1_n, Finset.sum_insert h0_n, hs]; omega⟩
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
                · simp
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · simp
                  · exact hD_sub (hT hz2)

private lemma add1_D315 {S : Finset ℕ} {a t : ℕ}
    (hD : D315 ⊆ S) (haS : a ∈ S) (ha_gt : 315 < a)
    (hT_ex : ∃ T ⊆ D315, ∑ d ∈ T, d = t - a) (ha_le : a ≤ t) :
    ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  obtain ⟨T, hT, hs⟩ := hT_ex
  have ha_n : a ∉ T := fun h => not_mem_D315_of_gt ha_gt (hT h)
  refine ⟨insert a T, ?_, by rw [Finset.sum_insert ha_n, hs]; omega⟩
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
  · exact haS
  · exact hD (hT hzT)

private lemma add2_D315 {S : Finset ℕ} {a b t : ℕ}
    (hD : D315 ⊆ S) (haS : a ∈ S) (hbS : b ∈ S) (ha_gt : 315 < a) (hab : a < b)
    (hT_ex : ∃ T ⊆ D315, ∑ d ∈ T, d = t - (a + b)) (hab_le : a + b ≤ t) :
    ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  obtain ⟨T, hT, hs⟩ := hT_ex
  have ha_n : a ∉ T := fun h => not_mem_D315_of_gt ha_gt (hT h)
  have hb_n : b ∉ insert a T := fun h => by
    rcases Finset.mem_insert.mp h with hEq | hT2
    · omega
    · exact not_mem_D315_of_gt (by omega) (hT hT2)
  refine ⟨insert b (insert a T), ?_, by rw [Finset.sum_insert hb_n, Finset.sum_insert ha_n, hs]; omega⟩
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
  · exact hbS
  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
    · exact haS
    · exact hD (hT hz2)

private lemma add3_D315 {S : Finset ℕ} {a b c t : ℕ}
    (hD : D315 ⊆ S) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (ha_gt : 315 < a) (hab : a < b) (hbc : b < c)
    (hT_ex : ∃ T ⊆ D315, ∑ d ∈ T, d = t - (a + b + c)) (habc_le : a + b + c ≤ t) :
    ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  obtain ⟨T, hT, hs⟩ := hT_ex
  have ha_n : a ∉ T := fun h => not_mem_D315_of_gt ha_gt (hT h)
  have hb_n : b ∉ insert a T := fun h => by
    rcases Finset.mem_insert.mp h with hEq | hT2
    · omega
    · exact not_mem_D315_of_gt (by omega) (hT hT2)
  have hc_n : c ∉ insert b (insert a T) := fun h => by
    rcases Finset.mem_insert.mp h with hEq | h1
    · omega
    · rcases Finset.mem_insert.mp h1 with hEq2 | hT2
      · omega
      · exact not_mem_D315_of_gt (by omega) (hT hT2)
  refine ⟨insert c (insert b (insert a T)), ?_,
    by rw [Finset.sum_insert hc_n, Finset.sum_insert hb_n, Finset.sum_insert ha_n, hs]; omega⟩
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
  · exact hcS
  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
    · exact hbS
    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
      · exact haS
      · exact hD (hT hz3)

private lemma add4_D315 {S : Finset ℕ} {a b c d t : ℕ}
    (hD : D315 ⊆ S) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hdS : d ∈ S)
    (ha_gt : 315 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hT_ex : ∃ T ⊆ D315, ∑ x ∈ T, x = t - (a + b + c + d)) (hle : a + b + c + d ≤ t) :
    ∃ T ⊆ S, ∑ x ∈ T, x = t := by
  obtain ⟨T, hT, hs⟩ := hT_ex
  have ha_n : a ∉ T := fun h => not_mem_D315_of_gt ha_gt (hT h)
  have hb_n : b ∉ insert a T := fun h => by
    rcases Finset.mem_insert.mp h with hEq | hT2
    · omega
    · exact not_mem_D315_of_gt (by omega) (hT hT2)
  have hc_n : c ∉ insert b (insert a T) := fun h => by
    rcases Finset.mem_insert.mp h with hEq | h1
    · omega
    · rcases Finset.mem_insert.mp h1 with hEq2 | hT2
      · omega
      · exact not_mem_D315_of_gt (by omega) (hT hT2)
  have hd_n : d ∉ insert c (insert b (insert a T)) := fun h => by
    rcases Finset.mem_insert.mp h with hEq | h1
    · omega
    · rcases Finset.mem_insert.mp h1 with hEq2 | h2
      · omega
      · rcases Finset.mem_insert.mp h2 with hEq3 | hT2
        · omega
        · exact not_mem_D315_of_gt (by omega) (hT hT2)
  refine ⟨insert d (insert c (insert b (insert a T))), ?_,
    by rw [Finset.sum_insert hd_n, Finset.sum_insert hc_n, Finset.sum_insert hb_n, Finset.sum_insert ha_n, hs]; omega⟩
  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
  · exact hdS
  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
    · exact hcS
    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
      · exact hbS
      · rcases Finset.mem_insert.mp hz3 with rfl | hz4
        · exact haS
        · exact hD (hT hz4)

private lemma cov_seed_3097 {p1 p2 : ℕ}
    (hp1_lo : 419 ≤ p1) (hp1_hi : p1 < 560)
    (hp2_lo : 421 ≤ p2) (hp2_hi : p2 < 633) (hp12 : p1 + 2 ≤ p2) :
    ∀ t, 1230 ≤ t → t ≤ 3097 →
      ∃ T ⊆ insert (3 * p2) (insert (3 * 409) (insert p2 (insert p1 (insert 409 D315)))),
        ∑ d ∈ T, d = t := by
  let S : Finset ℕ := insert (3 * p2) (insert (3 * 409) (insert p2 (insert p1 (insert 409 D315))))
  have hD : D315 ⊆ S := by
    intro z hz; simp only [S, Finset.mem_insert]; right; right; right; right; right; exact hz
  have h409 : 409 ∈ S := by simp [S]
  have hp1S : p1 ∈ S := by simp [S]
  have hp2S : p2 ∈ S := by simp [S]
  have h3_409 : 3 * 409 ∈ S := by simp [S]
  have h3_p2 : 3 * p2 ∈ S := by simp [S]
  intro t ht1 ht2
  by_cases h1 : t ≤ 1533
  · exact add1_D315 hD h3_409 (by decide) (D315_cov_lo (t - 3 * 409) (by omega) (by omega)) (by omega)
  · by_cases h2 : t ≤ 1544
    · by_cases hp2_s : p2 ≤ 510
      · exact add1_D315 hD h3_p2 (by omega) (D315_cov_lo (t - 3 * p2) (by omega) (by omega)) (by omega)
      · exact add2_D315 hD hp1S hp2S (by omega) (by omega)
          (D315_cov_hi (t - (p1 + p2)) (by omega) (by omega)) (by omega)
    · by_cases h3 : t ≤ 1848
      · exact add1_D315 hD h3_409 (by decide) (D315_cov_hi (t - 3 * 409) (by omega) (by omega)) (by omega)
      · by_cases h4 : t ≤ 1942
        · exact add2_D315 hD h409 h3_409 (by decide) (by decide)
            (D315_cov_lo (t - (409 + 3 * 409)) (by omega) (by omega)) (by omega)
        · by_cases h5 : t ≤ 1953
          · by_cases hp2_s : p2 ≤ 510
            · exact add2_D315 hD h409 h3_p2 (by decide) (by omega)
                (D315_cov_lo (t - (409 + 3 * p2)) (by omega) (by omega)) (by omega)
            · exact add3_D315 hD h409 hp1S hp2S (by decide) (by omega) (by omega)
                (D315_cov_hi (t - (409 + p1 + p2)) (by omega) (by omega)) (by omega)
          · by_cases h6 : t ≤ 2257
            · exact add2_D315 hD h409 h3_409 (by decide) (by decide)
                (D315_cov_hi (t - (409 + 3 * 409)) (by omega) (by omega)) (by omega)
            · by_cases h7a : t ≤ 4 * 409 + p1 + 306
              · exact add3_D315 hD h409 hp1S h3_409 (by decide) (by omega) (by omega)
                  (D315_cov_lo (t - (409 + p1 + 3 * 409)) (by omega) (by omega)) (by omega)
              · by_cases h7b : t ≤ 4 * 409 + p2 + 306
                · exact add3_D315 hD h409 hp2S h3_409 (by decide) (by omega) (by omega)
                    (D315_cov_lo (t - (409 + p2 + 3 * 409)) (by omega) (by omega)) (by omega)
                · by_cases h8 : t ≤ 4 * 409 + p2 + 317
                  · by_cases hp2_s : p2 ≤ 510
                    · exact add3_D315 hD h409 hp2S h3_p2 (by decide) (by omega) (by omega)
                        (D315_cov_lo (t - (409 + p2 + 3 * p2)) (by omega) (by omega)) (by omega)
                    · by_cases hp2_m : p2 ≤ 608
                      · exact add2_D315 hD h409 h3_p2 (by decide) (by omega)
                          (D315_cov_hi (t - (409 + 3 * p2)) (by omega) (by omega)) (by omega)
                      · exact add3_D315 hD h409 hp1S h3_409 (by decide) (by omega) (by omega)
                          (D315_cov_hi (t - (409 + p1 + 3 * 409)) (by omega) (by omega)) (by omega)
                  · by_cases h9 : t ≤ 4 * 409 + p2 + 621
                    · exact add3_D315 hD h409 hp2S h3_409 (by decide) (by omega) (by omega)
                        (D315_cov_hi (t - (409 + p2 + 3 * 409)) (by omega) (by omega)) (by omega)
                    · by_cases h10 : t ≤ 4 * 409 + p1 + p2 + 306
                      · exact add4_D315 hD h409 hp1S hp2S h3_409 (by decide) (by omega) (by omega) (by omega)
                          (D315_cov_lo (t - (409 + p1 + p2 + 3 * 409)) (by omega) (by omega)) (by omega)
                      · by_cases h11 : t ≤ 4 * 409 + p1 + p2 + 317
                        · by_cases hp2_s : p2 ≤ 510
                          · exact add4_D315 hD h409 hp1S hp2S h3_p2 (by decide) (by omega) (by omega) (by omega)
                              (D315_cov_lo (t - (409 + p1 + p2 + 3 * p2)) (by omega) (by omega)) (by omega)
                          · by_cases hp2_m : p2 ≤ 608
                            · exact add3_D315 hD h409 hp1S h3_p2 (by decide) (by omega) (by omega)
                                (D315_cov_hi (t - (409 + p1 + 3 * p2)) (by omega) (by omega)) (by omega)
                            · exact add3_D315 hD h409 hp2S h3_p2 (by decide) (by omega) (by omega)
                                (D315_cov_lo (t - (409 + p2 + 3 * p2)) (by omega) (by omega)) (by omega)
                        · exact add4_D315 hD h409 hp1S hp2S h3_409 (by decide) (by omega) (by omega) (by omega)
                            (D315_cov_hi (t - (409 + p1 + p2 + 3 * 409)) (by omega) (by omega)) (by omega)

private lemma cov_seed_4354 {p1 p2 : ℕ}
    (hp1_lo : 419 ≤ p1) (hp1_hi : p1 < 560)
    (hp2_lo : 421 ≤ p2) (hp2_hi : p2 < 633) (hp12 : p1 + 2 ≤ p2) :
    ∀ t, 1230 ≤ t → t ≤ 4354 →
      ∃ T ⊆ insert (3 * p1) (insert (3 * p2) (insert (3 * 409) (insert p2 (insert p1 (insert 409 D315))))),
        ∑ d ∈ T, d = t := by
  let Sbase : Finset ℕ := insert (3 * p2) (insert (3 * 409) (insert p2 (insert p1 (insert 409 D315))))
  have hnot : 3 * p1 ∉ Sbase := by
    intro h; simp only [Sbase, Finset.mem_insert] at h
    rcases h with h1 | h2 | h3 | h4 | h5 | hd
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact not_mem_D315_of_gt (by omega) hd
  have hstep := cover_insert_step hnot (by omega) (cov_seed_3097 hp1_lo hp1_hi hp2_lo hp2_hi hp12)
  exact fun t ht1 ht2 => hstep t ht1 (by omega)

private lemma cover_mul_pair_633 {m a b q U : ℕ}
    (hm : 0 < m) (hq_lo : 2 ≤ q) (hq_hi : q ≤ 633)
    (ha_lo : 409 ≤ a) (ha_hi : a ≤ 559) (hb_lo : a + 2 ≤ b) (hb_hi : b ≤ 632)
    (h315 : 315 * a * b ∣ m)
    (hq_p : q.Prime) (hq_na : ¬ q ∣ a) (hq_nb : ¬ q ∣ b) (hq_ge : 409 ≤ q)
    (hU_lo : 3916 + 633 * 1230 ≤ U + 1)
    (hcov : ∀ t, 1230 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 1230 ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  have hq_n7 : ¬ q ∣ 7 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  by_cases hba : b - a ≤ 43
  · let B : Finset ℕ := insert (7 * b) (insert (7 * a) D315)
    have hD_sub : D315 ⊆ B := by
      intro z hz; simp only [B, Finset.mem_insert]; right; right; exact hz
    have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
      intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hd
      · refine ⟨dvd_trans ⟨45 * a, by ring⟩ h315, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h7 | hb
        · exact hq_n7 h7
        · exact hq_nb hb
      · refine ⟨dvd_trans ⟨45 * b, by ring⟩ h315, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h7 | ha
        · exact hq_n7 h7
        · exact hq_na ha
      · have hdl := mem_D315_dvd_le hd
        have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
        exact ⟨dvd_trans (dvd_trans hdl.1 ⟨a * b, by ring⟩) h315,
          fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
    have hB_cov : ∀ r, 7 * a + 3 ≤ r → r ≤ 7 * a + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r := by
      intro r hr1 hr2
      by_cases h1 : r ≤ 7 * a + 306
      · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - 7 * a) (by omega) (by omega)
        have h7a_n : 7 * a ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
        refine ⟨insert (7 * a) T, ?_, by rw [Finset.sum_insert h7a_n, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp [B]
        · exact hD_sub (hT hzT)
      · by_cases h2 : r ≤ 7 * a + 317
        · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - 7 * b) (by omega) (by omega)
          have h7b_n : 7 * b ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
          refine ⟨insert (7 * b) T, ?_, by rw [Finset.sum_insert h7b_n, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B]
          · exact hD_sub (hT hzT)
        · by_cases h3 : r ≤ 7 * a + 621
          · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - 7 * a) (by omega) (by omega)
            have h7a_n : 7 * a ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
            refine ⟨insert (7 * a) T, ?_, by rw [Finset.sum_insert h7a_n, hs]; omega⟩
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
            · simp [B]
            · exact hD_sub (hT hzT)
          · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - 7 * b) (by omega) (by omega)
            have h7b_n : 7 * b ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
            refine ⟨insert (7 * b) T, ?_, by rw [Finset.sum_insert h7b_n, hs]; omega⟩
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
            · simp [B]
            · exact hD_sub (hT hzT)
    exact cover_mul_prime_pow_gen (L0 := 7 * a + 3) hm hq_lo hB_sub hB_cov
      (le_trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right 1230 hq_hi)) hU_lo) hcov
  · let B : Finset ℕ := insert b (insert a D315)
    have hD_sub : D315 ⊆ B := by
      intro z hz; simp only [B, Finset.mem_insert]; right; right; exact hz
    have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
      intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hd
      · exact ⟨dvd_trans ⟨315 * a, by ring⟩ h315, hq_nb⟩
      · exact ⟨dvd_trans ⟨315 * b, by ring⟩ h315, hq_na⟩
      · have hdl := mem_D315_dvd_le hd
        have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
        exact ⟨dvd_trans (dvd_trans hdl.1 ⟨a * b, by ring⟩) h315,
          fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
    have hB_cov : ∀ r, a + 3 ≤ r → r ≤ a + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r := by
      intro r hr1 hr2
      by_cases h1 : r ≤ a + 306
      · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - a) (by omega) (by omega)
        have ha_n : a ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
        refine ⟨insert a T, ?_, by rw [Finset.sum_insert ha_n, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp [B]
        · exact hD_sub (hT hzT)
      · by_cases h2 : r ≤ a + 317
        · obtain ⟨T, hT, hs⟩ := D315_cov_lo (r - b) (by omega) (by omega)
          have hb_n : b ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
          refine ⟨insert b T, ?_, by rw [Finset.sum_insert hb_n, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B]
          · exact hD_sub (hT hzT)
        · by_cases h3 : r ≤ a + 621
          · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - a) (by omega) (by omega)
            have ha_n : a ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
            refine ⟨insert a T, ?_, by rw [Finset.sum_insert ha_n, hs]; omega⟩
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
            · simp [B]
            · exact hD_sub (hT hzT)
          · obtain ⟨T, hT, hs⟩ := D315_cov_hi (r - b) (by omega) (by omega)
            have hb_n : b ∉ T := fun h => not_mem_D315_of_gt (by omega) (hT h)
            refine ⟨insert b T, ?_, by rw [Finset.sum_insert hb_n, hs]; omega⟩
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
            · simp [B]
            · exact hD_sub (hT hzT)
    exact cover_mul_prime_pow_gen (L0 := a + 3) hm hq_lo hB_sub hB_cov
      (le_trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right 1230 hq_hi)) hU_lo) hcov

private def dRest2 : List ℕ :=
  [5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def dProp : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]

private def L1 (p2 : ℕ) : List ℕ :=
  dRest2.flatMap (fun d => [409 * d, p2 * d])

private def L2 (p2 : ℕ) : List ℕ :=
  dProp.map (fun d => 409 * p2 * d)

private lemma L1_sum (p2 : ℕ) : (L1 p2).sum = 620 * 409 + 620 * p2 := by
  simp only [L1, dRest2, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

private lemma L2_sum (p2 : ℕ) : (L2 p2).sum = 309 * (409 * p2) := by
  simp only [L2, dProp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma L1_nodup {p2 : ℕ} (hp2_p : p2.Prime) (hp2_421 : 421 ≤ p2) : (L1 p2).Nodup := by
  have hdisj_pair : ∀ d1 ∈ dRest2, ∀ d2 ∈ dRest2, 409 * d1 ≠ p2 * d2 := by
    intro d1 hd1 d2 _ heq
    have hd1_le : d1 ≤ 315 := by
      have hall : dRest2.all (fun x => decide (x ≤ 315)) = true := by decide
      simpa using List.all_eq_true.mp hall d1 hd1
    have hd1_pos : 0 < d1 := by
      have hall : dRest2.all (fun x => decide (0 < x)) = true := by decide
      simpa using List.all_eq_true.mp hall d1 hd1
    have hp2_dvd : p2 ∣ 409 * d1 := ⟨d2, heq⟩
    rcases hp2_p.dvd_mul.mp hp2_dvd with h409 | hd
    · have := Nat.le_of_dvd (by decide) h409; omega
    · have := Nat.le_of_dvd hd1_pos hd; omega
  have hdRest_nd : dRest2.Nodup := by decide
  have haux : ∀ L : List ℕ, L.Nodup → (∀ d ∈ L, d ∈ dRest2) →
      (L.flatMap (fun d => [409 * d, p2 * d])).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons d rest ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hd_mem : d ∈ dRest2 := hsub d (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, x ∈ dRest2 := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, ?_, ih hnd.2 hrest_sub⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hdisj_pair d hd_mem d hd_mem heq
        · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
          rcases hm3 with heq | heq
          · have : d = d' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 409) heq
            subst this; exact hnd.1 hd'
          · exact hdisj_pair d hd_mem d' (hrest_sub d' hd') heq
      · intro hm2
        rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
        rcases hm3 with heq | heq
        · exact (hdisj_pair d' (hrest_sub d' hd') d hd_mem heq.symm)
        · have : d = d' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2) heq
          subst this; exact hnd.1 hd'
  exact haux dRest2 hdRest_nd (fun _ h => h)

private lemma L2_nodup {p2 : ℕ} (hp2_pos : 0 < p2) : (L2 p2).Nodup := by
  have hnd : dProp.Nodup := by decide
  exact hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp2_pos) h)

private lemma L1_bounds {p2 : ℕ} (hp2_lo : 421 ≤ p2) :
    ∀ x ∈ L1 p2, 2045 ≤ x ∧ x ≤ 315 * p2 := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hdb : 5 ≤ d ∧ d ≤ 315 := by
    have hall : dRest2.all (fun y => decide (5 ≤ y) && decide (y ≤ 315)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma L1_dvd {p2 : ℕ} : ∀ x ∈ L1 p2, x ∣ 315 * 409 * p2 := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hd_dvd : d ∣ 315 := by
    have hall : dRest2.all (fun y => decide (315 % y == 0)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact dvd_trans (mul_dvd_mul_left 409 hd_dvd) ⟨p2, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left p2 hd_dvd) ⟨409, by ring⟩

private lemma L2_bounds {p2 : ℕ} : ∀ x ∈ L2 p2, 409 * p2 ≤ x ∧ x ≤ 105 * (409 * p2) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have hdb : 1 ≤ d ∧ d ≤ 105 := by
    have hall : dProp.all (fun y => decide (1 ≤ y) && decide (y ≤ 105)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  constructor <;> nlinarith

private lemma L1_chain {p2 : ℕ} (hp2_lo : 421 ≤ p2) (hp2_hi : p2 < 633) :
    ChainOk 1230 4354 (L1 p2) := by
  simp only [L1, dRest2, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, ChainOk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

private lemma L2_chain {p2 : ℕ} (hp2_lo : 421 ≤ p2) (hp2_hi : p2 < 633) :
    ChainOk 1230 (4354 + (L1 p2).sum) (L2 p2) := by
  rw [L1_sum]
  set P := 409 * p2
  have hP_bd : 2 * P + 1230 ≤ 4354 + 620 * 409 + 620 * p2 := by dsimp only [P]; nlinarith
  simp only [L2, dProp, List.map_cons, List.map_nil, ChainOk]
  change 1230 + P * 1 ≤ _ ∧ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, trivial⟩

private lemma L3_chain {p1 p2 : ℕ} (hp1_lo : 419 ≤ p1) (hp1_hi : p1 < 560)
    (hp2_lo : 421 ≤ p2) (hp2_hi : p2 < 633) :
    ChainOk 1230 (4354 + (L1 p2).sum + (L2 p2).sum)
      [105 * 409 * p1, 315 * 409 * p2, 409 * p1 * p2] := by
  rw [L1_sum, L2_sum]
  simp only [ChainOk]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, trivial⟩

private lemma m0_cover {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_lo : 419 ≤ p1) (hp1_hi : p1 < 560)
    (hp2_lo : 421 ≤ p2) (hp2_hi : p2 < 633) (hp12 : p1 + 2 ≤ p2) :
    ∀ t, 1230 ≤ t → t ≤ 2 * 409 * p1 * p2 →
      ∃ T ⊆ (315 * 409 * p1 * p2).properDivisors, ∑ d ∈ T, d = t := by
  set S0 : Finset ℕ := insert (3 * p1) (insert (3 * p2) (insert (3 * 409) (insert p2 (insert p1 (insert 409 D315)))))
  set L3 : List ℕ := [105 * 409 * p1, 315 * 409 * p2, 409 * p1 * p2]
  set m0 := 315 * 409 * p1 * p2
  have hp1_ndvd_base : ¬ p1 ∣ 315 * 409 * p2 := by
    intro h
    rcases hp1_p.dvd_mul.mp h with h1 | hp2d
    · rcases hp1_p.dvd_mul.mp h1 with h315 | h409
      · have := Nat.le_of_dvd (by decide) h315; omega
      · have := Nat.le_of_dvd (by decide) h409; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp1_p hp2_p).mp hp2d; omega
  have hS0_cov := cov_seed_4354 hp1_lo hp1_hi hp2_lo hp2_hi hp12
  have hL1_disj : ∀ x ∈ L1 p2, x ∉ S0 := by
    intro x hx hxS
    have hlo := (L1_bounds hp2_lo x hx).1
    simp only [S0, Finset.mem_insert] at hxS
    rcases hxS with h1 | h2 | h3 | h4 | h5 | h6 | hd
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have := (mem_D315_dvd_le hd).2; omega
  have hcov1 := cover_extend_list (L1 p2) S0 4354 (L1_nodup hp2_p hp2_lo) hL1_disj (L1_chain hp2_lo hp2_hi) hS0_cov
  have hL2_disj : ∀ x ∈ L2 p2, x ∉ S0 ∪ (L1 p2).toFinset := by
    intro x hx hxU
    have hlo := (L2_bounds x hx).1
    rcases Finset.mem_union.mp hxU with hxS | hxL1
    · simp only [S0, Finset.mem_insert] at hxS
      rcases hxS with h1 | h2 | h3 | h4 | h5 | h6 | hd
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · have := (mem_D315_dvd_le hd).2; omega
    · have hhi := (L1_bounds hp2_lo x (List.mem_toFinset.mp hxL1)).2
      omega
  have hcov2 := cover_extend_list (L2 p2) (S0 ∪ (L1 p2).toFinset) (4354 + (L1 p2).sum)
    (L2_nodup (by omega)) hL2_disj (L2_chain hp2_lo hp2_hi) hcov1
  have hL3_nd : L3.Nodup := by
    dsimp only [L3]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h1 | h2 <;> nlinarith
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; nlinarith
  have hd_dvd_base : ∀ z ∈ (S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset,
      z ∣ 315 * 409 * p2 ∨ z = p1 ∨ z = 3 * p1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hzL2
    · rcases Finset.mem_union.mp hz1 with hzS | hzL1
      · simp only [S0, Finset.mem_insert] at hzS
        rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | hd
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨105 * 409, by ring⟩
        · exact Or.inl ⟨105 * p2, by ring⟩
        · exact Or.inl ⟨315 * 409, by ring⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ⟨315 * p2, by ring⟩
        · exact Or.inl (dvd_trans (mem_D315_dvd_le hd).1 ⟨409 * p2, by ring⟩)
      · exact Or.inl (L1_dvd z (List.mem_toFinset.mp hzL1))
    · rcases List.mem_map.mp (List.mem_toFinset.mp hzL2) with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ 315 := by
        have hall : dProp.all (fun y => decide (315 % y == 0)) = true := by decide
        have h1 := List.all_eq_true.mp hall d hd
        simp only [decide_eq_true_eq, beq_iff_eq] at h1
        exact Nat.dvd_of_mod_eq_zero h1
      rcases hd_dvd with ⟨k, hk⟩
      exact Or.inl ⟨k, by rw [hk]; ring⟩
  have hL3_disj : ∀ x ∈ L3, x ∉ (S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset := by
    intro x hx hxU
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rcases hd_dvd_base _ hxU with hdvd | hEq | hEq3
      · exact hp1_ndvd_base (dvd_trans ⟨105 * 409, by ring⟩ hdvd)
      · nlinarith
      · nlinarith
    · rcases Finset.mem_union.mp hxU with hx1 | hxL2
      · rcases Finset.mem_union.mp hx1 with hxS | hxL1
        · simp only [S0, Finset.mem_insert] at hxS
          rcases hxS with h1 | h2 | h3 | h4 | h5 | h6 | hd
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · have := (mem_D315_dvd_le hd).2; omega
        · have hhi := (L1_bounds hp2_lo _ (List.mem_toFinset.mp hxL1)).2; omega
      · have hhi := (L2_bounds _ (List.mem_toFinset.mp hxL2)).2; omega
    · rcases hd_dvd_base _ hxU with hdvd | hEq | hEq3
      · exact hp1_ndvd_base (dvd_trans ⟨409 * p2, by ring⟩ hdvd)
      · nlinarith
      · nlinarith
  have hcov3 := cover_extend_list L3 ((S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset)
    (4354 + (L1 p2).sum + (L2 p2).sum)
    hL3_nd hL3_disj (L3_chain hp1_lo hp1_hi hp2_lo hp2_hi) hcov2
  have hsub_m0 : (((S0 ∪ (L1 p2).toFinset) ∪ (L2 p2).toFinset) ∪ L3.toFinset) ⊆ m0.properDivisors := by
    have hm0_gt : ∀ z : ℕ, z ∣ 315 * 409 * p2 → z ∈ m0.properDivisors := fun z hz => by
      have hz_le : z ≤ 315 * 409 * p2 := Nat.le_of_dvd (by positivity) hz
      have hz_lt : z < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hz ⟨p1, by dsimp only [m0]; ring⟩, hz_lt⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hzBase | hzL3
    · rcases hd_dvd_base z hzBase with hdvd | rfl | rfl
      · exact hm0_gt z hdvd
      · exact Nat.mem_properDivisors.mpr ⟨⟨315 * 409 * p2, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨105 * 409 * p2, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
    · simp only [L3, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzL3
      rcases hzL3 with rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨⟨3 * p2, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact hm0_gt (315 * 409 * p2) dvd_rfl
      · exact Nat.mem_properDivisors.mpr ⟨⟨315, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
  intro t ht1 ht2
  have htop : 2 * 409 * p1 * p2 ≤ 4354 + (L1 p2).sum + (L2 p2).sum + L3.sum := by
    rw [L2_sum]
    simp only [L3, List.sum_cons, List.sum_nil, add_zero]
    have h624 : 409 * p1 * p2 ≤ 624 * 409 * p2 := by
      have h1 : p1 ≤ 624 := by omega
      calc 409 * p1 * p2 = p1 * (409 * p2) := by ring
        _ ≤ 624 * (409 * p2) := Nat.mul_le_mul_right _ h1
        _ = 624 * 409 * p2 := by ring
    have h2e : 2 * 409 * p1 * p2 = 409 * p1 * p2 + 409 * p1 * p2 := by ring
    omega
  obtain ⟨T, hT, hs⟩ := hcov3 t ht1 (le_trans ht2 htop)
  exact ⟨T, Finset.Subset.trans hT hsub_m0, hs⟩

/- ### Part 4: Main theorem -/

private lemma prime_ge_419 {p : ℕ} (hp : p.Prime) (h : 411 ≤ p) : 419 ≤ p := by
  by_contra hlt
  have : p < 419 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_431 {p : ℕ} (hp : p.Prime) (h : 423 ≤ p) : 431 ≤ p := by
  by_contra hlt
  have : p < 431 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n _hn_lt hweird _
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e7⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h4 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 2 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 5 := hx2.2.1.symm
  have he5_eq : e5 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 7 := hx3.2.1.symm
  have he7_eq : e7 = 1 := (hx3.2.2.2 rfl).symm
  have hx4_eq : x4 = 409 := hx4.2.1.symm
  have he_lo : 1 ≤ e := hx4.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he7_eq; subst hx4_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_411, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩ := htail
  have hp1_419 : 419 ≤ p1 := prime_ge_419 hp1_p hp1_411
  have hp2_421 : 421 ≤ p2 := by omega
  have hp3_431 : 431 ≤ p3 := prime_ge_431 hp3_p (by omega)
  have hp4_433 : 433 ≤ p4 := by omega
  have hn_eq : n = 315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 409 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 2 = 13 := by decide
    have h5s : sigmaPE 5 1 = 6 := by decide
    have h7s : sigmaPE 7 1 = 8 := by decide
    rw [h3s, h5s, h7s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have : 0 < p1 ^ a1 := pow_pos hp1_p.pos a1
    have : 0 < p2 ^ a2 := pow_pos hp2_p.pos a2
    have : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
    have : 0 < p4 ^ a4 := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  obtain ⟨hp1_hi, hp2_hi, hp3_hi, hp4_hi, hDel_lt⟩ :=
    tail_bounds_of_abundant hp1_419 hp2_421 hp3_431 hp4_433 hp12 hp23 hp34
      (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  -- Congruence Δ ≡ 6 (mod 12)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨156 * sigmaPE 409 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨208 * sigmaPE 409 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨105 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 409))).mul (Odd.pow hp1_odd)).mul
      (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
  have hΔ_mod12 : Δ % 12 = 6 := by
    rcases h4_sig with ⟨s4, hs4⟩
    rcases h3_sig with ⟨s3, hs3⟩
    rcases h3_n with ⟨n3, hn3⟩
    rcases hn_odd with ⟨no, hno⟩
    dsimp only [Δ]; omega
  have hn_gt_1000 : 1000 < n := by
    have h1 : 315 * 409 ≤ n := by
      rw [hn_eq]
      have h409e : 409 ≤ 409 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 409) he_lo
      have hp1_p1 : 1 ≤ p1 ^ a1 := pow_pos hp1_p.pos a1
      have hp2_p1 : 1 ≤ p2 ^ a2 := pow_pos hp2_p.pos a2
      have hp3_p1 : 1 ≤ p3 ^ a3 := pow_pos hp3_p.pos a3
      have hp4_p1 : 1 ≤ p4 ^ a4 := pow_pos hp4_p.pos a4
      have h1234 : 1 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1_p1 hp2_p1) hp3_p1) hp4_p1
      calc 315 * 409 = (315 * 409) * 1 := by ring
        _ ≤ (315 * 409 ^ e) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 315 h409e) h1234
        _ = 315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    omega
  -- Case 1: Δ ≤ 306
  by_cases hsmall1 : Δ ≤ 306
  · have h3_le : 3 ≤ Δ := by omega
    obtain ⟨T, hT, hs⟩ := D315_cov_lo Δ h3_le hsmall1
    have hT_sub : T ⊆ n.properDivisors := by
      intro x hx
      have hdl := mem_D315_dvd_le (hT hx)
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_trans hdl.1 ⟨409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩, by omega⟩
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT_sub hs)
  -- Case 2: 318 ≤ Δ ≤ 1224 (Δ ≡ 6 mod 12 rules out [307, 317] and [1225, 1229])
  · by_cases hsmall2 : Δ ≤ 1224
    · have h318 : 318 ≤ Δ := by omega
      obtain ⟨T, hT, hs⟩ := cov_small_mid hp1_419 hp1_hi hp2_421 hp2_hi hp12 Δ h318 hsmall2 hΔ_mod12
      have hT_sub : T ⊆ n.properDivisors := by
        intro x hx
        have hxS := hT hx
        simp only [Finset.mem_insert] at hxS
        rcases hxS with hxEq | hxEq | hxEq | hd
        · rw [hxEq]
          have hp2d : p2 ∣ p2 ^ a2 := dvd_pow_self p2 (by omega)
          rcases hp2d with ⟨c, hc⟩
          exact Nat.mem_properDivisors.mpr
            ⟨⟨315 * 409 ^ e * p1 ^ a1 * c * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hc]; ring⟩, by omega⟩
        · rw [hxEq]
          have hp1d : p1 ∣ p1 ^ a1 := dvd_pow_self p1 (by omega)
          rcases hp1d with ⟨c, hc⟩
          exact Nat.mem_properDivisors.mpr
            ⟨⟨315 * 409 ^ e * c * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hc]; ring⟩, by omega⟩
        · rw [hxEq]
          have h409d : 409 ∣ 409 ^ e := dvd_pow_self 409 (by omega)
          rcases h409d with ⟨c, hc⟩
          exact Nat.mem_properDivisors.mpr
            ⟨⟨315 * c * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq, hc]; ring⟩, by omega⟩
        · have hdl := mem_D315_dvd_le hd
          exact Nat.mem_properDivisors.mpr
            ⟨dvd_trans hdl.1 ⟨409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩, by omega⟩
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT_sub hs)
    -- Case 3: 1230 ≤ Δ
    · have h1230 : 1230 ≤ Δ := by omega
      set m0 := 315 * 409 * p1 * p2
      set U0 := 2 * 409 * p1 * p2
      set k0 := e - 1
      set k1 := a1 - 1
      set k2 := a2 - 1
      set m1 := m0 * 409 ^ k0
      set m2 := m1 * p1 ^ k1
      set m3 := m2 * p2 ^ k2
      set m4 := m3 * p3 ^ a3
      have hm0_pos : 0 < m0 := by dsimp only [m0]; positivity
      have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (pow_pos (by decide) _)
      have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos hp1_p.pos _)
      have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp2_p.pos _)
      have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (pow_pos hp3_p.pos _)
      have hU0_ge : 144294382 ≤ U0 := by
        dsimp only [U0]
        exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left (2 * 409) hp1_419) hp2_421)
      have hp409_p : Nat.Prime 409 := by norm_num
      have hndvd_pr : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ¬ p ∣ q := fun hp hq hne hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
      have hcov0 := m0_cover hp1_p hp2_p hp1_419 hp1_hi hp2_421 hp2_hi hp12
      -- Precompute small omega facts before big Finset coverage terms
      have hp1_lo2 : 2 ≤ p1 := by omega
      have hp1_le633 : p1 ≤ 633 := by omega
      have hp1_le559 : p1 ≤ 559 := by omega
      have hp1_ge409 : 409 ≤ p1 := by omega
      have hp2_lo2 : 2 ≤ p2 := by omega
      have hp2_le633 : p2 ≤ 633 := by omega
      have hp2_le632 : p2 ≤ 632 := by omega
      have hp2_ge409 : 409 ≤ p2 := by omega
      have h409_p2_gap : 409 + 2 ≤ p2 := by omega
      have h409_p1_gap : 409 + 2 ≤ p1 := by omega
      have hp3_lo2 : 2 ≤ p3 := by omega
      have hp4_lo2 : 2 ≤ p4 := by omega
      have hp3_hi_le : 1230 + p3 - 1 ≤ 2080 := by omega
      have hp4_hi_le : 1230 + p4 - 1 ≤ 33520 := by omega
      have hp3_mul_le : 1230 + p3 * 1230 ≤ 1045500 :=
        le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 1230 (Nat.le_of_lt_succ hp3_hi)) 1230) (by norm_num)
      have hp4_mul_le : 1230 + p4 * 1230 ≤ 39706860 :=
        le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 1230 (Nat.le_of_lt_succ hp4_hi)) 1230) (by norm_num)
      have h409_np1 : ¬ 409 ∣ p1 := hndvd_pr hp409_p hp1_p (by omega)
      have h409_np2 : ¬ 409 ∣ p2 := hndvd_pr hp409_p hp2_p (by omega)
      have hp1_n409 : ¬ p1 ∣ 409 := hndvd_pr hp1_p hp409_p (by omega)
      have hp1_np2 : ¬ p1 ∣ p2 := hndvd_pr hp1_p hp2_p (by omega)
      have hp2_n409 : ¬ p2 ∣ 409 := hndvd_pr hp2_p hp409_p (by omega)
      have hp2_np1 : ¬ p2 ∣ p1 := hndvd_pr hp2_p hp1_p (by omega)
      have hp3_n315 : ¬ p3 ∣ 315 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
      have hp3_n409 : ¬ p3 ∣ 409 := hndvd_pr hp3_p hp409_p (by omega)
      have hp3_np1 : ¬ p3 ∣ p1 := hndvd_pr hp3_p hp1_p (by omega)
      have hp3_np2 : ¬ p3 ∣ p2 := hndvd_pr hp3_p hp2_p (by omega)
      have hp4_n315 : ¬ p4 ∣ 315 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
      have hp4_n409 : ¬ p4 ∣ 409 := hndvd_pr hp4_p hp409_p (by omega)
      have hp4_np1 : ¬ p4 ∣ p1 := hndvd_pr hp4_p hp1_p (by omega)
      have hp4_np2 : ¬ p4 ∣ p2 := hndvd_pr hp4_p hp2_p (by omega)
      have hp4_np3 : ¬ p4 ∣ p3 := hndvd_pr hp4_p hp3_p (by omega)
      -- Lift 1: 409^k0 using pair (p1, p2)
      have hU0_ok : 3916 + 633 * 1230 ≤ U0 + 1 := le_trans (by norm_num) (Nat.add_le_add_right hU0_ge 1)
      have hcov1 : ∀ t, 1230 ≤ t → t ≤ U0 * 409 ^ k0 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_pair_633 hm0_pos (by decide) (by decide) hp1_ge409 hp1_le559 hp12 hp2_le632
          ⟨409, by dsimp only [m0]; ring⟩ hp409_p h409_np1 h409_np2 le_rfl hU0_ok hcov0 k0
      have hU1_ge : U0 ≤ U0 * 409 ^ k0 := Nat.le_mul_of_pos_right U0 (pow_pos (by decide) _)
      -- Lift 2: p1^k1 using pair (409, p2)
      have hU1_ok : 3916 + 633 * 1230 ≤ U0 * 409 ^ k0 + 1 := le_trans hU0_ok (Nat.add_le_add_right hU1_ge 1)
      have hcov2 : ∀ t, 1230 ≤ t → t ≤ U0 * 409 ^ k0 * p1 ^ k1 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_pair_633 hm1_pos hp1_lo2 hp1_le633 le_rfl (by decide) h409_p2_gap hp2_le632
          ⟨p1 * 409 ^ k0, by dsimp only [m1, m0]; ring⟩ hp1_p hp1_n409 hp1_np2 hp1_ge409 hU1_ok hcov1 k1
      have hU2_ge : U0 ≤ U0 * 409 ^ k0 * p1 ^ k1 := le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos hp1_p.pos _))
      -- Lift 3: p2^k2 using pair (409, p1)
      have hU2_ok : 3916 + 633 * 1230 ≤ U0 * 409 ^ k0 * p1 ^ k1 + 1 := le_trans hU0_ok (Nat.add_le_add_right hU2_ge 1)
      have hcov3 : ∀ t, 1230 ≤ t → t ≤ U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 →
          ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_pair_633 hm2_pos hp2_lo2 hp2_le633 le_rfl (by decide) h409_p1_gap (le_trans hp1_le559 (by decide))
          ⟨p2 * 409 ^ k0 * p1 ^ k1, by dsimp only [m2, m1, m0]; ring⟩ hp2_p hp2_n409 hp2_np1 hp2_ge409 hU2_ok hcov2 k2
      have hU3_ge : U0 ≤ U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 :=
        le_trans hU2_ge (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos _))
      -- Lift 4: p3^a3 directly using B = m3.properDivisors (L0 = 1230)
      have hp3_nm3 : ¬ p3 ∣ m3 := by
        intro h
        have h' : p3 ∣ 315 * 409 * p1 * p2 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 := h
        rcases hp3_p.dvd_mul.mp h' with h1 | hk2
        · rcases hp3_p.dvd_mul.mp h1 with h2 | hk1
          · rcases hp3_p.dvd_mul.mp h2 with h3 | hk0
            · rcases hp3_p.dvd_mul.mp h3 with h4 | hp2d
              · rcases hp3_p.dvd_mul.mp h4 with h5 | hp1d
                · rcases hp3_p.dvd_mul.mp h5 with h315 | h409d
                  · exact hp3_n315 h315
                  · exact hp3_n409 h409d
                · exact hp3_np1 hp1d
              · exact hp3_np2 hp2d
            · exact hp3_n409 (hp3_p.dvd_of_dvd_pow hk0)
          · exact hp3_np1 (hp3_p.dvd_of_dvd_pow hk1)
        · exact hp3_np2 (hp3_p.dvd_of_dvd_pow hk2)
      have hB3_sub : ∀ b ∈ m3.properDivisors, b ∣ m3 ∧ ¬ p3 ∣ b := fun b hb =>
        ⟨(Nat.mem_properDivisors.mp hb).1, fun hpb => hp3_nm3 (dvd_trans hpb (Nat.mem_properDivisors.mp hb).1)⟩
      have hB3_cov : ∀ r, 1230 ≤ r → r ≤ 1230 + p3 - 1 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = r :=
        fun r hr1 hr2 => hcov3 r hr1 (le_trans (le_trans hr2 hp3_hi_le) (le_trans (le_trans (by norm_num) hU0_ge) hU3_ge))
      have hU3_ok : 1230 + p3 * 1230 ≤ U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 + 1 :=
        le_trans hp3_mul_le (le_trans (by norm_num) (Nat.add_le_add_right (le_trans hU0_ge hU3_ge) 1))
      have hcov4 : ∀ t, 1230 ≤ t → t ≤ U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 →
          ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_prime_pow_gen (B := m3.properDivisors) (L0 := 1230)
          hm3_pos hp3_lo2 hB3_sub hB3_cov hU3_ok hcov3 a3
      have hU4_ge : U0 ≤ U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 :=
        le_trans hU3_ge (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos _))
      -- Lift 5: p4^a4 directly using B = m4.properDivisors (L0 = 1230)
      have hp4_nm4 : ¬ p4 ∣ m4 := by
        intro h
        rcases hp4_p.dvd_mul.mp h with hm3d | ha3
        · have h' : p4 ∣ 315 * 409 * p1 * p2 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 := hm3d
          rcases hp4_p.dvd_mul.mp h' with h1 | hk2
          · rcases hp4_p.dvd_mul.mp h1 with h2 | hk1
            · rcases hp4_p.dvd_mul.mp h2 with h3 | hk0
              · rcases hp4_p.dvd_mul.mp h3 with h4 | hp2d
                · rcases hp4_p.dvd_mul.mp h4 with h5 | hp1d
                  · rcases hp4_p.dvd_mul.mp h5 with h315 | h409d
                    · exact hp4_n315 h315
                    · exact hp4_n409 h409d
                  · exact hp4_np1 hp1d
                · exact hp4_np2 hp2d
              · exact hp4_n409 (hp4_p.dvd_of_dvd_pow hk0)
            · exact hp4_np1 (hp4_p.dvd_of_dvd_pow hk1)
          · exact hp4_np2 (hp4_p.dvd_of_dvd_pow hk2)
        · exact hp4_np3 (hp4_p.dvd_of_dvd_pow ha3)
      have hB4_sub : ∀ b ∈ m4.properDivisors, b ∣ m4 ∧ ¬ p4 ∣ b := fun b hb =>
        ⟨(Nat.mem_properDivisors.mp hb).1, fun hpb => hp4_nm4 (dvd_trans hpb (Nat.mem_properDivisors.mp hb).1)⟩
      have hB4_cov : ∀ r, 1230 ≤ r → r ≤ 1230 + p4 - 1 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = r :=
        fun r hr1 hr2 => hcov4 r hr1 (le_trans (le_trans hr2 hp4_hi_le) (le_trans (le_trans (by norm_num) hU0_ge) hU4_ge))
      have hU4_ok : 1230 + p4 * 1230 ≤ U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 + 1 :=
        le_trans hp4_mul_le (le_trans (by norm_num) (Nat.add_le_add_right (le_trans hU0_ge hU4_ge) 1))
      have hcov5 : ∀ t, 1230 ≤ t → t ≤ U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4 →
          ∃ T ⊆ (m4 * p4 ^ a4).properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_prime_pow_gen (B := m4.properDivisors) (L0 := 1230)
          hm4_pos hp4_lo2 hB4_sub hB4_cov hU4_ok hcov4 a4
      have hm4_eq : m4 * p4 ^ a4 = n := by
        have he_eq : 409 * 409 ^ k0 = 409 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he_lo]
        have ha1_eq : p1 * p1 ^ k1 = p1 ^ a1 := by rw [← pow_succ', Nat.sub_add_cancel ha1_pos]
        have ha2_eq : p2 * p2 ^ k2 = p2 ^ a2 := by rw [← pow_succ', Nat.sub_add_cancel ha2_pos]
        rw [hn_eq]; dsimp only [m4, m3, m2, m1, m0]
        calc 315 * 409 * p1 * p2 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4
            = 315 * (409 * 409 ^ k0) * (p1 * p1 ^ k1) * (p2 * p2 ^ k2) * p3 ^ a3 * p4 ^ a4 := by ring
          _ = 315 * 409 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [he_eq, ha1_eq, ha2_eq]
      have hΔ_le_U : Δ ≤ U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4 := by
        have h2n_eq : 2 * n = 315 * (U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4) := by
          rw [← hm4_eq]; dsimp only [m4, m3, m2, m1, m0, U0]; ring
        have h436_lt : 436 * Δ < 2 * n := by
          calc 436 * Δ = 2 * (218 * Δ) := by ring
            _ < 2 * n := Nat.mul_lt_mul_of_pos_left hDel_lt (by decide)
        have h2n_le : 2 * n ≤ 436 * (U0 * 409 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4) := by
          rw [h2n_eq]; exact Nat.mul_le_mul_right _ (by decide : 315 ≤ 436)
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h436_lt h2n_le))
      obtain ⟨T, hT, hs⟩ := hcov5 Δ h1230 hΔ_le_U
      rw [hm4_eq] at hT
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

end Erdos470Box411P409H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 :=
  Erdos470Box411P409H2.h2_proof
