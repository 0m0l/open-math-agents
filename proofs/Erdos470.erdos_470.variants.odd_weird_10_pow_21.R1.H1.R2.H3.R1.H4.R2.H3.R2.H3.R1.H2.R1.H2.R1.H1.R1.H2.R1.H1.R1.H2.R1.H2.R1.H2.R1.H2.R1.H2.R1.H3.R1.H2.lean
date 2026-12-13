import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (main 1a7da267c683, blob bfdff3ea472e58ea5c7b2ef28ea475fd806178b4);
-- adapted from prior checked interval-lifting, residue-lifting, two-regime p3 lifting,
-- and unique-final-prime certificates (including our accepted cutoff-49 H2 proofs).

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2`

Closes the box `[(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (41, 1, false), (43, 1, false)]`
at cutoff `45` with `3` tail primes below `10 ^ 21`.

## Method and Attribution
- Follows the odd weird number search framework of W. Fang (arXiv:2207.12906) and the exact
  defining reduction (`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1`).
- Adapts the seed-`22425` (`3 * 5^2 * 13 * 23`) proper-divisor interval coverage, residue-table
  exponent lifting, two-regime analytic final-prime lifting (`Δ ≥ 51`), and finite kernel
  certificate for `Δ ∈ {2, 10}` from prior checked `odd_weird_10_pow_21` proofs, with a
  depth-11 binary odd-number tree (`checkOddPow2`) covering the 10 outlier `M7` tuples with
  `501 ≤ p2 < 4597`.

## Proof Structure
1. Pure-`ℕ` `sigmaPE` arithmetic and uniform prefix ratio `527137 / 266112`, proving `p1 < 311`
   and `10 * Δ < n` (with `47 ≤ p1`, `53 ≤ p2 < 733598`, `59 ≤ p3 < 10154101691`).
2. Proper-divisor interval coverage `[51, 19188]` on `22425 = 3 * 5^2 * 13 * 23`, residue-table
   lifting for `5, 13, 23`, coprime lifting across `41, 43, p1, p2`, and two-regime analytic
   final-prime lifting closing all `Δ ≥ 51`.
3. For `Δ < 51`: `4 ∣ σ(n)` and `Odd n` force `Δ ≡ 2 (mod 4)`. Explicit proper-divisor subsets
   of `22425` close `Δ ∈ {6, 14, 18, 22, 26, 30, 34, 38, 42, 46}`, and `{1, 3, 5, 41}` closes
   `Δ = 50`.
4. The remaining `Δ ∈ {2, 10}` cases are closed by a sound kernel certificate (`checkSliceE5`
   split into 4 lemmas) with `primesP1` (`[47, 311)`), `primesP2` (`[53, 501)`), and `checkOddPow2`
   (`501 ≤ p2 < 4597`, where size forces `a2 = 1`).
-/

namespace Erdos470Box45P13P41P43H2

private abbrev lim21 : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and uniform abundance bounds -/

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
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega


private lemma prefix_ratio_bound (e5 e13 e23 e41 e43 : ℕ) :
    266112 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43) <
      527137 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43) := by
  have h5  := sigmaPE_mul_sub_lt (p := 5)  (by decide) e5
  have h13 := sigmaPE_mul_sub_lt (p := 13) (by decide) e13
  have h23 := sigmaPE_mul_sub_lt (p := 23) (by decide) e23
  have h41 := sigmaPE_mul_sub_lt (p := 41) (by decide) e41
  have h43 := sigmaPE_mul_sub_lt (p := 43) (by decide) e43
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h5 h13) h23) h41) h43
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 266112 * 4)
  have hlt : 266112 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43) * (4 * 12 * 22 * 40 * 42) <
      527137 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43) * (4 * 12 * 22 * 40 * 42) := by
    calc 266112 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43) * (4 * 12 * 22 * 40 * 42)
        = (266112 * 4) * (((((sigmaPE 5 e5 * 4) * (sigmaPE 13 e13 * 12)) *
            (sigmaPE 23 e23 * 22)) * (sigmaPE 41 e41 * 40)) * (sigmaPE 43 e43 * 42)) := by ring
      _ < (266112 * 4) * (((((5 * 5 ^ e5) * (13 * 13 ^ e13)) *
            (23 * 23 ^ e23)) * (41 * 41 ^ e41)) * (43 * 43 ^ e43)) := hsc
      _ = 527137 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43) * (4 * 12 * 22 * 40 * 42) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma abundance_product_bound {e5 e13 e23 e41 e43 p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) :
    (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (266112 * (b1 - 1) * (b2 - 1) * (b3 - 1)) <
    (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (527137 * b1 * b2 * b3) := by
  have hp := prefix_ratio_bound e5 e13 e23 e41 e43
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hp ht1) ht2) ht3
  calc (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (266112 * (b1 - 1) * (b2 - 1) * (b3 - 1))
      = (((266112 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43)) *
          (sigmaPE p1 a1 * (b1 - 1))) * (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1)) := by ring
    _ < (((527137 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43)) *
          (p1 ^ a1 * b1)) * (p2 ^ a2 * b2)) * (p3 ^ a3 * b3) := hm
    _ = (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (527137 * b1 * b2 * b3) := by ring

private lemma tail_bounds_general {e5 e13 e23 e41 e43 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_47 : 47 ≤ p1) (hp2_53 : 53 ≤ p2) (hp3_59 : 59 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 311 ∧
    10 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 -
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) <
      3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
  set n := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set sn := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  refine ⟨?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e5 := e5) (e13 := e13) (e23 := e23) (e41 := e41) (e43 := e43)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 311) (b2 := 313) (b3 := 315)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    have hconst : 527137 * 311 * 313 * 315 ≤ 2 * (266112 * 310 * 312 * 314) := by decide
    have hlt : sn * (266112 * 310 * 312 * 314) < (2 * n) * (266112 * 310 * 312 * 314) := by
      calc sn * (266112 * 310 * 312 * 314)
          < n * (527137 * 311 * 313 * 315) := hprod
        _ ≤ n * (2 * (266112 * 310 * 312 * 314)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (266112 * 310 * 312 * 314) := by ring
    exact not_lt_of_gt hAb (Nat.lt_of_mul_lt_mul_right hlt)
  · have hprod := abundance_product_bound (e5 := e5) (e13 := e13) (e23 := e23) (e41 := e41) (e43 := e43)
      (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 47) (b2 := 53) (b3 := 59)
      (by decide) (by decide) (by decide) hp1_47 hp2_53 hp3_59
    have hconst : 10 * (527137 * 47 * 53 * 59) ≤ 21 * (266112 * 46 * 52 * 58) := by decide
    have hlt : (10 * sn) * (266112 * 46 * 52 * 58) < (21 * n) * (266112 * 46 * 52 * 58) := by
      calc (10 * sn) * (266112 * 46 * 52 * 58)
          = 10 * (sn * (266112 * 46 * 52 * 58)) := by ring
        _ < 10 * (n * (527137 * 47 * 53 * 59)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (10 * (527137 * 47 * 53 * 59)) := by ring
        _ ≤ n * (21 * (266112 * 46 * 52 * 58)) := Nat.mul_le_mul_left n hconst
        _ = (21 * n) * (266112 * 46 * 52 * 58) := by ring
    have h10 : 10 * sn < 21 * n := Nat.lt_of_mul_lt_mul_right hlt
    have hmul : 10 * (sn - 2 * n) + 10 * (2 * n) = 10 * sn := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hAb)]
    have h21 : 21 * n = n + 10 * (2 * n) := by ring
    exact Nat.lt_of_add_lt_add_right (by rw [hmul, ← h21]; exact h10)

/- ### Part 2: Proper-divisor interval coverage on `22425 = 3 * 5^2 * 13 * 23` and purely analytic lifting -/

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
    (hvalid : ValidIvs L ivs) :
    ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro a ha t ht1 ht2
    simp only [insertIv, List.mem_singleton] at ha
    subst ha; exact hiv t ht1 ht2
  | cons x rest ih =>
    intro a ha t ht1 ht2
    simp only [insertIv] at ha
    split at ha
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hiv t ht1 ht2
      · exact hvalid a ha' t ht1 ht2
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hvalid a (List.mem_cons_self ..) t ht1 ht2
      · exact ih (fun b hb => hvalid b (List.mem_cons_of_mem _ hb)) a ha' t ht1 ht2

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t) →
      ValidIvs L ivs →
      ValidIvs L (coalesceGo cur ivs)
  | [], cur, hcur, _ => by
    intro a ha t ht1 ht2
    simp only [coalesceGo, List.mem_singleton] at ha
    subst ha; exact hcur t ht1 ht2
  | b :: rest, cur, hcur, hvalid => by
    simp only [coalesceGo]
    split
    · next hov =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hov
      refine validIvs_coalesceGo rest (cur.1, max cur.2 b.2) ?_
        (fun c hc => hvalid c (List.mem_cons_of_mem _ hc))
      intro t ht1 ht2
      by_cases h1 : t ≤ cur.2
      · exact hcur t ht1 h1
      · exact hvalid b (List.mem_cons_self ..) t (by omega) (by have := max_def cur.2 b.2; omega)
    · intro a ha t ht1 ht2
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hcur t ht1 ht2
      · exact validIvs_coalesceGo rest b (hvalid b (List.mem_cons_self ..))
          (fun c hc => hvalid c (List.mem_cons_of_mem _ hc)) a ha' t ht1 ht2

private lemma validIvs_coalesce {L : List ℕ} {ivs : List (ℕ × ℕ)} (h : ValidIvs L ivs) :
    ValidIvs L (coalesce ivs) := by
  cases ivs with
  | nil => intro a ha; simp [coalesce] at ha
  | cons a rest =>
    exact validIvs_coalesceGo rest a (h a (List.mem_cons_self ..))
      (fun c hc => h c (List.mem_cons_of_mem _ hc))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro a ha t ht1 ht2
    simp only [buildIvs, List.mem_singleton] at ha
    subst ha; exact ⟨[], List.Sublist.slnil, by simp; omega⟩
  | x :: rest => by
    have ih := validIvs_buildIvs rest
    have hlift : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
        ValidIvs rest l → ValidIvs (x :: rest) acc →
        ValidIvs (x :: rest) (l.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons iv tl ihl =>
        intro acc hl hacc
        refine ihl _ (fun c hc => hl c (List.mem_cons_of_mem _ hc)) (validIvs_insertIv ?_ hacc)
        intro t ht1 ht2
        obtain ⟨sub, hsub, hsum⟩ := hl iv (List.mem_cons_self ..) (t - x) (by omega) (by omega)
        exact ⟨x :: sub, List.Sublist.cons_cons x hsub, by simp only [List.sum_cons]; omega⟩
    have hacc0 : ValidIvs (x :: rest) (buildIvs rest) := fun iv hiv t ht1 ht2 => by
      obtain ⟨sub, hsub, hsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨sub, List.Sublist.cons x hsub, hsum⟩
    exact validIvs_coalesce (hlift (buildIvs rest) (buildIvs rest) ih hacc0)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T : Finset ℕ, T ⊆ L.toFinset ∧ ∑ d ∈ T, d = t := by
  unfold coversInterval at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨sub, hsub, hsum⟩ := validIvs_buildIvs L iv hiv_mem t (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨sub.toFinset, fun x hx => List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)), ?_⟩
  rw [List.sum_toFinset _ (hnd.sublist hsub)]; simpa using hsum


private def div22425Prop : List ℕ :=
  [7475, 4485, 1725, 1495, 975, 897, 575, 345, 325, 299, 195, 115, 75, 69, 65, 39, 25, 23, 15, 13, 5, 3, 1]

private lemma div22425Prop_nd : div22425Prop.Nodup := by decide
private lemma div22425Prop_sub : ∀ d ∈ div22425Prop, d ∣ 22425 ∧ d < 22425 := by decide
private lemma div22425Prop_cov : coversInterval div22425Prop 51 19188 = true := by decide

private lemma cover_22425 :
    ∀ t, 51 ≤ t → t ≤ 19188 → ∃ T ⊆ (22425 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hT, hsum⟩ := finset_cover_of_coversInterval div22425Prop_nd div22425Prop_cov t ht1 ht2
  refine ⟨T, fun x hx => Nat.mem_properDivisors.mpr (div22425Prop_sub x (List.mem_toFinset.mp (hT hx))), hsum⟩

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hda, hda_lt⟩
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hda hab, lt_of_lt_of_le hda_lt (Nat.le_of_dvd hb hab)⟩

private lemma cover_mul_res {q B_base Rmax L m U : ℕ} (tbl : List (List ℕ))
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hlen : tbl.length = q)
    (hspec : ∀ (i : ℕ) (hi : i < tbl.length),
      let row := tbl[i]
      row.Nodup ∧ (∀ d ∈ row, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      row.sum ≤ Rmax ∧ row.sum % q = i)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm hq) ⟨q, rfl⟩), hsum⟩
  · have hidx : t % q < tbl.length := by rw [hlen]; exact Nat.mod_lt t hq
    set row := tbl[t % q]
    have hs := hspec (t % q) hidx
    set T1 := row.toFinset
    have hT1_sum : ∑ d ∈ T1, d = row.sum := by
      dsimp only [T1]; rw [List.sum_toFinset _ hs.1]; exact congrArg List.sum (List.map_id' _)
    set u := row.sum
    have hu_le : u ≤ Rmax := hs.2.2.1
    have hu_mod : u % q = t % q := hs.2.2.2
    have htu_dvd : q ∣ t - u := by
      have hmod0 : (t - u) % q = 0 := by
        have h1 : (t - u) + u = t := by omega
        have h2 : ((t - u) % q + t % q) % q = t % q := by
          calc ((t - u) % q + t % q) % q = ((t - u) % q + u % q) % q := by rw [hu_mod]
            _ = ((t - u) + u) % q := (Nat.add_mod _ _ _).symm
            _ = t % q := by rw [h1]
        have ha : (t - u) % q < q := Nat.mod_lt _ hq
        have hb : t % q < q := Nat.mod_lt _ hq
        by_cases hge : q ≤ (t - u) % q + t % q
        · have heq' : ((t - u) % q + t % q) % q = (t - u) % q + t % q - q := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [heq'] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    set b := (t - u) / q
    have hqb : q * b = t - u := Nat.mul_div_cancel' htu_dvd
    have hb_lo : L ≤ b := by
      have : q * L ≤ q * b := by have hmul : q * L = L * q := mul_comm q L; omega
      exact Nat.le_of_mul_le_mul_left this hq
    have hb_hi : b ≤ U := by
      have : q * b ≤ q * U := by rw [hqb, mul_comm]; exact le_trans (Nat.sub_le t u) ht2
      exact Nat.le_of_mul_le_mul_left this hq
    obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
    let T2' := T2.image (· * q)
    have hT1_sub : T1 ⊆ (m * q).properDivisors := by
      intro d hd
      have hspec_d := hs.2.1 d (List.mem_toFinset.mp hd)
      have hdm : d ∣ m := dvd_trans hspec_d.1 hB
      have hB_le_m : B_base ≤ m := Nat.le_of_dvd hm hB
      have hdm_lt : d < m * q := lt_of_lt_of_le (lt_of_lt_of_le hspec_d.2.1 hB_le_m)
        (Nat.le_mul_of_pos_right m hq)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm q, hdm_lt⟩
    have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt hq⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
      exact (hs.2.1 (d * q) (List.mem_toFinset.mp hy1)).2.2 ⟨d, mul_comm d q⟩
    have hT2'_sum : ∑ y ∈ T2', y = q * b := by
      dsimp only [T2']
      rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right hq h)]
      rw [← Finset.sum_mul, hT2sum, mul_comm]
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1_sum, hT2'_sum]; omega

private lemma cover_mul_res_pow {q B_base Rmax L m U : ℕ} (tbl : List (List ℕ))
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hlen : tbl.length = q)
    (hspec : ∀ (i : ℕ) (hi : i < tbl.length),
      let row := tbl[i]
      row.Nodup ∧ (∀ d ∈ row, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      row.sum ≤ Rmax ∧ row.sum % q = i)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ (k : ℕ) (t : ℕ), L ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t
  | 0, t, ht1, ht2 => by simpa using hcov t ht1 (by simpa using ht2)
  | k + 1, t, ht1, ht2 => by
    have ih := cover_mul_res_pow tbl hq hm hB hU hlen hspec hcov k
    have hqpow_pos : 0 < q ^ k := pow_pos hq k
    have hstep := cover_mul_res tbl hq (Nat.mul_pos hm hqpow_pos) (dvd_mul_of_dvd_left hB _)
      (le_trans hU (Nat.le_mul_of_pos_right U hqpow_pos)) hlen hspec ih t ht1
      (by rwa [pow_succ, ← mul_assoc] at ht2)
    rwa [mul_assoc, ← pow_succ] at hstep

private lemma cover_mul_prime_pow_succ {m q L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ (k : ℕ) (t : ℕ), L ≤ t → t ≤ U * q ^ (k + 1) →
      ∃ T ⊆ (m * q ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t
  | 0, t, ht1, ht2 => by
    have hmq_pos : 0 < m * q := Nat.mul_pos hm (by omega)
    have hsub_m : m.properDivisors ⊆ (m * q).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, rfl⟩
    by_cases hle : t ≤ U
    · obtain ⟨T, hTm, hTsum⟩ := hcov t ht1 hle
      exact ⟨T, by simpa [pow_one] using Finset.Subset.trans hTm hsub_m, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by have := Nat.div_add_mod (t - L) q; dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by have : q ≤ q * L := Nat.le_mul_of_pos_right q hL; omega
      have hb_lo : L ≤ b := by
        have h1 : q * L ≤ t - L := by omega
        have h2 : t - L = q * b + (t - L) % q := by omega
        have h3 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
        have h4 : q * L < q * (b + 1) := by
          calc q * L ≤ t - L := h1
            _ = q * b + (t - L) % q := h2
            _ < q * b + q := by omega
            _ = q * (b + 1) := by ring
        have := Nat.lt_of_mul_lt_mul_left h4; omega
      have hb_hi : b ≤ U := by
        have hlt : q * b ≤ q * U := by
          have ht2' : t ≤ U * q := by simpa [pow_one] using ht2
          calc q * b ≤ t := by omega
            _ ≤ U * q := ht2'
            _ = q * U := mul_comm U q
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ (Nat.mem_properDivisors.mp (hT1m hy1)).1)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', by simpa [pow_one] using Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega
  | k + 1, t, ht1, ht2 => by
    have ih := cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov k
    have hqpow_pos : 0 < q ^ (k + 1) := pow_pos (by omega) (k + 1)
    have hmq_pos : 0 < m * q ^ (k + 2) := Nat.mul_pos hm (pow_pos (by omega) (k + 2))
    have hsub_m : m.properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q ^ (k + 2), rfl⟩
    have hsub_prev : (m * q ^ (k + 1)).properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, by rw [pow_succ]; ring⟩
    by_cases hle : t ≤ U * q ^ (k + 1)
    · obtain ⟨T, hTm, hTsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hTm hsub_prev, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by have := Nat.div_add_mod (t - L) q; dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by have : q ≤ q * L := Nat.le_mul_of_pos_right q hL; omega
      have hb_lo : L ≤ b := by
        have hUq_ge : U ≤ U * q ^ (k + 1) := Nat.le_mul_of_pos_right U hqpow_pos
        have h1 : q * L ≤ t - L := by omega
        have h2 : t - L = q * b + (t - L) % q := by omega
        have h3 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
        have h4 : q * L < q * (b + 1) := by
          calc q * L ≤ t - L := h1
            _ = q * b + (t - L) % q := h2
            _ < q * b + q := by omega
            _ = q * (b + 1) := by ring
        have := Nat.lt_of_mul_lt_mul_left h4; omega
      have hb_hi : b ≤ U * q ^ (k + 1) := by
        have hlt : q * b ≤ q * (U * q ^ (k + 1)) := by
          calc q * b ≤ t := by omega
            _ ≤ U * q ^ (k + 2) := ht2
            _ = q * (U * q ^ (k + 1)) := by rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q ^ (k + 2)).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q ^ (k + 2)).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        have hmul_eq : m * q ^ (k + 1) * q = m * q ^ (k + 2) := by rw [pow_succ]; ring
        rw [← hmul_eq]
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ (Nat.mem_properDivisors.mp (hT1m hy1)).1)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

private lemma cover_mul_prime_pow {m q e L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (he : 1 ≤ e) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q ^ e → ∃ T ⊆ (m * q ^ e).properDivisors, ∑ d ∈ T, d = t := by
  have heq : e = (e - 1) + 1 := by omega
  rw [heq]
  exact cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov (e - 1)

private lemma prime_not_dvd_pow_list {q : ℕ} (hq : q.Prime) :
    ∀ {L : List (ℕ × ℕ)}, (∀ x ∈ L, x.1.Prime ∧ x.1 ≠ q) →
      ¬ q ∣ (L.map fun x => x.1 ^ x.2).prod
  | [], _ => by simp [hq.not_dvd_one]
  | (p, e) :: rest, h => by
    rw [List.map_cons, List.prod_cons]
    have h0 := h (p, e) (List.mem_cons_self ..)
    have h1 : ¬ q ∣ p ^ e := fun hd => h0.2 ((Nat.prime_dvd_prime_iff_eq hq h0.1).mp (hq.dvd_of_dvd_pow hd)).symm
    have h2 := prime_not_dvd_pow_list hq (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact fun hd => (hq.dvd_mul.mp hd).elim h1 h2

private def resTbl5 : List (List ℕ) := [
  [],
  [1],
  [1, 3, 13],
  [3],
  [1, 3]
]

private def resTbl13 : List (List ℕ) := [
  [],
  [1],
  [15],
  [3],
  [1, 3],
  [5],
  [1, 5],
  [5, 15],
  [3, 5],
  [1, 3, 5],
  [3, 5, 15],
  [1, 3, 5, 15],
  [25]
]

private def resTbl23 : List (List ℕ) := [
  [],
  [1],
  [25],
  [3],
  [1, 3],
  [5],
  [1, 5],
  [5, 25],
  [3, 5],
  [1, 3, 5],
  [5, 13, 15],
  [1, 5, 13, 15],
  [5, 13, 15, 25],
  [13],
  [1, 13],
  [15],
  [3, 13],
  [1, 3, 13],
  [5, 13],
  [1, 5, 13],
  [5, 15],
  [3, 5, 13],
  [1, 3, 5, 13]
]

private def checkResTbl (q B Rmax : ℕ) (tbl : List (List ℕ)) : Bool :=
  (tbl.length == q) &&
  (List.range q).all (fun i =>
    match tbl[i]? with
    | none => false
    | some row =>
      decide row.Nodup &&
      row.all (fun d => B % d == 0 && decide (d < B) && d % q != 0) &&
      decide (row.sum ≤ Rmax) &&
      (row.sum % q == i))

private lemma checkResTbl_sound {q B Rmax : ℕ} {tbl : List (List ℕ)}
    (h : checkResTbl q B Rmax tbl = true) :
    tbl.length = q ∧
    ∀ (i : ℕ) (hi : i < tbl.length),
      let row := tbl[i]
      row.Nodup ∧ (∀ d ∈ row, d ∣ B ∧ d < B ∧ ¬ q ∣ d) ∧
      row.sum ≤ Rmax ∧ row.sum % q = i := by
  unfold checkResTbl at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have h1 := h.2 i (by omega)
  have hget : tbl[i]? = some tbl[i] := List.getElem?_eq_getElem hi
  rw [hget] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true] at h1
  refine ⟨h1.1.1.1, fun d hd => ?_, h1.1.2, h1.2⟩
  have h2 := h1.1.1.2 d hd
  exact ⟨Nat.dvd_of_mod_eq_zero h2.1.1, h2.1.2, fun hdq => h2.2 (Nat.mod_eq_zero_of_dvd hdq)⟩


private lemma resTbl5_ok  : checkResTbl 5  22425 17  resTbl5  = true := by decide
private lemma resTbl13_ok : checkResTbl 13 22425 25 resTbl13 = true := by decide
private lemma resTbl23_ok : checkResTbl 23 22425 58 resTbl23 = true := by decide


private lemma del_le_U8 {n U8 Δ : ℕ} (hU : 22425 * U8 = 19188 * n) (hD : 10 * Δ < n) :
    Δ ≤ U8 := by omega

private lemma extend_cover_one_prime {M U p b0 b1 : ℕ}
    (hM : 0 < M) (hp2 : 2 ≤ p) (hnd : ¬ p ∣ M)
    (hcovM : ∀ t, 51 ≤ t → t ≤ U → ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = t)
    (hprev : ∀ t, 51 ≤ t → t ≤ U + b0 * p → ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t)
    (hb1 : ∃ Tb ⊆ M.properDivisors, ∑ d ∈ Tb, d = b1)
    (hle : b0 ≤ b1) (hgap : 51 + (b1 - b0) * p ≤ U + 1) :
    ∀ t, 51 ≤ t → t ≤ U + b1 * p → ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t := by
  have hp_pos : 0 < p := by omega
  intro t ht1 ht2
  by_cases hle0 : t ≤ U + b0 * p
  · exact hprev t ht1 hle0
  · have hmul_sub : b1 * p - b0 * p = (b1 - b0) * p := (Nat.sub_mul b1 b0 p).symm
    have hmul_le : b0 * p ≤ b1 * p := Nat.mul_le_mul_right p hle
    have ha_lo : 51 ≤ t - b1 * p := by omega
    have ha_hi : t - b1 * p ≤ U := by omega
    obtain ⟨Ta, hTa, hTa_sum⟩ := hcovM (t - b1 * p) ha_lo ha_hi
    obtain ⟨Tb, hTb, hTb_sum⟩ := hb1
    let Tb' := Tb.image (· * p)
    have hTa_sub : Ta ⊆ (M * p).properDivisors :=
      Finset.Subset.trans hTa (properDivisors_subset_of_dvd (Nat.mul_pos hM hp_pos) ⟨p, rfl⟩)
    have hTb'_sub : Tb' ⊆ (M * p).properDivisors := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      rcases Nat.mem_properDivisors.mp (hTb hd) with ⟨hdm, hdm_lt⟩
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdm p, Nat.mul_lt_mul_of_pos_right hdm_lt hp_pos⟩
    have hdisj : Disjoint Ta Tb' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
      have hdm := (Nat.mem_properDivisors.mp (hTa hy1)).1
      exact hnd (dvd_trans ⟨d, mul_comm d p⟩ hdm)
    have hTb'_sum : ∑ y ∈ Tb', y = b1 * p := by
      dsimp only [Tb']
      rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right hp_pos h)]
      rw [← Finset.sum_mul, hTb_sum]
    refine ⟨Ta ∪ Tb', Finset.union_subset hTa_sub hTb'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hTa_sum, hTb'_sum]
    omega

private lemma rep_22425 {M : ℕ} (hM : 0 < M) (h224 : 22425 ∣ M)
    (L : List ℕ) (hnd : L.Nodup) (hsub : ∀ d ∈ L, d ∣ 22425 ∧ d < 22425) :
    ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = L.sum := by
  refine ⟨L.toFinset, ?_, ?_⟩
  · refine Finset.Subset.trans ?_ (properDivisors_subset_of_dvd hM h224)
    intro x hx
    exact Nat.mem_properDivisors.mpr (hsub x (List.mem_toFinset.mp hx))
  · rw [List.sum_toFinset _ hnd]; exact congrArg List.sum (List.map_id' _)

private lemma rep_small_22425 {M : ℕ} (hM : 0 < M) (h224 : 22425 ∣ M) :
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 1) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 3) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 4) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 5) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 6) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 8) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 9) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 13) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 17) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 21) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 25) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 29) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 33) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 37) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 41) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 45) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 49) ∧
    (∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = 51) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rep_22425 hM h224 [1] (by decide) (by decide)
  · exact rep_22425 hM h224 [3] (by decide) (by decide)
  · exact rep_22425 hM h224 [1, 3] (by decide) (by decide)
  · exact rep_22425 hM h224 [5] (by decide) (by decide)
  · exact rep_22425 hM h224 [1, 5] (by decide) (by decide)
  · exact rep_22425 hM h224 [3, 5] (by decide) (by decide)
  · exact rep_22425 hM h224 [1, 3, 5] (by decide) (by decide)
  · exact rep_22425 hM h224 [13] (by decide) (by decide)
  · exact rep_22425 hM h224 [1, 3, 13] (by decide) (by decide)
  · exact rep_22425 hM h224 [3, 5, 13] (by decide) (by decide)
  · exact rep_22425 hM h224 [25] (by decide) (by decide)
  · exact rep_22425 hM h224 [1, 3, 25] (by decide) (by decide)
  · exact rep_22425 hM h224 [3, 5, 25] (by decide) (by decide)
  · exact rep_22425 hM h224 [1, 13, 23] (by decide) (by decide)
  · exact rep_22425 hM h224 [5, 13, 23] (by decide) (by decide)
  · exact rep_22425 hM h224 [1, 3, 5, 13, 23] (by decide) (by decide)
  · exact rep_22425 hM h224 [1, 23, 25] (by decide) (by decide)
  · exact rep_22425 hM h224 [3, 23, 25] (by decide) (by decide)

private lemma extend_cover_step4 {M U p : ℕ} (hM : 0 < M) (hp2 : 2 ≤ p) (hnd : ¬ p ∣ M)
    (hcovM : ∀ t, 51 ≤ t → t ≤ U → ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = t)
    (hgap : 51 + 4 * p ≤ U + 1) :
    ∀ k : ℕ, 51 + 4 * k ≤ U →
      (∀ t, 51 ≤ t → t ≤ U + 51 * p → ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t) →
      ∀ t, 51 ≤ t → t ≤ U + (51 + 4 * k) * p → ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t
  | 0, _, hbase => by simpa using hbase
  | k + 1, hkU, hbase => by
    have ih := extend_cover_step4 hM hp2 hnd hcovM hgap k (by omega) hbase
    have hrep : ∃ Tb ⊆ M.properDivisors, ∑ d ∈ Tb, d = 51 + 4 * (k + 1) :=
      hcovM (51 + 4 * (k + 1)) (by omega) hkU
    exact extend_cover_one_prime hM hp2 hnd hcovM ih hrep (by omega)
      (by rw [show 51 + 4 * (k + 1) - (51 + 4 * k) = 4 by omega]; exact hgap)


private lemma reg2_bounds {M U p : ℕ} (hU_ge : 84266654004 ≤ U) (hU_eq : 22425 * U = 19188 * M)
    (hbig_p : ¬ (51 + p * 51 ≤ U + 1)) : 98482370025 ≤ M ∧ 1652287333 ≤ p := by omega

private lemma reg2_top119 {M U p Δ : ℕ} (_hU_ge : 84266654004 ≤ U) (hU_eq : 22425 * U = 19188 * M)
    (hbig_p : ¬ (51 + p * 51 ≤ U + 1)) (hDel : Δ < 2 * M) : Δ ≤ U + (51 + 4 * 17) * p := by omega

private lemma case_large_delta_regime2 {M U S p a n Δ : ℕ}
    (hM : 0 < M) (hU_ge : 84266654004 ≤ U) (hU_eq : 22425 * U = 19188 * M)
    (h224 : 22425 ∣ M) (hp59 : 59 ≤ p) (hp_hi : p < 10154101691) (hp_p : p.Prime) (hnd : ¬ p ∣ M)
    (ha : 1 ≤ a) (hMn : M * p ^ a = n) (hn_lt : n < lim21)
    (hS_lt : S < 2 * M)
    (hlin_a1 : a = 1 → S * (p + 1) = 2 * (M * p) + Δ)
    (hDel_ge : 51 ≤ Δ) (hbig_p : ¬ (51 + p * 51 ≤ U + 1))
    (hcovM : ∀ t, 51 ≤ t → t ≤ U → ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = t) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
  obtain ⟨hM_ge, hp_big⟩ := reg2_bounds hU_ge hU_eq hbig_p
  have ha_eq1 : a = 1 := by
    by_contra hne
    have ha_ge2 : 2 ≤ a := by omega
    have hpsq : 1652287333 ^ 2 ≤ p ^ a :=
      le_trans (Nat.pow_le_pow_left hp_big 2) (Nat.pow_le_pow_right hp_p.pos ha_ge2)
    have hbig : lim21 ≤ n := by
      rw [← hMn]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul hM_ge hpsq)
    exact not_lt_of_ge hbig hn_lt
  have hlin : S * (p + 1) = 2 * (M * p) + Δ := hlin_a1 ha_eq1
  have hD_eq : (2 * M - S) * p + Δ = S := by
    have h1 : S * (p + 1) = S * p + S := by ring
    have h2 : (2 * M - S) * p + S * p = 2 * M * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hS_lt)]
    have h3 : 2 * (M * p) = 2 * M * p := by ring
    exact Nat.add_left_cancel (n := S * p) (by
      calc S * p + ((2 * M - S) * p + Δ) = ((2 * M - S) * p + S * p) + Δ := by ring
        _ = 2 * (M * p) + Δ := by rw [h2, h3]
        _ = S * p + S := by rw [← hlin, h1])
  have hDel_lt_2M : Δ < 2 * M := lt_of_le_of_lt (le_trans (Nat.le_add_left Δ _) (le_of_eq hD_eq)) hS_lt
  have hbase0 : ∀ t, 51 ≤ t → t ≤ U + 0 * p → ∃ T ⊆ (M * p).properDivisors, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    obtain ⟨T, hT, hs⟩ := hcovM t ht1 (by simpa using ht2)
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hM hp_p.pos) ⟨p, rfl⟩), hs⟩
  obtain ⟨r1, r3, r4, r5, r6, r8, r9, r13, r17, r21, r25, r29, r33, r37, r41, r45, r49, r51⟩ := rep_small_22425 hM h224
  have hp_ge2 : 2 ≤ p := le_trans (by decide) hp59
  have hgap4 : 51 + 4 * p ≤ U + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (le_of_lt hp_hi)) 51)
      (le_trans (by decide) (Nat.le_succ_of_le hU_ge))
  have hgap2 : 51 + 2 * p ≤ U + 1 := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right p (by decide : 2 ≤ 4)) 51) hgap4
  have hgap1 : 51 + 1 * p ≤ U + 1 := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right p (by decide : 1 ≤ 4)) 51) hgap4
  have hc1  := extend_cover_one_prime hM hp_ge2 hnd hcovM hbase0 r1  (by decide) (by simpa using hgap1)
  have hc3  := extend_cover_one_prime hM hp_ge2 hnd hcovM hc1    r3  (by decide) (by simpa using hgap2)
  have hc4  := extend_cover_one_prime hM hp_ge2 hnd hcovM hc3    r4  (by decide) (by simpa using hgap1)
  have hc5  := extend_cover_one_prime hM hp_ge2 hnd hcovM hc4    r5  (by decide) (by simpa using hgap1)
  have hc6  := extend_cover_one_prime hM hp_ge2 hnd hcovM hc5    r6  (by decide) (by simpa using hgap1)
  have hc8  := extend_cover_one_prime hM hp_ge2 hnd hcovM hc6    r8  (by decide) (by simpa using hgap2)
  have hc9  := extend_cover_one_prime hM hp_ge2 hnd hcovM hc8    r9  (by decide) (by simpa using hgap1)
  have hc13 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc9    r13 (by decide) (by simpa using hgap4)
  have hc17 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc13   r17 (by decide) (by simpa using hgap4)
  have hc21 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc17   r21 (by decide) (by simpa using hgap4)
  have hc25 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc21   r25 (by decide) (by simpa using hgap4)
  have hc29 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc25   r29 (by decide) (by simpa using hgap4)
  have hc33 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc29   r33 (by decide) (by simpa using hgap4)
  have hc37 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc33   r37 (by decide) (by simpa using hgap4)
  have hc41 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc37   r41 (by decide) (by simpa using hgap4)
  have hc45 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc41   r45 (by decide) (by simpa using hgap4)
  have hc49 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc45   r49 (by decide) (by simpa using hgap4)
  have hc51 := extend_cover_one_prime hM hp_ge2 hnd hcovM hc49   r51 (by decide) (by simpa using hgap2)
  have hc119 := extend_cover_step4 hM hp_ge2 hnd hcovM hgap4 17 (le_trans (by decide) hU_ge) hc51
  have hMn1 : M * p = n := by rw [ha_eq1, pow_one] at hMn; exact hMn
  rw [hMn1] at hc119
  exact hc119 Δ hDel_ge (reg2_top119 hU_ge hU_eq hbig_p hDel_lt_2M)

private lemma case_large_delta {e5 e13 e23 e41 e43 p1 a1 p2 a2 p3 a3 n Δ : ℕ}
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he23 : 1 ≤ e23) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_47 : 47 ≤ p1) (hp1_hi : p1 < 311)
    (hp2_53 : 53 ≤ p2) (hp2_hi : p2 < 733598)
    (hp3_59 : 59 ≤ p3) (hp3_hi : p3 < 10154101691)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < lim21)
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2))
    (hsig_d : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * n + Δ)
    (hDel_lt : 10 * Δ < n) (hDel_ge : 51 ≤ Δ) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
  have h5_s  := checkResTbl_sound resTbl5_ok
  have h13_s := checkResTbl_sound resTbl13_ok
  have h23_s := checkResTbl_sound resTbl23_ok
  have hcov1 := cover_mul_res_pow resTbl5 (by decide) (by decide) (dvd_refl 22425) (by decide)
    h5_s.1 h5_s.2 cover_22425 (e5 - 2)
  set M1 := 22425 * 5 ^ (e5 - 2)
  set U1 := 19188 * 5 ^ (e5 - 2)
  have hM1_pos : 0 < M1 := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 19188 ≤ U1 := Nat.le_mul_of_pos_right 19188 (pow_pos (by decide) _)
  have hcov2 := cover_mul_res_pow resTbl13 (by decide) hM1_pos ⟨5 ^ (e5 - 2), rfl⟩
    (le_trans (by decide) hU1_ge) h13_s.1 h13_s.2 hcov1 (e13 - 1)
  set M2 := M1 * 13 ^ (e13 - 1)
  set U2 := U1 * 13 ^ (e13 - 1)
  have hM2_pos : 0 < M2 := Nat.mul_pos hM1_pos (pow_pos (by decide) _)
  have hU2_ge : 19188 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (pow_pos (by decide) _))
  have hcov3 := cover_mul_res_pow resTbl23 (by decide) hM2_pos
    ⟨5 ^ (e5 - 2) * 13 ^ (e13 - 1), by dsimp only [M2, M1]; ring⟩
    (le_trans (by decide) hU2_ge) h23_s.1 h23_s.2 hcov2 (e23 - 1)
  set M3 := M2 * 23 ^ (e23 - 1)
  set U3 := U2 * 23 ^ (e23 - 1)
  have hM3_pos : 0 < M3 := Nat.mul_pos hM2_pos (pow_pos (by decide) _)
  have hU3_ge : 19188 ≤ U3 := le_trans hU2_ge (Nat.le_mul_of_pos_right U2 (pow_pos (by decide) _))
  have he5_eq  : e5 - 2 + 2 = e5 := Nat.sub_add_cancel he5
  have he13_eq : e13 - 1 + 1 = e13 := Nat.sub_add_cancel he13
  have he23_eq : e23 - 1 + 1 = e23 := Nat.sub_add_cancel he23
  have hM3_eq : M3 = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 := by
    have h1 : 5 ^ e5 = 5 ^ (e5 - 2) * 25 := by (conv_lhs => rw [← he5_eq, pow_add]); ring
    have h2 : 13 ^ e13 = 13 ^ (e13 - 1) * 13 := by conv_lhs => rw [← he13_eq]; rw [pow_succ]
    have h3 : 23 ^ e23 = 23 ^ (e23 - 1) * 23 := by conv_lhs => rw [← he23_eq]; rw [pow_succ]
    dsimp only [M3, M2, M1]; rw [h1, h2, h3]; ring
  have h41_nd : ¬ 41 ∣ M3 := by
    have hL := prime_not_dvd_pow_list (q := 41) (by decide)
      (L := [(3, 1), (5, e5), (13, e13), (23, e23)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; exact ⟨by decide, by decide⟩))
    convert hL using 2; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov4 := cover_mul_prime_pow hM3_pos (by decide : 2 ≤ 41) he41 (by decide : 1 ≤ 51) h41_nd
    (le_trans (by decide) (Nat.le_succ_of_le hU3_ge)) hcov3
  set M4 := M3 * 41 ^ e41
  set U4 := U3 * 41 ^ e41
  have hM4_pos : 0 < M4 := Nat.mul_pos hM3_pos (pow_pos (by decide) _)
  have h41_ge : 41 ≤ 41 ^ e41 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 41) he41
  have hU4_ge : 786708 ≤ U4 := le_trans (by norm_num) (Nat.mul_le_mul hU3_ge h41_ge)
  have h43_nd : ¬ 43 ∣ M4 := by
    have hL := prime_not_dvd_pow_list (q := 43) (by decide)
      (L := [(3, 1), (5, e5), (13, e13), (23, e23), (41, e41)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; exact ⟨by decide, by decide⟩))
    convert hL using 2; dsimp only [M4]; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hcov5 := cover_mul_prime_pow hM4_pos (by decide : 2 ≤ 43) he43 (by decide : 1 ≤ 51) h43_nd
    (le_trans (by decide) (Nat.le_succ_of_le hU4_ge)) hcov4
  set M5 := M4 * 43 ^ e43
  set U5 := U4 * 43 ^ e43
  have hM5_pos : 0 < M5 := Nat.mul_pos hM4_pos (pow_pos (by decide) _)
  have h43_ge : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43
  have hU5_ge : 33828444 ≤ U5 := le_trans (by norm_num) (Nat.mul_le_mul hU4_ge h43_ge)
  have hp1_nd : ¬ p1 ∣ M5 := by
    have hL := prime_not_dvd_pow_list hp1_p
      (L := [(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (43, e43)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp1_47)⟩))
    convert hL using 2; dsimp only [M5, M4]; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hU5_p1 : 51 + p1 * 51 ≤ U5 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 51 (le_of_lt hp1_hi)) 51)
      (le_trans (by decide) (Nat.le_succ_of_le hU5_ge))
  have hcov6 := cover_mul_prime_pow hM5_pos (le_trans (by decide) hp1_47) ha1 (by decide : 1 ≤ 51) hp1_nd hU5_p1 hcov5
  set M6 := M5 * p1 ^ a1
  set U6 := U5 * p1 ^ a1
  have hM6_pos : 0 < M6 := Nat.mul_pos hM5_pos (pow_pos hp1_p.pos _)
  have hp1a_ge : 47 ≤ p1 ^ a1 := le_trans hp1_47 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have hU6_ge : 1589936868 ≤ U6 := le_trans (by norm_num) (Nat.mul_le_mul hU5_ge hp1a_ge)
  have hp1_lt_p2 : p1 < p2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12
  have hp2_nd : ¬ p2 ∣ M6 := by
    have hL := prime_not_dvd_pow_list hp2_p
      (L := [(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (43, e43), (p1, a1)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_53)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_53)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_53)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_53)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_53)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp2_53)⟩
        · exact ⟨hp1_p, Nat.ne_of_lt hp1_lt_p2⟩)
    convert hL using 2; dsimp only [M6, M5, M4]; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hU6_p2 : 51 + p2 * 51 ≤ U6 + 1 :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 51 (le_of_lt hp2_hi)) 51)
      (le_trans (by decide) (Nat.le_succ_of_le hU6_ge))
  have hcov7 := cover_mul_prime_pow hM6_pos (le_trans (by decide) hp2_53) ha2 (by decide : 1 ≤ 51) hp2_nd hU6_p2 hcov6
  set M7 := M6 * p2 ^ a2
  set U7 := U6 * p2 ^ a2
  have hM7_pos : 0 < M7 := Nat.mul_pos hM6_pos (pow_pos hp2_p.pos _)
  have hp2a_ge : 53 ≤ p2 ^ a2 := le_trans hp2_53 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have hU7_ge : 84266654004 ≤ U7 := le_trans (by norm_num) (Nat.mul_le_mul hU6_ge hp2a_ge)
  have hp2_lt_p3 : p2 < p3 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp23
  have hp1_lt_p3 : p1 < p3 := lt_trans hp1_lt_p2 hp2_lt_p3
  have hp3_nd : ¬ p3 ∣ M7 := by
    have hL := prime_not_dvd_pow_list hp3_p
      (L := [(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (43, e43), (p1, a1), (p2, a2)]) (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_59)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_59)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_59)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_59)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_59)⟩
        · dsimp only; exact ⟨by decide, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hp3_59)⟩
        · exact ⟨hp1_p, Nat.ne_of_lt hp1_lt_p3⟩
        · exact ⟨hp2_p, Nat.ne_of_lt hp2_lt_p3⟩)
    convert hL using 2; dsimp only [M7, M6, M5, M4]; rw [hM3_eq]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hM7_eq : M7 = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 := by
    dsimp only [M7, M6, M5, M4]; rw [hM3_eq]
  have hMn : M7 * p3 ^ a3 = n := by rw [hM7_eq, hn_eq]
  have hU7_eq : 22425 * U7 = 19188 * M7 := by
    dsimp only [U7, U6, U5, U4, U3, U2, U1, M7, M6, M5, M4, M3, M2, M1]; ring
  have h224_dvd : 22425 ∣ M7 :=
    ⟨5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2,
      by dsimp only [M7, M6, M5, M4, M3, M2, M1]; ring⟩
  by_cases h51p3 : 51 + p3 * 51 ≤ U7 + 1
  · have hcov8 := cover_mul_prime_pow hM7_pos (le_trans (by decide) hp3_59) ha3 (by decide : 1 ≤ 51) hp3_nd h51p3 hcov7
    have hU8_eq : 22425 * (U7 * p3 ^ a3) = 19188 * n := by
      rw [← hMn]; calc 22425 * (U7 * p3 ^ a3) = (22425 * U7) * p3 ^ a3 := by ring
        _ = (19188 * M7) * p3 ^ a3 := by rw [hU7_eq]
        _ = 19188 * (M7 * p3 ^ a3) := by ring
    have hDel_le : Δ ≤ U7 * p3 ^ a3 := del_le_U8 hU8_eq hDel_lt
    rw [hMn] at hcov8
    exact hcov8 Δ hDel_ge hDel_le
  · exact case_large_delta_regime2 hM7_pos hU7_ge hU7_eq h224_dvd hp3_59 hp3_hi hp3_p hp3_nd ha3 hMn hn_lt
      (by rw [hM7_eq]; exact hM8_def)
      (fun ha1' => by
        have hsig_p3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        have h := hsig_d; rw [ha1', hsig_p3] at h
        have hMn1 : M7 * p3 = n := by rw [ha1', pow_one] at hMn; exact hMn
        rw [hMn1]; exact h)
      hDel_ge h51p3 hcov7


/- ### Part 3: Compact kernel certificate for `Δ ∈ {2, 10}` with binary odd-tree tail -/

private def primesP1 : List ℕ :=
  [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

private def primesP1Rest : List ℕ :=
  [47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307]

private def primesP2 : List ℕ :=
  [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

private def checkPrimeOrDiv1 (k : ℕ) : Bool :=
  primesP1.any (fun q => q == k) ||
    ([2, 3, 5, 7, 11, 13, 17] : List ℕ).any (fun d => decide (d < k) && (k % d == 0))

private lemma checkPrimesP1a : (List.range 88).all (fun i => checkPrimeOrDiv1 (47 + i)) = true := by decide
private lemma checkPrimesP1b : (List.range 88).all (fun i => checkPrimeOrDiv1 (135 + i)) = true := by decide
private lemma checkPrimesP1c : (List.range 88).all (fun i => checkPrimeOrDiv1 (223 + i)) = true := by decide

private lemma mem_primesP1 {p : ℕ} (hp : p.Prime) (h47 : 47 ≤ p) (hhi : p < 311) :
    p ∈ primesP1 := by
  have h : checkPrimeOrDiv1 p = true := by
    by_cases h1 : p < 135
    · simpa [show 47 + (p - 47) = p by omega] using
        List.all_eq_true.mp checkPrimesP1a (p - 47) (List.mem_range.mpr (by omega))
    · by_cases h2 : p < 223
      · simpa [show 135 + (p - 135) = p by omega] using
          List.all_eq_true.mp checkPrimesP1b (p - 135) (List.mem_range.mpr (by omega))
      · simpa [show 223 + (p - 223) = p by omega] using
          List.all_eq_true.mp checkPrimesP1c (p - 223) (List.mem_range.mpr (by omega))
  unfold checkPrimeOrDiv1 at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨q, hq, rfl⟩ | ⟨d, hd, hdk, hmod⟩
  · exact hq
  · exfalso
    have hd_ge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private lemma mem_primesP1Rest {p : ℕ} (hp : p ∈ primesP1) (hne : p ≠ 61) :
    p ∈ primesP1Rest := by
  have hcheck : primesP1.all (fun q => q == 61 || primesP1Rest.any (fun r => r == q)) = true := by decide
  have hq := List.all_eq_true.mp hcheck p hp
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hq
  rcases hq with h61 | ⟨r, hr, rfl⟩
  · exact absurd h61 hne
  · exact hr

private def checkPrimeOrDiv2 (k : ℕ) : Bool :=
  primesP2.any (fun q => q == k) ||
    ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).any (fun d => decide (d < k) && (k % d == 0))

private lemma checkPrimesP2_1 : (List.range 90).all (fun i => checkPrimeOrDiv2 (53 + i)) = true := by decide
private lemma checkPrimesP2_2 : (List.range 90).all (fun i => checkPrimeOrDiv2 (143 + i)) = true := by decide
private lemma checkPrimesP2_3 : (List.range 90).all (fun i => checkPrimeOrDiv2 (233 + i)) = true := by decide
private lemma checkPrimesP2_4 : (List.range 90).all (fun i => checkPrimeOrDiv2 (323 + i)) = true := by decide
private lemma checkPrimesP2_5 : (List.range 88).all (fun i => checkPrimeOrDiv2 (413 + i)) = true := by decide

private lemma mem_primesP2 {p : ℕ} (hp : p.Prime) (h53 : 53 ≤ p) (hhi : p < 501) :
    p ∈ primesP2 := by
  have h : checkPrimeOrDiv2 p = true := by
    by_cases h1 : p < 143
    · simpa [show 53 + (p - 53) = p by omega] using List.all_eq_true.mp checkPrimesP2_1 (p - 53) (List.mem_range.mpr (by omega))
    · by_cases h2 : p < 233
      · simpa [show 143 + (p - 143) = p by omega] using List.all_eq_true.mp checkPrimesP2_2 (p - 143) (List.mem_range.mpr (by omega))
      · by_cases h3 : p < 323
        · simpa [show 233 + (p - 233) = p by omega] using List.all_eq_true.mp checkPrimesP2_3 (p - 233) (List.mem_range.mpr (by omega))
        · by_cases h4 : p < 413
          · simpa [show 323 + (p - 323) = p by omega] using List.all_eq_true.mp checkPrimesP2_4 (p - 323) (List.mem_range.mpr (by omega))
          · simpa [show 413 + (p - 413) = p by omega] using List.all_eq_true.mp checkPrimesP2_5 (p - 413) (List.mem_range.mpr (by omega))
  unfold checkPrimeOrDiv2 at h
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨q, hq, rfl⟩ | ⟨d, hd, hdk, hmod⟩
  · exact hq
  · exfalso
    have hd_ge2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def badSmall (x : ℕ) : Bool :=
  x % 3 == 0 || x % 13 == 0 || x % 23 == 0 || x % 41 == 0 || x % 43 == 0 || x % 25 == 0

private def checkOneD (M8 S8 p2 d : ℕ) : Bool :=
  let D := 2 * M8 - S8
  if (S8 - d) % D == 0 then false
  else
    let q := S8 / D + 1
    if q < p2 + 2 then true
    else ([2, 3, 4, 5] : List ℕ).all (fun a3 =>
      if lim21 ≤ M8 * q ^ a3 then true
      else S8 * sigmaPE q a3 != 2 * M8 * q ^ a3 + d)

private def checkM8 (M7 S7 p2 a2 : ℕ) : Bool :=
  let M8 := M7 * p2 ^ a2
  if lim21 ≤ M8 * (p2 + 2) then true
  else
    let sp2 := sigmaPE p2 a2
    if badSmall sp2 then true
    else
      let S8 := S7 * sp2
      if 2 * M8 ≤ S8 then true
      else if badSmall S8 then true
      else if S8 * (p2 + 2) ≤ 2 * M8 * (p2 + 1) then true
      else checkOneD M8 S8 p2 2 && checkOneD M8 S8 p2 10

private def checkOddPow2 (M7 S7 : ℕ) : ℕ → ℕ → Bool
  | 0, p2 =>
    if p2 % 3 == 0 || p2 % 5 == 0 || p2 % 7 == 0 then true
    else if lim21 ≤ M7 * p2 * (p2 + 2) then true
    else if S7 * p2 * (p2 + 2) ≤ 2 * M7 * (p2 - 1) * (p2 + 1) then true
    else checkM8 M7 S7 p2 1
  | k + 1, p2 =>
    if lim21 ≤ M7 * p2 * (p2 + 2) then true
    else if S7 * p2 * (p2 + 2) ≤ 2 * M7 * (p2 - 1) * (p2 + 1) then true
    else checkOddPow2 M7 S7 k p2 && checkOddPow2 M7 S7 k (p2 + 2 ^ (k + 1))

private def checkM7 (M6 S6 p1 a1 : ℕ) : Bool :=
  let M7 := M6 * p1 ^ a1
  if lim21 ≤ M7 * (p1 + 2) * (p1 + 4) then true
  else
    let sp1 := sigmaPE p1 a1
    if badSmall sp1 then true
    else
      let S7 := S6 * sp1
      if 2 * M7 ≤ S7 then true
      else if badSmall S7 then true
      else if S7 * (p1 + 2) * (p1 + 4) ≤ 2 * M7 * (p1 + 1) * (p1 + 3) then true
      else
        ((decide (lim21 ≤ M7 * 501 * 503) || decide (S7 * 501 * 503 ≤ 2 * M7 * 500 * 502)) ||
         (decide (lim21 ≤ M7 * 501 * 501 * 503) &&
          (decide (lim21 ≤ M7 * 4597 * 4599) || decide (S7 * 4597 * 4599 ≤ 2 * M7 * 4596 * 4598)) &&
          checkOddPow2 M7 S7 11 501)) &&
        primesP2.all (fun p2 =>
          if p2 ≤ p1 then true
          else ([1, 2, 3, 4, 5] : List ℕ).all (fun a2 => checkM8 M7 S7 p2 a2))

private def checkM6With (p1s : List ℕ) (e5 e13 e23 e41 e43 : ℕ) : Bool :=
  let M6 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43
  if lim21 ≤ M6 * 146969 then true
  else
    let S6 := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43
    if 2 * M6 ≤ S6 then true
    else if badSmall S6 then true
    else p1s.all (fun p1 =>
      ([1, 2, 3, 4, 5] : List ℕ).all (fun a1 => checkM7 M6 S6 p1 a1))

private def checkSlice (e5s p1s : List ℕ) : Bool :=
  e5s.all (fun e5 =>
    if badSmall (sigmaPE 5 e5) then true else
  ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).all (fun e13 =>
    if badSmall (sigmaPE 13 e13) then true else
  ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all (fun e23 =>
    if badSmall (sigmaPE 23 e23) then true else
  ([1, 2, 3, 4, 5, 6] : List ℕ).all (fun e41 =>
    if badSmall (sigmaPE 41 e41) then true else
  ([1, 2, 3, 4, 5, 6] : List ℕ).all (fun e43 =>
    if badSmall (sigmaPE 43 e43) then true else
    checkM6With p1s e5 e13 e23 e41 e43)))))

private lemma checkSmall_e5_2      : checkSlice [2] primesP1 = true := by decide
private lemma checkSmall_e5_4_61   : checkSlice [4] [61] = true := by decide
private lemma checkSmall_e5_4_rest : checkSlice [4] primesP1Rest = true := by decide
private lemma checkSmall_e5_hi     : checkSlice [3, 5, 6, 7, 8, 9, 10, 11, 12, 13] primesP1 = true := by decide

private lemma extract_checkSlice {e5s p1s : List ℕ} {e5 e13 e23 e41 e43 : ℕ}
    (h : checkSlice e5s p1s = true) (h5 : e5 ∈ e5s)
    (h13 : e13 ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ))
    (h23 : e23 ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ))
    (h41 : e41 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ))
    (h43 : e43 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ))
    (hb5 : badSmall (sigmaPE 5 e5) = false) (hb13 : badSmall (sigmaPE 13 e13) = false)
    (hb23 : badSmall (sigmaPE 23 e23) = false) (hb41 : badSmall (sigmaPE 41 e41) = false)
    (hb43 : badSmall (sigmaPE 43 e43) = false) :
    checkM6With p1s e5 e13 e23 e41 e43 = true := by
  unfold checkSlice at h
  have c1 := List.all_eq_true.mp h e5 h5
  simp only [hb5, Bool.false_eq_true, ↓reduceIte] at c1
  have c2 := List.all_eq_true.mp c1 e13 h13
  simp only [hb13, Bool.false_eq_true, ↓reduceIte] at c2
  have c3 := List.all_eq_true.mp c2 e23 h23
  simp only [hb23, Bool.false_eq_true, ↓reduceIte] at c3
  have c4 := List.all_eq_true.mp c3 e41 h41
  simp only [hb41, Bool.false_eq_true, ↓reduceIte] at c4
  have c5 := List.all_eq_true.mp c4 e43 h43
  simp only [hb43, Bool.false_eq_true, ↓reduceIte] at c5
  exact c5

private lemma ab_mono_pair {M7 S7 q p2 : ℕ} (hq2 : 2 ≤ q) (hqp : q ≤ p2)
    (hab : 2 * M7 * (p2 - 1) * (p2 + 1) < S7 * p2 * (p2 + 2)) :
    2 * M7 * (q - 1) * (q + 1) < S7 * q * (q + 2) := by
  have h1 : p2 * (q - 1) ≤ q * (p2 - 1) := ratio_le_of_le (by omega) hqp
  have h2 : (p2 + 2) * (q + 1) ≤ (q + 2) * (p2 + 1) := by
    simpa [show q + 2 - 1 = q + 1 by rfl, show p2 + 2 - 1 = p2 + 1 by rfl] using
      ratio_le_of_le (a := q + 2) (b := p2 + 2) (by omega) (by omega)
  have hq_pos : 0 < q * (q + 2) := Nat.mul_pos (by omega) (by omega)
  have hlt : (2 * M7 * (q - 1) * (q + 1)) * (p2 * (p2 + 2)) < (S7 * q * (q + 2)) * (p2 * (p2 + 2)) := by
    calc (2 * M7 * (q - 1) * (q + 1)) * (p2 * (p2 + 2))
        = (2 * M7) * ((p2 * (q - 1)) * ((p2 + 2) * (q + 1))) := by ring
      _ ≤ (2 * M7) * ((q * (p2 - 1)) * ((q + 2) * (p2 + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = (2 * M7 * (p2 - 1) * (p2 + 1)) * (q * (q + 2)) := by ring
      _ < (S7 * p2 * (p2 + 2)) * (q * (q + 2)) := Nat.mul_lt_mul_of_pos_right hab hq_pos
      _ = (S7 * q * (q + 2)) * (p2 * (p2 + 2)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma checkOddPow2_sound {M7 S7 p2 : ℕ}
    (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp2_501 : 501 ≤ p2)
    (hlim : M7 * p2 * (p2 + 2) < lim21)
    (hab : 2 * M7 * (p2 - 1) * (p2 + 1) < S7 * p2 * (p2 + 2)) :
    ∀ (k start : ℕ), 2 ≤ start → Odd start → start ≤ p2 → p2 < start + 2 ^ (k + 1) →
      checkOddPow2 M7 S7 k start = true → checkM8 M7 S7 p2 1 = true := by
  intro k
  induction k with
  | zero =>
    intro start _ hst_odd hlo hhi hck
    have heq : start = p2 := by
      rcases hst_odd with ⟨a, rfl⟩; rcases hp2_odd with ⟨b, rfl⟩
      have : 2 ^ (0 + 1) = 2 := by decide
      omega
    subst heq
    have hnd3 : start % 3 ≠ 0 := fun h => by
      rcases hp2_p.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
    have hnd5 : start % 5 ≠ 0 := fun h => by
      rcases hp2_p.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
    have hnd7 : start % 7 ≠ 0 := fun h => by
      rcases hp2_p.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
    have hfilt : (start % 3 == 0 || start % 5 == 0 || start % 7 == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨⟨hnd3, hnd5⟩, hnd7⟩
    have hnl : ¬ lim21 ≤ M7 * start * (start + 2) := not_le_of_gt hlim
    have hna : ¬ S7 * start * (start + 2) ≤ 2 * M7 * (start - 1) * (start + 1) := not_le_of_gt hab
    unfold checkOddPow2 at hck
    simp only [hfilt, hnl, hna, Bool.false_eq_true, ↓reduceIte] at hck
    exact hck
  | succ k ih =>
    intro start hst2 hst_odd hlo hhi hck
    have hlim_st : M7 * start * (start + 2) < lim21 :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M7 hlo) (Nat.add_le_add_right hlo 2)) hlim
    have hab_st : 2 * M7 * (start - 1) * (start + 1) < S7 * start * (start + 2) :=
      ab_mono_pair hst2 hlo hab
    have hnl : ¬ lim21 ≤ M7 * start * (start + 2) := not_le_of_gt hlim_st
    have hna : ¬ S7 * start * (start + 2) ≤ 2 * M7 * (start - 1) * (start + 1) := not_le_of_gt hab_st
    unfold checkOddPow2 at hck
    simp only [hnl, hna, ↓reduceIte, Bool.and_eq_true] at hck
    by_cases hlt : p2 < start + 2 ^ (k + 1)
    · exact ih start hst2 hst_odd hlo hlt hck.1
    · have hmid_le : start + 2 ^ (k + 1) ≤ p2 := Nat.le_of_not_lt hlt
      have hmid_odd : Odd (start + 2 ^ (k + 1)) := by
        rcases hst_odd with ⟨a, rfl⟩
        refine ⟨a + 2 ^ k, ?_⟩
        rw [pow_succ]; ring
      have hhi' : p2 < (start + 2 ^ (k + 1)) + 2 ^ (k + 1) := by
        have : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
        omega
      exact ih (start + 2 ^ (k + 1)) (by omega) hmid_odd hmid_le hhi' hck.2

private lemma mod_of_two_mul_add {q n s Δ : ℕ} (hqn : q ∣ n) (hs : s = 2 * n + Δ) :
    s % q = Δ % q := by
  rcases hqn with ⟨k, rfl⟩
  rw [hs, show 2 * (q * k) + Δ = Δ + q * (2 * k) by ring, Nat.add_mul_mod_self_left]

private lemma dvd_sub_d_of_a1 {M8 S8 p3 d : ℕ} (hM8_def : S8 < 2 * M8)
    (hlin : S8 * (p3 + 1) = 2 * M8 * p3 + d) : (S8 - d) % (2 * M8 - S8) = 0 := by
  have h1 : (2 * M8 - S8) * p3 + S8 * p3 = 2 * M8 * p3 := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hM8_def)]
  have h2 : S8 * (p3 + 1) = S8 * p3 + S8 := by ring
  have hDp3 : (2 * M8 - S8) * p3 = S8 - d := by omega
  exact Nat.mod_eq_zero_of_dvd ⟨p3, hDp3.symm⟩

private lemma eq_div_add_one_of_def_ab {M8 S8 p3 a3 : ℕ} (hp3 : 2 ≤ p3)
    (hM8_def : S8 < 2 * M8) (hM8p3_def : S8 * (p3 + 1) < 2 * (M8 * p3))
    (hAb : 2 * M8 * p3 ^ a3 < S8 * sigmaPE p3 a3) :
    p3 = S8 / (2 * M8 - S8) + 1 := by
  set D := 2 * M8 - S8
  have hD_pos : 0 < D := by omega
  have hS8_lt_Dp3 : S8 < D * p3 := by
    have h1 : D * p3 + S8 * p3 = 2 * M8 * p3 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hM8_def)]
    have h2 : S8 * (p3 + 1) = S8 * p3 + S8 := by ring
    have h3 : 2 * (M8 * p3) = 2 * M8 * p3 := by ring
    omega
  have hDp3_lt_S8 : D * (p3 - 1) < S8 := by
    have hsig_lt : sigmaPE p3 a3 * (p3 - 1) < p3 * p3 ^ a3 := sigmaPE_mul_sub_lt (by omega) a3
    have hS8_pos : 0 < S8 := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) hAb)
    have hmul : (2 * M8 * (p3 - 1)) * p3 ^ a3 < (S8 * p3) * p3 ^ a3 := by
      calc (2 * M8 * (p3 - 1)) * p3 ^ a3
          = (2 * M8 * p3 ^ a3) * (p3 - 1) := by ring
        _ < (S8 * sigmaPE p3 a3) * (p3 - 1) := Nat.mul_lt_mul_of_pos_right hAb (by omega)
        _ = S8 * (sigmaPE p3 a3 * (p3 - 1)) := by ring
        _ < S8 * (p3 * p3 ^ a3) := Nat.mul_lt_mul_of_pos_left hsig_lt hS8_pos
        _ = (S8 * p3) * p3 ^ a3 := by ring
    have h2m : 2 * M8 * (p3 - 1) < S8 * p3 := Nat.lt_of_mul_lt_mul_right hmul
    have h1 : D * (p3 - 1) + S8 * (p3 - 1) = 2 * M8 * (p3 - 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hM8_def)]
    have h2 : S8 * p3 = S8 * (p3 - 1) + S8 := by
      have : p3 = (p3 - 1) + 1 := by omega
      conv_lhs => rw [this]; rw [Nat.mul_add, Nat.mul_one]
    omega
  have hdm : D * (S8 / D) + S8 % D = S8 := Nat.div_add_mod S8 D
  have hml : S8 % D < D := Nat.mod_lt S8 hD_pos
  have hlt1 : D * (p3 - 1) < D * (S8 / D + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hlt2 : D * (S8 / D) < D * p3 := by omega
  have h1 : p3 - 1 < S8 / D + 1 := Nat.lt_of_mul_lt_mul_left hlt1
  have h2 : S8 / D < p3 := Nat.lt_of_mul_lt_mul_left hlt2
  omega

private lemma checkOneD_sound {M8 S8 p2 p3 a3 d : ℕ}
    (hp3_ge : 2 ≤ p3) (hp23 : p2 + 2 ≤ p3) (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 5)
    (hM8_def : S8 < 2 * M8)
    (hM8p3_def : 2 ≤ a3 → S8 * (p3 + 1) < 2 * (M8 * p3))
    (hlim : M8 * p3 ^ a3 < lim21)
    (hlin : S8 * sigmaPE p3 a3 = 2 * M8 * p3 ^ a3 + d)
    (hd_pos : 0 < d)
    (hck : checkOneD M8 S8 p2 d = true) : False := by
  set D := 2 * M8 - S8
  unfold checkOneD at hck
  change (if (S8 - d) % D == 0 then false
    else if S8 / D + 1 < p2 + 2 then true
    else ([2, 3, 4, 5] : List ℕ).all (fun a3 =>
      if lim21 ≤ M8 * (S8 / D + 1) ^ a3 then true
      else S8 * sigmaPE (S8 / D + 1) a3 != 2 * M8 * (S8 / D + 1) ^ a3 + d)) = true at hck
  have hmod : (S8 - d) % D ≠ 0 := by
    intro h0; simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] at hck
  by_cases ha3_1 : a3 = 1
  · subst ha3_1
    have hsp1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    rw [hsp1, pow_one] at hlin
    exact hmod (dvd_sub_d_of_a1 hM8_def hlin)
  · have ha3_ge2 : 2 ≤ a3 := by omega
    have hAb : 2 * M8 * p3 ^ a3 < S8 * sigmaPE p3 a3 := by rw [hlin]; omega
    have hp3_eq : p3 = S8 / D + 1 := eq_div_add_one_of_def_ab hp3_ge hM8_def (hM8p3_def ha3_ge2) hAb
    have hmodb : ((S8 - d) % D == 0) = false := beq_false_of_ne hmod
    have hnot_lt : ¬ S8 / D + 1 < p2 + 2 := not_lt_of_ge (by rw [← hp3_eq]; exact hp23)
    simp only [hmodb, Bool.false_eq_true, hnot_lt, ↓reduceIte] at hck
    have hmem : a3 ∈ ([2, 3, 4, 5] : List ℕ) := by interval_cases a3 <;> decide
    have hall := List.all_eq_true.mp hck a3 hmem
    have hnot_lim : ¬ lim21 ≤ M8 * (S8 / D + 1) ^ a3 := not_le_of_gt (by rw [← hp3_eq]; exact hlim)
    simp only [hnot_lim, ↓reduceIte, bne_iff_ne, ne_eq] at hall
    exact hall (by rw [← hp3_eq]; exact hlin)


/- ### Part 4: Isolated `Δ ∈ {2, 10}` refutation and main box-closure proof (`H2`) -/

private lemma case_small_2_10 {e5 e13 e23 e41 e43 p1 a1 p2 a2 p3 a3 n Δ : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he23_lo : 1 ≤ e23) (he41_lo : 1 ≤ e41) (he43_lo : 1 ≤ e43)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp2_odd : Odd p2) (hp3_p : p3.Prime)
    (hp1_47 : 47 ≤ p1) (hp1_hi : p1 < 311)
    (hp2_53 : 53 ≤ p2) (hp3_59 : 59 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < lim21)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hsig_d : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hDel_val : Δ = 2 ∨ Δ = 10)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (h224_dvd : 22425 ∣ n)
    (hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)) :
    False := by
  have h5e  : 25 ≤ 5 ^ e5   := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 5) he5_lo)
  have h13e : 13 ≤ 13 ^ e13 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he13_lo
  have h23e : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he23_lo
  have h41e : 41 ≤ 41 ^ e41 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 41) he41_lo
  have h43e : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo
  have hp1a : 47 ^ a1 ≤ p1 ^ a1 := Nat.pow_le_pow_left hp1_47 a1
  have hp2a : 53 ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left hp2_53 a2
  have hp3a : 59 ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left hp3_59 a3
  have hp1a1 : 47 ≤ p1 ^ a1 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 47) ha1_pos) hp1a
  have hp2a1 : 53 ≤ p2 ^ a2 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 53) ha2_pos) hp2a
  have hp3a1 : 59 ≤ p3 ^ a3 := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 59) ha3_pos) hp3a
  have hnd_dvd : ∀ q : ℕ, q ∣ n → Δ % q ≠ 0 → ¬ q ∣ ∑ d ∈ n.divisors, d := fun q hqn hmod hqs => by
    have h0 := Nat.mod_eq_zero_of_dvd hqs
    rw [mod_of_two_mul_add hqn hsig_d] at h0; exact hmod h0
  have h3_n  : 3 ∣ n  := dvd_trans (by decide : 3 ∣ 22425) h224_dvd
  have h25_n : 25 ∣ n := dvd_trans (by decide : 25 ∣ 22425) h224_dvd
  have h13_n : 13 ∣ n := dvd_trans (by decide : 13 ∣ 22425) h224_dvd
  have h23_n : 23 ∣ n := dvd_trans (by decide : 23 ∣ 22425) h224_dvd
  have h41_n : 41 ∣ n := by
    rcases dvd_pow_self 41 (Nat.ne_of_gt he41_lo) with ⟨k, hk⟩
    exact ⟨3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * k * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq, hk]; ring⟩
  have h43_n : 43 ∣ n := by
    rcases dvd_pow_self 43 (Nat.ne_of_gt he43_lo) with ⟨k, hk⟩
    exact ⟨3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq, hk]; ring⟩
  have h3_nd  : ¬ 3 ∣ ∑ d ∈ n.divisors, d  := hnd_dvd 3  h3_n  (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h13_nd : ¬ 13 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 13 h13_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h23_nd : ¬ 23 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 23 h23_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h41_nd : ¬ 41 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 41 h41_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h43_nd : ¬ 43 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 43 h43_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have h25_nd : ¬ 25 ∣ ∑ d ∈ n.divisors, d := hnd_dvd 25 h25_n (by rcases hDel_val with h|h <;> (rw [h]; decide))
  have hbad : ∀ x : ℕ, x ∣ ∑ d ∈ n.divisors, d → badSmall x = false := fun x hxd => by
    simp only [badSmall, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨⟨fun h => h3_nd  (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd),
               fun h => h13_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
              fun h => h23_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
             fun h => h41_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
            fun h => h43_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩,
           fun h => h25_nd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hxd)⟩
  have he5_hi : e5 ≤ 13 := by
    by_contra hgt
    have f : 5 ^ 14 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 f) h13e) h23e) h41e) h43e) hp1a1) hp2a1) hp3a1)
    exact not_lt_of_ge hbig hn_lt
  have he13_hi : e13 ≤ 8 := by
    by_contra hgt
    have f : 13 ^ 9 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) f) h23e) h41e) h43e) hp1a1) hp2a1) hp3a1)
    exact not_lt_of_ge hbig hn_lt
  have he23_hi : e23 ≤ 7 := by
    by_contra hgt
    have f : 23 ^ 8 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h13e) f) h41e) h43e) hp1a1) hp2a1) hp3a1)
    exact not_lt_of_ge hbig hn_lt
  have he41_hi : e41 ≤ 6 := by
    by_contra hgt
    have f : 41 ^ 7 ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h13e) h23e) f) h43e) hp1a1) hp2a1) hp3a1)
    exact not_lt_of_ge hbig hn_lt
  have he43_hi : e43 ≤ 6 := by
    by_contra hgt
    have f : 43 ^ 7 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h13e) h23e) h41e) f) hp1a1) hp2a1) hp3a1)
    exact not_lt_of_ge hbig hn_lt
  have ha1_hi : a1 ≤ 5 := by
    by_contra hgt
    have f : 47 ^ 6 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp1a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h13e) h23e) h41e) h43e) f) hp2a1) hp3a1)
    exact not_lt_of_ge hbig hn_lt
  have ha2_hi : a2 ≤ 5 := by
    by_contra hgt
    have f : 53 ^ 6 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp2a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h13e) h23e) h41e) h43e) hp1a1) f) hp3a1)
    exact not_lt_of_ge hbig hn_lt
  have ha3_hi : a3 ≤ 5 := by
    by_contra hgt
    have f : 59 ^ 6 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge hgt)) hp3a
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h13e) h23e) h41e) h43e) hp1a1) hp2a1) f)
    exact not_lt_of_ge hbig hn_lt
  have hm13 : e13 ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) := by interval_cases e13 <;> decide
  have hm23 : e23 ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) := by interval_cases e23 <;> decide
  have hm41 : e41 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by interval_cases e41 <;> decide
  have hm43 : e43 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by interval_cases e43 <;> decide
  have hma1 : a1  ∈ ([1, 2, 3, 4, 5] : List ℕ) := by interval_cases a1 <;> decide
  have hma2 : a2  ∈ ([1, 2, 3, 4, 5] : List ℕ) := by interval_cases a2 <;> decide
  have hbs5  : badSmall (sigmaPE 5 e5)   = false := hbad _ ⟨4 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; ring⟩
  have hbs13 : badSmall (sigmaPE 13 e13) = false := hbad _ ⟨4 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; ring⟩
  have hbs23 : badSmall (sigmaPE 23 e23) = false := hbad _ ⟨4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; ring⟩
  have hbs41 : badSmall (sigmaPE 41 e41) = false := hbad _ ⟨4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; ring⟩
  have hbs43 : badSmall (sigmaPE 43 e43) = false := hbad _ ⟨4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; ring⟩
  have hp1_mem : p1 ∈ primesP1 := mem_primesP1 hp1_p hp1_47 hp1_hi
  have hck6_pair : ∃ p1s : List ℕ, p1 ∈ p1s ∧ checkM6With p1s e5 e13 e23 e41 e43 = true := by
    by_cases h2 : e5 = 2
    · exact ⟨primesP1, hp1_mem,
        extract_checkSlice checkSmall_e5_2 (by rw [h2]; decide) hm13 hm23 hm41 hm43 hbs5 hbs13 hbs23 hbs41 hbs43⟩
    · by_cases h4 : e5 = 4
      · by_cases h61 : p1 = 61
        · exact ⟨[61], by rw [h61]; decide,
            extract_checkSlice checkSmall_e5_4_61 (by rw [h4]; decide) hm13 hm23 hm41 hm43 hbs5 hbs13 hbs23 hbs41 hbs43⟩
        · exact ⟨primesP1Rest, mem_primesP1Rest hp1_mem h61,
            extract_checkSlice checkSmall_e5_4_rest (by rw [h4]; decide) hm13 hm23 hm41 hm43 hbs5 hbs13 hbs23 hbs41 hbs43⟩
      · have hmhi : e5 ∈ ([3, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ) := by
          interval_cases e5 <;> first | exact absurd rfl h2 | exact absurd rfl h4 | decide
        exact ⟨primesP1, hp1_mem,
          extract_checkSlice checkSmall_e5_hi hmhi hm13 hm23 hm41 hm43 hbs5 hbs13 hbs23 hbs41 hbs43⟩
  obtain ⟨p1s, hp1_in, hck6⟩ := hck6_pair
  set M6 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43
  set S6 := 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43
  set M7 := M6 * p1 ^ a1
  set S7 := S6 * sigmaPE p1 a1
  set M8 := M7 * p2 ^ a2
  set S8 := S7 * sigmaPE p2 a2
  have hM6_def : S6 < 2 * M6 := by
    set L6 : List (ℕ × ℕ) := [(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (43, e43)]
    set m6 := (L6.map fun (p, k) => p ^ k).prod
    have hm6_eq : m6 = M6 := by dsimp only [m6, L6, M6]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm6_pos : 0 < m6 := by
      rw [hm6_eq]; dsimp only [M6]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)
    have hm6_mem : m6 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq, hm6_eq]; dsimp only [M8, M7, M6]; ring⟩, ?_⟩
      rw [hn_eq, show M8 * p3 ^ a3 = m6 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) by rw [hm6_eq]; dsimp only [M8, M7]; ring]
      exact lt_mul_of_one_lt_right hm6_pos (Nat.lt_of_lt_of_le (by decide : 1 < 47 * 53 * 59) (Nat.mul_le_mul (Nat.mul_le_mul hp1a1 hp2a1) hp3a1))
    have hm6_d := hdef m6 hm6_mem
    have hm6_split : ∑ d ∈ m6.divisors, d = (∑ d ∈ m6.properDivisors, d) + m6 := by
      rw [← Nat.insert_self_properDivisors hm6_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm6_sig : ∑ d ∈ m6.divisors, d = S6 := by
      have hpw6 : L6.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L6]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl <;> (dsimp only; decide)
        · intro x hx; rcases hx with rfl|rfl|rfl <;> (dsimp only; decide)
        · intro x hx; rcases hx with rfl|rfl <;> (dsimp only; decide)
        · intro x hx; subst hx; dsimp only; decide
        · intro _ hx; exact False.elim hx
      have hpr6 : ∀ x ∈ L6, x.1.Prime := by
        intro x hx; simp only [L6, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
      have h := sum_divisors_pair_list L6 hpw6 hpr6
      change ∑ d ∈ m6.divisors, d = _ at h
      rw [h]; dsimp only [L6, S6]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 1 = 4 := by decide
      rw [h3s]; ring
    rw [← hm6_sig, ← hm6_eq, hm6_split, two_mul]; exact Nat.add_lt_add_right hm6_d m6
  have hM7_def : S7 < 2 * M7 := by
    set L7 : List (ℕ × ℕ) := [(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (43, e43), (p1, a1)]
    set m7 := (L7.map fun (p, k) => p ^ k).prod
    have hm7_eq : m7 = M7 := by dsimp only [m7, L7, M7, M6]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm7_pos : 0 < m7 := by
      rw [hm7_eq]; dsimp only [M7, M6]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)
    have hm7_mem : m7 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq, hm7_eq]; dsimp only [M8, M7, M6]; ring⟩, ?_⟩
      rw [hn_eq, show M8 * p3 ^ a3 = m7 * (p2 ^ a2 * p3 ^ a3) by rw [hm7_eq]; dsimp only [M8]; ring]
      exact lt_mul_of_one_lt_right hm7_pos (Nat.lt_of_lt_of_le (by decide : 1 < 53 * 59) (Nat.mul_le_mul hp2a1 hp3a1))
    have hm7_d := hdef m7 hm7_mem
    have hm7_split : ∑ d ∈ m7.divisors, d = (∑ d ∈ m7.properDivisors, d) + m7 := by
      rw [← Nat.insert_self_properDivisors hm7_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm7_sig : ∑ d ∈ m7.divisors, d = S7 := by
      have hpw7 : L7.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L7]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
        · intro x hx; rcases hx with rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
        · intro x hx; rcases hx with rfl|rfl
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
        · intro x hx; subst hx; exact Nat.lt_of_lt_of_le (by decide) hp1_47
        · intro _ hx; exact False.elim hx
      have hpr7 : ∀ x ∈ L7, x.1.Prime := by
        intro x hx; simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
      have h := sum_divisors_pair_list L7 hpw7 hpr7
      change ∑ d ∈ m7.divisors, d = _ at h
      rw [h]; dsimp only [L7, S7, S6]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 1 = 4 := by decide
      rw [h3s]; ring
    rw [← hm7_sig, ← hm7_eq, hm7_split, two_mul]; exact Nat.add_lt_add_right hm7_d m7
  -- Step checkM6With -> checkM7 -> checkM8 -> checkOneD
  have hM6_lim : M6 * 146969 < lim21 := by
    have hle : M6 * 146969 ≤ n := by
      rw [hn_eq]; dsimp only [M8, M7]
      calc M6 * 146969 = M6 * (47 * 53 * 59) := by norm_num
        _ ≤ M6 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hp1a1 hp2a1) hp3a1)
        _ = M6 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
    exact lt_of_le_of_lt hle hn_lt
  have hbs6 : badSmall S6 = false := hbad S6 ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; dsimp only [S8, S7]; ring⟩
  have hck7 : checkM7 M6 S6 p1 a1 = true := by
    unfold checkM6With at hck6
    change (if lim21 ≤ M6 * 146969 then true
      else if 2 * M6 ≤ S6 then true
      else if badSmall S6 then true
      else p1s.all (fun p1 => ([1, 2, 3, 4, 5] : List ℕ).all (fun a1 => checkM7 M6 S6 p1 a1))) = true at hck6
    have hnl : ¬ lim21 ≤ M6 * 146969 := not_le_of_gt hM6_lim
    have hnd : ¬ 2 * M6 ≤ S6 := not_le_of_gt hM6_def
    simp only [hnl, hnd, hbs6, Bool.false_eq_true, ↓reduceIte] at hck6
    exact List.all_eq_true.mp (List.all_eq_true.mp hck6 p1 hp1_in) a1 hma1
  have hp13 : p1 + 4 ≤ p3 := Nat.le_trans (Nat.add_le_add_right hp12 2) hp23
  have hM7_lim : M7 * (p1 + 2) * (p1 + 4) < lim21 := by
    have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have h3 : p1 + 4 ≤ p3 ^ a3 := le_trans hp13 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hle : M7 * (p1 + 2) * (p1 + 4) ≤ n := by
      rw [hn_eq]; dsimp only [M8]; exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h2) h3
    exact lt_of_le_of_lt hle hn_lt
  have hM7_ab : 2 * M7 * (p1 + 1) * (p1 + 3) < S7 * (p1 + 2) * (p1 + 4) := by
    have ht2 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp1_47 2)) hp12 a2
    have ht3 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp1_47 4)) hp13 a3
    have hS7_pos : 0 < S7 := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div)))
    have hlt : (2 * M7 * (p1 + 1) * (p1 + 3)) * (p2 ^ a2 * p3 ^ a3) < (S7 * (p1 + 2) * (p1 + 4)) * (p2 ^ a2 * p3 ^ a3) := by
      calc (2 * M7 * (p1 + 1) * (p1 + 3)) * (p2 ^ a2 * p3 ^ a3)
          = (2 * (M7 * p2 ^ a2 * p3 ^ a3)) * ((p1 + 1) * (p1 + 3)) := by ring
        _ < (S7 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((p1 + 1) * (p1 + 3)) :=
            Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        _ = S7 * ((sigmaPE p2 a2 * (p1 + 2 - 1)) * (sigmaPE p3 a3 * (p1 + 4 - 1))) := by
            rw [show p1 + 2 - 1 = p1 + 1 by rfl, show p1 + 4 - 1 = p1 + 3 by rfl]; ring
        _ < S7 * ((p2 ^ a2 * (p1 + 2)) * (p3 ^ a3 * (p1 + 4))) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ht2 ht3) hS7_pos
        _ = (S7 * (p1 + 2) * (p1 + 4)) * (p2 ^ a2 * p3 ^ a3) := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hbsp1 : badSmall (sigmaPE p1 a1) = false := hbad _ ⟨S6 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; dsimp only [S8, S7]; ring⟩
  have hbs7  : badSmall S7 = false := hbad S7 ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; dsimp only [S8]; ring⟩
  have hck7_unpacked :
      ((lim21 ≤ M7 * 501 * 503 ∨ S7 * 501 * 503 ≤ 2 * M7 * 500 * 502) ∨
       ((lim21 ≤ M7 * 501 * 501 * 503 ∧
         (lim21 ≤ M7 * 4597 * 4599 ∨ S7 * 4597 * 4599 ≤ 2 * M7 * 4596 * 4598)) ∧
        checkOddPow2 M7 S7 11 501 = true)) ∧
      primesP2.all (fun p2 => if p2 ≤ p1 then true else ([1, 2, 3, 4, 5] : List ℕ).all (fun a2 => checkM8 M7 S7 p2 a2)) = true := by
    unfold checkM7 at hck7
    change (if lim21 ≤ M7 * (p1 + 2) * (p1 + 4) then true
      else if badSmall (sigmaPE p1 a1) then true
      else if 2 * M7 ≤ S7 then true
      else if badSmall S7 then true
      else if S7 * (p1 + 2) * (p1 + 4) ≤ 2 * M7 * (p1 + 1) * (p1 + 3) then true
      else ((decide (lim21 ≤ M7 * 501 * 503) || decide (S7 * 501 * 503 ≤ 2 * M7 * 500 * 502)) ||
            (decide (lim21 ≤ M7 * 501 * 501 * 503) &&
             (decide (lim21 ≤ M7 * 4597 * 4599) || decide (S7 * 4597 * 4599 ≤ 2 * M7 * 4596 * 4598)) &&
             checkOddPow2 M7 S7 11 501)) &&
        primesP2.all (fun p2 => if p2 ≤ p1 then true else ([1, 2, 3, 4, 5] : List ℕ).all (fun a2 => checkM8 M7 S7 p2 a2))) = true at hck7
    have hnl : ¬ lim21 ≤ M7 * (p1 + 2) * (p1 + 4) := not_le_of_gt hM7_lim
    have hnd : ¬ 2 * M7 ≤ S7 := not_le_of_gt hM7_def
    have hna : ¬ S7 * (p1 + 2) * (p1 + 4) ≤ 2 * M7 * (p1 + 1) * (p1 + 3) := not_le_of_gt hM7_ab
    simp only [hnl, hbsp1, hnd, hbs7, hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck7
    exact hck7
  have hck8 : checkM8 M7 S7 p2 a2 = true := by
    by_cases hp2_lt : p2 < 501
    · have hp2m := List.all_eq_true.mp hck7_unpacked.2 p2 (mem_primesP2 hp2_p hp2_53 hp2_lt)
      have hnot_le : ¬ p2 ≤ p1 := not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12)
      simp only [hnot_le, ↓reduceIte] at hp2m
      exact List.all_eq_true.mp hp2m a2 hma2
    · have hp2_501 : 501 ≤ p2 := Nat.le_of_not_lt hp2_lt
      have hp3_503 : 503 ≤ p3 := le_trans (Nat.add_le_add_right hp2_501 2) hp23
      have hS7_pos : 0 < S7 := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div)))
      rcases hck7_unpacked.1 with (hsz | hab) | ⟨⟨hsq, h4597⟩, hodd⟩
      · exfalso
        have h2 : 501 ≤ p2 ^ a2 := le_trans hp2_501 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
        have h3 : 503 ≤ p3 ^ a3 := le_trans hp3_503 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
        have hle : M7 * 501 * 503 ≤ n := by
          rw [hn_eq]; dsimp only [M8]; exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h2) h3
        exact not_lt_of_ge (le_trans hsz hle) hn_lt
      · exfalso
        have ht2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 501) hp2_501 a2
        have ht3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 503) hp3_503 a3
        have hlt : (2 * M7 * 500 * 502) * (p2 ^ a2 * p3 ^ a3) < (S7 * 501 * 503) * (p2 ^ a2 * p3 ^ a3) := by
          calc (2 * M7 * 500 * 502) * (p2 ^ a2 * p3 ^ a3)
              = (2 * (M7 * p2 ^ a2 * p3 ^ a3)) * (500 * 502) := by ring
            _ < (S7 * sigmaPE p2 a2 * sigmaPE p3 a3) * (500 * 502) :=
                Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (by decide)
            _ = S7 * ((sigmaPE p2 a2 * (501 - 1)) * (sigmaPE p3 a3 * (503 - 1))) := by ring
            _ < S7 * ((p2 ^ a2 * 501) * (p3 ^ a3 * 503)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ht2 ht3) hS7_pos
            _ = (S7 * 501 * 503) * (p2 ^ a2 * p3 ^ a3) := by ring
        exact not_lt_of_ge hab (Nat.lt_of_mul_lt_mul_right hlt)
      · have ha2_eq1 : a2 = 1 := by
          by_contra hne
          have ha2_ge2 : 2 ≤ a2 := by omega
          have h2 : 501 * 501 ≤ p2 ^ a2 := by
            have := le_trans (Nat.pow_le_pow_left hp2_501 2) (Nat.pow_le_pow_right hp2_p.pos ha2_ge2)
            simpa [pow_two] using this
          have h3 : 503 ≤ p3 ^ a3 := le_trans hp3_503 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
          have hle : M7 * 501 * 501 * 503 ≤ n := by
            rw [hn_eq]; dsimp only [M8]
            calc M7 * 501 * 501 * 503 = M7 * (501 * 501) * 503 := by ring
              _ ≤ M7 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (Nat.mul_le_mul_left M7 h2) h3
          exact not_lt_of_ge (le_trans hsq hle) hn_lt
        have hp2_lt_4597 : p2 < 4597 := by
          by_contra hge
          have hp2_4597 : 4597 ≤ p2 := Nat.le_of_not_lt hge
          have hp3_4599 : 4599 ≤ p3 := le_trans (Nat.add_le_add_right hp2_4597 2) hp23
          rcases h4597 with hsz2 | hab2
          · have h2 : 4597 ≤ p2 ^ a2 := le_trans hp2_4597 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
            have h3 : 4599 ≤ p3 ^ a3 := le_trans hp3_4599 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
            have hle : M7 * 4597 * 4599 ≤ n := by
              rw [hn_eq]; dsimp only [M8]; exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h2) h3
            exact not_lt_of_ge (le_trans hsz2 hle) hn_lt
          · have ht2 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 4597) hp2_4597 a2
            have ht3 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 4599) hp3_4599 a3
            have hlt : (2 * M7 * 4596 * 4598) * (p2 ^ a2 * p3 ^ a3) < (S7 * 4597 * 4599) * (p2 ^ a2 * p3 ^ a3) := by
              calc (2 * M7 * 4596 * 4598) * (p2 ^ a2 * p3 ^ a3)
                  = (2 * (M7 * p2 ^ a2 * p3 ^ a3)) * (4596 * 4598) := by ring
                _ < (S7 * sigmaPE p2 a2 * sigmaPE p3 a3) * (4596 * 4598) :=
                    Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (by decide)
                _ = S7 * ((sigmaPE p2 a2 * (4597 - 1)) * (sigmaPE p3 a3 * (4599 - 1))) := by ring
                _ < S7 * ((p2 ^ a2 * 4597) * (p3 ^ a3 * 4599)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ht2 ht3) hS7_pos
                _ = (S7 * 4597 * 4599) * (p2 ^ a2 * p3 ^ a3) := by ring
            exact not_lt_of_ge hab2 (Nat.lt_of_mul_lt_mul_right hlt)
        have hlim_p2 : M7 * p2 * (p2 + 2) < lim21 := by
          have h2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
          have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
          have hle : M7 * p2 * (p2 + 2) ≤ n := by
            rw [hn_eq]; dsimp only [M8]; exact Nat.mul_le_mul (Nat.mul_le_mul_left M7 h2) h3
          exact lt_of_le_of_lt hle hn_lt
        have hab_p2 : 2 * M7 * (p2 - 1) * (p2 + 1) < S7 * p2 * (p2 + 2) := by
          have ht2 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) hp2_501) (le_refl p2) a2
          have ht3 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp2_501 2)) hp23 a3
          have hlt : (2 * M7 * (p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3) < (S7 * p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by
            calc (2 * M7 * (p2 - 1) * (p2 + 1)) * (p2 ^ a2 * p3 ^ a3)
                = (2 * (M7 * p2 ^ a2 * p3 ^ a3)) * ((p2 - 1) * (p2 + 1)) := by ring
              _ < (S7 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((p2 - 1) * (p2 + 1)) :=
                  Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (Nat.mul_pos (by omega) (Nat.succ_pos _))
              _ = S7 * ((sigmaPE p2 a2 * (p2 - 1)) * (sigmaPE p3 a3 * (p2 + 2 - 1))) := by
                  rw [show p2 + 2 - 1 = p2 + 1 by rfl]; ring
              _ < S7 * ((p2 ^ a2 * p2) * (p3 ^ a3 * (p2 + 2))) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt ht2 ht3) hS7_pos
              _ = (S7 * p2 * (p2 + 2)) * (p2 ^ a2 * p3 ^ a3) := by ring
          exact Nat.lt_of_mul_lt_mul_right hlt
        rw [ha2_eq1]
        exact checkOddPow2_sound hp2_p hp2_odd hp2_501 hlim_p2 hab_p2 11 501
          (by decide) (by decide) hp2_501 (by simpa [show 501 + 2 ^ (11 + 1) = 4597 by decide] using hp2_lt_4597) hodd
  have hM8_lim : M8 * (p2 + 2) < lim21 := by
    have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    exact lt_of_le_of_lt (by rw [hn_eq]; exact Nat.mul_le_mul_left M8 h3) hn_lt
  have hM8_ab : 2 * M8 * (p2 + 1) < S8 * (p2 + 2) := by
    have ht3 := sigmaPE_mul_sub_lt_of_le (le_trans (by decide) (Nat.add_le_add_right hp2_53 2)) hp23 a3
    have hS8_pos : 0 < S8 := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) (by rw [← hsig_eq]; exact hAb_div))
    have hlt : (2 * M8 * (p2 + 1)) * p3 ^ a3 < (S8 * (p2 + 2)) * p3 ^ a3 := by
      calc (2 * M8 * (p2 + 1)) * p3 ^ a3
          = (2 * (M8 * p3 ^ a3)) * (p2 + 1) := by ring
        _ < (S8 * sigmaPE p3 a3) * (p2 + 1) := Nat.mul_lt_mul_of_pos_right (by rw [← hn_eq, ← hsig_eq]; exact hAb_div) (Nat.succ_pos _)
        _ = S8 * (sigmaPE p3 a3 * (p2 + 2 - 1)) := by rw [show p2 + 2 - 1 = p2 + 1 by rfl]; ring
        _ < S8 * (p3 ^ a3 * (p2 + 2)) := Nat.mul_lt_mul_of_pos_left ht3 hS8_pos
        _ = (S8 * (p2 + 2)) * p3 ^ a3 := by ring
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hbsp2 : badSmall (sigmaPE p2 a2) = false := hbad _ ⟨S7 * sigmaPE p3 a3, by rw [hsig_eq]; dsimp only [S8]; ring⟩
  have hbs8  : badSmall S8 = false := hbad S8 ⟨sigmaPE p3 a3, hsig_eq⟩
  have hckD : checkOneD M8 S8 p2 2 = true ∧ checkOneD M8 S8 p2 10 = true := by
    unfold checkM8 at hck8
    change (if lim21 ≤ M8 * (p2 + 2) then true
      else if badSmall (sigmaPE p2 a2) then true
      else if 2 * M8 ≤ S8 then true
      else if badSmall S8 then true
      else if S8 * (p2 + 2) ≤ 2 * M8 * (p2 + 1) then true
      else checkOneD M8 S8 p2 2 && checkOneD M8 S8 p2 10) = true at hck8
    have hnl : ¬ lim21 ≤ M8 * (p2 + 2) := not_le_of_gt hM8_lim
    have hnd : ¬ 2 * M8 ≤ S8 := not_le_of_gt hM8_def
    have hna : ¬ S8 * (p2 + 2) ≤ 2 * M8 * (p2 + 1) := not_le_of_gt hM8_ab
    simp only [hnl, hbsp2, hnd, hbs8, hna, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck8
    exact hck8
  have hM8p3_def : 2 ≤ a3 → S8 * (p3 + 1) < 2 * (M8 * p3) := fun ha3_ge2 => by
    set L9 : List (ℕ × ℕ) := [(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (43, e43), (p1, a1), (p2, a2), (p3, 1)]
    set m9 := (L9.map fun (p, k) => p ^ k).prod
    have hm9_eq : m9 = M8 * p3 := by dsimp only [m9, L9, M8, M7, M6]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm9_pos : 0 < m9 := by
      rw [hm9_eq]; dsimp only [M8, M7, M6]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)) hp3_p.pos
    have ha3_eq : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by
      have hsub1 : a3 = (a3 - 1) + 1 := (Nat.sub_add_cancel ha3_pos).symm
      conv_lhs => rw [hsub1, pow_succ']
    have hp3_sub_gt1 : 1 < p3 ^ (a3 - 1) := by
      have h1 : 1 ≤ a3 - 1 := Nat.le_sub_of_add_le ha3_ge2
      exact Nat.lt_of_lt_of_le (by decide) (le_trans hp3_59 (by simpa using Nat.pow_le_pow_right hp3_p.pos h1))
    have hm9_mem : m9 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p3 ^ (a3 - 1), by rw [hn_eq, hm9_eq, ha3_eq]; ring⟩, ?_⟩
      rw [hn_eq, show M8 * p3 ^ a3 = m9 * p3 ^ (a3 - 1) by rw [hm9_eq, ha3_eq]; ring]
      exact lt_mul_of_one_lt_right hm9_pos hp3_sub_gt1
    have hm9_d := hdef m9 hm9_mem
    have hm9_split : ∑ d ∈ m9.divisors, d = (∑ d ∈ m9.properDivisors, d) + m9 := by
      rw [← Nat.insert_self_properDivisors hm9_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm9_sig : ∑ d ∈ m9.divisors, d = S8 * (p3 + 1) := by
      have hp1_lt_p2 : p1 < p2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12
      have hp2_lt_p3 : p2 < p3 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp23
      have hp1_lt_p3 : p1 < p3 := lt_trans hp1_lt_p2 hp2_lt_p3
      have hpw9 : L9.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L9]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
          · exact Nat.lt_of_lt_of_le (by decide) hp3_59
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
          · exact Nat.lt_of_lt_of_le (by decide) hp3_59
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
          · exact Nat.lt_of_lt_of_le (by decide) hp3_59
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
          · exact Nat.lt_of_lt_of_le (by decide) hp3_59
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
          · exact Nat.lt_of_lt_of_le (by decide) hp3_59
        · intro x hx; rcases hx with rfl|rfl|rfl
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
          · exact Nat.lt_of_lt_of_le (by decide) hp3_59
        · intro x hx; rcases hx with rfl|rfl
          · exact hp1_lt_p2
          · exact hp1_lt_p3
        · intro x hx; subst hx; exact hp2_lt_p3
        · intro _ hx; exact False.elim hx
      have hpr9 : ∀ x ∈ L9, x.1.Prime := by
        intro x hx; simp only [L9, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
        · exact hp2_p
        · exact hp3_p
      have h := sum_divisors_pair_list L9 hpw9 hpr9
      change ∑ d ∈ m9.divisors, d = _ at h
      rw [h]; dsimp only [L9, S8, S7, S6]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 1 = 4 := by decide
      have hp3s : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
      rw [h3s, hp3s]; ring
    rw [← hm9_sig, ← hm9_eq, hm9_split, two_mul]; exact Nat.add_lt_add_right hm9_d m9
  have hlin : S8 * sigmaPE p3 a3 = 2 * M8 * p3 ^ a3 + Δ := by
    rw [← hsig_eq, hsig_d, hn_eq]; ring
  rcases hDel_val with hd | hd
  · rw [hd] at hlin
    exact checkOneD_sound (le_trans (by decide) hp3_59) hp23 ha3_pos ha3_hi hM8_def hM8p3_def
      (by rw [← hn_eq]; exact hn_lt) hlin (by decide) hckD.1
  · rw [hd] at hlin
    exact checkOneD_sound (le_trans (by decide) hp3_59) hp23 ha3_pos ha3_hi hM8_def hM8p3_def
      (by rw [← hn_eq]; exact hn_lt) hlin (by decide) hckD.2

private lemma prime_ge_47 {p : ℕ} (hp : p.Prime) (h : 45 ≤ p) : 47 ≤ p := by
  by_contra hlt; have : p < 47 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_53 {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) : 53 ≤ p := by
  by_contra hlt; have : p < 53 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_59 {p : ℕ} (hp : p.Prime) (h : 55 ≤ p) : 59 ≤ p := by
  by_contra hlt; have : p < 59 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hdef
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e13⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e23⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h4 with ⟨⟨x5, e41⟩, xs5, hx5, h5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h5 with ⟨⟨x6, e43⟩, xs6, hx6, h6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h6 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 1 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 5 := hx2.2.1.symm
  have he5_lo : 2 ≤ e5 := hx2.2.2.1
  have hx3_eq : x3 = 13 := hx3.2.1.symm
  have he13_lo : 1 ≤ e13 := hx3.2.2.1
  have hx4_eq : x4 = 23 := hx4.2.1.symm
  have he23_lo : 1 ≤ e23 := hx4.2.2.1
  have hx5_eq : x5 = 41 := hx5.2.1.symm
  have he41_lo : 1 ≤ e41 := hx5.2.2.1
  have hx6_eq : x6 = 43 := hx6.2.1.symm
  have he43_lo : 1 ≤ e43 := hx6.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst hx3_eq; subst hx4_eq; subst hx5_eq; subst hx6_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_45, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩ := htail
  have hp1_47 : 47 ≤ p1 := prime_ge_47 hp1_p hp1_45
  have hp2_53 : 53 ≤ p2 := prime_ge_53 hp2_p (le_trans (Nat.add_le_add_right hp1_47 2) hp12)
  have hp3_59 : 59 ≤ p3 := prime_ge_59 hp3_p (le_trans (Nat.add_le_add_right hp2_53 2) hp23)
  have hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 1 = 4 := by decide
    rw [h3s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by decide) (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
      (pow_pos hp3_p.pos _)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    rw [hsplit, two_mul]
    exact Nat.add_lt_add_right hAb n
  obtain ⟨hp1_hi, hDel_lt⟩ :=
    tail_bounds_general hp1_47 hp2_53 hp3_59 hp12 hp23 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  have h5e  : 25 ≤ 5 ^ e5   := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 5) he5_lo)
  have h13e : 13 ≤ 13 ^ e13 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he13_lo
  have h23e : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he23_lo
  have h41e : 41 ≤ 41 ^ e41 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 41) he41_lo
  have h43e : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo
  have hp1a1 : 47 ≤ p1 ^ a1 := le_trans hp1_47 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
  have hp2a1 : 53 ≤ p2 ^ a2 := le_trans hp2_53 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
  have hp3a1 : 59 ≤ p3 ^ a3 := le_trans hp3_59 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
  have hp2_size_hi : p2 < 733598 := by
    by_contra hge
    have hp2' : 733598 ≤ p2 ^ a2 := le_trans (Nat.le_of_not_lt hge) (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have hp3' : 733600 ≤ p3 ^ a3 := le_trans (le_trans (Nat.add_le_add_right (Nat.le_of_not_lt hge) 2) hp23)
      (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h13e) h23e) h41e) h43e) hp1a1) hp2') hp3')
    exact not_lt_of_ge hbig hn_lt
  have hp3_size_hi : p3 < 10154101691 := by
    by_contra hge
    have hp3' : 10154101691 ≤ p3 ^ a3 := le_trans (Nat.le_of_not_lt hge) (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have hbig : lim21 ≤ n := by
      rw [hn_eq]; dsimp only [lim21]
      exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5e) h13e) h23e) h41e) h43e) hp1a1) hp2a1) hp3')
    exact not_lt_of_ge hbig hn_lt
  have hM8_def : 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) := by
    let L8 : List (ℕ × ℕ) := [(3, 1), (5, e5), (13, e13), (23, e23), (41, e41), (43, e43), (p1, a1), (p2, a2)]
    let m8 := (L8.map fun (p, k) => p ^ k).prod
    have hm8_eq : m8 = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 := by
      dsimp only [m8, L8]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm8_pos : 0 < m8 := by
      rw [hm8_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)
    have hm8_mem : m8 ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p3 ^ a3, by rw [hn_eq, hm8_eq]⟩, ?_⟩
      rw [hn_eq, ← hm8_eq]
      exact lt_mul_of_one_lt_right hm8_pos (Nat.lt_of_lt_of_le (by decide) hp3a1)
    have hm8_d := hdef m8 hm8_mem
    have hm8_split : ∑ d ∈ m8.divisors, d = (∑ d ∈ m8.properDivisors, d) + m8 := by
      rw [← Nat.insert_self_properDivisors hm8_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
    have hm8_sig : ∑ d ∈ m8.divisors, d =
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
          sigmaPE p1 a1 * sigmaPE p2 a2 := by
      have hp1_lt_p2 : p1 < p2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12
      have hpw8 : L8.Pairwise (fun a b => a.1 < b.1) := by
        dsimp only [L8]
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
        · intro x hx; rcases hx with rfl|rfl|rfl|rfl
          · dsimp only; decide
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
        · intro x hx; rcases hx with rfl|rfl|rfl
          · dsimp only; decide
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
        · intro x hx; rcases hx with rfl|rfl
          · exact Nat.lt_of_lt_of_le (by decide) hp1_47
          · exact Nat.lt_of_lt_of_le (by decide) hp2_53
        · intro x hx; subst hx; exact hp1_lt_p2
        · intro _ hx; exact False.elim hx
      have hpr8 : ∀ x ∈ L8, x.1.Prime := by
        intro x hx; simp only [L8, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact hp1_p
        · exact hp2_p
      have h := sum_divisors_pair_list L8 hpw8 hpr8
      change ∑ d ∈ m8.divisors, d = _ at h
      rw [h]; dsimp only [L8]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3s : sigmaPE 3 1 = 4 := by decide
      rw [h3s]; ring
    rw [← hm8_sig, ← hm8_eq, hm8_split, two_mul]; exact Nat.add_lt_add_right hm8_d m8
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hsig_d : ∑ d ∈ n.divisors, d = 2 * n + Δ := by
    have hsub := Nat.sub_add_cancel (Nat.le_of_lt hAb_div)
    change Δ + 2 * n = _ at hsub; rw [add_comm] at hsub; exact hsub.symm
  by_cases h51 : 51 ≤ Δ
  · obtain ⟨T, hT, hs⟩ := case_large_delta he5_lo he13_lo he23_lo he41_lo he43_lo ha1_pos ha2_pos ha3_pos
      hp1_p hp2_p hp3_p hp1_47 hp1_hi hp2_53 hp2_size_hi hp3_59 hp3_size_hi hp12 hp23 hn_eq hn_lt hM8_def
      (by rw [← hsig_eq]; exact hsig_d) hDel_lt h51
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)
  · have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((((((by decide : Odd 3).mul ((by decide : Odd 5).pow)).mul
        ((by decide : Odd 13).pow)).mul ((by decide : Odd 23).pow)).mul
        ((by decide : Odd 41).pow)).mul ((by decide : Odd 43).pow)).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow
    have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact ⟨sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    have hΔ_pos : 0 < Δ := Nat.sub_pos_of_lt hAb_div
    have hΔ_mod4 : Δ % 4 = 2 := by
      rcases hn_odd with ⟨kn, hkn⟩; rcases h4_sig with ⟨ks, hks⟩
      have heq : 4 * ks = 2 * (2 * kn + 1) + Δ := by rw [← hks, ← hkn]; exact hsig_d
      omega
    have h224_dvd : 22425 ∣ n := by
      have h5d : 25 ∣ 5 ^ e5 := by
        have : e5 = (e5 - 2) + 2 := (Nat.sub_add_cancel he5_lo).symm
        exact ⟨5 ^ (e5 - 2), by (conv_lhs => rw [this, pow_add]); ring⟩
      rcases h5d with ⟨k5, hk5⟩
      rcases dvd_pow_self 13 (Nat.ne_of_gt he13_lo) with ⟨k13, hk13⟩
      rcases dvd_pow_self 23 (Nat.ne_of_gt he23_lo) with ⟨k23, hk23⟩
      exact ⟨k5 * k13 * k23 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3,
        by rw [hn_eq, hk5, hk13, hk23]; ring⟩
    have hΔ_cases : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 22 ∨
        Δ = 26 ∨ Δ = 30 ∨ Δ = 34 ∨ Δ = 38 ∨ Δ = 42 ∨ Δ = 46 ∨ Δ = 50 := by omega
    rcases hΔ_cases with h2 | h6 | h10 | h14 | h18 | h22 | h26 | h30 | h34 | h38 | h42 | h46 | h50
    · exact case_small_2_10 he5_lo he13_lo he23_lo he41_lo he43_lo ha1_pos ha2_pos ha3_pos
        hp1_p hp2_p hp2_odd hp3_p hp1_47 hp1_hi hp2_53 hp3_59 hp12 hp23 hn_eq hsig_eq hn_lt hAb_div hsig_d (Or.inl h2) hdef h224_dvd hM8_def
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [1, 5] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h6]; decide))
    · exact case_small_2_10 he5_lo he13_lo he23_lo he41_lo he43_lo ha1_pos ha2_pos ha3_pos
        hp1_p hp2_p hp2_odd hp3_p hp1_47 hp1_hi hp2_53 hp3_59 hp12 hp23 hn_eq hsig_eq hn_lt hAb_div hsig_d (Or.inr h10) hdef h224_dvd hM8_def
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [1, 13] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h14]; decide))
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [5, 13] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h18]; decide))
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [1, 3, 5, 13] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h22]; decide))
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [3, 23] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h26]; decide))
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [5, 25] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h30]; decide))
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [1, 3, 5, 25] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h34]; decide))
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [13, 25] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h38]; decide))
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [1, 3, 13, 25] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h42]; decide))
    · obtain ⟨T, hT, hs⟩ := rep_22425 hn_pos h224_dvd [3, 5, 13, 25] (by decide) (by decide)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT (by change ∑ d ∈ T, d = Δ; rw [hs, h46]; decide))
    · -- Δ = 50 = 1 + 3 + 5 + 41
      have h3_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 22425) h224_dvd
      have h5_n : 5 ∣ n := dvd_trans (by decide : 5 ∣ 22425) h224_dvd
      have h41_n : 41 ∣ n := by
        rcases dvd_pow_self 41 (Nat.ne_of_gt he41_lo) with ⟨k, hk⟩
        exact ⟨3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * k * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq, hk]; ring⟩
      have hn_gt41 : 41 < n := lt_of_lt_of_le (by decide : 41 < 22425) (Nat.le_of_dvd hn_pos h224_dvd)
      have hT : ({1, 3, 5, 41} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, lt_trans (by decide) hn_gt41⟩
        · exact Nat.mem_properDivisors.mpr ⟨h3_n, lt_trans (by decide) hn_gt41⟩
        · exact Nat.mem_properDivisors.mpr ⟨h5_n, lt_trans (by decide) hn_gt41⟩
        · exact Nat.mem_properDivisors.mpr ⟨h41_n, hn_gt41⟩
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT
        (by change ∑ d ∈ ({1, 3, 5, 41} : Finset ℕ), d = Δ; rw [h50]; decide))

end Erdos470Box45P13P41P43H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  Erdos470Box45P13P41P43H2.h2_proof
