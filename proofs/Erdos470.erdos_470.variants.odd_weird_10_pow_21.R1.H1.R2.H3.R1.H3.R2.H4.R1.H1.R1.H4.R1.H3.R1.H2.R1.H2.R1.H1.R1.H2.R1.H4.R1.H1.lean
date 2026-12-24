import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1
-- Credit: @bdolan02
-- Erdos Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (blob f3c7a9c08ff0442c633828ca778bfc6954c4ee4f, extending the Erdos #470 box-closure framework);
-- single-branch pure symbolic interval-coverage proof (zero enumeration) adapting @bdolan02's checked cutoff-451 3^2*5*7=315 four-tail tripled-L2 framework, using m4.properDivisors and n < 10^21 for the fifth prime lift p4 < 110000000.

/-!
# Box Closure (`3^2, 5^1, 7^1, 401^(>=1)` and Four Primes `>= 403`) for Erdos #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1`:
no odd weird `n < 10^21` with prime-power factorization
`[(3, 2), (5, 1), (7, 1), (401, e), (p1, a1), (p2, a2), (p3, a3), (p4, a4)]`
and odd primes `403 <= p1 < p2 < p3 < p4` exists.

## Proof structure (pure symbolic coverage, zero DFS)
1. **Abundance bounds on tail primes, excess, and `p4 < 110000000`:**
   From `403 <= p1 < p2 < p3 < p4` prime, we obtain `409 <= p1`, `419 <= p2`, `421 <= p3`, and `431 <= p4`.
   With `3^2 * 5 * 7 = 315` and `sigma(315) = 624`, multiplicative abundance `2 * n < sigma(n)` forces
   `p1 < 564`, `p2 < 648`, `p3 < 895`, and `202 * Delta(n) < n`. From `n < 10^21`,
   `315 * 401 * 409 * 419 * 421 * p4 <= n < 10^21` gives `p4 < 110000000`.
2. **Congruence on excess:**
   `Delta(n) = 6 (mod 12)` resolves `3 <= Delta(n) <= 306` via `D315` and leaves `318 <= Delta(n)`.
3. **Seed coverage and 58-divisor full-`315` tripled-`L2` chain inside `m0 = 315 * 401 * p1 * p2`:**
   Because `18 <= p2 - 401 <= 246 <= 304`, `insert p2 (insert 401 D315)` covers `[318, p2 + 621]`.
   Shifting by `p1` (`p1 + 318 <= 881 <= 1041 <= p2 + 622`, resolving gap `1122`) and extending by `L1` and
   full tripled `L2` reaches `U0 = 1872 * 401 * p1 >= 3.07 * 10^8` with `315 * 647 <= 202 * 1872` (`1.86x` margin).
4. **Five multiplicative lifts across `401^(e-1)`, `p1^(a1-1)`, `p2^(a2-1)`, `p3^a3`, `p4^a4`:**
   - Lift 1 (`401`): `insert p2 D315` for `p2 < 620` (`718 <= 725`) or `insert p2 (insert p1 D315)` for `620 <= p2`.
   - Lift 2 (`p1`): `insert p2 (insert 401 D315)` (`880 <= 1040`).
   - Lift 3 (`p2`): `insert p1 (insert 401 D315)` for `413 <= p1` (`964 <= 1034`) or
     `insert (5 * p1) (insert (5 * 401) D315)` for `p1 < 413` (`2654 <= 2666`).
   - Lift 4 (`p3 < 895`): `m0.properDivisors` (`U0 >= 3.07 * 10^8 >> 284610`).
   - Lift 5 (`p4 < 110000000`): `m4.properDivisors` directly, since `U4 >= U0 * 421 >= 1.29 * 10^11`,
     giving `318 + p4 * 318 < 3.50 * 10^10 <= U4` (`3.70x` margin).
-/

namespace Erdos470Box315Cut403H1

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
    (624 * sigmaPE 401 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (315 * 400 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
    (315 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (624 * 401 * b1 * b2 * b3 * b4) := by
  have he := sigmaPE_mul_sub_lt_of_le (b := 401) (by decide) le_rfl e
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have ht4 := sigmaPE_mul_sub_lt_of_le hb4 h4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt he ht1) ht2) ht3) ht4
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 624 * 315)
  calc (624 * sigmaPE 401 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (315 * 400 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
      = (624 * 315) * (((((sigmaPE 401 e * 400) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (624 * 315) * (((((401 ^ e * 401) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hsc
    _ = (315 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (624 * 401 * b1 * b2 * b3 * b4) := by ring

private lemma tail_bounds_of_abundant {e p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_409 : 409 ≤ p1) (hp2_419 : 419 ≤ p2) (hp3_421 : 421 ≤ p3) (hp4_431 : 431 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (315 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      624 * sigmaPE 401 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 564 ∧ p2 < 648 ∧ p3 < 895 ∧
    202 * (624 * sigmaPE 401 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (315 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) <
      315 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
  set n := 315 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sn := 624 * sigmaPE 401 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 564) (b2 := 566) (b3 := 568) (b4 := 570)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    have hconst : 624 * 401 * 564 * 566 * 568 * 570 ≤ 2 * (315 * 400 * 563 * 565 * 567 * 569) := by norm_num
    have hlt : sn * (315 * 400 * 563 * 565 * 567 * 569) < (2 * n) * (315 * 400 * 563 * 565 * 567 * 569) := by
      calc sn * (315 * 400 * 563 * 565 * 567 * 569)
          < n * (624 * 401 * 564 * 566 * 568 * 570) := hprod
        _ ≤ n * (2 * (315 * 400 * 563 * 565 * 567 * 569)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 400 * 563 * 565 * 567 * 569) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 409) (b2 := 648) (b3 := 650) (b4 := 652)
      (by decide) (by decide) (by decide) (by decide) hp1_409 (by omega) (by omega) (by omega)
    have hconst : 624 * 401 * 409 * 648 * 650 * 652 ≤ 2 * (315 * 400 * 408 * 647 * 649 * 651) := by norm_num
    have hlt : sn * (315 * 400 * 408 * 647 * 649 * 651) < (2 * n) * (315 * 400 * 408 * 647 * 649 * 651) := by
      calc sn * (315 * 400 * 408 * 647 * 649 * 651)
          < n * (624 * 401 * 409 * 648 * 650 * 652) := hprod
        _ ≤ n * (2 * (315 * 400 * 408 * 647 * 649 * 651)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 400 * 408 * 647 * 649 * 651) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 409) (b2 := 419) (b3 := 895) (b4 := 897)
      (by decide) (by decide) (by decide) (by decide) hp1_409 hp2_419 (by omega) (by omega)
    have hconst : 624 * 401 * 409 * 419 * 895 * 897 ≤ 2 * (315 * 400 * 408 * 418 * 894 * 896) := by norm_num
    have hlt : sn * (315 * 400 * 408 * 418 * 894 * 896) < (2 * n) * (315 * 400 * 408 * 418 * 894 * 896) := by
      calc sn * (315 * 400 * 408 * 418 * 894 * 896)
          < n * (624 * 401 * 409 * 419 * 895 * 897) := hprod
        _ ≤ n * (2 * (315 * 400 * 408 * 418 * 894 * 896)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (315 * 400 * 408 * 418 * 894 * 896) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2)
      (p3 := p3) (a3 := a3) (p4 := p4) (a4 := a4)
      (b1 := 409) (b2 := 419) (b3 := 421) (b4 := 431)
      (by decide) (by decide) (by decide) (by decide) hp1_409 hp2_419 hp3_421 hp4_431
    have hconst : 202 * (624 * 401 * 409 * 419 * 421 * 431) ≤
        405 * (315 * 400 * 408 * 418 * 420 * 430) := by norm_num
    have hlt : (202 * sn) * (315 * 400 * 408 * 418 * 420 * 430) <
        (405 * n) * (315 * 400 * 408 * 418 * 420 * 430) := by
      calc (202 * sn) * (315 * 400 * 408 * 418 * 420 * 430)
          = 202 * (sn * (315 * 400 * 408 * 418 * 420 * 430)) := by ring
        _ < 202 * (n * (624 * 401 * 409 * 419 * 421 * 431)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (202 * (624 * 401 * 409 * 419 * 421 * 431)) := by ring
        _ ≤ n * (405 * (315 * 400 * 408 * 418 * 420 * 430)) := Nat.mul_le_mul_left n hconst
        _ = (405 * n) * (315 * 400 * 408 * 418 * 420 * 430) := by ring
    have h202 := Nat.lt_of_mul_lt_mul_right hlt
    omega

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

/- ### Part 3: Base `315.divisors`, shifted cofactor blocks, and 58-divisor symbolic chain -/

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

private lemma shift_one_D315 {a : ℕ} {S : Finset ℕ} (ha : 315 < a)
    (haS : a ∈ S) (hDS : D315 ⊆ S) {T : Finset ℕ} (hT : T ⊆ D315) :
    insert a T ⊆ S ∧ ∑ d ∈ insert a T, d = a + ∑ d ∈ T, d := by
  refine ⟨Finset.insert_subset haS (Finset.Subset.trans hT hDS), ?_⟩
  rw [Finset.sum_insert (fun h => not_mem_D315_of_gt ha (hT h))]

private lemma cov_one_shift {p : ℕ} (hp_lo : 419 ≤ p) (hp_hi : p < 620) :
    ∀ t, 318 ≤ t → t ≤ p + 306 → ∃ T ⊆ insert p D315, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases h1 : t ≤ 621
  · obtain ⟨T, hT, hs⟩ := D315_cov_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert _ _), hs⟩
  · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - p) (by omega) (by omega)
    obtain ⟨hsub, hsum⟩ := shift_one_D315 (by omega : 315 < p)
      (Finset.mem_insert_self ..) (Finset.subset_insert _ _) hT
    exact ⟨insert p T, hsub, by omega⟩

private lemma cov_two_mult {x y : ℕ} (hx : 315 < x)
    (hgap_lo : x + 12 ≤ y) (hgap_hi : y ≤ x + 304) :
    ∀ t, x + 3 ≤ t → t ≤ y + 621 → ∃ T ⊆ insert y (insert x D315), ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  set B := insert y (insert x D315)
  have hxB : x ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hyB : y ∈ B := Finset.mem_insert_self ..
  have hDB : D315 ⊆ B := Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  by_cases h1 : t ≤ x + 306
  · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - x) (by omega) (by omega)
    obtain ⟨hsub, hsum⟩ := shift_one_D315 hx hxB hDB hT
    exact ⟨insert x T, hsub, by omega⟩
  · by_cases h2 : t ≤ y + 306
    · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - y) (by omega) (by omega)
      obtain ⟨hsub, hsum⟩ := shift_one_D315 (by omega : 315 < y) hyB hDB hT
      exact ⟨insert y T, hsub, by omega⟩
    · by_cases h3 : t ≤ x + 621
      · obtain ⟨T, hT, hs⟩ := D315_cov_hi (t - x) (by omega) (by omega)
        obtain ⟨hsub, hsum⟩ := shift_one_D315 hx hxB hDB hT
        exact ⟨insert x T, hsub, by omega⟩
      · obtain ⟨T, hT, hs⟩ := D315_cov_hi (t - y) (by omega) (by omega)
        obtain ⟨hsub, hsum⟩ := shift_one_D315 (by omega : 315 < y) hyB hDB hT
        exact ⟨insert y T, hsub, by omega⟩

private lemma cov_401_y {y : ℕ} (hy_lo : 413 ≤ y) (hy_hi : y < 648) :
    ∀ t, 318 ≤ t → t ≤ y + 621 → ∃ T ⊆ insert y (insert 401 D315), ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases h1 : t ≤ 621
  · obtain ⟨T, hT, hs⟩ := D315_cov_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)), hs⟩
  · exact cov_two_mult (x := 401) (y := y) (by decide) (by omega) (by omega) t (by omega) ht2

private lemma cov_seed_401_p1_p2 {p1 p2 : ℕ}
    (hp1_lo : 409 ≤ p1) (hp1_hi : p1 < 564)
    (hp2_lo : 419 ≤ p2) (hp2_hi : p2 < 648) (hp12 : p1 < p2) :
    ∀ t, 318 ≤ t → t ≤ 401 + p1 + p2 + 306 →
      ∃ T ⊆ insert p2 (insert p1 (insert 401 D315)), ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  set S := insert p2 (insert p1 (insert 401 D315))
  have hB_sub : insert p2 (insert 401 D315) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hd
    · simp [S]
    · simp [S]
    · simp [S, hd]
  by_cases h1 : t ≤ p2 + 621
  · obtain ⟨T, hT, hs⟩ := cov_401_y (by omega) hp2_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT hB_sub, hs⟩
  · by_cases h2 : t ≤ p1 + p2 + 621
    · obtain ⟨T, hT, hs⟩ := cov_401_y (by omega) hp2_hi (t - p1) (by omega) (by omega)
      have hp1_n : p1 ∉ T := fun h => by
        have hmem := hT h
        simp only [Finset.mem_insert] at hmem
        rcases hmem with rfl | rfl | hd
        · omega
        · omega
        · have := (mem_D315_dvd_le hd).2; omega
      refine ⟨insert p1 T, Finset.insert_subset (by simp [S]) (Finset.Subset.trans hT hB_sub), ?_⟩
      rw [Finset.sum_insert hp1_n, hs]; omega
    · obtain ⟨T, hT, hs⟩ := D315_cov_lo (t - (401 + p1 + p2)) (by omega) (by omega)
      have h401_n : 401 ∉ T := fun h => not_mem_D315_of_gt (by decide) (hT h)
      have hp1_n : p1 ∉ insert 401 T := fun h => by
        rcases Finset.mem_insert.mp h with h1' | h2'
        · omega
        · exact not_mem_D315_of_gt (by omega) (hT h2')
      have hp2_n : p2 ∉ insert p1 (insert 401 T) := fun h => by
        rcases Finset.mem_insert.mp h with h1' | h2'
        · omega
        · rcases Finset.mem_insert.mp h2' with h3' | h4'
          · omega
          · exact not_mem_D315_of_gt (by omega) (hT h4')
      refine ⟨insert p2 (insert p1 (insert 401 T)),
        Finset.insert_subset_insert p2 (Finset.insert_subset_insert p1 (Finset.insert_subset_insert 401 hT)), ?_⟩
      rw [Finset.sum_insert hp2_n, Finset.sum_insert hp1_n, Finset.sum_insert h401_n, hs]
      omega

private def dRest315 : List ℕ :=
  [3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def dAll315 : List ℕ :=
  [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def L1 (p1 : ℕ) : List ℕ :=
  dRest315.flatMap (fun d => [401 * d, p1 * d])

private def L2 (p1 p2 : ℕ) : List ℕ :=
  dAll315.flatMap (fun d => [401 * p1 * d, 401 * p2 * d, p1 * p2 * d])

private lemma L1_sum (p1 : ℕ) : (L1 p1).sum = 623 * 401 + 623 * p1 := by
  simp only [L1, dRest315, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

private lemma L2_sum (p1 p2 : ℕ) :
    (L2 p1 p2).sum = 624 * (401 * p1) + 624 * (401 * p2) + 624 * (p1 * p2) := by
  simp only [L2, dAll315, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

private lemma flatMap_pair_nodup {a b : ℕ} {D : List ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hnd : D.Nodup)
    (hdisj : ∀ d1 ∈ D, ∀ d2 ∈ D, a * d1 ≠ b * d2) :
    (D.flatMap (fun d => [a * d, b * d])).Nodup := by
  have haux : ∀ L : List ℕ, L.Nodup → (∀ d ∈ L, d ∈ D) →
      (L.flatMap (fun d => [a * d, b * d])).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons d rest ih =>
      intro hLnd hsub
      rw [List.nodup_cons] at hLnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hd_mem : d ∈ D := hsub d (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, x ∈ D := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, ?_, ih hLnd.2 hrest_sub⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hdisj d hd_mem d hd_mem heq
        · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
          rcases hm3 with heq | heq
          · have : d = d' := Nat.eq_of_mul_eq_mul_left ha_pos heq
            subst this; exact hLnd.1 hd'
          · exact hdisj d hd_mem d' (hrest_sub d' hd') heq
      · intro hm2
        rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
        rcases hm3 with heq | heq
        · exact hdisj d' (hrest_sub d' hd') d hd_mem heq.symm
        · have : d = d' := Nat.eq_of_mul_eq_mul_left hb_pos heq
          subst this; exact hLnd.1 hd'
  exact haux D hnd (fun _ h => h)

private lemma flatMap_triple_nodup {a b c : ℕ} {D : List ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c) (hnd : D.Nodup)
    (hab : ∀ d1 ∈ D, ∀ d2 ∈ D, a * d1 ≠ b * d2)
    (hac : ∀ d1 ∈ D, ∀ d2 ∈ D, a * d1 ≠ c * d2)
    (hbc : ∀ d1 ∈ D, ∀ d2 ∈ D, b * d1 ≠ c * d2) :
    (D.flatMap (fun d => [a * d, b * d, c * d])).Nodup := by
  have haux : ∀ L : List ℕ, L.Nodup → (∀ d ∈ L, d ∈ D) →
      (L.flatMap (fun d => [a * d, b * d, c * d])).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons d rest ih =>
      intro hLnd hsub
      rw [List.nodup_cons] at hLnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hd_mem : d ∈ D := hsub d (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, x ∈ D := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, ?_, ?_, ih hLnd.2 hrest_sub⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm1
        · exact hab d hd_mem d hd_mem heq
        · rcases List.mem_cons.mp hm1 with heq | hm2
          · exact hac d hd_mem d hd_mem heq
          · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
            rcases hm3 with heq | heq | heq
            · have : d = d' := Nat.eq_of_mul_eq_mul_left ha_pos heq
              subst this; exact hLnd.1 hd'
            · exact hab d hd_mem d' (hrest_sub d' hd') heq
            · exact hac d hd_mem d' (hrest_sub d' hd') heq
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hbc d hd_mem d hd_mem heq
        · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
          rcases hm3 with heq | heq | heq
          · exact hab d' (hrest_sub d' hd') d hd_mem heq.symm
          · have : d = d' := Nat.eq_of_mul_eq_mul_left hb_pos heq
            subst this; exact hLnd.1 hd'
          · exact hbc d hd_mem d' (hrest_sub d' hd') heq
      · intro hm2
        rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
        rcases hm3 with heq | heq | heq
        · exact hac d' (hrest_sub d' hd') d hd_mem heq.symm
        · exact hbc d' (hrest_sub d' hd') d hd_mem heq.symm
        · have : d = d' := Nat.eq_of_mul_eq_mul_left hc_pos heq
          subst this; exact hLnd.1 hd'
  exact haux D hnd (fun _ h => h)

private lemma L1_nodup {p1 : ℕ} (hp1_p : p1.Prime) (hp1_409 : 409 ≤ p1) : (L1 p1).Nodup := by
  apply flatMap_pair_nodup (by decide : 0 < 401) (by omega : 0 < p1) (by decide : dRest315.Nodup)
  intro d1 hd1 d2 _ heq
  have hd1_le : d1 ≤ 315 := by
    have hall : dRest315.all (fun x => decide (x ≤ 315)) = true := by decide
    simpa using List.all_eq_true.mp hall d1 hd1
  have hd1_pos : 0 < d1 := by
    have hall : dRest315.all (fun x => decide (0 < x)) = true := by decide
    simpa using List.all_eq_true.mp hall d1 hd1
  have hp1_dvd : p1 ∣ 401 * d1 := ⟨d2, heq⟩
  rcases hp1_p.dvd_mul.mp hp1_dvd with h401 | hd
  · have := Nat.le_of_dvd (by decide) h401; omega
  · have := Nat.le_of_dvd hd1_pos hd; omega

private lemma L2_nodup {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_lo : 409 ≤ p1) (hp12 : p1 < p2) : (L2 p1 p2).Nodup := by
  have hdAll_bd : ∀ d ∈ dAll315, 0 < d ∧ d ≤ 315 := by
    intro d hd
    have hall : dAll315.all (fun x => decide (0 < x) && decide (x ≤ 315)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  apply flatMap_triple_nodup (Nat.mul_pos (by decide) (by omega))
    (Nat.mul_pos (by decide) (by omega)) (Nat.mul_pos (by omega) (by omega)) (by decide : dAll315.Nodup)
  · intro d1 hd1 d2 _ heq
    have h1 := hdAll_bd d1 hd1
    have heq' : p1 * d1 = p2 * d2 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 401) (by linarith)
    rcases hp2_p.dvd_mul.mp ⟨d2, heq'⟩ with hp1d | hd
    · have := Nat.le_of_dvd (by omega) hp1d; omega
    · have := Nat.le_of_dvd h1.1 hd; omega
  · intro d1 hd1 d2 _ heq
    have h1 := hdAll_bd d1 hd1
    have heq' : 401 * d1 = p2 * d2 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < p1) (by linarith)
    rcases hp2_p.dvd_mul.mp ⟨d2, heq'⟩ with h401 | hd
    · have := Nat.le_of_dvd (by decide) h401; omega
    · have := Nat.le_of_dvd h1.1 hd; omega
  · intro d1 hd1 d2 _ heq
    have h1 := hdAll_bd d1 hd1
    have heq' : 401 * d1 = p1 * d2 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2) (by linarith)
    rcases hp1_p.dvd_mul.mp ⟨d2, heq'⟩ with h401 | hd
    · have := Nat.le_of_dvd (by decide) h401; omega
    · have := Nat.le_of_dvd h1.1 hd; omega

private lemma L1_lo {p1 : ℕ} (hp1_lo : 409 ≤ p1) : ∀ x ∈ L1 p1, 1203 ≤ x := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hd3 : 3 ≤ d := by
    have hall : dRest315.all (fun y => decide (3 ≤ y)) = true := by decide
    simpa using List.all_eq_true.mp hall d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> nlinarith

private lemma L2_lo {p1 p2 : ℕ} (hp1_lo : 409 ≤ p1) (hp12 : p1 < p2) :
    ∀ x ∈ L2 p1 p2, 164009 ≤ x := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hd1 : 1 ≤ d := by
    have hall : dAll315.all (fun y => decide (1 ≤ y)) = true := by decide
    simpa using List.all_eq_true.mp hall d hd
  have h12 : 164009 ≤ p1 * p2 := by nlinarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> nlinarith

private lemma L1_L2_disj {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_lo : 409 ≤ p1) (hp12 : p1 < p2) :
    ∀ x ∈ L2 p1 p2, x ∉ L1 p1 := by
  intro x hx2 hx1
  rcases List.mem_flatMap.mp hx2 with ⟨d2, hd2, hmem2⟩
  rcases List.mem_flatMap.mp hx1 with ⟨d1, hd1, hmem1⟩
  have hd1_bd : 0 < d1 ∧ d1 ≤ 315 := by
    have hall : dRest315.all (fun y => decide (0 < y) && decide (y ≤ 315)) = true := by decide
    have h1 := List.all_eq_true.mp hall d1 hd1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  have hd2_pos : 1 ≤ d2 := by
    have hall : dAll315.all (fun y => decide (1 ≤ y)) = true := by decide
    simpa using List.all_eq_true.mp hall d2 hd2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
  rcases hmem1 with rfl | rfl
  · rcases hmem2 with heq | heq | heq
    · have : p1 * d2 = d1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 401) (by linarith)
      nlinarith
    · have : p2 * d2 = d1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 401) (by linarith)
      nlinarith
    · have hp1_dvd : p1 ∣ 401 * d1 := ⟨p2 * d2, by linarith⟩
      rcases hp1_p.dvd_mul.mp hp1_dvd with h401 | hd
      · have := Nat.le_of_dvd (by decide) h401; omega
      · have := Nat.le_of_dvd hd1_bd.1 hd; omega
  · rcases hmem2 with heq | heq | heq
    · have : 401 * d2 = d1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p1) (by linarith)
      nlinarith
    · have hp2_dvd : p2 ∣ p1 * d1 := ⟨401 * d2, by linarith⟩
      rcases hp2_p.dvd_mul.mp hp2_dvd with hp1d | hd
      · have := Nat.le_of_dvd (by omega) hp1d; omega
      · have := Nat.le_of_dvd hd1_bd.1 hd; omega
    · have : p2 * d2 = d1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p1) (by linarith)
      nlinarith

private lemma L1_chain {p1 p2 : ℕ} (hp1_lo : 409 ≤ p1) (hp1_hi : p1 < 564) (hp2_lo : 419 ≤ p2) :
    ChainOk 318 (401 + p1 + p2 + 306) (L1 p1) := by
  simp only [L1, dRest315, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, ChainOk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, trivial⟩

private lemma L2_chain {p1 p2 : ℕ}
    (hp1_lo : 409 ≤ p1) (hp1_hi : p1 < 564) (hp2_lo : 419 ≤ p2) (hp2_hi : p2 < 648) (hp12 : p1 < p2) :
    ChainOk 318 (401 + p1 + p2 + 306 + (L1 p1).sum) (L2 p1 p2) := by
  rw [L1_sum]
  set P1 := 401 * p1
  set P2 := 401 * p2
  set P3 := p1 * p2
  have hP12 : P1 ≤ P2 := Nat.mul_le_mul_left 401 (le_of_lt hp12)
  have hP23 : P2 ≤ P3 := Nat.mul_le_mul_right p2 (by omega)
  have hP3_2P1 : P3 ≤ 2 * P1 := by dsimp only [P1, P3]; nlinarith
  have hP3_bd : P3 + 318 ≤ 624 * 401 + 624 * p1 + p2 + 306 := by
    dsimp only [P3]
    have : p1 * p2 ≤ 563 * 647 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hhi_eq : 401 + p1 + p2 + 306 + (623 * 401 + 623 * p1) =
      624 * 401 + 624 * p1 + p2 + 306 := by ring
  rw [hhi_eq]
  have hL2_eq : L2 p1 p2 = dAll315.flatMap (fun d => [P1 * d, P2 * d, P3 * d]) := rfl
  rw [hL2_eq]
  simp only [dAll315, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, ChainOk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

private lemma m0_cover {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_lo : 409 ≤ p1) (hp1_hi : p1 < 564)
    (hp2_lo : 419 ≤ p2) (hp2_hi : p2 < 648) (hp12 : p1 < p2) :
    ∀ t, 318 ≤ t → t ≤ 1872 * 401 * p1 →
      ∃ T ⊆ (315 * 401 * p1 * p2).properDivisors, ∑ d ∈ T, d = t := by
  set S0 : Finset ℕ := insert p2 (insert p1 (insert 401 D315))
  set m0 := 315 * 401 * p1 * p2
  have hS0_cov := cov_seed_401_p1_p2 hp1_lo hp1_hi hp2_lo hp2_hi hp12
  have hL1_disj : ∀ x ∈ L1 p1, x ∉ S0 := by
    intro x hx hxS
    have hlo := L1_lo hp1_lo x hx
    simp only [S0, Finset.mem_insert] at hxS
    rcases hxS with rfl | rfl | rfl | hd
    · omega
    · omega
    · omega
    · have := (mem_D315_dvd_le hd).2; omega
  have hcov1 := cover_extend_list (L1 p1) S0 (401 + p1 + p2 + 306)
    (L1_nodup hp1_p hp1_lo) hL1_disj (L1_chain hp1_lo hp1_hi hp2_lo) hS0_cov
  have hL2_disj : ∀ x ∈ L2 p1 p2, x ∉ S0 ∪ (L1 p1).toFinset := by
    intro x hx hxU
    rcases Finset.mem_union.mp hxU with hxS | hxL1
    · have hlo := L2_lo hp1_lo hp12 x hx
      simp only [S0, Finset.mem_insert] at hxS
      rcases hxS with rfl | rfl | rfl | hd
      · omega
      · omega
      · omega
      · have := (mem_D315_dvd_le hd).2; omega
    · exact L1_L2_disj hp1_p hp2_p hp1_lo hp12 x hx (List.mem_toFinset.mp hxL1)
  have hcov2 := cover_extend_list (L2 p1 p2) (S0 ∪ (L1 p1).toFinset)
    (401 + p1 + p2 + 306 + (L1 p1).sum)
    (L2_nodup hp1_p hp2_p hp1_lo hp12) hL2_disj (L2_chain hp1_lo hp1_hi hp2_lo hp2_hi hp12) hcov1
  have hsub_m0 : (S0 ∪ (L1 p1).toFinset) ∪ (L2 p1 p2).toFinset ⊆ m0.properDivisors := by
    have hm0_gt1 : ∀ x : ℕ, x ∣ 315 * 401 * p1 → x ∈ m0.properDivisors := fun x hx => by
      have hx_le : x ≤ 315 * 401 * p1 := Nat.le_of_dvd (by positivity) hx
      have hx_lt : x < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hx ⟨p2, rfl⟩, hx_lt⟩
    have hm0_gt2 : ∀ x : ℕ, x ∣ 315 * 401 * p2 → x ∈ m0.properDivisors := fun x hx => by
      have hx_le : x ≤ 315 * 401 * p2 := Nat.le_of_dvd (by positivity) hx
      have hx_lt : x < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hx ⟨p1, by dsimp only [m0]; ring⟩, hx_lt⟩
    have hm0_gt3 : ∀ x : ℕ, x ∣ 315 * p1 * p2 → x ∈ m0.properDivisors := fun x hx => by
      have hx_le : x ≤ 315 * p1 * p2 := Nat.le_of_dvd (by positivity) hx
      have hx_lt : x < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hx ⟨401, by dsimp only [m0]; ring⟩, hx_lt⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hxL2
    · rcases Finset.mem_union.mp hx1 with hxS | hxL1
      · simp only [S0, Finset.mem_insert] at hxS
        rcases hxS with rfl | rfl | rfl | hd
        · exact hm0_gt2 x ⟨315 * 401, by ring⟩
        · exact hm0_gt1 x ⟨315 * 401, by ring⟩
        · exact hm0_gt1 401 ⟨315 * p1, by ring⟩
        · exact hm0_gt1 x (dvd_trans (mem_D315_dvd_le hd).1 ⟨401 * p1, by ring⟩)
      · rcases List.mem_flatMap.mp (List.mem_toFinset.mp hxL1) with ⟨d, hd, hmem⟩
        have hd_dvd : d ∣ 315 := by
          have hall : dRest315.all (fun y => decide (315 % y == 0)) = true := by decide
          have h1 := List.all_eq_true.mp hall d hd
          simp only [decide_eq_true_eq, beq_iff_eq] at h1
          exact Nat.dvd_of_mod_eq_zero h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact hm0_gt1 (401 * d) (dvd_trans (mul_dvd_mul_left 401 hd_dvd) ⟨p1, by ring⟩)
        · exact hm0_gt1 (p1 * d) (dvd_trans (mul_dvd_mul_left p1 hd_dvd) ⟨401, by ring⟩)
    · rcases List.mem_flatMap.mp (List.mem_toFinset.mp hxL2) with ⟨d, hd, hmem⟩
      have hd_dvd : d ∣ 315 := by
        have hall : dAll315.all (fun y => decide (315 % y == 0)) = true := by decide
        have h1 := List.all_eq_true.mp hall d hd
        simp only [decide_eq_true_eq, beq_iff_eq] at h1
        exact Nat.dvd_of_mod_eq_zero h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hm0_gt1 (401 * p1 * d) (by rcases hd_dvd with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩)
      · exact hm0_gt2 (401 * p2 * d) (by rcases hd_dvd with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩)
      · exact hm0_gt3 (p1 * p2 * d) (by rcases hd_dvd with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩)
  intro t ht1 ht2
  have htop : 1872 * 401 * p1 ≤ 401 + p1 + p2 + 306 + (L1 p1).sum + (L2 p1 p2).sum := by
    rw [L2_sum]
    have h1 : 624 * (401 * p1) ≤ 624 * (401 * p2) :=
      Nat.mul_le_mul_left 624 (Nat.mul_le_mul_left 401 (le_of_lt hp12))
    have h2 : 624 * (401 * p2) ≤ 624 * (p1 * p2) :=
      Nat.mul_le_mul_left 624 (Nat.mul_le_mul_right p2 (by omega))
    omega
  obtain ⟨T, hT, hs⟩ := hcov2 t ht1 (le_trans ht2 htop)
  exact ⟨T, Finset.Subset.trans hT hsub_m0, hs⟩

/- ### Part 4: Five single-branch multiplicative lifts and main theorem -/

private lemma prime_ge_409 {p : ℕ} (hp : p.Prime) (h : 403 ≤ p) : 409 ≤ p := by
  by_contra hlt
  have : p < 409 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_419 {p : ℕ} (hp : p.Prime) (h : 411 ≤ p) : 419 ≤ p := by
  by_contra hlt
  have : p < 419 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_421 {p : ℕ} (_hp : p.Prime) (h : 421 ≤ p) : 421 ≤ p := h

private lemma prime_ge_431 {p : ℕ} (hp : p.Prime) (h : 423 ≤ p) : 431 ≤ p := by
  by_contra hlt
  have : p < 431 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma not_dvd_mul_small {q k r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hk_pos : 0 < k) (hk_lt : k < q) (hne : q ≠ r) : ¬ q ∣ k * r := by
  intro hd
  rcases hq.dvd_mul.mp hd with hk | hqr
  · have := Nat.le_of_dvd hk_pos hk; omega
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr)

private lemma not_dvd_m0_of_gt {p1 p2 q : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hq_p : q.Prime)
    (h401 : 401 < q) (hp1 : p1 < q) (hp2 : p2 < q) :
    ¬ q ∣ 315 * 401 * p1 * p2 := by
  intro hd
  have hp401_p : Nat.Prime 401 := by norm_num
  rcases hq_p.dvd_mul.mp hd with h1 | hp2d
  · rcases hq_p.dvd_mul.mp h1 with h2 | hp1d
    · rcases hq_p.dvd_mul.mp h2 with h315 | h401d
      · have := Nat.le_of_dvd (by decide) h315; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq_p hp401_p).mp h401d; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq_p hp1_p).mp hp1d; omega
  · have := (Nat.prime_dvd_prime_iff_eq hq_p hp2_p).mp hp2d; omega

private lemma not_dvd_m4_of_gt {p1 p2 p3 p4 k0 k1 k2 a3 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (h401 : 401 < p4) (hp1 : p1 < p4) (hp2 : p2 < p4) (hp3 : p3 < p4) :
    ¬ p4 ∣ 315 * 401 * p1 * p2 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 := by
  intro hd
  have hp401_p : Nat.Prime 401 := by norm_num
  rcases hp4_p.dvd_mul.mp hd with h1 | hp3pow
  · rcases hp4_p.dvd_mul.mp h1 with h2 | hp2pow
    · rcases hp4_p.dvd_mul.mp h2 with h3 | hp1pow
      · rcases hp4_p.dvd_mul.mp h3 with hm0 | h401pow
        · exact not_dvd_m0_of_gt hp1_p hp2_p hp4_p h401 hp1 hp2 hm0
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp401_p).mp (hp4_p.dvd_of_dvd_pow h401pow); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp (hp4_p.dvd_of_dvd_pow hp1pow); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2pow); omega
  · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3pow); omega

private lemma lift_all {p1 p2 p3 p4 k0 k1 k2 a3 a4 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_409 : 409 ≤ p1) (hp1_hi : p1 < 564)
    (hp2_419 : 419 ≤ p2) (hp2_hi : p2 < 648)
    (hp3_421 : 421 ≤ p3) (hp3_hi : p3 < 895) (ha3_pos : 0 < a3)
    (hp4_hi : p4 < 110000000)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) :
    ∀ t, 318 ≤ t → t ≤ 1872 * 401 * p1 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4 →
      ∃ T ⊆ (315 * 401 * p1 * p2 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4).properDivisors,
        ∑ d ∈ T, d = t := by
  set m0 := 315 * 401 * p1 * p2
  set U0 := 1872 * 401 * p1
  set m1 := m0 * 401 ^ k0
  set m2 := m1 * p1 ^ k1
  set m3 := m2 * p2 ^ k2
  set m4 := m3 * p3 ^ a3
  have hm0_pos : 0 < m0 := by dsimp only [m0]; positivity
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (pow_pos (by decide) _)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos hp1_p.pos _)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp2_p.pos _)
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (pow_pos hp3_p.pos _)
  have hU0_ge : 307000000 ≤ U0 := by
    dsimp only [U0]
    exact le_trans (by norm_num : 307000000 ≤ 1872 * 401 * 409) (Nat.mul_le_mul_left (1872 * 401) hp1_409)
  have hp401_p : Nat.Prime 401 := by norm_num
  have hcov0 := m0_cover hp1_p hp2_p hp1_409 hp1_hi hp2_419 hp2_hi (by omega)
  -- Lift 1: 401^k0
  have hcov1 : ∀ t, 318 ≤ t → t ≤ U0 * 401 ^ k0 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hp2_sm : p2 < 620
    · have hB1_sub : ∀ b ∈ insert p2 D315, b ∣ m0 ∧ ¬ 401 ∣ b := by
        intro b hb
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | hd
        · refine ⟨⟨315 * 401 * p1, by dsimp only [m0]; ring⟩, fun hd => ?_⟩
          have := (Nat.prime_dvd_prime_iff_eq hp401_p hp2_p).mp hd; omega
        · have hdl := mem_D315_dvd_le hd
          have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
          exact ⟨dvd_trans hdl.1 ⟨401 * p1 * p2, by dsimp only [m0]; ring⟩,
            fun h401 => by have := Nat.le_of_dvd hpos h401; omega⟩
      exact cover_mul_prime_pow_gen (L0 := 318) hm0_pos (by decide) hB1_sub
        (fun r hr1 hr2 => cov_one_shift hp2_419 hp2_sm r hr1 (by omega))
        (by omega) hcov0 k0
    · have hB1_sub : ∀ b ∈ insert p2 (insert p1 D315), b ∣ m0 ∧ ¬ 401 ∣ b := by
        intro b hb
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | rfl | hd
        · refine ⟨⟨315 * 401 * p1, by dsimp only [m0]; ring⟩, fun hd => ?_⟩
          have := (Nat.prime_dvd_prime_iff_eq hp401_p hp2_p).mp hd; omega
        · refine ⟨⟨315 * 401 * p2, by dsimp only [m0]; ring⟩, fun hd => ?_⟩
          have := (Nat.prime_dvd_prime_iff_eq hp401_p hp1_p).mp hd; omega
        · have hdl := mem_D315_dvd_le hd
          have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
          exact ⟨dvd_trans hdl.1 ⟨401 * p1 * p2, by dsimp only [m0]; ring⟩,
            fun h401 => by have := Nat.le_of_dvd hpos h401; omega⟩
      have hB1_cov : ∀ r, 318 ≤ r → r ≤ 318 + 401 - 1 →
          ∃ T ⊆ insert p2 (insert p1 D315), ∑ d ∈ T, d = r := by
        intro r hr1 hr2
        by_cases h1 : r ≤ 621
        · obtain ⟨T, hT, hs⟩ := D315_cov_hi r hr1 h1
          exact ⟨T, Finset.Subset.trans hT (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)), hs⟩
        · exact cov_two_mult (x := p1) (y := p2) (by omega) (by omega) (by omega) r (by omega) (by omega)
      exact cover_mul_prime_pow_gen (L0 := 318) hm0_pos (by decide) hB1_sub
        hB1_cov (by omega) hcov0 k0
  have hU1_ge : U0 ≤ U0 * 401 ^ k0 := Nat.le_mul_of_pos_right U0 (pow_pos (by decide) _)
  -- Lift 2: p1^k1 using B2 = insert p2 (insert 401 D315)
  have hB2_sub : ∀ b ∈ insert p2 (insert 401 D315), b ∣ m1 ∧ ¬ p1 ∣ b := by
    intro b hb
    simp only [Finset.mem_insert] at hb
    rcases hb with rfl | rfl | hd
    · refine ⟨dvd_trans ⟨315 * 401 * p1, by dsimp only [m0]; ring⟩ ⟨401 ^ k0, rfl⟩, fun hd => ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hp1_p hp2_p).mp hd; omega
    · refine ⟨dvd_trans ⟨315 * p1 * p2, by dsimp only [m0]; ring⟩ ⟨401 ^ k0, rfl⟩, fun hd => ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hp1_p hp401_p).mp hd; omega
    · have hdl := mem_D315_dvd_le hd
      have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
      exact ⟨dvd_trans (dvd_trans hdl.1 ⟨401 * p1 * p2, by dsimp only [m0]; ring⟩) ⟨401 ^ k0, rfl⟩,
        fun hp1d => by have := Nat.le_of_dvd hpos hp1d; omega⟩
  have hcov2 : ∀ t, 318 ≤ t → t ≤ U0 * 401 ^ k0 * p1 ^ k1 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (L0 := 318) hm1_pos (by omega) hB2_sub
      (fun r hr1 hr2 => cov_401_y (by omega) hp2_hi r hr1 (by omega))
      (by omega) hcov1 k1
  have hU2_ge : U0 ≤ U0 * 401 ^ k0 * p1 ^ k1 :=
    le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos hp1_p.pos _))
  -- Lift 3: p2^k2
  have hm0_m2 : m0 ∣ m2 := dvd_trans ⟨401 ^ k0, rfl⟩ ⟨p1 ^ k1, rfl⟩
  have hcov3 : ∀ t, 318 ≤ t → t ≤ U0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hgap : 413 ≤ p1
    · have hB3_sub : ∀ b ∈ insert p1 (insert 401 D315), b ∣ m2 ∧ ¬ p2 ∣ b := by
        intro b hb
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | rfl | hd
        · refine ⟨dvd_trans ⟨315 * 401 * p2, by dsimp only [m0]; ring⟩ hm0_m2, fun hd => ?_⟩
          have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega
        · refine ⟨dvd_trans ⟨315 * p1 * p2, by dsimp only [m0]; ring⟩ hm0_m2, fun hd => ?_⟩
          have := (Nat.prime_dvd_prime_iff_eq hp2_p hp401_p).mp hd; omega
        · have hdl := mem_D315_dvd_le hd
          have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
          exact ⟨dvd_trans (dvd_trans hdl.1 ⟨401 * p1 * p2, by dsimp only [m0]; ring⟩) hm0_m2,
            fun hp2d => by have := Nat.le_of_dvd hpos hp2d; omega⟩
      exact cover_mul_prime_pow_gen (L0 := 318) hm2_pos (by omega) hB3_sub
        (fun r hr1 hr2 => cov_401_y hgap (by omega) r hr1 (by omega))
        (by omega) hcov2 k2
    · have hB3_sub : ∀ b ∈ insert (5 * p1) (insert (5 * 401) D315), b ∣ m2 ∧ ¬ p2 ∣ b := by
        intro b hb
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | rfl | hd
        · exact ⟨dvd_trans ⟨63 * 401 * p2, by dsimp only [m0]; ring⟩ hm0_m2,
            not_dvd_mul_small hp2_p hp1_p (by decide) (by omega) (by omega)⟩
        · exact ⟨dvd_trans ⟨63 * p1 * p2, by dsimp only [m0]; ring⟩ hm0_m2,
            not_dvd_mul_small hp2_p hp401_p (by decide) (by omega) (by omega)⟩
        · have hdl := mem_D315_dvd_le hd
          have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
          exact ⟨dvd_trans (dvd_trans hdl.1 ⟨401 * p1 * p2, by dsimp only [m0]; ring⟩) hm0_m2,
            fun hp2d => by have := Nat.le_of_dvd hpos hp2d; omega⟩
      exact cover_mul_prime_pow_gen (L0 := 5 * 401 + 3) hm2_pos (by omega) hB3_sub
        (fun r hr1 hr2 => cov_two_mult (x := 5 * 401) (y := 5 * p1)
          (by decide) (by omega) (by omega) r hr1 (by omega))
        (by omega) hcov2 k2
  have hU3_ge : U0 ≤ U0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 :=
    le_trans hU2_ge (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos _))
  -- Lift 4: p3^a3 using B4 = m0.properDivisors
  have hm0_m3 : m0 ∣ m3 := dvd_trans hm0_m2 ⟨p2 ^ k2, rfl⟩
  have hB4_sub : ∀ b ∈ m0.properDivisors, b ∣ m3 ∧ ¬ p3 ∣ b := by
    intro b hb
    have hbm0 : b ∣ m0 := (Nat.mem_properDivisors.mp hb).1
    exact ⟨dvd_trans hbm0 hm0_m3, fun hp3b =>
      not_dvd_m0_of_gt hp1_p hp2_p hp3_p (by omega) (by omega) (by omega) (dvd_trans hp3b hbm0)⟩
  have hcov4 : ∀ t, 318 ≤ t → t ≤ U0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 →
      ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (L0 := 318) hm3_pos (by omega) hB4_sub
      (fun r hr1 hr2 => hcov0 r hr1 (by omega))
      (by omega) hcov3 a3
  have hp3_pow : 421 ≤ p3 ^ a3 := le_trans hp3_421 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
  have hU4_ge : 129000000000 ≤ U0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 :=
    le_trans (by norm_num : 129000000000 ≤ 307000000 * 421)
      (Nat.mul_le_mul (le_trans hU0_ge hU3_ge) hp3_pow)
  -- Lift 5: p4^a4 using B5 = m4.properDivisors (U4 >= 1.29e11 >> 318 + 110M * 318)
  have hB5_sub : ∀ b ∈ m4.properDivisors, b ∣ m4 ∧ ¬ p4 ∣ b := by
    intro b hb
    have hbm4 : b ∣ m4 := (Nat.mem_properDivisors.mp hb).1
    exact ⟨hbm4, fun hp4b =>
      not_dvd_m4_of_gt hp1_p hp2_p hp3_p hp4_p (by omega) (by omega) (by omega) (by omega)
        (dvd_trans hp4b hbm4)⟩
  exact cover_mul_prime_pow_gen (L0 := 318) hm4_pos (by omega) hB5_sub
    (fun r hr1 hr2 => hcov4 r hr1 (by omega))
    (by omega) hcov4 a4

private theorem h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _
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
  have hx4_eq : x4 = 401 := hx4.2.1.symm
  have he_lo : 1 ≤ e := hx4.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he7_eq; subst hx4_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_403, _, hp1_p, hp1_odd, ha1_pos,
    hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos,
    hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩ := htail
  have hp1_409 : 409 ≤ p1 := prime_ge_409 hp1_p hp1_403
  have hp2_419 : 419 ≤ p2 := prime_ge_419 hp2_p (by omega)
  have hp3_421 : 421 ≤ p3 := prime_ge_421 hp3_p (by omega)
  have hp4_431 : 431 ≤ p4 := prime_ge_431 hp4_p (by omega)
  have hn_eq : n = 315 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 401 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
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
  obtain ⟨hp1_hi, hp2_hi, hp3_hi, hDel_lt⟩ :=
    tail_bounds_of_abundant hp1_409 hp2_419 hp3_421 hp4_431 hp12 hp23 hp34
      (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  have hp4_hi : p4 < 110000000 := by
    have he1 : 401 ≤ 401 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 401) he_lo
    have ha1 : 409 ≤ p1 ^ a1 := le_trans hp1_409 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
    have ha2 : 419 ≤ p2 ^ a2 := le_trans hp2_419 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
    have ha3 : 421 ≤ p3 ^ a3 := le_trans hp3_421 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
    have ha4 : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
    have hlb : 315 * 401 * 409 * 419 * 421 * p4 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 315 he1) ha1) ha2) ha3) ha4
    have h10 : 10 ^ 21 ≤ 315 * 401 * 409 * 419 * 421 * 110000000 := by norm_num
    by_contra hge
    have : 315 * 401 * 409 * 419 * 421 * 110000000 ≤ 315 * 401 * 409 * 419 * 421 * p4 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  -- Congruence Δ ≡ 6 (mod 12)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨156 * sigmaPE 401 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨208 * sigmaPE 401 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨105 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 401))).mul (Odd.pow hp1_odd)).mul
      (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
  have hΔ_mod12 : Δ % 12 = 6 := by
    rcases h4_sig with ⟨s4, hs4⟩
    rcases h3_sig with ⟨s3, hs3⟩
    rcases h3_n with ⟨n3, hn3⟩
    rcases hn_odd with ⟨no, hno⟩
    dsimp only [Δ]; omega
  -- Case split on Δ ≤ 306 vs 318 ≤ Δ
  by_cases hsmall : Δ ≤ 306
  · have h3_le : 3 ≤ Δ := by omega
    obtain ⟨T, hT, hs⟩ := D315_cov_lo Δ h3_le hsmall
    have hT_sub : T ⊆ n.properDivisors := by
      intro x hx
      have hx315 := mem_D315_dvd_le (hT hx)
      have hx_dvd : x ∣ n := dvd_trans hx315.1
        ⟨401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩
      have hx_lt : x < n := by
        have h401 : 401 ≤ 401 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 401) he_lo
        have hp1p : 1 ≤ p1 ^ a1 := pow_pos hp1_p.pos a1
        have hp2p : 1 ≤ p2 ^ a2 := pow_pos hp2_p.pos a2
        have hp3p : 1 ≤ p3 ^ a3 := pow_pos hp3_p.pos a3
        have hp4p : 1 ≤ p4 ^ a4 := pow_pos hp4_p.pos a4
        have h1 : 315 * 401 * 1 * 1 * 1 * 1 ≤ n := by
          rw [hn_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h401) hp1p) hp2p) hp3p) hp4p
        omega
      exact Nat.mem_properDivisors.mpr ⟨hx_dvd, hx_lt⟩
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT_sub hs)
  · have h318 : 318 ≤ Δ := by omega
    set m0 := 315 * 401 * p1 * p2
    set U0 := 1872 * 401 * p1
    set k0 := e - 1
    set k1 := a1 - 1
    set k2 := a2 - 1
    have hn_m4 : m0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4 = n := by
      have he_eq : 401 * 401 ^ k0 = 401 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he_lo]
      have ha1_eq : p1 * p1 ^ k1 = p1 ^ a1 := by rw [← pow_succ', Nat.sub_add_cancel ha1_pos]
      have ha2_eq : p2 * p2 ^ k2 = p2 ^ a2 := by rw [← pow_succ', Nat.sub_add_cancel ha2_pos]
      rw [hn_eq]; dsimp only [m0]
      calc 315 * 401 * p1 * p2 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4
          = 315 * (401 * 401 ^ k0) * (p1 * p1 ^ k1) * (p2 * p2 ^ k2) * p3 ^ a3 * p4 ^ a4 := by ring
        _ = 315 * 401 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [he_eq, ha1_eq, ha2_eq]
    have hΔ_le_U : Δ ≤ U0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4 := by
      have hratio : m0 ≤ 202 * U0 := by
        dsimp only [m0, U0]
        have h1 : 315 * p2 ≤ 202 * 1872 := by omega
        calc 315 * 401 * p1 * p2 = (315 * p2) * (401 * p1) := by ring
          _ ≤ (202 * 1872) * (401 * p1) := Nat.mul_le_mul_right _ h1
          _ = 202 * (1872 * 401 * p1) := by ring
      have hn_le : n ≤ 202 * (U0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4) := by
        rw [← hn_m4]
        have hmul := Nat.mul_le_mul_right (401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4) hratio
        calc m0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4
            = m0 * (401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4) := by ring
          _ ≤ (202 * U0) * (401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4) := hmul
          _ = 202 * (U0 * 401 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 * p4 ^ a4) := by ring
      have h202 : 202 * Δ < n := hDel_lt
      omega
    obtain ⟨T, hT, hs⟩ := lift_all hp1_p hp2_p hp3_p hp4_p hp1_409 hp1_hi hp2_419 hp2_hi hp3_421 hp3_hi ha3_pos hp4_hi
      hp12 hp23 hp34 Δ h318 hΔ_le_U
    rw [hn_m4] at hT
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

end Erdos470Box315Cut403H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 :=
  Erdos470Box315Cut403H1.h1_proof
