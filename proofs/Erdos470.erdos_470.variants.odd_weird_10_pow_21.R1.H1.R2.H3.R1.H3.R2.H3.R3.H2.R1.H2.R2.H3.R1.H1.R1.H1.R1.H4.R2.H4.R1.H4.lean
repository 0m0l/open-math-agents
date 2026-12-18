import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R2_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H4.R2.H4.R1.H4:
-- hypothesis H4 of the reduction by AndrewRegnier (Erdős Problem 470, odd weird numbers below 10^21).
-- Credit: @shenxicao
-- Thanks: the pure-ℕ sigmaPE lemmas, the merged interval-list subset-sum certifier, the symmetric
-- prime-power lifting lemma and the complement lemma are reused unchanged from bdolan02's
-- box-closure proofs (pull requests 235310 and 235023), as adapted by @adammcarter for the
-- two-remaining-prime boxes of this tree.

/-!
Box closure for the slots (3,1), (5,1), (7,1), (11,1), (1171,e) plus three primes p2 < p3 < p4, all ≥ 1231.

1. Abundance forces p2 < 1717, p3 < 2142 and p4 < 8170; n < 10^21 forces (e, a2) ∈ {(1,1), (2,1), (1,2)}.
   Also 12 ∣ 2304 ∣ σ(n), 3 ∣ n and n odd give Δ % 12 = 6, where Δ = σ(n) - 2n.
2. The first remaining prime goes into the base: for each of the 66 primes p2 in [1231, 1717) and each
   exponent pair the kernel builds the proper divisors of d1 = 1155 * 1171^e * p2^a2 and certifies, with
   merged interval lists, that their subset sums cover [1158, S0 - 1158] and every t < 1158 with
   t % 12 = 6, either directly or as t - p3 (for every possible p3); also S0 + d1 = σ(d1).
3. Lifting over p3^a3 and p4^a4 covers [1158, S0 σ(q) - 1158] with q = p3^a3 p4^a4. Since σ(q) < 2q,
   Δ = (S0 + d1) σ(q) - 2 d1 q ≤ S0 σ(q) - d1 ≤ S0 σ(q) - 1158. So Δ is a subset sum of proper divisors,
   and n is pseudoperfect by complement: not weird.
-/

namespace Erdos470Box3p1171from1231

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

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

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {e a2 a3 a4 p2 p3 p4 b2 b3 b4 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) :
    (2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
      (1170 * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 1155 <
    (1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      (2304 * 1171 * b2 * b3 * b4) := by
  have hA : sigmaPE 1171 e * 1170 < 1171 ^ e * 1171 :=
    sigmaPE_mul_sub_lt_of_le (b := 1171) (by decide) le_rfl e
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have h4 : sigmaPE p4 a4 * (b4 - 1) < p4 ^ a4 * b4 :=
    sigmaPE_mul_sub_lt_of_le hb4 hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA h2) h3) h4
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (1170 * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1171 e * 1170) * (sigmaPE p2 a2 * (b2 - 1))) *
          (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) := by ring
    _ < (2304 * 1155) * ((((1171 ^ e * 1171) * (p2 ^ a2 * b2)) *
          (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) := hmul
    _ = (1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (2304 * 1171 * b2 * b3 * b4) := by ring

private lemma cap_of_bound {e a2 a3 a4 p2 p3 p4 b2 b3 b4 : ℕ}
    (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4)
    (hconst : 2304 * 1171 * b2 * b3 * b4 ≤ 2 * (1170 * (b2 - 1) * (b3 - 1) * (b4 - 1)) * 1155)
    (hAb : 2 * (1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) : False := by
  have hlt := tail_ratio_bound (e := e) (a2 := a2) (a3 := a3) (a4 := a4) hb2 hb3 hb4 hp2 hp3 hp4
  set n := 1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set s := 2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  set c := 1170 * (b2 - 1) * (b3 - 1) * (b4 - 1)
  have hfin : s * (c * 1155) < (2 * n) * (c * 1155) := by
    calc s * (c * 1155) = s * c * 1155 := by ring
      _ < n * (2304 * 1171 * b2 * b3 * b4) := hlt
      _ ≤ n * (2 * c * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * (c * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p2_lt_cap {e a2 a3 a4 p2 p3 p4 : ℕ} (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p2 < 1717 := by
  by_contra hge
  exact cap_of_bound (b2 := 1717) (b3 := 1719) (b4 := 1721) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by norm_num) hAb

private lemma p3_lt_cap {e a2 a3 a4 p2 p3 p4 : ℕ} (hp2 : 1231 ≤ p2) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p3 < 2142 := by
  by_contra hge
  exact cap_of_bound (b2 := 1231) (b3 := 2142) (b4 := 2144) (by decide) (by decide) (by decide)
    hp2 (by omega) (by omega) (by norm_num) hAb

private lemma p4_lt_cap {e a2 a3 a4 p2 p3 p4 : ℕ} (hp2 : 1231 ≤ p2) (hp3 : 1233 ≤ p3)
    (hAb : 2 * (1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p4 < 8170 := by
  by_contra hge
  exact cap_of_bound (b2 := 1231) (b3 := 1233) (b4 := 8170) (by decide) (by decide) (by decide)
    hp2 hp3 (by omega) (by norm_num) hAb

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1231 ≤ p2) (hp3 : 1231 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1230 < p2 ^ a2 * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1230 < p3 ^ a3 * 1231 :=
    sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1230 * 1230) <
      (p2 ^ a2 * p3 ^ a3) * (1231 * 1231) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1230 * 1230)
        = (sigmaPE p2 a2 * 1230) * (sigmaPE p3 a3 * 1230) := by ring
      _ < (p2 ^ a2 * 1231) * (p3 ^ a3 * 1231) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1231 * 1231) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1231 * 1231) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1230 * 1230) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1231 * 1231)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1230 * 1230)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1230 * 1230) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

/- ### Kernel certificate: one base per prime p2 in [1231, 1717) and exponent pair -/

/-- Merge two lists that are in decreasing order. -/
private def mergeDesc : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, a :: as, b :: bs =>
    if b ≤ a then a :: mergeDesc fuel as (b :: bs) else b :: mergeDesc fuel (a :: as) bs

/-- Divisors of `m * p ^ k` in decreasing order, from those of `m` (only the order matters for speed). -/
private def mulPowDesc (D : List ℕ) (p : ℕ) : ℕ → List ℕ
  | 0 => D
  | k + 1 => mergeDesc (D.length * (k + 2)) (D.map (· * p ^ (k + 1))) (mulPowDesc D p k)

private def divs1155 : List ℕ := [1155, 385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1]

/-- Proper divisors of `1155 * 1171 ^ e * p2 ^ a`, largest first. -/
private def baseL (e p2 a : ℕ) : List ℕ := (mulPowDesc (mulPowDesc divs1155 1171 e) p2 a).tail

private def checkCert (p2 e a : ℕ) : Bool :=
  let L := baseL e p2 a
  let S := L.sum
  let d1 := 1155 * 1171 ^ e * p2 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1171 e * sigmaPE p2 a) &&
  decide (1158 ≤ d1) &&
  decide (1661821161 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1158) && decide (S - 1158 ≤ iv.2)) &&
  (List.range 96).all (fun k =>
    let t := 6 + 12 * k
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)) ||
    (decide (2142 ≤ t + 1) &&
      ivs.any (fun iv => decide (iv.1 + 2142 ≤ t + 1) && decide (t ≤ iv.2 + (p2 + 2)))))

/-- Odd numbers without a factor in [3, 42]: in [1231, 1717) these are exactly the primes. -/
private def isCand (p : ℕ) : Bool :=
  p % 2 == 1 && (List.range' 3 40).all (fun f => p % f != 0)

private def cands0 : List ℕ := (List.range' 1231 46).filter isCand

private lemma ok0 :
    cands0.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands1 : List ℕ := (List.range' 1277 14).filter isCand

private lemma ok1 :
    cands1.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands2 : List ℕ := (List.range' 1291 16).filter isCand

private lemma ok2 :
    cands2.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands3 : List ℕ := (List.range' 1307 54).filter isCand

private lemma ok3 :
    cands3.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands4 : List ℕ := (List.range' 1361 38).filter isCand

private lemma ok4 :
    cands4.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands5 : List ℕ := (List.range' 1399 30).filter isCand

private lemma ok5 :
    cands5.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands6 : List ℕ := (List.range' 1429 22).filter isCand

private lemma ok6 :
    cands6.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands7 : List ℕ := (List.range' 1451 30).filter isCand

private lemma ok7 :
    cands7.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands8 : List ℕ := (List.range' 1481 12).filter isCand

private lemma ok8 :
    cands8.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands9 : List ℕ := (List.range' 1493 38).filter isCand

private lemma ok9 :
    cands9.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands10 : List ℕ := (List.range' 1531 28).filter isCand

private lemma ok10 :
    cands10.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands11 : List ℕ := (List.range' 1559 24).filter isCand

private lemma ok11 :
    cands11.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands12 : List ℕ := (List.range' 1583 26).filter isCand

private lemma ok12 :
    cands12.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands13 : List ℕ := (List.range' 1609 18).filter isCand

private lemma ok13 :
    cands13.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands14 : List ℕ := (List.range' 1627 40).filter isCand

private lemma ok14 :
    cands14.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands15 : List ℕ := (List.range' 1667 32).filter isCand

private lemma ok15 :
    cands15.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private def cands16 : List ℕ := (List.range' 1699 18).filter isCand

private lemma ok16 :
    cands16.all (fun p => [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2)) = true := by
  decide +kernel

private lemma cert_ok {p : ℕ} (h1 : 1231 ≤ p) (h2 : p < 1717) (hc : isCand p = true) :
    [(1, 1), (2, 1), (1, 2)].all (fun q => checkCert p q.1 q.2) = true := by
  by_cases hc0 : p < 1277
  · exact List.all_eq_true.mp ok0 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc1 : p < 1291
  · exact List.all_eq_true.mp ok1 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc2 : p < 1307
  · exact List.all_eq_true.mp ok2 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc3 : p < 1361
  · exact List.all_eq_true.mp ok3 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc4 : p < 1399
  · exact List.all_eq_true.mp ok4 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc5 : p < 1429
  · exact List.all_eq_true.mp ok5 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc6 : p < 1451
  · exact List.all_eq_true.mp ok6 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc7 : p < 1481
  · exact List.all_eq_true.mp ok7 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc8 : p < 1493
  · exact List.all_eq_true.mp ok8 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc9 : p < 1531
  · exact List.all_eq_true.mp ok9 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc10 : p < 1559
  · exact List.all_eq_true.mp ok10 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc11 : p < 1583
  · exact List.all_eq_true.mp ok11 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc12 : p < 1609
  · exact List.all_eq_true.mp ok12 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc13 : p < 1627
  · exact List.all_eq_true.mp ok13 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc14 : p < 1667
  · exact List.all_eq_true.mp ok14 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  by_cases hc15 : p < 1699
  · exact List.all_eq_true.mp ok15 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)
  exact List.all_eq_true.mp ok16 p (List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, hc⟩)

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- ### Part 5: Main theorem -/

private lemma main_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R2_H4_R1.H4 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1), (1171, e)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  change 1 ≤ e at he_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  -- Unpack ys = [(p2, a2), (p3, a3), (p4, a4)]
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_lo, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _,
    hp4_p, hp4_odd, ha4_pos, _⟩
  have hn_eq : n = 1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1171 e * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by ring
      _ = 2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1171) e
    have h2 := pow_pos hp2_p.pos a2
    have h3 := pow_pos hp3_p.pos a3
    have h4 := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_lo : 1233 ≤ p3 := by omega
  have hp4_lo : 1235 ≤ p4 := by omega
  have hAb_raw : 2 * (1155 * 1171 ^ e * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      2304 * sigmaPE 1171 e * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 1717 := p2_lt_cap hp23 hp34 hAb_raw
  have hp3_lt : p3 < 2142 := p3_lt_cap hp2_lo hp34 hAb_raw
  have hp4_lt : p4 < 8170 := p4_lt_cap hp2_lo hp3_lo hAb_raw
  have hsq : sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (p3 ^ a3 * p4 ^ a4) :=
    sigma_tail_lt_two (by omega) (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have hA_le_pow : 1171 ≤ 1171 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1171) he_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1171 ^ 3 ≤ 1171 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1171 ^ 3 * 1231 * 1233 * 1235 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)) (le_trans hp4_lo hp4_le_pow)
    have h2 : LIMIT ≤ 1155 * 1171 ^ 3 * 1231 * 1233 * 1235 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha2_le2 : a2 ≤ 2 := by
    by_contra hgt
    have hq3 : 1231 ^ 3 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left hp2_lo 3) (Nat.pow_le_pow_right hp2_p.pos (by omega))
    have h1 : 1155 * 1171 * 1231 ^ 3 * 1233 * 1235 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp3_lo hp3_le_pow)) (le_trans hp4_lo hp4_le_pow)
    have h2 : LIMIT ≤ 1155 * 1171 * 1231 ^ 3 * 1233 * 1235 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a2 = 2) := by
    rintro ⟨he2, ha22⟩
    have hq2 : 1231 ^ 2 ≤ p2 ^ 2 := Nat.pow_le_pow_left hp2_lo 2
    have h1 : 1155 * 1171 ^ 2 * 1231 ^ 2 * 1233 * 1235 ≤ n := by
      rw [hn_eq, he2, ha22]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1171 ^ 2)) hq2)
        (le_trans hp3_lo hp3_le_pow)) (le_trans hp4_lo hp4_le_pow)
    have h2 : LIMIT ≤ 1155 * 1171 ^ 2 * 1231 ^ 2 * 1233 * 1235 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a2) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a2 = 1) ∨ (e = 2 ∧ a2 = 1) ∨ (e = 1 ∧ a2 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1171))).mul
        (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  -- p2 is one of the certified candidates
  have hcand : isCand p2 = true := by
    have hodd2 : p2 % 2 = 1 := Nat.odd_iff.mp hp2_odd
    have hsmall : ∀ f ∈ List.range' 3 40, p2 % f ≠ 0 := by
      intro f hf hmod
      rw [List.mem_range'_1] at hf
      rcases hp2_p.eq_one_or_self_of_dvd f (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    unfold isCand
    rw [Bool.and_eq_true, List.all_eq_true]
    exact ⟨by simp [hodd2], fun f hf => by simpa using hsmall f hf⟩
  have hck0 := cert_ok hp2_lo hp2_lt hcand
  have hck := List.all_eq_true.mp hck0 (e, a2) hpair
  dsimp only [checkCert] at hck
  set L0 := baseL e p2 a2
  set S0 := L0.sum
  set d1 := 1155 * 1171 ^ e * p2 ^ a2 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem' : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem'
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1171 e * sigmaPE p2 a2 := of_decide_eq_true hsig_b
  have hd1_ge : 1158 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1661821161 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p3 ^ a3 * p4 ^ a4) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p3 a3 * sigmaPE p4 a4) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1158 ≤ t → t ≤ (∑ d ∈ A0, d) - 1158 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1158 := of_decide_eq_true hcond.1
    have hhi : S0 - 1158 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < p3 ^ a3 * p4 ^ a4 := Nat.mul_pos (pow_pos hp3_p.pos a3) (pow_pos hp4_p.pos a4)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  -- p3 and p4 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → p2 < p → ¬ p ∣ d1 := by
    intro p hp hp_gt hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd hp2_p.pos (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hndvd_d1_p4 : ¬ p4 ∣ d1 := hndvd_d1 p4 hp4_p (by omega)
  -- Main case split: Δ ≥ 1158 (lifted interval) vs Δ < 1158 (direct, or insert p3)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1158 ≤ Δ
    · -- Lift A0 over p3^a3 then p4^a4
      have hndvd_A0_p3 : ∀ d ∈ A0, ¬ p3 ∣ d := fun d hd h => hndvd_d1_p3 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1158 + p3 * 1158 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp3_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A0_p3 hstep2 hA0_cov_main a3
      have hndvd_A1_p4 : ∀ d ∈ A1, ¬ p4 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp4_p.dvd_mul.mp hdiv with hxd | hp3d
        · exact hndvd_d1_p4 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
      have hS1_ge : 1661821161 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p3 a3))
      have hstep3 : 2 * 1158 + p4 * 1158 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp4_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp4_lo; omega) hndvd_A1_p4 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a4
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p3 ^ a3 * p4 ^ a4 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p3 hj)) (Nat.pow_dvd_pow p4 hk)
        · rw [hn_d1']
          have h1 : x * p3 ^ j < d1 * p3 ^ a3 := by
            have ha : x * p3 ^ j < d1 * p3 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp3_p.pos j)
            have hb : d1 * p3 ^ j ≤ d1 * p3 ^ a3 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp3_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p3 ^ j * p4 ^ k < d1 * p3 ^ a3 * p4 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp4_p.pos k)
          have hb : d1 * p3 ^ a3 * p4 ^ k ≤ d1 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p4 a4 = S0 * (sigmaPE p3 a3 * sigmaPE p4 a4) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p3 a3 * sigmaPE p4 a4) + d1 ≤ 2 * (d1 * (p3 ^ a3 * p4 ^ a4)) := by
        have h := Nat.mul_le_mul_left d1
          (show sigmaPE p3 a3 * sigmaPE p4 a4 + 1 ≤ 2 * (p3 ^ a3 * p4 ^ a4) from hsq)
        calc d1 * (sigmaPE p3 a3 * sigmaPE p4 a4) + d1
            = d1 * (sigmaPE p3 a3 * sigmaPE p4 a4 + 1) := by ring
          _ ≤ d1 * (2 * (p3 ^ a3 * p4 ^ a4)) := h
          _ = 2 * (d1 * (p3 ^ a3 * p4 ^ a4)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p3 a3 * sigmaPE p4 a4) =
          S0 * (sigmaPE p3 a3 * sigmaPE p4 a4) + d1 * (sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p4 a4 - 1158 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · -- Small Δ < 1158 with Δ % 12 = 6
      set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 96 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      rcases Bool.or_eq_true_iff.mp hck_k with hcov_direct | hvia_p3
      · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov_direct
        rw [Bool.and_eq_true] at hcond
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
      · -- cover Δ - p3 by A0 and add the divisor p3
        rw [Bool.and_eq_true] at hvia_p3
        have hB3le : 2142 ≤ Δ + 1 := of_decide_eq_true hvia_p3.1
        obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hvia_p3.2
        rw [Bool.and_eq_true] at hcond
        have hlo : iv.1 + 2142 ≤ Δ + 1 := of_decide_eq_true hcond.1
        have hhi : Δ ≤ iv.2 + (p2 + 2) := of_decide_eq_true hcond.2
        have hrem_lo : iv.1 ≤ Δ - p3 := by clear * - hp3_lt hlo; omega
        have hrem_hi : Δ - p3 ≤ iv.2 := by clear * - hp23 hhi; omega
        obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv (Δ - p3) hrem_lo hrem_hi
        have hp3_notMem : p3 ∉ T := fun hmem' => hndvd_d1_p3 (hA0_div p3 (hT hmem')).1
        have hp3_prop : p3 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp3_dvd : p3 ∣ p3 ^ a3 * p4 ^ a4 :=
            dvd_mul_of_dvd_left (dvd_pow_self p3 (by clear * - ha3_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp3_dvd d1), ?_⟩
          have hq_ge : p3 ≤ p3 ^ a3 * p4 ^ a4 :=
            le_trans hp3_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp4_p.pos a4))
          have h2 : 2 * (p3 ^ a3 * p4 ^ a4) ≤ d1 * (p3 ^ a3 * p4 ^ a4) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p3 T, Finset.insert_subset hp3_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp3_notMem, hs]
        clear * - hp3_lt hB3le; omega
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Box3p1171from1231

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H4_R2_H4_R1.H4 :=
  Erdos470Box3p1171from1231.main_proof
