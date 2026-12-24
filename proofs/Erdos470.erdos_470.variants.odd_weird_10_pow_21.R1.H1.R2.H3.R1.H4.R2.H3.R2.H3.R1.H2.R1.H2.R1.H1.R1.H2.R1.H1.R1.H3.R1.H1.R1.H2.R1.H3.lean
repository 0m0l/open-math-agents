import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3:
no odd n < 10^21 with the slot prefix [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (47, 1, false)] and 2 more primes from 49 is weird with
all proper divisors deficient. Every exponent of the inexact slots is enumerated inside kernel-checked searches with
size and abundance caps (Part 5); no premises are used.
Adapted from the merged proof at proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H1.lean
(pull request 263890 by GitHub account adammcarter) in lefttosolve2/open-math-agents (Apache License 2.0). Credits kept from that file: the divisor-sum lemmas, subset-sum
intervals and the complement lemma follow the box proofs of `bdolan02` (PRs 235310, 235023); the search engine extends
workers s165, s169 and s173; the premise-cover layer (Part 4) is by s175. -/

namespace Erdos470Boxd704fd04


/- Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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




/- Part 2a: verified subset-sum interval lists (from the s156 box files of `bdolan02`) -/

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

private def covd (ivs : List (ℕ × ℕ)) (x : ℕ) : Bool :=
  ivs.any (fun iv => decide (iv.1 ≤ x) && decide (x ≤ iv.2))

private lemma covd_spec {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {x : ℕ} (hv : ValidIvs S ivs)
    (h : covd ivs x = true) : ∃ T ⊆ S, ∑ d ∈ T, d = x := by
  obtain ⟨iv, hiv, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hv iv hiv x hc.1 hc.2

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private lemma validIvs_mul {N : ℕ} {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) {m : ℕ}
    (hm : m ≠ 0) : ValidIvs (N * m).divisors ivs := by
  by_cases hN0 : N = 0
  · rw [hN0, zero_mul]; rw [hN0] at hv; exact hv
  · exact validIvs_sub (Nat.divisors_subset_of_dvd (mul_ne_zero hN0 hm) (dvd_mul_right N m)) hv

/- Part 2: products over factor lists, the search and its soundness (s165) -/

private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod

private lemma pp_nil : pp [] = 1 := rfl
private lemma ps_nil : ps [] = 1 := rfl
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]

private lemma pp_pos : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, 0 < x.1) → 0 < pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons]
    have hp : 0 < p := h (p, e) (by simp)
    exact Nat.mul_pos (pow_pos hp e) (pp_pos t (fun x hx => h x (by simp [hx])))

private lemma sigma_pp (l : List (ℕ × ℕ)) (h1 : ∀ x ∈ l, x.1.Prime)
    (h2 : l.Pairwise (fun x y => x.1 < y.1)) : ∑ d ∈ (pp l).divisors, d = ps l :=
  sum_divisors_eq_prod_sigmaPE l h1 h2

private lemma two_lt_sigma {n : ℕ} (hn : 0 < n) (hW : n.Weird) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h1 : n < ∑ i ∈ n.properDivisors, i := hW.1
  omega

private lemma tail_ratio {p : ℕ} (hp : 2 ≤ p) : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1) →
    ps ys * (p - 1) ^ ys.length ≤ pp ys * p ^ ys.length
  | [], _ => by simp [pp, ps]
  | (q, a) :: t, h => by
    have hq : p ≤ q := h (q, a) (by simp)
    have ih := tail_ratio hp t (fun y hy => h y (by simp [hy]))
    have h1 := sigmaPE_mul_sub_lt_of_le hp hq a
    rw [ps_cons, pp_cons, List.length_cons, pow_succ, pow_succ]
    calc sigmaPE q a * ps t * ((p - 1) ^ t.length * (p - 1))
        = (sigmaPE q a * (p - 1)) * (ps t * (p - 1) ^ t.length) := by ring
      _ ≤ (q ^ a * p) * (pp t * p ^ t.length) := Nat.mul_le_mul h1.le ih
      _ = q ^ a * pp t * (p ^ t.length * p) := by ring

private lemma tail_size {p : ℕ} : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1 ∧ 0 < y.2) →
    p ^ ys.length ≤ pp ys
  | [], _ => by simp [pp]
  | (q, a) :: t, h => by
    have hq := h (q, a) (by simp)
    have ha : 0 < a := hq.2
    have hq1 : p ≤ q := hq.1
    have ih := tail_size t (fun y hy => h y (by simp [hy]))
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 : p ≤ q ^ a := le_trans hq1 (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul h1 ih

private def F : ℕ × ℕ → (ℕ → Prop) → ℕ → Prop := fun x rest cutoff =>
  cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)

private lemma foldr_all : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), ys.foldr F (fun _ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons, F] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_all t (q + 2) hr y hy
      have h3 := h2.1
      exact ⟨by omega, h2.2⟩

private def drops : List (ℕ × ℕ) → List (List (ℕ × ℕ))
  | [] => []
  | (p, e) :: t => ((p, e - 1) :: t) :: (drops t).map (fun g => (p, e) :: g)

private lemma drops_spec : ∀ (fs : List (ℕ × ℕ)), (∀ x ∈ fs, 0 < x.2) → ∀ g ∈ drops fs,
    g.map Prod.fst = fs.map Prod.fst ∧ ∃ x ∈ fs, pp g * x.1 = pp fs
  | [], _, g, hg => by simp [drops] at hg
  | (p, e) :: t, hpos, g, hg => by
    simp only [drops, List.mem_cons, List.mem_map] at hg
    have he : 0 < e := hpos (p, e) (by simp)
    rcases hg with rfl | ⟨g', hg', rfl⟩
    · refine ⟨by simp, (p, e), by simp, ?_⟩
      rw [pp_cons, pp_cons]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    · obtain ⟨hmap, x, hx, hxe⟩ := drops_spec t (fun y hy => hpos y (by simp [hy])) g' hg'
      refine ⟨by simp [hmap], x, by simp [hx], ?_⟩
      rw [pp_cons, pp_cons, ← hxe]; ring

private def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else hasDiv p f (d + 2)

private lemma hasDiv_spec {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → hasDiv p f d = true → False
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2] at h
        exact hasDiv_spec hp f (d + 2) (by omega) h

private def gcdL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def gcdM : ℕ := 9795170322499541715631254099103190523061986195294684111941302664484333158189935330925975824394741160798114779557718009574594764862607633364146141495426324511681365696202008969571005479130696817479735741878598360836121705033559258113830566567596244424494957446078594154339948437568719759669451984047452774875193203553016918293330341769600505817958950019952247532601649874771492996567334907402659237040290603945562955

private lemma gcdL_prod : gcdL.prod = gcdM := by decide +kernel

private lemma gcdL_le : ∀ l ∈ gcdL, 0 < l ∧ l ≤ 1000 := by decide +kernel

/-- composite test: trial division up to 1000, a gcd with the product of the odd primes below 1000 above -/
private def isComp (p : ℕ) : Bool := if 1000 < p then decide (1 < Nat.gcd gcdM p) else hasDiv p p 3

private lemma isComp_spec {p : ℕ} (hp : p.Prime) (h : isComp p = true) : False := by
  unfold isComp at h
  split_ifs at h with h1
  · have h2 : 1 < Nat.gcd gcdM p := of_decide_eq_true h
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right gcdM p) with h4 | h4
    · omega
    · have h5 : p ∣ gcdM := by
        have h6 := Nat.gcd_dvd_left gcdM p
        rwa [h4] at h6
      rw [← gcdL_prod] at h5
      obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp h5
      have h6 := gcdL_le z hz
      have h7 := Nat.le_of_dvd h6.1 hdz
      omega
  · exact hasDiv_spec hp _ _ (by norm_num) h

private def nextOdd (m : ℕ) : ℕ := 2 * ((m + 1) / 2) + 1

private lemma ndvd_pp {fs : List (ℕ × ℕ)} {q : ℕ} (hq : q.Prime) (hfpr : ∀ x ∈ fs, x.1.Prime)
    (hlt : ∀ x ∈ fs, x.1 < q) : ¬ q ∣ pp fs := by
  intro hd
  unfold pp at hd
  obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hq)).mp hd
  obtain ⟨⟨r, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
  have h1 := (Nat.prime_dvd_prime_iff_eq hq (hfpr (r, e2) hx)).mp (hq.dvd_of_dvd_pow hdz)
  have h2 := hlt (r, e2) hx
  simp only at h1 h2
  omega

private def decode : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 1
  | (p, e) :: t, c => p ^ (c % (e + 1)) * decode t (c / (e + 1))

private def descB : List ℕ → Bool
  | a :: b :: t => decide (b < a) && descB (b :: t)
  | _ => true

private lemma descB_pw : ∀ l : List ℕ, descB l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: t, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := descB_pw (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact lt_trans (List.rel_of_pairwise_cons ih hx) h.1

private def witOK (N S : ℕ) (ds : List ℕ) : Bool :=
  descB ds && ds.all (fun d => decide (N % d = 0) && decide (d < N)) && decide (ds.sum + 2 * N = S)

private def leafF (fs : List (ℕ × ℕ)) (N S : ℕ) (ws : List (List ℕ)) : Option (List (List ℕ)) :=
  if S ≤ 2 * N then some ws
  else if (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) then some ws
  else match ws with
    | [] => none
    | w :: ws' => if witOK N S (w.map (decode fs)) then some ws' else none

private abbrev Fn := List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))

private def Ext (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) → False

private def Sound (g : Fn) (k : ℕ) : Prop :=
  ∀ fs N S start U ivs ws ws', g fs N S start U ivs ws = some ws' → N = pp fs → S = ps fs →
    (∀ x ∈ fs, 0 < x.2) → start % 2 = 1 → 3 ≤ start → ValidIvs N.divisors ivs → Ext fs start U k

private def leafG : Fn := fun fs N S _ _ _ ws => leafF fs N S ws

private lemma leaf_sound : Sound leafG 0 := by
  intro fs N S start U ivs ws ws' h hN hS hpos _ _ _ ys _ _ hlen hpr hpw hlt hW hD
  simp only [leafG] at h
  rcases ys with _ | ⟨y, ys⟩
  swap
  · simp at hlen
  simp only [List.append_nil] at hpr hpw hlt hW hD
  rw [← hN] at hW hD
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hpr x hx).pos)
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hpr hpw
  have hab := two_lt_sigma hNpos hW
  simp only [leafF] at h
  by_cases h1 : S ≤ 2 * N
  · omega
  rw [if_neg h1] at h
  by_cases h2 : (drops fs).any (fun g => decide (2 * pp g ≤ ps g)) = true
  · obtain ⟨g, hg, hgc⟩ := List.any_eq_true.mp h2
    have hgc' : 2 * pp g ≤ ps g := of_decide_eq_true hgc
    obtain ⟨hmap, x, hx, hxe⟩ := drops_spec fs hpos g hg
    have hxp : x.1.Prime := hpr x hx
    have hgpr : ∀ y ∈ g, y.1.Prime := by
      intro y hy
      have h3 : y.1 ∈ g.map Prod.fst := List.mem_map_of_mem hy
      rw [hmap] at h3
      obtain ⟨z, hz, hzy⟩ := List.mem_map.mp h3
      rw [← hzy]; exact hpr z hz
    have hgpw : g.Pairwise (fun x y => x.1 < y.1) := by
      have h3 : (fs.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
      rw [← hmap] at h3
      exact List.pairwise_map.mp h3
    have hgσ := sigma_pp g hgpr hgpw
    have hgpos : 0 < pp g := pp_pos g (fun y hy => (hgpr y hy).pos)
    have hmem : pp g ∈ N.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨x.1, by rw [hN, ← hxe]⟩, ?_⟩
      rw [hN, ← hxe]
      have h4 := hxp.two_le
      have h5 : pp g * 2 ≤ pp g * x.1 := Nat.mul_le_mul_left _ h4
      omega
    have hdef : ∑ d ∈ (pp g).properDivisors, d < pp g := hD _ hmem
    have hsplit : ∑ d ∈ (pp g).divisors, d = (∑ d ∈ (pp g).properDivisors, d) + pp g := by
      rw [← Nat.insert_self_properDivisors hgpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  rw [if_neg h2] at h
  rcases ws with _ | ⟨w, ws''⟩
  · simp at h
  simp only at h
  by_cases h3 : witOK N S (w.map (decode fs)) = true
  · simp only [witOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
    obtain ⟨⟨hdesc, hall⟩, hsum⟩ := h3
    have hnd : (w.map (decode fs)).Nodup :=
      (descB_pw _ hdesc).imp (fun h => (Nat.ne_of_lt h).symm)
    have hT : (w.map (decode fs)).toFinset ⊆ N.properDivisors := by
      intro d hd
      rw [List.mem_toFinset] at hd
      have h4 := hall d hd
      try simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4.1, h4.2⟩
    have hTs : ∑ d ∈ (w.map (decode fs)).toFinset, d = (∑ d ∈ N.divisors, d) - 2 * N := by
      rw [List.sum_toFinset _ hnd, hsig, List.map_id']
      omega
    exact hW.2 (pseudoperfect_of_complement hNpos (by omega) hT hTs)
  · rw [if_neg h3] at h; simp at h

private def shiftIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (iv2 : ℕ × ℕ) : List (ℕ × ℕ) :=
  (ivs0.filter (fun iv => decide (iv.1 + p ≤ iv.2 + 1))).map (fun iv => (iv.1 + p * iv2.1, iv.2 + p * iv2.2))

private def minkIvs (ivs0 : List (ℕ × ℕ)) (p : ℕ) (ivs2 : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (ivs2.filter (fun iv2 => decide (iv2.1 ≤ iv2.2))).foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) ivs0

private lemma validIvs_mink_one {A B C : Finset ℕ} {p a1 b1 a2 b2 : ℕ} (hp : 0 < p) (hw : a1 + p ≤ b1 + 1)
    (hA : ∀ t, a1 ≤ t → t ≤ b1 → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hB : ∀ t, a2 ≤ t → t ≤ b2 → ∃ T ⊆ B, ∑ d ∈ T, d = t) (hle : a2 ≤ b2)
    (hAC : A ⊆ C) (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) :
    ∀ t, a1 + p * a2 ≤ t → t ≤ b1 + p * b2 → ∃ T ⊆ C, ∑ d ∈ T, d = t := by
  intro t h1 h2
  obtain ⟨x, y, hxy, hx1, hx2, hy1, hy2⟩ : ∃ x y, t = x + p * y ∧ a1 ≤ x ∧ x ≤ b1 ∧ a2 ≤ y ∧ y ≤ b2 := by
    have hdm := Nat.div_add_mod (t - a1) p
    have hmod := Nat.mod_lt (t - a1) hp
    have hc2 : p * a2 = a2 * p := Nat.mul_comm _ _
    by_cases hc : (t - a1) / p ≤ b2
    · refine ⟨a1 + (t - a1) % p, (t - a1) / p, by omega, by omega, by omega, ?_, hc⟩
      rw [Nat.le_div_iff_mul_le hp]
      omega
    · have hc' : (b2 + 1) * p ≤ t - a1 := (Nat.le_div_iff_mul_le hp).mp (by omega)
      have hc3 : (b2 + 1) * p = p * b2 + p := by ring
      exact ⟨t - p * b2, b2, by omega, by omega, by omega, hle, le_rfl⟩
  obtain ⟨T1, hT1, hs1⟩ := hA x hx1 hx2
  obtain ⟨T2, hT2, hs2⟩ := hB y hy1 hy2
  refine ⟨T1 ∪ T2.image (fun d => p * d), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hAC (hT1 hz)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      exact hBC b (hT2 hb)
  · rw [Finset.sum_union, Finset.sum_image, ← Finset.mul_sum, hs1, hs2]
    · exact hxy.symm
    · intro u _ v _ huv
      exact Nat.eq_of_mul_eq_mul_left hp huv
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hz2
      exact hdisj z (hT1 hz1) b (hT2 hb) hbz.symm

private lemma validIvs_mink {A B C : Finset ℕ} {p : ℕ} (hp : 0 < p) (hAC : A ⊆ C)
    (hBC : ∀ b ∈ B, p * b ∈ C) (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ p * b) {ivs0 ivs2 : List (ℕ × ℕ)}
    (hA : ValidIvs A ivs0) (hB : ValidIvs B ivs2) : ValidIvs C (minkIvs ivs0 p ivs2) := by
  unfold minkIvs
  have key : ∀ (l acc : List (ℕ × ℕ)), (∀ iv2 ∈ l, iv2.1 ≤ iv2.2 ∧ iv2 ∈ ivs2) → ValidIvs C acc →
      ValidIvs C (l.foldl (fun out iv2 => mergeIvs out (shiftIvs ivs0 p iv2)) acc) := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons iv2 l ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      apply validIvs_mergeIvs hacc
      obtain ⟨hle, hmem⟩ := hl iv2 (by simp)
      intro j hj t ht1 ht2
      simp only [shiftIvs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hj
      obtain ⟨iv, ⟨hiv, hw⟩, rfl⟩ := hj
      exact validIvs_mink_one hp hw (hA iv hiv) (hB iv2 hmem) hle hAC hBC hdisj t ht1 ht2
  exact key _ ivs0 (fun x hx => by
    simp only [List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2, hx.1⟩) (validIvs_sub hAC hA)

private lemma validIvs_step {N p e : ℕ} {ivs cur : List (ℕ × ℕ)} (hpP : p.Prime) (hndvd : ¬ p ∣ N)
    (hN0 : N ≠ 0) (hv : ValidIvs N.divisors ivs) (hc : ValidIvs (N * p ^ e).divisors cur) :
    ValidIvs (N * p ^ (e + 1)).divisors (minkIvs ivs p cur) := by
  have hne : N * p ^ (e + 1) ≠ 0 := mul_ne_zero hN0 (pow_ne_zero _ hpP.ne_zero)
  apply validIvs_mink hpP.pos _ _ _ hv hc
  · exact Nat.divisors_subset_of_dvd hne (dvd_mul_right N _)
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    have h1 : N * p ^ (e + 1) = p * (N * p ^ e) := by ring
    rw [h1]
    exact Nat.mul_dvd_mul_left p hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private def loopE (g : Fn) (fs : List (ℕ × ℕ)) (N S k p : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _, _ => none
  | f + 1, e, cur, ws =>
    if 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k then some ws
    else match g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => none
      | some ws' => loopE g fs N S k p ivs f (e + 1) (minkIvs ivs p cur) ws'

private lemma loopE_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S p : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hp : p % 2 = 1) (hp3 : 3 ≤ p)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f e cur ws ws', 1 ≤ e → (p.Prime → ¬ p ∣ N → ValidIvs (N * p ^ (e - 1)).divisors cur) →
    loopE g fs N S k p ivs f e cur ws = some ws' →
    ∀ a ys, e ≤ a → ys.foldr F (fun _ => True) (p + 2) → ys.length = k →
    (∀ x ∈ fs ++ (p, a) :: ys, x.1.Prime) → (fs ++ (p, a) :: ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ (p, a) :: ys) < 10 ^ 21 → (pp (fs ++ (p, a) :: ys)).Weird →
    (∀ d ∈ (pp (fs ++ (p, a) :: ys)).properDivisors, d.Deficient) → False := by
  intro f
  induction f with
  | zero => intro e cur ws ws' _ _ h; simp [loopE] at h
  | succ f ih =>
    intro e cur ws ws' he hcur h a ys hea hF hlen hpr hpw hlt hW hD
    simp only [loopE] at h
    by_cases hbig : 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k
    · have h1 : (p + 2) ^ k ≤ pp ys := by
        have h0 := tail_size ys (fun y hy => foldr_all ys (p + 2) hF y hy)
        rwa [hlen] at h0
      have h2 : p ^ e ≤ p ^ a := Nat.pow_le_pow_right (by omega) hea
      have h3 : pp (fs ++ (p, a) :: ys) = N * (p ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
      have h4 : N * p ^ e * (p + 2) ^ k ≤ N * (p ^ a * pp ys) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      omega
    · rw [if_neg hbig] at h
      have hpP : p.Prime := hpr (p, a) (by simp)
      obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
      have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
      have hN0 : N ≠ 0 := (hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)).ne'
      have hndvd : ¬ p ∣ N := by
        intro hd
        rw [hN] at hd
        unfold pp at hd
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hpP)).mp hd
        obtain ⟨⟨q, e2⟩, hx, rfl⟩ := List.mem_map.mp hz
        have hxp := hfpr (q, e2) hx
        have h1 := (Nat.prime_dvd_prime_iff_eq hpP hxp).mp (hpP.dvd_of_dvd_pow hdz)
        have h2 := hcross (q, e2) hx (p, a) (by simp)
        simp only at h2 h1
        omega
      have hcur' : ValidIvs (N * p ^ e).divisors (minkIvs ivs p cur) := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        exact validIvs_step hpP hndvd hN0 hv (by simpa using hcur hpP hndvd)
      cases hres : g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 (minkIvs ivs p cur) ws with
      | none => rw [hres] at h; simp at h
      | some ws'' =>
        rw [hres] at h
        simp only at h
        rcases Nat.eq_or_lt_of_le hea with rfl | hlt'
        · have hext := hg _ _ _ _ _ _ _ _ hres
            (by rw [pp_append, pp_cons, pp_nil, hN]; ring)
            (by rw [ps_append, ps_cons, ps_nil, hS]; ring)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpos x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                show 0 < e
                omega)
            (by omega) (by omega) hcur'
          have heq : fs ++ [(p, e)] ++ ys = fs ++ (p, e) :: ys := by simp
          have h5 := hext ys (Or.inl rfl) hF hlen
          rw [heq] at h5
          exact h5 hpr hpw hlt hW hD
        · exact ih (e + 1) (minkIvs ivs p cur) ws'' ws' (by omega) (fun _ _ => by simpa using hcur') h a ys hlt' hF hlen hpr hpw hlt hW hD

private lemma cut_core {fs ys : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (ha : 0 < a) (hys : 2 ≤ pp ys)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hD : ∀ d ∈ (pp (fs ++ (q, a) :: ys)).properDivisors, d.Deficient)
    (hNS : S < 2 * N) (hqD : q * (2 * N - S) ≤ S) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hqa : q ≤ q ^ a := Nat.le_self_pow ha.ne' q
  have hmem : N * q ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨Nat.mul_dvd_mul_left N (Dvd.dvd.mul_right (dvd_pow_self q ha.ne') _), ?_⟩
    apply Nat.mul_lt_mul_of_pos_left _ hNpos
    have h3 : q ^ a * 2 ≤ q ^ a * pp ys := Nat.mul_le_mul_left _ hys
    omega
  have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
    rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  rw [hsig, hs1] at hsplit
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  omega

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S then
      loopP g fs N S k U ivs f (nextOdd (S / (2 * N - S))) ws
    else if isComp p then loopP g fs N S k U ivs f (p + 2) ws
    else match loopE g fs N S k p ivs 64 1 ivs ws with
      | none => none
      | some ws' => loopP g fs N S k U ivs f (p + 2) ws'

private lemma loopP_sound {g : Fn} {k : ℕ} (hg : Sound g k) {fs : List (ℕ × ℕ)} {N S U : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2)
    {ivs : List (ℕ × ℕ)} (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → loopP g fs N S k U ivs f p ws = some ws' → Ext fs p U (k + 1) := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [loopP] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    simp only [loopP] at h
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
        10 ^ 21 ≤ N * p ^ (k + 1)
    · rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
      · rcases hU with h0 | hU
        · exact hU0 h0
        · have h4 := hU (q, a) (by simp)
          simp only at h4 hpq
          omega
      · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
        have hab := two_lt_sigma hnpos hW
        rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
        have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
        rw [List.length_cons, hlen'] at hr
        have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
        have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
            2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
          calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
              = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
            _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
            _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
            _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
            _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
        have h5 := Nat.le_of_mul_le_mul_right h4 hpow
        omega
      · have h1 := tail_size ((q, a) :: ys) hall
        rw [List.length_cons, hlen'] at h1
        have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
        omega
    · rw [if_neg hstop] at h
      try simp only at hpq h2q hqp hqodd ha
      have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
      have hF2 : p + 2 ≤ q → ((q, a) :: ys).foldr F (fun _ => True) (p + 2) := by
        intro h2
        simp only [List.foldr_cons, F]
        exact ⟨h2, h2q, hqp, hqodd, ha, hF'⟩
      by_cases hcut : 0 < k ∧ S < 2 * N ∧ p * (2 * N - S) ≤ S
      · rw [if_pos hcut] at h
        obtain ⟨hk, hNS, hpD⟩ := hcut
        have hD0 : 0 < 2 * N - S := by omega
        have hmp : p ≤ S / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr hpD
        by_cases hqm : q ≤ S / (2 * N - S)
        · have hqD : q * (2 * N - S) ≤ S :=
            le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
          have hys : 2 ≤ pp ys := by
            have h1 := tail_size ys (fun y hy => foldr_all ys (q + 2) hF' y hy)
            rw [hlen'] at h1
            have h2 : q + 2 ≤ (q + 2) ^ k := Nat.le_self_pow hk.ne' _
            omega
          exact cut_core hN hS ha hys hpr hpw hD hNS hqD
        · have hle : nextOdd (S / (2 * N - S)) ≤ q := by
            unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega
          exact ih _ ws ws' (by unfold nextOdd; omega) (by unfold nextOdd; omega) h ((q, a) :: ys) hU
            (by simp only [List.foldr_cons, F]; exact ⟨hle, h2q, hqp, hqodd, ha, hF'⟩) hlen hpr hpw hlt hW hD
      rw [if_neg hcut] at h
      by_cases hd : isComp p = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact isComp_spec hqp hd
        · exact ih (p + 2) ws ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr hpw
            hlt hW hD
      · rw [if_neg hd] at h
        cases hres : loopE g fs N S k p ivs 64 1 ivs ws with
        | none => rw [hres] at h; simp at h
        | some ws'' =>
          rw [hres] at h
          simp only at h
          rcases hcase with rfl | h2
          · exact loopE_sound hg hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a ys ha hF' hlen' hpr
              hpw hlt hW hD
          · exact ih (p + 2) ws'' ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr
              hpw hlt hW hD

/- Part 2c: the last prime in closed form (s169): prune, interval jumps and the exponent walk -/

private lemma stop_false {fs : List (ℕ × ℕ)} {N S U k p q a : ℕ} {ys : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hp3 : 3 ≤ p)
    (hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2) (hlen' : ys.length = k)
    (hU : U = 0 ∨ ∀ x ∈ ((q, a) :: ys).head?, x.1 < U)
    (hpr : ∀ x ∈ fs ++ (q, a) :: ys, x.1.Prime) (hpw : (fs ++ (q, a) :: ys).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ (q, a) :: ys) < 10 ^ 21) (hW : (pp (fs ++ (q, a) :: ys)).Weird)
    (hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
      10 ^ 21 ≤ N * p ^ (k + 1)) : False := by
  have hpq : p ≤ q := (hall (q, a) (by simp)).1
  have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
  rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
  · rcases hU with h0 | hU
    · exact hU0 h0
    · have h4 := hU (q, a) (by simp)
      simp only at h4
      omega
  · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
    have hab := two_lt_sigma hnpos hW
    rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
    have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
    rw [List.length_cons, hlen'] at hr
    have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
    have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
        2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
      calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
          = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
        _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
        _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
        _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
        _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
    have h5 := Nat.le_of_mul_le_mul_right h4 hpow
    omega
  · have h1 := tail_size ((q, a) :: ys) hall
    rw [List.length_cons, hlen'] at h1
    have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
    omega

private lemma prune_ext {fs : List (ℕ × ℕ)} {N S start U k : ℕ} (hN : N = pp fs) (hS : S = ps fs)
    (hNS : 2 * N ≤ S) : Ext fs start U (k + 1) := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨_, h2q, _, _, ha, _⟩ := hF0
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  have hfpw : fs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hyspos : 0 < pp ys := pp_pos ys (fun x hx => (hpr x (by simp [hx])).pos)
  have hqa : q ≤ q ^ a := Nat.le_self_pow (by omega) q
  have hn : pp (fs ++ (q, a) :: ys) = N * (q ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
  have hm : 2 ≤ q ^ a * pp ys := by
    have : q ^ a ≤ q ^ a * pp ys := Nat.le_mul_of_pos_right _ hyspos
    omega
  have hmem : N ∈ (pp (fs ++ (q, a) :: ys)).properDivisors := by
    rw [hn, Nat.mem_properDivisors]
    refine ⟨dvd_mul_right N _, ?_⟩
    have : N * 2 ≤ N * (q ^ a * pp ys) := Nat.mul_le_mul_left _ hm
    omega
  have hdef : ∑ d ∈ N.properDivisors, d < N := hD N hmem
  have hsig : ∑ d ∈ N.divisors, d = S := by rw [hN, hS]; exact sigma_pp fs hfpr hfpw
  have hsplit : ∑ d ∈ N.divisors, d = (∑ d ∈ N.properDivisors, d) + N := by
    rw [← Nat.insert_self_properDivisors hNpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private def findLo : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | iv :: rest, x => if iv.1 ≤ x ∧ x ≤ iv.2 then some iv.1 else findLo rest x

private lemma findLo_spec : ∀ {ivs : List (ℕ × ℕ)} {x a : ℕ}, findLo ivs x = some a →
    ∃ b, (a, b) ∈ ivs ∧ a ≤ x ∧ x ≤ b
  | [], _, _, h => by simp [findLo] at h
  | iv :: rest, x, a, h => by
    simp only [findLo] at h
    split_ifs at h with h1
    · obtain rfl := Option.some_inj.mp h
      exact ⟨iv.2, by simp, h1.1, h1.2⟩
    · obtain ⟨b, hb, h2⟩ := findLo_spec h
      exact ⟨b, List.mem_cons_of_mem _ hb, h2⟩

private def walk (q S : ℕ) (ivs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, P, δ =>
    if 10 ^ 21 ≤ P * q then true
    else if q * δ ≤ S then covd ivs (S - q * δ)
    else walk q S ivs f (P * q) (q * δ - S)

private lemma lp_core {fs : List (ℕ × ℕ)} {N S q a : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hv : ValidIvs N.divisors ivs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hlt : pp (fs ++ [(q, a)]) < 10 ^ 21) (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) :
    ∀ f P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P →
      walk q S ivs f P δ = true → False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hq2 := hqp.two_le
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∀ c, ∑ d ∈ (N * q ^ c).divisors, d = S * sigmaPE q c := by
    intro c
    have h1 := sigma_pp (fs ++ [(q, c)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one] at h1
    exact h1
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  rw [hn] at hlt hW hD
  have hnpos : 0 < N * q ^ a := Nat.mul_pos hNpos (pow_pos (by omega) a)
  have hab0 := two_lt_sigma hnpos hW
  have hab : 2 * (N * q ^ a) < S * sigmaPE q a := by rw [← hsig a]; exact hab0
  have hdef : ∀ c, c < a → S * sigmaPE q c < 2 * (N * q ^ c) := by
    intro c hc
    have hmem : N * q ^ c ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (Nat.pow_dvd_pow q hc.le), ?_⟩
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq2 hc) hNpos
    have h1 : ∑ d ∈ (N * q ^ c).properDivisors, d < N * q ^ c := hD _ hmem
    have hcpos : 0 < N * q ^ c := Nat.mul_pos hNpos (pow_pos (by omega) c)
    have hsplit : ∑ d ∈ (N * q ^ c).divisors, d = (∑ d ∈ (N * q ^ c).properDivisors, d) + N * q ^ c := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig c] at hsplit
    omega
  have hcovF : ∀ x, (∃ T ⊆ N.divisors, ∑ d ∈ T, d = x) →
      S * sigmaPE q a = 2 * (N * q ^ a) + x → False := by
    intro x ⟨T, hT, hTs⟩ heq
    apply hW.2
    refine pseudoperfect_of_complement hnpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := Nat.mem_divisors.mp (hT hd)
      rw [Nat.mem_properDivisors]
      refine ⟨Dvd.dvd.mul_right hdN.1 _, ?_⟩
      have hle := Nat.le_of_dvd hNpos hdN.1
      have : N < N * q ^ a := lt_mul_of_one_lt_right hNpos (Nat.one_lt_pow ha.ne' (by omega))
      omega
    · rw [hsig a, hTs]; omega
  have hstep : ∀ P δ b, b < a → P = N * q ^ b → δ + S * sigmaPE q b = 2 * P → q * δ ≤ S →
      (∃ T ⊆ N.divisors, ∑ d ∈ T, d = S - q * δ) → False := by
    intro P δ b hb hP hδ hle hc
    have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
    have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
    have hEq : S * sigmaPE q (b + 1) = 2 * (P * q) + (S - q * δ) := by rw [hs1]; omega
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    rw [hPq] at hEq
    rcases Nat.lt_or_ge (b + 1) a with hlt' | hge
    · have := hdef (b + 1) hlt'
      omega
    · have hb1 : b + 1 = a := by omega
      subst hb1
      exact hcovF _ hc hEq
  intro f
  induction f with
  | zero => intro P δ b _ _ _ h; simp [walk] at h
  | succ f ih =>
    intro P δ b hb hP hδ h
    simp only [walk] at h
    have hPq : P * q = N * q ^ (b + 1) := by rw [hP, pow_succ, mul_assoc]
    split_ifs at h with h1 h2
    · have : N * q ^ (b + 1) ≤ N * q ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
      omega
    · exact hstep P δ b hb hP hδ h2 (covd_spec hv h)
    · have hs1 : S * sigmaPE q (b + 1) = q * (S * sigmaPE q b) + S := by rw [sigmaPE_succ_eq]; ring
      have hm : q * δ + q * (S * sigmaPE q b) = 2 * (P * q) := by rw [← mul_add, hδ]; ring
      have hb1 : b + 1 < a := by
        by_contra hc
        have hba : b + 1 = a := by omega
        subst hba
        rw [hs1] at hab
        rw [hPq] at hm
        omega
      refine ih (P * q) (q * δ - S) (b + 1) hb1 hPq ?_ h
      rw [hs1]; omega

/-- the r-range closed by a pair of intervals: N r is pseudoperfect when S - r (2N - S) = t1 + r t2 -/
private def pairHi (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  if iv2.1 ≤ iv2.2 ∧ iv1.1 + p ≤ iv1.2 + 1 ∧ p * (2 * N - S + iv2.1) + iv1.1 ≤ S ∧
      S ≤ iv1.2 + p * (2 * N - S + iv2.2) then
    min ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1)
  else 0

private def pairHiB (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : ℕ :=
  bif Nat.ble (iv1.1 + p) (iv1.2 + 1) && Nat.ble iv2.1 iv2.2 && Nat.ble (p * (2 * N - S + iv2.1) + iv1.1) S &&
      Nat.ble S (iv1.2 + p * (2 * N - S + iv2.2)) then
    (bif Nat.ble ((S - iv1.1) / (2 * N - S + iv2.1)) (iv1.2 + 1 - iv1.1) then (S - iv1.1) / (2 * N - S + iv2.1) else iv1.2 + 1 - iv1.1)
  else 0

private lemma pairHiB_eq (N S p : ℕ) (iv1 iv2 : ℕ × ℕ) : pairHiB N S p iv1 iv2 = pairHi N S p iv1 iv2 := by
  unfold pairHiB pairHi
  by_cases h1 : iv1.1 + p ≤ iv1.2 + 1 <;> by_cases h2 : iv2.1 ≤ iv2.2 <;>
    by_cases h3 : p * (2 * N - S + iv2.1) + iv1.1 ≤ S <;> by_cases h4 : S ≤ iv1.2 + p * (2 * N - S + iv2.2) <;>
    simp [h1, h2, h3, h4, Nat.ble_eq, Nat.min_def, Bool.cond_eq_ite]

private def maxOver (f : ℕ × ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => maxOver f xs (bif Nat.ble acc (f x) then f x else acc)

private lemma maxOver_spec (f : ℕ × ℕ → ℕ) :
    ∀ l acc, maxOver f l acc = acc ∨ ∃ x ∈ l, maxOver f l acc = f x
  | [], acc => Or.inl rfl
  | x :: xs, acc => by
    rcases maxOver_spec f xs (bif Nat.ble acc (f x) then f x else acc) with h | ⟨y, hy, h⟩
    · simp only [maxOver]
      rw [h]
      cases Nat.ble acc (f x)
      · left; rfl
      · right; exact ⟨x, by simp, rfl⟩
    · right
      exact ⟨y, List.mem_cons_of_mem _ hy, by simp only [maxOver]; exact h⟩

private def bestHi (N S p : ℕ) (ivs : List (ℕ × ℕ)) : ℕ :=
  maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0

private lemma bestHi_spec {N S p : ℕ} {ivs : List (ℕ × ℕ)} (h : 0 < bestHi N S p ivs) :
    ∃ iv1 ∈ ivs, ∃ iv2 ∈ ivs, pairHi N S p iv1 iv2 = bestHi N S p ivs := by
  unfold bestHi at h ⊢
  rcases maxOver_spec (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 with h1 | ⟨iv1, h1m', h1⟩
  · rw [h1] at h; omega
  have h1m : iv1 ∈ ivs := (List.mem_filter.mp h1m').1
  have h1' : maxOver (fun iv1 => maxOver (pairHiB N S p iv1) ivs 0) (ivs.filter (fun iv => Nat.ble (iv.1 + p) (iv.2 + 1))) 0 =
      maxOver (pairHiB N S p iv1) ivs 0 := h1
  rw [h1'] at h ⊢
  rcases maxOver_spec (pairHiB N S p iv1) ivs 0 with h2 | ⟨iv2, h2m, h2⟩
  · rw [h2] at h; omega
  exact ⟨iv1, h1m, iv2, h2m, by rw [h2, pairHiB_eq]⟩

private lemma pair_T {N q x : ℕ} {ivs : List (ℕ × ℕ)} {iv1 iv2 : ℕ × ℕ} (hv : ValidIvs N.divisors ivs)
    (h1 : iv1 ∈ ivs) (h2 : iv2 ∈ ivs) (hqP : q.Prime) (hndvd : ¬ q ∣ N) (hN0 : N ≠ 0)
    (hw : iv1.1 + q ≤ iv1.2 + 1) (hle : iv2.1 ≤ iv2.2) (hx1 : iv1.1 + q * iv2.1 ≤ x)
    (hx2 : x ≤ iv1.2 + q * iv2.2) : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = x := by
  have hne : N * q ≠ 0 := mul_ne_zero hN0 hqP.ne_zero
  refine validIvs_mink_one hqP.pos hw (hv iv1 h1) (hv iv2 h2) hle
    (Nat.divisors_subset_of_dvd hne (dvd_mul_right N q)) ?_ ?_ x hx1 hx2
  · intro b hb
    rw [Nat.mem_divisors] at hb ⊢
    refine ⟨?_, hne⟩
    rw [mul_comm N q]
    exact Nat.mul_dvd_mul_left q hb.1
  · intro a ha b _ hab
    apply hndvd
    exact (Dvd.intro b hab.symm).trans (Nat.dvd_of_mem_divisors ha)

private lemma pair_close {fs : List (ℕ × ℕ)} {N S q a : ℕ} (hN : N = pp fs) (hS : S = ps fs) (ha : 0 < a)
    (hpr : ∀ x ∈ fs ++ [(q, a)], x.1.Prime)
    (hpw : (fs ++ [(q, a)]).Pairwise (fun x y => x.1 < y.1))
    (hW : (pp (fs ++ [(q, a)])).Weird)
    (hD : ∀ d ∈ (pp (fs ++ [(q, a)])).properDivisors, d.Deficient) (hNS : S < 2 * N)
    (hqD : q * (2 * N - S) ≤ S)
    (hT : ∃ T ⊆ (N * q).divisors, ∑ d ∈ T, d = S - q * (2 * N - S)) : False := by
  have hqp : q.Prime := hpr (q, a) (by simp)
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  obtain ⟨hfpw, _, hcross⟩ := List.pairwise_append.mp hpw
  have hsig : ∑ d ∈ (N * q).divisors, d = S * sigmaPE q 1 := by
    have h1 := sigma_pp (fs ++ [(q, 1)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hfpr x hx
        · simp only [List.mem_singleton] at hx
          subst hx
          exact hqp)
      (List.pairwise_append.mpr ⟨hfpw, List.pairwise_singleton _ _, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hcross x hx (q, a) (by simp)⟩)
    rw [pp_append, pp_cons, pp_nil, ps_append, ps_cons, ps_nil, ← hN, ← hS, mul_one, mul_one, pow_one] at h1
    exact h1
  have hs1 : sigmaPE q 1 = 1 + q := by simp [sigmaPE]
  have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
  have hq2 := hqp.two_le
  have hcpos : 0 < N * q := Nat.mul_pos hNpos (by omega)
  have e1 : S * (1 + q) = S + q * S := by ring
  have e2 : 2 * (N * q) = q * (2 * N - S) + q * S := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hNS.le]; ring
  have e3 : N * 2 ≤ N * q := Nat.mul_le_mul_left N hq2
  have hn : pp (fs ++ [(q, a)]) = N * q ^ a := by rw [pp_append, pp_cons, pp_nil, ← hN, mul_one]
  rw [hn] at hW hD
  rcases Nat.lt_or_ge 1 a with ha2 | ha1
  · have hmem : N * q ∈ (N * q ^ a).properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.mul_dvd_mul_left N (dvd_pow_self q ha.ne'), ?_⟩
      apply Nat.mul_lt_mul_of_pos_left _ hNpos
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ a := Nat.pow_lt_pow_right hq2 ha2
    have hdef : ∑ d ∈ (N * q).properDivisors, d < N * q := hD _ hmem
    have hsplit : ∑ d ∈ (N * q).divisors, d = (∑ d ∈ (N * q).properDivisors, d) + N * q := by
      rw [← Nat.insert_self_properDivisors hcpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig, hs1] at hsplit
    omega
  · obtain rfl : a = 1 := by omega
    rw [pow_one] at hW hD
    obtain ⟨T, hT, hTs⟩ := hT
    have hab0 := two_lt_sigma hcpos hW
    apply hW.2
    refine pseudoperfect_of_complement hcpos hab0 (T := T) ?_ ?_
    · intro d hd
      have hdN := hT hd
      rw [Nat.mem_properDivisors]
      refine ⟨Nat.dvd_of_mem_divisors hdN, ?_⟩
      have hle := Nat.le_of_dvd hcpos (Nat.dvd_of_mem_divisors hdN)
      rcases Nat.lt_or_ge d (N * q) with h5 | h5
      · exact h5
      · have h6 : d ≤ ∑ x ∈ T, x := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
        omega
    · rw [hsig, hs1, hTs]; omega

private def lpLoop (fs : List (ℕ × ℕ)) (N S U : ℕ) (ivs : List (ℕ × ℕ)) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨ 10 ^ 21 ≤ N * p ^ (0 + 1) then
      some ws
    else if p ≤ bestHi N S p ivs then lpLoop fs N S U ivs f (nextOdd (bestHi N S p ivs)) ws
    else match (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
      | some a => lpLoop fs N S U ivs f (nextOdd ((S - a) / (2 * N - S))) ws
      | none =>
        if walk p S ivs 64 N (2 * N - S) then lpLoop fs N S U ivs f (p + 2) ws
        else if isComp p then lpLoop fs N S U ivs f (p + 2) ws
        else match loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => none
          | some ws' => lpLoop fs N S U ivs f (p + 2) ws'

private lemma lpLoop_sound {fs : List (ℕ × ℕ)} {N S U : ℕ} {ivs : List (ℕ × ℕ)}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hNS : S < 2 * N)
    (hv : ValidIvs N.divisors ivs) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → lpLoop fs N S U ivs f p ws = some ws' → Ext fs p U 1 := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [lpLoop] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = 0 := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    simp only [lpLoop] at h
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (0 + 1) ≤ 2 * N * (p - 1) ^ (0 + 1) ∨
        10 ^ 21 ≤ N * p ^ (0 + 1)
    · exact stop_false hN hS hp3 hall hlen' hU hpr hpw hlt hW hstop
    rw [if_neg hstop] at h
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hlen'
    try simp only at hpq h2q hqp hqodd ha
    have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    have hcore := lp_core hN hS hv ha hpr hpw hlt hW hD
    have hrec : ∀ p', p' % 2 = 1 → 3 ≤ p' → p' ≤ q → ∀ ws1 ws1',
        lpLoop fs N S U ivs f p' ws1 = some ws1' → False := by
      intro p' hp' hp3' hle ws1 ws1' h1
      exact ih p' ws1 ws1' hp' hp3' h1 [(q, a)] hU
        (by simp only [List.foldr_cons, List.foldr_nil, F]; exact ⟨hle, h2q, hqp, hqodd, ha, trivial⟩)
        hlen hpr hpw hlt hW hD
    have hD0 : 0 < 2 * N - S := by omega
    have hw0 : ∀ f', walk q S ivs f' N (2 * N - S) = true → False := fun f' hw =>
      hcore f' N (2 * N - S) 0 ha (by simp) (by simp only [sigmaPE]; omega) hw
    by_cases hbh : p ≤ bestHi N S p ivs
    · rw [if_pos hbh] at h
      obtain ⟨iv1, h1m, iv2, h2m, heq⟩ := bestHi_spec (N := N) (S := S) (p := p) (ivs := ivs) (by omega)
      by_cases hqh : q ≤ bestHi N S p ivs
      · rw [← heq] at hqh hbh
        unfold pairHi at hqh hbh
        split_ifs at hqh hbh with hc
        · obtain ⟨hle2, _, _, hhi⟩ := hc
          have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
          have hqP : q.Prime := hpr (q, a) (by simp)
          have hNpos : 0 < N := hN ▸ pp_pos fs (fun x hx => (hfpr x hx).pos)
          have hndvd : ¬ q ∣ N := by
            rw [hN]
            apply ndvd_pp hqP hfpr
            intro x hx
            exact (List.pairwise_append.mp hpw).2.2 x hx (q, a) (by simp)
          have hm1 : q ≤ (S - iv1.1) / (2 * N - S + iv2.1) := le_trans hqh (min_le_left _ _)
          have hm2 : q ≤ iv1.2 + 1 - iv1.1 := le_trans hqh (min_le_right _ _)
          have hA : q * (2 * N - S + iv2.1) ≤ S - iv1.1 := (Nat.le_div_iff_mul_le (by omega)).mp hm1
          have hB : p * (2 * N - S + iv2.2) ≤ q * (2 * N - S + iv2.2) := Nat.mul_le_mul_right _ hpq
          have hexp1 : q * (2 * N - S + iv2.1) = q * (2 * N - S) + q * iv2.1 := by ring
          have hexp2 : q * (2 * N - S + iv2.2) = q * (2 * N - S) + q * iv2.2 := by ring
          have hqD : q * (2 * N - S) ≤ S := by omega
          have hTx := pair_T (x := S - q * (2 * N - S)) hv h1m h2m hqP hndvd hNpos.ne' (by omega) hle2
            (by omega) (by omega)
          exact pair_close hN hS ha hpr hpw hW hD hNS hqD hTx
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    rw [if_neg hbh] at h
    cases hfl : (if p * (2 * N - S) ≤ S then findLo ivs (S - p * (2 * N - S)) else none) with
    | some a0 =>
      rw [hfl] at h
      simp only at h
      by_cases hpD : p * (2 * N - S) ≤ S
      swap
      · rw [if_neg hpD] at hfl; simp at hfl
      rw [if_pos hpD] at hfl
      obtain ⟨b0, hmem, h1, h2⟩ := findLo_spec hfl
      have hmp : p ≤ (S - a0) / (2 * N - S) := (Nat.le_div_iff_mul_le hD0).mpr (by omega)
      by_cases hqm : q ≤ (S - a0) / (2 * N - S)
      · have hqD : q * (2 * N - S) ≤ S - a0 :=
          le_trans (Nat.mul_le_mul_right _ hqm) (Nat.div_mul_le_self _ _)
        have hpq' : p * (2 * N - S) ≤ q * (2 * N - S) := Nat.mul_le_mul_right _ hpq
        have hcv : covd ivs (S - q * (2 * N - S)) = true := List.any_eq_true.mpr
          ⟨(a0, b0), hmem, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        apply hw0 1
        simp only [walk]
        split_ifs with h3 h4
        · rfl
        · exact hcv
        · omega
      · exact hrec _ (by unfold nextOdd; omega) (by unfold nextOdd; omega)
          (by unfold nextOdd; obtain ⟨j, hj⟩ := hqodd; omega) ws ws' h
    | none =>
      rw [hfl] at h
      simp only at h
      by_cases hw : walk p S ivs 64 N (2 * N - S) = true
      · rw [if_pos hw] at h
        rcases hcase with rfl | h2
        · exact hw0 64 hw
        · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
      · rw [if_neg hw] at h
        by_cases hd : isComp p = true
        · rw [if_pos hd] at h
          rcases hcase with rfl | h2
          · exact isComp_spec hqp hd
          · exact hrec (p + 2) (by omega) (by omega) h2 ws ws' h
        · rw [if_neg hd] at h
          cases hres : loopE leafG fs N S 0 p ivs 64 1 ivs ws with
          | none => rw [hres] at h; simp at h
          | some ws'' =>
            rw [hres] at h
            simp only at h
            rcases hcase with rfl | h2
            · exact loopE_sound leaf_sound hN hS hpos hp hp3 hv 64 1 ivs ws ws'' le_rfl (fun _ _ => by simpa using hv) hres a [] ha trivial
                rfl hpr hpw hlt hW hD
            · exact hrec (p + 2) (by omega) (by omega) h2 ws'' ws' h

private def go : ℕ → Fn
  | 0 => leafG
  | 1 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws
  | k + 2 => fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (go (k + 1)) fs N S (k + 1) U ivs 100000 start ws

private lemma go_sound : ∀ k, Sound (go k) k
  | 0 => leaf_sound
  | 1 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h
  | k + 2 => by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    simp only [go] at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (go_sound (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h

private lemma run_sound {k : ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (go k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact go_sound k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

theorem ext_split {fs : List (ℕ × ℕ)} {s m U k : ℕ} (h1 : Ext fs s m k) (h2 : Ext fs m U k) :
    Ext fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y :: ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y :: ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons, F] at hF ⊢
      exact ⟨by omega, hF.2⟩

theorem ext_peel {fs : List (ℕ × ℕ)} {s U k p E : ℕ} (hp : p.Prime) (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) (p + 2) 0 k)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * (p + 2) ^ k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    by_cases haE : a ≤ E
    · have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
      rw [e1] at hpr hpw hlt hW hD
      exact h3 a ha haE ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
    · have hall := foldr_all ys _ hF'
      have h5 := tail_size ys hall
      rw [hlen'] at h5
      have h6 : p ^ (E + 1) ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
      have h7 : pp fs * p ^ (E + 1) * (p + 2) ^ k ≤ pp fs * p ^ a * pp ys :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
      rw [pp_append, pp_cons] at hlt
      have h8 : pp fs * (p ^ a * pp ys) = pp fs * p ^ a * pp ys := by ring
      exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩

theorem ext_all_e {fs : List (ℕ × ℕ)} {p s U k E : ℕ} (hp : 0 < p)
    (hE : 10 ^ 21 ≤ pp fs * p ^ (E + 1) * s ^ k)
    (h : ∀ e, 0 < e → e ≤ E → Ext (fs ++ [(p, e)]) s U k) :
    ∀ e, 0 < e → Ext (fs ++ [(p, e)]) s U k := by
  intro e he
  by_cases heE : e ≤ E
  · exact h e he heE
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hall := foldr_all ys _ hF
  have h5 := tail_size ys hall
  rw [hlen] at h5
  have h6 : p ^ (E + 1) ≤ p ^ e := Nat.pow_le_pow_right hp (by omega)
  have h7 : pp fs * p ^ (E + 1) * s ^ k ≤ pp fs * p ^ e * pp ys :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h6) h5
  rw [pp_append, pp_append, pp_cons, pp_nil] at hlt
  have h8 : pp fs * (p ^ e * 1) * pp ys = pp fs * p ^ e * pp ys := by ring
  exact lt_irrefl _ (lt_of_le_of_lt (hE.trans (h7.trans h8.symm.le)) hlt)

theorem ext_peel' {fs : List (ℕ × ℕ)} {s U k p : ℕ} (hodd : p % 2 = 1)
    (h1 : Ext fs s p (k + 1)) (h2 : Ext fs (p + 2) U (k + 1))
    (h3 : ∀ e, 0 < e → Ext (fs ++ [(p, e)]) (p + 2) 0 k) : Ext fs s U (k + 1) := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  have hF0 := hF
  simp only [List.foldr_cons, F] at hF0
  obtain ⟨hsq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
  have hlen' : ys.length = k := by simpa using hlen
  rcases lt_trichotomy q p with hqlt | heq | hgt
  · exact h1 _ (Or.inr (by simpa using hqlt)) hF hlen hpr hpw hlt hW hD
  · rw [heq] at hF' hpr hpw hlt hW hD
    have e1 : fs ++ (p, a) :: ys = (fs ++ [(p, a)]) ++ ys := by simp
    rw [e1] at hpr hpw hlt hW hD
    exact h3 a ha ys (Or.inl rfl) hF' hlen' hpr hpw hlt hW hD
  · have hge : p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
    refine h2 _ hU ?_ hlen hpr hpw hlt hW hD
    simp only [List.foldr_cons, F]
    exact ⟨hge, h2q, hqp, hqodd, ha, hF'⟩


/- Part 4 (worker s175): premise covers inside the search.
A cover pattern (slots, next, rem) is a premise of the link. When the search reaches a prefix that
matches the slots with rem primes left, the premise closes every case from next on, so the search
only runs below next. -/

def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

theorem ext_empty {fs : List (ℕ × ℕ)} {p k : ℕ} (hp : 0 < p) : Ext fs p p (k + 1) := by
  intro ys hU hF hlen _ _ _ _ _
  rcases ys with _ | ⟨⟨q, a⟩, ys⟩
  · simp at hlen
  simp only [List.foldr_cons, F] at hF
  obtain ⟨hpq, _⟩ := hF
  rcases hU with h | h
  · omega
  · have h2 := h (q, a) (by simp)
    simp only at h2
    omega

private def matchS : List (ℕ × ℕ × Bool) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | s :: ss, x :: xs => (Nat.beq s.1 x.1 && Nat.ble s.2.1 x.2 && (!s.2.2 || Nat.beq s.2.1 x.2)) && matchS ss xs
  | _, _ => false

private lemma matchS_spec : ∀ (ss : List (ℕ × ℕ × Bool)) (xs : List (ℕ × ℕ)), matchS ss xs = true →
    (∀ x ∈ xs, x.1.Prime) →
    List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) ss xs
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, h, _ => by simp [matchS] at h
  | _ :: _, [], h, _ => by simp [matchS] at h
  | s :: ss, x :: xs, h, hp => by
    simp only [matchS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine List.Forall₂.cons ⟨hp x (by simp), h1, h2, fun hx => ?_⟩
      (matchS_spec ss xs h4 (fun y hy => hp y (by simp [hy])))
    rcases h3 with h3 | h3
    · rw [hx] at h3; cases h3
    · exact h3

private def covN (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) (fs : List (ℕ × ℕ)) (k : ℕ) : Option ℕ :=
  (pats.find? (fun P => Nat.beq P.2.2 k && matchS P.1 fs)).map (fun P => P.2.1)

private def PatsOK (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) : Prop :=
  ∀ P ∈ pats, Closes P.1 P.2.1 P.2.2 (10 ^ 21)

private lemma covN_ext {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} {fs : List (ℕ × ℕ)} {k nx : ℕ}
    (hP : PatsOK pats) (h : covN pats fs k = some nx) : Ext fs nx 0 k := by
  unfold covN at h
  rcases hf : pats.find? (fun P => Nat.beq P.2.2 k && matchS P.1 fs) with _ | P
  · rw [hf] at h; cases h
  rw [hf] at h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  have hmem := List.mem_of_find?_eq_some hf
  have hpr := List.find?_some hf
  simp only [Bool.and_eq_true, Nat.beq_eq] at hpr
  obtain ⟨hk, hm⟩ := hpr
  intro ys _ hF hlen hpr' hpw hlt hW hD
  exact hP P hmem fs ys ⟨matchS_spec P.1 fs hm (fun x hx => hpr' x (List.mem_append_left _ hx)), hF,
    hlen.trans hk.symm⟩ ⟨hpr', hpw⟩ hlt hW hD

private lemma foldr_mono : ∀ (ys : List (ℕ × ℕ)) {s t : ℕ}, s ≤ t →
    ys.foldr F (fun _ => True) t → ys.foldr F (fun _ => True) s
  | [], _, _, _, h => h
  | y :: ys, s, t, hst, h => by
    simp only [List.foldr_cons, F] at h ⊢
    exact ⟨le_trans hst h.1, h.2⟩

private lemma ext_up {fs : List (ℕ × ℕ)} {s t U k : ℕ} (h : Ext fs s 0 k) (hst : s ≤ t) : Ext fs t U k := by
  intro ys _ hF hlen hpr hpw hlt hW hD
  exact h ys (Or.inl rfl) (foldr_mono ys hst hF) hlen hpr hpw hlt hW hD

private def wrap (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) (k : ℕ) (g : Fn) : Fn :=
  fun fs N S start U ivs ws =>
    match covN pats fs k with
    | none => g fs N S start U ivs ws
    | some nx => if nx ≤ start then some ws else
        if U ≠ 0 ∧ U ≤ nx then g fs N S start U ivs ws else g fs N S start nx ivs ws

private lemma wrap_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} {k : ℕ} {g : Fn}
    (hP : PatsOK pats) (hg : Sound g k) : Sound (wrap pats k g) k := by
  intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
  unfold wrap at h
  rcases hc : covN pats fs k with _ | nx
  · rw [hc] at h; exact hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv
  · rw [hc] at h
    simp only at h
    have hcov := covN_ext hP hc
    by_cases h1 : nx ≤ start
    · exact ext_up hcov h1
    · rw [if_neg h1] at h
      by_cases h2 : U ≠ 0 ∧ U ≤ nx
      · rw [if_pos h2] at h; exact hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv
      · rw [if_neg h2] at h
        exact ext_split (hg _ _ _ _ _ _ _ _ h hN hS hpos hodd h3 hv) (ext_up hcov le_rfl)

private def goW (pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)) : ℕ → Fn
  | 0 => wrap pats 0 leafG
  | 1 => wrap pats 1 (fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else lpLoop fs N S U ivs 100000 start ws)
  | k + 2 => wrap pats (k + 2) (fun fs N S start U ivs ws =>
    if 2 * N ≤ S then some ws else loopP (goW pats (k + 1)) fs N S (k + 1) U ivs 100000 start ws)

private lemma goW_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) :
    ∀ k, Sound (goW pats k) k
  | 0 => wrap_sound hP leaf_sound
  | 1 => wrap_sound hP (by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    dsimp only at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact lpLoop_sound hN hS hpos (by omega) hv 100000 start ws ws' hodd h3 h)
  | k + 2 => wrap_sound hP (by
    intro fs N S start U ivs ws ws' h hN hS hpos hodd h3 hv
    dsimp only at h
    by_cases hNS : 2 * N ≤ S
    · exact prune_ext hN hS hNS
    · rw [if_neg hNS] at h
      exact loopP_sound (goW_sound hP (k + 1)) hN hS hpos hv 100000 start ws ws' hodd h3 h)

private lemma runW_sound {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs : List (ℕ × ℕ)} {N S start U : ℕ} {dl : List ℕ}
    {ws : List (List ℕ)} {ivs : List (ℕ × ℕ)} (h : (goW pats k fs N S start U ivs ws).isSome = true)
    (hI : subsetSumIvs dl = ivs) (hdl : nodupBool dl = true) (hdv : dl.all (fun d => decide (N % d = 0)) = true)
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hodd : start % 2 = 1)
    (h3 : 3 ≤ start) (hN0 : 0 < N) : Ext fs start U k := by
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs N.divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs dl (nodup_of_nodupBool hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact goW_sound hP k fs N S start U _ ws ws' h' hN hS hpos hodd h3 hv

private def divL : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: t => (List.range (e + 1)).flatMap (fun a => (divL t).map (fun d => p ^ a * d))

private lemma pp_le_of {l1 l2 : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun x y : ℕ × ℕ => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) l1 l2) : pp l1 ≤ pp l2 := by
  induction h with
  | nil => exact le_rfl
  | @cons x y t1 t2 hxy _ ih =>
    obtain ⟨h1, h2, h3⟩ := hxy
    rcases x with ⟨p, e⟩
    rcases y with ⟨q, f⟩
    simp only at h1 h2 h3
    subst h1
    rw [pp_cons, pp_cons]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right h3 h2) ih

private lemma ext_kill {l1 l2 : List (ℕ × ℕ)} {s U k : ℕ}
    (hle : List.Forall₂ (fun x y : ℕ × ℕ => x.1 = y.1 ∧ x.2 ≤ y.2 ∧ 0 < x.1) l1 l2)
    (hk : 10 ^ 21 ≤ pp l1 * s ^ k) : Ext l2 s U k := by
  intro ys _ hF hlen _ _ hlt _ _
  have h5 := tail_size ys (foldr_all ys _ hF)
  rw [hlen] at h5
  rw [pp_append] at hlt
  have := Nat.mul_le_mul (pp_le_of hle) h5
  omega

/- Cheaper root check: divisors built already sorted (descending) by merging, nodup read off strict order. -/
private def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys => bif Nat.ble y x then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

private def powsMerge (p : ℕ) (acc : List ℕ) : ℕ → List ℕ
  | 0 => acc
  | e + 1 => mergeF (acc.length * (e + 2)) (acc.map (fun d => d * p ^ (e + 1))) (powsMerge p acc e)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ :=
  fs.foldr (fun pe acc => powsMerge pe.1 acc pe.2) [1]

private def sdec : List ℕ → Bool
  | x :: y :: t => Nat.blt y x && sdec (y :: t)
  | _ => true

private lemma sdec_pw : ∀ l : List ℕ, sdec l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: t, h => by
    simp only [sdec, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := sdec_pw (y :: t) h.2
    refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans ((List.pairwise_cons.mp ih).1 z hz) h.1

private lemma sdec_nodup {l : List ℕ} (h : sdec l = true) : l.Nodup :=
  (sdec_pw l h).imp (fun hab => ne_of_gt hab)

private def RootS (fs gs : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)) : Bool :=
  decide (subsetSumIvs (divsS gs) = ivs) && sdec (divsS gs) &&
    (divsS gs).all (fun d => decide (pp fs % d = 0)) && fs.all (fun x => decide (0 < x.2)) && decide (0 < pp fs)

private lemma runS {pats : List (List (ℕ × ℕ × Bool) × ℕ × ℕ)} (hP : PatsOK pats) {k : ℕ}
    {fs gs : List (ℕ × ℕ)} {ivs : List (ℕ × ℕ)} {s u : ℕ} {ws : List (List ℕ)}
    (hR : RootS fs gs ivs = true) (h : (goW pats k fs (pp fs) (ps fs) s u ivs ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s u k := by
  simp only [RootS, Bool.and_eq_true, decide_eq_true_eq] at hR
  obtain ⟨⟨⟨⟨hI, hdl⟩, hdv⟩, hpos⟩, hN0⟩ := hR
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  have hv : ValidIvs (pp fs).divisors ivs := by
    rw [← hI]
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (sdec_nodup hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hN0.ne'⟩
  exact goW_sound hP k fs (pp fs) (ps fs) s u _ ws ws' h' rfl rfl
    (fun x hx => by simpa using List.all_eq_true.mp hpos x hx) hodd h3 hv

/- Part 5 (this box): the inexact slots are enumerated inside kernel checks. `eLoop` runs through every exponent of
one slot until the size cap closes the rest and `eAllG` nests it over the slots; each full prefix is searched by
`goW` with no premise patterns. Subset-sum intervals: the leading prime powers (at most 128 divisors) take exact
intervals from the table `PT` (checked once per entry by `RootI`, keeping the intervals of width at least 50),
and the remaining prime powers extend them by interval-Minkowski steps (`extIvs`, from `validIvs_step`). The top
check runs the slots down to a split depth and hands each prefix to the chunk checks, found by `memP`. -/

private lemma all_app {α : Type} {p : α → Bool} {l1 l2 : List α} (h1 : l1.all p = true)
    (h2 : l2.all p = true) : (l1 ++ l2).all p = true := by
  rw [List.all_append, h1, h2]; rfl

private def pruneIvs (w : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ivs.filter (fun iv => Nat.ble w (iv.2 - iv.1))

private lemma validIvs_prune {S : Finset ℕ} {w : ℕ} {ivs : List (ℕ × ℕ)} (h : ValidIvs S ivs) :
    ValidIvs S (pruneIvs w ivs) :=
  fun iv hiv => h iv (List.mem_filter.mp hiv).1

/-- intervals for `N * p ^ e` from those of `N`, by `e` interval-Minkowski steps (`validIvs_step`) -/
private def powIvs (ivs : List (ℕ × ℕ)) (p : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => ivs
  | e + 1 => minkIvs ivs p (powIvs ivs p e)

private def extIvs (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => ivs
  | (p, e) :: t => extIvs (powIvs ivs p e) t

/-- how many leading prime powers get exact subset-sum intervals (at most `lim` divisors) -/
private def cutN (lim acc : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, e) :: t => if acc * (e + 1) ≤ lim then cutN lim (acc * (e + 1)) t + 1 else 0

private lemma validIvs_pow {N p : ℕ} {ivs : List (ℕ × ℕ)} (hpP : p.Prime) (hndvd : ¬ p ∣ N) (hN0 : N ≠ 0)
    (hv : ValidIvs N.divisors ivs) : ∀ e, ValidIvs (N * p ^ e).divisors (powIvs ivs p e)
  | 0 => by rw [pow_zero, mul_one]; exact hv
  | e + 1 => validIvs_step hpP hndvd hN0 hv (validIvs_pow hpP hndvd hN0 hv e)

private lemma validIvs_ext : ∀ (post pre : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)),
    (∀ x ∈ pre ++ post, x.1.Prime) → (pre ++ post).Pairwise (fun x y => x.1 < y.1) →
    ValidIvs (pp pre).divisors ivs → ValidIvs (pp (pre ++ post)).divisors (extIvs ivs post)
  | [], pre, ivs, _, _, hv => by rw [List.append_nil]; exact hv
  | (p, e) :: t, pre, ivs, hpr, hpw, hv => by
    have hpP : p.Prime := hpr (p, e) (by simp)
    have hN0 : pp pre ≠ 0 := (pp_pos pre (fun x hx => (hpr x (List.mem_append_left _ hx)).pos)).ne'
    have hndvd : ¬ p ∣ pp pre := ndvd_pp hpP (fun x hx => hpr x (List.mem_append_left _ hx))
      (fun x hx => (List.pairwise_append.mp hpw).2.2 x hx (p, e) (by simp))
    have h1 := validIvs_pow hpP hndvd hN0 hv e
    have heq : pre ++ (p, e) :: t = (pre ++ [(p, e)]) ++ t := by simp
    rw [heq] at hpr hpw ⊢
    have h2 : pp (pre ++ [(p, e)]) = pp pre * p ^ e := by rw [pp_append, pp_cons, pp_nil, mul_one]
    exact validIvs_ext t (pre ++ [(p, e)]) _ hpr hpw (by rw [h2]; exact h1)

/-- Boolean list equality and lookups (no `Decidable` proof terms in the kernel run) -/
private def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a.1 b.1 && Nat.beq a.2 b.2 && eqP as bs
  | _, _ => false

private lemma eqP_eq : ∀ {l1 l2 : List (ℕ × ℕ)}, eqP l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqP] at h
  | _ :: _, [], h => by simp [eqP] at h
  | a :: as, b :: bs, h => by
    simp only [eqP, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [Prod.ext h1 h2, eqP_eq h3]

private def memP (g : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) → Bool
  | [] => false
  | x :: t => eqP g x || memP g t

private lemma memP_mem : ∀ {g : List (ℕ × ℕ)} {T : List (List (ℕ × ℕ))}, memP g T = true → g ∈ T
  | _, [], h => by simp [memP] at h
  | g, x :: t, h => by
    simp only [memP, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [eqP_eq h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (memP_mem h)

private def findP (pre : List (ℕ × ℕ)) : List (List (ℕ × ℕ) × List (ℕ × ℕ)) → Option (List (ℕ × ℕ))
  | [] => none
  | x :: t => bif eqP pre x.1 then some x.2 else findP pre t

private lemma findP_mem : ∀ {pre ivs : List (ℕ × ℕ)} {PT : List (List (ℕ × ℕ) × List (ℕ × ℕ))},
    findP pre PT = some ivs → (pre, ivs) ∈ PT
  | _, _, [], h => by simp [findP] at h
  | pre, ivs, x :: t, h => by
    simp only [findP] at h
    cases hb : eqP pre x.1 with
    | true =>
      rw [hb] at h
      simp only [cond_true, Option.some.injEq] at h
      rw [eqP_eq hb, ← h]; exact List.mem_cons_self ..
    | false =>
      rw [hb] at h
      simp only [cond_false] at h
      exact List.mem_cons_of_mem _ (findP_mem h)

/-- a table entry: exact subset-sum intervals of the divisors of `pp pre`, kept when at least `w` wide -/
private def RootI (w : ℕ) (x : List (ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  x.2.isEmpty || (decide (pruneIvs w (subsetSumIvs (divsS x.1)) = x.2) && sdec (divsS x.1) &&
    (divsS x.1).all (fun d => decide (pp x.1 % d = 0)))

private lemma runP {k j s w : ℕ} {fs : List (ℕ × ℕ)} {ws : List (List ℕ)} {ivs0 : List (ℕ × ℕ)}
    (hR : RootI w (fs.take j, ivs0) = true) (hpos : fs.all (fun x => decide (0 < x.2)) = true)
    (h : (goW [] k fs (pp fs) (ps fs) s 0 (extIvs ivs0 (fs.drop j)) ws).isSome = true)
    (hodd : s % 2 = 1) (h3 : 3 ≤ s) : Ext fs s 0 k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  have hfpr : ∀ x ∈ fs, x.1.Prime := fun x hx => hpr x (List.mem_append_left _ hx)
  have hfpw : fs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
  have ht : fs.take j ++ fs.drop j = fs := List.take_append_drop j fs
  have hpre0 : 0 < pp (fs.take j) := pp_pos _ (fun x hx => (hfpr x (List.mem_of_mem_take hx)).pos)
  have hv0 : ValidIvs (pp (fs.take j)).divisors ivs0 := by
    rcases ivs0 with _ | ⟨iv1, ivs1⟩
    · intro iv hiv; simp at hiv
    simp only [RootI, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hR
    obtain ⟨⟨hI, hdl⟩, hdv⟩ := hR
    rw [← hI]
    apply validIvs_prune
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (sdec_nodup hdl))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := List.all_eq_true.mp hdv d hd
    simp only [decide_eq_true_eq] at h4
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hpre0.ne'⟩
  have hv := validIvs_ext (fs.drop j) (fs.take j) _ (by rw [ht]; exact hfpr) (by rw [ht]; exact hfpw) hv0
  rw [ht] at hv
  obtain ⟨ws', h'⟩ := Option.isSome_iff_exists.mp h
  exact goW_sound (pats := []) (fun P hP => by simp at hP) k fs (pp fs) (ps fs) s 0 _ ws ws' h' rfl rfl
    (fun x hx => by simpa using List.all_eq_true.mp hpos x hx) hodd h3 hv ys hU hF hlen hpr hpw hlt hW hD

private lemma ext_big {l : List (ℕ × ℕ)} {s U k : ℕ} (hk : 10 ^ 21 ≤ pp l * s ^ k) : Ext l s U k := by
  intro ys _ hF hlen _ _ hlt _ _
  have h5 := tail_size ys (foldr_all ys _ hF)
  rw [hlen] at h5
  rw [pp_append] at hlt
  have := Nat.mul_le_mul (le_refl (pp l)) h5
  omega

private lemma prod_le_pp_zip : ∀ (qs es : List ℕ), es.length = qs.length → (∀ e ∈ es, 0 < e) →
    qs.prod ≤ pp (qs.zip es)
  | [], _, _, _ => by simp [pp_nil]
  | _ :: _, [], h, _ => by simp at h
  | q :: qs, e :: es, h, he => by
    rw [List.zip_cons_cons, pp_cons, List.prod_cons]
    have h1 : q ≤ q ^ e := Nat.le_self_pow (he e (by simp)).ne' q
    have h2 := prod_le_pp_zip qs es (by simpa using h) (fun x hx => he x (by simp [hx]))
    exact Nat.mul_le_mul h1 h2

private def eLoop (chk : List (ℕ × ℕ) → Bool) (fs : List (ℕ × ℕ)) (q m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, e => Nat.ble (10 ^ 21) (pp fs * q ^ e * m) || (chk (fs ++ [(q, e)]) && eLoop chk fs q m f (e + 1))

private def Good (s k : ℕ) (qs : List ℕ) (g : List (ℕ × ℕ)) : Prop :=
  ∀ es : List ℕ, es.length = qs.length → (∀ e ∈ es, 0 < e) → Ext (g ++ qs.zip es) s 0 k

/-- run through the exponents of the slots `qs` (the slots `qs2` follow later), handing each full prefix to `leaf` -/
private def eAllG (leaf : List (ℕ × ℕ) → Bool) (qs2 : List ℕ) (s k : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], fs => leaf fs
  | q :: qs, fs => eLoop (eAllG leaf qs2 s k qs) fs q (qs.prod * (qs2.prod * s ^ k)) 64 1

private def leafP (PT : List (List (ℕ × ℕ) × List (ℕ × ℕ))) (s k : ℕ) (W : List (ℕ × ℕ) → List (List ℕ))
    (g : List (ℕ × ℕ)) : Bool :=
  match findP (g.take (cutN 128 1 g)) PT with
  | none => false
  | some ivs0 => g.all (fun x => decide (0 < x.2)) &&
      (goW [] k g (pp g) (ps g) s 0 (extIvs ivs0 (g.drop (cutN 128 1 g))) (W g)).isSome

private lemma eLoop_sound {chk : List (ℕ × ℕ) → Bool} {fs : List (ℕ × ℕ)} {q m s k : ℕ} {qs : List ℕ}
    (hq : 0 < q) (hm : m = qs.prod * s ^ k)
    (hchk : ∀ g, chk g = true → ∀ es : List ℕ, es.length = qs.length → (∀ e ∈ es, 0 < e) →
      Ext (g ++ qs.zip es) s 0 k) :
    ∀ f e0, eLoop chk fs q m f e0 = true → ∀ e, e0 ≤ e → ∀ es : List ℕ, es.length = qs.length →
      (∀ x ∈ es, 0 < x) → Ext (fs ++ (q, e) :: qs.zip es) s 0 k := by
  intro f
  induction f with
  | zero => intro e0 h; simp [eLoop] at h
  | succ f ih =>
    intro e0 h e he es hl hpos
    simp only [eLoop, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    rcases h with hbig | ⟨hc, hrest⟩
    · apply ext_big
      have h2 := prod_le_pp_zip qs es hl hpos
      have h3 : q ^ e0 ≤ q ^ e := Nat.pow_le_pow_right hq he
      rw [pp_append, pp_cons]
      calc 10 ^ 21 ≤ pp fs * q ^ e0 * m := hbig
        _ = pp fs * q ^ e0 * qs.prod * s ^ k := by rw [hm]; ring
        _ ≤ pp fs * (q ^ e * pp (qs.zip es)) * s ^ k := by
          apply Nat.mul_le_mul_right
          rw [← mul_assoc]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
    · rcases Nat.eq_or_lt_of_le he with rfl | hlt
      · have heq : fs ++ (q, e0) :: qs.zip es = (fs ++ [(q, e0)]) ++ qs.zip es := by simp
        rw [heq]
        exact hchk _ hc es hl hpos
      · exact ih (e0 + 1) hrest e hlt es hl hpos

private lemma eAllG_sound {leaf : List (ℕ × ℕ) → Bool} {qs2 : List ℕ} {s k : ℕ}
    (hleaf : ∀ g, leaf g = true → Good s k qs2 g) :
    ∀ (qs : List ℕ), (∀ q ∈ qs, 0 < q) → ∀ fs, eAllG leaf qs2 s k qs fs = true → Good s k (qs ++ qs2) fs
  | [], _, fs, h => hleaf fs h
  | q :: qs, hq, fs, h => by
    intro es hl hpos
    rcases es with _ | ⟨e, es⟩
    · simp at hl
    simp only [eAllG] at h
    show Ext (fs ++ (q, e) :: (qs ++ qs2).zip es) s 0 k
    exact eLoop_sound (qs := qs ++ qs2) (hq q (by simp)) (by rw [List.prod_append]; ring)
      (fun g hg => eAllG_sound hleaf qs (fun x hx => hq x (by simp [hx])) g hg)
      64 1 h e (hpos e (by simp)) es (by simpa using hl) (fun x hx => hpos x (by simp [hx]))

private lemma leafP_good {PT : List (List (ℕ × ℕ) × List (ℕ × ℕ))} {s k : ℕ} {W : List (ℕ × ℕ) → List (List ℕ)}
    (hPT : PT.all (RootI 50) = true) (hodd : s % 2 = 1) (h3 : 3 ≤ s)
    (g : List (ℕ × ℕ)) (h : leafP PT s k W g = true) : Good s k [] g := by
  intro es _ _
  rw [List.zip_nil_left, List.append_nil]
  unfold leafP at h
  rcases hf : findP (g.take (cutN 128 1 g)) PT with _ | ivs0
  · simp [hf] at h
  · simp only [hf, Bool.and_eq_true] at h
    exact runP (List.all_eq_true.mp hPT _ (findP_mem hf)) h.1 h.2 hodd h3

private lemma low_good {PT : List (List (ℕ × ℕ) × List (ℕ × ℕ))} {s k : ℕ} {W : List (ℕ × ℕ) → List (List ℕ)}
    (hPT : PT.all (RootI 50) = true) (hodd : s % 2 = 1) (h3 : 3 ≤ s)
    {qs2 : List ℕ} (hq : ∀ q ∈ qs2, 0 < q) (g : List (ℕ × ℕ))
    (h : eAllG (leafP PT s k W) [] s k qs2 g = true) : Good s k qs2 g := by
  have h1 := eAllG_sound (leafP_good (W := W) hPT hodd h3) qs2 hq g h
  rwa [List.append_nil] at h1

private lemma mem_good {s k : ℕ} {qs2 : List ℕ} {T : List (List (ℕ × ℕ))} {P : List (ℕ × ℕ) → Bool}
    (hP : ∀ g, P g = true → Good s k qs2 g) (hT : T.all P = true) (g : List (ℕ × ℕ))
    (h : memP g T = true) : Good s k qs2 g :=
  hP g (List.all_eq_true.mp hT g (memP_mem h))

private def WL : List (List (ℕ × ℕ) × List (List ℕ)) :=
  []

private def Wf (fs : List (ℕ × ℕ)) : List (List ℕ) :=
  match WL.find? (fun x => eqP x.1 fs) with
  | some x => x.2
  | none => []

private def PT0 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 1)], [(31, 123567794), (124158286, 247726049)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1)], [(31, 2519264), (2641696, 5160929)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 2)], [(31, 78259394), (81891646, 160151009)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 3)], [(31, 2426203424), (2538640096, 4964843489)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1)], [(50, 76015), (85265, 161230)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 1)], [(31, 58158794), (60758326, 118917089)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 2)], [(50, 1756165), (1959995, 3716110)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 1)], [(31, 1337867984), (1397440816, 2735308769)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 3)], [(50, 40399615), (45078785, 85478350)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 4)], [(50, 929198965), (1036810955, 1966009870)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 5)], [(50, 21371584015), (23846650865, 45218234830)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 6)], [(50, 491546440165), (548472968795, 1040019408910)]),
   ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 7)], [(50, 11305568131615), (12614878281185, 23920446412750)]),
   ([(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 1)], [(31, 48124622), (50191666, 98316257)]),
   ([(3, 1), (5, 1), (13, 1), (19, 2), (23, 1)], [(50, 1453249), (1619135, 3072334)]),
   ([(3, 1), (5, 1), (13, 1), (19, 2), (23, 2)], [(50, 33553843), (37239005, 70792798)]),
   ([(3, 1), (5, 1), (13, 1), (19, 2), (23, 3)], [(50, 771867505), (856496015, 1628363470)]),
   ([(3, 1), (5, 1), (13, 1), (19, 2), (23, 4)], [(50, 17753081731), (19699407245, 37452488926)]),
   ([(3, 1), (5, 1), (13, 1), (19, 2)], [(50, 57571), (70445, 127966)]),
   ([(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 1)], [(31, 914626424), (953641096, 1868267489)]),
   ([(3, 1), (5, 1), (13, 1), (19, 3), (23, 1)], [(50, 27620695), (30762665, 58383310)]),
   ([(3, 1), (5, 1), (13, 1), (19, 3), (23, 2)], [(50, 637709725), (707540195, 1345249870)]),
   ([(3, 1), (5, 1), (13, 1), (19, 3), (23, 3)], [(50, 14669757415), (16273423385, 30943180750)]),
   ([(3, 1), (5, 1), (13, 1), (19, 3)], [(50, 1095085), (1337555, 2432590)]),
   ([(3, 1), (5, 1), (13, 1), (19, 4), (23, 1)], [(50, 524802169), (584489735, 1109291854)]),
   ([(3, 1), (5, 1), (13, 1), (19, 4), (23, 2)], [(50, 12116671483), (13443262805, 25559934238)]),
   ([(3, 1), (5, 1), (13, 1), (19, 4)], [(50, 20807851), (25412645, 46220446)]),
   ([(3, 1), (5, 1), (13, 1), (19, 5), (23, 1)], [(50, 9971250175), (11105304065, 21076554190)]),
   ([(3, 1), (5, 1), (13, 1), (19, 5)], [(50, 395350405), (482839355, 878189710)]),
   ([(3, 1), (5, 1), (13, 1), (19, 6), (23, 1)], [(50, 189453762289), (211000776335, 400454538574)]),
   ([(3, 1), (5, 1), (13, 1), (19, 6)], [(50, 7511658931), (9173946845, 16685605726)]),
   ([(3, 1), (5, 1), (13, 1), (19, 7), (23, 1)], [(50, 3599621492455), (4009014749465, 7608636241870)]),
   ([(3, 1), (5, 1), (13, 1), (19, 7)], [(50, 142721520925), (174304989155, 317026510030)])]

private theorem p0 : PT0.all (RootI 50) = true := by decide +kernel

private def PT1 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([(3, 1), (5, 1), (13, 1), (19, 8)], [(50, 2711708898811), (3311794793045, 6023503691806)]),
   ([(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 1)], [(31, 33119444), (34341676, 67461089)]),
   ([(3, 1), (5, 1), (13, 2), (19, 1), (23, 1)], [(50, 1000315), (1107845, 2108110)]),
   ([(3, 1), (5, 1), (13, 2), (19, 1), (23, 2)], [(50, 23096185), (25479335, 48575470)]),
   ([(3, 1), (5, 1), (13, 2), (19, 1), (23, 3)], [(50, 531301195), (586023605, 1117324750)]),
   ([(3, 1), (5, 1), (13, 2), (19, 1), (23, 4)], [(50, 12220016425), (13478541815, 25698558190)]),
   ([(3, 1), (5, 1), (13, 2), (19, 1)], [(50, 39625), (48215, 87790)]),
   ([(3, 1), (5, 1), (13, 2), (19, 2), (23, 1)], [(50, 19112293), (21048155, 40160398)]),
   ([(3, 1), (5, 1), (13, 2), (19, 2), (23, 2)], [(50, 441257191), (484106465, 925363606)]),
   ([(3, 1), (5, 1), (13, 2), (19, 2)], [(50, 758167), (915185, 1673302)]),
   ([(3, 1), (5, 1), (13, 2), (19, 3), (23, 1)], [(50, 363239875), (399914045, 763153870)]),
   ([(3, 1), (5, 1), (13, 2), (19, 3)], [(50, 14410465), (17387615, 31798030)]),
   ([(3, 1), (5, 1), (13, 2), (19, 4), (23, 1)], [(50, 6901663933), (7598365955, 14500029838)]),
   ([(3, 1), (5, 1), (13, 2), (19, 4)], [(50, 273804127), (330363785, 604167862)]),
   ([(3, 1), (5, 1), (13, 2), (19, 5)], [(50, 5202283705), (6276911015, 11479194670)]),
   ([(3, 1), (5, 1), (13, 2), (19, 6)], [(50, 98843395687), (119261308385, 218104704022)]),
   ([(3, 1), (5, 1), (13, 2), (19, 7)], [(50, 1878024523345), (2265964858415, 4143989381710)]),
   ([(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 1)], [(31, 430921784), (446441416, 877363169)]),
   ([(3, 1), (5, 1), (13, 3), (19, 1), (23, 1)], [(50, 13016215), (14401385, 27417550)]),
   ([(3, 1), (5, 1), (13, 3), (19, 1), (23, 2)], [(50, 300516445), (331230755, 631747150)]),
   ([(3, 1), (5, 1), (13, 3), (19, 1), (23, 3)], [(50, 6913021735), (7618306265, 14531327950)]),
   ([(3, 1), (5, 1), (13, 3), (19, 1)], [(50, 516205), (626195, 1142350)]),
   ([(3, 1), (5, 1), (13, 3), (19, 2), (23, 1)], [(50, 248679865), (273625415, 522305230)]),
   ([(3, 1), (5, 1), (13, 3), (19, 2)], [(50, 9865915), (11896805, 21762670)]),
   ([(3, 1), (5, 1), (13, 3), (19, 3), (23, 1)], [(50, 4726289215), (5198881985, 9925171150)]),
   ([(3, 1), (5, 1), (13, 3), (19, 3)], [(50, 187510405), (226038395, 413548750)]),
   ([(3, 1), (5, 1), (13, 3), (19, 4)], [(50, 3562755715), (4294728605, 7857484270)]),
   ([(3, 1), (5, 1), (13, 3), (19, 5)], [(50, 67692416605), (81599842595, 149292259150)]),
   ([(3, 1), (5, 1), (13, 3), (19, 6)], [(50, 1286155973515), (1550397008405, 2836552981870)]),
   ([(3, 1), (5, 1), (13, 4), (19, 1), (23, 1)], [(50, 169222915), (187217405, 356440270)]),
   ([(3, 1), (5, 1), (13, 4), (19, 1), (23, 2)], [(50, 3906979825), (4305999215, 8212978990)])]

private theorem p1 : PT1.all (RootI 50) = true := by decide +kernel

private def PT2 : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  [([(3, 1), (5, 1), (13, 4), (19, 1)], [(50, 6711745), (8139935, 14851630)]),
   ([(3, 1), (5, 1), (13, 4), (19, 2), (23, 1)], [(50, 3233058301), (3557129795, 6790188046)]),
   ([(3, 1), (5, 1), (13, 4), (19, 2)], [(50, 128266639), (154657865, 282924454)]),
   ([(3, 1), (5, 1), (13, 4), (19, 3)], [(50, 2437809625), (2938498535, 5376308110)]),
   ([(3, 1), (5, 1), (13, 4), (19, 4)], [(50, 46319126359), (55831471265, 102150597574)]),
   ([(3, 1), (5, 1), (13, 4), (19, 5)], [(50, 880064144305), (1060797953135, 1940862097390)]),
   ([(3, 1), (5, 1), (13, 5), (19, 1), (23, 1)], [(50, 2199910015), (2433825665, 4633735630)]),
   ([(3, 1), (5, 1), (13, 5), (19, 1)], [(50, 87253765), (105818555, 193072270)]),
   ([(3, 1), (5, 1), (13, 5), (19, 2)], [(50, 1667476051), (2010551645, 3678027646)]),
   ([(3, 1), (5, 1), (13, 5), (19, 3)], [(50, 31691699485), (38200480355, 69892179790)]),
   ([(3, 1), (5, 1), (13, 5), (19, 4)], [(50, 602151944731), (725809125845, 1327961070526)]),
   ([(3, 1), (5, 1), (13, 6), (19, 1), (23, 1)], [(50, 28598842315), (31639733045, 60238575310)]),
   ([(3, 1), (5, 1), (13, 6), (19, 1)], [(50, 1134300025), (1375640615, 2509940590)]),
   ([(3, 1), (5, 1), (13, 6), (19, 2)], [(50, 21677198407), (26137170785, 47814369142)]),
   ([(3, 1), (5, 1), (13, 6), (19, 3)], [(50, 411992267665), (496606244015, 908598511630)]),
   ([(3, 1), (5, 1), (13, 6)], []),
   ([(3, 1), (5, 1), (13, 7), (19, 1), (23, 1)], [(50, 371784962215), (411316528985, 783101491150)]),
   ([(3, 1), (5, 1), (13, 7), (19, 1)], [(50, 14745901405), (17883327395, 32629228750)]),
   ([(3, 1), (5, 1), (13, 7), (19, 2)], [(50, 281803589035), (339783219605, 621586808590)]),
   ([(3, 1), (5, 1), (13, 7), (19, 3)], [(50, 5355899654005), (6455881171595, 11811780825550)]),
   ([(3, 1), (5, 1), (13, 8), (19, 1)], [(50, 191696719345), (232483255535, 424179974830)]),
   ([(3, 1), (5, 1), (13, 8), (19, 2)], [(50, 3663446667199), (4417181854265, 8080628521414)]),
   ([(3, 1), (5, 1), (13, 9), (19, 1)], [(50, 2492057352565), (3022282321355, 5514339673870)])]

private theorem p2 : PT2.all (RootI 50) = true := by decide +kernel

private def PT : List (List (ℕ × ℕ) × List (ℕ × ℕ)) := PT0 ++ (PT1 ++ (PT2))

private theorem hPT : PT.all (RootI 50) = true :=
  all_app p0 (all_app p1 (p2))

private def T0 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (47, 6)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 2), (47, 1)]]

private theorem c0 : T0.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T1 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 2), (47, 5)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 3), (47, 2)]]

private theorem c1 : T1.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T2 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 3), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 4), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 4), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 5), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 5), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 6), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 6), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 7), (47, 1)]]

private theorem c2 : T2.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T3 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 1), (47, 1)]]

private theorem c3 : T3.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T4 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 1), (47, 2)]]

private theorem c4 : T4.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T5 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 3), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 4), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 5), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 2), (31, 6), (47, 1)]]

private theorem c5 : T5.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T6 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 3), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 4), (31, 4), (47, 1)]]

private theorem c6 : T6.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T7 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 1), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 5), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 5), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 5), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 5), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 5), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 6), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 6), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 6), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 1), (23, 7), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 2), (47, 5)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 3), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 4), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 5), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 1), (31, 6), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 2), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 2), (47, 2)]]

private theorem c7 : T7.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T8 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 3), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 4), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 4), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 4), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 5), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 5), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 6), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 2), (23, 7), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 1), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 3), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 3), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 3), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 5), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 3), (23, 6), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 4), (23, 4), (31, 2), (47, 1)]]

private theorem c8 : T8.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T9 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 1), (19, 4), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 5), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 6), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 6), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 6), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 6), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 6), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 6), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 6), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 6), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 7), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 7), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 1), (19, 7), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 7), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 1), (19, 8), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 1), (47, 6)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 2), (47, 5)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 3), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 4), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 5), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 1), (31, 6), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 2), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 3), (47, 2)]]

private theorem c9 : T9.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T10 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 2), (19, 1), (23, 3), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 4), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 4), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 4), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 5), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 5), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 6), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 6), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 1), (23, 7), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 1), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 3), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 3), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 3), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 4), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 5), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 5), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 2), (23, 6), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 3), (31, 3), (47, 1)]]

private theorem c10 : T10.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T11 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 2), (19, 3), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 3), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 4), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 5), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 6), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 6), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 2), (19, 6), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 6), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 2), (19, 7), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 1), (47, 5)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 2), (47, 4)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 3), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 1), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 3), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 3), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 3), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 3), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 4), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 4), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 5), (31, 1), (47, 2)]]

private theorem c11 : T11.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T12 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 3), (19, 1), (23, 5), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 1), (23, 6), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 1), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 2), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 3), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 3), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 2), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 3), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 4), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 5), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 5), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 3), (19, 5), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 5), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 3), (19, 6), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 4), (47, 1)]]

private theorem c12 : T12.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T13 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 4), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 1), (31, 5), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 2), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 2), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 3), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 3), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 3), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 4), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 4), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 1), (23, 5), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 3), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 2), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 3), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 4), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 4), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 4), (19, 4), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 4), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 4), (19, 5), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 1), (47, 4)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 2), (47, 3)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 3), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 1), (31, 4), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 2), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 2), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 2), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 3), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 1), (23, 3), (31, 2), (47, 1)]]

private theorem c13 : T13.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def T14 : List (List (ℕ × ℕ)) :=
  [[(3, 1), (5, 1), (13, 5), (19, 1), (23, 4), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 2), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 3), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 3), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 5), (19, 3), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 3), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 5), (19, 4), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 1), (31, 1), (47, 3)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 1), (31, 2), (47, 2)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 1), (31, 3), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 2), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 2), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 1), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 2), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 2), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 6), (19, 2), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 2), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 3), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 3), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 6), (19, 4), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 7), (19, 1), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 7), (19, 1), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 7), (19, 1), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 7), (19, 1), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 7), (19, 1), (23, 3), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 7), (19, 2), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 7), (19, 2), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 7), (19, 2), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 7), (19, 3), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 8), (19, 1), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 8), (19, 1), (23, 1), (31, 1), (47, 2)], [(3, 1), (5, 1), (13, 8), (19, 1), (23, 1), (31, 2), (47, 1)], [(3, 1), (5, 1), (13, 8), (19, 1), (23, 2), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 8), (19, 2), (23, 1), (31, 1), (47, 1)], [(3, 1), (5, 1), (13, 9), (19, 1), (23, 1), (31, 1), (47, 1)]]

private theorem c14 : T14.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true := by decide +kernel

private def TT : List (List (ℕ × ℕ)) := T0 ++ (T1 ++ (T2 ++ (T3 ++ (T4 ++ (T5 ++ (T6 ++ (T7 ++ (T8 ++ (T9 ++ (T10 ++ (T11 ++ (T12 ++ (T13 ++ (T14))))))))))))))

private theorem cAll : TT.all (fun g => eAllG (leafP PT 49 2 Wf) [] 49 2 [] g) = true :=
  all_app c0 (all_app c1 (all_app c2 (all_app c3 (all_app c4 (all_app c5 (all_app c6 (all_app c7 (all_app c8 (all_app c9 (all_app c10 (all_app c11 (all_app c12 (all_app c13 (c14))))))))))))))

private theorem cTop : eAllG (fun g => memP g TT) [] 49 2 [13, 19, 23, 31, 47] [(3, 1), (5, 1)] = true := by decide +kernel

private theorem box : Closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
  intro xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, x0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, x1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p5, e5⟩, xs6, hs5, hxs6, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs6 with ⟨⟨p6, e6⟩, xs7, hs6, hxs7, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs7 with rfl
  rcases hs0 with ⟨_, rfl, _, hx0⟩
  obtain rfl : x0 = 1 := (hx0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, hx1⟩
  obtain rfl : x1 = 1 := (hx1 rfl).symm
  rcases hs2 with ⟨_, rfl, ha2, _⟩
  rcases hs3 with ⟨_, rfl, ha3, _⟩
  rcases hs4 with ⟨_, rfl, ha4, _⟩
  rcases hs5 with ⟨_, rfl, ha5, _⟩
  rcases hs6 with ⟨_, rfl, ha6, _⟩
  dsimp only at ha2 ha3 ha4 ha5 ha6
  have hgood : Good 49 2 ([13, 19, 23, 31, 47] ++ []) [(3, 1), (5, 1)] :=
    eAllG_sound (mem_good (low_good (W := Wf) hPT (by norm_num) (by norm_num) (by simp)) cAll) [13, 19, 23, 31, 47] (by simp)
      [(3, 1), (5, 1)] cTop
  have key : Ext [(3, 1), (5, 1), (13, e2), (19, e3), (23, e4), (31, e5), (47, e6)] 49 0 2 :=
    hgood [e2, e3, e4, e5, e6] rfl (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; omega)
  exact key ys (Or.inl rfl) hys hlen hpr hpw hlt hW hD

end Erdos470Boxd704fd04

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := Erdos470Boxd704fd04.box
