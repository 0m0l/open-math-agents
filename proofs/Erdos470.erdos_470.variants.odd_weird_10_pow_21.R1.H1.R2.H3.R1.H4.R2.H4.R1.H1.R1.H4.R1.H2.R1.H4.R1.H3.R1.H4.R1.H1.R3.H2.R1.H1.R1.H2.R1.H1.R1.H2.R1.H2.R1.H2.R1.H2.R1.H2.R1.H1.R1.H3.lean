import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-! Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3`.

Following Wenjie Fang (arXiv:2207.12906), the merged box/gap/tree-search certificates of
`@bdolan02` (PRs 235310, 235023), sibling `R1.H1.R1.H2`, and the defining reduction `R1.H1.R1`:
1. Both clauses share the unified 5-prime prefix `PF5 p5 b1 b2 b3 b4 = 3^2 * 5^b1 * 41^b2 * 47^b3 * p5^b4`
   with `p5 = 53, lo = 61` (Clause 1) and `p5 = 43, lo = 49` (Clause 2), plus 4 odd tail primes `≥ lo`.
2. Reusing `ppS3` (`p4 = 47`) and lifting across `p5^b4` via `grow'` (`ppS4`), every prefix
   satisfies `σ(P)/P ≥ 1869/1000` and covers the proper-divisor subset-sum interval `[37, s(P) - 37]`,
   with all non-hole sums `< 37` represented by divisors of `225 ∣ P`.
3. Because `N < 10^21` forces at least two of the seven primes `{41, 47, p5, q1, q2, q3, q4}` to
   have odd exponent (`225 · 41^6 · 41·43·47·49·51·53·55 > 10^21`), `4 ∣ σ(N)` and `Odd N` restrict
   any small excess `< 37` to `holes2 = [2, 22]`.
4. Every pre-final product satisfies `A ≥ 18,643,725 · 49 · 51 · 53 > 10^12`, closing `finish` for
   any `g ≥ 3` with `holesOK2 g`. Only 2 open boxes in Clause 1 and 4 open boxes in Clause 2 enter
   the bounded tree search, certified via two `decide +kernel` checks (zero `native_decide`). -/

namespace Erdos470H3_41_47_53_43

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

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

private lemma two_dvd_sigmaPE {p e : ℕ} (hp : p % 2 = 1) (he : e % 2 = 1) : 2 ∣ sigmaPE p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
  clear he
  induction k with
  | zero => simp only [zero_add, sigmaPE, pow_one]; omega
  | succ k ih =>
    have h1 : sigmaPE p (2 * (k + 1) + 1) =
        sigmaPE p (2 * k + 1) + p ^ (2 * k + 2) + p ^ (2 * k + 3) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega]; rfl
    have hp2 : (p ^ (2 * k + 2)) % 2 = 1 := by rw [Nat.pow_mod, hp, one_pow]; rfl
    have hp3 : (p ^ (2 * k + 3)) % 2 = 1 := by rw [Nat.pow_mod, hp, one_pow]; rfl
    rw [h1]
    obtain ⟨m, hm⟩ := ih
    omega

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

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

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

private def nlt (a b : ℕ) : Bool := Nat.blt a b
private def nle (a b : ℕ) : Bool := Nat.ble a b
private def neq (a b : ℕ) : Bool := Nat.beq a b
private def nne (a b : ℕ) : Bool := !Nat.beq a b

private lemma nlt_eq (a b : ℕ) : nlt a b = decide (a < b) := by
  unfold nlt; rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

private lemma nle_eq (a b : ℕ) : nle a b = decide (a ≤ b) := by
  unfold nle; rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]

private lemma neq_eq (a b : ℕ) : neq a b = (a == b) := by
  unfold neq; rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

private lemma nne_eq (a b : ℕ) : nne a b = (a != b) := by
  unfold nne; rw [bne, ← neq_eq]; rfl

/- ### Subset sums grow along a coprime prime power (threshold 37, base divisors of 225) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 37 ≤ t → t + 37 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 11, 22, 36]
private def holes2 : List ℕ := [2, 22]

private def bad (b : ℕ) : Bool := holes.any (fun h => neq h b)
private def bad2 (b : ℕ) : Bool := holes2.any (fun h => neq h b)

private lemma bad2_contains (b : ℕ) : bad2 b = holes2.contains b := by
  unfold bad2
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h, hm, he⟩
    rw [neq_eq, beq_iff_eq] at he
    exact he ▸ hm
  · intro hm
    exact ⟨b, hm, by rw [neq_eq, beq_iff_eq]⟩

private def holesOK2 (g : ℕ) : Bool := nle 3 g && holes2.all (fun h => nne (h % g) 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [1, 3, 5]
  | 10 => [1, 9]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 14 => [5, 9]
  | 15 => [1, 5, 9]
  | 16 => [1, 15]
  | 17 => [3, 5, 9]
  | 18 => [1, 3, 5, 9]
  | 19 => [1, 3, 15]
  | 20 => [5, 15]
  | 21 => [1, 5, 15]
  | 23 => [3, 5, 15]
  | 24 => [1, 3, 5, 15]
  | 25 => [1, 9, 15]
  | 26 => [1, 25]
  | 27 => [3, 9, 15]
  | 28 => [1, 3, 9, 15]
  | 29 => [5, 9, 15]
  | 30 => [1, 5, 9, 15]
  | 31 => [1, 5, 25]
  | 32 => [3, 5, 9, 15]
  | 33 => [1, 3, 5, 9, 15]
  | 34 => [1, 3, 5, 25]
  | 35 => [1, 9, 25]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 11 => 1
  | 22 => 1
  | 36 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 37 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 225 % x = 0 ∧ x < 225 := by decide

private lemma shift_ok : ∀ b, b < 37 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 1 := by decide

private lemma bad_of_bad2 : ∀ b, b < 37 → b % 4 = 2 → bad2 b = false → bad b = false := by decide

private lemma mod4_two {S N : ℕ} (h4 : 4 ∣ S) (hodd : N % 2 = 1) (hgt : 2 * N < S) :
    (S - 2 * N) % 4 = 2 := by
  obtain ⟨m, rfl⟩ := h4
  omega

private lemma sub_bound {S N : ℕ} (hN : 225 ≤ N) (hK : 2 * N < S) :
    (S - 2 * N) + 37 + N ≤ S := by omega

private lemma holes_bad2 {g G : ℕ} (hh : holesOK2 g = true) (hd : g ∣ G) : bad2 G = false := by
  unfold holesOK2 at hh
  simp only [Bool.and_eq_true] at hh
  cases hb : bad2 G
  · rfl
  · exfalso
    have hm : G ∈ holes2 := List.contains_iff_mem.mp ((bad2_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh.2 G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 225 ∣ B) (hB : 225 ≤ B) (hb : b < 37) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 433575 ≤ A) (hP0 : 225 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 2 * q + 73 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 37 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 37) q
  have hml := Nat.mod_lt (t - 37) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 37 ≤ a ∧ a ≤ 2 * q + 36 ∧
      (b < 37 → bad b = false) ∧ q * b + 37 ≤ t := by
    by_cases hbad : (t - 37) / q < 37 ∧ bad ((t - 37) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 37) / q) ≤ q * 1 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 37) / q) ≤ q * ((t - 37) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 37) / q - shf ((t - 37) / q)) =
          q * ((t - 37) / q) - q * shf ((t - 37) / q) := Nat.mul_sub _ _ _
      exact ⟨37 + (t - 37) % q + q * shf ((t - 37) / q), (t - 37) / q - shf ((t - 37) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨37 + (t - 37) % q, (t - 37) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 37) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 37 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 37 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 433575 ≤ A) (hP0 : 225 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 2 * q + 73 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

private lemma grow' {A q : ℕ} (hA : 433575 ≤ A) (hP0 : 225 ∣ A) (hP : PP A)
    (hr : 1869 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 43 ≤ q)
    (h1 : 2 * q + 73 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1869 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 74 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1869 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 43 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 433575 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1869 * A) = 1869 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1869 * (A * q ^ e) = (1869 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 433575 ≤ A) (hP0 : 225 ∣ A) (hP : PP A)
    (hr : 1869 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 43 ≤ q) (hs : 3 * q + 85 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1869 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 3 * QB + 85 ≤ M + 3) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 3 * q + 85 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: `10^12 ≤ A` and `N < 10^21` force `2r + 73 + A ≤ σ(A)` directly -/

private lemma finish {A r e g : ℕ} (hA : 1000000000000 ≤ A) (hP0 : 225 ∣ A) (hP : PP A)
    (hr0 : 1869 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 43 ≤ r) (he : 0 < e)
    (hltN : A * r ^ e < 10 ^ 21)
    (h4 : 4 ∣ ∑ d ∈ (A * r ^ e).divisors, d) (hNodd : (A * r ^ e) % 2 = 1)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hho : holesOK2 g = true)
    (hab : (A * r ^ e).Abundant) :
    (A * r ^ e).Pseudoperfect := by
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ e := Nat.le_self_pow he.ne' r
  have hNpos : 0 < A * r ^ e := Nat.mul_pos hApos (pow_pos hr.pos e)
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  have gN := carry (e := e) hr hrA hg1 hg2
  have gG : g ∣ (∑ d ∈ (A * r ^ e).divisors, d) - 2 * (A * r ^ e) := Nat.dvd_sub gN.1 gN.2
  have h1 : 2 * r + 73 + A ≤ ∑ d ∈ A.divisors, d := by
    clear h4 hNodd
    have hAr : 1000000000000 * r ≤ A * r ^ e := Nat.mul_le_mul hA hrf
    omega
  obtain ⟨hPN, -⟩ := grow' (by omega) hP0 hP hr0 hr hrA hlo h1 e
  have hP0N : 225 ∣ A * r ^ e := Dvd.dvd.mul_right hP0 _
  have hP0le : 225 ≤ A * r ^ e := le_trans (by omega) (Nat.le_mul_of_pos_right A (Nat.one_le_pow _ _ hr.pos))
  have K1 : 2 * (A * r ^ e) < ∑ d ∈ (A * r ^ e).divisors, d := by linarith
  by_cases hbig : 37 ≤ (∑ d ∈ (A * r ^ e).divisors, d) - 2 * (A * r ^ e)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (sub_bound hP0le K1)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · have hlt37 : (∑ d ∈ (A * r ^ e).divisors, d) - 2 * (A * r ^ e) < 37 := Nat.lt_of_not_ge hbig
    have hmod4 : ((∑ d ∈ (A * r ^ e).divisors, d) - 2 * (A * r ^ e)) % 4 = 2 :=
      mod4_two h4 hNodd K1
    have hbad : bad ((∑ d ∈ (A * r ^ e).divisors, d) - 2 * (A * r ^ e)) = false :=
      bad_of_bad2 _ hlt37 hmod4 (holes_bad2 hho gG)
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le hlt37 hbad
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes and prime-power bumping -/

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 74) ||
    containedB [(37, S - P - 37)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1869 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1869 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### Bounded tree search (`gBB`) with `holes2 = [2, 22]` -/

private def svL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
   809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
   937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def svP : ℕ :=
  19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

private lemma svP_eq : svP = svL.prod := by decide +kernel
private lemma svL_le : svL.all (fun a => decide (0 < a) && decide (a ≤ 1000)) = true := by decide +kernel

private def sv (q : ℕ) : Bool :=
  (nlt 1000 q && nne (Nat.gcd q svP) 1) ||
  (nle q 1000 && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0))

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  have h1 : (nlt 1000 q && nne (Nat.gcd q svP) 1) = false := by
    rw [nlt_eq, nne_eq]
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨hlt, hg⟩ := hc
    have hgq : Nat.gcd q svP = q := by
      rcases hq.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left q svP) with h | h
      · exact absurd h hg
      · exact h
    have hdv : q ∣ svL.prod := by
      have := Nat.gcd_dvd_right q svP
      rw [hgq, svP_eq] at this
      exact this
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdv
    have ha2 := List.all_eq_true.mp svL_le a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha2
    have := Nat.le_of_dvd ha2.1 hqa
    omega
  have h2 : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0) = false := by
    simp only [nlt_eq, neq_eq]
    rw [List.any_eq_false]
    intro d hd hc
    have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hdq', hm⟩ := hc
    have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
    rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega
  unfold sv
  rw [h1, h2]
  simp

private def gtest (num den : ℕ) : Bool :=
  nle (2 * den) num || holesOK2 (Nat.gcd num (2 * den))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt cap pw || (!bad2 (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) S || nlt cap lo || nlt ((2 * A - 1) / d) lo ||
  (nle (2 * min cap ((2 * A - 1) / d) + 73 + A) S &&
    holes2.all (fun h => nle S h || nne ((S - h) % d) 0 || nlt ((S - h) / d) lo ||
      nlt cap ((S - h) / d)) &&
    (neq (S % d) 0 || nlt (S / d + 1) lo ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (k q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt cap (pw * q ^ (k + 1)) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec k q cap num den n (pw * q) (1 + q * s))

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => nlt cap (q ^ (k + 2)) || nle (num * tN q (k + 1)) (2 * den * tD q (k + 1)) ||
      ((sv q || eloop rec k q cap num den 100 q (q + 1)) && qloop rec k n (q + 2) cap num den)

private def jmp (lo num den : ℕ) : ℕ := max lo (2 * ((num / (2 * den - num) + 1) / 2) + 1)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) num || qloop (gBB k) k 100000 (jmp lo num den) cap num den

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      1000000000000 ≤ A ∧ PP A ∧ 1869 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := Nat.le_self_pow hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (Nat.le_self_pow he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := Nat.mul_le_mul k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 225 ∣ A → 43 ≤ lo →
    N < 10 ^ 21 → 4 ∣ ∑ d ∈ N.divisors, d → N % 2 = 1 →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → holesOK2 g = true →
    N.Abundant → N.Pseudoperfect
  | 0, lo, A, N, g, h, hP0, hlo, hltN, h4, hNodd, hg1, hg2, hho, hab => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hAbig, hPP, hr0⟩ := h
    exact finish hAbig hP0 hPP hr0 hr hrA (by omega) hf hltN h4 hNodd hg1 hg2 hho hab
  | k + 1, lo, A, N, g, h, hP0, hlo, hltN, h4, hNodd, hg1, hg2, hho, hab => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (Dvd.dvd.mul_right hP0 _) (by omega)
      hltN h4 hNodd c.1 c.2 hho hab

private lemma geo_sig (s f : ℕ) : s * sigmaPE (s + 1) f + 1 = (s + 1) * (s + 1) ^ f := by
  induction f with
  | zero => simp [sigmaPE]
  | succ f ih => rw [sigmaPE_succ_eq, pow_succ', ← ih]; ring

private lemma abund_key {A S r f : ℕ} (hr : 2 ≤ r) (hS : S < 2 * A)
    (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) : r * (2 * A - S) < 2 * A := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hg := geo_sig s f
  have hs : 0 < s := by omega
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := Nat.mul_lt_mul_of_pos_left K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact Nat.mul_le_mul_left S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := Nat.lt_of_mul_lt_mul_right k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad2 (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := Nat.pow_le_pow_right hr hfF
      omega
    · rcases Nat.eq_or_lt_of_le hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    2 * r + 73 + A ≤ S ∧ bad2 (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, neq_eq, nne_eq, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 2 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← Nat.mul_add, show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := Nat.mul_pos (by omega) hd0
  rcases Nat.lt_or_ge f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad2 gap
    · rfl
    · exfalso
      have hm : gap ∈ holes2 := List.contains_iff_mem.mp ((bad2_contains _).symm.trans hb)
      have h2 := List.all_eq_true.mp hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := Nat.mod_lt S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := Nat.mul_le_mul_right d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [Nat.mul_comm d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [Nat.mul_comm d r, Nat.mul_add, Nat.mul_one]; omega
      have := Nat.lt_of_mul_lt_mul_left c1
      have := Nat.lt_of_mul_lt_mul_left c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 433575 ≤ A) (hP0 : 225 ∣ A) (hP : PP A)
    (hr0 : 1869 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 43 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (h4 : 4 ∣ ∑ d ∈ (A * r ^ f).divisors, d) (hNodd : (A * r ^ f) % 2 = 1)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hNpos : 0 < A * r ^ f := Nat.mul_pos hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := Nat.mul_le_mul_left A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold Nat.Deficient at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold Nat.Abundant at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by linarith
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    clear h4 hNodd
    intro hf2
    have hBpos : 0 < A * r := Nat.mul_pos hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [Nat.mem_properDivisors]
      have k1 : r ^ 2 ≤ r ^ f := Nat.pow_le_pow_right (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left r hr2
      refine ⟨Nat.mul_dvd_mul_left A (dvd_pow_self r (by omega)), ?_⟩
      have := Nat.mul_le_mul_left A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold Nat.Deficient at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad2⟩ := leaf_bad hr2 hlo hf hcap (by linarith) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (le_trans hQ hlo) h1 f
  have hP0N : 225 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 225 ≤ A * r ^ f := le_trans (by omega) (Nat.le_mul_of_pos_right A (Nat.one_le_pow _ _ hr.pos))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 37 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (sub_bound hP0le K1')
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad2
    have hlt37 : (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f) < 37 := Nat.lt_of_not_ge hbig
    have hmod4 : ((∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)) % 4 = 2 :=
      mod4_two h4 hNodd K1'
    have hbad : bad ((∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)) = false :=
      bad_of_bad2 _ hlt37 hmod4 hbad2
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le hlt37 hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact Nat.mul_pos (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [Nat.add_sub_cancel]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := Nat.mul_le_mul_left _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (Nat.lt_of_mul_lt_mul_right k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := Nat.mul_le_mul_left _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := Nat.mul_le_mul_right _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := Nat.mul_le_mul_left _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact Nat.le_of_mul_le_mul_right k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold Nat.Abundant at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := Nat.mul_le_mul_left _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hA hD)
  omega

private lemma jmp_props {lo num den : ℕ} (hodd : lo % 2 = 1) :
    lo ≤ jmp lo num den ∧ jmp lo num den % 2 = 1 ∧
    ∀ q, q % 2 = 1 → lo ≤ q → q < jmp lo num den → q ≤ num / (2 * den - num) := by
  unfold jmp
  generalize num / (2 * den - num) = t
  rcases le_total lo (2 * ((t + 1) / 2) + 1) with h | h
  · rw [max_eq_right h]; exact ⟨h, by omega, fun q h1 h2 h3 => by omega⟩
  · rw [max_eq_left h]; exact ⟨le_rfl, hodd, fun q h1 h2 h3 => by omega⟩

private lemma jmp_nd {A q S : ℕ} (hS : S < 2 * A) (h : q ≤ S / (2 * A - S)) :
    2 * (A * q) ≤ S * (q + 1) := by
  have hpos : 0 < 2 * A - S := by omega
  have h1 := (Nat.le_div_iff_mul_le hpos).mp h
  obtain ⟨d, hd⟩ : ∃ d, 2 * A = S + d := ⟨2 * A - S, by omega⟩
  rw [show 2 * A - S = d by omega] at h1
  have e1 : 2 * (A * q) = S * q + q * d := by rw [← mul_assoc, hd]; ring
  have e2 : S * (q + 1) = S * q + S := by ring
  rw [e1, e2]
  omega

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 433575 ≤ A → 225 ∣ A → 43 ≤ lo →
    lo % 2 = 1 → N < 10 ^ 21 → 4 ∣ ∑ d ∈ N.divisors, d → N % 2 = 1 →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hodd hltN h4 hNodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h4 hNodd h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hodd hltN h4 hNodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, Nat.mul_div_cancel_left _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (Nat.pow_le_pow_left (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (Nat.le_self_pow (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN' : A * q ^ e < N := by
      have := Nat.mul_le_mul_left (A * q ^ e) hM2
      have := Nat.mul_pos hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 433575 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, nle_eq, decide_eq_true_eq] at hg
        rcases hg with hg | hho
        · exact (nd_contra hdef hdvN hltN' hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' (Dvd.dvd.mul_right hP0 _) (by omega)
            hltN h4 hNodd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hho hab
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) hltN h4 hNodd hab hdef
        rw [hNM, Nat.mul_div_cancel_left _ (Nat.mul_pos hApos hpos), Nat.le_div_iff_mul_le hpos,
          Nat.mul_comm]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) k q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := Nat.pow_le_pow_right hq.pos hee
          have c2 := Nat.mul_le_mul c1 hqk
          omega
        · rcases Nat.eq_or_lt_of_le hee with heq | hlt
          · subst heq
            exact final_e h1
          · exact ihn (e' + 1) _ _ (pow_succ q e').symm (sigmaPE_succ_eq q e').symm (by omega) hlt h2
    have keyQ : ∀ (n q' : ℕ), q' % 2 = 1 → lo ≤ q' → q' ≤ q →
        qloop (gBB k) k n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 2) ≤ q ^ (k + 2) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 2) ≤ q ^ e * M := by
            rw [pow_succ']
            exact Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases Nat.eq_or_lt_of_le hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    simp only [Bool.or_eq_true, nle_eq, decide_eq_true_eq] at h
    have hAdv : A ∣ N := Dvd.dvd.trans (dvd_mul_right A (q ^ e)) hdvN
    have hAlt : A < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right A hpos) hltN'
    by_cases hA2 : 2 * A ≤ ∑ d ∈ A.divisors, d
    · exact (nd_contra hdef hAdv hAlt hA2).elim
    rcases h with h | h
    · exact absurd h hA2
    obtain ⟨hj1, hj2, hj3⟩ := jmp_props (num := ∑ d ∈ A.divisors, d) (den := A) hodd
    by_cases hqj : q < jmp lo (∑ d ∈ A.divisors, d) A
    · exfalso
      have hq1 := jmp_nd (by omega) (hj3 q hqodd hqlo hqj)
      have hσ1 := sig_mul_pow hq hqA 1
      rw [pow_one, sigmaPE_one] at hσ1
      have hd1 : A * q ∣ N := Dvd.dvd.trans (Nat.mul_dvd_mul_left A (dvd_pow_self q he.ne')) hdvN
      have hl1 : A * q < N := lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.le_self_pow he.ne' q)) hltN'
      exact nd_contra hdef hd1 hl1 (by rw [hσ1]; exact hq1)
    · exact keyQ 100000 _ hj2 hj1 (by omega) h

/- ### `4 ∣ σ(N)` from 7 prime powers ≥ 41 under `10^21` -/

private def countOdd (L : List (ℕ × ℕ)) : ℕ := (L.filter (fun x => x.2 % 2 == 1)).length

private lemma two_dvd_prod_of_one_odd : ∀ L : List (ℕ × ℕ),
    (∀ x ∈ L, x.1 % 2 = 1) → 1 ≤ countOdd L → 2 ∣ (L.map (fun x => sigmaPE x.1 x.2)).prod
  | [], _, h => by simp [countOdd] at h
  | x :: xs, hall, h => by
    simp only [List.map_cons, List.prod_cons]
    have hx := hall x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y.1 % 2 = 1 := fun y hy => hall y (List.mem_cons_of_mem _ hy)
    by_cases hodd : x.2 % 2 = 1
    · exact Dvd.dvd.mul_right (two_dvd_sigmaPE hx hodd) _
    · have hco : countOdd (x :: xs) = countOdd xs := by simp [countOdd, hodd]
      rw [hco] at h
      exact Dvd.dvd.mul_left (two_dvd_prod_of_one_odd xs hxs h) _

private lemma four_dvd_prod_of_two_odd : ∀ L : List (ℕ × ℕ),
    (∀ x ∈ L, x.1 % 2 = 1) → 2 ≤ countOdd L → 4 ∣ (L.map (fun x => sigmaPE x.1 x.2)).prod
  | [], _, h => by simp [countOdd] at h
  | x :: xs, hall, h => by
    simp only [List.map_cons, List.prod_cons]
    have hx := hall x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y.1 % 2 = 1 := fun y hy => hall y (List.mem_cons_of_mem _ hy)
    by_cases hodd : x.2 % 2 = 1
    · have hco : countOdd (x :: xs) = countOdd xs + 1 := by simp [countOdd, hodd]
      have h1 : 1 ≤ countOdd xs := by omega
      have d1 := two_dvd_sigmaPE hx hodd
      have d2 := two_dvd_prod_of_one_odd xs hxs h1
      exact mul_dvd_mul d1 d2
    · have hco : countOdd (x :: xs) = countOdd xs := by simp [countOdd, hodd]
      rw [hco] at h
      exact Dvd.dvd.mul_left (four_dvd_prod_of_two_odd xs hxs h) _

private lemma pow41_mul_le : ∀ L : List (ℕ × ℕ),
    (∀ x ∈ L, 41 ≤ x.1 ∧ 1 ≤ x.2) →
    41 ^ (L.length - countOdd L) * (L.map Prod.fst).prod ≤ (L.map (fun x => x.1 ^ x.2)).prod
  | [], _ => by simp [countOdd]
  | x :: xs, hall => by
    have ⟨hx1, hx2⟩ := hall x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 41 ≤ y.1 ∧ 1 ≤ y.2 := fun y hy => hall y (List.mem_cons_of_mem _ hy)
    have ih := pow41_mul_le xs hxs
    have hle : countOdd xs ≤ xs.length := List.length_filter_le _ _
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    by_cases hodd : x.2 % 2 = 1
    · have hco : countOdd (x :: xs) = countOdd xs + 1 := by simp [countOdd, hodd]
      rw [hco, show xs.length + 1 - (countOdd xs + 1) = xs.length - countOdd xs by omega]
      have hpx : x.1 ≤ x.1 ^ x.2 := Nat.le_self_pow (by omega) x.1
      calc 41 ^ (xs.length - countOdd xs) * (x.1 * (xs.map Prod.fst).prod)
          = x.1 * (41 ^ (xs.length - countOdd xs) * (xs.map Prod.fst).prod) := by ring
        _ ≤ x.1 ^ x.2 * (xs.map (fun y => y.1 ^ y.2)).prod := Nat.mul_le_mul hpx ih
    · have hco : countOdd (x :: xs) = countOdd xs := by simp [countOdd, hodd]
      rw [hco, show xs.length + 1 - countOdd xs = (xs.length - countOdd xs) + 1 by omega, pow_succ]
      have he2 : 2 ≤ x.2 := by omega
      have hpx : 41 * x.1 ≤ x.1 ^ x.2 := by
        calc 41 * x.1 ≤ x.1 * x.1 := Nat.mul_le_mul_right x.1 hx1
          _ = x.1 ^ 2 := by ring
          _ ≤ x.1 ^ x.2 := Nat.pow_le_pow_right (by omega) he2
      calc 41 ^ (xs.length - countOdd xs) * 41 * (x.1 * (xs.map Prod.fst).prod)
          = (41 * x.1) * (41 ^ (xs.length - countOdd xs) * (xs.map Prod.fst).prod) := by ring
        _ ≤ x.1 ^ x.2 * (xs.map (fun y => y.1 ^ y.2)).prod := Nat.mul_le_mul hpx ih

/- ### Unified Prefix `PF p4 b1 b2 b3 = 3^2 * 5^b1 * 41^b2 * p4^b3` and bumping -/

private def PF (p4 b1 b2 b3 : ℕ) : ℕ := 3 ^ 2 * 5 ^ b1 * 41 ^ b2 * p4 ^ b3
private def SF (p4 b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 5 b1 * sigmaPE 41 b2 * sigmaPE p4 b3

private lemma sigPF {p4 : ℕ} (hp4 : p4.Prime) (h41 : 41 < p4) (b1 b2 b3 : ℕ) :
    ∑ d ∈ (PF p4 b1 b2 b3).divisors, d = SF p4 b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 5 ^ b1 * 41 ^ b2) (q := p4) hp4
        (ndvd_mul2 hp4 (ndvd_mul2 hp4
          (ndvd_pow hp4 (by norm_num) (by omega))
          (ndvd_pow hp4 (by norm_num) (by omega)))
          (ndvd_pow hp4 (by norm_num) (by omega))) b3,
    sig_mul_pow (A := 3 ^ 2 * 5 ^ b1) (q := 41) (by norm_num)
      (ndvd_mul2 (by norm_num)
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 5) (by norm_num)
      (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {p4 b1 b2 b3 q : ℕ} (hp4 : p4.Prime) (h41 : 41 < p4) (hq : q.Prime) (h : p4 < q) :
    ¬ q ∣ PF p4 b1 b2 b3 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq
    (ndvd_pow hq (by norm_num) (by omega))
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq hp4 (by omega))

private lemma P0_le {p4 b1 b2 b3 : ℕ} (hp4 : 47 ≤ p4) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    433575 ≤ PF p4 b1 b2 b3 := by
  unfold PF
  calc (433575 : ℕ) = 3 ^ 2 * 5 ^ 2 * 41 ^ 1 * 47 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 5 ^ b1 * 41 ^ b2 * p4 ^ b3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hb1))
        (Nat.pow_le_pow_right (by norm_num) hb2))
        (by rw [pow_one]; exact le_trans hp4 (Nat.le_self_pow (by omega) p4))

private lemma P225_dvd {p4 b1 b2 b3 : ℕ} (hb1 : 2 ≤ b1) : 225 ∣ PF p4 b1 b2 b3 := by
  unfold PF
  rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) _) _

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 37 + 37 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 74 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
    PP (m * q ^ (a + 1)) := by
  have hq2 := hq.two_le
  have hApos : 0 < m * q ^ a := Nat.mul_pos hm (pow_pos hq.pos _)
  have hN : m * q ^ (a + 1) = q * (m * q ^ a) := by rw [pow_succ]; ring
  have hσN : ∑ d ∈ (q * (m * q ^ a)).divisors, d =
      (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d := by
    rw [← hN, sig_mul_pow hq hqm (a + 1), sigmaPE_succ_eq, sig_mul_pow hq hqm a]; ring
  have hsA := sum_div_split hApos
  have hsN := sum_div_split (Nat.mul_pos hq.pos hApos)
  have hsub : (m * q ^ a).properDivisors ⊆ (q * (m * q ^ a)).properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors] at hx ⊢
    exact ⟨dvd_trans hx.1 (dvd_mul_left _ _), lt_of_lt_of_le hx.2 (Nat.le_mul_of_pos_left _ hq.pos)⟩
  have low : ∀ t, 37 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 37 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 37 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 37 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 37 + m * q ^ a) = q * ((t - w) / q) + 37 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 37 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
          rw [e1]; omega
        exact Nat.le_of_mul_le_mul_left k1 hq.pos
      obtain ⟨V, hV, hVs⟩ := hP _ hs1lo hs1hi
      obtain ⟨T, hT, hTs⟩ := combine hm hq hqm (dvd_mul_right m _) hApos hU hV
      exact ⟨T, hT, by rw [hTs, hUs, hVs]; omega⟩
  intro t ht htle
  rw [hN] at htle ⊢
  rw [hσN] at htle hsN
  by_cases hh : 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d
  · exact low t ht hh
  · obtain ⟨U, hU, hUs⟩ := low ((∑ d ∈ m.divisors, d) + q * (∑ d ∈ (m * q ^ a).divisors, d) - q * (m * q ^ a) - t)
      (by omega) (by omega)
    refine ⟨(q * (m * q ^ a)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
    omega

private lemma run_of {M lo hi : ℕ} {ds : List ℕ} (hM : 0 < M)
    (hok : (descB ds && ds.all (fun d => decide (M % d = 0)) &&
      containedB [(lo, hi)] (subsetSumIvs ds)) = true) :
    ∀ s, lo ≤ s → s ≤ hi → ∃ U ⊆ M.divisors, ∑ d ∈ U, d = s := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hnd, hdv⟩, hc⟩ := hok
  have hv : ValidIvs M.divisors (subsetSumIvs ds) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_descB hnd))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, hM.ne'⟩
  intro s h1 h2
  exact validIvs_contained hv hc _ (List.mem_singleton_self _) s h1 h2

private lemma run5_53 : ∀ s, 376 ≤ s → s ≤ 376 + 5 - 1 → ∃ U ⊆ (19557 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [477, 369, 159, 123, 53, 41, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma run5_47 : ∀ s, 422 ≤ s → s ≤ 422 + 5 - 1 → ∃ U ⊆ (17343 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [423, 369, 141, 123, 47, 41, 9, 3, 1]) (by norm_num) (by decide +kernel)

private lemma run41 : ∀ s, 68 ≤ s → s ≤ 68 + 41 - 1 → ∃ U ⊆ (225 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [225, 75, 45, 25, 15, 9, 5, 3, 1]) (by norm_num) (by decide +kernel)

private lemma run53 : ∀ s, 37 ≤ s → s ≤ 37 + 53 - 1 → ∃ U ⊆ (9225 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [75, 45, 41, 25, 15, 9, 5, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp_gen {m a q w M0 : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm0 : M0 ∣ m)
    (ha : 1 ≤ a) (hA : 433575 ≤ m * q ^ a) (hP : PP (m * q ^ a))
    (hr : 1869 * (m * q ^ a) ≤ 1000 * ∑ d ∈ (m * q ^ a).divisors, d)
    (hrun0 : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ M0.divisors, ∑ d ∈ U, d = s)
    (hq5 : 5 ≤ q) (hw : w + q * 37 + 37 ≤ 376000) (hqm_bound : 74 * q ≤ 10000) :
    PP (m * q ^ (a + 1)) ∧ 1869 * (m * q ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * q ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) hq hqm (k + 1)
  have hge := sigmaPE_pos q k
  have k1 : (∑ d ∈ m.divisors, d) * (q + 1) ≤ ∑ d ∈ (m * q ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have k1_6 : (∑ d ∈ m.divisors, d) * 6 ≤ ∑ d ∈ (m * q ^ (k + 1)).divisors, d :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) k1
  have hσN : ∑ d ∈ (m * q ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow hq hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * q ^ (k + 1 + 1) = q * (m * q ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := hrun0 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  have hM : (∑ d ∈ m.divisors, d) + 74 * q + q * (m * q ^ (k + 1)) ≤
      q * ∑ d ∈ (m * q ^ (k + 1)).divisors, d := by
    have kq : q * (1869 * (m * q ^ (k + 1))) ≤ q * (1000 * ∑ d ∈ (m * q ^ (k + 1)).divisors, d) :=
      Nat.mul_le_mul_left q hr
    have kq5 : 5 * ∑ d ∈ (m * q ^ (k + 1)).divisors, d ≤ q * ∑ d ∈ (m * q ^ (k + 1)).divisors, d :=
      Nat.mul_le_mul_right _ hq5
    have e1 : q * (1869 * (m * q ^ (k + 1))) = 1869 * (q * (m * q ^ (k + 1))) := by ring
    have e2 : q * (1000 * ∑ d ∈ (m * q ^ (k + 1)).divisors, d) =
        1000 * (q * ∑ d ∈ (m * q ^ (k + 1)).divisors, d) := by ring
    rw [e1, e2] at kq
    omega
  refine ⟨bump hq hqm hm hP hrun (by omega) hM, ?_⟩
  rw [hσN, hN]
  have kq := Nat.mul_le_mul_left q hr
  have e1 : q * (1869 * (m * q ^ (k + 1))) = 1869 * (q * (m * q ^ (k + 1))) := by ring
  have e2 : q * (1000 * ∑ d ∈ (m * q ^ (k + 1)).divisors, d) =
      1000 * (q * ∑ d ∈ (m * q ^ (k + 1)).divisors, d) := by ring
  rw [e1, e2] at kq
  omega

private lemma ppS0_53 : PP (PF 53 2 1 1) ∧ 1869 * PF 53 2 1 1 ≤ 1000 * ∑ d ∈ (PF 53 2 1 1).divisors, d :=
  pp_of_baseOK (sigPF (by norm_num) (by norm_num) 2 1 1)
    (fs := [(3, 2), (5, 2), (41, 1), (53, 1)]) (by decide +kernel)

private lemma ppS0_47 : PP (PF 47 2 1 1) ∧ 1869 * PF 47 2 1 1 ≤ 1000 * ∑ d ∈ (PF 47 2 1 1).divisors, d :=
  pp_of_baseOK (sigPF (by norm_num) (by norm_num) 2 1 1)
    (fs := [(3, 2), (5, 2), (41, 1), (47, 1)]) (by decide +kernel)

private lemma ppS1 {p4 b1 : ℕ} (hp4_cases : p4 = 53 ∨ p4 = 47) (hb1 : 2 ≤ b1) :
    PP (PF p4 b1 1 1) ∧ 1869 * PF p4 b1 1 1 ≤ 1000 * ∑ d ∈ (PF p4 b1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base =>
    rcases hp4_cases with rfl | rfl
    · exact ppS0_53
    · exact ppS0_47
  | succ n hn ih =>
    have e1 : ∀ x, PF p4 x 1 1 = (3 ^ 2 * 41 ^ 1 * p4 ^ 1) * 5 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hA : 433575 ≤ (3 ^ 2 * 41 ^ 1 * p4 ^ 1) * 5 ^ n := by
      rw [← e1]; exact P0_le (by rcases hp4_cases with rfl | rfl <;> omega) hn (le_refl _) (le_refl _)
    rcases hp4_cases with rfl | rfl
    · exact bp_gen (M0 := 19557) (w := 376) (by norm_num)
        (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num)
          (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
          (ndvd_pow (by norm_num) (by norm_num) (by norm_num)))
          (ndvd_pow (by norm_num) (by norm_num) (by norm_num)))
        (by norm_num) (by omega) hA ih.1 ih.2 run5_53 (by norm_num) (by norm_num) (by norm_num)
    · exact bp_gen (M0 := 17343) (w := 422) (by norm_num)
        (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num)
          (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
          (ndvd_pow (by norm_num) (by norm_num) (by norm_num)))
          (ndvd_pow (by norm_num) (by norm_num) (by norm_num)))
        (by norm_num) (by omega) hA ih.1 ih.2 run5_47 (by norm_num) (by norm_num) (by norm_num)

private lemma ppS2 {p4 b1 b2 : ℕ} (hp4_cases : p4 = 53 ∨ p4 = 47) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) :
    PP (PF p4 b1 b2 1) ∧ 1869 * PF p4 b1 b2 1 ≤ 1000 * ∑ d ∈ (PF p4 b1 b2 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS1 hp4_cases hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF p4 b1 x 1 = (3 ^ 2 * 5 ^ b1 * p4 ^ 1) * 41 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 225 ∣ 3 ^ 2 * 5 ^ b1 * p4 ^ 1 := by
      rw [show (225 : ℕ) = 3 ^ 2 * 5 ^ 2 by norm_num]
      exact Dvd.dvd.mul_right (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) _
    have hA : 433575 ≤ (3 ^ 2 * 5 ^ b1 * p4 ^ 1) * 41 ^ n := by
      rw [← e1]; exact P0_le (by rcases hp4_cases with rfl | rfl <;> omega) hb1 hn (le_refl _)
    have hp4 : p4.Prime := by rcases hp4_cases with rfl | rfl <;> norm_num
    have hne : (41 : ℕ) ≠ p4 := by rcases hp4_cases with rfl | rfl <;> omega
    exact bp_gen (M0 := 225) (w := 68) (by norm_num)
      (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num)
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num)))
        (ndvd_pow (by norm_num) hp4 hne))
      hd (by omega) hA ih.1 ih.2 run41 (by norm_num) (by norm_num) (by norm_num)

private lemma ppS3 {p4 b1 b2 b3 : ℕ} (hp4_cases : p4 = 53 ∨ p4 = 47)
    (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    PP (PF p4 b1 b2 b3) ∧ 1869 * PF p4 b1 b2 b3 ≤ 1000 * ∑ d ∈ (PF p4 b1 b2 b3).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS2 hp4_cases hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF p4 b1 b2 x = (3 ^ 2 * 5 ^ b1 * 41 ^ b2) * p4 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 9225 ∣ 3 ^ 2 * 5 ^ b1 * 41 ^ b2 := by
      rw [show (9225 : ℕ) = 3 ^ 2 * 5 ^ 2 * 41 ^ 1 by norm_num]
      exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 41 hb2)
    have hA : 433575 ≤ (3 ^ 2 * 5 ^ b1 * 41 ^ b2) * p4 ^ n := by
      rw [← e1]; exact P0_le (by rcases hp4_cases with rfl | rfl <;> omega) hb1 hb2 hn
    have hp4 : p4.Prime := by rcases hp4_cases with rfl | rfl <;> norm_num
    have hrunp : ∀ s, 37 ≤ s → s ≤ 37 + p4 - 1 → ∃ U ⊆ (9225 : ℕ).divisors, ∑ d ∈ U, d = s :=
      fun s h1 h2 => run53 s h1 (by rcases hp4_cases with rfl | rfl <;> omega)
    exact bp_gen (M0 := 9225) (w := 37) hp4
      (ndvd_mul2 hp4 (ndvd_mul2 hp4
        (ndvd_pow hp4 (by norm_num) (by rcases hp4_cases with rfl | rfl <;> omega))
        (ndvd_pow hp4 (by norm_num) (by rcases hp4_cases with rfl | rfl <;> omega)))
        (ndvd_pow hp4 (by norm_num) (by rcases hp4_cases with rfl | rfl <;> omega)))
      hd (by omega) hA ih.1 ih.2 hrunp
      (by rcases hp4_cases with rfl | rfl <;> omega)
      (by rcases hp4_cases with rfl | rfl <;> omega)
      (by rcases hp4_cases with rfl | rfl <;> omega)

/- ### 5-prime Prefix `PF5 p5 b1 b2 b3 b4 = PF 47 b1 b2 b3 * p5 ^ b4` (`p5 ∈ {53, 43}`) -/

private def PF5 (p5 b1 b2 b3 b4 : ℕ) : ℕ := PF 47 b1 b2 b3 * p5 ^ b4
private def SF5 (p5 b1 b2 b3 b4 : ℕ) : ℕ := SF 47 b1 b2 b3 * sigmaPE p5 b4

private lemma ndvdPF47 {p5 b1 b2 b3 : ℕ} (hp5_cases : p5 = 53 ∨ p5 = 43) :
    ¬ p5 ∣ PF 47 b1 b2 b3 := by
  have hp5 : p5.Prime := by rcases hp5_cases with rfl | rfl <;> norm_num
  unfold PF
  exact ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5
    (ndvd_pow hp5 (by norm_num) (by rcases hp5_cases with rfl | rfl <;> omega))
    (ndvd_pow hp5 (by norm_num) (by rcases hp5_cases with rfl | rfl <;> omega)))
    (ndvd_pow hp5 (by norm_num) (by rcases hp5_cases with rfl | rfl <;> omega)))
    (ndvd_pow hp5 (by norm_num) (by rcases hp5_cases with rfl | rfl <;> omega))

private lemma sigPF5 {p5 : ℕ} (hp5_cases : p5 = 53 ∨ p5 = 43) (b1 b2 b3 b4 : ℕ) :
    ∑ d ∈ (PF5 p5 b1 b2 b3 b4).divisors, d = SF5 p5 b1 b2 b3 b4 := by
  have hp5 : p5.Prime := by rcases hp5_cases with rfl | rfl <;> norm_num
  unfold PF5 SF5
  rw [sig_mul_pow hp5 (ndvdPF47 hp5_cases) b4, sigPF (by norm_num) (by norm_num) b1 b2 b3]

private lemma ndvdPF5 {p5 b1 b2 b3 b4 q : ℕ} (hp5_cases : p5 = 53 ∨ p5 = 43)
    (hq : q.Prime) (hq47 : 47 < q) (hqp5 : p5 < q) :
    ¬ q ∣ PF5 p5 b1 b2 b3 b4 := by
  have hp5 : p5.Prime := by rcases hp5_cases with rfl | rfl <;> norm_num
  unfold PF5
  exact ndvd_mul2 hq (ndvdPF (by norm_num) (by norm_num) hq hq47) (ndvd_pow hq hp5 (by omega))

private lemma P5_le {p5 b1 b2 b3 b4 : ℕ} (hp5 : 43 ≤ p5)
    (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) :
    18643725 ≤ PF5 p5 b1 b2 b3 b4 := by
  unfold PF5
  have h1 : 433575 ≤ PF 47 b1 b2 b3 := P0_le (by norm_num) hb1 hb2 hb3
  have h2 : 43 ≤ p5 ^ b4 := le_trans hp5 (Nat.le_self_pow (by omega) p5)
  calc (18643725 : ℕ) = 433575 * 43 := by norm_num
    _ ≤ PF 47 b1 b2 b3 * p5 ^ b4 := Nat.mul_le_mul h1 h2

private lemma P5_225_dvd {p5 b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) : 225 ∣ PF5 p5 b1 b2 b3 b4 :=
  Dvd.dvd.mul_right (P225_dvd hb1) _

private lemma ppS4 {p5 b1 b2 b3 b4 : ℕ} (hp5_cases : p5 = 53 ∨ p5 = 43)
    (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    PP (PF5 p5 b1 b2 b3 b4) ∧ 1869 * PF5 p5 b1 b2 b3 b4 ≤ 1000 * ∑ d ∈ (PF5 p5 b1 b2 b3 b4).divisors, d := by
  obtain ⟨hP, hr⟩ := ppS3 (Or.inr rfl) hb1 hb2 hb3
  have hA : 433575 ≤ PF 47 b1 b2 b3 := P0_le (by norm_num) hb1 hb2 hb3
  have hPd : 225 ∣ PF 47 b1 b2 b3 := P225_dvd hb1
  have hp5 : p5.Prime := by rcases hp5_cases with rfl | rfl <;> norm_num
  have hlo : 43 ≤ p5 := by rcases hp5_cases with rfl | rfl <;> omega
  have h1 : 2 * p5 + 73 + PF 47 b1 b2 b3 ≤ ∑ d ∈ (PF 47 b1 b2 b3).divisors, d := by
    rcases hp5_cases with rfl | rfl <;> omega
  exact grow' hA hPd hP hr hp5 (ndvdPF47 hp5_cases) hlo h1 b4

/- ### Two compact kernel-checked certificates covering all boxes of both clauses -/

private def boxOK (p5 lo mt b1 b2 b3 b4 : ℕ) : Bool :=
  nle (10 ^ 21) (PF5 p5 b1 b2 b3 b4 * mt) ||
  gtest (SF5 p5 b1 b2 b3 b4) (PF5 p5 b1 b2 b3 b4) ||
  nle (SF5 p5 b1 b2 b3 b4 * tN lo 3) (2 * PF5 p5 b1 b2 b3 b4 * tD lo 3) ||
  gBB 3 lo ((10 ^ 21 - 1) / PF5 p5 b1 b2 b3 b4) (SF5 p5 b1 b2 b3 b4) (PF5 p5 b1 b2 b3 b4)

private def clauseOK (p5 lo mt c1 c2 c3 c4 : ℕ) : Bool :=
  (List.range' 2 c1).all (fun b1 =>
    (List.range' 1 c2).all (fun b2 =>
      (List.range' 1 c3).all (fun b3 =>
        (List.range' 1 c4).all (fun b4 => boxOK p5 lo mt b1 b2 b3 b4))))

private def certC1 : PLift (clauseOK 53 61 16736265 10 4 4 4 = true) := ⟨by decide +kernel⟩
private def certC2 : PLift (clauseOK 43 49 7284585 10 5 5 5 = true) := ⟨by decide +kernel⟩

private lemma mainClause {p5 lo mt b1 b2 b3 b4 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ}
    (hp5_cases : p5 = 53 ∨ p5 = 43) (hlo49 : 49 ≤ lo) (hloodd : lo % 2 = 1)
    (hmt : mt = lo * (lo + 2) * (lo + 4) * (lo + 6))
    (hlo_p5 : p5 < lo)
    (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4' : q4.Prime)
    (hodd1 : Odd q1) (hodd2 : Odd q2) (hodd3 : Odd q3) (hodd4 : Odd q4)
    (hc1 : lo ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hbox : boxOK p5 lo mt b1 b2 b3 b4 = true)
    (hlt : PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21)
    (hw : (PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) :
    False := by
  have hp5_prime : p5.Prime := by rcases hp5_cases with rfl | rfl <;> norm_num
  have hp5_ge43 : 43 ≤ p5 := by rcases hp5_cases with rfl | rfl <;> omega
  have hp5_odd : Odd p5 := by rcases hp5_cases with rfl | rfl <;> decide
  have hlo43 : 43 ≤ lo := by omega
  have k1 := Nat.le_self_pow hf1.ne' q1
  have k2 := Nat.le_self_pow hf2.ne' q2
  have k3 := Nat.le_self_pow hf3.ne' q3
  have k4 := Nat.le_self_pow hf4.ne' q4
  have hP := P5_le hp5_ge43 hb1 hb2 hb3 hb4
  have hP433 : 433575 ≤ PF5 p5 b1 b2 b3 b4 := by omega
  have hPd : 225 ∣ PF5 p5 b1 b2 b3 b4 := P5_225_dvd hb1
  have hPpos : 0 < PF5 p5 b1 b2 b3 b4 := by omega
  have s0 : PF5 p5 b1 b2 b3 b4 * mt < 10 ^ 21 := by
    calc PF5 p5 b1 b2 b3 b4 * mt
        = PF5 p5 b1 b2 b3 b4 * (lo * (lo + 2) * (lo + 4) * (lo + 6)) := by rw [hmt]
      _ ≤ PF5 p5 b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega))
      _ = PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF5 p5 b1 b2 b3 b4 * q1 ^ 4 < 10 ^ 21 := by
    calc PF5 p5 b1 b2 b3 b4 * q1 ^ 4 = PF5 p5 b1 b2 b3 b4 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF5 p5 b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega))
      _ = PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 3 = PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
      _ = PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 =
          PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 18643725 * 49 ≤ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 := Nat.mul_le_mul hP (by omega)
  have M2 : 18643725 * 49 * 51 ≤ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (by omega)
  have M3 : 1000000000000 ≤ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    have := Nat.mul_le_mul M2 (show 53 ≤ q3 ^ f3 by omega)
    omega
  have nd1 : ¬ q1 ∣ PF5 p5 b1 b2 b3 b4 := ndvdPF5 hp5_cases hp1 (by omega) (by omega)
  have nd2 : ¬ q2 ∣ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 :=
    ndvd_mul2 hp2 (ndvdPF5 hp5_cases hp2 (by omega) (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 :=
    ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF5 hp5_cases hp3 (by omega) (by omega))
      (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
    ndvd_mul2 hp4' (ndvd_mul2 hp4' (ndvd_mul2 hp4' (ndvdPF5 hp5_cases hp4' (by omega) (by omega))
      (ndvd_pow hp4' hp1 (by omega))) (ndvd_pow hp4' hp2 (by omega))) (ndvd_pow hp4' hp3 (by omega))
  have h4 : 4 ∣ ∑ d ∈ (PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).divisors, d := by
    let L : List (ℕ × ℕ) := [(41, b2), (47, b3), (p5, b4), (q1, f1), (q2, f2), (q3, f3), (q4, f4)]
    have hLodd : ∀ x ∈ L, x.1 % 2 = 1 := by
      intro x hx
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact Nat.odd_iff.mp hp5_odd
      · exact Nat.odd_iff.mp hodd1
      · exact Nat.odd_iff.mp hodd2
      · exact Nat.odd_iff.mp hodd3
      · exact Nat.odd_iff.mp hodd4
    have hLge : ∀ x ∈ L, 41 ≤ x.1 ∧ 1 ≤ x.2 := by
      intro x hx
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    have hco : 2 ≤ countOdd L := by
      by_contra hlt2
      have hLlen : L.length = 7 := rfl
      have h6 : 6 ≤ L.length - countOdd L := by omega
      have hpw := pow41_mul_le L hLge
      have h41_6 : 41 ^ 6 ≤ 41 ^ (L.length - countOdd L) := Nat.pow_le_pow_right (by norm_num) h6
      have hfst : 41 * 47 * 43 * 49 * 51 * 53 * 55 ≤ (L.map Prod.fst).prod := by
        simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        calc 41 * 47 * 43 * 49 * 51 * 53 * 55
            = 41 * (47 * (43 * (49 * (51 * (53 * 55))))) := by ring
          _ ≤ 41 * (47 * (p5 * (q1 * (q2 * (q3 * q4))))) :=
            Nat.mul_le_mul_left 41 (Nat.mul_le_mul_left 47 (Nat.mul_le_mul hp5_ge43
              (Nat.mul_le_mul (show 49 ≤ q1 by omega) (Nat.mul_le_mul (show 51 ≤ q2 by omega)
                (Nat.mul_le_mul (show 53 ≤ q3 by omega) (show 55 ≤ q4 by omega))))))
      have hpow_le : 41 ^ 6 * (41 * 47 * 43 * 49 * 51 * 53 * 55) ≤
          41 ^ b2 * 47 ^ b3 * p5 ^ b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
        have h1 := le_trans (Nat.mul_le_mul h41_6 hfst) hpw
        simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
        calc 41 ^ 6 * (41 * 47 * 43 * 49 * 51 * 53 * 55)
            ≤ 41 ^ b2 * (47 ^ b3 * (p5 ^ b4 * (q1 ^ f1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4))))) := h1
          _ = 41 ^ b2 * 47 ^ b3 * p5 ^ b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      have h225 : 225 ≤ 3 ^ 2 * 5 ^ b1 := by
        calc (225 : ℕ) = 3 ^ 2 * 5 ^ 2 := by norm_num
          _ ≤ 3 ^ 2 * 5 ^ b1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hb1)
      have hNge : 225 * (41 ^ 6 * (41 * 47 * 43 * 49 * 51 * 53 * 55)) ≤
          PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
        unfold PF5 PF
        calc 225 * (41 ^ 6 * (41 * 47 * 43 * 49 * 51 * 53 * 55))
            ≤ (3 ^ 2 * 5 ^ b1) * (41 ^ b2 * 47 ^ b3 * p5 ^ b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
              Nat.mul_le_mul h225 hpow_le
          _ = 3 ^ 2 * 5 ^ b1 * 41 ^ b2 * 47 ^ b3 * p5 ^ b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      have hbig : 10 ^ 21 ≤ 225 * (41 ^ 6 * (41 * 47 * 43 * 49 * 51 * 53 * 55)) := by norm_num
      omega
    have h4L := four_dvd_prod_of_two_odd L hLodd hco
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h4L
    rw [sig_mul_pow hp4' nd4 f4, sig_mul_pow hp3 nd3 f3,
        sig_mul_pow hp2 nd2 f2, sig_mul_pow hp1 nd1 f1, sigPF5 hp5_cases]
    unfold SF5 SF
    obtain ⟨m, hm⟩ := h4L
    refine ⟨sigmaPE 3 2 * sigmaPE 5 b1 * m, ?_⟩
    calc sigmaPE 3 2 * sigmaPE 5 b1 * sigmaPE 41 b2 * sigmaPE 47 b3 * sigmaPE p5 b4 *
            sigmaPE q1 f1 * sigmaPE q2 f2 * sigmaPE q3 f3 * sigmaPE q4 f4
        = sigmaPE 3 2 * sigmaPE 5 b1 *
            (sigmaPE 41 b2 * (sigmaPE 47 b3 * (sigmaPE p5 b4 * (sigmaPE q1 f1 *
              (sigmaPE q2 f2 * (sigmaPE q3 f3 * sigmaPE q4 f4)))))) := by ring
      _ = sigmaPE 3 2 * sigmaPE 5 b1 * (4 * m) := by rw [hm]
      _ = 4 * (sigmaPE 3 2 * sigmaPE 5 b1 * m) := by ring
  have hNodd : (PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) % 2 = 1 := by
    have hPFodd : Odd (PF5 p5 b1 b2 b3 b4) := by
      unfold PF5 PF
      exact ((((Odd.pow (by decide : Odd 3)).mul (Odd.pow (by decide : Odd 5))).mul
        (Odd.pow (by decide : Odd 41))).mul (Odd.pow (by decide : Odd 47))).mul (hp5_odd.pow)
    exact Nat.odd_iff.mp ((((hPFodd.mul hodd1.pow).mul hodd2.pow).mul hodd3.pow).mul hodd4.pow)
  obtain ⟨PB, RB⟩ := ppS4 hp5_cases hb1 hb2 hb3 (b4 := b4)
  have G1 := grow hP433 hPd PB RB hp1 nd1 (by omega)
    (size_ok (QB := 2707) sz0 hP (by norm_num) (by norm_num)) f1
  have G2 := grow (by omega) (Dvd.dvd.mul_right hPd _) G1.1 G1.2 hp2 nd2 (by omega)
    (size_ok (QB := 10307) sz1 M1 (by norm_num) (by norm_num)) f2
  have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) G2.1 G2.2 hp3 nd3 (by omega)
    (size_ok (QB := 146505) sz2 M2 (by norm_num) (by norm_num)) f3
  have ht : tailC 3 lo (PF5 p5 b1 b2 b3 b4)
      (PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
    ⟨q1, f1, hp1, hc1, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3,
     q4, f4, rfl, hp4', hc4, nd4, hf4, M3, G3.1, G3.2⟩
  unfold boxOK at hbox
  simp only [Bool.or_eq_true, nle_eq, decide_eq_true_eq] at hbox
  have hApos : 0 < PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hPpos (pow_pos hp1.pos _))
      (pow_pos hp2.pos _)) (pow_pos hp3.pos _)
  have hPA : PF5 p5 b1 b2 b3 b4 ∣ PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  have hlt2 : PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤
      PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
    Nat.mul_le_mul_left _ (by omega)
  have hsig := sigPF5 hp5_cases b1 b2 b3 b4
  rcases hbox with ((hbig | hgt) | hcut) | hbb
  · omega
  · unfold gtest at hgt
    simp only [Bool.or_eq_true, nle_eq, decide_eq_true_eq] at hgt
    rcases hgt with hab0 | hho
    · have := Nat.le_of_dvd hApos hPA
      exact nd_contra hdef (d := PF5 p5 b1 b2 b3 b4) (Dvd.dvd.mul_right hPA _) (by omega)
        (by rw [hsig]; exact hab0)
    · rw [← hsig] at hho
      exact hw.2 (gcd_tail 3 lo (PF5 p5 b1 b2 b3 b4) _ _ ht hPd hlo43 hlt h4 hNodd
        (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hho hw.1)
  · exact ab_cut ht hPpos (by omega) (by rw [hsig]; exact hcut) hw.1
  · rw [← hsig] at hbb
    have hNle : PF5 p5 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 lo _ (PF5 p5 b1 b2 b3 b4) _ hbb ht (Nat.div_le_div_right hNle)
      hP433 hPd hlo43 hloodd hlt h4 hNodd hw.1 hdef)

private lemma box_C1 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hs : PF5 53 b1 b2 b3 b4 * 16736265 < 10 ^ 21) : boxOK 53 61 16736265 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 11 := by
    by_contra hc
    have k1 : PF5 53 12 1 1 1 ≤ PF5 53 b1 b2 b3 b4 := by unfold PF5 PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF5 53 12 1 1 1 * 16736265 := by norm_num [PF5, PF]
    have k3 := Nat.mul_le_mul_right 16736265 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF5 53 2 5 1 1 ≤ PF5 53 b1 b2 b3 b4 := by unfold PF5 PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF5 53 2 5 1 1 * 16736265 := by norm_num [PF5, PF]
    have k3 := Nat.mul_le_mul_right 16736265 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF5 53 2 1 5 1 ≤ PF5 53 b1 b2 b3 b4 := by unfold PF5 PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF5 53 2 1 5 1 * 16736265 := by norm_num [PF5, PF]
    have k3 := Nat.mul_le_mul_right 16736265 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF5 53 2 1 1 5 ≤ PF5 53 b1 b2 b3 b4 := by unfold PF5 PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF5 53 2 1 1 5 * 16736265 := by norm_num [PF5, PF]
    have k3 := Nat.mul_le_mul_right 16736265 k1
    omega
  have h1 := List.all_eq_true.mp certC1.down b1 (List.mem_range'_1.mpr ⟨hb1, by omega⟩)
  have h2 := List.all_eq_true.mp h1 b2 (List.mem_range'_1.mpr ⟨hb2, by omega⟩)
  have h3 := List.all_eq_true.mp h2 b3 (List.mem_range'_1.mpr ⟨hb3, by omega⟩)
  exact List.all_eq_true.mp h3 b4 (List.mem_range'_1.mpr ⟨hb4, by omega⟩)

private lemma box_C2 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hs : PF5 43 b1 b2 b3 b4 * 7284585 < 10 ^ 21) : boxOK 43 49 7284585 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 11 := by
    by_contra hc
    have k1 : PF5 43 12 1 1 1 ≤ PF5 43 b1 b2 b3 b4 := by unfold PF5 PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF5 43 12 1 1 1 * 7284585 := by norm_num [PF5, PF]
    have k3 := Nat.mul_le_mul_right 7284585 k1
    omega
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF5 43 2 6 1 1 ≤ PF5 43 b1 b2 b3 b4 := by unfold PF5 PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF5 43 2 6 1 1 * 7284585 := by norm_num [PF5, PF]
    have k3 := Nat.mul_le_mul_right 7284585 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF5 43 2 1 6 1 ≤ PF5 43 b1 b2 b3 b4 := by unfold PF5 PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF5 43 2 1 6 1 * 7284585 := by norm_num [PF5, PF]
    have k3 := Nat.mul_le_mul_right 7284585 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF5 43 2 1 1 6 ≤ PF5 43 b1 b2 b3 b4 := by unfold PF5 PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF5 43 2 1 1 6 * 7284585 := by norm_num [PF5, PF]
    have k3 := Nat.mul_le_mul_right 7284585 k1
    omega
  have h1 := List.all_eq_true.mp certC2.down b1 (List.mem_range'_1.mpr ⟨hb1, by omega⟩)
  have h2 := List.all_eq_true.mp h1 b2 (List.mem_range'_1.mpr ⟨hb2, by omega⟩)
  have h3 := List.all_eq_true.mp h2 b3 (List.mem_range'_1.mpr ⟨hb3, by omega⟩)
  exact List.all_eq_true.mp h3 b4 (List.mem_range'_1.mpr ⟨hb4, by omega⟩)

end Erdos470H3_41_47_53_43

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3]
  constructor
  · intro xs ys hm _
    obtain ⟨hs, ht, hl⟩ := hm
    rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
    obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, hb1⟩, ⟨-, rfl, hb2⟩, ⟨-, rfl, hb3⟩, ⟨-, rfl, hb4⟩⟩ := hs
    subst hb0
    rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at ht
    obtain ⟨hc1, -, hp1, hodd1, hf1,
            hc2, -, hp2, hodd2, hf2,
            hc3, -, hp3, hodd3, hf3,
            hc4, -, hp4, hodd4, hf4, -⟩ := ht
    suffices H : ∀ N : ℕ,
        N = Erdos470H3_41_47_53_43.PF5 53 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 →
        N < 10 ^ 21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by
        simp only [Erdos470H3_41_47_53_43.PF5, Erdos470H3_41_47_53_43.PF, List.cons_append,
          List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        ring)
    rintro N rfl hlt hw hdef
    have k1 := Nat.le_self_pow hf1.ne' q1
    have k2 := Nat.le_self_pow hf2.ne' q2
    have k3 := Nat.le_self_pow hf3.ne' q3
    have k4 := Nat.le_self_pow hf4.ne' q4
    have hs0 : Erdos470H3_41_47_53_43.PF5 53 b1 b2 b3 b4 * 16736265 < 10 ^ 21 := by
      calc Erdos470H3_41_47_53_43.PF5 53 b1 b2 b3 b4 * 16736265
          = Erdos470H3_41_47_53_43.PF5 53 b1 b2 b3 b4 * (61 * 63 * 65 * 67) := by norm_num
        _ ≤ Erdos470H3_41_47_53_43.PF5 53 b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega))
        _ = Erdos470H3_41_47_53_43.PF5 53 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
        _ < 10 ^ 21 := hlt
    exact Erdos470H3_41_47_53_43.mainClause (Or.inl rfl) (by norm_num) (by decide) (by norm_num) (by norm_num)
      hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hodd1 hodd2 hodd3 hodd4 hc1 hc2 hc3 hc4
      hf1 hf2 hf3 hf4 (Erdos470H3_41_47_53_43.box_C1 hb1 hb2 hb3 hb4 hs0) hlt hw hdef
  · intro xs ys hm _
    obtain ⟨hs, ht, hl⟩ := hm
    rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b4⟩, _ | ⟨⟨a4, b3⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
    obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, hb1⟩, ⟨-, rfl, hb2⟩, ⟨-, rfl, hb4⟩, ⟨-, rfl, hb3⟩⟩ := hs
    subst hb0
    rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at ht
    obtain ⟨hc1, -, hp1, hodd1, hf1,
            hc2, -, hp2, hodd2, hf2,
            hc3, -, hp3, hodd3, hf3,
            hc4, -, hp4, hodd4, hf4, -⟩ := ht
    suffices H : ∀ N : ℕ,
        N = Erdos470H3_41_47_53_43.PF5 43 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 →
        N < 10 ^ 21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by
        simp only [Erdos470H3_41_47_53_43.PF5, Erdos470H3_41_47_53_43.PF, List.cons_append,
          List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        ring)
    rintro N rfl hlt hw hdef
    have k1 := Nat.le_self_pow hf1.ne' q1
    have k2 := Nat.le_self_pow hf2.ne' q2
    have k3 := Nat.le_self_pow hf3.ne' q3
    have k4 := Nat.le_self_pow hf4.ne' q4
    have hs0 : Erdos470H3_41_47_53_43.PF5 43 b1 b2 b3 b4 * 7284585 < 10 ^ 21 := by
      calc Erdos470H3_41_47_53_43.PF5 43 b1 b2 b3 b4 * 7284585
          = Erdos470H3_41_47_53_43.PF5 43 b1 b2 b3 b4 * (49 * 51 * 53 * 55) := by norm_num
        _ ≤ Erdos470H3_41_47_53_43.PF5 43 b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega))
        _ = Erdos470H3_41_47_53_43.PF5 43 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
        _ < 10 ^ 21 := hlt
    exact Erdos470H3_41_47_53_43.mainClause (Or.inr rfl) (by norm_num) (by decide) (by norm_num) (by norm_num)
      hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hodd1 hodd2 hodd3 hodd4 hc1 hc2 hc3 hc4
      hf1 hf2 hf3 hf4 (Erdos470H3_41_47_53_43.box_C2 hb1 hb2 hb3 hb4 hs0) hlt hw hdef
