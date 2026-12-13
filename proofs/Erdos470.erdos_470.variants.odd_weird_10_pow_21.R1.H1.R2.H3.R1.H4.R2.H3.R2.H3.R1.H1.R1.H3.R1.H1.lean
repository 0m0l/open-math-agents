import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H3.R1.H1
-- Credit: @JosephCarmichael
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H3.R1.H2.R1.H1.lean (via LTS Wiki)
-- Uniform subset-sum gap growth (threshold 83 for base 154077 = 3 * 7 * 11 * 23 * 29)
-- combined with branch-and-bound + gcd obstruction + last-prime gap check.

namespace Erdos470H1Step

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

private lemma sigmaPE_ge_succ_of_pos (p e : ℕ) (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [sigmaPE_succ_eq]
  have h1 := sigmaPE_pos p k
  have h2 := Nat.mul_le_mul_left p h1
  omega

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit := sum_div_split hn
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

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

/- ### Interval verifier for base 154077 = 3 * 7 * 11 * 23 * 29 -/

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

/- ### Threshold 83 subset-sum property for base 154077 -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 83 ≤ t → t + 83 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def pdivs154077 : List ℕ :=
  [51359, 22011, 14007, 7337, 6699, 5313, 4669, 2233, 2001, 1771, 957, 759, 667, 609, 483,
   319, 253, 231, 203, 161, 87, 77, 69, 33, 29, 23, 21, 11, 7, 3, 1]

set_option maxRecDepth 4096 in
private lemma pdivs154077_ok :
    pdivs154077.Nodup ∧ (∀ x ∈ pdivs154077, 154077 % x = 0 ∧ x < 154077) ∧
    containedB [(83, 122320)] (subsetSumIvs pdivs154077) = true := by decide

private lemma sig_154077 : ∑ d ∈ (154077 : ℕ).divisors, d = 276480 := by
  have h1 : (154077 : ℕ) = 3 * 7 * 11 * 23 * 29 := by norm_num
  rw [h1]
  rw [sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
      sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide)]
  have s3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := by
    simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3) 1
  have s7 : ∑ d ∈ (7 : ℕ).divisors, d = 8 := by
    simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 7) 1
  have s11 : ∑ d ∈ (11 : ℕ).divisors, d = 12 := by
    simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 11) 1
  have s23 : ∑ d ∈ (23 : ℕ).divisors, d = 24 := by
    simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 23) 1
  have s29 : ∑ d ∈ (29 : ℕ).divisors, d = 30 := by
    simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 29) 1
  rw [s3, s7, s11, s23, s29]

private lemma pp_154077_iv : ∀ t, 83 ≤ t → t ≤ 122320 →
    ∃ U ⊆ (154077 : ℕ).properDivisors, ∑ d ∈ U, d = t := by
  obtain ⟨hnd, hmem, hcont⟩ := pdivs154077_ok
  have hv := validIvs_contained (validIvs_subsetSumIvs pdivs154077 hnd) hcont
  have hsub : pdivs154077.toFinset ⊆ (154077 : ℕ).properDivisors := by
    intro x hx
    obtain ⟨hm, hlt⟩ := hmem x (List.mem_toFinset.mp hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hm, hlt⟩
  intro t h1 h2
  exact validIvs_sub hsub hv (83, 122320) (List.mem_singleton_self _) t h1 h2

private lemma pp_154077 : PP 154077 := by
  intro t h1 h2
  rw [sig_154077] at h2
  exact pp_154077_iv t h1 (by omega)

/- ### Uniform PP growth along the base primes 7, 11, 23, 29 -/

private def cov7 : ℕ → List ℕ
  | 0 => [3, 29]
  | 1 => [1, 3, 29]
  | 2 => [11, 23]
  | 3 => [1, 11, 23]
  | 4 => [3, 33]
  | 5 => [3, 11, 23]
  | 6 => [1, 3, 11, 23]
  | _ => []

private def cov11 : ℕ → List ℕ
  | 0 => [21]
  | 1 => [1, 21]
  | 2 => [23]
  | 3 => [3, 21]
  | 4 => [1, 3, 21]
  | 5 => [3, 23]
  | 6 => [1, 3, 23]
  | 7 => [7, 21]
  | 8 => [1, 7, 21]
  | 9 => [7, 23]
  | 10 => [3, 7, 21]
  | _ => []

private def cov23 : ℕ → List ℕ
  | 0 => [3, 7, 11, 21, 29, 33]
  | 1 => [1, 3, 7, 11, 21, 29, 33]
  | 2 => [1, 7, 21, 77]
  | 3 => [1, 29, 77]
  | 4 => [3, 7, 21, 77]
  | 5 => [1, 3, 7, 21, 77]
  | 6 => [1, 11, 21, 77]
  | 7 => [1, 33, 77]
  | 8 => [3, 11, 21, 77]
  | 9 => [1, 3, 11, 21, 77]
  | 10 => [1, 7, 29, 77]
  | 11 => [7, 21, 87]
  | 12 => [7, 11, 21, 77]
  | 13 => [1, 7, 11, 21, 77]
  | 14 => [1, 11, 29, 77]
  | 15 => [3, 7, 11, 21, 77]
  | 16 => [1, 3, 7, 11, 21, 77]
  | 17 => [1, 3, 11, 29, 77]
  | 18 => [1, 11, 33, 77]
  | 19 => [1, 3, 11, 21, 87]
  | 20 => [7, 11, 29, 77]
  | 21 => [1, 7, 11, 29, 77]
  | 22 => [7, 11, 21, 87]
  | _ => []

private def cov29 : ℕ → List ℕ
  | 0 => [3, 7, 21, 23, 33]
  | 1 => [1, 3, 7, 21, 23, 33]
  | 2 => [1, 11, 21, 23, 33]
  | 3 => [3, 7, 11, 69]
  | 4 => [3, 11, 21, 23, 33]
  | 5 => [1, 3, 11, 21, 23, 33]
  | 6 => [3, 21, 69]
  | 7 => [1, 3, 21, 69]
  | 8 => [7, 11, 21, 23, 33]
  | 9 => [1, 7, 11, 21, 23, 33]
  | 10 => [7, 21, 69]
  | 11 => [3, 7, 11, 21, 23, 33]
  | 12 => [1, 3, 7, 11, 21, 23, 33]
  | 13 => [3, 7, 21, 69]
  | 14 => [1, 3, 7, 21, 69]
  | 15 => [1, 11, 21, 69]
  | 16 => [1, 3, 7, 23, 69]
  | 17 => [3, 11, 21, 69]
  | 18 => [1, 3, 11, 21, 69]
  | 19 => [3, 11, 23, 69]
  | 20 => [1, 3, 11, 23, 69]
  | 21 => [7, 11, 21, 69]
  | 22 => [1, 7, 11, 21, 69]
  | 23 => [7, 11, 23, 69]
  | 24 => [3, 7, 11, 21, 69]
  | 25 => [1, 3, 7, 11, 21, 69]
  | 26 => [3, 7, 11, 23, 69]
  | 27 => [1, 3, 7, 11, 23, 69]
  | 28 => [1, 3, 11, 23, 77]
  | _ => []

private lemma cov7_ok : ∀ r < 7, (cov7 r).sum = 32 + r ∧ (cov7 r).Nodup ∧ ∀ x ∈ cov7 r, 22011 % x = 0 := by decide
private lemma cov11_ok : ∀ r < 11, (cov11 r).sum = 21 + r ∧ (cov11 r).Nodup ∧ ∀ x ∈ cov11 r, 14007 % x = 0 := by decide
private lemma cov23_ok : ∀ r < 23, (cov23 r).sum = 104 + r ∧ (cov23 r).Nodup ∧ ∀ x ∈ cov23 r, 6699 % x = 0 := by decide
private lemma cov29_ok : ∀ r < 29, (cov29 r).sum = 87 + r ∧ (cov29 r).Nodup ∧ ∀ x ∈ cov29 r, 5313 % x = 0 := by decide

private lemma lift_prime_step {m p k m0 L : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hp29 : p ≤ 29)
    (hpm : ¬ p ∣ m) (hm0 : m0 ∣ m) (hmpos : 0 < m) (hk : 1 ≤ k)
    (h154 : 154077 ∣ m * p ^ k) (hPA : PP (m * p ^ k))
    (hr : 179 * (m * p ^ k) ≤ 100 * ∑ d ∈ (m * p ^ k).divisors, d)
    (hL : L + p ≤ 130)
    (hcov : ∀ r < p, ∃ U ⊆ m0.divisors, ∑ d ∈ U, d = L + r) :
    PP (m * p ^ (k + 1)) ∧ 179 * (m * p ^ (k + 1)) ≤ 100 * ∑ d ∈ (m * p ^ (k + 1)).divisors, d := by
  set A := m * p ^ k
  set N := m * p ^ (k + 1)
  have hNeq : N = p * A := by dsimp only [A, N]; rw [pow_succ]; ring
  have hApos : 0 < A := Nat.mul_pos hmpos (pow_pos hp.pos k)
  have hNpos : 0 < N := by rw [hNeq]; exact Nat.mul_pos hp.pos hApos
  have hAle : 154077 ≤ A := Nat.le_of_dvd hApos h154
  have hN154 : 154077 ∣ N := dvd_trans h154 (by rw [hNeq]; exact dvd_mul_left A p)
  have hNle : 154077 ≤ N := Nat.le_of_dvd hNpos hN154
  have hσA : ∑ d ∈ A.divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := sig_mul_pow hp hpm k
  have hσN : ∑ d ∈ N.divisors, d = (∑ d ∈ m.divisors, d) + p * ∑ d ∈ A.divisors, d := by
    rw [show N = m * p ^ (k + 1) from rfl, sig_mul_pow hp hpm (k + 1), sigmaPE_succ_eq, hσA]; ring
  have hratio : 179 * N ≤ 100 * ∑ d ∈ N.divisors, d := by
    rw [hσN, hNeq]
    have := Nat.mul_le_mul_left p hr
    nlinarith
  refine ⟨?_, hratio⟩
  have hσm_le : 8 * ∑ d ∈ m.divisors, d ≤ ∑ d ∈ A.divisors, d := by
    rw [hσA]
    have hsp : 8 ≤ sigmaPE p k := le_trans (by omega) (sigmaPE_ge_succ_of_pos p k hk)
    calc 8 * ∑ d ∈ m.divisors, d = (∑ d ∈ m.divisors, d) * 8 := by ring
      _ ≤ (∑ d ∈ m.divisors, d) * sigmaPE p k := Nat.mul_le_mul_left _ hsp
  have hA_le_σA : A ≤ ∑ d ∈ A.divisors, d := by
    have := sum_div_split hApos; omega
  have half_rep : ∀ t, 83 ≤ t → 2 * t + N ≤ ∑ d ∈ N.divisors, d →
      ∃ W ⊆ N.properDivisors, ∑ d ∈ W, d = t := by
    intro t ht hhalf
    by_cases hsmall : t ≤ 122320
    · obtain ⟨U, hU, hUs⟩ := pp_154077_iv t ht hsmall
      refine ⟨U, ?_, hUs⟩
      intro x hx
      have hx' := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hx'.1 hN154, lt_of_lt_of_le hx'.2 hNle⟩
    · set r := (t - L) % p
      set b := (t - L) / p
      have hrlt : r < p := Nat.mod_lt _ hp.pos
      have htb : t = L + r + p * b := by
        have hdm : p * b + r = t - L := Nat.div_add_mod (t - L) p
        omega
      have hb83 : 83 ≤ b := by nlinarith
      have hble : b + 83 + A ≤ ∑ d ∈ A.divisors, d := by
        have h2pb : 2 * (p * b) + p * A ≤ (∑ d ∈ m.divisors, d) + p * ∑ d ∈ A.divisors, d := by
          rw [hσN, hNeq] at hhalf; omega
        have hmul : 2 * p * (b + 83 + A) ≤ 2 * p * ∑ d ∈ A.divisors, d := by nlinarith
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      obtain ⟨U, hU, hUs⟩ := hcov r hrlt
      obtain ⟨V, hV, hVs⟩ := hPA b hb83 hble
      have hUm : U ⊆ m.divisors := by
        intro x hx
        have hx' := Nat.mem_divisors.mp (hU hx)
        exact Nat.mem_divisors.mpr ⟨dvd_trans hx'.1 hm0, hmpos.ne'⟩
      obtain ⟨W, hW, hWs⟩ := combine hmpos hp hpm (dvd_mul_right m (p ^ k)) hApos hUm hV
      rw [← hNeq] at hW
      exact ⟨W, hW, by rw [hWs, hUs, hVs, htb]⟩
  intro t ht1 ht2
  have hsN := sum_div_split hNpos
  by_cases hhalf : 2 * t + N ≤ ∑ d ∈ N.divisors, d
  · exact half_rep t ht1 hhalf
  · obtain ⟨W, hW, hWs⟩ := half_rep ((∑ d ∈ N.divisors, d) - N - t) (by omega) (by omega)
    refine ⟨N.properDivisors \ W, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hW
    omega

private lemma lift_prime_pow {m p m0 L : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hp29 : p ≤ 29)
    (hpm : ¬ p ∣ m) (hm0 : m0 ∣ m) (hmpos : 0 < m)
    (h154 : 154077 ∣ m * p) (hPA : PP (m * p))
    (hr : 179 * (m * p) ≤ 100 * ∑ d ∈ (m * p).divisors, d)
    (hL : L + p ≤ 130)
    (hcov : ∀ r < p, ∃ U ⊆ m0.divisors, ∑ d ∈ U, d = L + r) :
    ∀ e, 1 ≤ e → PP (m * p ^ e) ∧ 179 * (m * p ^ e) ≤ 100 * ∑ d ∈ (m * p ^ e).divisors, d := by
  intro e he
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  induction k with
  | zero => simpa using ⟨hPA, hr⟩
  | succ k ih =>
    obtain ⟨hP1, hr1⟩ := ih (by omega)
    have h154k : 154077 ∣ m * p ^ (k + 1) := by
      have : m * p ∣ m * p ^ (k + 1) := Nat.mul_dvd_mul_left m (dvd_pow_self p (by omega))
      exact dvd_trans h154 this
    exact lift_prime_step hp hp7 hp29 hpm hm0 hmpos (by omega) h154k hP1 hr1 hL hcov

private lemma cov_of_table {p m0 L : ℕ} (hm0pos : 0 < m0) (f : ℕ → List ℕ)
    (hf : ∀ r < p, (f r).sum = L + r ∧ (f r).Nodup ∧ ∀ x ∈ f r, m0 % x = 0) :
    ∀ r < p, ∃ U ⊆ m0.divisors, ∑ d ∈ U, d = L + r := by
  intro r hr
  obtain ⟨hsum, hnd, hdv⟩ := hf r hr
  refine ⟨(f r).toFinset, ?_, ?_⟩
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero (hdv x (List.mem_toFinset.mp hx)), hm0pos.ne'⟩
  · rw [List.sum_toFinset _ hnd]; simpa using hsum

private def PF (e7 e11 e23 e29 : ℕ) : ℕ := 3 * 7 ^ e7 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29

private def SF (e7 e11 e23 e29 : ℕ) : ℕ :=
  4 * sigmaPE 7 e7 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma sigPF (e7 e11 e23 e29 : ℕ) : ∑ d ∈ (PF e7 e11 e23 e29).divisors, d = SF e7 e11 e23 e29 := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p29 : Nat.Prime 29 := by decide
  have h29 : ¬ 29 ∣ 3 * 7 ^ e7 * 11 ^ e11 * 23 ^ e23 :=
    ndvd_mul2 p29 (ndvd_mul2 p29 (ndvd_mul2 p29 (by decide) (ndvd_pow p29 p7 (by decide)))
      (ndvd_pow p29 p11 (by decide))) (ndvd_pow p29 p23 (by decide))
  have h23 : ¬ 23 ∣ 3 * 7 ^ e7 * 11 ^ e11 :=
    ndvd_mul2 p23 (ndvd_mul2 p23 (by decide) (ndvd_pow p23 p7 (by decide)))
      (ndvd_pow p23 p11 (by decide))
  have h11 : ¬ 11 ∣ 3 * 7 ^ e7 :=
    ndvd_mul2 p11 (by decide) (ndvd_pow p11 p7 (by decide))
  have h7 : ¬ 7 ∣ 3 := by decide
  have s3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := by
    simpa [sigmaPE] using sum_divisors_prime_pow_eq_sigmaPE p3 1
  unfold PF SF
  rw [sig_mul_pow p29 h29 e29, sig_mul_pow p23 h23 e23, sig_mul_pow p11 h11 e11, sig_mul_pow p7 h7 e7, s3]

private lemma pp_PF {e7 e11 e23 e29 : ℕ} (h7 : 1 ≤ e7) (h11 : 1 ≤ e11) (h23 : 1 ≤ e23) (h29 : 1 ≤ e29) :
    PP (PF e7 e11 e23 e29) ∧ 179 * PF e7 e11 e23 e29 ≤ 100 * ∑ d ∈ (PF e7 e11 e23 e29).divisors, d := by
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p29 : Nat.Prime 29 := by decide
  have hbase : PP (22011 * 7) ∧ 179 * (22011 * 7) ≤ 100 * ∑ d ∈ (22011 * 7 : ℕ).divisors, d := by
    have heq : (22011 * 7 : ℕ) = 154077 := by norm_num
    rw [heq, sig_154077]
    exact ⟨pp_154077, by norm_num⟩
  have step1 := lift_prime_pow p7 (by decide) (by decide) (by decide : ¬ 7 ∣ 22011) (dvd_refl 22011)
    (by decide) (by norm_num : 154077 ∣ 22011 * 7) hbase.1 hbase.2 (by decide : 32 + 7 ≤ 130)
    (cov_of_table (by decide) cov7 cov7_ok) e7 h7
  have hstep1_eq : 22011 * 7 ^ e7 = (3 * 7 ^ e7 * 23 * 29) * 11 := by ring
  rw [hstep1_eq] at step1
  have hm11 : ¬ 11 ∣ 3 * 7 ^ e7 * 23 * 29 :=
    ndvd_mul2 p11 (ndvd_mul2 p11 (ndvd_mul2 p11 (by decide) (ndvd_pow p11 p7 (by decide))) (by decide)) (by decide)
  have hm11_dvd : 14007 ∣ 3 * 7 ^ e7 * 23 * 29 := by
    have : 7 ∣ 7 ^ e7 := dvd_pow_self 7 (by omega)
    obtain ⟨c, hc⟩ := this
    refine ⟨c, ?_⟩; rw [hc]; ring
  have h154_1 : 154077 ∣ 3 * 7 ^ e7 * 23 * 29 * 11 := by
    obtain ⟨c, hc⟩ := hm11_dvd
    refine ⟨c, ?_⟩; rw [hc]; ring
  have step2 := lift_prime_pow p11 (by decide) (by decide) hm11 hm11_dvd
    (by positivity) h154_1 step1.1 step1.2 (by decide : 21 + 11 ≤ 130)
    (cov_of_table (by decide) cov11 cov11_ok) e11 h11
  have hstep2_eq : 3 * 7 ^ e7 * 23 * 29 * 11 ^ e11 = (3 * 7 ^ e7 * 11 ^ e11 * 29) * 23 := by ring
  rw [hstep2_eq] at step2
  have hm23 : ¬ 23 ∣ 3 * 7 ^ e7 * 11 ^ e11 * 29 :=
    ndvd_mul2 p23 (ndvd_mul2 p23 (ndvd_mul2 p23 (by decide) (ndvd_pow p23 p7 (by decide)))
      (ndvd_pow p23 p11 (by decide))) (by decide)
  have hm23_dvd : 6699 ∣ 3 * 7 ^ e7 * 11 ^ e11 * 29 := by
    obtain ⟨c1, hc1⟩ := dvd_pow_self 7 (show e7 ≠ 0 by omega)
    obtain ⟨c2, hc2⟩ := dvd_pow_self 11 (show e11 ≠ 0 by omega)
    refine ⟨c1 * c2, ?_⟩; rw [hc1, hc2]; ring
  have h154_2 : 154077 ∣ 3 * 7 ^ e7 * 11 ^ e11 * 29 * 23 := by
    obtain ⟨c, hc⟩ := hm23_dvd
    refine ⟨c, ?_⟩; rw [hc]; ring
  have step3 := lift_prime_pow p23 (by decide) (by decide) hm23 hm23_dvd
    (by positivity) h154_2 step2.1 step2.2 (by decide : 104 + 23 ≤ 130)
    (cov_of_table (by decide) cov23 cov23_ok) e23 h23
  have hstep3_eq : 3 * 7 ^ e7 * 11 ^ e11 * 29 * 23 ^ e23 = (3 * 7 ^ e7 * 11 ^ e11 * 23 ^ e23) * 29 := by ring
  rw [hstep3_eq] at step3
  have hm29 : ¬ 29 ∣ 3 * 7 ^ e7 * 11 ^ e11 * 23 ^ e23 :=
    ndvd_mul2 p29 (ndvd_mul2 p29 (ndvd_mul2 p29 (by decide) (ndvd_pow p29 p7 (by decide)))
      (ndvd_pow p29 p11 (by decide))) (ndvd_pow p29 p23 (by decide))
  have hm29_dvd : 5313 ∣ 3 * 7 ^ e7 * 11 ^ e11 * 23 ^ e23 := by
    obtain ⟨c1, hc1⟩ := dvd_pow_self 7 (show e7 ≠ 0 by omega)
    obtain ⟨c2, hc2⟩ := dvd_pow_self 11 (show e11 ≠ 0 by omega)
    obtain ⟨c3, hc3⟩ := dvd_pow_self 23 (show e23 ≠ 0 by omega)
    refine ⟨c1 * c2 * c3, ?_⟩; rw [hc1, hc2, hc3]; ring
  have h154_3 : 154077 ∣ 3 * 7 ^ e7 * 11 ^ e11 * 23 ^ e23 * 29 := by
    obtain ⟨c, hc⟩ := hm29_dvd
    refine ⟨c, ?_⟩; rw [hc]; ring
  exact lift_prime_pow p29 (by decide) (by decide) hm29 hm29_dvd
    (by positivity) h154_3 step3.1 step3.2 (by decide : 87 + 29 ≤ 130)
    (cov_of_table (by decide) cov29 cov29_ok) e29 h29

/- ### Small-sum representation and gap growth along coprime prime powers (threshold 83) -/

private def holes : List ℕ := [2, 5, 6, 9, 13, 16, 17, 20, 46, 49, 82]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [1, 11]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 21 => [3, 7, 11]
  | 22 => [1, 3, 7, 11]
  | 23 => [23]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | 26 => [3, 23]
  | 27 => [1, 3, 23]
  | 28 => [7, 21]
  | 29 => [1, 7, 21]
  | 30 => [7, 23]
  | 31 => [3, 7, 21]
  | 32 => [1, 3, 7, 21]
  | 33 => [1, 11, 21]
  | 34 => [1, 3, 7, 23]
  | 35 => [3, 11, 21]
  | 36 => [1, 3, 11, 21]
  | 37 => [3, 11, 23]
  | 38 => [1, 3, 11, 23]
  | 39 => [7, 11, 21]
  | 40 => [1, 7, 11, 21]
  | 41 => [7, 11, 23]
  | 42 => [3, 7, 11, 21]
  | 43 => [1, 3, 7, 11, 21]
  | 44 => [3, 7, 11, 23]
  | 45 => [1, 3, 7, 11, 23]
  | 47 => [3, 21, 23]
  | 48 => [1, 3, 21, 23]
  | 50 => [3, 7, 11, 29]
  | 51 => [7, 21, 23]
  | 52 => [1, 7, 21, 23]
  | 53 => [3, 21, 29]
  | 54 => [3, 7, 21, 23]
  | 55 => [1, 3, 7, 21, 23]
  | 56 => [1, 11, 21, 23]
  | 57 => [7, 21, 29]
  | 58 => [3, 11, 21, 23]
  | 59 => [1, 3, 11, 21, 23]
  | 60 => [3, 7, 21, 29]
  | 61 => [1, 3, 7, 21, 29]
  | 62 => [7, 11, 21, 23]
  | 63 => [1, 7, 11, 21, 23]
  | 64 => [3, 11, 21, 29]
  | 65 => [3, 7, 11, 21, 23]
  | 66 => [1, 3, 7, 11, 21, 23]
  | 67 => [1, 3, 11, 23, 29]
  | 68 => [7, 11, 21, 29]
  | 69 => [1, 7, 11, 21, 29]
  | 70 => [7, 11, 23, 29]
  | 71 => [3, 7, 11, 21, 29]
  | 72 => [1, 3, 7, 11, 21, 29]
  | 73 => [3, 7, 11, 23, 29]
  | 74 => [1, 3, 7, 11, 23, 29]
  | 75 => [3, 7, 11, 21, 33]
  | 76 => [3, 21, 23, 29]
  | 77 => [1, 3, 21, 23, 29]
  | 78 => [1, 3, 7, 11, 23, 33]
  | 79 => [3, 7, 69]
  | 80 => [7, 21, 23, 29]
  | 81 => [1, 7, 21, 23, 29]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 9 => 1
  | 13 => 1
  | 16 => 1
  | 17 => 2
  | 20 => 1
  | 46 => 1
  | 49 => 1
  | 82 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 83 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 154077 % x = 0 ∧ x < 154077 := by decide

private lemma shift_ok : ∀ b, b < 83 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 154077 ∣ B) (hB : 154077 ≤ B) (hb : b < 83) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 154077 ≤ A) (hP0 : 154077 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 165 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 166 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 83 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 83) q
  have hml := Nat.mod_lt (t - 83) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 83 ≤ a ∧ a ≤ 3 * q + 82 ∧
      (b < 83 → bad b = false) ∧ q * b + 83 ≤ t := by
    by_cases hbad : (t - 83) / q < 83 ∧ bad ((t - 83) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 83) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 83) / q) ≤ q * ((t - 83) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 83) / q - shf ((t - 83) / q)) =
          q * ((t - 83) / q) - q * shf ((t - 83) / q) := Nat.mul_sub _ _ _
      exact ⟨83 + (t - 83) % q + q * shf ((t - 83) / q), (t - 83) / q - shf ((t - 83) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨83 + (t - 83) % q, (t - 83) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 83) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 83 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 83 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 154077 ≤ A) (hP0 : 154077 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 165 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 166 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

private lemma grow' {A q : ℕ} (hA : 154077 ≤ A) (hP0 : 154077 ∣ A) (hP : PP A)
    (hr : 179 * A ≤ 100 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q)
    (h1 : 3 * q + 165 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 179 * (A * q ^ e) ≤ 100 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 166 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (179 * A) ≤ q * (100 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 31 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 154077 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (179 * A) = 179 * (q * A) := by ring
    have e2 : q * (100 * ∑ d ∈ A.divisors, d) = 100 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 179 * (A * q ^ e) = (179 * A) * q ^ e := by ring
    _ ≤ (100 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (100 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 100 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 154077 ≤ A) (hP0 : 154077 ∣ A) (hP : PP A)
    (hr : 179 * A ≤ 100 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 31 ≤ q) (hs : 4 * q + 210 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 179 * (A * q ^ e) ≤ 100 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 210 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 210 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

/- ### Last prime via gcd obstruction or direct leaf check -/

private lemma finish {A r e g : ℕ} (hA : 154077 ≤ A) (hP0 : 154077 ∣ A) (hP : PP A)
    (hr0 : 179 * A ≤ 100 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 31 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 7 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := Nat.one_le_pow _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := Nat.mul_pos hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact Nat.mul_pos hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [Nat.mem_properDivisors, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold Nat.Deficient at hBdef
  unfold Nat.Abundant at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.dvd_sub gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := Nat.le_of_dvd (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := Nat.dvd_sub gN.1 gN.2
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k3 : r * 7 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 165 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 154077 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 154077 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 83 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Branch-and-bound verifier over the 4 remaining primes -/

private def sv (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => decide (d < q) && q % d == 0)

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  unfold sv
  rw [List.any_eq_false]
  intro d hd hc
  have h2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hdq', hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private def gtest (num den : ℕ) : Bool :=
  decide (2 * den ≤ num) || (decide (7 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 165 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 20 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw * q ^ j) ||
      ((gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) &&
        eloop rec j q cap num den n (pw * q) (1 + q * s))

private def tN : ℕ → ℕ → ℕ
  | q, 0 => q
  | q, k + 1 => q * tN (q + 2) k

private def tD : ℕ → ℕ → ℕ
  | q, 0 => q - 1
  | q, k + 1 => (q - 1) * tD (q + 2) k

private def qloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, q, cap, num, den => decide (cap < q ^ (j + 1)) || decide (num * tN q j ≤ 2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 20 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 500 lo cap num den

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 179 * A ≤ 100 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 154077 ≤ A → 154077 ∣ A → 31 ≤ lo →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 7 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (Nat.le_mul_of_pos_right A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm hho hab hdef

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
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, _, _, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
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
    3 * r + 165 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := Nat.mul_le_mul_left 3 hmin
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
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := List.contains_iff_mem.mp hb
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
      exact floop_ok (by omega) 20 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 154077 ≤ A) (hP0 : 154077 ∣ A) (hP : PP A)
    (hr0 : 179 * A ≤ 100 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 31 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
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
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 154077 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 154077 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 83 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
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
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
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

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 154077 ≤ A → 154077 ∣ A → 31 ≤ lo →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hodd hab hdef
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
    have hltN : A * q ^ e < N := by
      have := Nat.mul_le_mul_left (A * q ^ e) hM2
      have := Nat.mul_pos hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 154077 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) hab hdef
        rw [hNM, Nat.mul_div_cancel_left _ (Nat.mul_pos hApos hpos), Nat.le_div_iff_mul_le hpos,
          Nat.mul_comm]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := Nat.pow_le_pow_right hq.pos hee
          have c2 := Nat.mul_le_mul c1 hqk
          omega
        · rcases Nat.eq_or_lt_of_le hee with heq | hlt
          · subst heq; exact final_e h1
          · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
            exact ihn (e' + 1) _ _ rfl rfl (by omega) hlt h2
    have keyQ : ∀ (n q0 : ℕ), q0 ≤ q → q0 % 2 = 1 → 2 ≤ q0 →
        qloop (gBB k) (k + 1) n q0 cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q0 _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q0 hq0 hodd0 h20 h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with (h | h) | ⟨h1, h2⟩
        · exfalso
          have c1 : q0 ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq0 _
          have c2 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
          have c3 : q ^ (k + 1 + 1) = q * q ^ (k + 1) := by rw [pow_succ']
          have c4 := Nat.mul_le_mul c2 hqk
          omega
        · exfalso
          have ht0 : tailC (k + 1) q0 A N := ⟨q, e, hq, hq0, hqA, he, ht'⟩
          exact ab_cut ht0 hApos h20 h hab
        · rcases Nat.eq_or_lt_of_le hq0 with heq | hlt
          · rw [heq] at h1
            rcases h1 with h1 | h1
            · exact absurd h1 (by rw [sv_false hq]; decide)
            · exact keyE 20 1 q (q + 1) (pow_one q).symm (sigmaPE_one q).symm (by omega) he h1
          · exact ihn (q0 + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    exact keyQ 500 lo hqlo hodd (by omega) h

/- ### Prefix box loop over (e7, e11, e23, e29) -/

private def checkP (P S : ℕ) : Bool :=
  decide (S * tN 31 3 ≤ 2 * P * tD 31 3) ||
  gtest S P ||
  gBB 3 31 ((10 ^ 21 - 1) / P) S P

private def loop29 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, P0, S0, pw, s =>
    decide (10 ^ 21 ≤ P0 * pw * 1324785) ||
    (checkP (P0 * pw) (S0 * s) && loop29 n P0 S0 (pw * 29) (1 + 29 * s))

private def loop23 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, P0, S0, pw, s =>
    decide (10 ^ 21 ≤ P0 * pw * 29 * 1324785) ||
    (loop29 15 (P0 * pw) (S0 * s) 29 30 && loop23 n P0 S0 (pw * 23) (1 + 23 * s))

private def loop11 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, P0, S0, pw, s =>
    decide (10 ^ 21 ≤ P0 * pw * 23 * 29 * 1324785) ||
    (loop23 15 (P0 * pw) (S0 * s) 23 24 && loop11 n P0 S0 (pw * 11) (1 + 11 * s))

private lemma loop29_ok : ∀ (n k P0 S0 e29 : ℕ), 1 ≤ k → k ≤ e29 →
    loop29 n P0 S0 (29 ^ k) (sigmaPE 29 k) = true →
    P0 * 29 ^ e29 * 1324785 < 10 ^ 21 →
    checkP (P0 * 29 ^ e29) (S0 * sigmaPE 29 e29) = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h _; simp [loop29] at h
  | succ n ih =>
    intro k P0 S0 e29 hk hke h hlt
    simp only [loop29, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : 29 ^ k ≤ 29 ^ e29 := Nat.pow_le_pow_right (by decide) hke
      have := Nat.mul_le_mul_right 1324785 (Nat.mul_le_mul_left P0 this)
      omega
    · rcases Nat.eq_or_lt_of_le hke with rfl | hlt'
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact ih (k + 1) P0 S0 e29 (by omega) hlt' h2 hlt

private lemma loop23_ok : ∀ (n k P0 S0 e23 e29 : ℕ), 1 ≤ k → k ≤ e23 → 1 ≤ e29 →
    loop23 n P0 S0 (23 ^ k) (sigmaPE 23 k) = true →
    P0 * 23 ^ e23 * 29 ^ e29 * 1324785 < 10 ^ 21 →
    checkP (P0 * 23 ^ e23 * 29 ^ e29) (S0 * sigmaPE 23 e23 * sigmaPE 29 e29) = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ h _; simp [loop23] at h
  | succ n ih =>
    intro k P0 S0 e23 e29 hk hke he29 h hlt
    simp only [loop23, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have c1 : 23 ^ k ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) hke
      have c2 : 29 ≤ 29 ^ e29 := Nat.le_self_pow (by omega) 29
      have c3 := Nat.mul_le_mul (Nat.mul_le_mul_left P0 c1) c2
      have c4 := Nat.mul_le_mul_right 1324785 c3
      omega
    · rcases Nat.eq_or_lt_of_le hke with rfl | hlt'
      · refine loop29_ok 15 1 (P0 * 23 ^ k) (S0 * sigmaPE 23 k) e29 le_rfl he29 ?_ hlt
        rw [pow_one, sigmaPE_one]
        exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact ih (k + 1) P0 S0 e23 e29 (by omega) hlt' he29 h2 hlt

private lemma loop11_ok : ∀ (n k P0 S0 e11 e23 e29 : ℕ), 1 ≤ k → k ≤ e11 → 1 ≤ e23 → 1 ≤ e29 →
    loop11 n P0 S0 (11 ^ k) (sigmaPE 11 k) = true →
    P0 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * 1324785 < 10 ^ 21 →
    checkP (P0 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29)
      (S0 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29) = true := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h _; simp [loop11] at h
  | succ n ih =>
    intro k P0 S0 e11 e23 e29 hk hke he23 he29 h hlt
    simp only [loop11, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have c1 : 11 ^ k ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) hke
      have c2 : 23 ≤ 23 ^ e23 := Nat.le_self_pow (by omega) 23
      have c3 : 29 ≤ 29 ^ e29 := Nat.le_self_pow (by omega) 29
      have c4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P0 c1) c2) c3
      have c5 := Nat.mul_le_mul_right 1324785 c4
      omega
    · rcases Nat.eq_or_lt_of_le hke with rfl | hlt'
      · refine loop23_ok 15 1 (P0 * 11 ^ k) (S0 * sigmaPE 11 k) e23 e29 le_rfl he23 he29 ?_ hlt
        rw [pow_one, sigmaPE_one]
        exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact ih (k + 1) P0 S0 e11 e23 e29 (by omega) hlt' he23 he29 h2 hlt

set_option maxHeartbeats 800000 in
private lemma e7_ok_1 : loop11 15 (3 * 7 ^ 1) (4 * sigmaPE 7 1) 11 12 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma e7_ok_2 : loop11 15 (3 * 7 ^ 2) (4 * sigmaPE 7 2) 11 12 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma e7_ok_3 : loop11 15 (3 * 7 ^ 3) (4 * sigmaPE 7 3) 11 12 = true := by decide
set_option maxHeartbeats 1500000 in
private lemma e7_ok_4 : loop11 15 (3 * 7 ^ 4) (4 * sigmaPE 7 4) 11 12 = true := by decide
set_option maxHeartbeats 1000000 in
private lemma e7_ok_5 : loop11 15 (3 * 7 ^ 5) (4 * sigmaPE 7 5) 11 12 = true := by decide
private lemma e7_ok_6 : loop11 15 (3 * 7 ^ 6) (4 * sigmaPE 7 6) 11 12 = true := by decide
set_option maxHeartbeats 800000 in
private lemma e7_ok_7 : loop11 15 (3 * 7 ^ 7) (4 * sigmaPE 7 7) 11 12 = true := by decide
private lemma e7_ok_8 : loop11 15 (3 * 7 ^ 8) (4 * sigmaPE 7 8) 11 12 = true := by decide
private lemma e7_ok_9 : loop11 15 (3 * 7 ^ 9) (4 * sigmaPE 7 9) 11 12 = true := by decide
private lemma e7_ok_10 : loop11 15 (3 * 7 ^ 10) (4 * sigmaPE 7 10) 11 12 = true := by decide
private lemma e7_ok_11 : loop11 15 (3 * 7 ^ 11) (4 * sigmaPE 7 11) 11 12 = true := by decide
private lemma e7_ok_12 : loop11 15 (3 * 7 ^ 12) (4 * sigmaPE 7 12) 11 12 = true := by decide

private lemma checkP_all {e7 e11 e23 e29 : ℕ} (h7 : 1 ≤ e7) (h11 : 1 ≤ e11) (h23 : 1 ≤ e23) (h29 : 1 ≤ e29)
    (hlt : PF e7 e11 e23 e29 * 1324785 < 10 ^ 21) :
    checkP (PF e7 e11 e23 e29) (SF e7 e11 e23 e29) = true := by
  have he7_le : e7 ≤ 12 := by
    by_contra hbig
    have h13 : 13 ≤ e7 := by omega
    have c7 : 7 ^ 13 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) h13
    have c11 : 11 ≤ 11 ^ e11 := Nat.le_self_pow (by omega) 11
    have c23 : 23 ≤ 23 ^ e23 := Nat.le_self_pow (by omega) 23
    have c29 : 29 ≤ 29 ^ e29 := Nat.le_self_pow (by omega) 29
    have hP : 3 * 7 ^ 13 * 11 * 23 * 29 ≤ PF e7 e11 e23 e29 := by
      unfold PF
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 c7) c11) c23) c29
      exact this
    have := Nat.mul_le_mul_right 1324785 hP
    omega
  have run : ∀ h : loop11 15 (3 * 7 ^ e7) (4 * sigmaPE 7 e7) 11 12 = true,
      checkP (PF e7 e11 e23 e29) (SF e7 e11 e23 e29) = true := by
    intro h
    refine loop11_ok 15 1 (3 * 7 ^ e7) (4 * sigmaPE 7 e7) e11 e23 e29 le_rfl h11 h23 h29 ?_ hlt
    rw [pow_one, sigmaPE_one]
    exact h
  interval_cases e7
  · exact run e7_ok_1
  · exact run e7_ok_2
  · exact run e7_ok_3
  · exact run e7_ok_4
  · exact run e7_ok_5
  · exact run e7_ok_6
  · exact run e7_ok_7
  · exact run e7_ok_8
  · exact run e7_ok_9
  · exact run e7_ok_10
  · exact run e7_ok_11
  · exact run e7_ok_12

private lemma ndvdPF {q e7 e11 e23 e29 : ℕ} (hq : q.Prime) (h31 : 31 ≤ q) :
    ¬ q ∣ PF e7 e11 e23 e29 := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p29 : Nat.Prime 29 := by decide
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq
    (fun h => by have := (Nat.prime_dvd_prime_iff_eq hq p3).mp h; omega)
    (ndvd_pow hq p7 (by omega)))
    (ndvd_pow hq p11 (by omega)))
    (ndvd_pow hq p23 (by omega)))
    (ndvd_pow hq p29 (by omega))

private lemma mainC {e7 e11 e23 e29 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ}
    (he7 : 1 ≤ e7) (he11 : 1 ≤ e11) (he23 : 1 ≤ e23) (he29 : 1 ≤ e29)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (hc1 : 31 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hlt : PF e7 e11 e23 e29 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21)
    (hw : (PF e7 e11 e23 e29 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF e7 e11 e23 e29 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) :
    False := by
  set P := PF e7 e11 e23 e29
  have h154 : 154077 ∣ P := by
    obtain ⟨c7, hc7⟩ := dvd_pow_self 7 (show e7 ≠ 0 by omega)
    obtain ⟨c11, hc11⟩ := dvd_pow_self 11 (show e11 ≠ 0 by omega)
    obtain ⟨c23, hc23⟩ := dvd_pow_self 23 (show e23 ≠ 0 by omega)
    obtain ⟨c29, hc29⟩ := dvd_pow_self 29 (show e29 ≠ 0 by omega)
    refine ⟨c7 * c11 * c23 * c29, ?_⟩
    change PF e7 e11 e23 e29 = _
    unfold PF; rw [hc7, hc11, hc23, hc29]; ring
  have hPpos : 0 < P := by unfold P PF; positivity
  have hP154 : 154077 ≤ P := Nat.le_of_dvd hPpos h154
  have z1 : 0 < q1 := hp1.pos
  have z2 : 0 < q2 := hp2.pos
  have z3 : 0 < q3 := hp3.pos
  have z4 : 0 < q4 := hp4.pos
  have lq1 : 31 ≤ q1 ^ f1 := le_trans hc1 (Nat.le_self_pow hf1.ne' q1)
  have lq2 : 33 ≤ q2 ^ f2 := le_trans (by omega) (Nat.le_self_pow hf2.ne' q2)
  have lq3 : 35 ≤ q3 ^ f3 := le_trans (by omega) (Nat.le_self_pow hf3.ne' q3)
  have lq4 : 37 ≤ q4 ^ f4 := le_trans (by omega) (Nat.le_self_pow hf4.ne' q4)
  have hPlt : P * 1324785 < 10 ^ 21 := by
    have k1 : P * 31 * 33 * 35 * 37 ≤ P * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P lq1) lq2) lq3) lq4
    have k2 : P * 1324785 = P * 31 * 33 * 35 * 37 := by ring
    omega
  have sz1 : P * q1 ^ 4 < 10 ^ 21 := by
    have k1 : q1 ≤ q1 ^ f1 := Nat.le_self_pow hf1.ne' q1
    have k2 : q1 ≤ q2 ^ f2 := le_trans (by omega) (Nat.le_self_pow hf2.ne' q2)
    have k3 : q1 ≤ q3 ^ f3 := le_trans (by omega) (Nat.le_self_pow hf3.ne' q3)
    have k4 : q1 ≤ q4 ^ f4 := le_trans (by omega) (Nat.le_self_pow hf4.ne' q4)
    have k5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P k1) k2) k3) k4
    have k6 : P * q1 ^ 4 = P * q1 * q1 * q1 * q1 := by ring
    omega
  have sz2 : (P * q1 ^ f1) * q2 ^ 3 < 10 ^ 21 := by
    have k2 : q2 ≤ q2 ^ f2 := Nat.le_self_pow hf2.ne' q2
    have k3 : q2 ≤ q3 ^ f3 := le_trans (by omega) (Nat.le_self_pow hf3.ne' q3)
    have k4 : q2 ≤ q4 ^ f4 := le_trans (by omega) (Nat.le_self_pow hf4.ne' q4)
    have k5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (P * q1 ^ f1) k2) k3) k4
    have k6 : P * q1 ^ f1 * q2 ^ 3 = P * q1 ^ f1 * q2 * q2 * q2 := by ring
    omega
  have sz3 : (P * q1 ^ f1 * q2 ^ f2) * q3 ^ 2 < 10 ^ 21 := by
    have k3 : q3 ≤ q3 ^ f3 := Nat.le_self_pow hf3.ne' q3
    have k4 : q3 ≤ q4 ^ f4 := le_trans (by omega) (Nat.le_self_pow hf4.ne' q4)
    have k5 := Nat.mul_le_mul (Nat.mul_le_mul_left (P * q1 ^ f1 * q2 ^ f2) k3) k4
    have k6 : P * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = P * q1 ^ f1 * q2 ^ f2 * q3 * q3 := by ring
    omega
  have M1 : 154077 * 31 ≤ P * q1 ^ f1 := Nat.mul_le_mul hP154 lq1
  have M2 : 154077 * 31 * 33 ≤ P * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 lq2
  have nd1 : ¬ q1 ∣ P := ndvdPF hp1 hc1
  have nd2 : ¬ q2 ∣ P * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ P * q1 ^ f1 * q2 ^ f2 :=
    ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ P * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
    ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega)))
      (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  obtain ⟨PP0, R0⟩ := pp_PF he7 he11 he23 he29
  have G1 := grow hP154 h154 PP0 R0 hp1 nd1 hc1
    (size_ok (QB := 9000) sz1 hP154 (by norm_num) (by norm_num)) f1
  have G2 := grow (le_trans hP154 (Nat.le_mul_of_pos_right P (pow_pos z1 _))) (Dvd.dvd.mul_right h154 _)
    G1.1 G1.2 hp2 nd2 (by omega)
    (size_ok (QB := 60000) sz2 M1 (by norm_num) (by norm_num)) f2
  have G3 := grow (le_trans (by norm_num) M2)
    (Dvd.dvd.mul_right (Dvd.dvd.mul_right h154 _) _)
    G2.1 G2.2 hp3 nd3 (by omega)
    (size_ok (QB := 2600000) sz3 M2 (by norm_num) (by norm_num)) f3
  have ht : tailC 3 31 P (P * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
    simp only [tailC]
    exact ⟨q1, f1, hp1, hc1, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3,
      q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
  have hchk := checkP_all he7 he11 he23 he29 hPlt
  rw [← sigPF e7 e11 e23 e29] at hchk
  unfold checkP at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (hcut | hgt) | hbb
  · exact ab_cut ht hPpos (by omega) hcut hw.1
  · unfold gtest at hgt
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hgt
    rcases hgt with hnd | ⟨hgm, hho⟩
    · have hPA : P ∣ P * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
      have hPltN : P < P * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
        have := Nat.mul_le_mul_left P (show 2 ≤ 31 * 33 * 35 * 37 by norm_num)
        have k1 : P * 31 * 33 * 35 * 37 ≤ P * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P lq1) lq2) lq3) lq4
        have k2 : P * (31 * 33 * 35 * 37) = P * 31 * 33 * 35 * 37 := by ring
        omega
      exact nd_contra hdef hPA hPltN hnd
    · exact hw.2 (gcd_tail 3 31 P _ _ ht hP154 h154 (by omega)
        (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hho hw.1 hdef)
  · have hNle : P * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 31 ((10 ^ 21 - 1) / P) P _ hbb ht (Nat.div_le_div_right hNle)
      hP154 h154 (by omega) (by decide) hw.1 hdef)

end Erdos470H1Step

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H3_R1.H1]
  intro xs ys hm _
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, hb1⟩, ⟨-, rfl, hb2⟩, ⟨-, rfl, hb3⟩, ⟨-, rfl, hb4⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hc1, -, hp1, -, hf1, hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := ht
  suffices H : ∀ N : ℕ, N = Erdos470H1Step.PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 →
      N < 10 ^ 21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact H _ (by simp only [Erdos470H1Step.PF, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hlt hw hdef
  exact Erdos470H1Step.mainC hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 hlt hw hdef
