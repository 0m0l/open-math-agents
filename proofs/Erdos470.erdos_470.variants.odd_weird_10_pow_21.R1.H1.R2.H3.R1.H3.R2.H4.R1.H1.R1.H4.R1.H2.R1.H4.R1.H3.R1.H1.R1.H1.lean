import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-!
# Erdős 470 with a prescribed power of three and a positive power of five

Lift the interval of subset sums through the remaining 6 prime powers.
Use the product cutoff to bound the exponent of five and divisors of
295245 to witness the small sums. Use the complementary subset for
the excess of the sum of all divisors over twice the number. For a single factor of five,
first bound the next prime using the divisor-sum ratio, then start the
interval there. In this case the excess is a multiple of six.

-- Credit: @seionwon
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Divisor intervals, complement and tail-test lemmas adapted from s199
-- (building on s185, s188 and bdolan02's PRs 235310 and 235023).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-- The s210 prime-ratio bound is adapted to the 295245 base.

namespace OddWeirdNv1900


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

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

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


private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 80) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 80 ≤ t → t + 80 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 11, 22, 26, 34, 38, 67, 71, 79]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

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
  | 27 => [3, 9, 15]
  | 28 => [1, 3, 9, 15]
  | 29 => [5, 9, 15]
  | 30 => [1, 5, 9, 15]
  | 31 => [1, 3, 27]
  | 32 => [3, 5, 9, 15]
  | 33 => [1, 3, 5, 9, 15]
  | 35 => [3, 5, 27]
  | 36 => [1, 3, 5, 27]
  | 37 => [1, 9, 27]
  | 39 => [3, 9, 27]
  | 40 => [1, 3, 9, 27]
  | 41 => [5, 9, 27]
  | 42 => [1, 5, 9, 27]
  | 43 => [1, 15, 27]
  | 44 => [3, 5, 9, 27]
  | 45 => [1, 3, 5, 9, 27]
  | 46 => [1, 3, 15, 27]
  | 47 => [5, 15, 27]
  | 48 => [1, 5, 15, 27]
  | 49 => [1, 3, 45]
  | 50 => [3, 5, 15, 27]
  | 51 => [1, 3, 5, 15, 27]
  | 52 => [1, 9, 15, 27]
  | 53 => [3, 5, 45]
  | 54 => [3, 9, 15, 27]
  | 55 => [1, 3, 9, 15, 27]
  | 56 => [5, 9, 15, 27]
  | 57 => [1, 5, 9, 15, 27]
  | 58 => [1, 3, 9, 45]
  | 59 => [3, 5, 9, 15, 27]
  | 60 => [1, 3, 5, 9, 15, 27]
  | 61 => [1, 15, 45]
  | 62 => [3, 5, 9, 45]
  | 63 => [1, 3, 5, 9, 45]
  | 64 => [1, 3, 15, 45]
  | 65 => [5, 15, 45]
  | 66 => [1, 5, 15, 45]
  | 68 => [3, 5, 15, 45]
  | 69 => [1, 3, 5, 15, 45]
  | 70 => [1, 9, 15, 45]
  | 72 => [3, 9, 15, 45]
  | 73 => [1, 3, 9, 15, 45]
  | 74 => [5, 9, 15, 45]
  | 75 => [1, 5, 9, 15, 45]
  | 76 => [1, 3, 27, 45]
  | 77 => [3, 5, 9, 15, 45]
  | 78 => [1, 3, 5, 9, 15, 45]
  | _ => []

private def shf (_ : ℕ) : ℕ := 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 80 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 295245 % x = 0 ∧ x < 295245 := by decide

private lemma shift_ok : ∀ b, b < 80 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 295245 ∣ B) (hB : 295245 ≤ B) (hb : b < 80) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 295245 ≤ A) (hP0 : 295245 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 159 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 160 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 80 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 80) q
  have hml := Nat.mod_lt (t - 80) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 80 ≤ a ∧ a ≤ 3 * q + 79 ∧
      (b < 80 → bad b = false) ∧ q * b + 80 ≤ t := by
    by_cases hbad : (t - 80) / q < 80 ∧ bad ((t - 80) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 80) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 80) / q) ≤ q * ((t - 80) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 80) / q - shf ((t - 80) / q)) =
          q * ((t - 80) / q) - q * shf ((t - 80) / q) := Nat.mul_sub _ _ _
      exact ⟨80 + (t - 80) % q + q * shf ((t - 80) / q), (t - 80) / q - shf ((t - 80) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨80 + (t - 80) % q, (t - 80) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 80) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 80 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 80 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 295245 ≤ A) (hP0 : 295245 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 159 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 160 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1790/1000 -/

private lemma grow' {A q : ℕ} (hA : 295245 ≤ A) (hP0 : 295245 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 11 ≤ q)
    (h1 : 3 * q + 159 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 160 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1790 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 11 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 295245 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1790 * A) = 1790 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1790 * (A * q ^ e) = (1790 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 295245 ≤ A) (hP0 : 295245 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 11 ≤ q) (hs : 4 * q + 202 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 202 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 202 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

/- A prefix with odd product and divisor sum divisible by four retains
both properties after multiplication by an odd coprime prime power.
In that case the excess modulo four is two. -/
private def residueOK (g S A : ℕ) : Bool :=
  holesOK g || (decide (4 ∣ S) && decide (A % 2 = 1) &&
    holes.all (fun h => h % g != 0 || h % 4 != 2))

private lemma residue_mul {g A p e : ℕ} (hp : p.Prime) (hn : ¬ p ∣ A) (hl : 3 ≤ p)
    (h : residueOK g (∑ d ∈ A.divisors, d) A = true) :
    residueOK g (∑ d ∈ (A * p ^ e).divisors, d) (A * p ^ e) = true := by
  simp only [residueOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨⟨hd, ha⟩, hv⟩
  · exact Or.inl h
  · refine Or.inr ⟨⟨?_, ?_⟩, hv⟩
    · rw [sig_mul_pow hp hn]
      exact hd.mul_right _
    · exact Nat.odd_iff.mp ((Nat.odd_iff.mpr ha).mul ((hp.odd_of_ne_two (by omega)).pow))

private lemma residue_gap {g S A : ℕ} (h : residueOK g S A = true)
    (hl : 2 * A < S) (hg : g ∣ S - 2 * A) : bad (S - 2 * A) = false := by
  simp only [residueOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hd, ha⟩, hv⟩
  · exact holes_bad h hg
  · cases hb : bad (S - 2 * A)
    · rfl
    · have hm := List.contains_iff_mem.mp (show holes.contains (S - 2 * A) = true from hb)
      have he := List.all_eq_true.mp hv _ hm
      simp only [Bool.or_eq_true, bne_iff_ne] at he
      have hz := Nat.mod_eq_zero_of_dvd hg
      omega

private lemma finish {A r e g : ℕ} (hA : 295245 ≤ A) (hP0 : 295245 ∣ A) (hP : PP A)
    (hr0 : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 19 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 6 ≤ g)
    (hho : residueOK g (∑ d ∈ A.divisors, d) A = true)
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
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) :=
    Nat.le_of_dvd (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := Nat.mul_le_mul_left r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have k3 : r * 6 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have hP0N : 295245 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 295245 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 80 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 3 * r + 159 + A ≤ ∑ d ∈ A.divisors, d
    · obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
      obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
      exact pseudoperfect_of_complement hNpos K1 hU hUs
    · -- If the prime is too large for the interval to grow, the excess
      -- is already small enough to use the interval for A.
      obtain ⟨U, hU, hUs⟩ := hP _ hbig (by omega)
      refine pseudoperfect_of_complement hNpos K1 (T := U) ?_ hUs
      intro x hx
      obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hU hx)
      exact Nat.mem_properDivisors.mpr ⟨hx1.trans (dvd_mul_right _ _),
        lt_of_lt_of_le hx2 (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _))⟩
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (residue_gap (residue_mul hr hrA (by omega) hho) K1 gG)
    exact pseudoperfect_of_complement hNpos K1 hU hUs

/- ### Base boxes: subset sums of the proper divisors by intervals -/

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
  (decide (S < P + 160) ||
    containedB [(80, S - P - 80)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1790 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1790 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d _ hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero hm
  rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/- ### s199: small-gcd cases by a tree over the middle primes and a direct check on the last prime -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
-- Use the s223 product sieve with one word for the product of primes up to 47.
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

private def svL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def svP : ℕ := 614889782588491410

private lemma svP_eq : svP = svL.prod := by decide +kernel

private lemma svL_le : svL.all (fun a => decide (0 < a) && decide (a ≤ 47)) = true := by decide +kernel

private def sv (q : ℕ) : Bool :=
  (nlt 47 q && nne (Nat.gcd q svP) 1) ||
  (nle q 47 && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0))

private lemma sv_false {q : ℕ} (hq : q.Prime) : sv q = false := by
  have h1 : (nlt 47 q && nne (Nat.gcd q svP) 1) = false := by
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
  nle (2 * den) (num) || (nle (6) (Nat.gcd num (2 * den)) && residueOK (Nat.gcd num (2 * den)) num den)

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (3 * min cap ((2 * A - 1) / d) + 159 + A) (S) &&
    ((nle 80 (S % d) && nle d (lo * (S % d))) || (holes.all (fun h => nle (S) (h) || nne ((S - h) % d) 0 || nlt ((S - h) / d) (lo) ||
      nlt (cap) ((S - h) / d)) &&
    (neq (S % d) 0 || nlt (S / d + 1) (lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))))

private def leafOK (lo cap S A : ℕ) : Bool := leafD lo cap S A (2 * A - S)

private def eloop (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j q cap num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw * q ^ j) ||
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
  | n + 1, q, cap, num, den =>
      (!sv q && (nlt cap (q ^ (j + 1)) || nle (num * tN q j) (2 * den * tD q j))) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def jmp (lo num den : ℕ) : ℕ := max lo (2 * ((num / (2 * den - num) + 1) / 2) + 1)

/- With two primes left and cap below the cube of the next candidate,
both exponents must be one. In that case the excess at q,r has shape
S*(q+1) - r*(q*(2*A-S)-S). Its remainder test can be made before r
is known. The loop can even include composite candidates. -/
private def scanPairs (cap S d top : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | n + 1, q => nlt top q || nlt cap (q * q) ||
      (nlt 79 (S * (q + 1) % (q * d - S)) && scanPairs cap S d top n (q + 2))

private def checkPair (k start cap S A : ℕ) : Bool :=
  neq k 0 && nlt cap (start * start * start) && nle (3 * cap + 159 + A) S &&
    scanPairs cap S (2 * A - S) ((2 * A + S) / (2 * A - S)) 100000 start

private lemma scanPairs_ok {cap S d top q : ℕ} (hq : q % 2 = 1) (he : q ≤ top)
    (hs : q * q ≤ cap) :
    ∀ n p, p % 2 = 1 → p ≤ q → scanPairs cap S d top n p = true →
      79 < S * (q + 1) % (q * d - S) := by
  intro n
  induction n with
  | zero => intro p _ _ h; simp [scanPairs] at h
  | succ n ih =>
    intro p hp hle h
    simp only [scanPairs, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, decide_eq_true_eq] at h
    have := Nat.mul_le_mul hle hle
    rcases h with (h | h) | ⟨h₁, h₂⟩
    · omega
    · omega
    · rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · subst p; exact h₁
      · exact ih (p + 2) (by omega) (by omega) h₂

private lemma pair_top {q S A : ℕ} (hq : 2 ≤ q) (hS : S < 2 * A)
    (hr : 2 * A * tD q 1 < S * tN q 1) :
    q ≤ (2 * A + S) / (2 * A - S) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * A - S)).mpr
  by_contra hc
  have heq : q * (2 * A - S) + q * S = q * (2 * A) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hS.le]
  have ha : 2 * A + S + q * S ≤ q * (2 * A) := by omega
  have hb := Nat.mul_le_mul_right q ha
  have hback : (q - 1) * (q + 1) + 1 = q * q := by
    have : q - 1 + 1 = q := by omega
    nlinarith
  rw [tN, tN, tD, tD, show q + 2 - 1 = q + 1 by omega] at hr
  have hd := congrArg (fun x => 2 * A * x) hback
  nlinarith

private lemma pair_leaf {lo cap S A : ℕ}
    (hcap : cap < lo * lo) (hsize : 3 * cap + 159 + A ≤ S)
    (hrem : 79 < S % (2 * A - S)) : leafOK lo cap S A = true := by
  unfold leafOK leafD
  simp only [Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, neq_eq, nne_eq,
    decide_eq_true_eq, beq_iff_eq]
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · have := min_le_left cap ((2 * A - 1) / (2 * A - S))
    omega
  · rw [List.all_eq_true]
    intro h hh
    have hh59 : h ≤ 79 := by
      simp only [holes, List.mem_cons, List.not_mem_nil, or_false] at hh
      omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    refine Or.inl (Or.inl (Or.inr ?_))
    intro heq
    have hd : 2 * A - S ∣ S - h := Nat.dvd_of_mod_eq_zero heq
    have hhS : h ≤ S := by omega
    obtain ⟨m, hm⟩ := hd
    have hx : S = h + (2 * A - S) * m := by omega
    have hy := congrArg (fun z => z % (2 * A - S)) hx
    rw [Nat.add_mul_mod_self_left] at hy
    have := Nat.mod_le h (2 * A - S)
    omega
  · by_cases hb : S / (2 * A - S) + 1 < lo
    · exact Or.inl (Or.inr hb)
    · right
      have hx := Nat.mul_le_mul (le_of_not_gt hb) (le_of_not_gt hb)
      rw [floop]
      rw [Bool.or_eq_true]
      left
      rw [nlt_eq, decide_eq_true_eq, pow_two]
      omega

private lemma pair_result {q e M cap start S A : ℕ} (hq : 2 ≤ q) (hodd : q % 2 = 1)
    (hp : start % 2 = 1) (hl : start ≤ q) (hS : S < 2 * A)
    (he : 0 < e) (hm : q ≤ M) (hc : q ^ e * M ≤ cap)
    (hr : 2 * A * tD q 1 < S * tN q 1)
    (h : checkPair 0 start cap S A = true) :
    leafOK (q + 2) (cap / q ^ e) (S * sigmaPE q e) (A * q ^ e) = true := by
  simp only [checkPair, Bool.and_eq_true, nlt_eq, nle_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hx⟩, hy⟩, hz⟩ := h
  have hqq := Nat.mul_le_mul (Nat.le_self_pow he.ne' q) hm
  have hcube := lt_of_lt_of_le hx (Nat.mul_le_mul (Nat.mul_le_mul hl hl) hl)
  have he1 : e = 1 := by
    by_contra h
    have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 2 ≤ e)) hm
    rw [pow_two] at hh
    omega
  subst e
  rw [pow_one, sigmaPE_one]
  apply pair_leaf
  · rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q)]
    exact lt_of_lt_of_le hcube (Nat.mul_le_mul_right q (Nat.mul_le_mul (by omega) (by omega)))
  · have hdiv := Nat.div_le_self cap q
    have hle := Nat.mul_le_mul_right q hy
    have hmul : 3 * cap + 159 ≤ (3 * cap + 159) * q := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  · have rem := scanPairs_ok hodd (pair_top hq hS hr) (hqq.trans hc) _ _ hp hl hz
    have hid : q * (2 * A - S) - S = 2 * (A * q) - S * (q + 1) := by
      rw [Nat.mul_sub, Nat.sub_sub, mul_add S q 1, mul_one, mul_comm q S,
        mul_comm q (2 * A), mul_assoc]
    rwa [← hid]

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) (num) ||
      (checkPair k (jmp lo num den) cap num den || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den)


private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 295245 ≤ A → 295245 ∣ A → 19 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 6 ≤ g → residueOK g (∑ d ∈ A.divisors, d) A = true → 3 ≤ lo →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hl, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hl, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (Nat.le_mul_of_pos_right A hX))
      (Dvd.dvd.mul_right hP0 _) (by omega) c.1 c.2 hgm
      (residue_mul hq hqA (by omega) hho) (by omega) hab hdef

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


/- Write 2A - S = d. If f ≥ 2, deficiency at exponent one
and abundance at exponent f force r = S / d + 1. At exponent two
the excess is (r + 1) * (S % d) - d. -/
private lemma remainder_lift {lo A r S f d : ℕ} (hf : 2 ≤ f)
    (hl : lo ≤ r) (hr : 2 ≤ r) (hd : d + S = 2 * A)
    (he : S / d + 1 = r) (hu : 80 ≤ S % d) (hu' : d ≤ lo * (S % d)) :
    2 * (A * r^f) + 80 ≤ S * sigmaPE r f := by
  induction f, hf using Nat.le_induction with
  | base =>
    have hm : S + d = r*d + S%d := by
      rw [← he, Nat.add_mul, Nat.one_mul, Nat.mul_comm (S/d) d]
      have := Nat.mod_add_div S d
      omega
    have hh :
        S * (1 + r * (r+1)) + d + r*d = 2*(A*r^2) + (r+1)*(S%d) + r*d := by
      calc
        _ = (r+1)*(S+d) + r^2*S := by ring
        _ = (r+1)*(r*d+S%d) + r^2*S := by rw [hm]
        _ = r^2*(d+S) + (r+1)*(S%d) + r*d := by ring
        _ = _ := by rw [hd]; ring
    have hu'' := Nat.mul_le_mul_right (S%d) hl
    rw [Nat.add_mul r 1, Nat.one_mul] at hh
    rw [sigmaPE_succ_eq, sigmaPE_one]
    omega
  | succ t _ ih =>
    have h := Nat.mul_le_mul_left r ih
    rw [sigmaPE_succ_eq, pow_succ]
    calc
      _ ≤ r * (2 * (A * r^t) + 80) := by
        rw [Nat.mul_add]
        have heq : 2 * (A * (r^t * r)) = r * (2 * (A * r^t)) := by ring
        omega
      _ ≤ r * (S * sigmaPE r t) := h
      _ ≤ S * (1 + r * sigmaPE r t) := by
        rw [Nat.mul_add S, Nat.mul_left_comm r S]
        omega

private lemma bad_above {u : ℕ} (hu : 80 ≤ u) : bad u = false := by
  have ht : holes.all (fun z => decide (z < 80)) = true := by decide +kernel
  cases hf : bad u
  · rfl
  have hm : u ∈ holes := List.contains_iff_mem.mp hf
  have hz : u < 80 := of_decide_eq_true (List.all_eq_true.mp ht u hm)
  omega

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 159 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
  unfold leafD at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, neq_eq, nne_eq, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨hD, hCases⟩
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
    rcases hCases with ⟨hu, -⟩ | ⟨hE, -⟩
    · have hur : r ≤ S / d := (Nat.le_div_iff_mul_le hd0).mpr (by omega)
      have hum := Nat.mul_le_mul_left d hur
      have hsum := Nat.mod_add_div S d
      rw [Nat.mul_comm d r] at hum
      exact bad_above (by omega)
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
    rcases hCases with ⟨hu, hu'⟩ | ⟨-, (hF | hF) | hF⟩
    · have hh := remainder_lift hf2 hlo hr2 (show d + S = 2 * A by omega) hreq hu hu'
      exact bad_above (by omega)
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 295245 ≤ A) (hP0 : 295245 ∣ A) (hP : PP A)
    (hr0 : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 11 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 295245 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 295245 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 80 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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

/- Apply the ratio bound directly to the remaining factors, before proving
the subset sum interval for any enlarged product. -/
private def rawTail : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ rawTail k (q + 2) (A * q ^ e) N

private lemma raw_sig : ∀ (k lo A N : ℕ), rawTail k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf⟩ := h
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
    have ih := raw_sig k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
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

private lemma raw_cut {k lo A N : ℕ} (ht : rawTail k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := raw_sig k lo A N ht hA lo hlo le_rfl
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
    tailC k lo A N → N / A ≤ cap → 295245 ≤ A → 295245 ∣ A → 11 ≤ lo → 19 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [Nat.mul_div_cancel_left _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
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
    have hAq : 295245 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hgm hho (by omega) hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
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
        qloop (gBB k) (k + 1) n q' cap (∑ d ∈ A.divisors, d) A = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro q' _ _ _ h; simp [qloop] at h
      | succ n ihn =>
        intro q' hq'o hlq' hq'q h
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, decide_eq_true_eq] at h
        rcases h with ⟨-, h | hc⟩ | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := Nat.pow_le_pow_left hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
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
    have hAlt : A < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right A hpos) hltN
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
      have hl1 : A * q < N := lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.le_self_pow he.ne' q)) hltN
      exact nd_contra hdef hd1 hl1 (by rw [hσ1]; exact hq1)
    · rcases h with hpair | hqLoop
      · have hk : k = 0 := by
          unfold checkPair at hpair
          simp only [Bool.and_eq_true, neq_eq, beq_iff_eq] at hpair
          exact hpair.1.1.1
        subst k
        have hratio : 2 * A * tD q 1 < (∑ d ∈ A.divisors, d) * tN q 1 := by
          by_contra! hc
          exact ab_cut (k := 1) (lo := q) ⟨q, e, hq, le_rfl, hqA, he, ht'⟩ hApos hq.two_le hc hab
        apply final_e
        right
        rw [gBB]
        exact pair_result hq.two_le hqodd hj2 (by omega) (by omega) he
          (by simpa using hqk) hcap hratio hpair
      · exact keyQ 100000 _ hj2 hj1 (by omega) hqLoop


private def PF (b1 : ℕ) : ℕ := 3 ^ 10 * 5 ^ b1
private def SF (b1 : ℕ) : ℕ := sigmaPE 3 10 * sigmaPE 5 b1

private lemma sigPF (b1 : ℕ) : ∑ d ∈ (PF b1).divisors, d = SF b1 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 10) (q := 5) (by decide) (by decide) b1,
    sum_divisors_prime_pow_eq_sigmaPE (p := 3) (by decide)]

private lemma ndvdPF {b1 q : ℕ} (hq : q.Prime) (h : 5 < q) : ¬ q ∣ PF b1 :=
  ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b1 : ℕ} (hb1 : 1 ≤ b1) : 295245 ≤ PF b1 :=
  Nat.mul_le_mul_left (3 ^ 10) (Nat.le_self_pow (by omega : b1 ≠ 0) 5)

private lemma P0_dvd {b1 : ℕ} (hb1 : 1 ≤ b1) : 295245 ∣ PF b1 :=
  mul_dvd_mul_left (3 ^ 10) (dvd_pow_self _ (by omega))

private def baseB (b1 : ℕ) : Bool := baseOK (PF b1) (SF b1) [(3, 10), (5, b1)]

/- Increasing an exponent in the three-prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 80 ≤ t → t + 80 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 160 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 80 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 160 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
  induction T using Finset.induction_on with
  | empty => simpa using hd
  | @insert x T hx ih =>
    rw [Finset.insert_union]
    have he := ih (fun y hy => hw y (Finset.mem_insert_of_mem hy))
    by_cases h : x ∈ T ∪ S
    · rwa [Finset.insert_eq_of_mem h]
    exact dense_insert he h ((hw x (Finset.mem_insert_self _ _)).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_union_right)))

private def ladder (b p : ℕ) : ℕ → List ℕ → Bool
  | w, [] => decide (b * p ≤ 2 * w)
  | w, x :: xs =>
      decide (x ≤ w ∧ x ∣ b * p ∧ x < b * p ∧ (x = b ∨ ¬ x ∣ b) ∧ x ∉ xs) &&
        ladder b p (w + x) xs

set_option maxHeartbeats 900000 in
private lemma ladder_ok {b p c : ℕ} (hc : 0 < c) (l : List ℕ) :
    ∀ (w : ℕ) (S : Finset ℕ), ladder b p w l = true →
    S ⊆ (b * p * c).properDivisors → DenseSums S →
    160 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 160 + x ≤ ∑ d ∈ S, d := by
      intro x hx
      obtain ⟨⟨y, hy⟩, hlt⟩ := Nat.mem_properDivisors.mp hx
      have h3 : 2 ≤ y := by
        by_contra! h4
        have := Nat.mul_le_mul_left x (show y ≤ 1 by omega)
        omega
      have := Nat.mul_le_mul_left x h3
      omega
    simpa only [Finset.union_eq_left.mpr hs] using dense_finish hd h2
  | cons x xs ih =>
    intro w S h hs hd hw hnew
    simp only [ladder, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hsmall, hdiv, hlt, hnot, hxs⟩, ht⟩ := h
    have hxc := hnew x (by simp) hnot
    have hm : x * c ∈ (b * p * c).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hdiv c, Nat.mul_lt_mul_of_pos_right hlt hc⟩
    refine ih (w + x) (insert (x*c) S) ht (Finset.insert_subset_iff.mpr ⟨hm, hs⟩)
      (dense_insert hd hxc (by have := Nat.mul_le_mul_right c hsmall; omega)) ?_ ?_
    · rw [Finset.sum_insert hxc, Nat.add_mul]
      omega
    · intro y hy hyny hm'
      rcases Finset.mem_insert.mp hm' with heq | hm'
      · exact hxs ((Nat.mul_right_cancel hc heq) ▸ hy)
      · exact hnew y (by simp [hy]) hyny hm'

private def GoodBase (A : ℕ) : Prop :=
  PP A ∧ 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma ratio_mono {A p : ℕ} (ha : 0 < A) (hp : 0 < p)
    (hr : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d) :
    1790 * (A * p) ≤ 1000 * ∑ d ∈ (A * p).divisors, d := by
  have sub : A.divisors.image (fun x => x * p) ⊆ (A * p).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 p, (Nat.mul_pos ha hp).ne'⟩
  have le := Finset.sum_le_sum_of_subset (f := id) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)] at le
  simp only [id_eq, ← Finset.sum_mul] at le
  calc
    _ = 1790 * A * p := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * p := Nat.mul_le_mul_right _ hr
    _ = 1000 * ((∑ d ∈ A.divisors, d) * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

set_option maxHeartbeats 1000000 in
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 98415 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (75 * b / 100) l = true)
    (h : GoodBase A) : GoodBase (A * p) := by
  refine ⟨?_, ratio_mono (by omega) hp h.2⟩
  obtain ⟨c, rfl⟩ := hb
  have hcp : 0 < c := Nat.pos_of_mul_pos_left (show 0 < b*c by omega)
  have ha' : b*c ≤ b*c*p := Nat.le_mul_of_pos_right _ hp
  have eq : b*c*p = b*p*c := by ring
  rw [eq]
  have split := sum_div_split (show 0 < b*c by omega)
  have hdeep : DenseSums (b*p*c).properDivisors := by
    refine ladder_ok hcp l _ (b*c).properDivisors hc ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hy
      rw [← eq]
      exact Nat.mem_properDivisors.mpr ⟨hd.mul_right _, by omega⟩
    · intro t ht ht'
      exact h.1 t ht (by omega)
    · have step := Nat.mul_le_mul_right c (Nat.div_mul_le_self (75*b) 100)
      rw [Nat.mul_right_comm (75*b/100) 100 c, Nat.mul_assoc 75 b c] at step
      have hr := h.2
      omega
    · intro x _ hx hmem
      obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hmem
      rcases hx with rfl | hnd
      · omega
      · exact hnd (Nat.dvd_of_mul_dvd_mul_right hcp hd)
  have split' := sum_div_split (show 0 < b*p*c by omega)
  intro t ht ht'
  exact hdeep t ht (by omega)

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 98415 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (75 * b / 100) l = true)
    (h : GoodBase A) (e : ℕ) : GoodBase (A * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact base_scale hp (ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
      (hb.mul_right _) l hc ih


private def stepsP (p : ℕ) := [p, 3*p, 5*p, 9*p, 15*p, 27*p, 45*p]

private def FirstTable (p : ℕ) :=
  sv p || (baseOK (PF 1*p) (SF 1*(p+1)) [(3,10),(5,1),(p,1)] &&
    ladder 135 p (75*135/100) (stepsP p))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private lemma initial : (List.range' 11 42).all FirstTable = true := by decide +kernel

private lemma firstP {p i : ℕ} (hp : p.Prime) (lo : 11 ≤ p) (hi : p < 53) (i₀ : 0 < i) :
    GoodBase (PF 1 * p^i) := by
  have t := List.all_eq_true.mp initial p (List.mem_range'_1.mpr ⟨lo,hi⟩)
  rw [FirstTable, sv_false hp, Bool.false_or, Bool.and_eq_true] at t
  have eq : (∑ d ∈ (PF 1*p).divisors, d) = SF 1 * (p+1) := by
    have h := sig_mul_pow hp (ndvdPF (b1 := 1) hp (by omega)) 1
    rw [sigPF, sigmaPE_one, pow_one] at h
    exact h
  have h : GoodBase (PF 1*p) := pp_of_baseOK eq t.1
  have dv : 135 ∣ PF 1 * p := (show 135 ∣ PF 1 by decide).mul_right p
  have base : 98415 ≤ PF 1 := by decide
  have lb : 98415 ≤ PF 1*p := base.trans (Nat.le_mul_of_pos_right _ hp.pos)
  have growP := scale_power hp.pos lb dv (stepsP p) t.2 h (i-1)
  rw [show PF 1*p^i = PF 1*p*p^(i-1) by
    rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel i₀]]
  exact growP



private def check1 (b1 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 * (11 * 13 * 15 * 17 * 19 * 21)) ||
    (baseB b1 && (gtest (SF b1) (PF b1) ||
      gBB 5 11 ((10 ^ 21 - 1) / (PF b1)) (SF b1) (PF b1)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2 : check1 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3 : check1 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4 : check1 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5 : check1 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6 : check1 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7 : check1 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8 : check1 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9 : check1 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10 : check1 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11 : check1 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12 : check1 12 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 : ℕ}
    (h1 : 2 ≤ b1)
    (small : PF b1 * (11 * 13 * 15 * 17 * 19 * 21) < 10 ^ 21) :
    baseB b1 = true ∧
    (gtest (SF b1) (PF b1) = true ∨
    gBB 5 11 ((10 ^ 21 - 1) / (PF b1)) (SF b1) (PF b1) = true) := by
  have u1 : b1 ≤ 12 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 13 * (11 * 13 * 15 * 17 * 19 * 21) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have a1 : check1 b1 = true := by
    interval_cases b1
    · exact row_2
    · exact row_3
    · exact row_4
    · exact row_5
    · exact row_6
    · exact row_7
    · exact row_8
    · exact row_9
    · exact row_10
    · exact row_11
    · exact row_12
  simp only [check1, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a1
  exact a1

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 : ℕ}
    (h1 : 2 ≤ b1)
    (hp1 : p1.Prime) (lp1 : 11 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5) (he5 : 0 < e5)
    (hp6 : p6.Prime) (lp6 : p5 + 2 ≤ p6) (he6 : 0 < e6)
    (hlt : PF b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hw : (PF b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Weird)
    (hd : ∀ d ∈ (PF b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).properDivisors, d.Deficient) : False := by
  let A := PF b1
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have sp5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow he5.ne' _
  have sp6 : p6 ≤ p6 ^ e6 := Nat.le_self_pow he6.ne' _
  have small : PF b1 * (11 * 13 * 15 * 17 * 19 * 21) < 10 ^ 21 := by
    change A * (11 * 13 * 15 * 17 * 19 * 21) < 10 ^ 21
    rw [show A * (11 * 13 * 15 * 17 * 19 * 21) = A * 11 * 13 * 15 * 17 * 19 * 21 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 small
  have base := pp_of_baseOK (fs := [(3, 10), (5, b1)]) (sigPF b1) hbase
  have startLE := P0_le (show 1 ≤ b1 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega)
  have le0 : 295245 ≤ A := startLE
  have da0 : 295245 ∣ A := startDiv
  have ha : 295245 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cap1 : A * p1 ^ 6 < 10 ^ 21 := by
    rw [show A * p1 ^ 6 = A * p1 * p1 * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval1 := grow (show 295245 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega)
    (size_ok (QB := 388) cap1 le0 (by norm_num) (by norm_num)) e1
  have le1 : 295245 * 11 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 295245 ∣ A * p1 ^ e1 := da0.mul_right _
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cap2 : A * p1 ^ e1 * p2 ^ 5 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 5 = A * p1 ^ e1 * p2 * p2 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 295245 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 791) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 3247695 * 13 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 295245 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 4 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 295245 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 2207) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 42220035 * 15 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 295245 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have cap4 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 3 = A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 * p4 * p4 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval4 := grow (show 295245 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
    interval3.1 interval3.2 hp4 cp4 (by omega)
    (size_ok (QB := 11645) cap4 le3 (by norm_num) (by norm_num)) e4
  have le4 : 633300525 * 17 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    Nat.mul_le_mul le3 (by omega)
  have da4 : 295245 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := da3.mul_right _
  have cp5 : ¬ p5 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
  have cap5 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 * p5 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval5 := grow (show 295245 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 by omega) da4
    interval4.1 interval4.2 hp5 cp5 (by omega)
    (size_ok (QB := 304769) cap5 le4 (by norm_num) (by norm_num)) e5
  have le5 : 10766108925 * 19 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
    Nat.mul_le_mul le4 (by omega)
  have da5 : 295245 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := da4.mul_right _
  have cp6 : ¬ p6 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
    (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega)))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) (((((((dvd_refl A).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 = A * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p3 ^ e3))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p4 ^ e4))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p5 ^ e5))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p6 ^ e6))
      exact pos
    · have carried1 := carry (e := e1) hp1 cp1 (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
      have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
      have carried4 := carry (e := e4) hp4 cp4 carried3.1 carried3.2
      have carried5 := carry (e := e5) hp5 cp5 carried4.1 carried4.2
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
      have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
      have valid4 := residue_mul (e := e4) hp4 cp4 (by omega) valid3
      have valid5 := residue_mul (e := e5) hp5 cp5 (by omega) valid4
      exact hw.2 (finish (show 295245 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 by omega) da5
        interval5.1 interval5.2 hp6 cp6 (by omega) he6
        carried5.1 carried5.2 hg valid5 hw.1 hd)
  · have tail : tailC 5 11 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, hp4, lp4, cp4, he4,
        p5, e5, hp5, lp5, cp5, he5,
        p6, e6, rfl, hp6, lp6, cp6, he6, interval5.1, interval5.2⟩
    exact hw.2 (gBB_sound 5 11 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)

set_option maxHeartbeats 4200000 in
private theorem single {p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 : ℕ}
    (hp1 : p1.Prime) (lp1 : 11 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5) (he5 : 0 < e5)
    (hp6 : p6.Prime) (lp6 : p5 + 2 ≤ p6) (he6 : 0 < e6)
    (hlt : PF 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hw : (PF 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Weird)
    (hd : ∀ d ∈ (PF 1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).properDivisors, d.Deficient) : False := by
  let A := PF 1
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have sp5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow he5.ne' _
  have sp6 : p6 ≤ p6 ^ e6 := Nat.le_self_pow he6.ne' _
  have le0 : 295245 ≤ A := by unfold A; decide
  have da0 : 295245 ∣ A := by unfold A; decide
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have cp5 : ¬ p5 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
  have cp6 : ¬ p6 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
    (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvdPF hp6 (by omega)) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega)))
  have limit1 : p1 < 53 := by
    by_contra! high
    have raw : rawTail 5 53 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
      simp only [rawTail]
      exact ⟨p1, e1, hp1, high, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, hp4, lp4, cp4, he4,
        p5, e5, hp5, lp5, cp5, he5,
        p6, e6, rfl, hp6, lp6, cp6, he6⟩
    apply raw_cut raw (by omega) (by decide) _ hw.1
    unfold A
    rw [sigPF]
    decide
  have interval1 := firstP hp1 (by omega) limit1 he1
  have le1 : 295245 * 11 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 295245 ∣ A * p1 ^ e1 := da0.mul_right _
  have cap2 : A * p1 ^ e1 * p2 ^ 5 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 5 = A * p1 ^ e1 * p2 * p2 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 295245 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 791) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 3247695 * 13 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 295245 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 4 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 295245 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 2207) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 42220035 * 15 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 295245 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cap4 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 3 = A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 * p4 * p4 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval4 := grow (show 295245 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
    interval3.1 interval3.2 hp4 cp4 (by omega)
    (size_ok (QB := 11645) cap4 le3 (by norm_num) (by norm_num)) e4
  have le4 : 633300525 * 17 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    Nat.mul_le_mul le3 (by omega)
  have da4 : 295245 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := da3.mul_right _
  have cap5 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 * p5 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval5 := grow (show 295245 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 by omega) da4
    interval4.1 interval4.2 hp5 cp5 (by omega)
    (size_ok (QB := 304769) cap5 le4 (by norm_num) (by norm_num)) e5
  have le5 : 10766108925 * 19 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
    Nat.mul_le_mul le4 (by omega)
  have da5 : 295245 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := da4.mul_right _
  have aa : 6 ∣ ∑ d ∈ A.divisors, d := by
    unfold A
    rw [sigPF]
    decide
  have bb : 6 ∣ 2*A := by unfold A; decide
  have carried1 := carry (e := e1) hp1 cp1 aa bb
  have holes : residueOK 6 (∑ d ∈ A.divisors, d) A = true := by
    rw [residueOK, show holesOK 6 = true by decide]
    rfl
  have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
  have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
  have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
  have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
  have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
  have carried4 := carry (e := e4) hp4 cp4 carried3.1 carried3.2
  have valid4 := residue_mul (e := e4) hp4 cp4 (by omega) valid3
  have carried5 := carry (e := e5) hp5 cp5 carried4.1 carried4.2
  have valid5 := residue_mul (e := e5) hp5 cp5 (by omega) valid4
  exact hw.2 (finish (show 295245 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 by omega) da5
    interval5.1 interval5.2 hp6 cp6 (by omega) he6
    carried5.1 carried5.2 (by decide) valid5 hw.1 hd)

set_option maxHeartbeats 4200000 in
private theorem both {b1 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 : ℕ}
    (h1 : 1 ≤ b1)
    (hp1 : p1.Prime) (lp1 : 11 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5) (he5 : 0 < e5)
    (hp6 : p6.Prime) (lp6 : p5 + 2 ≤ p6) (he6 : 0 < e6)
    (hlt : PF b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 < 10 ^ 21)
    (hw : (PF b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Weird)
    (hd : ∀ d ∈ (PF b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).properDivisors, d.Deficient) : False := by
  by_cases h : 2 ≤ b1
  · exact closeBranch h hp1 lp1 he1 hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hp6 lp6 he6 hlt hw hd
  · have hb : b1 = 1 := by omega
    subst b1
    exact single hp1 lp1 he1 hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hp6 lp6 he6 hlt hw hd

private lemma primeGap {a b : ℕ} {xs : List ℕ}
    (h : (a :: b :: xs).Pairwise (· < ·)) (oa : a % 2 = 1) (ob : b % 2 = 1) : a + 2 ≤ b := by
  have ha : a < b := (List.pairwise_cons.mp h).1 b (.head xs)
  omega

private lemma afterFive {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (h : p ∉ ({3, 5} : Finset ℕ)) (h7 : p ≠ 7) : 11 ≤ p := by
  simp at h
  by_contra! small
  interval_cases p <;> first | omega | norm_num at hp

set_option maxHeartbeats 4600000 in
private lemma primeList (n : ℕ) (hlt : n < 10 ^ 21) (ho : Odd n) (hab : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (d3 : 3 ∣ n) (hc : n.primeFactors.card = 8)
    (d5 : 5 ∣ n) (d7 : ¬ 7 ∣ n) (e3 : n.factorization 3 = 10) : n.Pseudoperfect := by
  by_contra hbad
  have hw : n.Weird := ⟨hab, hbad⟩
  have hodd := Nat.odd_iff.mp ho
  have hn : n ≠ 0 := by omega
  have hs : ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide, d3, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, d5, hn⟩
  let s := n.primeFactors \ {3, 5}
  let ps := s.sort (· ≤ ·)
  have len : ps.length = 6 := by
    rw [show ps = s.sort (· ≤ ·) by rfl, Finset.length_sort]
    dsimp only [s]
    rw [Finset.card_sdiff_of_subset hs, hc]
    decide
  have ord : ps.Pairwise (· < ·) := s.sortedLT_sort.pairwise
  have part : ∀ p ∈ ps, p.Prime ∧ 11 ≤ p ∧ p % 2 = 1 ∧ 0 < n.factorization p := by
    intro p hm
    have hh : p ∈ n.primeFactors \ {3, 5} := (Finset.mem_sort (· ≤ ·)).mp hm
    obtain ⟨hp, hx⟩ := Finset.mem_sdiff.mp hh
    obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
    have ne : p ≠ 2 := by rintro rfl; omega
    have ne7 : p ≠ 7 := by rintro rfl; exact d7 hdiv
    have hlow := afterFive hp ne hx ne7
    exact ⟨hp, hlow, hp.eq_two_or_odd.resolve_left ne, hp.factorization_pos_of_dvd hn hdiv⟩
  have fact : n = (ps.map (fun p => p ^ n.factorization p)).prod *
      (3 ^ 10 * 5 ^ n.factorization 5) := by
    have hprod := List.prod_toFinset (fun p => p ^ n.factorization p) (s.sort_nodup (· ≤ ·))
    rw [Finset.sort_toFinset] at hprod
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
      _ = (∏ p ∈ s, p ^ n.factorization p) * ∏ p ∈ ({3, 5} : Finset ℕ), p ^ n.factorization p :=
        (Finset.prod_sdiff hs).symm
      _ = _ := by
        rw [hprod]
        dsimp only [ps]
        simp [e3, mul_assoc]
  rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨z,zs⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
  have f5 := (show Nat.Prime 5 by decide).factorization_pos_of_dvd hn d5
  obtain ⟨hp1, lp1, o1, h1⟩ := part p1 (by simp)
  obtain ⟨hp2, lp2, o2, h2⟩ := part p2 (by simp)
  have ord2 := (List.pairwise_cons.mp ord).2
  obtain ⟨hp3, lp3, o3, h3⟩ := part p3 (by simp)
  have ord3 := (List.pairwise_cons.mp ord2).2
  obtain ⟨hp4, lp4, o4, h4⟩ := part p4 (by simp)
  have ord4 := (List.pairwise_cons.mp ord3).2
  obtain ⟨hp5, lp5, o5, h5⟩ := part p5 (by simp)
  have ord5 := (List.pairwise_cons.mp ord4).2
  obtain ⟨hp6, lp6, o6, h6⟩ := part p6 (by simp)
  have hn' : n = PF (n.factorization 5) * p1 ^ n.factorization p1 * p2 ^ n.factorization p2 * p3 ^ n.factorization p3 * p4 ^ n.factorization p4 * p5 ^ n.factorization p5 * p6 ^ n.factorization p6 := by
    simp only [List.map_cons, List.map_nil, List.prod_nil, List.prod_cons] at fact
    exact fact.trans (by unfold PF; ring)
  rw [hn'] at hlt hw hd
  exact both f5 hp1 lp1 h1
    hp2 (primeGap ord o1 o2) h2
    hp3 (primeGap ord2 o2 o3) h3
    hp4 (primeGap ord3 o3 o4) h4
    hp5 (primeGap ord4 o4 o5) h5
    hp6 (primeGap ord5 o5 o6) h6
    hlt hw hd

end OddWeirdNv1900

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1]
  intro _
  exact OddWeirdNv1900.primeList


