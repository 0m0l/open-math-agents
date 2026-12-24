import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1

import Mathlib

/-!
# Erdős 470 with the initial factors 3^7 and a power of 11

Bound the five remaining primes from below in order. Their individual
contributions to the abundancy ratio force the first one to be among
13, 17, 19. Build the subset sum proof for each of these cases.

-- Credit: @seionwon
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Divisor intervals, complement and tail-test lemmas adapted from s199
-- (building on s185, s188 and bdolan02's PRs 235310 and 235023).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-- The s210 prime-ratio bound is adapted to the 312741 base.

namespace OddWeirdRx2765

namespace At13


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

/- ### Subset sums grow along a coprime prime power (threshold 69) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 69 ≤ t → t + 69 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 7, 8, 18, 19, 29, 32, 35, 68]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | 20 => [9, 11]
  | 21 => [1, 9, 11]
  | 22 => [9, 13]
  | 23 => [3, 9, 11]
  | 24 => [1, 3, 9, 11]
  | 25 => [3, 9, 13]
  | 26 => [1, 3, 9, 13]
  | 27 => [3, 11, 13]
  | 28 => [1, 3, 11, 13]
  | 30 => [3, 27]
  | 31 => [1, 3, 27]
  | 33 => [9, 11, 13]
  | 34 => [1, 9, 11, 13]
  | 36 => [3, 9, 11, 13]
  | 37 => [1, 3, 9, 11, 13]
  | 38 => [11, 27]
  | 39 => [3, 9, 27]
  | 40 => [1, 3, 9, 27]
  | 41 => [3, 11, 27]
  | 42 => [1, 3, 11, 27]
  | 43 => [3, 13, 27]
  | 44 => [1, 3, 13, 27]
  | 45 => [3, 9, 33]
  | 46 => [1, 3, 9, 33]
  | 47 => [9, 11, 27]
  | 48 => [1, 9, 11, 27]
  | 49 => [9, 13, 27]
  | 50 => [3, 9, 11, 27]
  | 51 => [1, 3, 9, 11, 27]
  | 52 => [3, 9, 13, 27]
  | 53 => [1, 3, 9, 13, 27]
  | 54 => [3, 11, 13, 27]
  | 55 => [1, 3, 11, 13, 27]
  | 56 => [3, 9, 11, 33]
  | 57 => [1, 3, 9, 11, 33]
  | 58 => [3, 9, 13, 33]
  | 59 => [1, 3, 9, 13, 33]
  | 60 => [9, 11, 13, 27]
  | 61 => [1, 9, 11, 13, 27]
  | 62 => [3, 9, 11, 39]
  | 63 => [3, 9, 11, 13, 27]
  | 64 => [1, 3, 9, 11, 13, 27]
  | 65 => [1, 3, 9, 13, 39]
  | 66 => [9, 11, 13, 33]
  | 67 => [1, 9, 11, 13, 33]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 18 => 1
  | 19 => 2
  | 29 => 1
  | 32 => 1
  | 35 => 1
  | 68 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 69 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 312741 % x = 0 ∧ x < 312741 := by decide

private lemma shift_ok : ∀ b, b < 69 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 4 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 312741 ∣ B) (hB : 312741 ≤ B) (hb : b < 69) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 312741 ≤ A) (hP0 : 312741 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 5 * q + 137 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 138 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 69 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 69) q
  have hml := Nat.mod_lt (t - 69) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 69 ≤ a ∧ a ≤ 5 * q + 68 ∧
      (b < 69 → bad b = false) ∧ q * b + 69 ≤ t := by
    by_cases hbad : (t - 69) / q < 69 ∧ bad ((t - 69) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 69) / q) ≤ q * 4 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 69) / q) ≤ q * ((t - 69) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 69) / q - shf ((t - 69) / q)) =
          q * ((t - 69) / q) - q * shf ((t - 69) / q) := Nat.mul_sub _ _ _
      exact ⟨69 + (t - 69) % q + q * shf ((t - 69) / q), (t - 69) / q - shf ((t - 69) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨69 + (t - 69) % q, (t - 69) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 69) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 69 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 69 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 312741 ≤ A) (hP0 : 312741 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 5 * q + 137 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 138 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1761/1000 -/

-- The same lower estimate for the divisor sum already permits growth at 15.
private lemma grow' {A q : ℕ} (hA : 312741 ≤ A) (hP0 : 312741 ∣ A) (hP : PP A)
    (hr : 1761 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 15 ≤ q)
    (h1 : 5 * q + 137 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1761 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 138 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1761 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 15 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 312741 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1761 * A) = 1761 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1761 * (A * q ^ e) = (1761 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 312741 ≤ A) (hP0 : 312741 ∣ A) (hP : PP A)
    (hr : 1761 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 15 ≤ q) (hs : 8 * q + 181 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1761 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 8 * QB + 181 ≤ M + 8) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 8 * q + 181 ≤ A := by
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

private lemma finish {A r e g : ℕ} (hA : 312741 ≤ A) (hP0 : 312741 ∣ A) (hP : PP A)
    (hr0 : 1761 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 21 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 7 ≤ g)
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
  have k3 : r * 7 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have hP0N : 312741 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 312741 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 69 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 5 * r + 137 + A ≤ ∑ d ∈ A.divisors, d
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
  (decide (S < P + 138) ||
    containedB [(69, S - P - 69)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1761 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1761 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  nle (2 * den) (num) || (nle (7) (Nat.gcd num (2 * den)) && residueOK (Nat.gcd num (2 * den)) num den)

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (5 * min cap ((2 * A - 1) / d) + 137 + A) (S) &&
    holes.all (fun h => nle (S) (h) || nne ((S - h) % d) 0 || nlt ((S - h) / d) (lo) ||
      nlt (cap) ((S - h) / d)) &&
    (neq (S % d) 0 || nlt (S / d + 1) (lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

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

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) (num) || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den


private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1761 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 312741 ≤ A → 312741 ∣ A → 21 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 7 ≤ g → residueOK g (∑ d ∈ A.divisors, d) A = true → 3 ≤ lo →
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

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    5 * r + 137 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
  have hJ := Nat.mul_le_mul_left 5 hmin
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
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 312741 ≤ A) (hP0 : 312741 ∣ A) (hP : PP A)
    (hr0 : 1761 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 15 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 312741 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 312741 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 69 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 312741 ≤ A → 312741 ∣ A → 15 ≤ lo → 21 ≤ lo + 2 * k →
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
    have hAq : 312741 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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
    · exact keyQ 100000 _ hj2 hj1 (by omega) h

private def PF (b1 b2 : ℕ) : ℕ := 3 ^ 7 * 11 ^ b1 * 13 ^ b2

private def SF (b1 b2 : ℕ) : ℕ := sigmaPE 3 7 * sigmaPE 11 b1 * sigmaPE 13 b2

private lemma sigPF (b1 b2 : ℕ) : ∑ d ∈ (PF b1 b2).divisors, d = SF b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 7 * 11 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 7) (q := 11) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 q : ℕ} (hq : q.Prime) (h : 13 < q) : ¬ q ∣ PF b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 312741 ≤ PF b1 b2 := by
  unfold PF
  calc (312741 : ℕ) = 3 ^ 7 * 11 ^ 1 * 13 ^ 1 := by norm_num
    _ ≤ 3 ^ 7 * 11 ^ b1 * 13 ^ b2 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 312741 ∣ PF b1 b2 := by
  unfold PF
  rw [show (312741 : ℕ) = 3 ^ 7 * 11 ^ 1 * 13 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 11 hb1)) (pow_dvd_pow 13 hb2))


/- Increasing an exponent in the prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 69 ≤ t → t + 69 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 138 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 69 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 138 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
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
    138 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 138 + x ≤ ∑ d ∈ S, d := by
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
  PP A ∧ 1761 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma ratio_mono {A p : ℕ} (ha : 0 < A) (hp : 0 < p)
    (hr : 1761 * A ≤ 1000 * ∑ d ∈ A.divisors, d) :
    1761 * (A * p) ≤ 1000 * ∑ d ∈ (A * p).divisors, d := by
  have sub : A.divisors.image (fun x => x * p) ⊆ (A * p).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 p, (Nat.mul_pos ha hp).ne'⟩
  have le := Finset.sum_le_sum_of_subset (f := id) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)] at le
  simp only [id_eq, ← Finset.sum_mul] at le
  calc
    _ = 1761 * A * p := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * p := Nat.mul_le_mul_right _ hr
    _ = 1000 * ((∑ d ∈ A.divisors, d) * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

set_option maxHeartbeats 1000000 in
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 312741 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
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
    · have step := Nat.mul_le_mul_right c (Nat.div_mul_le_self (65*b) 100)
      rw [Nat.mul_right_comm (65*b/100) 100 c, Nat.mul_assoc 65 b c] at step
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

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 312741 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
    (h : GoodBase A) (e : ℕ) : GoodBase (A * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact base_scale hp (ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
      (hb.mul_right _) l hc ih


set_option maxHeartbeats 2400000 in
private lemma good_prefix {b1 b2 : ℕ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) :
    GoodBase (PF b1 b2) := by
  have v0 : GoodBase (PF 1 1) :=
    pp_of_baseOK (fs := [(3, 7), (11, 1), (13, 1)]) (sigPF 1 1) (by decide +kernel)
  have lo0 : 312741 ≤ PF 1 1 := by decide
  have v1 := scale_power (p := 11) (b := 117) (by decide) lo0
    (show 117 ∣ PF 1 1 by decide) [33, 99, 143, 117, 429] (by decide +kernel) v0 (b1 - 1)
  have lo1 := lo0.trans (Nat.le_mul_of_pos_right _ (show 0 < 11 ^ (b1 - 1) by positivity))
  have v2 := scale_power (p := 13) (b := 99) (by decide) lo1
    ((show 99 ∣ PF 1 1 by decide).mul_right _) [39, 99, 143, 117, 429] (by decide +kernel) v1 (b2 - 1)
  have eq : PF b1 b2 = PF 1 1 * 11 ^ (b1 - 1) * 13 ^ (b2 - 1) := by
    unfold PF
    rw [show (11 : ℕ) ^ b1 = 11 ^ 1 * 11 ^ (b1 - 1) by rw [← pow_add, Nat.add_sub_of_le h1],
        show (13 : ℕ) ^ b2 = 13 ^ 1 * 13 ^ (b2 - 1) by rw [← pow_add, Nat.add_sub_of_le h2]]
    ring
  exact eq.symm ▸ v2

private def baseB (b1 b2 : ℕ) : Bool :=
  decide (1 ≤ b1 ∧ 1 ≤ b2)



private def check2 (b1 b2 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 * (15 * 17 * 19 * 21)) ||
    (baseB b1 b2 && (gtest (SF b1 b2) (PF b1 b2) ||
      gBB 3 15 ((10 ^ 21 - 1) / (PF b1 b2)) (SF b1 b2) (PF b1 b2)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_1 : check2 1 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_2 : check2 1 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_3 : check2 1 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_4 : check2 1 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_5 : check2 1 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_6 : check2 1 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_7 : check2 1 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_8 : check2 1 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_9 : check2 1 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_10 : check2 1 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1 : check2 2 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_2 : check2 2 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_3 : check2 2 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_4 : check2 2 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_5 : check2 2 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_6 : check2 2 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_7 : check2 2 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_8 : check2 2 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_9 : check2 2 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_10 : check2 2 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_1 : check2 3 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_2 : check2 3 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_3 : check2 3 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_4 : check2 3 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_5 : check2 3 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_6 : check2 3 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_7 : check2 3 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_8 : check2 3 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_9 : check2 3 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_10 : check2 3 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_1 : check2 4 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_2 : check2 4 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_3 : check2 4 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_4 : check2 4 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_5 : check2 4 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_6 : check2 4 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_7 : check2 4 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_8 : check2 4 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_9 : check2 4 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_10 : check2 4 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_1 : check2 5 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_2 : check2 5 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_3 : check2 5 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_4 : check2 5 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_5 : check2 5 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_6 : check2 5 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_7 : check2 5 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_8 : check2 5 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_9 : check2 5 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_10 : check2 5 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_1 : check2 6 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_2 : check2 6 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_3 : check2 6 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_4 : check2 6 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_5 : check2 6 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_6 : check2 6 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_7 : check2 6 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_8 : check2 6 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_9 : check2 6 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_10 : check2 6 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_1 : check2 7 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_2 : check2 7 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_3 : check2 7 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_4 : check2 7 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_5 : check2 7 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_6 : check2 7 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_7 : check2 7 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_8 : check2 7 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_9 : check2 7 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_10 : check2 7 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_1 : check2 8 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_2 : check2 8 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_3 : check2 8 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_4 : check2 8 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_5 : check2 8 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_6 : check2 8 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_7 : check2 8 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_8 : check2 8 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_9 : check2 8 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_10 : check2 8 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_1 : check2 9 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_2 : check2 9 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_3 : check2 9 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_4 : check2 9 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_5 : check2 9 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_6 : check2 9 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_7 : check2 9 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_8 : check2 9 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_9 : check2 9 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_10 : check2 9 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_1 : check2 10 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_2 : check2 10 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_3 : check2 10 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_4 : check2 10 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_5 : check2 10 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_6 : check2 10 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_7 : check2 10 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_8 : check2 10 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_9 : check2 10 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_10 : check2 10 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_1 : check2 11 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_2 : check2 11 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_3 : check2 11 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_4 : check2 11 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_5 : check2 11 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_6 : check2 11 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_7 : check2 11 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_8 : check2 11 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_9 : check2 11 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_10 : check2 11 10 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 b2 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2)
    (small : PF b1 b2 * (15 * 17 * 19 * 21) < 10 ^ 21) :
    baseB b1 b2 = true ∧
    (gtest (SF b1 b2) (PF b1 b2) = true ∨
    gBB 3 15 ((10 ^ 21 - 1) / (PF b1 b2)) (SF b1 b2) (PF b1 b2) = true) := by
  have u1 : b1 ≤ 11 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 12 1 * (15 * 17 * 19 * 21) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u2 : b2 ≤ 10 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 11 * (15 * 17 * 19 * 21) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have a2 : check2 b1 b2 = true := by
    interval_cases b1 <;> interval_cases b2
    · exact row_1_1
    · exact row_1_2
    · exact row_1_3
    · exact row_1_4
    · exact row_1_5
    · exact row_1_6
    · exact row_1_7
    · exact row_1_8
    · exact row_1_9
    · exact row_1_10
    · exact row_2_1
    · exact row_2_2
    · exact row_2_3
    · exact row_2_4
    · exact row_2_5
    · exact row_2_6
    · exact row_2_7
    · exact row_2_8
    · exact row_2_9
    · exact row_2_10
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
    · exact row_3_6
    · exact row_3_7
    · exact row_3_8
    · exact row_3_9
    · exact row_3_10
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
    · exact row_4_8
    · exact row_4_9
    · exact row_4_10
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
    · exact row_5_8
    · exact row_5_9
    · exact row_5_10
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5
    · exact row_6_6
    · exact row_6_7
    · exact row_6_8
    · exact row_6_9
    · exact row_6_10
    · exact row_7_1
    · exact row_7_2
    · exact row_7_3
    · exact row_7_4
    · exact row_7_5
    · exact row_7_6
    · exact row_7_7
    · exact row_7_8
    · exact row_7_9
    · exact row_7_10
    · exact row_8_1
    · exact row_8_2
    · exact row_8_3
    · exact row_8_4
    · exact row_8_5
    · exact row_8_6
    · exact row_8_7
    · exact row_8_8
    · exact row_8_9
    · exact row_8_10
    · exact row_9_1
    · exact row_9_2
    · exact row_9_3
    · exact row_9_4
    · exact row_9_5
    · exact row_9_6
    · exact row_9_7
    · exact row_9_8
    · exact row_9_9
    · exact row_9_10
    · exact row_10_1
    · exact row_10_2
    · exact row_10_3
    · exact row_10_4
    · exact row_10_5
    · exact row_10_6
    · exact row_10_7
    · exact row_10_8
    · exact row_10_9
    · exact row_10_10
    · exact row_11_1
    · exact row_11_2
    · exact row_11_3
    · exact row_11_4
    · exact row_11_5
    · exact row_11_6
    · exact row_11_7
    · exact row_11_8
    · exact row_11_9
    · exact row_11_10
  simp only [check2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a2
  exact a2

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 b2 p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2)
    (hp1 : p1.Prime) (lp1 : 15 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hlt : PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hw : (PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird)
    (hd : ∀ d ∈ (PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient) : False := by
  let A := PF b1 b2
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have small : PF b1 b2 * (15 * 17 * 19 * 21) < 10 ^ 21 := by
    change A * (15 * 17 * 19 * 21) < 10 ^ 21
    rw [show A * (15 * 17 * 19 * 21) = A * 15 * 17 * 19 * 21 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 h2 small
  obtain ⟨s₁, s₂⟩ := of_decide_eq_true hbase
  have base := good_prefix s₁ s₂
  have startLE := P0_le (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega)
  have le0 : 312741 ≤ A := startLE
  have da0 : 312741 ∣ A := startDiv
  have ha : 312741 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 b2 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cap1 : A * p1 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ 4 = A * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval1 := grow (show 312741 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega)
    (size_ok (QB := 7520) cap1 le0 (by norm_num) (by norm_num)) e1
  have le1 : 312741 * 15 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 312741 ∣ A * p1 ^ e1 := da0.mul_right _
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cap2 : A * p1 ^ e1 * p2 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 3 = A * p1 ^ e1 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 312741 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 59737) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 4691115 * 17 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 312741 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 312741 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 3541095) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 79748955 * 19 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 312741 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) (((((dvd_refl A).mul_right _).mul_right _).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 = A * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p3 ^ e3))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p4 ^ e4))
      exact pos
    · have carried1 := carry (e := e1) hp1 cp1 (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
      have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
      have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
      exact hw.2 (finish (show 312741 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
        interval3.1 interval3.2 hp4 cp4 (by omega) he4
        carried3.1 carried3.2 hg valid3 hw.1 hd)
  · have tail : tailC 3 15 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, rfl, hp4, lp4, cp4, he4, interval3.1, interval3.2⟩
    exact hw.2 (gBB_sound 3 15 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)


private def ratioUpper (A x y : ℕ) : Prop :=
  (∑ d ∈ A.divisors, d) * y ≤ A * x

private lemma add_factor {A x y q l : ℕ} (h : ratioUpper A x y)
    (hq : q.Prime) (hn : ¬ q ∣ A) (hl : 2 ≤ l) (hle : l ≤ q) (e : ℕ) :
    ratioUpper (A * q^e) (x*l) (y*(l-1)) := by
  unfold ratioUpper at *
  rw [sig_mul_pow hq hn e]
  have k := Nat.mul_le_mul h (sig_ratio e hl hle)
  rw [mul_mul_mul_comm, mul_mul_mul_comm A] at k
  exact k


private lemma not_abundant {A x y : ℕ} (h : ratioUpper A x y)
    (hy : 0 < y) (hc : x ≤ 2*y) (hab : A.Abundant) : False := by
  rcases Nat.eq_zero_or_pos A with rfl | ha
  · simp [Nat.Abundant] at hab
  have hle : ∑ d ∈ A.divisors, d ≤ 2*A := by
    apply Nat.le_of_mul_le_mul_right _ hy
    exact le_trans h (by calc
      A*x ≤ A*(2*y) := Nat.mul_le_mul_left _ hc
      _ = 2*A*y := by ring)
  rw [sum_div_split ha] at hle
  unfold Nat.Abundant at hab
  omega

set_option maxHeartbeats 1200000 in
private lemma first_lt {b1 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (hp1 : p1.Prime) (lp1 : 13 ≤ p1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5)
    (hab : (3 ^ 7 * 11 ^ b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Abundant) : p1 < 23 := by
  by_contra! hi1
  have u0 : ratioUpper (3 ^ 7) 3280 2187 := by
    unfold ratioUpper
    rw [sum_divisors_prime_pow_eq_sigmaPE (show Nat.Prime 3 by norm_num)]
    decide
  have u1 := add_factor u0 (show Nat.Prime 11 by norm_num)
    (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (by decide) le_rfl b1
  have cp1 : ¬ p1 ∣ 3 ^ 7 * 11 ^ b1 := (ndvd_mul2 hp1 (ndvd_pow hp1 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp1 (show Nat.Prime 11 by norm_num) (by omega)))
  have u2 := add_factor u1 hp1 cp1 (by decide : 2 ≤ 23) hi1 e1
  have hi2 : 29 ≤ p2 := by
    by_contra! low
    have hx : 25 ≤ p2 := by omega
    interval_cases p2 <;> norm_num at hp2
  have cp2 : ¬ p2 ∣ 3 ^ 7 * 11 ^ b1 * p1 ^ e1 := (ndvd_mul2 hp2 (ndvd_mul2 hp2 (ndvd_pow hp2 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp2 (show Nat.Prime 11 by norm_num) (by omega))) (ndvd_pow hp2 hp1 (by omega)))
  have u3 := add_factor u2 hp2 cp2 (by decide : 2 ≤ 29) hi2 e2
  have hi3 : 31 ≤ p3 := by
    omega
  have cp3 : ¬ p3 ∣ 3 ^ 7 * 11 ^ b1 * p1 ^ e1 * p2 ^ e2 := (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvd_pow hp3 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp3 (show Nat.Prime 11 by norm_num) (by omega))) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have u4 := add_factor u3 hp3 cp3 (by decide : 2 ≤ 31) hi3 e3
  have hi4 : 37 ≤ p4 := by
    by_contra! low
    have hx : 33 ≤ p4 := by omega
    interval_cases p4 <;> norm_num at hp4
  have cp4 : ¬ p4 ∣ 3 ^ 7 * 11 ^ b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_pow hp4 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp4 (show Nat.Prime 11 by norm_num) (by omega))) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have u5 := add_factor u4 hp4 cp4 (by decide : 2 ≤ 37) hi4 e4
  have hi5 : 41 ≤ p5 := by
    by_contra! low
    have hx : 39 ≤ p5 := by omega
    interval_cases p5 <;> norm_num at hp5
  have cp5 : ¬ p5 ∣ 3 ^ 7 * 11 ^ b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_pow hp5 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp5 (show Nat.Prime 11 by norm_num) (by omega))) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
  have u6 := add_factor u5 hp5 cp5 (by decide : 2 ≤ 41) hi5 e5
  exact not_abundant u6 (by decide) (by decide) hab

end At13

namespace At17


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

/- ### Subset sums grow along a coprime prime power (threshold 77) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 77 ≤ t → t + 77 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 7, 8, 16, 19, 22, 25, 35, 49, 76]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 17 => [17]
  | 18 => [1, 17]
  | 20 => [9, 11]
  | 21 => [1, 9, 11]
  | 23 => [3, 9, 11]
  | 24 => [1, 3, 9, 11]
  | 26 => [9, 17]
  | 27 => [1, 9, 17]
  | 28 => [11, 17]
  | 29 => [3, 9, 17]
  | 30 => [1, 3, 9, 17]
  | 31 => [3, 11, 17]
  | 32 => [1, 3, 11, 17]
  | 33 => [33]
  | 34 => [1, 33]
  | 36 => [9, 27]
  | 37 => [9, 11, 17]
  | 38 => [1, 9, 11, 17]
  | 39 => [3, 9, 27]
  | 40 => [3, 9, 11, 17]
  | 41 => [1, 3, 9, 11, 17]
  | 42 => [1, 3, 11, 27]
  | 43 => [1, 9, 33]
  | 44 => [17, 27]
  | 45 => [1, 17, 27]
  | 46 => [1, 3, 9, 33]
  | 47 => [9, 11, 27]
  | 48 => [1, 9, 11, 27]
  | 50 => [3, 9, 11, 27]
  | 51 => [1, 3, 9, 11, 27]
  | 52 => [1, 51]
  | 53 => [9, 17, 27]
  | 54 => [1, 9, 17, 27]
  | 55 => [11, 17, 27]
  | 56 => [3, 9, 17, 27]
  | 57 => [1, 3, 9, 17, 27]
  | 58 => [3, 11, 17, 27]
  | 59 => [1, 3, 11, 17, 27]
  | 60 => [1, 9, 17, 33]
  | 61 => [11, 17, 33]
  | 62 => [3, 9, 17, 33]
  | 63 => [1, 3, 9, 17, 33]
  | 64 => [9, 11, 17, 27]
  | 65 => [1, 9, 11, 17, 27]
  | 66 => [1, 3, 11, 51]
  | 67 => [3, 9, 11, 17, 27]
  | 68 => [1, 3, 9, 11, 17, 27]
  | 69 => [9, 27, 33]
  | 70 => [9, 11, 17, 33]
  | 71 => [1, 9, 11, 17, 33]
  | 72 => [3, 9, 27, 33]
  | 73 => [3, 9, 11, 17, 33]
  | 74 => [1, 3, 9, 11, 17, 33]
  | 75 => [1, 3, 11, 27, 33]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 16 => 1
  | 19 => 1
  | 22 => 1
  | 25 => 1
  | 35 => 1
  | 49 => 1
  | 76 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 77 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 408969 % x = 0 ∧ x < 408969 := by decide

private lemma shift_ok : ∀ b, b < 77 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 4 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 408969 ∣ B) (hB : 408969 ≤ B) (hb : b < 77) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 408969 ≤ A) (hP0 : 408969 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 5 * q + 153 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 154 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 77 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 77) q
  have hml := Nat.mod_lt (t - 77) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 77 ≤ a ∧ a ≤ 5 * q + 76 ∧
      (b < 77 → bad b = false) ∧ q * b + 77 ≤ t := by
    by_cases hbad : (t - 77) / q < 77 ∧ bad ((t - 77) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 77) / q) ≤ q * 4 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 77) / q) ≤ q * ((t - 77) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 77) / q - shf ((t - 77) / q)) =
          q * ((t - 77) / q) - q * shf ((t - 77) / q) := Nat.mul_sub _ _ _
      exact ⟨77 + (t - 77) % q + q * shf ((t - 77) / q), (t - 77) / q - shf ((t - 77) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨77 + (t - 77) % q, (t - 77) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 77) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 77 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 77 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 408969 ≤ A) (hP0 : 408969 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 5 * q + 153 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 154 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1732/1000 -/

-- The same lower estimate for the divisor sum already permits growth at 19.
private lemma grow' {A q : ℕ} (hA : 408969 ≤ A) (hP0 : 408969 ∣ A) (hP : PP A)
    (hr : 1732 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q)
    (h1 : 5 * q + 153 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1732 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 154 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1732 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 19 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 408969 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1732 * A) = 1732 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1732 * (A * q ^ e) = (1732 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 408969 ≤ A) (hP0 : 408969 ∣ A) (hP : PP A)
    (hr : 1732 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 8 * q + 210 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1732 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 8 * QB + 210 ≤ M + 8) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 8 * q + 210 ≤ A := by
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

private lemma finish {A r e g : ℕ} (hA : 408969 ≤ A) (hP0 : 408969 ∣ A) (hP : PP A)
    (hr0 : 1732 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 25 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 7 ≤ g)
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
  have k3 : r * 7 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have hP0N : 408969 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 408969 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 77 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 5 * r + 153 + A ≤ ∑ d ∈ A.divisors, d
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
  (decide (S < P + 154) ||
    containedB [(77, S - P - 77)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1732 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1732 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  nle (2 * den) (num) || (nle (7) (Nat.gcd num (2 * den)) && residueOK (Nat.gcd num (2 * den)) num den)

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (5 * min cap ((2 * A - 1) / d) + 153 + A) (S) &&
    holes.all (fun h => nle (S) (h) || nne ((S - h) % d) 0 || nlt ((S - h) / d) (lo) ||
      nlt (cap) ((S - h) / d)) &&
    (neq (S % d) 0 || nlt (S / d + 1) (lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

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

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) (num) || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den


private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1732 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 408969 ≤ A → 408969 ∣ A → 25 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 7 ≤ g → residueOK g (∑ d ∈ A.divisors, d) A = true → 3 ≤ lo →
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

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    5 * r + 153 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
  have hJ := Nat.mul_le_mul_left 5 hmin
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
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 408969 ≤ A) (hP0 : 408969 ∣ A) (hP : PP A)
    (hr0 : 1732 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 19 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 408969 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 408969 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 77 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 408969 ≤ A → 408969 ∣ A → 19 ≤ lo → 25 ≤ lo + 2 * k →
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
    have hAq : 408969 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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
    · exact keyQ 100000 _ hj2 hj1 (by omega) h

private def PF (b1 b2 : ℕ) : ℕ := 3 ^ 7 * 11 ^ b1 * 17 ^ b2

private def SF (b1 b2 : ℕ) : ℕ := sigmaPE 3 7 * sigmaPE 11 b1 * sigmaPE 17 b2

private lemma sigPF (b1 b2 : ℕ) : ∑ d ∈ (PF b1 b2).divisors, d = SF b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 7 * 11 ^ b1) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 7) (q := 11) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 q : ℕ} (hq : q.Prime) (h : 17 < q) : ¬ q ∣ PF b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 408969 ≤ PF b1 b2 := by
  unfold PF
  calc (408969 : ℕ) = 3 ^ 7 * 11 ^ 1 * 17 ^ 1 := by norm_num
    _ ≤ 3 ^ 7 * 11 ^ b1 * 17 ^ b2 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 408969 ∣ PF b1 b2 := by
  unfold PF
  rw [show (408969 : ℕ) = 3 ^ 7 * 11 ^ 1 * 17 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 11 hb1)) (pow_dvd_pow 17 hb2))


/- Increasing an exponent in the prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 77 ≤ t → t + 77 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 154 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 77 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 154 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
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
    154 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 154 + x ≤ ∑ d ∈ S, d := by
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
  PP A ∧ 1732 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma ratio_mono {A p : ℕ} (ha : 0 < A) (hp : 0 < p)
    (hr : 1732 * A ≤ 1000 * ∑ d ∈ A.divisors, d) :
    1732 * (A * p) ≤ 1000 * ∑ d ∈ (A * p).divisors, d := by
  have sub : A.divisors.image (fun x => x * p) ⊆ (A * p).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 p, (Nat.mul_pos ha hp).ne'⟩
  have le := Finset.sum_le_sum_of_subset (f := id) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)] at le
  simp only [id_eq, ← Finset.sum_mul] at le
  calc
    _ = 1732 * A * p := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * p := Nat.mul_le_mul_right _ hr
    _ = 1000 * ((∑ d ∈ A.divisors, d) * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

set_option maxHeartbeats 1000000 in
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 408969 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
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
    · have step := Nat.mul_le_mul_right c (Nat.div_mul_le_self (65*b) 100)
      rw [Nat.mul_right_comm (65*b/100) 100 c, Nat.mul_assoc 65 b c] at step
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

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 408969 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
    (h : GoodBase A) (e : ℕ) : GoodBase (A * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact base_scale hp (ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
      (hb.mul_right _) l hc ih


set_option maxHeartbeats 2400000 in
private lemma good_prefix {b1 b2 : ℕ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) :
    GoodBase (PF b1 b2) := by
  have v0 : GoodBase (PF 1 1) :=
    pp_of_baseOK (fs := [(3, 7), (11, 1), (17, 1)]) (sigPF 1 1) (by decide +kernel)
  have lo0 : 408969 ≤ PF 1 1 := by decide
  have v1 := scale_power (p := 11) (b := 153) (by decide) lo0
    (show 153 ∣ PF 1 1 by decide) [99, 187, 153, 33, 561] (by decide +kernel) v0 (b1 - 1)
  have lo1 := lo0.trans (Nat.le_mul_of_pos_right _ (show 0 < 11 ^ (b1 - 1) by positivity))
  have v2 := scale_power (p := 17) (b := 297) (by decide) lo1
    ((show 297 ∣ PF 1 1 by decide).mul_right _) [187, 297, 561, 459, 1683] (by decide +kernel) v1 (b2 - 1)
  have eq : PF b1 b2 = PF 1 1 * 11 ^ (b1 - 1) * 17 ^ (b2 - 1) := by
    unfold PF
    rw [show (11 : ℕ) ^ b1 = 11 ^ 1 * 11 ^ (b1 - 1) by rw [← pow_add, Nat.add_sub_of_le h1],
        show (17 : ℕ) ^ b2 = 17 ^ 1 * 17 ^ (b2 - 1) by rw [← pow_add, Nat.add_sub_of_le h2]]
    ring
  exact eq.symm ▸ v2

private def baseB (b1 b2 : ℕ) : Bool :=
  decide (1 ≤ b1 ∧ 1 ≤ b2)



private def check2 (b1 b2 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 * (19 * 21 * 23 * 25)) ||
    (baseB b1 b2 && (gtest (SF b1 b2) (PF b1 b2) ||
      gBB 3 19 ((10 ^ 21 - 1) / (PF b1 b2)) (SF b1 b2) (PF b1 b2)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_1 : check2 1 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_2 : check2 1 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_3 : check2 1 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_4 : check2 1 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_5 : check2 1 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_6 : check2 1 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_7 : check2 1 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_8 : check2 1 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_9 : check2 1 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1 : check2 2 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_2 : check2 2 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_3 : check2 2 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_4 : check2 2 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_5 : check2 2 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_6 : check2 2 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_7 : check2 2 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_8 : check2 2 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_9 : check2 2 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_1 : check2 3 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_2 : check2 3 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_3 : check2 3 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_4 : check2 3 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_5 : check2 3 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_6 : check2 3 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_7 : check2 3 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_8 : check2 3 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_9 : check2 3 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_1 : check2 4 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_2 : check2 4 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_3 : check2 4 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_4 : check2 4 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_5 : check2 4 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_6 : check2 4 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_7 : check2 4 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_8 : check2 4 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_9 : check2 4 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_1 : check2 5 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_2 : check2 5 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_3 : check2 5 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_4 : check2 5 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_5 : check2 5 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_6 : check2 5 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_7 : check2 5 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_8 : check2 5 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_9 : check2 5 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_1 : check2 6 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_2 : check2 6 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_3 : check2 6 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_4 : check2 6 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_5 : check2 6 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_6 : check2 6 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_7 : check2 6 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_8 : check2 6 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_9 : check2 6 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_1 : check2 7 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_2 : check2 7 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_3 : check2 7 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_4 : check2 7 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_5 : check2 7 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_6 : check2 7 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_7 : check2 7 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_8 : check2 7 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_9 : check2 7 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_1 : check2 8 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_2 : check2 8 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_3 : check2 8 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_4 : check2 8 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_5 : check2 8 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_6 : check2 8 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_7 : check2 8 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_8 : check2 8 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_9 : check2 8 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_1 : check2 9 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_2 : check2 9 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_3 : check2 9 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_4 : check2 9 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_5 : check2 9 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_6 : check2 9 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_7 : check2 9 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_8 : check2 9 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_9 : check2 9 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_1 : check2 10 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_2 : check2 10 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_3 : check2 10 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_4 : check2 10 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_5 : check2 10 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_6 : check2 10 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_7 : check2 10 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_8 : check2 10 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_9 : check2 10 9 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 b2 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2)
    (small : PF b1 b2 * (19 * 21 * 23 * 25) < 10 ^ 21) :
    baseB b1 b2 = true ∧
    (gtest (SF b1 b2) (PF b1 b2) = true ∨
    gBB 3 19 ((10 ^ 21 - 1) / (PF b1 b2)) (SF b1 b2) (PF b1 b2) = true) := by
  have u1 : b1 ≤ 10 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 11 1 * (19 * 21 * 23 * 25) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u2 : b2 ≤ 9 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 10 * (19 * 21 * 23 * 25) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have a2 : check2 b1 b2 = true := by
    interval_cases b1 <;> interval_cases b2
    · exact row_1_1
    · exact row_1_2
    · exact row_1_3
    · exact row_1_4
    · exact row_1_5
    · exact row_1_6
    · exact row_1_7
    · exact row_1_8
    · exact row_1_9
    · exact row_2_1
    · exact row_2_2
    · exact row_2_3
    · exact row_2_4
    · exact row_2_5
    · exact row_2_6
    · exact row_2_7
    · exact row_2_8
    · exact row_2_9
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
    · exact row_3_6
    · exact row_3_7
    · exact row_3_8
    · exact row_3_9
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
    · exact row_4_8
    · exact row_4_9
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
    · exact row_5_8
    · exact row_5_9
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5
    · exact row_6_6
    · exact row_6_7
    · exact row_6_8
    · exact row_6_9
    · exact row_7_1
    · exact row_7_2
    · exact row_7_3
    · exact row_7_4
    · exact row_7_5
    · exact row_7_6
    · exact row_7_7
    · exact row_7_8
    · exact row_7_9
    · exact row_8_1
    · exact row_8_2
    · exact row_8_3
    · exact row_8_4
    · exact row_8_5
    · exact row_8_6
    · exact row_8_7
    · exact row_8_8
    · exact row_8_9
    · exact row_9_1
    · exact row_9_2
    · exact row_9_3
    · exact row_9_4
    · exact row_9_5
    · exact row_9_6
    · exact row_9_7
    · exact row_9_8
    · exact row_9_9
    · exact row_10_1
    · exact row_10_2
    · exact row_10_3
    · exact row_10_4
    · exact row_10_5
    · exact row_10_6
    · exact row_10_7
    · exact row_10_8
    · exact row_10_9
  simp only [check2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a2
  exact a2

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 b2 p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2)
    (hp1 : p1.Prime) (lp1 : 19 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hlt : PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hw : (PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird)
    (hd : ∀ d ∈ (PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient) : False := by
  let A := PF b1 b2
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have small : PF b1 b2 * (19 * 21 * 23 * 25) < 10 ^ 21 := by
    change A * (19 * 21 * 23 * 25) < 10 ^ 21
    rw [show A * (19 * 21 * 23 * 25) = A * 19 * 21 * 23 * 25 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 h2 small
  obtain ⟨s₁, s₂⟩ := of_decide_eq_true hbase
  have base := good_prefix s₁ s₂
  have startLE := P0_le (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega)
  have le0 : 408969 ≤ A := startLE
  have da0 : 408969 ∣ A := startDiv
  have ha : 408969 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 b2 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cap1 : A * p1 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ 4 = A * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval1 := grow (show 408969 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega)
    (size_ok (QB := 7032) cap1 le0 (by norm_num) (by norm_num)) e1
  have le1 : 408969 * 19 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 408969 ∣ A * p1 ^ e1 := da0.mul_right _
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cap2 : A * p1 ^ e1 * p2 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 3 = A * p1 ^ e1 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 408969 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 50488) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 7770411 * 21 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 408969 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 408969 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 2475531) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 163178631 * 23 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 408969 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) (((((dvd_refl A).mul_right _).mul_right _).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 = A * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p3 ^ e3))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p4 ^ e4))
      exact pos
    · have carried1 := carry (e := e1) hp1 cp1 (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
      have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
      have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
      exact hw.2 (finish (show 408969 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
        interval3.1 interval3.2 hp4 cp4 (by omega) he4
        carried3.1 carried3.2 hg valid3 hw.1 hd)
  · have tail : tailC 3 19 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, rfl, hp4, lp4, cp4, he4, interval3.1, interval3.2⟩
    exact hw.2 (gBB_sound 3 19 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)


end At17

namespace At19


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

/- ### Subset sums grow along a coprime prime power (threshold 36) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 36 ≤ t → t + 36 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 7, 8, 16, 17, 18, 25, 26, 35]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 19 => [19]
  | 20 => [9, 11]
  | 21 => [1, 9, 11]
  | 22 => [3, 19]
  | 23 => [3, 9, 11]
  | 24 => [1, 3, 9, 11]
  | 27 => [27]
  | 28 => [9, 19]
  | 29 => [1, 9, 19]
  | 30 => [11, 19]
  | 31 => [3, 9, 19]
  | 32 => [1, 3, 9, 19]
  | 33 => [3, 11, 19]
  | 34 => [1, 3, 11, 19]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 16 => 1
  | 17 => 2
  | 18 => 3
  | 25 => 1
  | 26 => 2
  | 35 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 36 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 457083 % x = 0 ∧ x < 457083 := by decide

private lemma shift_ok : ∀ b, b < 36 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 4 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 457083 ∣ B) (hB : 457083 ≤ B) (hb : b < 36) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 457083 ≤ A) (hP0 : 457083 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 5 * q + 71 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 72 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 36 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 36) q
  have hml := Nat.mod_lt (t - 36) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 36 ≤ a ∧ a ≤ 5 * q + 35 ∧
      (b < 36 → bad b = false) ∧ q * b + 36 ≤ t := by
    by_cases hbad : (t - 36) / q < 36 ∧ bad ((t - 36) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 36) / q) ≤ q * 4 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 36) / q) ≤ q * ((t - 36) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 36) / q - shf ((t - 36) / q)) =
          q * ((t - 36) / q) - q * shf ((t - 36) / q) := Nat.mul_sub _ _ _
      exact ⟨36 + (t - 36) % q + q * shf ((t - 36) / q), (t - 36) / q - shf ((t - 36) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨36 + (t - 36) % q, (t - 36) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 36) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 36 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 36 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 457083 ≤ A) (hP0 : 457083 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 5 * q + 71 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 72 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1722/1000 -/

-- The same lower estimate for the divisor sum already permits growth at 21.
private lemma grow' {A q : ℕ} (hA : 457083 ≤ A) (hP0 : 457083 ∣ A) (hP : PP A)
    (hr : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q)
    (h1 : 5 * q + 71 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1722 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 72 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1722 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 21 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 457083 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1722 * A) = 1722 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1722 * (A * q ^ e) = (1722 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 457083 ≤ A) (hP0 : 457083 ∣ A) (hP : PP A)
    (hr : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q) (hs : 8 * q + 99 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1722 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 8 * QB + 99 ≤ M + 8) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 8 * q + 99 ≤ A := by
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

private lemma finish {A r e g : ℕ} (hA : 457083 ≤ A) (hP0 : 457083 ∣ A) (hP : PP A)
    (hr0 : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 27 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 7 ≤ g)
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
  have k3 : r * 7 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have hP0N : 457083 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 457083 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 36 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 5 * r + 71 + A ≤ ∑ d ∈ A.divisors, d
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
  (decide (S < P + 72) ||
    containedB [(36, S - P - 36)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1722 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1722 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  nle (2 * den) (num) || (nle (7) (Nat.gcd num (2 * den)) && residueOK (Nat.gcd num (2 * den)) num den)

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (5 * min cap ((2 * A - 1) / d) + 71 + A) (S) &&
    holes.all (fun h => nle (S) (h) || nne ((S - h) % d) 0 || nlt ((S - h) / d) (lo) ||
      nlt (cap) ((S - h) / d)) &&
    (neq (S % d) 0 || nlt (S / d + 1) (lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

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

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) (num) || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den


private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 457083 ≤ A → 457083 ∣ A → 27 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 7 ≤ g → residueOK g (∑ d ∈ A.divisors, d) A = true → 3 ≤ lo →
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

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    5 * r + 71 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
  have hJ := Nat.mul_le_mul_left 5 hmin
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
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 457083 ≤ A) (hP0 : 457083 ∣ A) (hP : PP A)
    (hr0 : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 21 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 457083 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 457083 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 36 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 457083 ≤ A → 457083 ∣ A → 21 ≤ lo → 27 ≤ lo + 2 * k →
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
    have hAq : 457083 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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
    · exact keyQ 100000 _ hj2 hj1 (by omega) h

private def PF (b1 b2 : ℕ) : ℕ := 3 ^ 7 * 11 ^ b1 * 19 ^ b2

private def SF (b1 b2 : ℕ) : ℕ := sigmaPE 3 7 * sigmaPE 11 b1 * sigmaPE 19 b2

private lemma sigPF (b1 b2 : ℕ) : ∑ d ∈ (PF b1 b2).divisors, d = SF b1 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 7 * 11 ^ b1) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 7) (q := 11) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b1 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 457083 ≤ PF b1 b2 := by
  unfold PF
  calc (457083 : ℕ) = 3 ^ 7 * 11 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ 7 * 11 ^ b1 * 19 ^ b2 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : 457083 ∣ PF b1 b2 := by
  unfold PF
  rw [show (457083 : ℕ) = 3 ^ 7 * 11 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 11 hb1)) (pow_dvd_pow 19 hb2))


/- Increasing an exponent in the prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 36 ≤ t → t + 36 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 72 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 36 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 72 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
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
    72 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 72 + x ≤ ∑ d ∈ S, d := by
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
  PP A ∧ 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma ratio_mono {A p : ℕ} (ha : 0 < A) (hp : 0 < p)
    (hr : 1722 * A ≤ 1000 * ∑ d ∈ A.divisors, d) :
    1722 * (A * p) ≤ 1000 * ∑ d ∈ (A * p).divisors, d := by
  have sub : A.divisors.image (fun x => x * p) ⊆ (A * p).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 p, (Nat.mul_pos ha hp).ne'⟩
  have le := Finset.sum_le_sum_of_subset (f := id) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)] at le
  simp only [id_eq, ← Finset.sum_mul] at le
  calc
    _ = 1722 * A * p := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * p := Nat.mul_le_mul_right _ hr
    _ = 1000 * ((∑ d ∈ A.divisors, d) * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

set_option maxHeartbeats 1000000 in
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 457083 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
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
    · have step := Nat.mul_le_mul_right c (Nat.div_mul_le_self (65*b) 100)
      rw [Nat.mul_right_comm (65*b/100) 100 c, Nat.mul_assoc 65 b c] at step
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

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 457083 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
    (h : GoodBase A) (e : ℕ) : GoodBase (A * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact base_scale hp (ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
      (hb.mul_right _) l hc ih


set_option maxHeartbeats 2400000 in
private lemma good_prefix {b1 b2 : ℕ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) :
    GoodBase (PF b1 b2) := by
  have v0 : GoodBase (PF 1 1) :=
    pp_of_baseOK (fs := [(3, 7), (11, 1), (19, 1)]) (sigPF 1 1) (by decide +kernel)
  have lo0 : 457083 ≤ PF 1 1 := by decide
  have v1 := scale_power (p := 11) (b := 513) (by decide) lo0
    (show 513 ∣ PF 1 1 by decide) [297, 627, 513, 209, 1881] (by decide +kernel) v0 (b1 - 1)
  have lo1 := lo0.trans (Nat.le_mul_of_pos_right _ (show 0 < 11 ^ (b1 - 1) by positivity))
  have v2 := scale_power (p := 19) (b := 297) (by decide) lo1
    ((show 297 ∣ PF 1 1 by decide).mul_right _) [171, 297, 627, 513, 209, 1881] (by decide +kernel) v1 (b2 - 1)
  have eq : PF b1 b2 = PF 1 1 * 11 ^ (b1 - 1) * 19 ^ (b2 - 1) := by
    unfold PF
    rw [show (11 : ℕ) ^ b1 = 11 ^ 1 * 11 ^ (b1 - 1) by rw [← pow_add, Nat.add_sub_of_le h1],
        show (19 : ℕ) ^ b2 = 19 ^ 1 * 19 ^ (b2 - 1) by rw [← pow_add, Nat.add_sub_of_le h2]]
    ring
  exact eq.symm ▸ v2

private def baseB (b1 b2 : ℕ) : Bool :=
  decide (1 ≤ b1 ∧ 1 ≤ b2)



private def check2 (b1 b2 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 * (21 * 23 * 25 * 27)) ||
    (baseB b1 b2 && (gtest (SF b1 b2) (PF b1 b2) ||
      gBB 3 21 ((10 ^ 21 - 1) / (PF b1 b2)) (SF b1 b2) (PF b1 b2)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_1 : check2 1 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_2 : check2 1 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_3 : check2 1 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_4 : check2 1 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_5 : check2 1 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_6 : check2 1 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_7 : check2 1 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_8 : check2 1 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1 : check2 2 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_2 : check2 2 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_3 : check2 2 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_4 : check2 2 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_5 : check2 2 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_6 : check2 2 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_7 : check2 2 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_8 : check2 2 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_1 : check2 3 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_2 : check2 3 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_3 : check2 3 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_4 : check2 3 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_5 : check2 3 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_6 : check2 3 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_7 : check2 3 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_8 : check2 3 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_1 : check2 4 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_2 : check2 4 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_3 : check2 4 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_4 : check2 4 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_5 : check2 4 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_6 : check2 4 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_7 : check2 4 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_8 : check2 4 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_1 : check2 5 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_2 : check2 5 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_3 : check2 5 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_4 : check2 5 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_5 : check2 5 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_6 : check2 5 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_7 : check2 5 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_8 : check2 5 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_1 : check2 6 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_2 : check2 6 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_3 : check2 6 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_4 : check2 6 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_5 : check2 6 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_6 : check2 6 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_7 : check2 6 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_8 : check2 6 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_1 : check2 7 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_2 : check2 7 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_3 : check2 7 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_4 : check2 7 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_5 : check2 7 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_6 : check2 7 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_7 : check2 7 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_8 : check2 7 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_1 : check2 8 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_2 : check2 8 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_3 : check2 8 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_4 : check2 8 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_5 : check2 8 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_6 : check2 8 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_7 : check2 8 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_8 : check2 8 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_1 : check2 9 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_2 : check2 9 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_3 : check2 9 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_4 : check2 9 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_5 : check2 9 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_6 : check2 9 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_7 : check2 9 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_8 : check2 9 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_1 : check2 10 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_2 : check2 10 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_3 : check2 10 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_4 : check2 10 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_5 : check2 10 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_6 : check2 10 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_7 : check2 10 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_8 : check2 10 8 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 b2 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2)
    (small : PF b1 b2 * (21 * 23 * 25 * 27) < 10 ^ 21) :
    baseB b1 b2 = true ∧
    (gtest (SF b1 b2) (PF b1 b2) = true ∨
    gBB 3 21 ((10 ^ 21 - 1) / (PF b1 b2)) (SF b1 b2) (PF b1 b2) = true) := by
  have u1 : b1 ≤ 10 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 11 1 * (21 * 23 * 25 * 27) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u2 : b2 ≤ 8 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 9 * (21 * 23 * 25 * 27) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have a2 : check2 b1 b2 = true := by
    interval_cases b1 <;> interval_cases b2
    · exact row_1_1
    · exact row_1_2
    · exact row_1_3
    · exact row_1_4
    · exact row_1_5
    · exact row_1_6
    · exact row_1_7
    · exact row_1_8
    · exact row_2_1
    · exact row_2_2
    · exact row_2_3
    · exact row_2_4
    · exact row_2_5
    · exact row_2_6
    · exact row_2_7
    · exact row_2_8
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
    · exact row_3_6
    · exact row_3_7
    · exact row_3_8
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
    · exact row_4_8
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
    · exact row_5_8
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5
    · exact row_6_6
    · exact row_6_7
    · exact row_6_8
    · exact row_7_1
    · exact row_7_2
    · exact row_7_3
    · exact row_7_4
    · exact row_7_5
    · exact row_7_6
    · exact row_7_7
    · exact row_7_8
    · exact row_8_1
    · exact row_8_2
    · exact row_8_3
    · exact row_8_4
    · exact row_8_5
    · exact row_8_6
    · exact row_8_7
    · exact row_8_8
    · exact row_9_1
    · exact row_9_2
    · exact row_9_3
    · exact row_9_4
    · exact row_9_5
    · exact row_9_6
    · exact row_9_7
    · exact row_9_8
    · exact row_10_1
    · exact row_10_2
    · exact row_10_3
    · exact row_10_4
    · exact row_10_5
    · exact row_10_6
    · exact row_10_7
    · exact row_10_8
  simp only [check2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a2
  exact a2

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 b2 p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2)
    (hp1 : p1.Prime) (lp1 : 21 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hlt : PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hw : (PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird)
    (hd : ∀ d ∈ (PF b1 b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient) : False := by
  let A := PF b1 b2
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have small : PF b1 b2 * (21 * 23 * 25 * 27) < 10 ^ 21 := by
    change A * (21 * 23 * 25 * 27) < 10 ^ 21
    rw [show A * (21 * 23 * 25 * 27) = A * 21 * 23 * 25 * 27 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 h2 small
  obtain ⟨s₁, s₂⟩ := of_decide_eq_true hbase
  have base := good_prefix s₁ s₂
  have startLE := P0_le (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega)
  have le0 : 457083 ≤ A := startLE
  have da0 : 457083 ∣ A := startDiv
  have ha : 457083 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 b2 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cap1 : A * p1 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ 4 = A * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval1 := grow (show 457083 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega)
    (size_ok (QB := 6840) cap1 le0 (by norm_num) (by norm_num)) e1
  have le1 : 457083 * 21 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 457083 ∣ A * p1 ^ e1 := da0.mul_right _
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cap2 : A * p1 ^ e1 * p2 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 3 = A * p1 ^ e1 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 457083 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 47054) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 9598743 * 23 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 457083 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 457083 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 2128281) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 220771089 * 25 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 457083 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) (((((dvd_refl A).mul_right _).mul_right _).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 = A * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p3 ^ e3))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p4 ^ e4))
      exact pos
    · have carried1 := carry (e := e1) hp1 cp1 (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
      have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
      have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
      exact hw.2 (finish (show 457083 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
        interval3.1 interval3.2 hp4 cp4 (by omega) he4
        carried3.1 carried3.2 hg valid3 hw.1 hd)
  · have tail : tailC 3 21 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, rfl, hp4, lp4, cp4, he4, interval3.1, interval3.2⟩
    exact hw.2 (gBB_sound 3 21 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)


end At19

end OddWeirdRx2765

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1.H1]
  intro xs ys hm _
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, ⟨xx, xs⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, hb1⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, ⟨yx, ys⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨lp1, -, hp1, -, he1, lp2, -, hp2, -, he2, lp3, -, hp3, -, he3, lp4, -, hp4, -, he4, lp5, -, hp5, -, he5, -⟩ := ht
  have heq : (([(3, 7), (11, b1)] ++
      [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)] : List (ℕ × ℕ)).map fun (a, b) => a ^ b).prod =
      3 ^ 7 * 11 ^ b1 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
    simp only [List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [heq]
  intro hlt hw hd
  have hu := OddWeirdRx2765.At13.first_lt hp1 lp1 hp2 lp2 hp3 lp3 hp4 lp4 hp5 lp5 hw.1
  by_cases h13 : p1 = 13
  · subst p1
    exact OddWeirdRx2765.At13.closeBranch hb1 he1 
      hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hlt hw hd
  by_cases h17 : p1 = 17
  · subst p1
    exact OddWeirdRx2765.At17.closeBranch hb1 he1 
      hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hlt hw hd
  by_cases h19 : p1 = 19
  · subst p1
    exact OddWeirdRx2765.At19.closeBranch hb1 he1 
      hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hlt hw hd
  interval_cases p1 <;> first | omega | norm_num at hp1


