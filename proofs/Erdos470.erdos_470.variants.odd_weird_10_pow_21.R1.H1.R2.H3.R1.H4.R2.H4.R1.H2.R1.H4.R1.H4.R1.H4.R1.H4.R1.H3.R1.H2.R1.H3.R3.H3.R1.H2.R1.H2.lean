import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H3_R1_H2_R1

import Mathlib

/-!
# Erdős 470 with initial primes 3, 7, 17

An upper estimate for the divisor sum restricts the fourth prime. For each
possible prime in this range we start the interval at a four-prime base,
then grow the interval and check the remaining five primes.

-- Credit: @seionwon
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Divisor intervals, complement and tail-test lemmas adapted from s199
-- (building on s185, s188 and bdolan02's PRs 235310 and 235023).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-- The s210 prime-ratio bound is adapted to the 33201 base.

namespace OddWeirdRw2307

namespace At31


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

/- ### Subset sums grow along a coprime prime power (threshold 24) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 24 ≤ t → t + 24 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15, 23]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [1, 17]
  | 19 => [3, 7, 9]
  | 20 => [1, 3, 7, 9]
  | 21 => [1, 3, 17]
  | 22 => [1, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 23 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 24 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 33201 % x = 0 ∧ x < 33201 := by decide

private lemma shift_ok : ∀ b, b < 24 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 33201 ∣ B) (hB : 33201 ≤ B) (hb : b < 24) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 33201 ≤ A) (hP0 : 33201 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 47 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 48 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 24 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 24) q
  have hml := Nat.mod_lt (t - 24) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 24 ≤ a ∧ a ≤ 3 * q + 23 ∧
      (b < 24 → bad b = false) ∧ q * b + 24 ≤ t := by
    by_cases hbad : (t - 24) / q < 24 ∧ bad ((t - 24) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 24) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 24) / q) ≤ q * ((t - 24) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 24) / q - shf ((t - 24) / q)) =
          q * ((t - 24) / q) - q * shf ((t - 24) / q) := Nat.mul_sub _ _ _
      exact ⟨24 + (t - 24) % q + q * shf ((t - 24) / q), (t - 24) / q - shf ((t - 24) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨24 + (t - 24) % q, (t - 24) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 24) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 24 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 24 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 33201 ≤ A) (hP0 : 33201 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 47 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 48 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1804/1000 -/

-- The same lower estimate for the divisor sum already permits growth at 33.
private lemma grow' {A q : ℕ} (hA : 33201 ≤ A) (hP0 : 33201 ∣ A) (hP : PP A)
    (hr : 1804 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q)
    (h1 : 3 * q + 47 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1804 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 48 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1804 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 33 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 33201 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1804 * A) = 1804 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1804 * (A * q ^ e) = (1804 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 33201 ≤ A) (hP0 : 33201 ∣ A) (hP : PP A)
    (hr : 1804 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q) (hs : 4 * q + 59 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1804 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 59 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 59 ≤ A := by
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

private lemma finish {A r e g : ℕ} (hA : 33201 ≤ A) (hP0 : 33201 ∣ A) (hP : PP A)
    (hr0 : 1804 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 41 ≤ r) (he : 0 < e)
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
  have hP0N : 33201 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 33201 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 24 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 3 * r + 47 + A ≤ ∑ d ∈ A.divisors, d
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
  (decide (S < P + 48) ||
    containedB [(24, S - P - 24)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1804 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1804 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (nle (3 * min cap ((2 * A - 1) / d) + 47 + A) (S) &&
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
      PP A ∧ 1804 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 33201 ≤ A → 33201 ∣ A → 41 ≤ lo + 2 * k →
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

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 47 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 33201 ≤ A) (hP0 : 33201 ∣ A) (hP : PP A)
    (hr0 : 1804 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 33 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 33201 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 33201 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 24 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 33201 ≤ A → 33201 ∣ A → 33 ≤ lo → 41 ≤ lo + 2 * k →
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
    have hAq : 33201 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 2 * 7 ^ b1 * 17 ^ b2 * 31 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 7 b1 * sigmaPE 17 b2 * sigmaPE 31 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 7 ^ b1 * 17 ^ b2) (q := 31) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ b1) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 31 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    33201 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (33201 : ℕ) = 3 ^ 2 * 7 ^ 1 * 17 ^ 1 * 31 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 7 ^ b1 * 17 ^ b2 * 31 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    33201 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (33201 : ℕ) = 3 ^ 2 * 7 ^ 1 * 17 ^ 1 * 31 ^ 1 by norm_num]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _)
      (pow_dvd_pow 7 hb1)) (pow_dvd_pow 17 hb2)) (pow_dvd_pow 31 hb3)


/- Increasing an exponent in the prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 24 ≤ t → t + 24 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 48 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 24 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 48 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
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
    48 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 48 + x ≤ ∑ d ∈ S, d := by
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
  PP A ∧ 1804 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma ratio_mono {A p : ℕ} (ha : 0 < A) (hp : 0 < p)
    (hr : 1804 * A ≤ 1000 * ∑ d ∈ A.divisors, d) :
    1804 * (A * p) ≤ 1000 * ∑ d ∈ (A * p).divisors, d := by
  have sub : A.divisors.image (fun x => x * p) ⊆ (A * p).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 p, (Nat.mul_pos ha hp).ne'⟩
  have le := Finset.sum_le_sum_of_subset (f := id) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)] at le
  simp only [id_eq, ← Finset.sum_mul] at le
  calc
    _ = 1804 * A * p := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * p := Nat.mul_le_mul_right _ hr
    _ = 1000 * ((∑ d ∈ A.divisors, d) * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

set_option maxHeartbeats 1000000 in
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 33201 ≤ A) (hb : b ∣ A)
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

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 33201 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
    (h : GoodBase A) (e : ℕ) : GoodBase (A * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact base_scale hp (ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
      (hb.mul_right _) l hc ih


set_option maxHeartbeats 2400000 in
private lemma good_prefix {b1 b2 b3 : ℕ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3) :
    GoodBase (PF b1 b2 b3) := by
  have v0 : GoodBase (PF 1 1 1) :=
    pp_of_baseOK (fs := [(3, 2), (7, 1), (17, 1), (31, 1)]) (sigPF 1 1 1) (by decide +kernel)
  have lo0 : 33201 ≤ PF 1 1 1 := by decide
  have v1 := scale_power (p := 7) (b := 153) (by decide) lo0
    (show 153 ∣ PF 1 1 1 by decide) [63, 153, 119, 357] (by decide +kernel) v0 (b1 - 1)
  have lo1 := lo0.trans (Nat.le_mul_of_pos_right _ (show 0 < 7 ^ (b1 - 1) by positivity))
  have v2 := scale_power (p := 17) (b := 1953) (by decide) lo1
    ((show 1953 ∣ PF 1 1 1 by decide).mul_right _) [1071, 1953, 3689, 4743, 11067] (by decide +kernel) v1 (b2 - 1)
  have lo2 := lo1.trans (Nat.le_mul_of_pos_right _ (show 0 < 17 ^ (b2 - 1) by positivity))
  have v3 := scale_power (p := 31) (b := 63) (by decide) lo2
    (((show 63 ∣ PF 1 1 1 by decide).mul_right _).mul_right _) [31, 63, 93, 217, 279, 651] (by decide +kernel) v2 (b3 - 1)
  have eq : PF b1 b2 b3 = PF 1 1 1 * 7 ^ (b1 - 1) * 17 ^ (b2 - 1) * 31 ^ (b3 - 1) := by
    unfold PF
    rw [show (7 : ℕ) ^ b1 = 7 ^ 1 * 7 ^ (b1 - 1) by rw [← pow_add, Nat.add_sub_of_le h1],
        show (17 : ℕ) ^ b2 = 17 ^ 1 * 17 ^ (b2 - 1) by rw [← pow_add, Nat.add_sub_of_le h2],
        show (31 : ℕ) ^ b3 = 31 ^ 1 * 31 ^ (b3 - 1) by rw [← pow_add, Nat.add_sub_of_le h3]]
    ring
  exact eq.symm ▸ v3

private def baseB (b1 b2 b3 : ℕ) : Bool :=
  decide (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b3)




private def check3 (b1 b2 b3 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 b3 * (33 * 35 * 37 * 39 * 41)) ||
    (baseB b1 b2 b3 && (gtest (SF b1 b2 b3) (PF b1 b2 b3) ||
      gBB 4 33 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3)))

private def check2 (b1 b2 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 1 * (33 * 35 * 37 * 39 * 41)) ||
    (List.range' 1 6).all (check3 b1 b2)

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

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 b2 b3 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (small : PF b1 b2 b3 * (33 * 35 * 37 * 39 * 41) < 10 ^ 21) :
    baseB b1 b2 b3 = true ∧
    (gtest (SF b1 b2 b3) (PF b1 b2 b3) = true ∨
    gBB 4 33 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3) = true) := by
  have u1 : b1 ≤ 11 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 12 1 1 * (33 * 35 * 37 * 39 * 41) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u2 : b2 ≤ 8 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 9 1 * (33 * 35 * 37 * 39 * 41) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u3 : b3 ≤ 6 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 1 7 * (33 * 35 * 37 * 39 * 41) := by decide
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
    · exact row_11_1
    · exact row_11_2
    · exact row_11_3
    · exact row_11_4
    · exact row_11_5
    · exact row_11_6
    · exact row_11_7
    · exact row_11_8
  have p2 : PF b1 b2 1 * (33 * 35 * 37 * 39 * 41) < 10 ^ 21 := by
    exact lt_of_le_of_lt (by unfold PF; gcongr <;> omega) small
  simp only [check2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr p2, false_or] at a2
  have a3 : check3 b1 b2 b3 = true := by
    exact List.all_eq_true.mp a2 b3 (List.mem_range'_1.mpr ⟨h3, by omega⟩)
  simp only [check3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a3
  exact a3

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 b2 b3 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (hp1 : p1.Prime) (lp1 : 33 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5) (he5 : 0 < e5)
    (hlt : PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21)
    (hw : (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hd : ∀ d ∈ (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, d.Deficient) : False := by
  let A := PF b1 b2 b3
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have sp5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow he5.ne' _
  have small : PF b1 b2 b3 * (33 * 35 * 37 * 39 * 41) < 10 ^ 21 := by
    change A * (33 * 35 * 37 * 39 * 41) < 10 ^ 21
    rw [show A * (33 * 35 * 37 * 39 * 41) = A * 33 * 35 * 37 * 39 * 41 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 h2 h3 small
  obtain ⟨s₁, s₂, s₃⟩ := of_decide_eq_true hbase
  have base := good_prefix s₁ s₂ s₃
  have startLE := P0_le (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have le0 : 33201 ≤ A := startLE
  have da0 : 33201 ∣ A := startDiv
  have ha : 33201 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 b2 b3 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cap1 : A * p1 ^ 5 < 10 ^ 21 := by
    rw [show A * p1 ^ 5 = A * p1 * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval1 := grow (show 33201 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega)
    (size_ok (QB := 1976) cap1 le0 (by norm_num) (by norm_num)) e1
  have le1 : 33201 * 33 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 33201 ∣ A * p1 ^ e1 := da0.mul_right _
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cap2 : A * p1 ^ e1 * p2 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 4 = A * p1 ^ e1 * p2 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 33201 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 5497) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 1095633 * 35 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 33201 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 3 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 33201 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 29655) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 38347155 * 37 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 33201 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have cap4 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 * p4 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval4 := grow (show 33201 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
    interval3.1 interval3.2 hp4 cp4 (by omega)
    (size_ok (QB := 839523) cap4 le3 (by norm_num) (by norm_num)) e4
  have le4 : 1418844735 * 39 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    Nat.mul_le_mul le3 (by omega)
  have da4 : 33201 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := da3.mul_right _
  have cp5 : ¬ p5 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) ((((((dvd_refl A).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 = A * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p3 ^ e3))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p4 ^ e4))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p5 ^ e5))
      exact pos
    · have carried1 := carry (e := e1) hp1 cp1 (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
      have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
      have carried4 := carry (e := e4) hp4 cp4 carried3.1 carried3.2
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
      have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
      have valid4 := residue_mul (e := e4) hp4 cp4 (by omega) valid3
      exact hw.2 (finish (show 33201 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 by omega) da4
        interval4.1 interval4.2 hp5 cp5 (by omega) he5
        carried4.1 carried4.2 hg valid4 hw.1 hd)
  · have tail : tailC 4 33 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, hp4, lp4, cp4, he4,
        p5, e5, rfl, hp5, lp5, cp5, he5, interval4.1, interval4.2⟩
    exact hw.2 (gBB_sound 4 33 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)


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

private lemma deny {A x y k lo N : ℕ} (h : ratioUpper A x y)
    (hA : 0 < A) (hy : 0 < y) (ht : rawTail k lo A N)
    (hl : 2 ≤ lo) (hc : x * tN lo k ≤ 2*y * tD lo k) (hab : N.Abundant) : False := by
  refine raw_cut ht hA hl ?_ hab
  apply Nat.le_of_mul_le_mul_right _ hy
  unfold ratioUpper at h
  rw [Nat.mul_right_comm (∑ d ∈ A.divisors, d)]
  calc (∑ d ∈ A.divisors, d) * y * tN lo k
      ≤ A * x * tN lo k := Nat.mul_le_mul_right _ h
    _ = A * (x * tN lo k) := by ring
    _ ≤ A * (2*y * tD lo k) := Nat.mul_le_mul_left _ hc
    _ = 2*A * tD lo k * y := by ring

private lemma first_lt {b1 b2 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 p6 e6 : ℕ}
    (hp1 : p1.Prime) (lp1 : 31 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5) (he5 : 0 < e5)
    (hp6 : p6.Prime) (lp6 : p5 + 2 ≤ p6) (he6 : 0 < e6)
    (hab : (3 ^ 2 * 7 ^ b1 * 17 ^ b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6).Abundant) : p1 < 47 := by
  by_contra! hi
  let A := 3 ^ 2 * 7 ^ b1 * 17 ^ b2
  have r0 : ratioUpper (3 ^ 2) 13 9 := by
    unfold ratioUpper
    rw [sum_divisors_prime_pow_eq_sigmaPE (show Nat.Prime 3 by norm_num)]
    decide
  have r1 := add_factor r0 (show Nat.Prime 7 by norm_num)
    (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (by decide) le_rfl b1
  have r2 := add_factor r1 (show Nat.Prime 17 by norm_num)
    (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
      (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (by decide) le_rfl b2
  have cp1 : ¬ p1 ∣ A := by
    unfold A
    exact (ndvd_mul2 hp1 (ndvd_mul2 hp1 (ndvd_pow hp1 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp1 (show Nat.Prime 7 by norm_num) (by omega))) (ndvd_pow hp1 (show Nat.Prime 17 by norm_num) (by omega)))
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 := by
    unfold A
    exact (ndvd_mul2 hp2 (ndvd_mul2 hp2 (ndvd_mul2 hp2 (ndvd_pow hp2 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp2 (show Nat.Prime 7 by norm_num) (by omega))) (ndvd_pow hp2 (show Nat.Prime 17 by norm_num) (by omega))) (ndvd_pow hp2 hp1 (by omega)))
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 := by
    unfold A
    exact (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvd_pow hp3 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp3 (show Nat.Prime 7 by norm_num) (by omega))) (ndvd_pow hp3 (show Nat.Prime 17 by norm_num) (by omega))) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
    unfold A
    exact (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_pow hp4 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp4 (show Nat.Prime 7 by norm_num) (by omega))) (ndvd_pow hp4 (show Nat.Prime 17 by norm_num) (by omega))) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have cp5 : ¬ p5 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    unfold A
    exact (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_pow hp5 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp5 (show Nat.Prime 7 by norm_num) (by omega))) (ndvd_pow hp5 (show Nat.Prime 17 by norm_num) (by omega))) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
  have cp6 : ¬ p6 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
    unfold A
    exact (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_mul2 hp6 (ndvd_pow hp6 (show Nat.Prime 3 by norm_num) (by omega)) (ndvd_pow hp6 (show Nat.Prime 7 by norm_num) (by omega))) (ndvd_pow hp6 (show Nat.Prime 17 by norm_num) (by omega))) (ndvd_pow hp6 hp1 (by omega))) (ndvd_pow hp6 hp2 (by omega))) (ndvd_pow hp6 hp3 (by omega))) (ndvd_pow hp6 hp4 (by omega))) (ndvd_pow hp6 hp5 (by omega)))
  have h53 : 53 ≤ p2 := by
    by_contra! low
    have hx : 49 ≤ p2 := by omega
    interval_cases p2 <;> norm_num at hp2
  have r3 := add_factor r2 hp1 cp1 (by decide : 2 ≤ 47) hi e1
  have tail : rawTail 4 53 (A * p1 ^ e1) (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6) := by
    simp only [rawTail]
    exact ⟨
      p2, e2, hp2, h53, cp2, he2,
      p3, e3, hp3, lp3, cp3, he3,
      p4, e4, hp4, lp4, cp4, he4,
      p5, e5, hp5, lp5, cp5, he5,
      p6, e6, rfl, hp6, lp6, cp6, he6⟩
  exact deny r3 (by have := hp1.pos; positivity) (by decide) tail (by decide) (by decide) hab

end At31

namespace At37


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

/- ### Subset sums grow along a coprime prime power (threshold 44) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 44 ≤ t → t + 44 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15, 23, 35, 43]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [1, 17]
  | 19 => [3, 7, 9]
  | 20 => [1, 3, 7, 9]
  | 21 => [1, 3, 17]
  | 22 => [1, 21]
  | 24 => [7, 17]
  | 25 => [1, 7, 17]
  | 26 => [9, 17]
  | 27 => [3, 7, 17]
  | 28 => [1, 3, 7, 17]
  | 29 => [3, 9, 17]
  | 30 => [1, 3, 9, 17]
  | 31 => [3, 7, 21]
  | 32 => [1, 3, 7, 21]
  | 33 => [7, 9, 17]
  | 34 => [1, 7, 9, 17]
  | 36 => [3, 7, 9, 17]
  | 37 => [1, 3, 7, 9, 17]
  | 38 => [1, 7, 9, 21]
  | 39 => [1, 17, 21]
  | 40 => [3, 7, 9, 21]
  | 41 => [1, 3, 7, 9, 21]
  | 42 => [1, 3, 17, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 23 => 1
  | 35 => 1
  | 43 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 44 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 39627 % x = 0 ∧ x < 39627 := by decide

private lemma shift_ok : ∀ b, b < 44 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 39627 ∣ B) (hB : 39627 ≤ B) (hb : b < 44) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 39627 ≤ A) (hP0 : 39627 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 87 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 88 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 44 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 44) q
  have hml := Nat.mod_lt (t - 44) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 44 ≤ a ∧ a ≤ 3 * q + 43 ∧
      (b < 44 → bad b = false) ∧ q * b + 44 ≤ t := by
    by_cases hbad : (t - 44) / q < 44 ∧ bad ((t - 44) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 44) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 44) / q) ≤ q * ((t - 44) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 44) / q - shf ((t - 44) / q)) =
          q * ((t - 44) / q) - q * shf ((t - 44) / q) := Nat.mul_sub _ _ _
      exact ⟨44 + (t - 44) % q + q * shf ((t - 44) / q), (t - 44) / q - shf ((t - 44) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨44 + (t - 44) % q, (t - 44) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 44) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 44 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 44 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 39627 ≤ A) (hP0 : 39627 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 87 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 88 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1795/1000 -/

private lemma grow' {A q : ℕ} (hA : 39627 ≤ A) (hP0 : 39627 ∣ A) (hP : PP A)
    (hr : 1795 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q)
    (h1 : 3 * q + 87 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1795 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 88 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1795 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 39 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 39627 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1795 * A) = 1795 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1795 * (A * q ^ e) = (1795 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 39627 ≤ A) (hP0 : 39627 ∣ A) (hP : PP A)
    (hr : 1795 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q) (hs : 4 * q + 110 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1795 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 110 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 110 ≤ A := by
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

private lemma finish {A r e g : ℕ} (hA : 39627 ≤ A) (hP0 : 39627 ∣ A) (hP : PP A)
    (hr0 : 1795 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 47 ≤ r) (he : 0 < e)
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
  have hP0N : 39627 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 39627 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 44 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 3 * r + 87 + A ≤ ∑ d ∈ A.divisors, d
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
  (decide (S < P + 88) ||
    containedB [(44, S - P - 44)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1795 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1795 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (nle (3 * min cap ((2 * A - 1) / d) + 87 + A) (S) &&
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
      PP A ∧ 1795 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 39627 ≤ A → 39627 ∣ A → 47 ≤ lo + 2 * k →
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

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 87 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 39627 ≤ A) (hP0 : 39627 ∣ A) (hP : PP A)
    (hr0 : 1795 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 39 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 39627 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 39627 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 44 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 39627 ≤ A → 39627 ∣ A → 39 ≤ lo → 47 ≤ lo + 2 * k →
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
    have hAq : 39627 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 2 * 7 ^ b1 * 17 ^ b2 * 37 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 7 b1 * sigmaPE 17 b2 * sigmaPE 37 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 7 ^ b1 * 17 ^ b2) (q := 37) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ b1) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 37 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    39627 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (39627 : ℕ) = 3 ^ 2 * 7 ^ 1 * 17 ^ 1 * 37 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 7 ^ b1 * 17 ^ b2 * 37 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    39627 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (39627 : ℕ) = 3 ^ 2 * 7 ^ 1 * 17 ^ 1 * 37 ^ 1 by norm_num]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _)
      (pow_dvd_pow 7 hb1)) (pow_dvd_pow 17 hb2)) (pow_dvd_pow 37 hb3)


/- Increasing an exponent in the prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 44 ≤ t → t + 44 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 88 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 44 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 88 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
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
    88 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 88 + x ≤ ∑ d ∈ S, d := by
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
  PP A ∧ 1795 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma ratio_mono {A p : ℕ} (ha : 0 < A) (hp : 0 < p)
    (hr : 1795 * A ≤ 1000 * ∑ d ∈ A.divisors, d) :
    1795 * (A * p) ≤ 1000 * ∑ d ∈ (A * p).divisors, d := by
  have sub : A.divisors.image (fun x => x * p) ⊆ (A * p).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 p, (Nat.mul_pos ha hp).ne'⟩
  have le := Finset.sum_le_sum_of_subset (f := id) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)] at le
  simp only [id_eq, ← Finset.sum_mul] at le
  calc
    _ = 1795 * A * p := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * p := Nat.mul_le_mul_right _ hr
    _ = 1000 * ((∑ d ∈ A.divisors, d) * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

set_option maxHeartbeats 1000000 in
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 39627 ≤ A) (hb : b ∣ A)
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

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 39627 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
    (h : GoodBase A) (e : ℕ) : GoodBase (A * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact base_scale hp (ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
      (hb.mul_right _) l hc ih


set_option maxHeartbeats 2400000 in
private lemma good_prefix {b1 b2 b3 : ℕ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3) :
    GoodBase (PF b1 b2 b3) := by
  have v0 : GoodBase (PF 1 1 1) :=
    pp_of_baseOK (fs := [(3, 2), (7, 1), (17, 1), (37, 1)]) (sigPF 1 1 1) (by decide +kernel)
  have lo0 : 39627 ≤ PF 1 1 1 := by decide
  have v1 := scale_power (p := 7) (b := 153) (by decide) lo0
    (show 153 ∣ PF 1 1 1 by decide) [63, 153, 119, 357] (by decide +kernel) v0 (b1 - 1)
  have lo1 := lo0.trans (Nat.le_mul_of_pos_right _ (show 0 < 7 ^ (b1 - 1) by positivity))
  have v2 := scale_power (p := 17) (b := 2331) (by decide) lo1
    ((show 2331 ∣ PF 1 1 1 by decide).mul_right _) [1071, 2331, 4403, 5661, 13209] (by decide +kernel) v1 (b2 - 1)
  have lo2 := lo1.trans (Nat.le_mul_of_pos_right _ (show 0 < 17 ^ (b2 - 1) by positivity))
  have v3 := scale_power (p := 37) (b := 1071) (by decide) lo2
    (((show 1071 ∣ PF 1 1 1 by decide).mul_right _).mul_right _) [629, 1071, 2331, 4403, 5661, 13209] (by decide +kernel) v2 (b3 - 1)
  have eq : PF b1 b2 b3 = PF 1 1 1 * 7 ^ (b1 - 1) * 17 ^ (b2 - 1) * 37 ^ (b3 - 1) := by
    unfold PF
    rw [show (7 : ℕ) ^ b1 = 7 ^ 1 * 7 ^ (b1 - 1) by rw [← pow_add, Nat.add_sub_of_le h1],
        show (17 : ℕ) ^ b2 = 17 ^ 1 * 17 ^ (b2 - 1) by rw [← pow_add, Nat.add_sub_of_le h2],
        show (37 : ℕ) ^ b3 = 37 ^ 1 * 37 ^ (b3 - 1) by rw [← pow_add, Nat.add_sub_of_le h3]]
    ring
  exact eq.symm ▸ v3

private def baseB (b1 b2 b3 : ℕ) : Bool :=
  decide (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b3)




private def check3 (b1 b2 b3 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 b3 * (39 * 41 * 43 * 45 * 47)) ||
    (baseB b1 b2 b3 && (gtest (SF b1 b2 b3) (PF b1 b2 b3) ||
      gBB 4 39 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3)))

private def check2 (b1 b2 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 1 * (39 * 41 * 43 * 45 * 47)) ||
    (List.range' 1 6).all (check3 b1 b2)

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

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 b2 b3 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (small : PF b1 b2 b3 * (39 * 41 * 43 * 45 * 47) < 10 ^ 21) :
    baseB b1 b2 b3 = true ∧
    (gtest (SF b1 b2 b3) (PF b1 b2 b3) = true ∨
    gBB 4 39 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3) = true) := by
  have u1 : b1 ≤ 10 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 11 1 1 * (39 * 41 * 43 * 45 * 47) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u2 : b2 ≤ 7 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 8 1 * (39 * 41 * 43 * 45 * 47) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u3 : b3 ≤ 6 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 1 7 * (39 * 41 * 43 * 45 * 47) := by decide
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
    · exact row_2_1
    · exact row_2_2
    · exact row_2_3
    · exact row_2_4
    · exact row_2_5
    · exact row_2_6
    · exact row_2_7
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
    · exact row_3_6
    · exact row_3_7
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5
    · exact row_6_6
    · exact row_6_7
    · exact row_7_1
    · exact row_7_2
    · exact row_7_3
    · exact row_7_4
    · exact row_7_5
    · exact row_7_6
    · exact row_7_7
    · exact row_8_1
    · exact row_8_2
    · exact row_8_3
    · exact row_8_4
    · exact row_8_5
    · exact row_8_6
    · exact row_8_7
    · exact row_9_1
    · exact row_9_2
    · exact row_9_3
    · exact row_9_4
    · exact row_9_5
    · exact row_9_6
    · exact row_9_7
    · exact row_10_1
    · exact row_10_2
    · exact row_10_3
    · exact row_10_4
    · exact row_10_5
    · exact row_10_6
    · exact row_10_7
  have p2 : PF b1 b2 1 * (39 * 41 * 43 * 45 * 47) < 10 ^ 21 := by
    exact lt_of_le_of_lt (by unfold PF; gcongr <;> omega) small
  simp only [check2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr p2, false_or] at a2
  have a3 : check3 b1 b2 b3 = true := by
    exact List.all_eq_true.mp a2 b3 (List.mem_range'_1.mpr ⟨h3, by omega⟩)
  simp only [check3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a3
  exact a3

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 b2 b3 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (hp1 : p1.Prime) (lp1 : 39 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5) (he5 : 0 < e5)
    (hlt : PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21)
    (hw : (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hd : ∀ d ∈ (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, d.Deficient) : False := by
  let A := PF b1 b2 b3
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have sp5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow he5.ne' _
  have small : PF b1 b2 b3 * (39 * 41 * 43 * 45 * 47) < 10 ^ 21 := by
    change A * (39 * 41 * 43 * 45 * 47) < 10 ^ 21
    rw [show A * (39 * 41 * 43 * 45 * 47) = A * 39 * 41 * 43 * 45 * 47 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 h2 h3 small
  obtain ⟨s₁, s₂, s₃⟩ := of_decide_eq_true hbase
  have base := good_prefix s₁ s₂ s₃
  have startLE := P0_le (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have le0 : 39627 ≤ A := startLE
  have da0 : 39627 ∣ A := startDiv
  have ha : 39627 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 b2 b3 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cap1 : A * p1 ^ 5 < 10 ^ 21 := by
    rw [show A * p1 ^ 5 = A * p1 * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval1 := grow (show 39627 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega)
    (size_ok (QB := 1908) cap1 le0 (by norm_num) (by norm_num)) e1
  have le1 : 39627 * 39 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 39627 ∣ A * p1 ^ e1 := da0.mul_right _
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cap2 : A * p1 ^ e1 * p2 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 4 = A * p1 ^ e1 * p2 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 39627 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 5044) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 1545453 * 41 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 39627 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 3 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 39627 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 25084) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 63363573 * 43 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 39627 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have cap4 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 * p4 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval4 := grow (show 39627 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
    interval3.1 interval3.2 hp4 cp4 (by omega)
    (size_ok (QB := 605824) cap4 le3 (by norm_num) (by norm_num)) e4
  have le4 : 2724633639 * 45 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    Nat.mul_le_mul le3 (by omega)
  have da4 : 39627 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := da3.mul_right _
  have cp5 : ¬ p5 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) ((((((dvd_refl A).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 = A * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p3 ^ e3))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p4 ^ e4))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p5 ^ e5))
      exact pos
    · have carried1 := carry (e := e1) hp1 cp1 (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
      have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
      have carried4 := carry (e := e4) hp4 cp4 carried3.1 carried3.2
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
      have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
      have valid4 := residue_mul (e := e4) hp4 cp4 (by omega) valid3
      exact hw.2 (finish (show 39627 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 by omega) da4
        interval4.1 interval4.2 hp5 cp5 (by omega) he5
        carried4.1 carried4.2 hg valid4 hw.1 hd)
  · have tail : tailC 4 39 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, hp4, lp4, cp4, he4,
        p5, e5, rfl, hp5, lp5, cp5, he5, interval4.1, interval4.2⟩
    exact hw.2 (gBB_sound 4 39 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)


end At37

namespace At41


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

/- ### Subset sums grow along a coprime prime power (threshold 57) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 57 ≤ t → t + 57 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15, 23, 35, 43, 56]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [1, 17]
  | 19 => [3, 7, 9]
  | 20 => [1, 3, 7, 9]
  | 21 => [1, 3, 17]
  | 22 => [1, 21]
  | 24 => [7, 17]
  | 25 => [1, 7, 17]
  | 26 => [9, 17]
  | 27 => [3, 7, 17]
  | 28 => [1, 3, 7, 17]
  | 29 => [3, 9, 17]
  | 30 => [1, 3, 9, 17]
  | 31 => [3, 7, 21]
  | 32 => [1, 3, 7, 21]
  | 33 => [7, 9, 17]
  | 34 => [1, 7, 9, 17]
  | 36 => [3, 7, 9, 17]
  | 37 => [1, 3, 7, 9, 17]
  | 38 => [1, 7, 9, 21]
  | 39 => [1, 17, 21]
  | 40 => [3, 7, 9, 21]
  | 41 => [1, 3, 7, 9, 21]
  | 42 => [1, 3, 17, 21]
  | 44 => [3, 41]
  | 45 => [7, 17, 21]
  | 46 => [1, 7, 17, 21]
  | 47 => [9, 17, 21]
  | 48 => [3, 7, 17, 21]
  | 49 => [1, 3, 7, 17, 21]
  | 50 => [3, 9, 17, 21]
  | 51 => [1, 3, 9, 17, 21]
  | 52 => [1, 3, 7, 41]
  | 53 => [3, 9, 41]
  | 54 => [7, 9, 17, 21]
  | 55 => [1, 7, 9, 17, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 23 => 1
  | 35 => 1
  | 43 => 1
  | 56 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 57 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 43911 % x = 0 ∧ x < 43911 := by decide

private lemma shift_ok : ∀ b, b < 57 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 43911 ∣ B) (hB : 43911 ≤ B) (hb : b < 57) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 43911 ≤ A) (hP0 : 43911 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 113 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 114 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 57 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 57) q
  have hml := Nat.mod_lt (t - 57) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 57 ≤ a ∧ a ≤ 3 * q + 56 ∧
      (b < 57 → bad b = false) ∧ q * b + 57 ≤ t := by
    by_cases hbad : (t - 57) / q < 57 ∧ bad ((t - 57) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 57) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 57) / q) ≤ q * ((t - 57) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 57) / q - shf ((t - 57) / q)) =
          q * ((t - 57) / q) - q * shf ((t - 57) / q) := Nat.mul_sub _ _ _
      exact ⟨57 + (t - 57) % q + q * shf ((t - 57) / q), (t - 57) / q - shf ((t - 57) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨57 + (t - 57) % q, (t - 57) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 57) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 57 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 57 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 43911 ≤ A) (hP0 : 43911 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 113 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 114 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

private lemma grow' {A q : ℕ} (hA : 43911 ≤ A) (hP0 : 43911 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q)
    (h1 : 3 * q + 113 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 114 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1790 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 39 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 43911 ≤ q * A := Nat.mul_le_mul_left q hA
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

private lemma grow {A q : ℕ} (hA : 43911 ≤ A) (hP0 : 43911 ∣ A) (hP : PP A)
    (hr : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q) (hs : 4 * q + 144 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1790 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 144 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 144 ≤ A := by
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

private lemma finish {A r e g : ℕ} (hA : 43911 ≤ A) (hP0 : 43911 ∣ A) (hP : PP A)
    (hr0 : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 51 ≤ r) (he : 0 < e)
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
  have hP0N : 43911 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 43911 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 57 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 3 * r + 113 + A ≤ ∑ d ∈ A.divisors, d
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
  (decide (S < P + 114) ||
    containedB [(57, S - P - 57)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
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
  (nle (3 * min cap ((2 * A - 1) / d) + 113 + A) (S) &&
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 43911 ≤ A → 43911 ∣ A → 51 ≤ lo + 2 * k →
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

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 113 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 43911 ≤ A) (hP0 : 43911 ∣ A) (hP : PP A)
    (hr0 : 1790 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 43 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 43911 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 43911 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 57 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 43911 ≤ A → 43911 ∣ A → 43 ≤ lo → 51 ≤ lo + 2 * k →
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
    have hAq : 43911 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 2 * 7 ^ b1 * 17 ^ b2 * 41 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 7 b1 * sigmaPE 17 b2 * sigmaPE 41 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 7 ^ b1 * 17 ^ b2) (q := 41) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ b1) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 41 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    43911 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (43911 : ℕ) = 3 ^ 2 * 7 ^ 1 * 17 ^ 1 * 41 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 7 ^ b1 * 17 ^ b2 * 41 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    43911 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (43911 : ℕ) = 3 ^ 2 * 7 ^ 1 * 17 ^ 1 * 41 ^ 1 by norm_num]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _)
      (pow_dvd_pow 7 hb1)) (pow_dvd_pow 17 hb2)) (pow_dvd_pow 41 hb3)


/- Increasing an exponent in the prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 57 ≤ t → t + 57 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 114 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 57 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 114 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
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
    114 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 114 + x ≤ ∑ d ∈ S, d := by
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
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 43911 ≤ A) (hb : b ∣ A)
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

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 43911 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
    (h : GoodBase A) (e : ℕ) : GoodBase (A * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact base_scale hp (ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
      (hb.mul_right _) l hc ih


set_option maxHeartbeats 2400000 in
private lemma good_prefix {b1 b2 b3 : ℕ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3) :
    GoodBase (PF b1 b2 b3) := by
  have v0 : GoodBase (PF 1 1 1) :=
    pp_of_baseOK (fs := [(3, 2), (7, 1), (17, 1), (41, 1)]) (sigPF 1 1 1) (by decide +kernel)
  have lo0 : 43911 ≤ PF 1 1 1 := by decide
  have v1 := scale_power (p := 7) (b := 153) (by decide) lo0
    (show 153 ∣ PF 1 1 1 by decide) [63, 153, 119, 357] (by decide +kernel) v0 (b1 - 1)
  have lo1 := lo0.trans (Nat.le_mul_of_pos_right _ (show 0 < 7 ^ (b1 - 1) by positivity))
  have v2 := scale_power (p := 17) (b := 2583) (by decide) lo1
    ((show 2583 ∣ PF 1 1 1 by decide).mul_right _) [1071, 2583, 4879, 6273, 14637] (by decide +kernel) v1 (b2 - 1)
  have lo2 := lo1.trans (Nat.le_mul_of_pos_right _ (show 0 < 17 ^ (b2 - 1) by positivity))
  have v3 := scale_power (p := 41) (b := 1071) (by decide) lo2
    (((show 1071 ∣ PF 1 1 1 by decide).mul_right _).mul_right _) [369, 861, 1071, 2583, 4879, 6273, 14637] (by decide +kernel) v2 (b3 - 1)
  have eq : PF b1 b2 b3 = PF 1 1 1 * 7 ^ (b1 - 1) * 17 ^ (b2 - 1) * 41 ^ (b3 - 1) := by
    unfold PF
    rw [show (7 : ℕ) ^ b1 = 7 ^ 1 * 7 ^ (b1 - 1) by rw [← pow_add, Nat.add_sub_of_le h1],
        show (17 : ℕ) ^ b2 = 17 ^ 1 * 17 ^ (b2 - 1) by rw [← pow_add, Nat.add_sub_of_le h2],
        show (41 : ℕ) ^ b3 = 41 ^ 1 * 41 ^ (b3 - 1) by rw [← pow_add, Nat.add_sub_of_le h3]]
    ring
  exact eq.symm ▸ v3

private def baseB (b1 b2 b3 : ℕ) : Bool :=
  decide (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b3)




private def check3 (b1 b2 b3 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 b3 * (43 * 45 * 47 * 49 * 51)) ||
    (baseB b1 b2 b3 && (gtest (SF b1 b2 b3) (PF b1 b2 b3) ||
      gBB 4 43 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3)))

private def check2 (b1 b2 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 1 * (43 * 45 * 47 * 49 * 51)) ||
    (List.range' 1 5).all (check3 b1 b2)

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

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 b2 b3 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (small : PF b1 b2 b3 * (43 * 45 * 47 * 49 * 51) < 10 ^ 21) :
    baseB b1 b2 b3 = true ∧
    (gtest (SF b1 b2 b3) (PF b1 b2 b3) = true ∨
    gBB 4 43 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3) = true) := by
  have u1 : b1 ≤ 10 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 11 1 1 * (43 * 45 * 47 * 49 * 51) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u2 : b2 ≤ 7 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 8 1 * (43 * 45 * 47 * 49 * 51) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u3 : b3 ≤ 5 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 1 6 * (43 * 45 * 47 * 49 * 51) := by decide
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
    · exact row_2_1
    · exact row_2_2
    · exact row_2_3
    · exact row_2_4
    · exact row_2_5
    · exact row_2_6
    · exact row_2_7
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
    · exact row_3_6
    · exact row_3_7
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5
    · exact row_6_6
    · exact row_6_7
    · exact row_7_1
    · exact row_7_2
    · exact row_7_3
    · exact row_7_4
    · exact row_7_5
    · exact row_7_6
    · exact row_7_7
    · exact row_8_1
    · exact row_8_2
    · exact row_8_3
    · exact row_8_4
    · exact row_8_5
    · exact row_8_6
    · exact row_8_7
    · exact row_9_1
    · exact row_9_2
    · exact row_9_3
    · exact row_9_4
    · exact row_9_5
    · exact row_9_6
    · exact row_9_7
    · exact row_10_1
    · exact row_10_2
    · exact row_10_3
    · exact row_10_4
    · exact row_10_5
    · exact row_10_6
    · exact row_10_7
  have p2 : PF b1 b2 1 * (43 * 45 * 47 * 49 * 51) < 10 ^ 21 := by
    exact lt_of_le_of_lt (by unfold PF; gcongr <;> omega) small
  simp only [check2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr p2, false_or] at a2
  have a3 : check3 b1 b2 b3 = true := by
    exact List.all_eq_true.mp a2 b3 (List.mem_range'_1.mpr ⟨h3, by omega⟩)
  simp only [check3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a3
  exact a3

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 b2 b3 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (hp1 : p1.Prime) (lp1 : 43 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5) (he5 : 0 < e5)
    (hlt : PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21)
    (hw : (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hd : ∀ d ∈ (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, d.Deficient) : False := by
  let A := PF b1 b2 b3
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have sp5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow he5.ne' _
  have small : PF b1 b2 b3 * (43 * 45 * 47 * 49 * 51) < 10 ^ 21 := by
    change A * (43 * 45 * 47 * 49 * 51) < 10 ^ 21
    rw [show A * (43 * 45 * 47 * 49 * 51) = A * 43 * 45 * 47 * 49 * 51 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 h2 h3 small
  obtain ⟨s₁, s₂, s₃⟩ := of_decide_eq_true hbase
  have base := good_prefix s₁ s₂ s₃
  have startLE := P0_le (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have le0 : 43911 ≤ A := startLE
  have da0 : 43911 ∣ A := startDiv
  have ha : 43911 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 b2 b3 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cap1 : A * p1 ^ 5 < 10 ^ 21 := by
    rw [show A * p1 ^ 5 = A * p1 * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval1 := grow (show 43911 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega)
    (size_ok (QB := 1869) cap1 le0 (by norm_num) (by norm_num)) e1
  have le1 : 43911 * 43 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 43911 ∣ A * p1 ^ e1 := da0.mul_right _
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cap2 : A * p1 ^ e1 * p2 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 4 = A * p1 ^ e1 * p2 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 43911 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 4798) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 1888173 * 45 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 43911 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 3 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 43911 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 22747) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 84967785 * 47 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 43911 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have cap4 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 * p4 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval4 := grow (show 43911 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
    interval3.1 interval3.2 hp4 cp4 (by omega)
    (size_ok (QB := 500408) cap4 le3 (by norm_num) (by norm_num)) e4
  have le4 : 3993485895 * 49 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    Nat.mul_le_mul le3 (by omega)
  have da4 : 43911 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := da3.mul_right _
  have cp5 : ¬ p5 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) ((((((dvd_refl A).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 = A * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p3 ^ e3))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p4 ^ e4))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p5 ^ e5))
      exact pos
    · have carried1 := carry (e := e1) hp1 cp1 (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
      have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
      have carried4 := carry (e := e4) hp4 cp4 carried3.1 carried3.2
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
      have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
      have valid4 := residue_mul (e := e4) hp4 cp4 (by omega) valid3
      exact hw.2 (finish (show 43911 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 by omega) da4
        interval4.1 interval4.2 hp5 cp5 (by omega) he5
        carried4.1 carried4.2 hg valid4 hw.1 hd)
  · have tail : tailC 4 43 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, hp4, lp4, cp4, he4,
        p5, e5, rfl, hp5, lp5, cp5, he5, interval4.1, interval4.2⟩
    exact hw.2 (gBB_sound 4 43 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)


end At41

namespace At43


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

/- ### Subset sums grow along a coprime prime power (threshold 87) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 87 ≤ t → t + 87 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15, 23, 35, 86]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [1, 3, 9]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [1, 17]
  | 19 => [3, 7, 9]
  | 20 => [1, 3, 7, 9]
  | 21 => [1, 3, 17]
  | 22 => [1, 21]
  | 24 => [7, 17]
  | 25 => [1, 7, 17]
  | 26 => [9, 17]
  | 27 => [3, 7, 17]
  | 28 => [1, 3, 7, 17]
  | 29 => [3, 9, 17]
  | 30 => [1, 3, 9, 17]
  | 31 => [3, 7, 21]
  | 32 => [1, 3, 7, 21]
  | 33 => [7, 9, 17]
  | 34 => [1, 7, 9, 17]
  | 36 => [3, 7, 9, 17]
  | 37 => [1, 3, 7, 9, 17]
  | 38 => [1, 7, 9, 21]
  | 39 => [1, 17, 21]
  | 40 => [3, 7, 9, 21]
  | 41 => [1, 3, 7, 9, 21]
  | 42 => [1, 3, 17, 21]
  | 43 => [43]
  | 44 => [1, 43]
  | 45 => [7, 17, 21]
  | 46 => [1, 7, 17, 21]
  | 47 => [9, 17, 21]
  | 48 => [3, 7, 17, 21]
  | 49 => [1, 3, 7, 17, 21]
  | 50 => [3, 9, 17, 21]
  | 51 => [1, 3, 9, 17, 21]
  | 52 => [9, 43]
  | 53 => [3, 7, 43]
  | 54 => [7, 9, 17, 21]
  | 55 => [1, 7, 9, 17, 21]
  | 56 => [1, 3, 9, 43]
  | 57 => [3, 7, 9, 17, 21]
  | 58 => [1, 3, 7, 9, 17, 21]
  | 59 => [7, 9, 43]
  | 60 => [1, 7, 9, 43]
  | 61 => [1, 17, 43]
  | 62 => [3, 7, 9, 43]
  | 63 => [1, 3, 7, 9, 43]
  | 64 => [1, 3, 17, 43]
  | 65 => [1, 21, 43]
  | 66 => [3, 63]
  | 67 => [7, 17, 43]
  | 68 => [1, 7, 17, 43]
  | 69 => [9, 17, 43]
  | 70 => [3, 7, 17, 43]
  | 71 => [1, 3, 7, 17, 43]
  | 72 => [3, 9, 17, 43]
  | 73 => [1, 3, 9, 17, 43]
  | 74 => [3, 7, 21, 43]
  | 75 => [1, 3, 7, 21, 43]
  | 76 => [7, 9, 17, 43]
  | 77 => [1, 7, 9, 17, 43]
  | 78 => [3, 7, 17, 51]
  | 79 => [3, 7, 9, 17, 43]
  | 80 => [1, 3, 7, 9, 17, 43]
  | 81 => [1, 7, 9, 21, 43]
  | 82 => [1, 17, 21, 43]
  | 83 => [3, 7, 9, 21, 43]
  | 84 => [1, 3, 7, 9, 21, 43]
  | 85 => [1, 3, 17, 21, 43]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 23 => 1
  | 35 => 1
  | 86 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 87 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 46053 % x = 0 ∧ x < 46053 := by decide

private lemma shift_ok : ∀ b, b < 87 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 46053 ∣ B) (hB : 46053 ≤ B) (hb : b < 87) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 46053 ≤ A) (hP0 : 46053 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 173 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 174 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 87 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 87) q
  have hml := Nat.mod_lt (t - 87) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 87 ≤ a ∧ a ≤ 3 * q + 86 ∧
      (b < 87 → bad b = false) ∧ q * b + 87 ≤ t := by
    by_cases hbad : (t - 87) / q < 87 ∧ bad ((t - 87) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 87) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 87) / q) ≤ q * ((t - 87) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 87) / q - shf ((t - 87) / q)) =
          q * ((t - 87) / q) - q * shf ((t - 87) / q) := Nat.mul_sub _ _ _
      exact ⟨87 + (t - 87) % q + q * shf ((t - 87) / q), (t - 87) / q - shf ((t - 87) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨87 + (t - 87) % q, (t - 87) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 87) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 87 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 87 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 46053 ≤ A) (hP0 : 46053 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 173 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 174 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1788/1000 -/

private lemma grow' {A q : ℕ} (hA : 46053 ≤ A) (hP0 : 46053 ∣ A) (hP : PP A)
    (hr : 1788 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q)
    (h1 : 3 * q + 173 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1788 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 174 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1788 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 39 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 46053 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1788 * A) = 1788 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1788 * (A * q ^ e) = (1788 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 46053 ≤ A) (hP0 : 46053 ∣ A) (hP : PP A)
    (hr : 1788 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q) (hs : 4 * q + 220 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1788 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 220 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 220 ≤ A := by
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

private lemma finish {A r e g : ℕ} (hA : 46053 ≤ A) (hP0 : 46053 ∣ A) (hP : PP A)
    (hr0 : 1788 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 53 ≤ r) (he : 0 < e)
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
  have hP0N : 46053 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 46053 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 87 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 3 * r + 173 + A ≤ ∑ d ∈ A.divisors, d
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
  (decide (S < P + 174) ||
    containedB [(87, S - P - 87)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1788 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1788 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (nle (3 * min cap ((2 * A - 1) / d) + 173 + A) (S) &&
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
      PP A ∧ 1788 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 46053 ≤ A → 46053 ∣ A → 53 ≤ lo + 2 * k →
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

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 173 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 46053 ≤ A) (hP0 : 46053 ∣ A) (hP : PP A)
    (hr0 : 1788 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 45 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 46053 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 46053 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 87 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 46053 ≤ A → 46053 ∣ A → 45 ≤ lo → 53 ≤ lo + 2 * k →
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
    have hAq : 46053 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 2 * 7 ^ b1 * 17 ^ b2 * 43 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 7 b1 * sigmaPE 17 b2 * sigmaPE 43 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 7 ^ b1 * 17 ^ b2) (q := 43) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ b1) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 43 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    46053 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (46053 : ℕ) = 3 ^ 2 * 7 ^ 1 * 17 ^ 1 * 43 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 7 ^ b1 * 17 ^ b2 * 43 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    46053 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (46053 : ℕ) = 3 ^ 2 * 7 ^ 1 * 17 ^ 1 * 43 ^ 1 by norm_num]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _)
      (pow_dvd_pow 7 hb1)) (pow_dvd_pow 17 hb2)) (pow_dvd_pow 43 hb3)


/- Increasing an exponent in the prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 87 ≤ t → t + 87 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 174 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 87 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 174 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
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
    174 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 174 + x ≤ ∑ d ∈ S, d := by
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
  PP A ∧ 1788 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma ratio_mono {A p : ℕ} (ha : 0 < A) (hp : 0 < p)
    (hr : 1788 * A ≤ 1000 * ∑ d ∈ A.divisors, d) :
    1788 * (A * p) ≤ 1000 * ∑ d ∈ (A * p).divisors, d := by
  have sub : A.divisors.image (fun x => x * p) ⊆ (A * p).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 p, (Nat.mul_pos ha hp).ne'⟩
  have le := Finset.sum_le_sum_of_subset (f := id) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)] at le
  simp only [id_eq, ← Finset.sum_mul] at le
  calc
    _ = 1788 * A * p := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * p := Nat.mul_le_mul_right _ hr
    _ = 1000 * ((∑ d ∈ A.divisors, d) * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

set_option maxHeartbeats 1000000 in
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 46053 ≤ A) (hb : b ∣ A)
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

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 46053 ≤ A) (hb : b ∣ A)
    (l : List ℕ) (hc : ladder b p (65 * b / 100) l = true)
    (h : GoodBase A) (e : ℕ) : GoodBase (A * p ^ e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    exact base_scale hp (ha.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e)))
      (hb.mul_right _) l hc ih


set_option maxHeartbeats 2400000 in
private lemma good_prefix {b1 b2 b3 : ℕ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3) :
    GoodBase (PF b1 b2 b3) := by
  have v0 : GoodBase (PF 1 1 1) :=
    pp_of_baseOK (fs := [(3, 2), (7, 1), (17, 1), (43, 1)]) (sigPF 1 1 1) (by decide +kernel)
  have lo0 : 46053 ≤ PF 1 1 1 := by decide
  have v1 := scale_power (p := 7) (b := 153) (by decide) lo0
    (show 153 ∣ PF 1 1 1 by decide) [63, 153, 119, 357] (by decide +kernel) v0 (b1 - 1)
  have lo1 := lo0.trans (Nat.le_mul_of_pos_right _ (show 0 < 7 ^ (b1 - 1) by positivity))
  have v2 := scale_power (p := 17) (b := 2709) (by decide) lo1
    ((show 2709 ∣ PF 1 1 1 by decide).mul_right _) [1071, 2709, 5117, 6579, 15351] (by decide +kernel) v1 (b2 - 1)
  have lo2 := lo1.trans (Nat.le_mul_of_pos_right _ (show 0 < 17 ^ (b2 - 1) by positivity))
  have v3 := scale_power (p := 43) (b := 1071) (by decide) lo2
    (((show 1071 ∣ PF 1 1 1 by decide).mul_right _).mul_right _) [387, 1071, 903, 2709, 5117, 6579, 15351] (by decide +kernel) v2 (b3 - 1)
  have eq : PF b1 b2 b3 = PF 1 1 1 * 7 ^ (b1 - 1) * 17 ^ (b2 - 1) * 43 ^ (b3 - 1) := by
    unfold PF
    rw [show (7 : ℕ) ^ b1 = 7 ^ 1 * 7 ^ (b1 - 1) by rw [← pow_add, Nat.add_sub_of_le h1],
        show (17 : ℕ) ^ b2 = 17 ^ 1 * 17 ^ (b2 - 1) by rw [← pow_add, Nat.add_sub_of_le h2],
        show (43 : ℕ) ^ b3 = 43 ^ 1 * 43 ^ (b3 - 1) by rw [← pow_add, Nat.add_sub_of_le h3]]
    ring
  exact eq.symm ▸ v3

private def baseB (b1 b2 b3 : ℕ) : Bool :=
  decide (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b3)




private def check3 (b1 b2 b3 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 b3 * (45 * 47 * 49 * 51 * 53)) ||
    (baseB b1 b2 b3 && (gtest (SF b1 b2 b3) (PF b1 b2 b3) ||
      gBB 4 45 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3)))

private def check2 (b1 b2 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 1 * (45 * 47 * 49 * 51 * 53)) ||
    (List.range' 1 5).all (check3 b1 b2)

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

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 b2 b3 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (small : PF b1 b2 b3 * (45 * 47 * 49 * 51 * 53) < 10 ^ 21) :
    baseB b1 b2 b3 = true ∧
    (gtest (SF b1 b2 b3) (PF b1 b2 b3) = true ∨
    gBB 4 45 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3) = true) := by
  have u1 : b1 ≤ 10 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 11 1 1 * (45 * 47 * 49 * 51 * 53) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u2 : b2 ≤ 7 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 8 1 * (45 * 47 * 49 * 51 * 53) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u3 : b3 ≤ 5 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 1 6 * (45 * 47 * 49 * 51 * 53) := by decide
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
    · exact row_2_1
    · exact row_2_2
    · exact row_2_3
    · exact row_2_4
    · exact row_2_5
    · exact row_2_6
    · exact row_2_7
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
    · exact row_3_6
    · exact row_3_7
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5
    · exact row_6_6
    · exact row_6_7
    · exact row_7_1
    · exact row_7_2
    · exact row_7_3
    · exact row_7_4
    · exact row_7_5
    · exact row_7_6
    · exact row_7_7
    · exact row_8_1
    · exact row_8_2
    · exact row_8_3
    · exact row_8_4
    · exact row_8_5
    · exact row_8_6
    · exact row_8_7
    · exact row_9_1
    · exact row_9_2
    · exact row_9_3
    · exact row_9_4
    · exact row_9_5
    · exact row_9_6
    · exact row_9_7
    · exact row_10_1
    · exact row_10_2
    · exact row_10_3
    · exact row_10_4
    · exact row_10_5
    · exact row_10_6
    · exact row_10_7
  have p2 : PF b1 b2 1 * (45 * 47 * 49 * 51 * 53) < 10 ^ 21 := by
    exact lt_of_le_of_lt (by unfold PF; gcongr <;> omega) small
  simp only [check2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr p2, false_or] at a2
  have a3 : check3 b1 b2 b3 = true := by
    exact List.all_eq_true.mp a2 b3 (List.mem_range'_1.mpr ⟨h3, by omega⟩)
  simp only [check3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a3
  exact a3

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 b2 b3 p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (hp1 : p1.Prime) (lp1 : 45 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hp5 : p5.Prime) (lp5 : p4 + 2 ≤ p5) (he5 : 0 < e5)
    (hlt : PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21)
    (hw : (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hd : ∀ d ∈ (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, d.Deficient) : False := by
  let A := PF b1 b2 b3
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have sp5 : p5 ≤ p5 ^ e5 := Nat.le_self_pow he5.ne' _
  have small : PF b1 b2 b3 * (45 * 47 * 49 * 51 * 53) < 10 ^ 21 := by
    change A * (45 * 47 * 49 * 51 * 53) < 10 ^ 21
    rw [show A * (45 * 47 * 49 * 51 * 53) = A * 45 * 47 * 49 * 51 * 53 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 h2 h3 small
  obtain ⟨s₁, s₂, s₃⟩ := of_decide_eq_true hbase
  have base := good_prefix s₁ s₂ s₃
  have startLE := P0_le (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have le0 : 46053 ≤ A := startLE
  have da0 : 46053 ∣ A := startDiv
  have ha : 46053 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 b2 b3 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cap1 : A * p1 ^ 5 < 10 ^ 21 := by
    rw [show A * p1 ^ 5 = A * p1 * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval1 := grow (show 46053 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega)
    (size_ok (QB := 1851) cap1 le0 (by norm_num) (by norm_num)) e1
  have le1 : 46053 * 45 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 46053 ∣ A * p1 ^ e1 := da0.mul_right _
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cap2 : A * p1 ^ e1 * p2 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 4 = A * p1 ^ e1 * p2 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval2 := grow (show 46053 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega)
    (size_ok (QB := 4687) cap2 le1 (by norm_num) (by norm_num)) e2
  have le2 : 2072385 * 47 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 46053 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 3 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval3 := grow (show 46053 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega)
    (size_ok (QB := 21735) cap3 le2 (by norm_num) (by norm_num)) e3
  have le3 : 97402095 * 49 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 46053 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have cap4 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 * p4 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have interval4 := grow (show 46053 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
    interval3.1 interval3.2 hp4 cp4 (by omega)
    (size_ok (QB := 457739) cap4 le3 (by norm_num) (by norm_num)) e4
  have le4 : 4772702655 * 51 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    Nat.mul_le_mul le3 (by omega)
  have da4 : 46053 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := da3.mul_right _
  have cp5 : ¬ p5 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega)))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) ((((((dvd_refl A).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 = A * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p3 ^ e3))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p4 ^ e4))
      have pos := lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p5 ^ e5))
      exact pos
    · have carried1 := carry (e := e1) hp1 cp1 (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have carried2 := carry (e := e2) hp2 cp2 carried1.1 carried1.2
      have carried3 := carry (e := e3) hp3 cp3 carried2.1 carried2.2
      have carried4 := carry (e := e4) hp4 cp4 carried3.1 carried3.2
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      have valid2 := residue_mul (e := e2) hp2 cp2 (by omega) valid1
      have valid3 := residue_mul (e := e3) hp3 cp3 (by omega) valid2
      have valid4 := residue_mul (e := e4) hp4 cp4 (by omega) valid3
      exact hw.2 (finish (show 46053 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 by omega) da4
        interval4.1 interval4.2 hp5 cp5 (by omega) he5
        carried4.1 carried4.2 hg valid4 hw.1 hd)
  · have tail : tailC 4 45 A (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1, cp1, he1,
        p2, e2, hp2, lp2, cp2, he2,
        p3, e3, hp3, lp3, cp3, he3,
        p4, e4, hp4, lp4, cp4, he4,
        p5, e5, rfl, hp5, lp5, cp5, he5, interval4.1, interval4.2⟩
    exact hw.2 (gBB_sound 4 45 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)


end At43

end OddWeirdRw2307

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H3_R1_H2_R1.H2]
  intro xs ys hm _
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨xx, xs⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, hb1⟩, ⟨-, rfl, hb2⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨⟨p6, e6⟩, ⟨yx, ys⟩⟩⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨lp1, -, hp1, -, he1, lp2, -, hp2, -, he2, lp3, -, hp3, -, he3, lp4, -, hp4, -, he4, lp5, -, hp5, -, he5, lp6, -, hp6, -, he6, -⟩ := ht
  have heq : (([(3, 2), (7, b1), (17, b2)] ++
      [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5), (p6, e6)] : List (ℕ × ℕ)).map fun (a, b) => a ^ b).prod =
      3 ^ 2 * 7 ^ b1 * 17 ^ b2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 * p6 ^ e6 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [heq]
  intro hlt hw hd
  have hu := OddWeirdRw2307.At31.first_lt hp1 lp1 he1 hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hp6 lp6 he6 hw.1
  by_cases h31 : p1 = 31
  · subst p1
    exact OddWeirdRw2307.At31.closeBranch hb1 hb2 he1
      hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hp6 lp6 he6 hlt hw hd
  by_cases h37 : p1 = 37
  · subst p1
    exact OddWeirdRw2307.At37.closeBranch hb1 hb2 he1
      hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hp6 lp6 he6 hlt hw hd
  by_cases h41 : p1 = 41
  · subst p1
    exact OddWeirdRw2307.At41.closeBranch hb1 hb2 he1
      hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hp6 lp6 he6 hlt hw hd
  by_cases h43 : p1 = 43
  · subst p1
    exact OddWeirdRw2307.At43.closeBranch hb1 hb2 he1
      hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4 hp5 lp5 he5 hp6 lp6 he6 hlt hw hd
  interval_cases p1 <;> first | omega | norm_num at hp1


