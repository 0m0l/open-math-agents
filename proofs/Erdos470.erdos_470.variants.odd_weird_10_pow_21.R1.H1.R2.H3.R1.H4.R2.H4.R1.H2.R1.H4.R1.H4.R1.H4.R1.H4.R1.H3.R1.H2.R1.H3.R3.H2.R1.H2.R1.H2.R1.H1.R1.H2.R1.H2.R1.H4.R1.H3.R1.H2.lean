import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1

import Mathlib

/-!
# Erdős 470, odd weird numbers below 10^21: branch (3^2, 7^1, 19+, 23+, 29+, 31+, 53+) with 2 free primes ≥ 55

Proof via divisor subset-sum interval extension, a single `baseOK` check on
`3^2 * 7 * 19 * 23 = 27531` lifted inductively along powers of `19` and `23`,
and a kernel-verified `gtest` / `gBB 1 59` check across all valid exponent tuples.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.lean (via LTS Wiki)
-- Divisor interval engine, complement/tail lemmas, and `gBB_sound` adapted from OddWeirdDual4004 (@seionwon).
-/

namespace OddWeirdH2_55_2

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 19) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 14, 15, 18]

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
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 14 => 1
  | 15 => 2
  | 18 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 27531 % x = 0 ∧ x < 27531 := by decide

private lemma shift_ok : ∀ b, b < 19 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 27531 ∣ B) (hB : 27531 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 27531 ≤ A) (hP0 : 27531 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 19 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 19) q
  have hml := Nat.mod_lt (t - 19) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 19 ≤ a ∧ a ≤ 3 * q + 18 ∧
      (b < 19 → bad b = false) ∧ q * b + 19 ≤ t := by
    by_cases hbad : (t - 19) / q < 19 ∧ bad ((t - 19) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 19) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 19) / q) ≤ q * ((t - 19) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 19) / q - shf ((t - 19) / q)) =
          q * ((t - 19) / q) - q * shf ((t - 19) / q) := Nat.mul_sub _ _ _
      exact ⟨19 + (t - 19) % q + q * shf ((t - 19) / q), (t - 19) / q - shf ((t - 19) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨19 + (t - 19) % q, (t - 19) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 19) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 19 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 19 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 27531 ≤ A) (hP0 : 27531 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1813/1000 -/

-- The same lower estimate for the divisor sum already permits growth at 29.

private lemma grow' {A q : ℕ} (hA : 27531 ≤ A) (hP0 : 27531 ∣ A) (hP : PP A)
    (hr : 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1813 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1813 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 29 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 27531 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1813 * A) = 1813 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1813 * (A * q ^ e) = (1813 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 27531 ≤ A) (hP0 : 27531 ∣ A) (hP : PP A)
    (hr : 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q) (hs : 4 * q + 46 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1813 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 46 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 46 ≤ A := by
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
  (decide (S < P + 38) ||
    containedB [(19, S - P - 19)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1813 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1813 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (nle (3 * min cap ((2 * A - 1) / d) + 37 + A) (S) &&
    ((nle 19 (S % d) && nle d (lo * (S % d))) || (holes.all (fun h => nle (S) (h) || nne ((S - h) % d) 0 || nlt ((S - h) / d) (lo) ||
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
      (nlt 18 (S * (q + 1) % (q * d - S)) && scanPairs cap S d top n (q + 2))

private def checkPair (k start cap S A : ℕ) : Bool :=
  neq k 0 && nlt cap (start * start * start) && nle (3 * cap + 37 + A) S &&
    scanPairs cap S (2 * A - S) ((2 * A + S) / (2 * A - S)) 100000 start

private lemma scanPairs_ok {cap S d top q : ℕ} (hq : q % 2 = 1) (he : q ≤ top)
    (hs : q * q ≤ cap) :
    ∀ n p, p % 2 = 1 → p ≤ q → scanPairs cap S d top n p = true →
      18 < S * (q + 1) % (q * d - S) := by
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
    (hcap : cap < lo * lo) (hsize : 3 * cap + 37 + A ≤ S)
    (hrem : 18 < S % (2 * A - S)) : leafOK lo cap S A = true := by
  unfold leafOK leafD
  simp only [Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, neq_eq, nne_eq,
    decide_eq_true_eq, beq_iff_eq]
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · have := min_le_left cap ((2 * A - 1) / (2 * A - S))
    omega
  · rw [List.all_eq_true]
    intro h hh
    have hh59 : h ≤ 18 := by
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
    have hmul : 3 * cap + 37 ≤ (3 * cap + 37) * q := Nat.le_mul_of_pos_right _ (by omega)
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
      PP A ∧ 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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
    (he : S / d + 1 = r) (hu : 19 ≤ S % d) (hu' : d ≤ lo * (S % d)) :
    2 * (A * r^f) + 19 ≤ S * sigmaPE r f := by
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
      _ ≤ r * (2 * (A * r^t) + 19) := by
        rw [Nat.mul_add]
        have heq : 2 * (A * (r^t * r)) = r * (2 * (A * r^t)) := by ring
        omega
      _ ≤ r * (S * sigmaPE r t) := h
      _ ≤ S * (1 + r * sigmaPE r t) := by
        rw [Nat.mul_add S, Nat.mul_left_comm r S]
        omega

private lemma bad_above {u : ℕ} (hu : 19 ≤ u) : bad u = false := by
  have ht : holes.all (fun z => decide (z < 19)) = true := by decide +kernel
  cases hf : bad u
  · rfl
  have hm : u ∈ holes := List.contains_iff_mem.mp hf
  have hz : u < 19 := of_decide_eq_true (List.all_eq_true.mp ht u hm)
  omega

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 37 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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


private def PF (b2 b3 : ℕ) : ℕ := 3 ^ 2 * 7 ^ 1 * 19 ^ b2 * 23 ^ b3

private def SF (b2 b3 : ℕ) : ℕ := sigmaPE 3 2 * sigmaPE 7 1 * sigmaPE 19 b2 * sigmaPE 23 b3

private lemma sigPF (b2 b3 : ℕ) : ∑ d ∈ (PF b2 b3).divisors, d = SF b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 2 * 7 ^ 1 * 19 ^ b2) (q := 23) (by norm_num)
      (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num)
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num)))
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 2 * 7 ^ 1) (q := 19) (by norm_num)
      (ndvd_mul2 (by norm_num)
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
        (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 2) (q := 7) (by norm_num)
      (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) 1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b2 b3 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b2 b3 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq
    (ndvd_pow hq (by norm_num) (by omega))
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq (by norm_num) (by omega)))
    (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    27531 ≤ PF b2 b3 := by
  unfold PF
  calc (27531 : ℕ) = 3 ^ 2 * 7 ^ 1 * 19 ^ 1 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ 2 * 7 ^ 1 * 19 ^ b2 * 23 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    27531 ∣ PF b2 b3 := by
  unfold PF
  rw [show (27531 : ℕ) = 3 ^ 2 * 7 ^ 1 * 19 ^ 1 * 23 ^ 1 by norm_num]
  exact mul_dvd_mul (mul_dvd_mul (dvd_refl _)
      (pow_dvd_pow 19 hb2)) (pow_dvd_pow 23 hb3)

private lemma baseB11 : baseOK 27531 49920 [(3, 2), (7, 1), (19, 1), (23, 1)] = true := by
  decide +kernel

private lemma pp_extend_ins {S : Finset ℕ} {M x : ℕ} (hx : x ∉ S)
    (hcov : ∀ t, 19 ≤ t → t ≤ M → ∃ U ⊆ S, ∑ d ∈ U, d = t)
    (hgap : x + 18 ≤ M) :
    ∀ t, 19 ≤ t → t ≤ M + x → ∃ U ⊆ insert x S, ∑ d ∈ U, d = t := by
  intro t ht1 ht2
  by_cases htm : t ≤ M
  · obtain ⟨U, hU, hs⟩ := hcov t ht1 htm
    exact ⟨U, hU.trans (Finset.subset_insert x S), hs⟩
  · obtain ⟨U, hU, hs⟩ := hcov (t - x) (by omega) (by omega)
    have hnx : x ∉ U := fun h => hx (hU h)
    refine ⟨insert x U, Finset.insert_subset_insert x hU, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private lemma pp_extend_list {S : Finset ℕ} :
    ∀ (xs : List ℕ) (M : ℕ),
      (∀ t, 19 ≤ t → t ≤ M → ∃ U ⊆ S, ∑ d ∈ U, d = t) →
      xs.Nodup →
      (∀ x ∈ xs, x ∉ S) →
      (∀ (x : ℕ) (i : ℕ), xs[i]? = some x → x + 18 ≤ M + (xs.take i).sum) →
      ∀ t, 19 ≤ t → t ≤ M + xs.sum → ∃ U ⊆ S ∪ xs.toFinset, ∑ d ∈ U, d = t
  | [], M, hcov, _, _, _, t, ht1, ht2 => by
    obtain ⟨U, hU, hs⟩ := hcov t ht1 (by simpa using ht2)
    exact ⟨U, by simpa using hU, hs⟩
  | x :: xs, M, hcov, hnd, hdisj, hgap, t, ht1, ht2 => by
    obtain ⟨hxnd, hnd'⟩ := List.nodup_cons.mp hnd
    have hxS : x ∉ S := hdisj x (List.mem_cons_self ..)
    have hg0 : x + 18 ≤ M := by simpa using hgap x 0 rfl
    have hcov1 := pp_extend_ins hxS hcov hg0
    have hrec := pp_extend_list (S := insert x S) xs (M + x) hcov1 hnd'
      (fun y hy => by
        intro hym
        rcases Finset.mem_insert.mp hym with rfl | hyS
        · exact hxnd hy
        · exact hdisj y (List.mem_cons_of_mem x hy) hyS)
      (fun y i hi => by
        have := hgap y (i + 1) (by simpa using hi)
        simp only [List.take_succ_cons, List.sum_cons] at this
        omega)
      t ht1 (by simp only [List.sum_cons] at ht2; omega)
    obtain ⟨U, hU, hs⟩ := hrec
    refine ⟨U, ?_, hs⟩
    intro z hz
    have hz' := hU hz
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hz' ⊢
    tauto

set_option maxHeartbeats 800000 in
private lemma pp_step_pq {p q a c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h19p : 19 ≤ p) (hp23 : p ≤ 23) (h19q : 19 ≤ q) (hq23 : q ≤ 23)
    (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hP : PP (63 * p ^ a * q ^ c))
    (hr : 1813 * (63 * p ^ a * q ^ c) ≤ 1000 * ∑ d ∈ (63 * p ^ a * q ^ c).divisors, d) :
    PP (63 * p ^ (a + 1) * q ^ c) ∧
    1813 * (63 * p ^ (a + 1) * q ^ c) ≤ 1000 * ∑ d ∈ (63 * p ^ (a + 1) * q ^ c).divisors, d := by
  let B := 63 * p ^ a * q ^ c
  let SB := ∑ d ∈ B.divisors, d
  have hBp : 63 * p ^ (a + 1) * q ^ c = B * p := by dsimp [B]; rw [pow_succ]; ring
  rw [hBp]
  have hqB : ¬ q ∣ 63 := by
    intro h
    rcases (Nat.Prime.dvd_mul hq).mp (show q ∣ 3 ^ 2 * 7 by exact h) with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h1); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1; omega
  have hp63 : ¬ p ∣ 63 := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 3 ^ 2 * 7 by exact h) with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h1); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h1; omega
  have hp_ndvd_63q : ¬ p ∣ 63 * q ^ c := ndvd_mul2 hp hp63 (ndvd_pow hp hq hpq)
  have hSB_le : 1813 * B ≤ 1000 * SB := hr
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hpa_ge : 19 ≤ p ^ a := le_trans h19p (Nat.le_self_pow (by omega) p)
  have hqc_ge : 19 ≤ q ^ c := le_trans h19q (Nat.le_self_pow (by omega) q)
  have hB_ge : 27531 ≤ B := by
    have hpr : ∀ x, 19 ≤ x → x ≤ 23 → x.Prime → x = 19 ∨ x = 23 := by
      intro x hx1 hx2 hx
      interval_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; norm_num at hx)
    have hpq_ge : 437 ≤ p * q := by
      rcases hpr p h19p hp23 hp with rfl | rfl <;>
        rcases hpr q h19q hq23 hq with rfl | rfl <;>
        first | exact absurd rfl hpq | norm_num
    have h1 : 437 ≤ p ^ a * q ^ c :=
      le_trans hpq_ge (Nat.mul_le_mul (Nat.le_self_pow (by omega) p) (Nat.le_self_pow (by omega) q))
    dsimp [B]; rw [mul_assoc]; omega
  have hM0_ge : 813 * B ≤ 1000 * (SB - B - 19) + 19000 := by
    have : B ≤ SB := by have := sum_div_split hB_pos; omega
    omega
  have hpa_ndvd_B : ¬ p ^ (a + 1) ∣ B := by
    intro hdv
    have hdv' : p ^ (a + 1) ∣ p ^ a * (63 * q ^ c) := by
      have : B = p ^ a * (63 * q ^ c) := by dsimp [B]; ring
      rw [← this]; exact hdv
    rw [pow_succ] at hdv'
    exact hp_ndvd_63q ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp hdv')
  have hndvd_B : ∀ x ∈ B.properDivisors, x < B ∧ ¬ p ^ (a + 1) ∣ x := by
    intro x hx
    have hxB := Nat.mem_properDivisors.mp hx
    exact ⟨hxB.2, fun hdiv => hpa_ndvd_B (hdiv.trans hxB.1)⟩
  have hdvd_elem : ∀ j ≤ c, ∀ d ∈ ([1, 3, 7, 9, 21, 63] : List ℕ),
      d * (p ^ (a + 1) * q ^ j) ∣ B * p := by
    intro j hj d hd
    have hd63 : d ∣ 63 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hqc : q ^ j ∣ q ^ c := pow_dvd_pow q hj
    have heq : B * p = 63 * (p ^ (a + 1) * q ^ c) := by dsimp [B]; rw [pow_succ]; ring
    rw [heq]
    exact mul_dvd_mul hd63 (mul_dvd_mul (dvd_refl _) hqc)
  have hsig_Bp : ∑ d ∈ (B * p).divisors, d = SB + p ^ (a + 1) * (104 * sigmaPE q c) := by
    have h1 : B = (63 * q ^ c) * p ^ a := by dsimp [B]; ring
    have h2 : B * p = (63 * q ^ c) * p ^ (a + 1) := by dsimp [B]; rw [pow_succ]; ring
    have hσC : ∑ d ∈ (63 * q ^ c).divisors, d = 104 * sigmaPE q c := by
      rw [sig_mul_pow hq hqB c]
      have : ∑ d ∈ (63 : ℕ).divisors, d = 104 := by decide +kernel
      rw [this]
    have hSB' : SB = 104 * sigmaPE q c * sigmaPE p a := by
      dsimp [SB]; rw [h1, sig_mul_pow hp hp_ndvd_63q a, hσC]
    rw [h2, sig_mul_pow hp hp_ndvd_63q (a + 1), hσC, hSB', sigmaPE]
    ring
  have hratio_Bp : 1813 * (B * p) ≤ 1000 * ∑ d ∈ (B * p).divisors, d := by
    have h1 : B = (63 * q ^ c) * p ^ a := by dsimp [B]; ring
    have h2 : B * p = (63 * q ^ c) * p ^ (a + 1) := by dsimp [B]; rw [pow_succ]; ring
    have hSB' : SB = (∑ d ∈ (63 * q ^ c).divisors, d) * sigmaPE p a := by
      dsimp [SB]; rw [h1, sig_mul_pow hp hp_ndvd_63q a]
    have hSBP' : ∑ d ∈ (B * p).divisors, d = (∑ d ∈ (63 * q ^ c).divisors, d) * sigmaPE p (a + 1) := by
      rw [h2, sig_mul_pow hp hp_ndvd_63q (a + 1)]
    have hsig_ge : p * sigmaPE p a ≤ sigmaPE p (a + 1) := by rw [sigmaPE_succ_eq]; omega
    rw [hSBP']
    calc 1813 * (B * p) = (1813 * B) * p := by ring
      _ ≤ (1000 * SB) * p := Nat.mul_le_mul_right p hSB_le
      _ = 1000 * ((∑ d ∈ (63 * q ^ c).divisors, d) * (p * sigmaPE p a)) := by rw [hSB']; ring
      _ ≤ 1000 * ((∑ d ∈ (63 * q ^ c).divisors, d) * sigmaPE p (a + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsig_ge)
  have hqd_absurd : ∀ (d j m : ℕ), j < m → m ≤ c → d ∈ ([1, 3, 7, 9, 21, 63] : List ℕ) →
      ∀ e, e * q ^ m = d * q ^ j → False := by
    intro d j m hjm _ hd e heq
    have hdiv : q ^ (j + 1) ∣ d * q ^ j :=
      (pow_dvd_pow q (by omega : j + 1 ≤ m)).trans (by rw [← heq]; exact dvd_mul_left _ _)
    rw [pow_succ'] at hdiv
    have hqd : q ∣ d := (Nat.mul_dvd_mul_iff_right (pow_pos hq.pos j)).mp hdiv
    have hd63 : d ∣ 63 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact hqB (hqd.trans hd63)
  have hblocks : ∀ m ≤ c, ∃ S ⊆ (B * p).properDivisors,
      (∀ x ∈ S, (x < B ∧ ¬ p ^ (a + 1) ∣ x) ∨ ∃ j < m, ∃ d ∈ ([1, 3, 7, 9, 21, 63] : List ℕ), x = d * (p ^ (a + 1) * q ^ j)) ∧
      (∀ t, 19 ≤ t → t ≤ (SB - B - 19) + 104 * p ^ (a + 1) * sigmaPE q m - 104 * p ^ (a + 1) * q ^ m →
        ∃ U ⊆ S, ∑ d ∈ U, d = t) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨B.properDivisors, ?_, fun x hx => Or.inl (hndvd_B x hx), ?_⟩
      · intro x hx
        have h' := Nat.mem_properDivisors.mp hx
        exact Nat.mem_properDivisors.mpr ⟨h'.1.trans (dvd_mul_right B p), lt_of_lt_of_le h'.2 (Nat.le_mul_of_pos_right B hp.pos)⟩
      · intro t ht1 ht2
        have hsp : sigmaPE q 0 = 1 := rfl
        rw [hsp, pow_zero, mul_one, Nat.add_sub_cancel] at ht2
        have hB_le_S : B + 19 ≤ SB := by omega
        exact hP t ht1 (by change t + 19 + B ≤ SB; omega)
    | succ m ihm =>
      obtain ⟨S, hS, hSprop, hScov⟩ := ihm (by omega)
      have hsc_lt : ∀ d ∈ ([1, 3, 7, 9, 21, 63] : List ℕ),
          d * (p ^ (a + 1) * q ^ m) < B * p := by
        intro d hd
        have hd63 : d ≤ 63 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
        have hqlt : q ^ m < q ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
        have hbp : B * p = 63 * (p ^ (a + 1) * q ^ c) := by dsimp [B]; rw [pow_succ]; ring
        rw [hbp]
        calc d * (p ^ (a + 1) * q ^ m) ≤ 63 * (p ^ (a + 1) * q ^ m) := Nat.mul_le_mul_right _ hd63
          _ < 63 * (p ^ (a + 1) * q ^ c) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hqlt (pow_pos hp.pos _)) (by norm_num)
      have hscale_m : 22 * (p ^ (a + 1) * q ^ m) + 18 ≤ SB - B - 19 := by
        have hq_pow : q ^ (m + 1) ≤ q ^ c := Nat.pow_le_pow_right (by omega) hm
        have h1 : p ^ (a + 1) * q ^ m * q ≤ p ^ a * q ^ c * p := by
          calc p ^ (a + 1) * q ^ m * q = p ^ a * q ^ (m + 1) * p := by rw [pow_succ p, pow_succ q]; ring
            _ ≤ p ^ a * q ^ c * p := by gcongr
        have h2 : 22 * (p ^ (a + 1) * q ^ m) * q ≤ 506 * (p ^ a * q ^ c) := by
          calc 22 * (p ^ (a + 1) * q ^ m) * q = 22 * (p ^ (a + 1) * q ^ m * q) := by ring
            _ ≤ 22 * (p ^ a * q ^ c * p) := Nat.mul_le_mul_left _ h1
            _ = (22 * p) * (p ^ a * q ^ c) := by ring
            _ ≤ 506 * (p ^ a * q ^ c) := Nat.mul_le_mul_right _ (by omega)
        have h4 : 1000 * q * (22 * (p ^ (a + 1) * q ^ m) + 18) ≤ 1000 * q * (SB - B - 19) := by
          have k1 : 1000 * q * (22 * (p ^ (a + 1) * q ^ m)) ≤ 506000 * (p ^ a * q ^ c) := by
            calc 1000 * q * (22 * (p ^ (a + 1) * q ^ m))
                = 1000 * (22 * (p ^ (a + 1) * q ^ m) * q) := by ring
              _ ≤ 1000 * (506 * (p ^ a * q ^ c)) := Nat.mul_le_mul_left 1000 h2
              _ = 506000 * (p ^ a * q ^ c) := by ring
          have k3 : q * (813 * B) ≤ q * (1000 * (SB - B - 19) + 19000) := Nat.mul_le_mul_left q hM0_ge
          have k4 : 813 * (63 * q) * (p ^ a * q ^ c) = q * (813 * B) := by dsimp [B]; ring
          have k5 : 973000 * (p ^ a * q ^ c) ≤ 813 * (63 * q) * (p ^ a * q ^ c) :=
            Nat.mul_le_mul_right _ (by omega)
          have k6 : 37000 * q ≤ 467000 * (p ^ a * q ^ c) := by
            have hX : 19 ≤ p ^ a * q ^ c := by
              have := Nat.mul_le_mul hpa_ge hqc_ge; omega
            have h1 : 37000 * q ≤ 37000 * 23 := Nat.mul_le_mul_left 37000 hq23
            have h2' : 467000 * 19 ≤ 467000 * (p ^ a * q ^ c) := Nat.mul_le_mul_left 467000 hX
            omega
          have kL : 1000 * q * (22 * (p ^ (a + 1) * q ^ m) + 18) =
              1000 * q * (22 * (p ^ (a + 1) * q ^ m)) + 18000 * q := by ring
          have kR : q * (1000 * (SB - B - 19) + 19000) =
              1000 * q * (SB - B - 19) + 19000 * q := by ring
          rw [kL]; rw [kR] at k3
          omega
        exact Nat.le_of_mul_le_mul_left h4 (by omega)
      have hM_mono : SB - B - 19 ≤ (SB - B - 19) + 104 * p ^ (a + 1) * sigmaPE q m - 104 * p ^ (a + 1) * q ^ m := by
        have := Nat.mul_le_mul_left (104 * p ^ (a + 1)) (sigmaPE_ge_pow q m)
        omega
      let M_m := (SB - B - 19) + 104 * p ^ (a + 1) * sigmaPE q m - 104 * p ^ (a + 1) * q ^ m
      let sc := p ^ (a + 1) * q ^ m
      let blk := [1 * sc, 3 * sc, 7 * sc, 9 * sc, 21 * sc, 63 * sc]
      have hsc_pos : 0 < sc := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
      have hblk_mem : ∀ x ∈ blk, ∃ d ∈ ([1, 3, 7, 9, 21, 63] : List ℕ), x = d * sc := by
        intro x hx
        simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, by simp, rfl⟩
        · exact ⟨3, by simp, rfl⟩
        · exact ⟨7, by simp, rfl⟩
        · exact ⟨9, by simp, rfl⟩
        · exact ⟨21, by simp, rfl⟩
        · exact ⟨63, by simp, rfl⟩
      have hdisj_blk : ∀ x ∈ blk, x ∉ S := by
        intro x hx hxS
        obtain ⟨e, _, rfl⟩ := hblk_mem x hx
        rcases hSprop (e * sc) hxS with ⟨_, hnd⟩ | ⟨j, hjm, d, hd, hxeq⟩
        · exact hnd (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
        · exact hqd_absurd d j m hjm (by omega) hd e
            (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by dsimp [sc] at hxeq; linarith))
      refine ⟨S ∪ blk.toFinset, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hS hx
        · obtain ⟨d, hd, rfl⟩ := hblk_mem x (List.mem_toFinset.mp hx)
          exact Nat.mem_properDivisors.mpr ⟨hdvd_elem m (by omega) d hd, hsc_lt d hd⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases hSprop x hx with h | ⟨j, hj, d, hd, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨j, by omega, d, hd, rfl⟩
        · obtain ⟨d, hd, rfl⟩ := hblk_mem x (List.mem_toFinset.mp hx)
          exact Or.inr ⟨m, by omega, d, hd, rfl⟩
      · have htarget : M_m + blk.sum =
            (SB - B - 19) + 104 * p ^ (a + 1) * sigmaPE q (m + 1) - 104 * p ^ (a + 1) * q ^ (m + 1) := by
          have hbs : blk.sum = 104 * sc := by dsimp [blk]; ring
          have hsig : sigmaPE q (m + 1) = sigmaPE q m + q ^ (m + 1) := rfl
          have hsub : 104 * p ^ (a + 1) * q ^ m ≤ 104 * p ^ (a + 1) * sigmaPE q m := by
            rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sigmaPE_ge_pow q m))
          have hadd : 104 * p ^ (a + 1) * (sigmaPE q m + q ^ (m + 1)) =
              104 * p ^ (a + 1) * sigmaPE q m + 104 * p ^ (a + 1) * q ^ (m + 1) := by ring
          have hsc_m : 104 * sc = 104 * p ^ (a + 1) * q ^ m := by dsimp [sc]; ring
          dsimp only [M_m]
          rw [hbs, hsc_m, hsig, hadd]
          omega
        intro t ht1 ht2
        rw [← htarget] at ht2
        have hnd_blk : blk.Nodup := by
          simp only [blk, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            and_true, not_or, not_false_eq_true]
          refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega⟩,
            ⟨by omega, by omega⟩,
            by omega⟩
        have hgap_blk : ∀ (x i : ℕ), blk[i]? = some x → x + 18 ≤ M_m + (blk.take i).sum := by
          intro x i hi
          have hsm : 22 * sc + 18 ≤ M_m := by omega
          match i with
          | 0 => simp [blk] at hi; subst hi; simp; omega
          | 1 => simp [blk] at hi; subst hi; rw [show (blk.take 1).sum = 1 * sc by simp only [blk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
          | 2 => simp [blk] at hi; subst hi; rw [show (blk.take 2).sum = 4 * sc by simp only [blk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
          | 3 => simp [blk] at hi; subst hi; rw [show (blk.take 3).sum = 11 * sc by simp only [blk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
          | 4 => simp [blk] at hi; subst hi; rw [show (blk.take 4).sum = 20 * sc by simp only [blk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
          | 5 => simp [blk] at hi; subst hi; rw [show (blk.take 5).sum = 41 * sc by simp only [blk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
          | i + 6 => simp [blk] at hi
        exact pp_extend_list blk M_m hScov hnd_blk hdisj_blk hgap_blk t ht1 ht2
  obtain ⟨S, hS, hSprop, hScov⟩ := hblocks c le_rfl
  let M_c := (SB - B - 19) + 104 * p ^ (a + 1) * sigmaPE q c - 104 * p ^ (a + 1) * q ^ c
  let sc := p ^ (a + 1) * q ^ c
  let finBlk := [1 * sc, 3 * sc, 7 * sc, 9 * sc, 21 * sc, B]
  have hsc_pos : 0 < sc := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hM_c_ge : (SB - B - 19) + 104 * (p ^ (a + 1) * q ^ (c - 1)) ≤ M_c := by
    have hc_eq : c = (c - 1) + 1 := by omega
    have hsig_eq : sigmaPE q c = sigmaPE q (c - 1) + q ^ c := by
      calc sigmaPE q c = sigmaPE q ((c - 1) + 1) := by rw [← hc_eq]
        _ = sigmaPE q (c - 1) + q ^ ((c - 1) + 1) := rfl
        _ = sigmaPE q (c - 1) + q ^ c := by rw [← hc_eq]
    have hge' : 104 * p ^ (a + 1) * q ^ (c - 1) ≤ 104 * p ^ (a + 1) * sigmaPE q (c - 1) :=
      Nat.mul_le_mul_left _ (sigmaPE_ge_pow q (c - 1))
    dsimp only [M_c]
    rw [hsig_eq]
    ring_nf at hge' ⊢
    omega
  have h3sc_le : 3 * sc + 18 ≤ M_c := by
    have h1 : q * q ^ (c - 1) = q ^ c := by
      calc q * q ^ (c - 1) = q ^ ((c - 1) + 1) := (pow_succ' q (c - 1)).symm
        _ = q ^ c := by rw [show (c - 1) + 1 = c by omega]
    have h3 : 1000 * q * (3 * sc + 18) ≤ 1000 * q * M_c := by
      have k1 : 1000 * q * (3 * sc) = 3000 * q * p * (p ^ a * q ^ c) := by
        dsimp only [sc]; rw [pow_succ]; ring
      have k2 : 1000 * q * (104 * (p ^ (a + 1) * q ^ (c - 1))) = 104000 * p * (p ^ a * q ^ c) := by
        have hqp : q * (p ^ (a + 1) * q ^ (c - 1)) = p * (p ^ a * q ^ c) :=
          calc q * (p ^ (a + 1) * q ^ (c - 1)) = p ^ (a + 1) * (q * q ^ (c - 1)) := by ring
            _ = p ^ (a + 1) * q ^ c := by rw [h1]
            _ = p * (p ^ a * q ^ c) := by rw [pow_succ]; ring
        calc 1000 * q * (104 * (p ^ (a + 1) * q ^ (c - 1)))
            = 104000 * (q * (p ^ (a + 1) * q ^ (c - 1))) := by ring
          _ = 104000 * p * (p ^ a * q ^ c) := by rw [hqp]; ring
      have k3 : q * (813 * B) = 51219 * q * (p ^ a * q ^ c) := by dsimp [B]; ring
      have k4 : q * (813 * B) ≤ q * (1000 * (SB - B - 19) + 19000) := Nat.mul_le_mul_left q hM0_ge
      have k5 : 1000 * q * ((SB - B - 19) + 104 * (p ^ (a + 1) * q ^ (c - 1))) ≤ 1000 * q * M_c :=
        Nat.mul_le_mul_left _ hM_c_ge
      have k6 : 3000 * q * p + 104000 ≤ 51219 * q + 104000 * p := by
        have h1 : 3000 * q * p ≤ 3000 * (23 * 23) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 3000 (Nat.mul_le_mul hq23 hp23)
        have h2 : 51219 * 19 ≤ 51219 * q := Nat.mul_le_mul_left 51219 h19q
        have h3 : 104000 * 19 ≤ 104000 * p := Nat.mul_le_mul_left 104000 h19p
        omega
      have k7 : 19000 * q + 18000 * q ≤ 104000 * (p ^ a * q ^ c) := by
        have hX_ge : 19 ≤ p ^ a * q ^ c := by
          have := Nat.mul_le_mul hpa_ge hqc_ge; omega
        have h104 : 104000 * 19 ≤ 104000 * (p ^ a * q ^ c) := Nat.mul_le_mul_left 104000 hX_ge
        omega
      have k8 : (3000 * q * p + 104000) * (p ^ a * q ^ c) ≤
          (51219 * q + 104000 * p) * (p ^ a * q ^ c) := Nat.mul_le_mul_right _ k6
      have k4' : 51219 * q * (p ^ a * q ^ c) ≤ 1000 * q * (SB - B - 19) + 19000 * q := by
        calc 51219 * q * (p ^ a * q ^ c) = q * (813 * B) := k3.symm
          _ ≤ q * (1000 * (SB - B - 19) + 19000) := k4
          _ = 1000 * q * (SB - B - 19) + 19000 * q := by ring
      have k5' : 1000 * q * (SB - B - 19) + 104000 * p * (p ^ a * q ^ c) ≤ 1000 * q * M_c := by
        calc 1000 * q * (SB - B - 19) + 104000 * p * (p ^ a * q ^ c)
            = 1000 * q * (SB - B - 19) + 1000 * q * (104 * (p ^ (a + 1) * q ^ (c - 1))) := by rw [k2]
          _ = 1000 * q * ((SB - B - 19) + 104 * (p ^ (a + 1) * q ^ (c - 1))) := by ring
          _ ≤ 1000 * q * M_c := k5
      have kL : 1000 * q * (3 * sc + 18) = 3000 * q * p * (p ^ a * q ^ c) + 18000 * q := by
        calc 1000 * q * (3 * sc + 18) = 1000 * q * (3 * sc) + 18000 * q := by ring
          _ = 3000 * q * p * (p ^ a * q ^ c) + 18000 * q := by rw [k1]
      rw [kL]
      rw [Nat.add_mul, Nat.add_mul] at k8
      omega
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hB_lt_7sc : B < 7 * sc := by
    have h1 : B = 63 * (p ^ a * q ^ c) := by dsimp [B]; ring
    have h2 : 7 * sc = (7 * p) * (p ^ a * q ^ c) := by dsimp [sc]; rw [pow_succ]; ring
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
  have hB_gt_sc : 1 * sc < B := by
    have h1 : B = 63 * (p ^ a * q ^ c) := by dsimp [B]; ring
    have h2 : 1 * sc = p * (p ^ a * q ^ c) := by dsimp [sc]; rw [pow_succ]; ring
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
  have hB_ne : ∀ e ∈ ([1, 3, 7, 9, 21] : List ℕ), B ≠ e * sc := by
    intro e _ heq
    exact hpa_ndvd_B (by rw [heq]; exact Dvd.dvd.mul_left (dvd_mul_right _ _) _)
  have hfin_disj : ∀ x ∈ finBlk, x ∉ S := by
    intro x hx hxS
    simp only [finBlk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hSprop _ hxS with ⟨_, hnd⟩ | ⟨j, hj, d, hd, hxeq⟩
      · exact hnd (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
      · exact hqd_absurd d j c hj le_rfl hd 1 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by dsimp [sc] at hxeq; linarith))
    · rcases hSprop _ hxS with ⟨_, hnd⟩ | ⟨j, hj, d, hd, hxeq⟩
      · exact hnd (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
      · exact hqd_absurd d j c hj le_rfl hd 3 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by dsimp [sc] at hxeq; linarith))
    · rcases hSprop _ hxS with ⟨_, hnd⟩ | ⟨j, hj, d, hd, hxeq⟩
      · exact hnd (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
      · exact hqd_absurd d j c hj le_rfl hd 7 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by dsimp [sc] at hxeq; linarith))
    · rcases hSprop _ hxS with ⟨_, hnd⟩ | ⟨j, hj, d, hd, hxeq⟩
      · exact hnd (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
      · exact hqd_absurd d j c hj le_rfl hd 9 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by dsimp [sc] at hxeq; linarith))
    · rcases hSprop _ hxS with ⟨_, hnd⟩ | ⟨j, hj, d, hd, hxeq⟩
      · exact hnd (Dvd.dvd.mul_left (dvd_mul_right _ _) _)
      · exact hqd_absurd d j c hj le_rfl hd 21 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by dsimp [sc] at hxeq; linarith))
    · rcases hSprop B hxS with ⟨hlt, _⟩ | ⟨j, _, d, _, hxeq⟩
      · exact lt_irrefl B hlt
      · exact hpa_ndvd_B (by rw [hxeq]; exact Dvd.dvd.mul_left (dvd_mul_right _ _) _)
  have hfin_sub : S ∪ finBlk.toFinset ⊆ (B * p).properDivisors := by
    have hbp : B * p = 63 * sc := by dsimp [B, sc]; rw [pow_succ]; ring
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hS hx
    · rw [List.mem_toFinset] at hx
      simp only [finBlk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨hdvd_elem c le_rfl 1 (by simp), by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨hdvd_elem c le_rfl 3 (by simp), by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨hdvd_elem c le_rfl 7 (by simp), by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨hdvd_elem c le_rfl 9 (by simp), by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨hdvd_elem c le_rfl 21 (by simp), by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right B p, lt_mul_of_one_lt_right hB_pos (by omega)⟩
  refine ⟨?_, hratio_Bp⟩
  intro t ht1 ht2
  have htarget : M_c + finBlk.sum = (∑ d ∈ (B * p).divisors, d) - B * p - 19 := by
    have hfb : finBlk.sum = 41 * sc + B := by dsimp [finBlk]; ring
    have hbp : B * p = 63 * sc := by dsimp [B, sc]; rw [pow_succ]; ring
    have hsub : 104 * p ^ (a + 1) * q ^ c ≤ 104 * p ^ (a + 1) * sigmaPE q c := by
      rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sigmaPE_ge_pow q c))
    have hB_le_SB : B ≤ SB := by have := sum_div_split hB_pos; omega
    have hsc_c : 104 * p ^ (a + 1) * q ^ c = 104 * sc := by dsimp [sc]; ring
    have hsub' : 104 * sc ≤ 104 * p ^ (a + 1) * sigmaPE q c := by rwa [← hsc_c]
    have hB_le_S : B + 19 ≤ SB := by omega
    have heq_r : SB + p ^ (a + 1) * (104 * sigmaPE q c) = SB + 104 * p ^ (a + 1) * sigmaPE q c := by ring
    dsimp only [M_c]
    rw [hsig_Bp, heq_r, hfb, hbp, hsc_c]
    omega
  have ht2' : t ≤ M_c + finBlk.sum := by omega
  have hnd_fin : finBlk.Nodup := by
    simp only [finBlk, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true]
    refine ⟨⟨by omega, by omega, by omega, by omega, (hB_ne 1 (by simp)).symm⟩,
      ⟨by omega, by omega, by omega, (hB_ne 3 (by simp)).symm⟩,
      ⟨by omega, by omega, (hB_ne 7 (by simp)).symm⟩,
      ⟨by omega, (hB_ne 9 (by simp)).symm⟩,
      (hB_ne 21 (by simp)).symm⟩
  have hgap_fin : ∀ (x i : ℕ), finBlk[i]? = some x → x + 18 ≤ M_c + (finBlk.take i).sum := by
    intro x i hi
    match i with
    | 0 => simp [finBlk] at hi; subst hi; simp; omega
    | 1 => simp [finBlk] at hi; subst hi; rw [show (finBlk.take 1).sum = 1 * sc by simp only [finBlk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
    | 2 => simp [finBlk] at hi; subst hi; rw [show (finBlk.take 2).sum = 4 * sc by simp only [finBlk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
    | 3 => simp [finBlk] at hi; subst hi; rw [show (finBlk.take 3).sum = 11 * sc by simp only [finBlk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
    | 4 => simp [finBlk] at hi; subst hi; rw [show (finBlk.take 4).sum = 20 * sc by simp only [finBlk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
    | 5 => simp [finBlk] at hi; subst hi; rw [show (finBlk.take 5).sum = 41 * sc by simp only [finBlk, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil]; ring]; omega
    | i + 6 => simp [finBlk] at hi
  obtain ⟨U, hU, hUs⟩ := pp_extend_list finBlk M_c hScov hnd_fin hfin_disj hgap_fin t ht1 ht2'
  exact ⟨U, hU.trans hfin_sub, hUs⟩

private lemma pp_PF {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    PP (PF b2 b3) ∧ 1813 * PF b2 b3 ≤ 1000 * ∑ d ∈ (PF b2 b3).divisors, d := by
  have h11 : PP (PF 1 1) ∧ 1813 * PF 1 1 ≤ 1000 * ∑ d ∈ (PF 1 1).divisors, d :=
    pp_of_baseOK (fs := [(3, 2), (7, 1), (19, 1), (23, 1)]) (sigPF 1 1) baseB11
  have step19 : ∀ a, 1 ≤ a → PP (63 * 19 ^ a * 23 ^ 1) ∧
      1813 * (63 * 19 ^ a * 23 ^ 1) ≤ 1000 * ∑ d ∈ (63 * 19 ^ a * 23 ^ 1).divisors, d := by
    intro a ha
    induction a, ha using Nat.le_induction with
    | base => simpa [PF] using h11
    | succ a ha ih =>
      exact pp_step_pq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ha (le_refl 1) ih.1 ih.2
  have step23 : ∀ c, 1 ≤ c → PP (63 * 23 ^ c * 19 ^ b2) ∧
      1813 * (63 * 23 ^ c * 19 ^ b2) ≤ 1000 * ∑ d ∈ (63 * 23 ^ c * 19 ^ b2).divisors, d := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      have := step19 b2 hb2
      have heq : 63 * 23 ^ 1 * 19 ^ b2 = 63 * 19 ^ b2 * 23 ^ 1 := by ring
      rwa [heq]
    | succ c hc ih =>
      exact pp_step_pq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hc hb2 ih.1 ih.2
  have := step23 b3 hb3
  have heq : PF b2 b3 = 63 * 23 ^ b3 * 19 ^ b2 := by unfold PF; ring
  rwa [heq]
private lemma finish {A r e g : ℕ} (hA : 27531 ≤ A) (hP0 : 27531 ∣ A) (hP : PP A)
    (hr0 : 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 59 ≤ r) (he : 0 < e)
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
  have hP0N : 27531 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 27531 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 27531 ≤ A → 27531 ∣ A → 59 ≤ lo + 2 * k →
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 27531 ≤ A) (hP0 : 27531 ∣ A) (hP : PP A)
    (hr0 : 1813 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 55 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 27531 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 27531 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 27531 ≤ A → 27531 ∣ A → 55 ≤ lo → 59 ≤ lo + 2 * k →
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
    have hAq : 27531 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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


private def check6 (b2 b3 b4 b5 b6 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6 * (59 * 61)) ||
    (gtest (SF b2 b3 * sigmaPE 29 b4 * sigmaPE 31 b5 * sigmaPE 53 b6)
           (PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6) ||
     gBB 1 59 ((10 ^ 21 - 1) / (PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6))
              (SF b2 b3 * sigmaPE 29 b4 * sigmaPE 31 b5 * sigmaPE 53 b6)
              (PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6))

private def check5 (b2 b3 b4 b5 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ 1 * (59 * 61)) ||
    (List.range' 1 5).all (check6 b2 b3 b4 b5)

private def check4 (b2 b3 b4 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b2 b3 * 29 ^ b4 * 31 ^ 1 * 53 ^ 1 * (59 * 61)) ||
    (List.range' 1 6).all (check5 b2 b3 b4)

private def check3 (b2 b3 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b2 b3 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61)) ||
    (List.range' 1 6).all (check4 b2 b3)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_1 : check3 1 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_2 : check3 1 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_3 : check3 1 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_4 : check3 1 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_5 : check3 1 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_6 : check3 1 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_7 : check3 1 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1 : check3 2 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_2 : check3 2 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_3 : check3 2 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_4 : check3 2 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_5 : check3 2 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_6 : check3 2 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_1 : check3 3 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_2 : check3 3 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_3 : check3 3 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_4 : check3 3 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_5 : check3 3 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_1 : check3 4 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_2 : check3 4 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_3 : check3 4 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_4 : check3 4 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_1 : check3 5 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_2 : check3 5 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_3 : check3 5 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_1 : check3 6 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_2 : check3 6 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_1 : check3 7 1 = true := by decide +kernel


set_option maxHeartbeats 1800000 in
private lemma checkedRange {b2 b3 b4 b5 b6 : ℕ}
    (h2 : 1 ≤ b2) (h3 : 1 ≤ b3) (h4 : 1 ≤ b4) (h5 : 1 ≤ b5) (h6 : 1 ≤ b6)
    (small : PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6 * (59 * 61) < 10 ^ 21) :
    gtest (SF b2 b3 * sigmaPE 29 b4 * sigmaPE 31 b5 * sigmaPE 53 b6)
          (PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6) = true ∨
    gBB 1 59 ((10 ^ 21 - 1) / (PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6))
             (SF b2 b3 * sigmaPE 29 b4 * sigmaPE 31 b5 * sigmaPE 53 b6)
             (PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6) = true := by
  have u2 : b2 ≤ 7 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 8 1 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u3 : b3 ≤ 7 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 8 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u4 : b4 ≤ 6 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 1 * 29 ^ 7 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u5 : b5 ≤ 6 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 1 * 29 ^ 1 * 31 ^ 7 * 53 ^ 1 * (59 * 61) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u6 : b6 ≤ 5 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 1 * 29 ^ 1 * 31 ^ 1 * 53 ^ 6 * (59 * 61) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have a3 : check3 b2 b3 = true := by
    interval_cases b2 <;> interval_cases b3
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
    · exfalso; have bad : 10 ^ 21 ≤ PF 2 7 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
    · exfalso; have bad : 10 ^ 21 ≤ PF 3 6 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 3 7 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exfalso; have bad : 10 ^ 21 ≤ PF 4 5 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 4 6 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 4 7 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exfalso; have bad : 10 ^ 21 ≤ PF 5 4 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 5 5 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 5 6 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 5 7 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exact row_6_1
    · exact row_6_2
    · exfalso; have bad : 10 ^ 21 ≤ PF 6 3 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 6 4 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 6 5 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 6 6 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 6 7 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exact row_7_1
    · exfalso; have bad : 10 ^ 21 ≤ PF 7 2 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 7 3 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 7 4 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 7 5 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 7 6 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
    · exfalso; have bad : 10 ^ 21 ≤ PF 7 7 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) := by decide
      exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have p3 : PF b2 b3 * 29 ^ 1 * 31 ^ 1 * 53 ^ 1 * (59 * 61) < 10 ^ 21 :=
    lt_of_le_of_lt (by unfold PF; gcongr <;> omega) small
  simp only [check3, Bool.or_eq_true, decide_eq_true_eq, not_le.mpr p3, false_or] at a3
  have a4 : check4 b2 b3 b4 = true :=
    List.all_eq_true.mp a3 b4 (List.mem_range'_1.mpr ⟨h4, by omega⟩)
  have p4 : PF b2 b3 * 29 ^ b4 * 31 ^ 1 * 53 ^ 1 * (59 * 61) < 10 ^ 21 :=
    lt_of_le_of_lt (by unfold PF; gcongr <;> omega) small
  simp only [check4, Bool.or_eq_true, decide_eq_true_eq, not_le.mpr p4, false_or] at a4
  have a5 : check5 b2 b3 b4 b5 = true :=
    List.all_eq_true.mp a4 b5 (List.mem_range'_1.mpr ⟨h5, by omega⟩)
  have p5 : PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ 1 * (59 * 61) < 10 ^ 21 :=
    lt_of_le_of_lt (by unfold PF; gcongr; norm_num) small
  simp only [check5, Bool.or_eq_true, decide_eq_true_eq, not_le.mpr p5, false_or] at a5
  have a6 : check6 b2 b3 b4 b5 b6 = true :=
    List.all_eq_true.mp a5 b6 (List.mem_range'_1.mpr ⟨h6, by omega⟩)
  simp only [check6, Bool.or_eq_true, decide_eq_true_eq, not_le.mpr small, false_or] at a6
  exact a6

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b2 b3 b4 b5 b6 p1 e1 p2 e2 : ℕ}
    (h2 : 1 ≤ b2) (h3 : 1 ≤ b3) (h4 : 1 ≤ b4) (h5 : 1 ≤ b5) (h6 : 1 ≤ b6)
    (hp1 : p1.Prime) (lp1 : 55 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hlt : PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6 * p1 ^ e1 * p2 ^ e2 < 10 ^ 21)
    (hw : (PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6 * p1 ^ e1 * p2 ^ e2).Weird)
    (hd : ∀ d ∈ (PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6 * p1 ^ e1 * p2 ^ e2).properDivisors, d.Deficient) : False := by
  have lp1' : 59 ≤ p1 := by
    by_contra h
    have hlt59 : p1 < 59 := by omega
    interval_cases p1 <;> norm_num at hp1
  let A := PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6
  change A * p1 ^ e1 * p2 ^ e2 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have small : PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6 * (59 * 61) < 10 ^ 21 := by
    change A * (59 * 61) < 10 ^ 21
    rw [show A * (59 * 61) = A * 59 * 61 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have cert := checkedRange h2 h3 h4 h5 h6 small
  have base := pp_PF h2 h3
  have startLE := P0_le h2 h3
  have startDiv := P0_dvd h2 h3
  have nextPrime3 : ¬ 29 ∣ PF b2 b3 := ndvdPF (by norm_num) (by omega)
  have step3 := grow (show 27531 ≤ PF b2 b3 by omega) startDiv
    base.1 base.2 (by norm_num) nextPrime3 (by omega) (by omega) b4
  have lower3 : 27531 * 29 ≤ PF b2 b3 * 29 ^ b4 :=
    Nat.mul_le_mul startLE (Nat.le_self_pow (show 0 < b4 by omega).ne' _)
  have nextPrime4 : ¬ 31 ∣ PF b2 b3 * 29 ^ b4 :=
    ndvd_mul2 (by norm_num) (ndvdPF (by norm_num) (by omega)) (ndvd_pow (by norm_num) (by norm_num) (by omega))
  have step4 := grow (show 27531 ≤ PF b2 b3 * 29 ^ b4 by omega) (startDiv.mul_right _)
    step3.1 step3.2 (by norm_num) nextPrime4 (by omega) (by omega) b5
  have lower4 : 798399 * 31 ≤ PF b2 b3 * 29 ^ b4 * 31 ^ b5 :=
    Nat.mul_le_mul lower3 (Nat.le_self_pow (show 0 < b5 by omega).ne' _)
  have nextPrime5 : ¬ 53 ∣ PF b2 b3 * 29 ^ b4 * 31 ^ b5 :=
    ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvdPF (by norm_num) (by omega))
      (ndvd_pow (by norm_num) (by norm_num) (by omega)))
      (ndvd_pow (by norm_num) (by norm_num) (by omega))
  have step5 := grow (show 27531 ≤ PF b2 b3 * 29 ^ b4 * 31 ^ b5 by omega)
    ((startDiv.mul_right _).mul_right _)
    step4.1 step4.2 (by norm_num) nextPrime5 (by omega) (by omega) b6
  have lower5 : 24750369 * 53 ≤ PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6 :=
    Nat.mul_le_mul lower4 (Nat.le_self_pow (show 0 < b6 by omega).ne' _)
  have le0 : 1311769557 ≤ A := lower5
  have da0 : 27531 ∣ A := ((startDiv.mul_right _).mul_right _).mul_right _
  have ha : 27531 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b2 b3 * sigmaPE 29 b4 * sigmaPE 31 b5 * sigmaPE 53 b6 := by
    dsimp only [A]
    rw [sig_mul_pow (by norm_num) nextPrime5 b6]
    rw [sig_mul_pow (by norm_num) nextPrime4 b5]
    rw [sig_mul_pow (by norm_num) nextPrime3 b4]
    rw [sigPF]
  rw [← sigma] at cert
  have cp1 : ¬ p1 ∣ A :=
    ndvd_mul2 hp1 (ndvd_mul2 hp1 (ndvd_mul2 hp1 (ndvdPF hp1 (by omega))
      (ndvd_pow hp1 (by norm_num) (by omega)))
      (ndvd_pow hp1 (by norm_num) (by omega)))
      (ndvd_pow hp1 (by norm_num) (by omega))
  have cap1 : A * p1 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ 2 = A * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr; exact le_trans (by omega) sp2) hlt
  have interval1 := grow (show 27531 ≤ A by omega) da0
    step5.1 step5.2 hp1 cp1 (by omega)
    (size_ok (QB := 873115) cap1 le0 (by norm_num) (by norm_num)) e1
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    ndvd_mul2 hp2 (ndvd_mul2 hp2 (ndvd_mul2 hp2 (ndvd_mul2 hp2 (ndvdPF hp2 (by omega))
      (ndvd_pow hp2 (by norm_num) (by omega)))
      (ndvd_pow hp2 (by norm_num) (by omega)))
      (ndvd_pow hp2 (by norm_num) (by omega)))
      (ndvd_pow hp2 hp1 (by omega))
  rcases cert with early | tailOK
  · simp only [gtest, Bool.or_eq_true, Bool.and_eq_true, nle_eq, decide_eq_true_eq] at early
    rcases early with full | ⟨hg, holes⟩
    · refine nd_contra hd (d := A) (((dvd_refl A).mul_right _).mul_right _) ?_ full
      rw [show A * p1 ^ e1 * p2 ^ e2 = A * (p1 ^ e1 * p2 ^ e2) by ring]
      apply lt_mul_of_one_lt_right sa
      have pos : 1 < p1 ^ e1 := by omega
      exact lt_of_lt_of_le pos (Nat.le_mul_of_pos_right _ (by omega : 0 < p2 ^ e2))
    · have carried1 := carry (e := e1) hp1 cp1
        (Nat.gcd_dvd_left (∑ d ∈ A.divisors, d) (2 * A))
        (Nat.gcd_dvd_right _ _)
      have valid1 := residue_mul (e := e1) hp1 cp1 (by omega) holes
      exact hw.2 (finish (le_trans ha (Nat.le_mul_of_pos_right A (pow_pos hp1.pos _))) (da0.mul_right _)
        interval1.1 interval1.2 hp2 cp2 (by omega) he2
        carried1.1 carried1.2 hg valid1 hw.1 hd)
  · have tail : tailC 1 59 A (A * p1 ^ e1 * p2 ^ e2) := by
      simp only [tailC]
      exact ⟨p1, e1, hp1, lp1', cp1, he1,
        p2, e2, rfl, hp2, lp2, cp2, he2, interval1.1, interval1.2⟩
    exact hw.2 (gBB_sound 1 59 _ A _ tailOK tail (Nat.div_le_div_right (Nat.le_sub_one_of_lt hlt))
      ha da0 (by omega) (by omega) (by decide) hw.1 hd)

private theorem localProof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2]
  intro xs ys hm _
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨⟨a5, b5⟩, _ | ⟨⟨a6, b6⟩, ⟨xx, xs⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨-, rfl, hb2⟩, ⟨-, rfl, hb3⟩, ⟨-, rfl, hb4⟩, ⟨-, rfl, hb5⟩, ⟨-, rfl, hb6⟩⟩ := hs
  subst hb0; subst hb1
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, ⟨yx, ys⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨lp1, -, hp1, -, he1, lp2, -, hp2, -, he2, -⟩ := ht
  have heq : (([(3, 2), (7, 1), (19, b2), (23, b3), (29, b4), (31, b5), (53, b6)] ++
      [(p1, e1), (p2, e2)] : List (ℕ × ℕ)).map fun (a, b) => a ^ b).prod =
      PF b2 b3 * 29 ^ b4 * 31 ^ b5 * 53 ^ b6 * p1 ^ e1 * p2 ^ e2 := by
    simp only [PF, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [heq]
  exact closeBranch hb2 hb3 hb4 hb5 hb6 hp1 lp1 he1 hp2 lp2 he2

end OddWeirdH2_55_2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 :=
  OddWeirdH2_55_2.localProof
