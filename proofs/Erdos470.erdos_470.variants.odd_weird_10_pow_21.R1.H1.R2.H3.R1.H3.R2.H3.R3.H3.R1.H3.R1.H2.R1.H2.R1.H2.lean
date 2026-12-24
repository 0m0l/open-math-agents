import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Erdős 470 with initial primes 3, 5, 7, 19

There are 4 remaining primes, starting at 21. The product cutoff yields
separate bounds for the exponents of the fixed primes. Check the initial
subset-sum interval once for each short prefix and use the growth estimate
to reach the final prime. The table of small sums uses divisors of 1995. The last argument uses certified arithmetic.

-- Credit: @seionwon
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Divisor intervals, complement and tail-test lemmas adapted from s199
-- (building on s185, s188 and bdolan02's PRs 235310 and 235023).

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-- The s210 prime-ratio bound is adapted to the 1995 base.

namespace OddWeirdNs968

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

/- ### Subset sums grow along a coprime prime power (threshold 18) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 18 ≤ t → t + 18 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 14, 17]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 7 => [7]
  | 8 => [3, 5]
  | 9 => [1, 3, 5]
  | 10 => [3, 7]
  | 11 => [1, 3, 7]
  | 12 => [5, 7]
  | 13 => [1, 5, 7]
  | 15 => [3, 5, 7]
  | 16 => [1, 3, 5, 7]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 14 => 1
  | 17 => 1
  | _ => 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private lemma rep_ok : ∀ b, b < 18 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 1995 % x = 0 ∧ x < 1995 := by decide

private lemma shift_ok : ∀ b, b < 18 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp hb
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 1995 ∣ B) (hB : 1995 ≤ B) (hb : b < 18) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 1995 ≤ A) (hP0 : 1995 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 35 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 18 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 18) q
  have hml := Nat.mod_lt (t - 18) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 18 ≤ a ∧ a ≤ 3 * q + 17 ∧
      (b < 18 → bad b = false) ∧ q * b + 18 ≤ t := by
    by_cases hbad : (t - 18) / q < 18 ∧ bad ((t - 18) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 18) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 18) / q) ≤ q * ((t - 18) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 18) / q - shf ((t - 18) / q)) =
          q * ((t - 18) / q) - q * shf ((t - 18) / q) := Nat.mul_sub _ _ _
      exact ⟨18 + (t - 18) % q + q * shf ((t - 18) / q), (t - 18) / q - shf ((t - 18) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨18 + (t - 18) % q, (t - 18) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 18) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 18 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 18 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 1995 ≤ A) (hP0 : 1995 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 35 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1924/1000 -/

-- The same lower estimate for the divisor sum already permits growth at 21.
private lemma grow' {A q : ℕ} (hA : 1995 ≤ A) (hP0 : 1995 ∣ A) (hP : PP A)
    (hr : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q)
    (h1 : 3 * q + 35 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1924 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 36 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1924 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 21 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 1995 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1924 * A) = 1924 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1924 * (A * q ^ e) = (1924 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 1995 ≤ A) (hP0 : 1995 ∣ A) (hP : PP A)
    (hr : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 21 ≤ q) (hs : 4 * q + 38 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1924 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 38 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 38 ≤ A := by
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

private lemma finish {A r e g : ℕ} (hA : 1995 ≤ A) (hP0 : 1995 ∣ A) (hP : PP A)
    (hr0 : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 27 ≤ r) (he : 0 < e)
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
  have hP0N : 1995 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 1995 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 18 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · by_cases h1 : 3 * r + 35 + A ≤ ∑ d ∈ A.divisors, d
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
  (decide (S < P + 36) ||
    containedB [(18, S - P - 18)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1924 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1924 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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
  (nle (3 * min cap ((2 * A - 1) / d) + 35 + A) (S) &&
    ((nle 18 (S % d) && nle d (lo * (S % d))) || (holes.all (fun h => nle (S) (h) || nne ((S - h) % d) 0 || nlt ((S - h) / d) (lo) ||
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
      (nlt 17 (S * (q + 1) % (q * d - S)) && scanPairs cap S d top n (q + 2))

private def checkPair (k start cap S A : ℕ) : Bool :=
  neq k 0 && nlt cap (start * start * start) && nle (3 * cap + 35 + A) S &&
    scanPairs cap S (2 * A - S) ((2 * A + S) / (2 * A - S)) 100000 start

private lemma scanPairs_ok {cap S d top q : ℕ} (hq : q % 2 = 1) (he : q ≤ top)
    (hs : q * q ≤ cap) :
    ∀ n p, p % 2 = 1 → p ≤ q → scanPairs cap S d top n p = true →
      17 < S * (q + 1) % (q * d - S) := by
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
    (hcap : cap < lo * lo) (hsize : 3 * cap + 35 + A ≤ S)
    (hrem : 17 < S % (2 * A - S)) : leafOK lo cap S A = true := by
  unfold leafOK leafD
  simp only [Bool.or_eq_true, Bool.and_eq_true, nlt_eq, nle_eq, neq_eq, nne_eq,
    decide_eq_true_eq, beq_iff_eq]
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · have := min_le_left cap ((2 * A - 1) / (2 * A - S))
    omega
  · rw [List.all_eq_true]
    intro h hh
    have hh59 : h ≤ 17 := by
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
    have hmul : 3 * cap + 35 ≤ (3 * cap + 35) * q := Nat.le_mul_of_pos_right _ (by omega)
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


private def segQ (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, q => (sv q || eloop rec j q cap num den 100 q (q + 1)) && segQ rec j cap num den n (q + 2)

private lemma qloop_seg (rec : ℕ → ℕ → ℕ → ℕ → Bool) (j cap num den : ℕ) :
    ∀ n m q, segQ rec j cap num den n q = true →
      qloop rec j m (q + 2 * n) cap num den = true → qloop rec j (m + n) q cap num den = true
  | 0, m, q, _, h => by simpa using h
  | n + 1, m, q, hs, h => by
    simp only [segQ, Bool.and_eq_true] at hs
    have h' := qloop_seg rec j cap num den n m (q + 2) hs.2
      (by rwa [show q + 2 + 2 * n = q + 2 * (n + 1) by ring])
    rw [show m + (n + 1) = (m + n) + 1 by ring, qloop, h', hs.1]
    simp

private lemma seg_one1 {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den q : ℕ}
    (h : eloop rec j q cap num den 100 q (q + 1) = true) : segQ rec j cap num den 1 q = true := by
  simp [segQ, h]

private lemma eloop_cons {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j q cap num den n pw s : ℕ}
    (h1 : (gtest (num * s) (den * pw) || rec (q + 2) (cap / pw) (num * s) (den * pw)) = true)
    (h2 : eloop rec j q cap num den n (pw * q) (1 + q * s) = true) :
    eloop rec j q cap num den (n + 1) pw s = true := by
  rw [eloop, h1, h2]
  simp

private lemma rec_ok {a b : Bool} (h : b = true) : (a || b) = true := by simp [h]

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB, h, Bool.or_true, Bool.or_true]

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 1995 ≤ A → 1995 ∣ A → 27 ≤ lo + 2 * k →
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
    (he : S / d + 1 = r) (hu : 18 ≤ S % d) (hu' : d ≤ lo * (S % d)) :
    2 * (A * r^f) + 18 ≤ S * sigmaPE r f := by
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
      _ ≤ r * (2 * (A * r^t) + 18) := by
        rw [Nat.mul_add]
        have heq : 2 * (A * (r^t * r)) = r * (2 * (A * r^t)) := by ring
        omega
      _ ≤ r * (S * sigmaPE r t) := h
      _ ≤ S * (1 + r * sigmaPE r t) := by
        rw [Nat.mul_add S, Nat.mul_left_comm r S]
        omega

private lemma bad_above {u : ℕ} (hu : 18 ≤ u) : bad u = false := by
  have ht : holes.all (fun z => decide (z < 18)) = true := by decide +kernel
  cases hf : bad u
  · rfl
  have hm : u ∈ holes := List.contains_iff_mem.mp hf
  have hz : u < 18 := of_decide_eq_true (List.all_eq_true.mp ht u hm)
  omega

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 35 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 1995 ≤ A) (hP0 : 1995 ∣ A) (hP : PP A)
    (hr0 : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 1995 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 1995 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 18 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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
    tailC k lo A N → N / A ≤ cap → 1995 ≤ A → 1995 ∣ A → 21 ≤ lo → 27 ≤ lo + 2 * k →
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
    have hAq : 1995 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

private def PF (b1 b2 b3 : ℕ) : ℕ := 3 ^ 1 * 5 ^ b1 * 7 ^ b2 * 19 ^ b3

private def SF (b1 b2 b3 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 5 b1 * sigmaPE 7 b2 * sigmaPE 19 b3

private lemma sigPF (b1 b2 b3 : ℕ) : ∑ d ∈ (PF b1 b2 b3).divisors, d = SF b1 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 5 ^ b1 * 7 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 5 ^ b1) (q := 7) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b1 b2 b3 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    1995 ≤ PF b1 b2 b3 := by
  unfold PF
  calc (1995 : ℕ) = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 5 ^ b1 * 7 ^ b2 * 19 ^ b3 := by gcongr <;> omega

private lemma P0_dvd {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    1995 ∣ PF b1 b2 b3 := by
  unfold PF
  rw [show (1995 : ℕ) = 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 19 ^ 1 by norm_num]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _)
      (pow_dvd_pow 5 hb1)) (pow_dvd_pow 7 hb2)) (pow_dvd_pow 19 hb3)


/- Increasing an exponent in the prime prefix.

A short list of divisors gives sufficient width for adding all other
proper divisors one at a time. When A = b*c is multiplied by p, a
proper divisor x of b*p that does not divide b yields the new divisor
x*c. We may also use x = b since the old number is now proper. -/

private def DenseSums (S : Finset ℕ) : Prop :=
  ∀ t, 18 ≤ t → t + 18 ≤ ∑ d ∈ S, d → ∃ U ⊆ S, ∑ d ∈ U, d = t

private lemma dense_insert {S : Finset ℕ} {x : ℕ} (hd : DenseSums S)
    (hx : x ∉ S) (hw : 36 + x ≤ ∑ d ∈ S, d) : DenseSums (insert x S) := by
  intro t ht ht'
  rw [Finset.sum_insert hx] at ht'
  by_cases ho : t + 18 ≤ ∑ d ∈ S, d
  · obtain ⟨U, hu, hs⟩ := hd t ht ho
    exact ⟨U, hu.trans (Finset.subset_insert _ _), hs⟩
  obtain ⟨U, hu, hs⟩ := hd (t - x) (by omega) (by omega)
  refine ⟨insert x U, Finset.insert_subset_insert x hu, ?_⟩
  rw [Finset.sum_insert (show x ∉ U from fun h => hx (hu h))]
  omega

private lemma dense_finish {S T : Finset ℕ} (hd : DenseSums S)
    (hw : ∀ x ∈ T, 36 + x ≤ ∑ d ∈ S, d) : DenseSums (T ∪ S) := by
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
    36 + w * c ≤ ∑ d ∈ S, d →
    (∀ x ∈ l, x = b ∨ ¬ x ∣ b → x * c ∉ S) →
    DenseSums (b * p * c).properDivisors := by
  induction l with
  | nil =>
    intro w S h hs hd hw _
    have h0 : b * p ≤ 2 * w := of_decide_eq_true h
    have h1 := Nat.mul_le_mul_right c h0
    rw [Nat.mul_assoc 2 w c] at h1
    have h2 : ∀ x ∈ (b * p * c).properDivisors, 36 + x ≤ ∑ d ∈ S, d := by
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
  PP A ∧ 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma ratio_mono {A p : ℕ} (ha : 0 < A) (hp : 0 < p)
    (hr : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d) :
    1924 * (A * p) ≤ 1000 * ∑ d ∈ (A * p).divisors, d := by
  have sub : A.divisors.image (fun x => x * p) ⊆ (A * p).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 p, (Nat.mul_pos ha hp).ne'⟩
  have le := Finset.sum_le_sum_of_subset (f := id) sub
  rw [Finset.sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)] at le
  simp only [id_eq, ← Finset.sum_mul] at le
  calc
    _ = 1924 * A * p := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * p := Nat.mul_le_mul_right _ hr
    _ = 1000 * ((∑ d ∈ A.divisors, d) * p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ le

set_option maxHeartbeats 1000000 in
private lemma base_scale {A p b : ℕ} (hp : 0 < p) (ha : 1995 ≤ A) (hb : b ∣ A)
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

private lemma scale_power {A p b : ℕ} (hp : 0 < p) (ha : 1995 ≤ A) (hb : b ∣ A)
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
    pp_of_baseOK (fs := [(3, 1), (5, 1), (7, 1), (19, 1)]) (sigPF 1 1 1) (by decide +kernel)
  have lo0 : 1995 ≤ PF 1 1 1 := by decide
  have v1 := scale_power (p := 5) (b := 21) (by decide) lo0
    (show 21 ∣ PF 1 1 1 by decide) [5, 15, 21] (by decide +kernel) v0 (b1 - 1)
  have lo1 := lo0.trans (Nat.le_mul_of_pos_right _ (show 0 < 5 ^ (b1 - 1) by positivity))
  have v2 := scale_power (p := 7) (b := 285) (by decide) lo1
    ((show 285 ∣ PF 1 1 1 by decide).mul_right _) [133, 285, 399] (by decide +kernel) v1 (b2 - 1)
  have lo2 := lo1.trans (Nat.le_mul_of_pos_right _ (show 0 < 7 ^ (b2 - 1) by positivity))
  have v3 := scale_power (p := 19) (b := 105) (by decide) lo2
    (((show 105 ∣ PF 1 1 1 by decide).mul_right _).mul_right _) [57, 105, 133, 285, 399] (by decide +kernel) v2 (b3 - 1)
  have eq : PF b1 b2 b3 = PF 1 1 1 * 5 ^ (b1 - 1) * 7 ^ (b2 - 1) * 19 ^ (b3 - 1) := by
    unfold PF
    rw [show (5 : ℕ) ^ b1 = 5 ^ 1 * 5 ^ (b1 - 1) by rw [← pow_add, Nat.add_sub_of_le h1],
        show (7 : ℕ) ^ b2 = 7 ^ 1 * 7 ^ (b2 - 1) by rw [← pow_add, Nat.add_sub_of_le h2],
        show (19 : ℕ) ^ b3 = 19 ^ 1 * 19 ^ (b3 - 1) by rw [← pow_add, Nat.add_sub_of_le h3]]
    ring
  exact eq.symm ▸ v3

private def baseB (b1 b2 b3 : ℕ) : Bool :=
  decide (1 ≤ b1 ∧ 1 ≤ b2 ∧ 1 ≤ b3)



/- Use the abundancy bound when the prefix is too small for a direct
estimate of the next prime from the product cutoff. -/
private def gate : ℕ → ℕ
  | 0 => 0
  | 1 => 41000000
  | 2 => 2200000
  | 3 => 125000
  | 4 => 21000
  | _ => 11000

private def ceilingQ (A : ℕ) : ℕ := (A - 38) / 4 + 1

private def room : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, lo, A, S =>
      nle (gate (k+1)) A ||
      ((nle (2*A) S || nle (S * tN (ceilingQ A) (k+1)) (2*A * tD (ceilingQ A) (k+1))) &&
      (List.range' lo (gate k / A + 1 - lo)).all fun q =>
        sv q || (List.range' 1 5).all fun i =>
          room k (q+2) (A*q^i) (S * sigmaPE q i))

private lemma room_big {k lo A S : ℕ} (h : gate k ≤ A) : room k lo A S = true := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [room, Bool.or_eq_true]
    exact Or.inl (by rwa [nle_eq, decide_eq_true_eq])

private lemma gate_cap (k : ℕ) : gate k ≤ 41000000 := by
  unfold gate
  split <;> decide

private lemma room_next {k lo A q i : ℕ}
    (h : room (k+1) lo A (∑ d ∈ A.divisors, d) = true)
    (ha : 0 < A) (hq : q.Prime) (hl : lo ≤ q) (hlo : 19 ≤ q) (hd : ¬ q ∣ A)
    (hi : 0 < i) (hb : gate k ≤ gate (k+1) * 19) :
    room k (q+2) (A*q^i) (∑ d ∈ (A*q^i).divisors, d) = true := by
  rw [sig_mul_pow hq hd i]
  by_cases big : gate k ≤ A*q^i
  · exact room_big big
  have hpow := Nat.le_self_pow hi.ne' q
  have ht : A*q ≤ gate k := (Nat.mul_le_mul_left A hpow).trans (by omega)
  have hi' : i ≤ 5 := by
    by_contra! u
    have t : 41000000 ≤ A*q^i :=
      (show 41000000 ≤ (1:ℕ) * 19^6 by decide).trans
        (Nat.mul_le_mul ha ((Nat.pow_le_pow_left hlo 6).trans (Nat.pow_le_pow_right hq.pos u)))
    exact big ((gate_cap k).trans t)
  have hq' : q ≤ gate k / A := (Nat.le_div_iff_mul_le ha).mpr (by rwa [Nat.mul_comm])
  rw [room, Bool.or_eq_true, nle_eq, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨-, hm⟩
  · exact False.elim (big (hb.trans (Nat.mul_le_mul h (hlo.trans hpow))))
  · have hp := List.all_eq_true.mp hm q (List.mem_range'_1.mpr ⟨hl, by omega⟩)
    rw [sv_false hq, Bool.false_or] at hp
    exact List.all_eq_true.mp hp i (List.mem_range'_1.mpr ⟨hi, by omega⟩)

private lemma room_test {k lo A N : ℕ}
    (h : room (k+1) lo A (∑ d ∈ A.divisors, d) = true)
    (ha : 38 + 4 ≤ A)
    (hs : (∑ d ∈ A.divisors, d) < 2*A)
    (ht : rawTail (k+1) (ceilingQ A) A N) (hab : N.Abundant) :
    gate (k+1) ≤ A := by
  rw [room, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨h,-⟩
  · rwa [nle_eq, decide_eq_true_eq] at h
  rw [Bool.or_eq_true, nle_eq, nle_eq, decide_eq_true_eq, decide_eq_true_eq] at h
  exact False.elim (raw_cut ht (by omega) (by unfold ceilingQ; omega) (h.resolve_left (by omega)) hab)




private def check3 (b1 b2 b3 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 b3 * (21 * 23 * 25 * 27)) ||
    (baseB b1 b2 b3 && (gtest (SF b1 b2 b3) (PF b1 b2 b3) ||
      gBB 3 21 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3)))

private def check2 (b1 b2 : ℕ) : Bool :=
  decide (10 ^ 21 ≤ PF b1 b2 1 * (21 * 23 * 25 * 27)) ||
    (List.range' 1 10).all (check3 b1 b2)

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
private theorem row_1_11 : check2 1 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_12 : check2 1 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_13 : check2 1 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_14 : check2 1 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_1_15 : check2 1 15 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_1 : check3 2 1 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_2 : check3 2 1 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_3 : check3 2 1 3 = true := by decide +kernel

-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part1 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 80 363 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part2_child_part1 :
    segQ (gBB 1) 2 27946318472 71505308288 35782888575 645 1183 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part2_child_end :
    qloop (gBB 1) 2 99355 2473 27946318472 71505308288 35782888575 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part2_child :
    gBB 2 525 27946318472 71505308288 35782888575 = true := by
  have h : qloop (gBB 1) 2 100000 1183 27946318472 71505308288 35782888575 = true := by
    refine qloop_seg (gBB 1) 2 27946318472 71505308288 35782888575 645 99355 1183 row_2_1_4_part2_child_part1 ?_
    exact row_2_1_4_part2_child_end
  exact gBB_succ (k := 1) (lo := 525) (cap := 27946318472) (num := 71505308288) (den := 35782888575) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part2_more :
    eloop (gBB 2) 3 523 14615924561366 136460512 68418525 99 273529 274053 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part2 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 523 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part2_child
  · exact row_2_1_4_part2_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part3 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 8 525 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part4_child_part1 :
    segQ (gBB 1) 2 27016496416 73961597504 37014422025 530 1101 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part4_child_end :
    qloop (gBB 1) 2 99470 2161 27016496416 73961597504 37014422025 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part4_child :
    gBB 2 543 27016496416 73961597504 37014422025 = true := by
  have h : qloop (gBB 1) 2 100000 1101 27016496416 73961597504 37014422025 = true := by
    refine qloop_seg (gBB 1) 2 27016496416 73961597504 37014422025 530 99470 1101 row_2_1_4_part4_child_part1 ?_
    exact row_2_1_4_part4_child_end
  exact gBB_succ (k := 1) (lo := 543) (cap := 27016496416) (num := 73961597504) (den := 37014422025) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part4_more :
    eloop (gBB 2) 3 541 14615924561366 136460512 68418525 99 292681 293223 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part4 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 541 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part4_child
  · exact row_2_1_4_part4_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part5 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 2 543 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part6_child_part1 :
    segQ (gBB 1) 2 26720154591 74780360576 37424933175 518 1077 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part6_child_part2 :
    segQ (gBB 1) 2 26720154591 74780360576 37424933175 429 2113 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part6_child_end :
    qloop (gBB 1) 2 99053 2971 26720154591 74780360576 37424933175 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part6_child :
    gBB 2 549 26720154591 74780360576 37424933175 = true := by
  have h : qloop (gBB 1) 2 100000 1077 26720154591 74780360576 37424933175 = true := by
    refine qloop_seg (gBB 1) 2 26720154591 74780360576 37424933175 518 99482 1077 row_2_1_4_part6_child_part1 ?_
    refine qloop_seg (gBB 1) 2 26720154591 74780360576 37424933175 429 99053 2113 row_2_1_4_part6_child_part2 ?_
    exact row_2_1_4_part6_child_end
  exact gBB_succ (k := 1) (lo := 549) (cap := 26720154591) (num := 74780360576) (den := 37424933175) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part6_more :
    eloop (gBB 2) 3 547 14615924561366 136460512 68418525 99 299209 299757 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part6 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 547 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part6_child
  · exact row_2_1_4_part6_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part7 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 11 549 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part8_child_part1 :
    segQ (gBB 1) 2 25597065781 78055412864 39066977775 436 995 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part8_child_part2 :
    segQ (gBB 1) 2 25597065781 78055412864 39066977775 252 1867 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part8_child_end :
    qloop (gBB 1) 2 99312 2371 25597065781 78055412864 39066977775 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part8_child :
    gBB 2 573 25597065781 78055412864 39066977775 = true := by
  have h : qloop (gBB 1) 2 100000 995 25597065781 78055412864 39066977775 = true := by
    refine qloop_seg (gBB 1) 2 25597065781 78055412864 39066977775 436 99564 995 row_2_1_4_part8_child_part1 ?_
    refine qloop_seg (gBB 1) 2 25597065781 78055412864 39066977775 252 99312 1867 row_2_1_4_part8_child_part2 ?_
    exact row_2_1_4_part8_child_end
  exact gBB_succ (k := 1) (lo := 573) (cap := 25597065781) (num := 78055412864) (den := 39066977775) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part8_more :
    eloop (gBB 2) 3 571 14615924561366 136460512 68418525 99 326041 326613 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part8 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 571 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part8_child
  · exact row_2_1_4_part8_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part9 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 2 573 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part10_child_part1 :
    segQ (gBB 1) 2 25330891787 78874175936 39477488925 412 977 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part10_child_part2 :
    segQ (gBB 1) 2 25330891787 78874175936 39477488925 255 1801 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part10_child_end :
    qloop (gBB 1) 2 99333 2311 25330891787 78874175936 39477488925 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part10_child :
    gBB 2 579 25330891787 78874175936 39477488925 = true := by
  have h : qloop (gBB 1) 2 100000 977 25330891787 78874175936 39477488925 = true := by
    refine qloop_seg (gBB 1) 2 25330891787 78874175936 39477488925 412 99588 977 row_2_1_4_part10_child_part1 ?_
    refine qloop_seg (gBB 1) 2 25330891787 78874175936 39477488925 255 99333 1801 row_2_1_4_part10_child_part2 ?_
    exact row_2_1_4_part10_child_end
  exact gBB_succ (k := 1) (lo := 579) (cap := 25330891787) (num := 78874175936) (den := 39477488925) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part10_more :
    eloop (gBB 2) 3 577 14615924561366 136460512 68418525 99 332929 333507 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part10 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 577 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part10_child
  · exact row_2_1_4_part10_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part11 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 11 579 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part12_child_part1 :
    segQ (gBB 1) 2 24319342032 82149228224 41119533525 374 915 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part12_child_part2 :
    segQ (gBB 1) 2 24319342032 82149228224 41119533525 225 1663 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part12_child_end :
    qloop (gBB 1) 2 99401 2113 24319342032 82149228224 41119533525 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part12_child :
    gBB 2 603 24319342032 82149228224 41119533525 = true := by
  have h : qloop (gBB 1) 2 100000 915 24319342032 82149228224 41119533525 = true := by
    refine qloop_seg (gBB 1) 2 24319342032 82149228224 41119533525 374 99626 915 row_2_1_4_part12_child_part1 ?_
    refine qloop_seg (gBB 1) 2 24319342032 82149228224 41119533525 225 99401 1663 row_2_1_4_part12_child_part2 ?_
    exact row_2_1_4_part12_child_end
  exact gBB_succ (k := 1) (lo := 603) (cap := 24319342032) (num := 82149228224) (den := 41119533525) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part12_more :
    eloop (gBB 2) 3 601 14615924561366 136460512 68418525 99 361201 361803 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part12 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 601 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part12_child
  · exact row_2_1_4_part12_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part13 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 5 603 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part14_child_part1 :
    segQ (gBB 1) 2 23843270083 83786754368 41940555825 354 889 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part14_child_part2 :
    segQ (gBB 1) 2 23843270083 83786754368 41940555825 198 1597 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part14_child_end :
    qloop (gBB 1) 2 99448 1993 23843270083 83786754368 41940555825 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part14_child :
    gBB 2 615 23843270083 83786754368 41940555825 = true := by
  have h : qloop (gBB 1) 2 100000 889 23843270083 83786754368 41940555825 = true := by
    refine qloop_seg (gBB 1) 2 23843270083 83786754368 41940555825 354 99646 889 row_2_1_4_part14_child_part1 ?_
    refine qloop_seg (gBB 1) 2 23843270083 83786754368 41940555825 198 99448 1597 row_2_1_4_part14_child_part2 ?_
    exact row_2_1_4_part14_child_end
  exact gBB_succ (k := 1) (lo := 615) (cap := 23843270083) (num := 83786754368) (den := 41940555825) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part14_more :
    eloop (gBB 2) 3 613 14615924561366 136460512 68418525 99 375769 376383 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part14 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 613 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part14_child
  · exact row_2_1_4_part14_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part15 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 8 615 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part16_child_part1 :
    segQ (gBB 1) 2 23163113409 86243043584 43172089275 339 853 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part16_child_part2 :
    segQ (gBB 1) 2 23163113409 86243043584 43172089275 210 1531 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part16_child_end :
    qloop (gBB 1) 2 99451 1951 23163113409 86243043584 43172089275 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part16_child :
    gBB 2 633 23163113409 86243043584 43172089275 = true := by
  have h : qloop (gBB 1) 2 100000 853 23163113409 86243043584 43172089275 = true := by
    refine qloop_seg (gBB 1) 2 23163113409 86243043584 43172089275 339 99661 853 row_2_1_4_part16_child_part1 ?_
    refine qloop_seg (gBB 1) 2 23163113409 86243043584 43172089275 210 99451 1531 row_2_1_4_part16_child_part2 ?_
    exact row_2_1_4_part16_child_end
  exact gBB_succ (k := 1) (lo := 633) (cap := 23163113409) (num := 86243043584) (den := 43172089275) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part16_more :
    eloop (gBB 2) 3 631 14615924561366 136460512 68418525 99 398161 398793 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part16 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 631 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part16_child
  · exact row_2_1_4_part16_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part17 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 5 633 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part18_child_part1 :
    segQ (gBB 1) 2 22730831355 87880569728 43993111575 310 833 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part18_child_part2 :
    segQ (gBB 1) 2 22730831355 87880569728 43993111575 207 1453 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part18_child_end :
    qloop (gBB 1) 2 99483 1867 22730831355 87880569728 43993111575 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part18_child :
    gBB 2 645 22730831355 87880569728 43993111575 = true := by
  have h : qloop (gBB 1) 2 100000 833 22730831355 87880569728 43993111575 = true := by
    refine qloop_seg (gBB 1) 2 22730831355 87880569728 43993111575 310 99690 833 row_2_1_4_part18_child_part1 ?_
    refine qloop_seg (gBB 1) 2 22730831355 87880569728 43993111575 207 99483 1453 row_2_1_4_part18_child_part2 ?_
    exact row_2_1_4_part18_child_end
  exact gBB_succ (k := 1) (lo := 645) (cap := 22730831355) (num := 87880569728) (den := 43993111575) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part18_more :
    eloop (gBB 2) 3 643 14615924561366 136460512 68418525 99 413449 414093 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part18 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 643 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part18_child
  · exact row_2_1_4_part18_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part19 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 8 645 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part20_child_part1 :
    segQ (gBB 1) 2 22111837460 90336858944 45224645025 309 805 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part20_child_part2 :
    segQ (gBB 1) 2 22111837460 90336858944 45224645025 204 1423 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part20_child_end :
    qloop (gBB 1) 2 99487 1831 22111837460 90336858944 45224645025 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part20_child :
    gBB 2 663 22111837460 90336858944 45224645025 = true := by
  have h : qloop (gBB 1) 2 100000 805 22111837460 90336858944 45224645025 = true := by
    refine qloop_seg (gBB 1) 2 22111837460 90336858944 45224645025 309 99691 805 row_2_1_4_part20_child_part1 ?_
    refine qloop_seg (gBB 1) 2 22111837460 90336858944 45224645025 204 99487 1423 row_2_1_4_part20_child_part2 ?_
    exact row_2_1_4_part20_child_end
  exact gBB_succ (k := 1) (lo := 663) (cap := 22111837460) (num := 90336858944) (den := 45224645025) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part20_more :
    eloop (gBB 2) 3 661 14615924561366 136460512 68418525 99 436921 437583 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part20 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 661 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part20_child
  · exact row_2_1_4_part20_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part21 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 5 663 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part22_child_part1 :
    segQ (gBB 1) 2 21717569927 91974385088 46045667325 270 787 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part22_child_part2 :
    segQ (gBB 1) 2 21717569927 91974385088 46045667325 237 1327 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part22_child_end :
    qloop (gBB 1) 2 99493 1801 21717569927 91974385088 46045667325 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part22_child :
    gBB 2 675 21717569927 91974385088 46045667325 = true := by
  have h : qloop (gBB 1) 2 100000 787 21717569927 91974385088 46045667325 = true := by
    refine qloop_seg (gBB 1) 2 21717569927 91974385088 46045667325 270 99730 787 row_2_1_4_part22_child_part1 ?_
    refine qloop_seg (gBB 1) 2 21717569927 91974385088 46045667325 237 99493 1327 row_2_1_4_part22_child_part2 ?_
    exact row_2_1_4_part22_child_end
  exact gBB_succ (k := 1) (lo := 675) (cap := 21717569927) (num := 91974385088) (den := 46045667325) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part22_more :
    eloop (gBB 2) 3 673 14615924561366 136460512 68418525 99 452929 453603 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part22 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 673 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part22_child
  · exact row_2_1_4_part22_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part23 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 8 675 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part24_child_part1 :
    segQ (gBB 1) 2 21151844517 94430674304 47277200775 269 765 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part24_child_part2 :
    segQ (gBB 1) 2 21151844517 94430674304 47277200775 264 1303 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part24_child_end :
    qloop (gBB 1) 2 99467 1831 21151844517 94430674304 47277200775 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part24_child :
    gBB 2 693 21151844517 94430674304 47277200775 = true := by
  have h : qloop (gBB 1) 2 100000 765 21151844517 94430674304 47277200775 = true := by
    refine qloop_seg (gBB 1) 2 21151844517 94430674304 47277200775 269 99731 765 row_2_1_4_part24_child_part1 ?_
    refine qloop_seg (gBB 1) 2 21151844517 94430674304 47277200775 264 99467 1303 row_2_1_4_part24_child_part2 ?_
    exact row_2_1_4_part24_child_end
  exact gBB_succ (k := 1) (lo := 693) (cap := 21151844517) (num := 94430674304) (den := 47277200775) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part24_more :
    eloop (gBB 2) 3 691 14615924561366 136460512 68418525 99 477481 478173 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part24 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 691 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part24_child
  · exact row_2_1_4_part24_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part25 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 17 693 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part26_child_part1 :
    segQ (gBB 1) 2 20104435435 99343252736 49740267675 242 729 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part26_child_part2 :
    segQ (gBB 1) 2 20104435435 99343252736 49740267675 282 1213 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part26_child_end :
    qloop (gBB 1) 2 99476 1777 20104435435 99343252736 49740267675 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part26_child :
    gBB 2 729 20104435435 99343252736 49740267675 = true := by
  have h : qloop (gBB 1) 2 100000 729 20104435435 99343252736 49740267675 = true := by
    refine qloop_seg (gBB 1) 2 20104435435 99343252736 49740267675 242 99758 729 row_2_1_4_part26_child_part1 ?_
    refine qloop_seg (gBB 1) 2 20104435435 99343252736 49740267675 282 99476 1213 row_2_1_4_part26_child_part2 ?_
    exact row_2_1_4_part26_child_end
  exact gBB_succ (k := 1) (lo := 729) (cap := 20104435435) (num := 99343252736) (den := 49740267675) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part26_more :
    eloop (gBB 2) 3 727 14615924561366 136460512 68418525 99 528529 529257 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part26 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 727 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part26_child
  · exact row_2_1_4_part26_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part27 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 2 729 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part28_child_part1 :
    segQ (gBB 1) 2 19939869797 100162015808 50150778825 239 735 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part28_child_part2 :
    segQ (gBB 1) 2 19939869797 100162015808 50150778825 270 1213 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part28_child_end :
    qloop (gBB 1) 2 99491 1753 19939869797 100162015808 50150778825 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part28_child :
    gBB 2 735 19939869797 100162015808 50150778825 = true := by
  have h : qloop (gBB 1) 2 100000 735 19939869797 100162015808 50150778825 = true := by
    refine qloop_seg (gBB 1) 2 19939869797 100162015808 50150778825 239 99761 735 row_2_1_4_part28_child_part1 ?_
    refine qloop_seg (gBB 1) 2 19939869797 100162015808 50150778825 270 99491 1213 row_2_1_4_part28_child_part2 ?_
    exact row_2_1_4_part28_child_end
  exact gBB_succ (k := 1) (lo := 735) (cap := 19939869797) (num := 100162015808) (den := 50150778825) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part28_more :
    eloop (gBB 2) 3 733 14615924561366 136460512 68418525 99 537289 538023 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part28 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 733 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part28_child
  · exact row_2_1_4_part28_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part29 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 8 735 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part30_child_part1 :
    segQ (gBB 1) 2 19461950148 102618305024 51382312275 224 753 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part30_child_part2 :
    segQ (gBB 1) 2 19461950148 102618305024 51382312275 291 1201 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part30_child_end :
    qloop (gBB 1) 2 99485 1783 19461950148 102618305024 51382312275 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part30_child :
    gBB 2 753 19461950148 102618305024 51382312275 = true := by
  have h : qloop (gBB 1) 2 100000 753 19461950148 102618305024 51382312275 = true := by
    refine qloop_seg (gBB 1) 2 19461950148 102618305024 51382312275 224 99776 753 row_2_1_4_part30_child_part1 ?_
    refine qloop_seg (gBB 1) 2 19461950148 102618305024 51382312275 291 99485 1201 row_2_1_4_part30_child_part2 ?_
    exact row_2_1_4_part30_child_end
  exact gBB_succ (k := 1) (lo := 753) (cap := 19461950148) (num := 102618305024) (den := 51382312275) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part30_more :
    eloop (gBB 2) 3 751 14615924561366 136460512 68418525 99 564001 564753 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part30 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 751 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part30_child
  · exact row_2_1_4_part30_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part31 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 2 753 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part32_child_part1 :
    segQ (gBB 1) 2 19307694268 103437068096 51792823425 221 759 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part32_child_part2 :
    segQ (gBB 1) 2 19307694268 103437068096 51792823425 315 1201 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part32_child_end :
    qloop (gBB 1) 2 99464 1831 19307694268 103437068096 51792823425 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part32_child :
    gBB 2 759 19307694268 103437068096 51792823425 = true := by
  have h : qloop (gBB 1) 2 100000 759 19307694268 103437068096 51792823425 = true := by
    refine qloop_seg (gBB 1) 2 19307694268 103437068096 51792823425 221 99779 759 row_2_1_4_part32_child_part1 ?_
    refine qloop_seg (gBB 1) 2 19307694268 103437068096 51792823425 315 99464 1201 row_2_1_4_part32_child_part2 ?_
    exact row_2_1_4_part32_child_end
  exact gBB_succ (k := 1) (lo := 759) (cap := 19307694268) (num := 103437068096) (den := 51792823425) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part32_more :
    eloop (gBB 2) 3 757 14615924561366 136460512 68418525 99 573049 573807 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part32 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 757 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part32_child
  · exact row_2_1_4_part32_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part33 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 14 759 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part34_child_part1 :
    segQ (gBB 1) 2 18571695757 107530883456 53845379175 182 789 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part34_child_part2 :
    segQ (gBB 1) 2 18571695757 107530883456 53845379175 360 1153 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part34_child_end :
    qloop (gBB 1) 2 99458 1873 18571695757 107530883456 53845379175 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part34_child :
    gBB 2 789 18571695757 107530883456 53845379175 = true := by
  have h : qloop (gBB 1) 2 100000 789 18571695757 107530883456 53845379175 = true := by
    refine qloop_seg (gBB 1) 2 18571695757 107530883456 53845379175 182 99818 789 row_2_1_4_part34_child_part1 ?_
    refine qloop_seg (gBB 1) 2 18571695757 107530883456 53845379175 360 99458 1153 row_2_1_4_part34_child_part2 ?_
    exact row_2_1_4_part34_child_end
  exact gBB_succ (k := 1) (lo := 789) (cap := 18571695757) (num := 107530883456) (den := 53845379175) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part34_more :
    eloop (gBB 2) 3 787 14615924561366 136460512 68418525 99 619369 620157 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part34 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 787 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part34_child
  · exact row_2_1_4_part34_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part35 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 11 789 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part36_child_part1 :
    segQ (gBB 1) 2 18022101801 110805935744 55487423775 179 813 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part36_child_end :
    qloop (gBB 1) 2 99821 1171 18022101801 110805935744 55487423775 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part36_child :
    gBB 2 813 18022101801 110805935744 55487423775 = true := by
  have h : qloop (gBB 1) 2 100000 813 18022101801 110805935744 55487423775 = true := by
    refine qloop_seg (gBB 1) 2 18022101801 110805935744 55487423775 179 99821 813 row_2_1_4_part36_child_part1 ?_
    exact row_2_1_4_part36_child_end
  exact gBB_succ (k := 1) (lo := 813) (cap := 18022101801) (num := 110805935744) (den := 55487423775) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part36_more :
    eloop (gBB 2) 3 811 14615924561366 136460512 68418525 99 657721 658533 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part36 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 811 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part36_child
  · exact row_2_1_4_part36_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part37 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 5 813 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part38_child_part1 :
    segQ (gBB 1) 2 17759325104 112443461888 56308446075 188 825 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part38_child_end :
    qloop (gBB 1) 2 99812 1201 17759325104 112443461888 56308446075 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part38_child :
    gBB 2 825 17759325104 112443461888 56308446075 = true := by
  have h : qloop (gBB 1) 2 100000 825 17759325104 112443461888 56308446075 = true := by
    refine qloop_seg (gBB 1) 2 17759325104 112443461888 56308446075 188 99812 825 row_2_1_4_part38_child_part1 ?_
    exact row_2_1_4_part38_child_end
  exact gBB_succ (k := 1) (lo := 825) (cap := 17759325104) (num := 112443461888) (den := 56308446075) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part38_more :
    eloop (gBB 2) 3 823 14615924561366 136460512 68418525 99 677329 678153 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part38 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 823 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part38_child
  · exact row_2_1_4_part38_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part39 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 14 825 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part40_child_part1 :
    segQ (gBB 1) 2 17134729849 116537277248 58361001825 188 855 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part40_child_end :
    qloop (gBB 1) 2 99812 1231 17134729849 116537277248 58361001825 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part40_child :
    gBB 2 855 17134729849 116537277248 58361001825 = true := by
  have h : qloop (gBB 1) 2 100000 855 17134729849 116537277248 58361001825 = true := by
    refine qloop_seg (gBB 1) 2 17134729849 116537277248 58361001825 188 99812 855 row_2_1_4_part40_child_part1 ?_
    exact row_2_1_4_part40_child_end
  exact gBB_succ (k := 1) (lo := 855) (cap := 17134729849) (num := 116537277248) (den := 58361001825) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part40_more :
    eloop (gBB 2) 3 853 14615924561366 136460512 68418525 99 727609 728463 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part40 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 853 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part40_child
  · exact row_2_1_4_part40_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part41 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 11 855 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part42_child_part1 :
    segQ (gBB 1) 2 16665820480 119812329536 60003046425 221 879 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part42_child_end :
    qloop (gBB 1) 2 99779 1321 16665820480 119812329536 60003046425 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part42_child :
    gBB 2 879 16665820480 119812329536 60003046425 = true := by
  have h : qloop (gBB 1) 2 100000 879 16665820480 119812329536 60003046425 = true := by
    refine qloop_seg (gBB 1) 2 16665820480 119812329536 60003046425 221 99779 879 row_2_1_4_part42_child_part1 ?_
    exact row_2_1_4_part42_child_end
  exact gBB_succ (k := 1) (lo := 879) (cap := 16665820480) (num := 119812329536) (den := 60003046425) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part42_more :
    eloop (gBB 2) 3 877 14615924561366 136460512 68418525 99 769129 770007 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part42 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 877 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part42_child
  · exact row_2_1_4_part42_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part43 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 2 879 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part44_child_part1 :
    segQ (gBB 1) 2 16552575947 120631092608 60413557575 248 885 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part44_child_end :
    qloop (gBB 1) 2 99752 1381 16552575947 120631092608 60413557575 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part44_child :
    gBB 2 885 16552575947 120631092608 60413557575 = true := by
  have h : qloop (gBB 1) 2 100000 885 16552575947 120631092608 60413557575 = true := by
    refine qloop_seg (gBB 1) 2 16552575947 120631092608 60413557575 248 99752 885 row_2_1_4_part44_child_part1 ?_
    exact row_2_1_4_part44_child_end
  exact gBB_succ (k := 1) (lo := 885) (cap := 16552575947) (num := 120631092608) (den := 60413557575) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part44_more :
    eloop (gBB 2) 3 883 14615924561366 136460512 68418525 99 779689 780573 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part44 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 883 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part44_child
  · exact row_2_1_4_part44_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part45 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 11 885 = true := by decide +kernel


-- Split the next prime into short intervals to bound memory during verification.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part46_child_part1 :
    segQ (gBB 1) 2 16114580552 123906144896 62055602175 287 909 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part46_child_end :
    qloop (gBB 1) 2 99713 1483 16114580552 123906144896 62055602175 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part46_child :
    gBB 2 909 16114580552 123906144896 62055602175 = true := by
  have h : qloop (gBB 1) 2 100000 909 16114580552 123906144896 62055602175 = true := by
    refine qloop_seg (gBB 1) 2 16114580552 123906144896 62055602175 287 99713 909 row_2_1_4_part46_child_part1 ?_
    exact row_2_1_4_part46_child_end
  exact gBB_succ (k := 1) (lo := 909) (cap := 16114580552) (num := 123906144896) (den := 62055602175) h
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part46_more :
    eloop (gBB 2) 3 907 14615924561366 136460512 68418525 99 822649 823557 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part46 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 1 907 = true := by
  apply seg_one1
  refine eloop_cons ?_ ?_
  · exact rec_ok row_2_1_4_part46_child
  · exact row_2_1_4_part46_more

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part47 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 29 909 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part48 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 12 967 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part49 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 3 991 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part50 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 12 997 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part51 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 6 1021 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part52 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 9 1033 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part53 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 21 1051 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part54 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 30 1093 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_part55 :
    segQ (gBB 2) 3 14615924561366 136460512 68418525 75 1153 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4_end :
    qloop (gBB 2) 3 99530 1303 14615924561366 136460512 68418525 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_4 : check3 2 1 4 = true := by
  rw [check3, Bool.or_eq_true]
  right
  rw [Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  rw [Bool.or_eq_true]
  right
  have h : qloop (gBB 2) 3 100000 363 14615924561366 136460512 68418525 = true := by
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 80 99920 363 row_2_1_4_part1 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99919 523 row_2_1_4_part2 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 8 99911 525 row_2_1_4_part3 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99910 541 row_2_1_4_part4 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 2 99908 543 row_2_1_4_part5 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99907 547 row_2_1_4_part6 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 11 99896 549 row_2_1_4_part7 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99895 571 row_2_1_4_part8 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 2 99893 573 row_2_1_4_part9 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99892 577 row_2_1_4_part10 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 11 99881 579 row_2_1_4_part11 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99880 601 row_2_1_4_part12 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 5 99875 603 row_2_1_4_part13 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99874 613 row_2_1_4_part14 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 8 99866 615 row_2_1_4_part15 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99865 631 row_2_1_4_part16 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 5 99860 633 row_2_1_4_part17 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99859 643 row_2_1_4_part18 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 8 99851 645 row_2_1_4_part19 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99850 661 row_2_1_4_part20 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 5 99845 663 row_2_1_4_part21 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99844 673 row_2_1_4_part22 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 8 99836 675 row_2_1_4_part23 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99835 691 row_2_1_4_part24 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 17 99818 693 row_2_1_4_part25 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99817 727 row_2_1_4_part26 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 2 99815 729 row_2_1_4_part27 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99814 733 row_2_1_4_part28 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 8 99806 735 row_2_1_4_part29 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99805 751 row_2_1_4_part30 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 2 99803 753 row_2_1_4_part31 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99802 757 row_2_1_4_part32 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 14 99788 759 row_2_1_4_part33 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99787 787 row_2_1_4_part34 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 11 99776 789 row_2_1_4_part35 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99775 811 row_2_1_4_part36 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 5 99770 813 row_2_1_4_part37 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99769 823 row_2_1_4_part38 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 14 99755 825 row_2_1_4_part39 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99754 853 row_2_1_4_part40 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 11 99743 855 row_2_1_4_part41 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99742 877 row_2_1_4_part42 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 2 99740 879 row_2_1_4_part43 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99739 883 row_2_1_4_part44 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 11 99728 885 row_2_1_4_part45 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 1 99727 907 row_2_1_4_part46 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 29 99698 909 row_2_1_4_part47 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 12 99686 967 row_2_1_4_part48 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 3 99683 991 row_2_1_4_part49 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 12 99671 997 row_2_1_4_part50 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 6 99665 1021 row_2_1_4_part51 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 9 99656 1033 row_2_1_4_part52 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 21 99635 1051 row_2_1_4_part53 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 30 99605 1093 row_2_1_4_part54 ?_
    refine qloop_seg (gBB 2) 3 14615924561366 136460512 68418525 75 99530 1153 row_2_1_4_part55 ?_
    exact row_2_1_4_end
  exact gBB_succ (k := 2) (lo := 21) (cap := 14615924561366) (num := 136460512) (den := 68418525) h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_5 : check3 2 1 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_6 : check3 2 1 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_7 : check3 2 1 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_8 : check3 2 1 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_9 : check3 2 1 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1_10 : check3 2 1 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_1 : check2 2 1 = true := by
  rw [check2, Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro z hz
  have h₁ : 1 ≤ z := (List.mem_range'_1.mp hz).1
  have h₂ : z ≤ 10 := by
    have := (List.mem_range'_1.mp hz).2
    omega
  interval_cases z
  · exact row_2_1_1
  · exact row_2_1_2
  · exact row_2_1_3
  · exact row_2_1_4
  · exact row_2_1_5
  · exact row_2_1_6
  · exact row_2_1_7
  · exact row_2_1_8
  · exact row_2_1_9
  · exact row_2_1_10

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
private theorem row_2_11 : check2 2 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_12 : check2 2 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_13 : check2 2 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_14 : check2 2 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_2_15 : check2 2 15 = true := by decide +kernel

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
private theorem row_3_11 : check2 3 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_12 : check2 3 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_13 : check2 3 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_14 : check2 3 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_3_15 : check2 3 15 = true := by decide +kernel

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
private theorem row_4_11 : check2 4 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_12 : check2 4 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_13 : check2 4 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_14 : check2 4 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_4_15 : check2 4 15 = true := by decide +kernel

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
private theorem row_5_11 : check2 5 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_12 : check2 5 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_13 : check2 5 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_14 : check2 5 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_5_15 : check2 5 15 = true := by decide +kernel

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
private theorem row_6_11 : check2 6 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_12 : check2 6 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_13 : check2 6 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_14 : check2 6 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_6_15 : check2 6 15 = true := by decide +kernel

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
private theorem row_7_11 : check2 7 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_12 : check2 7 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_13 : check2 7 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_14 : check2 7 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_7_15 : check2 7 15 = true := by decide +kernel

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
private theorem row_8_11 : check2 8 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_12 : check2 8 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_13 : check2 8 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_14 : check2 8 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_8_15 : check2 8 15 = true := by decide +kernel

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
private theorem row_9_11 : check2 9 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_12 : check2 9 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_13 : check2 9 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_14 : check2 9 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_9_15 : check2 9 15 = true := by decide +kernel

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
private theorem row_10_11 : check2 10 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_12 : check2 10 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_13 : check2 10 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_14 : check2 10 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_10_15 : check2 10 15 = true := by decide +kernel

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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_11 : check2 11 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_12 : check2 11 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_13 : check2 11 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_14 : check2 11 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_11_15 : check2 11 15 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_1 : check2 12 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_2 : check2 12 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_3 : check2 12 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_4 : check2 12 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_5 : check2 12 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_6 : check2 12 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_7 : check2 12 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_8 : check2 12 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_9 : check2 12 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_10 : check2 12 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_11 : check2 12 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_12 : check2 12 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_13 : check2 12 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_14 : check2 12 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_12_15 : check2 12 15 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_1 : check2 13 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_2 : check2 13 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_3 : check2 13 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_4 : check2 13 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_5 : check2 13 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_6 : check2 13 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_7 : check2 13 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_8 : check2 13 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_9 : check2 13 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_10 : check2 13 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_11 : check2 13 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_12 : check2 13 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_13 : check2 13 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_14 : check2 13 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_13_15 : check2 13 15 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_1 : check2 14 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_2 : check2 14 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_3 : check2 14 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_4 : check2 14 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_5 : check2 14 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_6 : check2 14 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_7 : check2 14 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_8 : check2 14 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_9 : check2 14 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_10 : check2 14 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_11 : check2 14 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_12 : check2 14 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_13 : check2 14 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_14 : check2 14 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_14_15 : check2 14 15 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_1 : check2 15 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_2 : check2 15 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_3 : check2 15 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_4 : check2 15 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_5 : check2 15 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_6 : check2 15 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_7 : check2 15 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_8 : check2 15 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_9 : check2 15 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_10 : check2 15 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_11 : check2 15 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_12 : check2 15 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_13 : check2 15 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_14 : check2 15 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_15_15 : check2 15 15 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_1 : check2 16 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_2 : check2 16 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_3 : check2 16 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_4 : check2 16 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_5 : check2 16 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_6 : check2 16 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_7 : check2 16 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_8 : check2 16 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_9 : check2 16 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_10 : check2 16 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_11 : check2 16 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_12 : check2 16 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_13 : check2 16 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_14 : check2 16 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_16_15 : check2 16 15 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_1 : check2 17 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_2 : check2 17 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_3 : check2 17 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_4 : check2 17 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_5 : check2 17 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_6 : check2 17 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_7 : check2 17 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_8 : check2 17 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_9 : check2 17 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_10 : check2 17 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_11 : check2 17 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_12 : check2 17 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_13 : check2 17 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_14 : check2 17 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_17_15 : check2 17 15 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_1 : check2 18 1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_2 : check2 18 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_3 : check2 18 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_4 : check2 18 4 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_5 : check2 18 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_6 : check2 18 6 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_7 : check2 18 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_8 : check2 18 8 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_9 : check2 18 9 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_10 : check2 18 10 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_11 : check2 18 11 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_12 : check2 18 12 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_13 : check2 18 13 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_14 : check2 18 14 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem row_18_15 : check2 18 15 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
private lemma checkedRange {b1 b2 b3 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (small : PF b1 b2 b3 * (21 * 23 * 25 * 27) < 10 ^ 21) :
    baseB b1 b2 b3 = true ∧
    (gtest (SF b1 b2 b3) (PF b1 b2 b3) = true ∨
    gBB 3 21 ((10 ^ 21 - 1) / (PF b1 b2 b3)) (SF b1 b2 b3) (PF b1 b2 b3) = true) := by
  have u1 : b1 ≤ 18 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 19 1 1 * (21 * 23 * 25 * 27) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u2 : b2 ≤ 15 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 16 1 * (21 * 23 * 25 * 27) := by decide
    exact small.not_ge (bad.trans (by unfold PF; gcongr <;> omega))
  have u3 : b3 ≤ 10 := by
    by_contra! h
    have bad : 10 ^ 21 ≤ PF 1 1 11 * (21 * 23 * 25 * 27) := by decide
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
    · exact row_1_11
    · exact row_1_12
    · exact row_1_13
    · exact row_1_14
    · exact row_1_15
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
    · exact row_2_11
    · exact row_2_12
    · exact row_2_13
    · exact row_2_14
    · exact row_2_15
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
    · exact row_3_11
    · exact row_3_12
    · exact row_3_13
    · exact row_3_14
    · exact row_3_15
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
    · exact row_4_11
    · exact row_4_12
    · exact row_4_13
    · exact row_4_14
    · exact row_4_15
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
    · exact row_5_11
    · exact row_5_12
    · exact row_5_13
    · exact row_5_14
    · exact row_5_15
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
    · exact row_6_11
    · exact row_6_12
    · exact row_6_13
    · exact row_6_14
    · exact row_6_15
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
    · exact row_7_11
    · exact row_7_12
    · exact row_7_13
    · exact row_7_14
    · exact row_7_15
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
    · exact row_8_11
    · exact row_8_12
    · exact row_8_13
    · exact row_8_14
    · exact row_8_15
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
    · exact row_9_11
    · exact row_9_12
    · exact row_9_13
    · exact row_9_14
    · exact row_9_15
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
    · exact row_10_11
    · exact row_10_12
    · exact row_10_13
    · exact row_10_14
    · exact row_10_15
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
    · exact row_11_11
    · exact row_11_12
    · exact row_11_13
    · exact row_11_14
    · exact row_11_15
    · exact row_12_1
    · exact row_12_2
    · exact row_12_3
    · exact row_12_4
    · exact row_12_5
    · exact row_12_6
    · exact row_12_7
    · exact row_12_8
    · exact row_12_9
    · exact row_12_10
    · exact row_12_11
    · exact row_12_12
    · exact row_12_13
    · exact row_12_14
    · exact row_12_15
    · exact row_13_1
    · exact row_13_2
    · exact row_13_3
    · exact row_13_4
    · exact row_13_5
    · exact row_13_6
    · exact row_13_7
    · exact row_13_8
    · exact row_13_9
    · exact row_13_10
    · exact row_13_11
    · exact row_13_12
    · exact row_13_13
    · exact row_13_14
    · exact row_13_15
    · exact row_14_1
    · exact row_14_2
    · exact row_14_3
    · exact row_14_4
    · exact row_14_5
    · exact row_14_6
    · exact row_14_7
    · exact row_14_8
    · exact row_14_9
    · exact row_14_10
    · exact row_14_11
    · exact row_14_12
    · exact row_14_13
    · exact row_14_14
    · exact row_14_15
    · exact row_15_1
    · exact row_15_2
    · exact row_15_3
    · exact row_15_4
    · exact row_15_5
    · exact row_15_6
    · exact row_15_7
    · exact row_15_8
    · exact row_15_9
    · exact row_15_10
    · exact row_15_11
    · exact row_15_12
    · exact row_15_13
    · exact row_15_14
    · exact row_15_15
    · exact row_16_1
    · exact row_16_2
    · exact row_16_3
    · exact row_16_4
    · exact row_16_5
    · exact row_16_6
    · exact row_16_7
    · exact row_16_8
    · exact row_16_9
    · exact row_16_10
    · exact row_16_11
    · exact row_16_12
    · exact row_16_13
    · exact row_16_14
    · exact row_16_15
    · exact row_17_1
    · exact row_17_2
    · exact row_17_3
    · exact row_17_4
    · exact row_17_5
    · exact row_17_6
    · exact row_17_7
    · exact row_17_8
    · exact row_17_9
    · exact row_17_10
    · exact row_17_11
    · exact row_17_12
    · exact row_17_13
    · exact row_17_14
    · exact row_17_15
    · exact row_18_1
    · exact row_18_2
    · exact row_18_3
    · exact row_18_4
    · exact row_18_5
    · exact row_18_6
    · exact row_18_7
    · exact row_18_8
    · exact row_18_9
    · exact row_18_10
    · exact row_18_11
    · exact row_18_12
    · exact row_18_13
    · exact row_18_14
    · exact row_18_15
  have p2 : PF b1 b2 1 * (21 * 23 * 25 * 27) < 10 ^ 21 := by
    exact lt_of_le_of_lt (by unfold PF; gcongr <;> omega) small
  simp only [check2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr p2, false_or] at a2
  have a3 : check3 b1 b2 b3 = true := by
    exact List.all_eq_true.mp a2 b3 (List.mem_range'_1.mpr ⟨h3, by omega⟩)
  simp only [check3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    not_le.mpr small, false_or] at a3
  exact a3

set_option maxHeartbeats 4200000 in
private theorem closeBranch {b1 b2 b3 p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) (h3 : 1 ≤ b3)
    (hp1 : p1.Prime) (lp1 : 21 ≤ p1) (he1 : 0 < e1)
    (hp2 : p2.Prime) (lp2 : p1 + 2 ≤ p2) (he2 : 0 < e2)
    (hp3 : p3.Prime) (lp3 : p2 + 2 ≤ p3) (he3 : 0 < e3)
    (hp4 : p4.Prime) (lp4 : p3 + 2 ≤ p4) (he4 : 0 < e4)
    (hlt : PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hw : (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird)
    (hd : ∀ d ∈ (PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient) : False := by
  let A := PF b1 b2 b3
  change A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 at hlt
  change (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).Weird at hw
  change ∀ d ∈ (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4).properDivisors, d.Deficient at hd
  have sp1 : p1 ≤ p1 ^ e1 := Nat.le_self_pow he1.ne' _
  have sp2 : p2 ≤ p2 ^ e2 := Nat.le_self_pow he2.ne' _
  have sp3 : p3 ≤ p3 ^ e3 := Nat.le_self_pow he3.ne' _
  have sp4 : p4 ≤ p4 ^ e4 := Nat.le_self_pow he4.ne' _
  have small : PF b1 b2 b3 * (21 * 23 * 25 * 27) < 10 ^ 21 := by
    change A * (21 * 23 * 25 * 27) < 10 ^ 21
    rw [show A * (21 * 23 * 25 * 27) = A * 21 * 23 * 25 * 27 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  obtain ⟨hbase, cert⟩ := checkedRange h1 h2 h3 small
  obtain ⟨s₁, s₂, s₃⟩ := of_decide_eq_true hbase
  have base := good_prefix s₁ s₂ s₃
  have startLE := P0_le (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have startDiv := P0_dvd (show 1 ≤ b1 by omega) (show 1 ≤ b2 by omega) (show 1 ≤ b3 by omega)
  have le0 : 1995 ≤ A := startLE
  have da0 : 1995 ∣ A := startDiv
  have ha : 1995 ≤ A := by omega
  have sa : 0 < A := by omega
  have sigma : ∑ d ∈ A.divisors, d = SF b1 b2 b3 := by
    dsimp only [A]
    rw [sigPF]
  rw [← sigma] at cert
  have room0 : room 3 21 A (∑ d ∈ A.divisors, d) = true := by
    by_cases fit : 125000 ≤ A
    · exact room_big fit
    have tiny : PF b1 b2 b3 < 125000 := lt_of_not_ge fit
    have tiny0 : b1 < 4 := by
      by_contra! bad
      have le : 125000 ≤ PF 4 1 1 := by decide
      exact tiny.not_ge (le.trans (by unfold PF; gcongr <;> omega))
    have tiny1 : b2 < 4 := by
      by_contra! bad
      have le : 125000 ≤ PF 1 4 1 := by decide
      exact tiny.not_ge (le.trans (by unfold PF; gcongr <;> omega))
    have tiny2 : b3 < 3 := by
      by_contra! bad
      have le : 125000 ≤ PF 1 1 3 := by decide
      exact tiny.not_ge (le.trans (by unfold PF; gcongr <;> omega))
    rw [sigma]
    unfold A
    interval_cases b1 <;> interval_cases b2 <;> interval_cases b3 <;> decide +kernel
  have cp1 : ¬ p1 ∣ A :=
    (ndvdPF hp1 (by omega))
  have cp2 : ¬ p2 ∣ A * p1 ^ e1 :=
    (ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega)))
  have cp3 : ¬ p3 ∣ A * p1 ^ e1 * p2 ^ e2 :=
    (ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega)))
  have cp4 : ¬ p4 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega)))
  have cap1 : A * p1 ^ 4 < 10 ^ 21 := by
    rw [show A * p1 ^ 4 = A * p1 * p1 * p1 * p1 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have width1 : 4 * p1 + 38 ≤ A := by
    by_contra! hwide
    have high : ceilingQ (A) ≤ p1 := by unfold ceilingQ; omega
    have raw : rawTail 3 (ceilingQ (A)) (A) (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
      simp only [rawTail]
      exact ⟨p1, e1, hp1, high, cp1, he1,
          p2, e2, hp2, lp2, cp2, he2,
          p3, e3, hp3, lp3, cp3, he3,
          p4, e4, rfl, hp4, lp4, cp4, he4⟩
    have smallSum : (∑ d ∈ (A).divisors, d) < 2*(A) := by
      by_contra! nondef
      refine nd_contra hd (((((dvd_refl (A)).mul_right _).mul_right _).mul_right _).mul_right _) ?_ nondef
      have a1 : A < A * p1 ^ e1 := lt_mul_of_one_lt_right (by omega) (by omega)
      have a2 := Nat.le_mul_of_pos_right (A * p1 ^ e1) (by omega : 0 < p2^e2)
      have a3 := Nat.le_mul_of_pos_right (A * p1 ^ e1 * p2 ^ e2) (by omega : 0 < p3^e3)
      have a4 := Nat.le_mul_of_pos_right (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (by omega : 0 < p4^e4)
      omega
    have bigGate : 125000 ≤ A :=
      room_test room0 (by omega) smallSum raw hw.1
    exact (not_le.mpr hwide) (size_ok (QB := 9458) cap1 bigGate (by decide) (by decide))
  have interval1 := grow (show 1995 ≤ A by omega) da0
    base.1 base.2 hp1 cp1 (by omega) width1 e1
  have le1 : 1995 * 21 ≤ A * p1 ^ e1 :=
    Nat.mul_le_mul le0 (by omega)
  have da1 : 1995 ∣ A * p1 ^ e1 := da0.mul_right _
  have cap2 : A * p1 ^ e1 * p2 ^ 3 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ 3 = A * p1 ^ e1 * p2 * p2 * p2 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have room1 := room_next room0 (by omega) hp1 lp1 (by omega) cp1 he1 (by decide)
  have width2 : 4 * p2 + 38 ≤ A * p1 ^ e1 := by
    by_contra! hwide
    have high : ceilingQ (A * p1 ^ e1) ≤ p2 := by unfold ceilingQ; omega
    have raw : rawTail 2 (ceilingQ (A * p1 ^ e1)) (A * p1 ^ e1) (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
      simp only [rawTail]
      exact ⟨p2, e2, hp2, high, cp2, he2,
          p3, e3, hp3, lp3, cp3, he3,
          p4, e4, rfl, hp4, lp4, cp4, he4⟩
    have smallSum : (∑ d ∈ (A * p1 ^ e1).divisors, d) < 2*(A * p1 ^ e1) := by
      by_contra! nondef
      refine nd_contra hd ((((dvd_refl (A * p1 ^ e1)).mul_right _).mul_right _).mul_right _) ?_ nondef
      have a2 : A * p1 ^ e1 < A * p1 ^ e1 * p2 ^ e2 := lt_mul_of_one_lt_right (by omega) (by omega)
      have a3 := Nat.le_mul_of_pos_right (A * p1 ^ e1 * p2 ^ e2) (by omega : 0 < p3^e3)
      have a4 := Nat.le_mul_of_pos_right (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (by omega : 0 < p4^e4)
      omega
    have bigGate : 2200000 ≤ A * p1 ^ e1 :=
      room_test room1 (by omega) smallSum raw hw.1
    exact (not_le.mpr hwide) (size_ok (QB := 76889) cap2 bigGate (by decide) (by decide))
  have interval2 := grow (show 1995 ≤ A * p1 ^ e1 by omega) da1
    interval1.1 interval1.2 hp2 cp2 (by omega) width2 e2
  have le2 : 41895 * 23 ≤ A * p1 ^ e1 * p2 ^ e2 :=
    Nat.mul_le_mul le1 (by omega)
  have da2 : 1995 ∣ A * p1 ^ e1 * p2 ^ e2 := da1.mul_right _
  have cap3 : A * p1 ^ e1 * p2 ^ e2 * p3 ^ 2 < 10 ^ 21 := by
    rw [show A * p1 ^ e1 * p2 ^ e2 * p3 ^ 2 = A * p1 ^ e1 * p2 ^ e2 * p3 * p3 by ring]
    exact lt_of_le_of_lt (by gcongr <;> omega) hlt
  have room2 := room_next room1 (by omega) hp2 lp2 (by omega) cp2 he2 (by decide)
  have width3 : 4 * p3 + 38 ≤ A * p1 ^ e1 * p2 ^ e2 := by
    by_contra! hwide
    have high : ceilingQ (A * p1 ^ e1 * p2 ^ e2) ≤ p3 := by unfold ceilingQ; omega
    have raw : rawTail 1 (ceilingQ (A * p1 ^ e1 * p2 ^ e2)) (A * p1 ^ e1 * p2 ^ e2) (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
      simp only [rawTail]
      exact ⟨p3, e3, hp3, high, cp3, he3,
          p4, e4, rfl, hp4, lp4, cp4, he4⟩
    have smallSum : (∑ d ∈ (A * p1 ^ e1 * p2 ^ e2).divisors, d) < 2*(A * p1 ^ e1 * p2 ^ e2) := by
      by_contra! nondef
      refine nd_contra hd (((dvd_refl (A * p1 ^ e1 * p2 ^ e2)).mul_right _).mul_right _) ?_ nondef
      have a3 : A * p1 ^ e1 * p2 ^ e2 < A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := lt_mul_of_one_lt_right (by omega) (by omega)
      have a4 := Nat.le_mul_of_pos_right (A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) (by omega : 0 < p4^e4)
      omega
    have bigGate : 41000000 ≤ A * p1 ^ e1 * p2 ^ e2 :=
      room_test room2 (by omega) smallSum raw hw.1
    exact (not_le.mpr hwide) (size_ok (QB := 4938648) cap3 bigGate (by decide) (by decide))
  have interval3 := grow (show 1995 ≤ A * p1 ^ e1 * p2 ^ e2 by omega) da2
    interval2.1 interval2.2 hp3 cp3 (by omega) width3 e3
  have le3 : 963585 * 25 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    Nat.mul_le_mul le2 (by omega)
  have da3 : 1995 ∣ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := da2.mul_right _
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
      exact hw.2 (finish (show 1995 ≤ A * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 by omega) da3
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

end OddWeirdNs968

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1.H2]
  intro xs ys hm _
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, ⟨xx, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨-, rfl, hb1⟩, ⟨-, rfl, hb2⟩, ⟨-, rfl, hb3⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, ⟨yx, ys⟩⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨lp1, -, hp1, -, he1, lp2, -, hp2, -, he2, lp3, -, hp3, -, he3, lp4, -, hp4, -, he4, -⟩ := ht
  have heq : (([(3, 1), (5, b1), (7, b2), (19, b3)] ++
      [(p1, e1), (p2, e2), (p3, e3), (p4, e4)] : List (ℕ × ℕ)).map fun (a, b) => a ^ b).prod =
      OddWeirdNs968.PF b1 b2 b3 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
    simp only [OddWeirdNs968.PF, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [heq]
  exact OddWeirdNs968.closeBranch hb1 hb2 hb3 hp1 lp1 he1 hp2 lp2 he2 hp3 lp3 he3 hp4 lp4 he4

