import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3

/-!
Fang, Theorem 1.1. Nine distinct primes with 3³, 7 and no factor 5.

Extract the ordered prime powers and apply the four supplied exclusions
with their exact cutoffs. The remaining prefixes start with 3³, 7, 11
and either 13 or 17. A nondeficient proper subproduct forces the next
prime to be at least 45. Propagate a central interval of subset sums
across all prime powers, reducing weirdness to four possible excesses.
For each such excess test prefix deficiency, the size bound, and
congruences of the residual cofactor at up to three further primes.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 2079.
namespace WeirdNine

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


/- ### Subset sums grow along a coprime prime power (threshold 27) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 26]

private def bad (b : ℕ) : Bool := holes.contains b
private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 20 => [9, 11]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 9, 11]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 26 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2079 % x = 0 ∧ x < 2079 := by decide

private lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma small_rep {B b : ℕ} (hP0 : 2079 ∣ B) (hB : 2079 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 27 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 27) q
  have hml := Nat.mod_lt (t - 27) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 27 ≤ a ∧ a ≤ 3 * q + 26 ∧
      (b < 27 → bad b = false) ∧ q * b + 27 ≤ t := by
    by_cases hbad : (t - 27) / q < 27 ∧ bad ((t - 27) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 27) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 27) / q) ≤ q * ((t - 27) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 27) / q - shf ((t - 27) / q)) =
          q * ((t - 27) / q) - q * shf ((t - 27) / q) := Nat.mul_sub _ _ _
      exact ⟨27 + (t - 27) % q + q * shf ((t - 27) / q), (t - 27) / q - shf ((t - 27) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨27 + (t - 27) % q, (t - 27) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 27) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 27 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 27 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1800/1000 -/

private lemma grow' {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1800 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 13 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 2079 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1800 * A) = 1800 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1800 * (A * q ^ e) = (1800 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 13 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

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
  (decide (S < P + 54) ||
    containedB [(27, S - P - 27)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1800 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- Information propagated across a new prime power. -/
private structure Covered (A S : ℕ) : Prop where
  lower : 2079 ≤ A
  factor : 2079 ∣ A
  total : ∑ d ∈ A.divisors, d = S
  interval : PP A
  ratio : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma extend {A S p : ℕ} (h : Covered A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 13 ≤ p) (hsize : 4*p+61 ≤ A) (e : ℕ) :
    Covered (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma small_gap {n : ℕ} (hn : 2079 ≤ n) (hd : 2079 ∣ n) (hw : n.Weird)
    (hPP : PP n)  :
    ∃ t ∈ holes, ∑ d ∈ n.divisors, d = 2 * n + t := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 27 with h | h
    · apply small_rep hd hn h
      by_contra he
      have hb : e ∈ holes := List.contains_iff_mem.mp (show bad e = true by simpa using he)
      apply hne
      refine ⟨e, hb, ?_⟩
      dsimp only [e]
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 45 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 45 → ¬ q ∣ i := by
    intro i hi hi' hm
    have := Nat.le_of_dvd hi hm
    omega
  simp only [nd 2 (by decide) (by decide), nd 3 (by decide) (by decide),
    nd 5 (by decide) (by decide), nd 7 (by decide) (by decide),
    nd 11 (by decide) (by decide), nd 13 (by decide) (by decide),
    nd 17 (by decide) (by decide), nd 19 (by decide) (by decide),
    nd 23 (by decide) (by decide), nd 29 (by decide) (by decide),
    nd 31 (by decide) (by decide), nd 37 (by decide) (by decide),
    nd 41 (by decide) (by decide), nd 43 (by decide) (by decide), or_self, not_false_eq_true]

private def scan (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && scan f n

private lemma scan_ok {f : ℕ → Bool} {n : ℕ} (h : scan f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private def reject (A S t x : ℕ) : Bool :=
  let R := x / t
  decide (t * (10^21 / A) < x) || Nat.gcd wheel R != 1 ||
    (R % 4 != 1 && (2 * A * R + t) / S % 4 != 0)

private def residueTest (A S t : ℕ) : Bool :=
  let g := Nat.gcd (2*A) S
  let w := coeff S 90 (2*A) S 1 0 * (t / g)
  let m := (t*w) % S
  t % g != 0 || ((2*A*w % S == t % S) && decide (t * (10^21 / A) < 2*S) &&
    reject A S t (S-m) && reject A S t (2*S-m))

private def Clean (R T : ℕ) : Prop :=
  wheel.Coprime R ∧ (R % 4 = 1 ∨ T % 4 = 0)

private lemma clean_mul {R T U V : ℕ} (h : Clean R T) (k : Clean U V) :
    Clean (R*U) (T*V) := by
  refine ⟨h.1.mul_right k.1, ?_⟩
  rcases h.2 with h1 | h1
  · rcases k.2 with h2 | h2
    · left; rw [Nat.mul_mod, h1, h2]
    · right; rw [Nat.mul_mod, h2, mul_zero, Nat.zero_mod]
  · right; rw [Nat.mul_mod, h1, zero_mul, Nat.zero_mod]

private lemma clean_power {p : ℕ} (hp : p.Prime) (h : 45 ≤ p) (i : ℕ) :
    Clean (p^i) (sigmaPE p i) := by
  refine ⟨(wheel_ok hp h).pow_right i, ?_⟩
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 2 hd with he | he <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp4 | hp4
  · left; rw [Nat.pow_mod, hp4, one_pow]; decide
  · have aux : (p^i % 4 = 1 ∧ sigmaPE p i % 4 = 1) ∨
        (p^i % 4 = 3 ∧ sigmaPE p i % 4 = 0) := by
      induction i with
      | zero => simp [sigmaPE]
      | succ i ih =>
        rw [pow_succ, sigmaPE_succ_eq]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [Nat.mul_mod, hi, hp4, Nat.add_mod, Nat.mul_mod p, hp4, hs]
          decide
        · left
          rw [Nat.mul_mod, hi, hp4, Nat.add_mod, Nat.mul_mod p, hp4, hs]
          decide
    exact aux.imp And.left And.right

private lemma residue_false {A S t R T : ℕ} (ha : 0 < A) (hs : 0 < S) (ht : 0 < t)
    (hr : 0 < R) (hc : A * R < 10^21) (hw : Clean R T)
    (h : S*T = 2*A*R+t) : residueTest A S t = false := by
  let w := coeff S 90 (2*A) S 1 0 * (t / Nat.gcd (2*A) S)
  let m := t*w % S
  have hg : Nat.gcd (2*A) S ∣ t :=
    (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (show S ∣ 2*A*R+t from ⟨T,h.symm⟩))
  have hcap : R ≤ 10^21 / A := (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hc.le)
  have hre : reject A S t (t * R) = false := by
    have hcop : Nat.gcd wheel R = 1 := hw.1
    have H := Nat.not_lt.mpr (Nat.mul_le_mul_left t hcap)
    simp only [reject, Nat.mul_div_cancel_left _ ht, hcop, bne_self_eq_false,
      decide_eq_false H, Bool.false_or, ← h, Nat.mul_div_cancel_left _ hs]
    rcases hw.2 with h4 | h4 <;> simp [h4]
  by_contra he
  have hx : residueTest A S t = true := by simpa using he
  simp only [residueTest, Nat.mod_eq_zero_of_dvd hg, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨hco, hc2⟩, h1⟩, h2⟩ := hx
  have hco' : 2*A*w ≡ t [MOD S] := hco
  have hm := (hco'.mul_right R).add (Nat.mod_modEq (t*w) S).symm
  rw [show 2*A*w*R+t*w = (2*A*R+t)*w by ring, ← h] at hm
  have hdiv : S ∣ t * R + m := Nat.modEq_zero_iff_dvd.mp
    (hm.symm.trans ((dvd_mul_right S T).mul_right w).modEq_zero_nat)
  have hm' : m < S := Nat.mod_lt _ hs
  change reject A S t (S-m) = true at h1
  change reject A S t (2*S-m) = true at h2
  have hm0 := Nat.mul_pos ht hr
  have hlim := Nat.mul_le_mul_left t hcap
  obtain ⟨k,hk⟩ := hdiv
  have hk3 : k < 3 := by
    by_contra! hk'
    have := Nat.mul_le_mul_left S hk'
    omega
  have hcases : k = 1 ∨ k = 2 := by
    have : k ≠ 0 := by rintro rfl; simp at hk; omega
    omega
  rcases hcases with rfl | rfl
  · rw [show S - m = t * R by omega, hre] at h1
    contradiction
  · rw [show 2 * S - m = t * R by omega, hre] at h2
    contradiction

private def first (i j k b : ℕ) := 27 * 7^i * 11^j * k^b
private def firstSum (i j k b : ℕ) :=
  40 * sigmaPE 7 i * sigmaPE 11 j * sigmaPE k b

private def cut (A S t m p : ℕ) : Bool :=
  decide (10^21 ≤ A * p^m) || decide (2*A ≤ S) || residueTest A S t

private def outside (A m : ℕ) (cond : Bool) (n : ℕ) : Bool :=
  cond || decide (10^21 ≤ A * n^m)

private def expand (A S m lo cap : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  scan (fun j =>
    let p := lo+j
    decide (10^21 ≤ A * p^m) || Nat.gcd wheel p != 1 ||
      scan (fun d => f p (A * p^(d+1)) (S * sigmaPE p (d+1))) 6) (cap-lo)

private def afterQ (t q A S : ℕ) : Bool :=
  cut A S t 3 (q+2) ||
    (outside A 3 false 5100 &&
      expand A S 3 (q+2) 5100 (fun r X Y => cut X Y t 2 (r+2)))

private def afterP (small : Bool) (t p A S : ℕ) : Bool :=
  let cond := small && p == 61
  let cap := if cond then 501 else 2600
  cut A S t 4 (p+2) ||
    (outside A 4 cond cap && expand A S 4 (p+2) cap (afterQ t))

private def row (i j k b : ℕ) : Bool :=
  let A := first i j k b
  let S := firstSum i j k b
  let cond := i == 1 && k == 17 && b == 2
  let cap := if cond then 73 else 2100
  decide (10^21 ≤ A * 45^5) || decide (2*A ≤ S) ||
    ((i == 1 || j == 1) && holes.all (fun t =>
      residueTest A S t || (outside A 5 cond cap &&
        expand A S 5 45 cap (afterP (cond && j == 1) t))))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
private lemma allRows :
    [13,17].all (fun k => scan (fun a => scan (fun b =>
      scan (fun c => row (a+1) (b+1) k (c+1)) 8) 8) 10) = true :=
  by decide +kernel

private def seed (i j : ℕ) := 27 * 7^i * 11^j
private def seedSum (i j : ℕ) := 40 * sigmaPE 7 i * sigmaPE 11 j

private def trial (i j : ℕ) := baseOK (seed i j) (seedSum i j) [(3,3),(7,i),(11,j)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private lemma seeds :
    (scan (fun i => trial (i+1) 1) 10 && scan (fun j => trial 1 (j+1)) 8) = true :=
  by decide +kernel

private lemma seed_sum (i j : ℕ) : ∑ d ∈ (seed i j).divisors, d = seedSum i j := by
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h11' : ¬11 ∣ 27 * 7^i := ndvd_mul2 h11 (by decide) (ndvd_pow h11 h7 (by decide))
  have h27 : ∑ d ∈ (27 : ℕ).divisors, d = 40 := by
    rw [show (27 : ℕ) = 3^3 by decide, sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
    decide
  rw [seed, seedSum, sig_mul_pow h11 h11' j, sig_mul_pow (A := 27) h7 (by decide) i, h27]

private lemma seed_free {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) (i j : ℕ) :
    ¬ p ∣ seed i j := by
  unfold seed
  rw [show (27 : ℕ) = 3^3 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 7) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 11) (by omega))

private lemma first_sum {k : ℕ} (hk : k.Prime) (hk0 : 13 ≤ k) (i j b : ℕ) :
    ∑ d ∈ (first i j k b).divisors, d = firstSum i j k b := by
  change ∑ d ∈ (seed i j * k^b).divisors, d = seedSum i j * sigmaPE k b
  rw [sig_mul_pow hk (seed_free hk hk0 i j) b, seed_sum]

private lemma start_covered {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hi' : i ≤ 10) (hj' : j ≤ 8) (hor : i = 1 ∨ j = 1) :
    Covered (seed i j) (seedSum i j) := by
  have ht : trial i j = true := by
    have hseed := seeds
    rw [Bool.and_eq_true] at hseed
    obtain ⟨hx,hy⟩ := hseed
    rcases hor with rfl | rfl
    · have hs := scan_ok hy (i := j-1) (by omega)
      rwa [Nat.sub_add_cancel hj] at hs
    · have hs := scan_ok hx (i := i-1) (by omega)
      rwa [Nat.sub_add_cancel hi] at hs
  have hs := seed_sum i j
  have hp := pp_of_baseOK hs ht
  have hd : 2079 ∣ seed i j :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27) (dvd_pow_self 7 (by omega : i ≠ 0)))
      (dvd_pow_self 11 (by omega : j ≠ 0))
  have hpos : 0 < seed i j := by unfold seed; positivity
  exact ⟨Nat.le_of_dvd hpos hd,hd,hs,hp.1,hp.2⟩

private lemma deficient_prefix {A S R : ℕ} (hp : 0 < A) (hR : 1 < R)
    (h : ∑ x ∈ A.divisors, x = S)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : S < 2*A := by
  have hdef := hd A (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hR hp⟩)
  unfold Nat.Deficient at hdef
  have hsplit := sum_div_split hp
  omega

private lemma cut_false {A S t R T m p : ℕ}
    (hA : Covered A S) (ht : 0 < t) (hR : 1 < R) (hpow : p^m ≤ R)
    (hc : A * R < 10^21) (hw : Clean R T) (h : S * T = 2*A*R+t)
    (hd : ∀ x ∈ (A*R).properDivisors, x.Deficient) : cut A S t m p = false := by
  have hp : 0 < A := lt_of_lt_of_le (by decide : 0 < 2079) hA.lower
  have hdef := deficient_prefix hp hR hA.total hd
  have hsplit := sum_div_split hp
  rw [hA.total] at hsplit
  have hn := residue_false hp (by omega : 0 < S) ht (by omega) hc hw h
  have hsm := lt_of_le_of_lt (Nat.mul_le_mul_left A hpow) hc
  simp only [cut, decide_eq_false (Nat.not_le.mpr hsm), decide_eq_false (Nat.not_le.mpr hdef), hn,
    Bool.or_self]

private lemma expand_ok {A S m lo cap p e : ℕ} {cond : Bool} {f : ℕ → ℕ → ℕ → Bool}
    (ht : (outside A m cond cap && expand A S m lo cap f) = true)
    (hk : cond = true → p < cap)
    (hp : p.Prime) (hl : 45 ≤ p) (hlo : lo ≤ p) (hs : A * p^m < 10^21)
    (he : 1 ≤ e) (he' : e ≤ 6) : f p (A * p^e) (S * sigmaPE p e) = true := by
  rw [Bool.and_eq_true, outside, Bool.or_eq_true, decide_eq_true_eq] at ht
  have hcap : p < cap := by
    rcases ht.1 with hx | hx
    · exact hk hx
    · by_contra! h
      have hh := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h m)
      omega
  have hx := scan_ok ht.2 (i := p-lo) (by omega)
  have hw : Nat.gcd wheel p = 1 := wheel_ok hp hl
  simp only [Nat.add_sub_of_le hlo, decide_eq_false (Nat.not_le.mpr hs),
    hw, bne_self_eq_false, Bool.false_or] at hx
  have hd := scan_ok hx (i := e-1) (by omega)
  rwa [Nat.sub_add_cancel he] at hd

private lemma choose {i j k b : ℕ} (hk : k ∈ [13,17])
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b)
    (hcap : first i j k b * 45^5 < 10^21)
    (hs : firstSum i j k b < 2 * first i j k b) :
    i ≤ 10 ∧ j ≤ 8 ∧ b ≤ 8 ∧ (i = 1 ∨ j = 1) ∧ row i j k b = true := by
  have hk0 : 13 ≤ k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have h7 := Nat.le_self_pow (by omega : i ≠ 0) 7
  have h11 := Nat.le_self_pow (by omega : j ≠ 0) 11
  have h13 := hk0.trans (Nat.le_self_pow (by omega : b ≠ 0) k)
  have hlim : ∀ x y z, x ≤ 7^i → y ≤ 11^j → z ≤ k^b → 27*x*y*z*45^5 < 10^21 :=
    fun x y z hx hy hz => lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy) hz)) hcap
  have hi' : i ≤ 10 := by
    by_contra! h
    exact absurd (hlim (7^11) 11 13 (Nat.pow_le_pow_right (by decide) h) h11 h13) (by decide)
  have hj' : j ≤ 8 := by
    by_contra! h
    exact absurd (hlim 7 (11^9) 13 h7 (Nat.pow_le_pow_right (by decide) h) h13) (by decide)
  have hb' : b ≤ 8 := by
    by_contra! h
    have hu := (Nat.pow_le_pow_left hk0 9).trans (Nat.pow_le_pow_right (by omega) h)
    exact absurd (hlim 7 11 (13^9) h7 h11 hu) (by decide)
  have hx := scan_ok (List.all_eq_true.mp allRows k hk) (i := i-1) (by omega)
  have hy := scan_ok hx (i := j-1) (by omega)
  have hz := scan_ok hy (i := b-1) (by omega)
  rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, Nat.sub_add_cancel hb] at hz
  refine ⟨hi',hj',hb',?_,hz⟩
  simp only [row, decide_eq_false (Nat.not_le.mpr hcap), decide_eq_false (Nat.not_le.mpr hs),
    Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
  exact hz.1

set_option maxHeartbeats 1000000 in
private lemma no_row {i j k b p q r d e f t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp0 : 45 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hd' : d ≤ 6) (he' : e ≤ 6) (hf' : f ≤ 6)
    (hp73 : i = 1 → k = 17 → b = 2 → p < 73)
    (hq501 : i = 1 → k = 17 → b = 2 → j = 1 → p = 61 → q < 501)
    (hrow : row i j k b = true) (ht : t ∈ holes)
    (h5 : first i j k b * p^5 < 10^21)
    (h4 : first i j k b * p^d * q^4 < 10^21)
    (h3 : first i j k b * p^d * q^e * r^3 < 10^21)
    (h0 : cut (first i j k b) (firstSum i j k b) t 5 45 = false)
    (h1 : cut (first i j k b * p^d) (firstSum i j k b * sigmaPE p d) t 4 (p+2) = false)
    (h2 : cut (first i j k b * p^d * q^e)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e) t 3 (q+2) = false)
    (h3' : cut (first i j k b * p^d * q^e * r^f)
      (firstSum i j k b * sigmaPE p d * sigmaPE q e * sigmaPE r f) t 2 (r+2) = false) :
    False := by
  simp only [cut, Bool.or_eq_false_iff] at h0
  simp only [row, h0.1, Bool.false_or, Bool.and_eq_true] at hrow
  have hbr := List.all_eq_true.mp hrow.2 t ht
  simp only [h0.2, Bool.false_or] at hbr
  have hpc := expand_ok hbr (p := p) (e := d) (by
    simp only [Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨hi,hk⟩,hb⟩
    simp [hi,hk,hb,hp73 hi hk hb]) hp hp0 hp0 h5 hd hd'
  simp only [afterP, h1, Bool.false_or] at hpc
  have hqc := expand_ok hpc (p := q) (e := e) (by
    simp only [Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨⟨⟨hi,hk⟩,hb⟩,hj⟩,htp⟩
    simpa [hi,hk,hb,hj,htp] using hq501 hi hk hb hj htp) hq (by omega) hq0 h4 he he'
  simp only [afterQ, h2, Bool.false_or] at hqc
  have hrc := expand_ok hqc (p := r) (e := f) (by simp) hr (by omega) hr0 h3 hf hf'
  simp only [h3', Bool.false_eq_true] at hrc

set_option maxHeartbeats 2200000 in
private lemma ruled_out {i j k b p q r s u d e f g h : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hk : k.Prime) (hks : k ∈ [13,17])
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hu : u.Prime)
    (hp0 : 45 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r) (hs0 : r+2 ≤ s) (hu0 : s+2 ≤ u)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hp73 : i = 1 → k = 17 → b = 2 → p < 73)
    (hq501 : i = 1 → k = 17 → b = 2 → j = 1 → p = 61 → q < 501)
    (hlt : first i j k b * (p^d * (q^e * (r^f * (s^g * u^h)))) < 10^21)
    (hw : (first i j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).Weird)
    (hdef : ∀ x ∈ (first i j k b * (p^d * (q^e * (r^f * (s^g * u^h))))).properDivisors, x.Deficient) : False := by
  have hk0 : 13 ≤ k ∧ k ≤ 17 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hks
    omega
  let A := first i j k b
  have hA0 : 27027 ≤ A := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27
    (Nat.le_self_pow (by omega : i ≠ 0) 7)) (Nat.le_self_pow (by omega : j ≠ 0) 11))
    (hk0.1.trans (Nat.le_self_pow (by omega : b ≠ 0) _))
  have hpd : p ≤ p^d := Nat.le_self_pow (by omega) _
  have wp : 45 ≤ p^d := (show 45 ≤ p by omega).trans hpd
  have hqe : q ≤ q^e := Nat.le_self_pow (by omega) _
  have wq : 45 ≤ q^e := (show 45 ≤ q by omega).trans hqe
  have hrf : r ≤ r^f := Nat.le_self_pow (by omega) _
  have wr : 45 ≤ r^f := (show 45 ≤ r by omega).trans hrf
  have hsg : s ≤ s^g := Nat.le_self_pow (by omega) _
  have ws : 45 ≤ s^g := (show 45 ≤ s by omega).trans hsg
  have huh : u ≤ u^h := Nat.le_self_pow (by omega) _
  have wu : 45 ≤ u^h := (show 45 ≤ u by omega).trans huh
  have hmin : 45^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := by
    rw [show (45:ℕ)^5 = 45*(45*(45*(45*45))) by decide]
    exact Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu)))
  have hbound := lt_of_le_of_lt (Nat.mul_le_mul_left (first i j k b) hmin) hlt
  have hsm := deficient_prefix (show 0 < A by omega)
    (show 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) by omega) (first_sum hk hk0.1 i j b) hdef
  obtain ⟨hi',hj',-,hor,hrow⟩ := choose hks hi hj hb hbound hsm
  have hseed := start_covered hi hj hi' hj' hor
  have h0 : Covered A (firstSum i j k b) := extend hseed hk (seed_free hk hk0.1 i j)
    hk0.1 (le_trans (show 4*k+61 ≤ 2079 by omega) hseed.lower) b
  have hd6 : d ≤ 6 := by
    by_contra! hc
    have hz : 45^7 ≤ p^d := (Nat.pow_le_pow_left (by omega : 45 ≤ p) 7).trans
      (Nat.pow_le_pow_right hp.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul hz (Nat.mul_le_mul wq (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))) hlt
    exact absurd hn (by decide)
  have hmin5 : p^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := by
    rw [show p^5 = (p * (p * (p * (p * p)))) by ring]
    exact (Nat.mul_le_mul hpd (Nat.mul_le_mul ((show p ≤ q by omega).trans hqe) (Nat.mul_le_mul ((show p ≤ r by omega).trans hrf) (Nat.mul_le_mul ((show p ≤ s by omega).trans hsg) ((show p ≤ u by omega).trans huh)))))
  have hc5 : A * p^5 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin5) (by simpa only [A,mul_assoc] using hlt)
  have hpmax : p < 2100 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.pow_le_pow_left hc 5)) hc5) (by decide)
  have h1 := extend h0 hp (ndvd_mul2 hp (seed_free hp (by omega) i j) (ndvd_pow hp hk (by omega)))
    (by omega) (show 4*p+61 ≤ A by omega) d
  have hA1 : 1216215 ≤ A * p^d := Nat.mul_le_mul hA0 wp
  have he6 : e ≤ 6 := by
    by_contra! hc
    have hz : 45^7 ≤ q^e := (Nat.pow_le_pow_left (by omega : 45 ≤ q) 7).trans
      (Nat.pow_le_pow_right hq.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul hz (Nat.mul_le_mul wr (Nat.mul_le_mul ws wu))))) hlt
    exact absurd hn (by decide)
  have hmin4 : q^4 ≤ (q^e * (r^f * (s^g * u^h))) := by
    rw [show q^4 = (q * (q * (q * q))) by ring]
    exact (Nat.mul_le_mul hqe (Nat.mul_le_mul ((show q ≤ r by omega).trans hrf) (Nat.mul_le_mul ((show q ≤ s by omega).trans hsg) ((show q ≤ u by omega).trans huh))))
  have hc4 : A * p^d * q^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin4) (by simpa only [A,mul_assoc] using hlt)
  have hqmax : q < 6000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA1 (Nat.pow_le_pow_left hc 4)) hc4) (by decide)
  have h2 := extend h1 hq (ndvd_mul2 hq (ndvd_mul2 hq (seed_free hq (by omega) i j) (ndvd_pow hq hk (by omega)))
    (ndvd_pow hq hp (by omega)))
    (by omega) (show 4*q+61 ≤ A * p^d by omega) e
  have hA2 : 54729675 ≤ A * p^d * q^e := Nat.mul_le_mul hA1 wq
  have hf6 : f ≤ 6 := by
    by_contra! hc
    have hz : 45^7 ≤ r^f := (Nat.pow_le_pow_left (by omega : 45 ≤ r) 7).trans
      (Nat.pow_le_pow_right hr.pos hc)
    have hn := lt_of_le_of_lt (Nat.mul_le_mul hA0 (Nat.mul_le_mul wp (Nat.mul_le_mul wq (Nat.mul_le_mul hz (Nat.mul_le_mul ws wu))))) hlt
    exact absurd hn (by decide)
  have hmin3 : r^3 ≤ (r^f * (s^g * u^h)) := by
    rw [show r^3 = (r * (r * r)) by ring]
    exact (Nat.mul_le_mul hrf (Nat.mul_le_mul ((show r ≤ s by omega).trans hsg) ((show r ≤ u by omega).trans huh)))
  have hc3 : A * p^d * q^e * r^3 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin3) (by simpa only [A,mul_assoc] using hlt)
  have hrmax : r < 30000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA2 (Nat.pow_le_pow_left hc 3)) hc3) (by decide)
  have h3 := extend h2 hr (ndvd_mul2 hr (ndvd_mul2 hr (ndvd_mul2 hr (seed_free hr (by omega) i j) (ndvd_pow hr hk (by omega)))
    (ndvd_pow hr hp (by omega)))
    (ndvd_pow hr hq (by omega)))
    (by omega) (show 4*r+61 ≤ A * p^d * q^e by omega) f
  have hA3 : 2462835375 ≤ A * p^d * q^e * r^f := Nat.mul_le_mul hA2 wr
  have hmin2 : s^2 ≤ (s^g * u^h) := by
    rw [show s^2 = (s * s) by ring]
    exact (Nat.mul_le_mul hsg ((show s ≤ u by omega).trans huh))
  have hc2 : A * p^d * q^e * r^f * s^2 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin2) (by simpa only [A,mul_assoc] using hlt)
  have hsmax : s < 700000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA3 (Nat.pow_le_pow_left hc 2)) hc2) (by decide)
  have h4 := extend h3 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (ndvd_mul2 hs (seed_free hs (by omega) i j) (ndvd_pow hs hk (by omega)))
    (ndvd_pow hs hp (by omega)))
    (ndvd_pow hs hq (by omega)))
    (ndvd_pow hs hr (by omega)))
    (by omega) (show 4*s+61 ≤ A * p^d * q^e * r^f by omega) g
  have hA4 : 110827591875 ≤ A * p^d * q^e * r^f * s^g := Nat.mul_le_mul hA3 ws
  have hmin1 : u^1 ≤ u^h := by
    rw [show u^1 = u by ring]
    exact huh
  have hc1 : A * p^d * q^e * r^f * s^g * u^1 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin1) (by simpa only [A,mul_assoc] using hlt)
  have humax : u < 10000000000 := by
    by_contra! hc
    exact absurd (lt_of_le_of_lt (Nat.mul_le_mul hA4 (Nat.pow_le_pow_left hc 1)) hc1) (by decide)
  have h5 := extend h4 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (ndvd_mul2 hu (seed_free hu (by omega) i j) (ndvd_pow hu hk (by omega)))
    (ndvd_pow hu hp (by omega)))
    (ndvd_pow hu hq (by omega)))
    (ndvd_pow hu hr (by omega)))
    (ndvd_pow hu hs (by omega)))
    (by omega) (show 4*u+61 ≤ A * p^d * q^e * r^f * s^g by omega) h

  obtain ⟨t,ht,hex⟩ := small_gap h5.lower h5.factor
    (by simpa only [A,mul_assoc] using hw) h5.interval
  have heq := h5.total.symm.trans hex
  have ht0 : 0 < t := by
    simp only [holes,List.mem_cons,List.not_mem_nil,or_false] at ht
    omega
  have wsu := clean_mul (clean_power hs (by omega) g) (clean_power hu (by omega) h)
  have wrsu := clean_mul (clean_power hr (by omega) f) wsu
  have wqrsu := clean_mul (clean_power hq (by omega) e) wrsu
  have wpqrsu := clean_mul (clean_power hp hp0 d) wqrsu
  refine no_row hp hq hr hp0 hq0 hr0 hd he hf hd6 he6 hf6 hp73 hq501 hrow ht
    hc5 hc4 hc3 ?_ ?_ ?_ ?_
  · have hl : 45^5 ≤ (p^d * (q^e * (r^f * (s^g * u^h)))) := hmin
    have hpos : 1 < (p^d * (q^e * (r^f * (s^g * u^h)))) := lt_of_lt_of_le (by decide : 1 < 45^5)
      (le_trans (Nat.pow_le_pow_left (by omega) 5) hl)
    refine cut_false h0 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wpqrsu ?_
      (by simpa only [A,mul_assoc] using hdef)
    simpa only [A,mul_assoc] using heq
  · have hl : (p+2)^4 ≤ (q^e * (r^f * (s^g * u^h))) := (Nat.pow_le_pow_left hq0 4).trans hmin4
    have hpos : 1 < (q^e * (r^f * (s^g * u^h))) := lt_of_lt_of_le (by decide : 1 < 45^4)
      (le_trans (Nat.pow_le_pow_left (by omega) 4) hl)
    refine cut_false h1 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wqrsu ?_
      (by simpa only [A,mul_assoc] using hdef)
    simpa only [A,mul_assoc] using heq
  · have hl : (q+2)^3 ≤ (r^f * (s^g * u^h)) := (Nat.pow_le_pow_left hr0 3).trans hmin3
    have hpos : 1 < (r^f * (s^g * u^h)) := lt_of_lt_of_le (by decide : 1 < 45^3)
      (le_trans (Nat.pow_le_pow_left (by omega) 3) hl)
    refine cut_false h2 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wrsu ?_
      (by simpa only [A,mul_assoc] using hdef)
    simpa only [A,mul_assoc] using heq
  · have hl : (r+2)^2 ≤ (s^g * u^h) := (Nat.pow_le_pow_left hs0 2).trans hmin2
    have hpos : 1 < (s^g * u^h) := lt_of_lt_of_le (by decide : 1 < 45^2)
      (le_trans (Nat.pow_le_pow_left (by omega) 2) hl)
    refine cut_false h3 ht0 hpos hl (by simpa only [A,mul_assoc] using hlt) wsu ?_
      (by simpa only [A,mul_assoc] using hdef)
    simpa only [A,mul_assoc] using heq

private lemma early {i j k b p d R : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hk : k.Prime) (hks : k ∈ [13,17]) (hp : p.Prime) (hkp : k < p) (hR : 1 < R)
    (hdef : ∀ x ∈ (first i j k b * (p^d * R)).properDivisors, x.Deficient) : 45 ≤ p := by
  have hk0 : 13 ≤ k := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hks; omega
  by_contra! h
  have hfree : ¬p ∣ first 1 1 k 1 :=
    ndvd_mul2 hp (seed_free hp (by omega) 1 1) (ndvd_pow hp hk (by omega))
  have htot : ∑ x ∈ (first 1 1 k 1 * p^1).divisors, x = firstSum 1 1 k 1 * sigmaPE p 1 := by
    rw [sig_mul_pow hp hfree 1, first_sum hk hk0]
  have hdiv : first 1 1 k 1 * p^1 ∣ first i j k b * p^d :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 27)
      (pow_dvd_pow 7 hi)) (pow_dvd_pow 11 hj)) (pow_dvd_pow k hb)) (pow_dvd_pow p hd)
  have hpos : 0 < first i j k b * p^d := by
    have := hp.pos
    unfold first
    positivity
  have hlt := lt_of_le_of_lt (Nat.le_of_dvd hpos hdiv)
    (show first i j k b * p^d < first i j k b * p^d * R by
      simpa using Nat.mul_lt_mul_of_pos_left hR hpos)
  rw [← mul_assoc] at hdef
  have hdef' := hdef _ (Nat.mem_properDivisors.mpr ⟨hdiv.mul_right _,hlt⟩)
  unfold Nat.Deficient at hdef'
  have hs := sum_div_split (Nat.pos_of_dvd_of_pos hdiv hpos)
  rw [htot] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hks
  rcases hks with rfl | rfl <;> simp only [first, firstSum, sigmaPE, Nat.zero_add, pow_one] at hs hdef' <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

private theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p := by
  simp only [primeCoordinates, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨p, hp, rfl, rfl⟩

private theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) := by
  simpa only [primeCoordinates, List.pairwise_map] using n.primeFactors.sortedLT_sort.pairwise

private theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

private theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨hp, rfl⟩ := mem_primeCoordinates.mp hx
  exact ⟨Nat.prime_of_mem_primeFactors hp, by
    rw [Nat.pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp⟩

private theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 := by
  obtain ⟨p, a⟩ := x
  exact hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1)

private theorem primeCoordinates_prod_map (n : ℕ) (f : ℕ × ℕ → ℕ) :
    ((primeCoordinates n).map f).prod =
      ∏ p ∈ n.primeFactors, f (p, n.factorization p) := by
  rw [primeCoordinates, List.map_map, ← List.prod_toFinset _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  rfl

private theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n := by
  rw [primeCoordinates_prod_map]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma next_pair {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (hp : (x::y::l).Pairwise (fun u v => u.1 < v.1)) (hx : Odd x.1) (hy : Odd y.1) :
    x.1 + 2 ≤ y.1 ∧ (y::l).Pairwise (fun u v => u.1 < v.1) := by
  obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hp
  have hl := h1 y (by simp)
  have := Nat.odd_iff.mp hx
  have := Nat.odd_iff.mp hy
  exact ⟨by omega,h2⟩

private lemma third_small : ∀ l : ℕ, l < 13 → l.Prime → 9 ≤ l → l = 11 := by decide
private lemma fourth_small : ∀ k : ℕ, k < 19 → k.Prime → 13 ≤ k → k ∈ [13,17] := by decide

private lemma first_of_pairwise {x y : ℕ × ℕ} {l : List (ℕ × ℕ)}
    (h : (x::l).Pairwise (fun u v => u.1 < v.1)) (hm : y ∈ x::l) (hy : y.1 ≤ x.1) :
    x = y := by
  rcases List.mem_cons.mp hm with rfl | ht
  · rfl
  · exact False.elim (Nat.not_lt.mpr hy ((List.pairwise_cons.mp h).1 y ht))

private lemma data_of_mem {n : ℕ} (ho : Odd n) (h5 : ¬ 5 ∣ n)
    (x : ℕ × ℕ) (hx : x ∈ primeCoordinates n) :
    x.1.Prime ∧ Odd x.1 ∧ x.1 ≠ 5 ∧ 1 ≤ x.2 := by
  obtain ⟨hp,he⟩ := primeCoordinates_prime_pos hx
  refine ⟨hp,primeCoordinates_odd ho hx,?_,he⟩
  obtain ⟨p,e⟩ := x
  have h := Nat.dvd_of_mem_primeFactors (mem_primeCoordinates.mp hx).1
  exact fun heq => h5 (heq ▸ h)

end WeirdNine

open WeirdNine

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3.H1]
  rintro ⟨c13,c19,c73,c501⟩ n hlt ho ha hdef h3 hc h5 h7 hv
  by_contra hn
  have hw : n.Weird := ⟨ha, hn⟩
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have h3m : (3,3) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hn0⟩, hv.symm⟩
  have h7m : (7,n.factorization 7) ∈ primeCoordinates n :=
    mem_primeCoordinates.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h7,hn0⟩, rfl⟩
  have hlen := (primeCoordinates_length n).trans hc
  have htotal := primeCoordinates_prod hn0
  have hdata := data_of_mem ho h5
  have hpw := primeCoordinates_pairwise n
  have hpr : ∀ x ∈ primeCoordinates n, x.1.Prime := fun x hx => (hdata x hx).1
  generalize hhxs : primeCoordinates n = xs at hdata hlen htotal hpw hpr h3m h7m
  rcases xs with _ | ⟨⟨z,m⟩,_ | ⟨⟨y,i⟩,_ | ⟨⟨l,j⟩,_ | ⟨⟨k,b⟩,_ | ⟨⟨p,d⟩,_ | ⟨⟨q,e⟩,_ | ⟨⟨r,f⟩,_ | ⟨⟨s,g⟩,_ | ⟨⟨u,h⟩,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hdata
  obtain ⟨⟨hz,oz,nz,hm⟩,⟨hy,oy,ny,hi⟩,⟨hl,ol,nl,hj⟩,⟨hk,ok,nk,hb⟩,⟨hp,op,np,hd⟩,⟨hq,oq,nq,he⟩,⟨hr,or,nr,hf⟩,⟨hs,os,ns,hg⟩,⟨hu,ou,nu,hh⟩⟩ := hdata
  have h3z : 3 ≤ z := by have := hz.two_le; have := Nat.odd_iff.mp oz; omega
  have hm3 := first_of_pairwise hpw h3m h3z
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hm3
  have hpw1 := next_pair hpw oz oy
  have h7y : 7 ≤ y := by
    have hy0 : 3+2 ≤ y := hpw1.1
    have := Nat.odd_iff.mp oy
    omega
  have h7m' := (List.mem_cons.mp h7m).resolve_left (by simp)
  have hm7 := first_of_pairwise hpw1.2 h7m' h7y
  have hy7 : y = 7 := (Prod.mk.inj hm7).1
  subst y
  have hpw2 := next_pair hpw1.2 oy ol
  have hl0 : 7+2 ≤ l := hpw2.1
  have hpw3 := next_pair hpw2.2 ol ok
  have hk0 : l+2 ≤ k := hpw3.1
  have hpw4 := next_pair hpw3.2 ok op
  have hp0 : k+2 ≤ p := hpw4.1
  have hpw5 := next_pair hpw4.2 op oq
  have hq0 : p+2 ≤ q := hpw5.1
  have hpw6 := next_pair hpw5.2 oq or
  have hr0 : q+2 ≤ r := hpw6.1
  have hpw7 := next_pair hpw6.2 or os
  have hs0 : r+2 ≤ s := hpw7.1
  have hpw8 := next_pair hpw7.2 os ou
  have hu0 : s+2 ≤ u := hpw8.1
  have hconstraints := And.intro hpr hpw
  have hfinish : (([(3,3),(7,i),(l,j),(k,b),(p,d),(q,e),(r,f),(s,g),(u,h)] :
      List (ℕ × ℕ)).map (fun x => x.1 ^ x.2)).prod = n := htotal
  rw [← hfinish] at hlt hw hdef
  by_cases h13 : 13 ≤ l
  · refine c13 [(3,3),(7,i)] [(l,j),(k,b),(p,d),(q,e),(r,f),(s,g),(u,h)]
      ⟨?_, ⟨h13, by omega, hl, ol, hj, hk0, by omega, hk, ok, hb, hp0, by omega, hp, op, hd, hq0, by omega, hq, oq, he, hr0, by omega, hr, or, hf, hs0, by omega, hs, os, hg, hu0, by omega, hu, ou, hh, trivial⟩, rfl⟩ hconstraints hlt hw hdef
    simp [hz,hy,hi]
  have hl11 := third_small l (by omega) hl hl0
  subst l
  by_cases h19 : 19 ≤ k
  · refine c19 [(3,3),(7,i),(11,j)] [(k,b),(p,d),(q,e),(r,f),(s,g),(u,h)]
      ⟨?_, ⟨h19, by omega, hk, ok, hb, hp0, by omega, hp, op, hd, hq0, by omega, hq, oq, he, hr0, by omega, hr, or, hf, hs0, by omega, hs, os, hg, hu0, by omega, hu, ou, hh, trivial⟩, rfl⟩ hconstraints hlt hw hdef
    simp [hz,hy,hl,hi,hj]
  have hks := fourth_small k (by omega) hk hk0
  have hp73 : i = 1 → k = 17 → b = 2 → p < 73 := by
    rintro rfl rfl rfl
    by_contra! hp73
    refine c73 [(3,3),(7,1),(11,j),(17,2)] [(p,d),(q,e),(r,f),(s,g),(u,h)]
      ⟨?_, ⟨hp73, by omega, hp, op, hd, hq0, by omega, hq, oq, he, hr0, by omega, hr, or, hf, hs0, by omega, hs, os, hg, hu0, by omega, hu, ou, hh, trivial⟩, rfl⟩ hconstraints hlt hw hdef
    simp [hz,hy,hl,hk,hj]
  have hq501 : i = 1 → k = 17 → b = 2 → j = 1 → p = 61 → q < 501 := by
    rintro rfl rfl rfl rfl rfl
    by_contra! hq501
    refine c501 [(3,3),(7,1),(11,1),(17,2),(61,d)] [(q,e),(r,f),(s,g),(u,h)]
      ⟨?_, ⟨hq501, by omega, hq, oq, he, hr0, by omega, hr, or, hf, hs0, by omega, hs, os, hg, hu0, by omega, hu, ou, hh, trivial⟩, rfl⟩ hconstraints hlt hw hdef
    simp [hz,hy,hl,hk,hp,hd]
  let R := q^e * (r^f * (s^g * u^h))
  have hR : 1 < R := lt_of_lt_of_le (lt_of_lt_of_le hq.one_lt (Nat.le_self_pow (by omega) _))
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hr.pos _)
      (Nat.mul_pos (pow_pos hs.pos _) (pow_pos hu.pos _))))
  have heq : first i j k b * (p^d * R) = n := by
    rw [← hfinish]
    simp only [first,R,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  rw [hfinish, ← heq] at hlt hw hdef
  have hp45 := early hi hj hb hd hk hks hp (by omega) hR hdef
  exact ruled_out hi hj hb hk hks hp hq hr hs hu hp45 hq0 hr0 hs0 hu0 hd he hf hg hh
    hp73 hq501 hlt hw hdef
