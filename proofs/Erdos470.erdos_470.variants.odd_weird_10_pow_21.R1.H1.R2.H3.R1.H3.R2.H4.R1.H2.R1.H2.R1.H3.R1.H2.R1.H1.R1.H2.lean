import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 4 more primes, the first at least 33. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 15, 18 come from divisors of 886977) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). This link is one exponent case of its parent, fixed by an exponent split (s224). -/
namespace Erdos470S224S1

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

/- ### Subset sums grow along a coprime prime power (threshold 19) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t + 19 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 15, 18]

private def bad (b : ℕ) : Bool := holes.contains b

private def holesOK (g : ℕ) : Bool := holes.all (fun h => h % g != 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [1, 3, 7]
  | 12 => [3, 9]
  | 13 => [13]
  | 14 => [1, 13]
  | 16 => [3, 13]
  | 17 => [1, 3, 13]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 15 => 1
  | 18 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 886977 % x = 0 ∧ x < 886977 := by decide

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

private lemma small_rep {B b : ℕ} (hP0 : 886977 ∣ B) (hB : 886977 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1924/1000 -/

private lemma grow' {A q : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hP : PP A)
    (hr : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1924 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1924 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 33 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 886977 ≤ q * A := Nat.mul_le_mul_left q hA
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

private lemma grow {A q : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hP : PP A)
    (hr : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q) (hs : 4 * q + 41 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1924 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 41 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 41 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hP : PP A)
    (hr0 : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 39 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 14 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 14 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 37 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 886977 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 886977 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1 hU hUs
  · obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) (holes_bad hho gG)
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

private def gapRun : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + 19 ≤ U + 1) && gapRun (U + x) V xs

private lemma validIvs_gapRun : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ), ValidIvs S0 [(19, U)] →
    l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun U V l = true → ValidIvs (S0 ∪ l.toFinset) [(19, V)]
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun, decide_eq_true_eq] at hg
    intro iv hiv t h1 h2
    rw [List.mem_singleton] at hiv
    subst hiv
    obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 (by simp only at h2 ⊢; omega)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hx0 : x ∉ S0 := hdis x List.mem_cons_self
    have hstep : ValidIvs (insert x S0) [(19, U + x)] := by
      intro iv hiv t h1 h2
      rw [List.mem_singleton] at hiv
      subst hiv
      simp only at h1 h2
      by_cases htU : t ≤ U
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 htU
        exact ⟨Q, hQ.trans (Finset.subset_insert _ _), hs⟩
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) (t - x) (by simp only; omega) (by simp only; omega)
        have hxQ : x ∉ Q := fun hm => hx0 (hQ hm)
        refine ⟨insert x Q, Finset.insert_subset_insert _ hQ, ?_⟩
        rw [Finset.sum_insert hxQ, hs]
        omega
    have hdis' : ∀ y ∈ xs, y ∉ insert x S0 := by
      intro y hy hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hx hy
      · exact hdis y (List.mem_cons_of_mem _ hy) hm
    refine validIvs_sub ?_ (validIvs_gapRun xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2)
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hy ⊢
    tauto

private def dsP (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (divsS fs).filter (fun d => decide (d < P))

private def dsLo (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => decide (d < 32))

private def dsHi (P : ℕ) (fs : List (ℕ × ℕ)) : List ℕ := (dsP P fs).filter (fun d => !decide (d < 32))

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  (dsP P fs).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 38) ||
    (containedB [(19, (dsLo P fs).sum - 19)] (subsetSumIvs (dsLo P fs)) &&
      gapRun ((dsLo P fs).sum - 19) (S - P - 19) (dsHi P fs).reverse)) &&
  decide (1924 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1924 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hndP : (dsP P fs).Nodup := (nodup_of_descB hnd).filter _
  have hsub : ∀ d ∈ dsP P fs, d ∈ P.properDivisors := by
    intro d hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | ⟨hc1, hc2⟩
  · have := of_decide_eq_true hc
    omega
  · have hndLo : (dsLo P fs).Nodup := hndP.filter _
    have hv0 : ValidIvs (dsLo P fs).toFinset [(19, (dsLo P fs).sum - 19)] :=
      validIvs_contained (validIvs_subsetSumIvs _ hndLo) hc1
    have hndHi : (dsHi P fs).reverse.Nodup := List.nodup_reverse.mpr (hndP.filter _)
    have hdis : ∀ x ∈ (dsHi P fs).reverse, x ∉ (dsLo P fs).toFinset := by
      intro x hx hx'
      have a1 := (List.mem_filter.mp (List.mem_reverse.mp hx)).2
      have a2 := (List.mem_filter.mp (List.mem_toFinset.mp hx')).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at a1 a2
      exact a1 a2
    have hv := validIvs_gapRun _ _ _ _ hv0 hndHi hdis hc2
    have hv' : ValidIvs P.properDivisors [(19, S - P - 19)] := by
      refine validIvs_sub ?_ hv
      intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact hsub d (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      · exact hsub d (List.mem_filter.mp (List.mem_reverse.mp (List.mem_toFinset.mp hd))).1
    exact hv' _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
  decide (2 * den ≤ num) || (decide (14 ≤ Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => decide (cap < pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  decide (2 * A ≤ S) || decide (cap < lo) || decide ((2 * A - 1) / d < lo) ||
  (decide (3 * min cap ((2 * A - 1) / d) + 37 + A ≤ S) &&
    holes.all (fun h => decide (S ≤ h) || (S - h) % d != 0 || decide ((S - h) / d < lo) ||
      decide (cap < (S - h) / d)) &&
    (S % d == 0 || decide (S / d + 1 < lo) ||
      floop S A (S / d + 1) cap 100 ((S / d + 1) ^ 2) (1 + (S / d + 1) * (S / d + 1 + 1))))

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
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => qloop (gBB k) (k + 1) 100000 lo cap num den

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

private lemma qsg {rec : ℕ → ℕ → ℕ → ℕ → Bool} {j cap num den : ℕ} (n m q : ℕ)
    (hs : segQ rec j cap num den n q = true) (h : qloop rec j m (q + 2 * n) cap num den = true) :
    qloop rec j (m + n) q cap num den = true :=
  qloop_seg rec j cap num den n m q hs h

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

private lemma gBB_succ {k lo cap num den : ℕ} (h : qloop (gBB k) (k + 1) 100000 lo cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB]; exact h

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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 886977 ≤ A → 886977 ∣ A → 39 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 14 ≤ g → holesOK g = true →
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
  | 0, f, F, h, _, _ => by simp [floop] at h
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
    3 * r + 37 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 886977 ≤ A) (hP0 : 886977 ∣ A) (hP : PP A)
    (hr0 : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 886977 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 886977 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 19 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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

private def tailA : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailA k (q + 2) (A * q ^ e) N

private lemma tail_sigA : ∀ (k lo A N : ℕ), tailA k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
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
    have ih := tail_sigA k (q + 2) (A * q ^ e) N ht (Nat.mul_pos hA hpos) (l + 2) (by omega) (by omega)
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

private lemma ab_cutA {k lo A N : ℕ} (ht : tailA k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.Abundant] at hab
  have h1 := tail_sigA k lo A N ht hA lo hlo le_rfl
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
    tailC k lo A N → N / A ≤ cap → 886977 ≤ A → 886977 ∣ A → 33 ≤ lo → 39 ≤ lo + 2 * k →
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
    have hAq : 886977 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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
        simp only [eloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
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
        simp only [qloop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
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
    exact keyQ 100000 lo hodd le_rfl hqlo h

/- The link: n = 3^e * 7^1 * 13^e * 19^e times 4 further primes, the first at least 33. -/

private def PF (b0 b2 b3 : ℕ) : ℕ := 3 ^ b0 * 7 ^ 1 * 13 ^ b2 * 19 ^ b3

private def SF (b0 b2 b3 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 1 * sigmaPE 13 b2 * sigmaPE 19 b3

private lemma sigPF (b0 b2 b3 : ℕ) : ∑ d ∈ (PF b0 b2 b3).divisors, d = SF b0 b2 b3 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ 1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ 1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) 1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b2 b3 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b0 b2 b3 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) : 886977 ≤ PF b0 b2 b3 := by
  unfold PF
  calc (886977 : ℕ) = 3 ^ 3 * 7 ^ 1 * 13 ^ 1 * 19 ^ 2 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ 1 * 13 ^ b2 * 19 ^ b3 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) : 886977 ∣ PF b0 b2 b3 := by
  unfold PF
  rw [show (886977 : ℕ) = 3 ^ 3 * 7 ^ 1 * 13 ^ 1 * 19 ^ 2 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 19 hb3))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 b2 _b3 q : ℕ) : Bool :=
  (decide (4 ≤ b2) && decide (33 ≤ q)) ||
  ((b2 == 2 && q == 41) ||
  ((b2 == 2 && q == 43) ||
  ((b2 == 2 && q == 47) ||
  ((b2 == 2 && decide (73 ≤ q))))))

private def caseOK (b0 b2 b3 q e : ℕ) : Bool :=
  !decide (PF b0 b2 b3 * q ^ e * RQ q < 10 ^ 21) || covB b0 b2 b3 q ||
  decide (SF b0 b2 b3 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b0 b2 b3 * q ^ e) * tD (q + 2) 2) ||
  (decide (4 * q + 41 ≤ PF b0 b2 b3) && (
  (decide (14 ≤ Nat.gcd (SF b0 b2 b3 * sigmaPE q e) (2 * (PF b0 b2 b3 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b2 b3 * sigmaPE q e) (2 * (PF b0 b2 b3 * q ^ e)))) ||
  gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 b3 * q ^ e)) (SF b0 b2 b3 * sigmaPE q e) (PF b0 b2 b3 * q ^ e)))

private def qsR (b0 b2 b3 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 6).all (fun e => caseOK b0 b2 b3 q e))

private def qsOK (b0 b2 b3 : ℕ) : Bool := qsR b0 b2 b3 33 2880

private def boxOK (b0 b2 b3 : ℕ) : Bool :=
  !decide (PF b0 b2 b3 * 1666665 < 10 ^ 21) || decide (2 * PF b0 b2 b3 ≤ SF b0 b2 b3) ||
    (baseOK (PF b0 b2 b3) (SF b0 b2 b3) [(3, b0), (7, 1), (13, b2), (19, b3)] && qsOK b0 b2 b3)

private lemma qs_cut {b0 b2 b3 : ℕ} (c : ℕ) (h1 : qsR b0 b2 b3 33 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b2 b3 * (33 + 2 * c) * RQ (33 + 2 * c)) : qsOK b0 b2 b3 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 33 + 2 * c ≤ 33 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 33 + 2 * i ≤ (33 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b0 b2 b3 * (33 + 2 * c) * RQ (33 + 2 * c) ≤ PF b0 b2 b3 * (33 + 2 * i) ^ e * RQ (33 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b2 b3 * (33 + 2 * i) ^ e * RQ (33 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b0 b2 b3 : ℕ) : Bool := baseOK (PF b0 b2 b3) (SF b0 b2 b3) [(3, b0), (7, 1), (13, b2), (19, b3)]

private lemma box_of {b0 b2 b3 : ℕ} (hb : baseB b0 b2 b3 = true) (hq : qsOK b0 b2 b3 = true) : boxOK b0 b2 b3 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b0 b2 b3 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b2 b3 lo a = true) (h2 : qsR b0 b2 b3 (lo + 2 * a) c = true) : qsR b0 b2 b3 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b2 b3 q e : ℕ} (hk : 4 * q + 41 ≤ PF b0 b2 b3) (h : gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 b3 * q ^ e)) (SF b0 b2 b3 * sigmaPE q e) (PF b0 b2 b3 * q ^ e) = true) : caseOK b0 b2 b3 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 3 1 2 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 3 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 3 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS4 : PLift (qsR 3 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 3 1 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS6 : PLift (qsR 3 1 2 2033 250 = true) := ⟨by decide +kernel⟩
private def QS7 : PLift (qsR 3 1 2 2533 250 = true) := ⟨by decide +kernel⟩
private def QS8 : PLift (qsR 3 1 2 3033 250 = true) := ⟨by decide +kernel⟩
private def QS9 : PLift (qsR 3 1 2 3533 250 = true) := ⟨by decide +kernel⟩
private def QS10 : PLift (qsR 3 1 2 4033 250 = true) := ⟨by decide +kernel⟩
private def QS11 : PLift (qsR 3 1 2 4533 250 = true) := ⟨by decide +kernel⟩
private def QS12 : PLift (qsR 3 1 2 5033 250 = true) := ⟨by decide +kernel⟩
private def QS13 : PLift (qsR 3 1 2 5533 130 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 3 1 2 = true) := ⟨box_of XB1.down (qs_split 33 250 2630 QS2.down (qs_split 533 250 2380 QS3.down (qs_split 1033 250 2130 QS4.down (qs_split 1533 250 1880 QS5.down (qs_split 2033 250 1630 QS6.down (qs_split 2533 250 1380 QS7.down (qs_split 3033 250 1130 QS8.down (qs_split 3533 250 880 QS9.down (qs_split 4033 250 630 QS10.down (qs_split 4533 250 380 QS11.down (qs_split 5033 250 130 QS12.down QS13.down)))))))))))⟩

private def XB14 : PLift (baseB 3 1 3 = true) := ⟨by decide +kernel⟩
private def QS15 : PLift (qsR 3 1 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS16 : PLift (qsR 3 1 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 3 1 3 1033 250 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 3 1 3 1533 250 = true) := ⟨by decide +kernel⟩
private def QS19 : PLift (qsR 3 1 3 2033 250 = true) := ⟨by decide +kernel⟩
private def QS20 : PLift (qsR 3 1 3 2533 120 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 3 1 3 = true) := ⟨box_of XB14.down (qs_cut 1370 (qs_split 33 250 1120 QS15.down (qs_split 533 250 870 QS16.down (qs_split 1033 250 620 QS17.down (qs_split 1533 250 370 QS18.down (qs_split 2033 250 120 QS19.down QS20.down))))) (by decide +kernel))⟩

private def XB21 : PLift (baseB 3 1 4 = true) := ⟨by decide +kernel⟩
private def QS22 : PLift (qsR 3 1 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS23 : PLift (qsR 3 1 4 533 250 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 3 1 4 1033 147 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 3 1 4 = true) := ⟨box_of XB21.down (qs_cut 647 (qs_split 33 250 397 QS22.down (qs_split 533 250 147 QS23.down QS24.down)) (by decide +kernel))⟩

private def XB25 : PLift (baseB 3 1 5 = true) := ⟨by decide +kernel⟩
private def QS26 : PLift (qsR 3 1 5 33 250 = true) := ⟨by decide +kernel⟩
private def QS27 : PLift (qsR 3 1 5 533 51 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 3 1 5 = true) := ⟨box_of XB25.down (qs_cut 301 (qs_split 33 250 51 QS26.down QS27.down) (by decide +kernel))⟩

private def X4 : PLift (boxOK 3 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 135 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 3 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 3 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def XB28 : PLift (baseB 3 2 2 = true) := ⟨by decide +kernel⟩
private def QS29 : PLift (qsR 3 2 2 33 10 = true) := ⟨by decide +kernel⟩
private def QS30 : PLift (qsR 3 2 2 53 3 = true) := ⟨by decide +kernel⟩
private def C31 : PLift (caseOK 3 2 2 59 1 = true) := ⟨by decide +kernel⟩
private def T32 : PLift (qloop (gBB 1) 2 99937 187 24913816766 79004525760 40138370181 = true) := ⟨by decide +kernel⟩
private def S33 : PLift (segQ (gBB 1) 2 24913816766 79004525760 40138370181 54 79 = true) := ⟨by decide +kernel⟩
private def S34 : PLift (segQ (gBB 1) 2 24913816766 79004525760 40138370181 4 71 = true) := ⟨by decide +kernel⟩
private def S35 : PLift (segQ (gBB 1) 2 24913816766 79004525760 40138370181 5 61 = true) := ⟨by decide +kernel⟩
private lemma O36 : gBB 2 61 24913816766 79004525760 40138370181 = true :=
  gBB_succ (k := 1) (qsg 5 99995 61 S35.down (qsg 4 99991 71 S34.down (qsg 54 99937 79 S33.down T32.down)))

private def C37 : PLift (caseOK 3 2 2 59 3 = true) := ⟨by decide +kernel⟩
private def C38 : PLift (caseOK 3 2 2 59 4 = true) := ⟨by decide +kernel⟩
private def C39 : PLift (caseOK 3 2 2 59 5 = true) := ⟨by decide +kernel⟩
private def C40 : PLift (caseOK 3 2 2 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH41 : qsR 3 2 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 2 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C31.down
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O36)
    · exact C37.down
    · exact C38.down
    · exact C39.down
    · exact C40.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 3 2 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS42 : PLift (qsR 3 2 2 61 3 = true) := ⟨by decide +kernel⟩
private def T43 : PLift (qloop (gBB 1) 2 99953 163 1294402927829 1517172480 772556967 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segQ (gBB 1) 2 1294402927829 1517172480 772556967 37 89 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segQ (gBB 1) 2 1294402927829 1517172480 772556967 10 69 = true) := ⟨by decide +kernel⟩
private lemma O46 : gBB 2 69 1294402927829 1517172480 772556967 = true :=
  gBB_succ (k := 1) (qsg 10 99990 69 S45.down (qsg 37 99953 89 S44.down T43.down))

private def C47 : PLift (caseOK 3 2 2 67 2 = true) := ⟨by decide +kernel⟩
private def C48 : PLift (caseOK 3 2 2 67 3 = true) := ⟨by decide +kernel⟩
private def C49 : PLift (caseOK 3 2 2 67 4 = true) := ⟨by decide +kernel⟩
private def C50 : PLift (caseOK 3 2 2 67 5 = true) := ⟨by decide +kernel⟩
private def C51 : PLift (caseOK 3 2 2 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH52 : qsR 3 2 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 2 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O46)
    · exact C47.down
    · exact C48.down
    · exact C49.down
    · exact C50.down
    · exact C51.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 3 2 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS53 : PLift (qsR 3 2 2 69 49 = true) := ⟨by decide +kernel⟩
private def QS54 : PLift (qsR 3 2 2 167 250 = true) := ⟨by decide +kernel⟩
private def QS55 : PLift (qsR 3 2 2 667 250 = true) := ⟨by decide +kernel⟩
private def QS56 : PLift (qsR 3 2 2 1167 250 = true) := ⟨by decide +kernel⟩
private def QS57 : PLift (qsR 3 2 2 1667 250 = true) := ⟨by decide +kernel⟩
private def QS58 : PLift (qsR 3 2 2 2167 250 = true) := ⟨by decide +kernel⟩
private def QS59 : PLift (qsR 3 2 2 2667 191 = true) := ⟨by decide +kernel⟩
private def X7 : PLift (boxOK 3 2 2 = true) := ⟨box_of XB28.down (qs_cut 1508 (qs_split 33 10 1498 QS29.down (qs_split 53 3 1495 QS30.down (qs_split 59 1 1494 QH41 (qs_split 61 3 1491 QS42.down (qs_split 67 1 1490 QH52 (qs_split 69 49 1441 QS53.down (qs_split 167 250 1191 QS54.down (qs_split 667 250 941 QS55.down (qs_split 1167 250 691 QS56.down (qs_split 1667 250 441 QS57.down (qs_split 2167 250 191 QS58.down QS59.down))))))))))) (by decide +kernel))⟩

private def XB60 : PLift (baseB 3 2 3 = true) := ⟨by decide +kernel⟩
private def QS61 : PLift (qsR 3 2 3 33 13 = true) := ⟨by decide +kernel⟩
private def T62 : PLift (qloop (gBB 1) 2 99938 185 77363957327 25438464000 12925915821 = true) := ⟨by decide +kernel⟩
private def S63 : PLift (segQ (gBB 1) 2 77363957327 25438464000 12925915821 11 163 = true) := ⟨by decide +kernel⟩
private def S64 : PLift (segQ (gBB 1) 2 77363957327 25438464000 12925915821 42 79 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segQ (gBB 1) 2 77363957327 25438464000 12925915821 4 71 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segQ (gBB 1) 2 77363957327 25438464000 12925915821 5 61 = true) := ⟨by decide +kernel⟩
private lemma O67 : gBB 2 61 77363957327 25438464000 12925915821 = true :=
  gBB_succ (k := 1) (qsg 5 99995 61 S66.down (qsg 4 99991 71 S65.down (qsg 42 99949 79 S64.down (qsg 11 99938 163 S63.down T62.down))))

private def T68 : PLift (qloop (gBB 1) 2 99936 189 1311253514 1501293350400 762629033439 = true) := ⟨by decide +kernel⟩
private def S69 : PLift (segQ (gBB 1) 2 1311253514 1501293350400 762629033439 26 137 = true) := ⟨by decide +kernel⟩
private def S70 : PLift (segQ (gBB 1) 2 1311253514 1501293350400 762629033439 26 85 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 1) 2 1311253514 1501293350400 762629033439 7 71 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segQ (gBB 1) 2 1311253514 1501293350400 762629033439 5 61 = true) := ⟨by decide +kernel⟩
private lemma O73 : gBB 2 61 1311253514 1501293350400 762629033439 = true :=
  gBB_succ (k := 1) (qsg 5 99995 61 S72.down (qsg 7 99988 71 S71.down (qsg 26 99962 85 S70.down (qsg 26 99936 137 S69.down T68.down))))

private def C74 : PLift (caseOK 3 2 3 59 3 = true) := ⟨by decide +kernel⟩
private def C75 : PLift (caseOK 3 2 3 59 4 = true) := ⟨by decide +kernel⟩
private def C76 : PLift (caseOK 3 2 3 59 5 = true) := ⟨by decide +kernel⟩
private def C77 : PLift (caseOK 3 2 3 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH78 : qsR 3 2 3 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 2 3 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O67)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O73)
    · exact C74.down
    · exact C75.down
    · exact C76.down
    · exact C77.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 3 2 3 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS79 : PLift (qsR 3 2 3 61 3 = true) := ⟨by decide +kernel⟩
private def T80 : PLift (qloop (gBB 1) 2 99952 165 68126469885 28830259200 14678582373 = true) := ⟨by decide +kernel⟩
private def S81 : PLift (segQ (gBB 1) 2 68126469885 28830259200 14678582373 38 89 = true) := ⟨by decide +kernel⟩
private def S82 : PLift (segQ (gBB 1) 2 68126469885 28830259200 14678582373 10 69 = true) := ⟨by decide +kernel⟩
private lemma O83 : gBB 2 69 68126469885 28830259200 14678582373 = true :=
  gBB_succ (k := 1) (qsg 10 99990 69 S82.down (qsg 38 99952 89 S81.down T80.down))

private def C84 : PLift (caseOK 3 2 3 67 2 = true) := ⟨by decide +kernel⟩
private def C85 : PLift (caseOK 3 2 3 67 3 = true) := ⟨by decide +kernel⟩
private def C86 : PLift (caseOK 3 2 3 67 4 = true) := ⟨by decide +kernel⟩
private def C87 : PLift (caseOK 3 2 3 67 5 = true) := ⟨by decide +kernel⟩
private def C88 : PLift (caseOK 3 2 3 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH89 : qsR 3 2 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 2 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O83)
    · exact C84.down
    · exact C85.down
    · exact C86.down
    · exact C87.down
    · exact C88.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 3 2 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS90 : PLift (qsR 3 2 3 69 1 = true) := ⟨by decide +kernel⟩
private def C91 : PLift (caseOK 3 2 3 71 1 = true) := ⟨by decide +kernel⟩
private def T92 : PLift (qloop (gBB 1) 2 99957 159 905469843 2167781107200 1104399011079 = true) := ⟨by decide +kernel⟩
private def S93 : PLift (segQ (gBB 1) 2 905469843 2167781107200 1104399011079 43 73 = true) := ⟨by decide +kernel⟩
private lemma O94 : gBB 2 73 905469843 2167781107200 1104399011079 = true :=
  gBB_succ (k := 1) (qsg 43 99957 73 S93.down T92.down)

private def C95 : PLift (caseOK 3 2 3 71 3 = true) := ⟨by decide +kernel⟩
private def C96 : PLift (caseOK 3 2 3 71 4 = true) := ⟨by decide +kernel⟩
private def C97 : PLift (caseOK 3 2 3 71 5 = true) := ⟨by decide +kernel⟩
private def C98 : PLift (caseOK 3 2 3 71 6 = true) := ⟨by decide +kernel⟩
private lemma QH99 : qsR 3 2 3 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 2 3 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C91.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O94)
    · exact C95.down
    · exact C96.down
    · exact C97.down
    · exact C98.down
  show (smallDiv 71 || (List.range' 1 6).all (fun e => caseOK 3 2 3 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS100 : PLift (qsR 3 2 3 73 250 = true) := ⟨by decide +kernel⟩
private def QS101 : PLift (qsR 3 2 3 573 250 = true) := ⟨by decide +kernel⟩
private def QS102 : PLift (qsR 3 2 3 1073 193 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 3 2 3 = true) := ⟨box_of XB60.down (qs_cut 713 (qs_split 33 13 700 QS61.down (qs_split 59 1 699 QH78 (qs_split 61 3 696 QS79.down (qs_split 67 1 695 QH89 (qs_split 69 1 694 QS90.down (qs_split 71 1 693 QH99 (qs_split 73 250 443 QS100.down (qs_split 573 250 193 QS101.down QS102.down)))))))) (by decide +kernel))⟩

private def XB103 : PLift (baseB 3 2 4 = true) := ⟨by decide +kernel⟩
private def QS104 : PLift (qsR 3 2 4 33 13 = true) := ⟨by decide +kernel⟩
private def T105 : PLift (qloop (gBB 1) 2 99938 185 4071787227 483334329600 245592400599 = true) := ⟨by decide +kernel⟩
private def S106 : PLift (segQ (gBB 1) 2 4071787227 483334329600 245592400599 48 89 = true) := ⟨by decide +kernel⟩
private def S107 : PLift (segQ (gBB 1) 2 4071787227 483334329600 245592400599 9 71 = true) := ⟨by decide +kernel⟩
private def S108 : PLift (segQ (gBB 1) 2 4071787227 483334329600 245592400599 5 61 = true) := ⟨by decide +kernel⟩
private lemma O109 : gBB 2 61 4071787227 483334329600 245592400599 = true :=
  gBB_succ (k := 1) (qsg 5 99995 61 S108.down (qsg 9 99986 71 S107.down (qsg 48 99938 89 S106.down T105.down)))

private def T110 : PLift (qloop (gBB 1) 2 99936 189 69013342 28524781018560 14489951635341 = true) := ⟨by decide +kernel⟩
private def S111 : PLift (segQ (gBB 1) 2 69013342 28524781018560 14489951635341 55 79 = true) := ⟨by decide +kernel⟩
private def S112 : PLift (segQ (gBB 1) 2 69013342 28524781018560 14489951635341 9 61 = true) := ⟨by decide +kernel⟩
private lemma O113 : gBB 2 61 69013342 28524781018560 14489951635341 = true :=
  gBB_succ (k := 1) (qsg 9 99991 61 S112.down (qsg 55 99936 79 S111.down T110.down))

private def C114 : PLift (caseOK 3 2 4 59 3 = true) := ⟨by decide +kernel⟩
private def C115 : PLift (caseOK 3 2 4 59 4 = true) := ⟨by decide +kernel⟩
private def C116 : PLift (caseOK 3 2 4 59 5 = true) := ⟨by decide +kernel⟩
private def C117 : PLift (caseOK 3 2 4 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH118 : qsR 3 2 4 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 2 4 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O109)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O113)
    · exact C114.down
    · exact C115.down
    · exact C116.down
    · exact C117.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 3 2 4 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS119 : PLift (qsR 3 2 4 61 3 = true) := ⟨by decide +kernel⟩
private def T120 : PLift (qloop (gBB 1) 2 99952 165 3585603678 547778906880 278893065087 = true) := ⟨by decide +kernel⟩
private def S121 : PLift (segQ (gBB 1) 2 3585603678 547778906880 278893065087 32 101 = true) := ⟨by decide +kernel⟩
private def S122 : PLift (segQ (gBB 1) 2 3585603678 547778906880 278893065087 16 69 = true) := ⟨by decide +kernel⟩
private lemma O123 : gBB 2 69 3585603678 547778906880 278893065087 = true :=
  gBB_succ (k := 1) (qsg 16 99984 69 S122.down (qsg 32 99952 101 S121.down T120.down))

private def C124 : PLift (caseOK 3 2 4 67 2 = true) := ⟨by decide +kernel⟩
private def C125 : PLift (caseOK 3 2 4 67 3 = true) := ⟨by decide +kernel⟩
private def C126 : PLift (caseOK 3 2 4 67 4 = true) := ⟨by decide +kernel⟩
private def C127 : PLift (caseOK 3 2 4 67 5 = true) := ⟨by decide +kernel⟩
private def C128 : PLift (caseOK 3 2 4 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH129 : qsR 3 2 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 3 2 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O123)
    · exact C124.down
    · exact C125.down
    · exact C126.down
    · exact C127.down
    · exact C128.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 3 2 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS130 : PLift (qsR 3 2 4 69 127 = true) := ⟨by decide +kernel⟩
private def QS131 : PLift (qsR 3 2 4 323 188 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 3 2 4 = true) := ⟨box_of XB103.down (qs_cut 333 (qs_split 33 13 320 QS104.down (qs_split 59 1 319 QH118 (qs_split 61 3 316 QS119.down (qs_split 67 1 315 QH129 (qs_split 69 127 188 QS130.down QS131.down))))) (by decide +kernel))⟩

private def X10 : PLift (boxOK 3 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 150 (by decide +kernel) (by decide +kernel))⟩
private def XB132 : PLift (baseB 3 2 6 = true) := ⟨by decide +kernel⟩
private def QS133 : PLift (qsR 3 2 6 33 17 = true) := ⟨by decide +kernel⟩
private def QS134 : PLift (qsR 3 2 6 67 46 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 3 2 6 = true) := ⟨box_of XB132.down (qs_cut 63 (qs_split 33 17 46 QS133.down QS134.down) (by decide +kernel))⟩

private def X12 : PLift (boxOK 3 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 3 2 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB135 : PLift (baseB 3 3 2 = true) := ⟨by decide +kernel⟩
private def QS136 : PLift (qsR 3 3 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS137 : PLift (qsR 3 3 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS138 : PLift (qsR 3 3 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS139 : PLift (qsR 3 3 2 1533 36 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 3 3 2 = true) := ⟨box_of XB135.down (qs_cut 786 (qs_split 33 250 536 QS136.down (qs_split 533 250 286 QS137.down (qs_split 1033 250 36 QS138.down QS139.down))) (by decide +kernel))⟩

private def XB140 : PLift (baseB 3 3 3 = true) := ⟨by decide +kernel⟩
private def QS141 : PLift (qsR 3 3 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS142 : PLift (qsR 3 3 3 533 117 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 3 3 3 = true) := ⟨box_of XB140.down (qs_cut 367 (qs_split 33 250 117 QS141.down QS142.down) (by decide +kernel))⟩

private def X16 : PLift (boxOK 3 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 167 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 3 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 3 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 3 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB143 : PLift (baseB 3 4 2 = true) := ⟨by decide +kernel⟩
private def QS144 : PLift (qsR 3 4 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS145 : PLift (qsR 3 4 2 533 156 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 3 4 2 = true) := ⟨box_of XB143.down (qs_cut 406 (qs_split 33 250 156 QS144.down QS145.down) (by decide +kernel))⟩

private def X21 : PLift (boxOK 3 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 185 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 3 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 3 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 3 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 3 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 205 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 3 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 3 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 3 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 3 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 100 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 3 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 3 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 3 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 3 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 3 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def XB146 : PLift (baseB 4 1 2 = true) := ⟨by decide +kernel⟩
private def QS147 : PLift (qsR 4 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS148 : PLift (qsR 4 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS149 : PLift (qsR 4 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS150 : PLift (qsR 4 1 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS151 : PLift (qsR 4 1 2 2033 250 = true) := ⟨by decide +kernel⟩
private def QS152 : PLift (qsR 4 1 2 2533 250 = true) := ⟨by decide +kernel⟩
private def QS153 : PLift (qsR 4 1 2 3033 250 = true) := ⟨by decide +kernel⟩
private def QS154 : PLift (qsR 4 1 2 3533 250 = true) := ⟨by decide +kernel⟩
private def QS155 : PLift (qsR 4 1 2 4033 184 = true) := ⟨by decide +kernel⟩
private def X35 : PLift (boxOK 4 1 2 = true) := ⟨box_of XB146.down (qs_cut 2184 (qs_split 33 250 1934 QS147.down (qs_split 533 250 1684 QS148.down (qs_split 1033 250 1434 QS149.down (qs_split 1533 250 1184 QS150.down (qs_split 2033 250 934 QS151.down (qs_split 2533 250 684 QS152.down (qs_split 3033 250 434 QS153.down (qs_split 3533 250 184 QS154.down QS155.down)))))))) (by decide +kernel))⟩

private def XB156 : PLift (baseB 4 1 3 = true) := ⟨by decide +kernel⟩
private def QS157 : PLift (qsR 4 1 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS158 : PLift (qsR 4 1 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS159 : PLift (qsR 4 1 3 1033 250 = true) := ⟨by decide +kernel⟩
private def QS160 : PLift (qsR 4 1 3 1533 250 = true) := ⟨by decide +kernel⟩
private def QS161 : PLift (qsR 4 1 3 2033 37 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 4 1 3 = true) := ⟨box_of XB156.down (qs_cut 1037 (qs_split 33 250 787 QS157.down (qs_split 533 250 537 QS158.down (qs_split 1033 250 287 QS159.down (qs_split 1533 250 37 QS160.down QS161.down)))) (by decide +kernel))⟩

private def XB162 : PLift (baseB 4 1 4 = true) := ⟨by decide +kernel⟩
private def QS163 : PLift (qsR 4 1 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS164 : PLift (qsR 4 1 4 533 238 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 4 1 4 = true) := ⟨box_of XB162.down (qs_cut 488 (qs_split 33 250 238 QS163.down QS164.down) (by decide +kernel))⟩

private def X38 : PLift (boxOK 4 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 224 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 4 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 4 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 4 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB165 : PLift (baseB 4 2 2 = true) := ⟨by decide +kernel⟩
private def QS166 : PLift (qsR 4 2 2 33 13 = true) := ⟨by decide +kernel⟩
private def C167 : PLift (caseOK 4 2 2 59 1 = true) := ⟨by decide +kernel⟩
private def T168 : PLift (qloop (gBB 1) 2 99835 391 8304605588 238988690424 120415110543 = true) := ⟨by decide +kernel⟩
private def S169 : PLift (segQ (gBB 1) 2 8304605588 238988690424 120415110543 75 241 = true) := ⟨by decide +kernel⟩
private def S170 : PLift (segQ (gBB 1) 2 8304605588 238988690424 120415110543 24 193 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 1) 2 8304605588 238988690424 120415110543 15 163 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 1) 2 8304605588 238988690424 120415110543 51 61 = true) := ⟨by decide +kernel⟩
private lemma O173 : gBB 2 61 8304605588 238988690424 120415110543 = true :=
  gBB_succ (k := 1) (qsg 51 99949 61 S172.down (qsg 15 99934 163 S171.down (qsg 24 99910 193 S170.down (qsg 75 99835 241 S169.down T168.down))))

private def C174 : PLift (caseOK 4 2 2 59 3 = true) := ⟨by decide +kernel⟩
private def C175 : PLift (caseOK 4 2 2 59 4 = true) := ⟨by decide +kernel⟩
private def C176 : PLift (caseOK 4 2 2 59 5 = true) := ⟨by decide +kernel⟩
private def C177 : PLift (caseOK 4 2 2 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH178 : qsR 4 2 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C167.down
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O173)
    · exact C174.down
    · exact C175.down
    · exact C176.down
    · exact C177.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 4 2 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS179 : PLift (qsR 4 2 2 61 3 = true) := ⟨by decide +kernel⟩
private def H180 : PLift ((gtest 468123568704 234084761001 || gBB 1 103 4271956857 468123568704 234084761001) = true) := ⟨by decide +kernel⟩
private def T181 : PLift (qloop (gBB 0) 1 96799 6505 42296602 47285069885856 23642560861101 = true) := ⟨by decide +kernel⟩
private def S182 : PLift (segQ (gBB 0) 1 42296602 47285069885856 23642560861101 92 6321 = true) := ⟨by decide +kernel⟩
private def S183 : PLift (segQ (gBB 0) 1 42296602 47285069885856 23642560861101 1576 3169 = true) := ⟨by decide +kernel⟩
private def S184 : PLift (segQ (gBB 0) 1 42296602 47285069885856 23642560861101 1533 103 = true) := ⟨by decide +kernel⟩
private lemma O185 : gBB 1 103 42296602 47285069885856 23642560861101 = true :=
  gBB_succ (k := 0) (qsg 1533 98467 103 S184.down (qsg 1576 96891 3169 S183.down (qsg 92 96799 6321 S182.down T181.down)))

private def H186 : PLift ((gtest 4775796647918208 2387898646971201 || gBB 1 103 418778 4775796647918208 2387898646971201) = true) := ⟨by decide +kernel⟩
private def E187 : PLift (eloop (gBB 1) 2 101 431467642609 4589446752 2317670901 97 104060401 105101005 = true) := ⟨by decide +kernel⟩
private def T188 : PLift (qloop (gBB 0) 1 98833 2445 3958418739 504839142720 252626128209 = true) := ⟨by decide +kernel⟩
private def S189 : PLift (segQ (gBB 0) 1 3958418739 504839142720 252626128209 1167 111 = true) := ⟨by decide +kernel⟩
private lemma O190 : gBB 1 111 3958418739 504839142720 252626128209 = true :=
  gBB_succ (k := 0) (qsg 1167 98833 111 S189.down T188.down)

private def H191 : PLift ((gtest 55032056003232 27536247974781 || gBB 1 111 36315768 55032056003232 27536247974781) = true) := ⟨by decide +kernel⟩
private def H192 : PLift ((gtest 5998498693799040 3001451029251129 || gBB 1 111 333172 5998498693799040 3001451029251129) = true) := ⟨by decide +kernel⟩
private def E193 : PLift (eloop (gBB 1) 2 109 431467642609 4589446752 2317670901 97 141158161 142465181 = true) := ⟨by decide +kernel⟩
private def T194 : PLift (qloop (gBB 1) 2 99884 301 431467642609 4589446752 2317670901 = true) := ⟨by decide +kernel⟩
private def S195 : PLift (segQ (gBB 1) 2 431467642609 4589446752 2317670901 12 277 = true) := ⟨by decide +kernel⟩
private def S196 : PLift (segQ (gBB 1) 2 431467642609 4589446752 2317670901 55 167 = true) := ⟨by decide +kernel⟩
private def S197 : PLift (segQ (gBB 1) 2 431467642609 4589446752 2317670901 28 111 = true) := ⟨by decide +kernel⟩
private def S198 : PLift (segQ (gBB 1) 2 431467642609 4589446752 2317670901 3 103 = true) := ⟨by decide +kernel⟩
private def S199 : PLift (segQ (gBB 1) 2 431467642609 4589446752 2317670901 16 69 = true) := ⟨by decide +kernel⟩
private lemma O200 : gBB 2 69 431467642609 4589446752 2317670901 = true :=
  gBB_succ (k := 1) (qsg 16 99984 69 S199.down (qsg 1 99983 101 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 431467642609) (num := 4589446752) (den := 2317670901) (q := 101) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 431467642609) (num := 4589446752) (den := 2317670901) (n := 99) (pw := 101) (s := 102) H180.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 431467642609) (num := 4589446752) (den := 2317670901) (n := 98) (pw := 10201) (s := 10303) (rec_ok (a := gtest 47285069885856 23642560861101) O185) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 431467642609) (num := 4589446752) (den := 2317670901) (n := 97) (pw := 1030301) (s := 1040604) H186.down E187.down)))) (qsg 3 99980 103 S198.down (qsg 1 99979 109 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 431467642609) (num := 4589446752) (den := 2317670901) (q := 109) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 431467642609) (num := 4589446752) (den := 2317670901) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 504839142720 252626128209) O190) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 431467642609) (num := 4589446752) (den := 2317670901) (n := 98) (pw := 11881) (s := 11991) H191.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 431467642609) (num := 4589446752) (den := 2317670901) (n := 97) (pw := 1295029) (s := 1307020) H192.down E193.down)))) (qsg 28 99951 111 S197.down (qsg 55 99896 167 S196.down (qsg 12 99884 277 S195.down T194.down)))))))

private def C201 : PLift (caseOK 4 2 2 67 2 = true) := ⟨by decide +kernel⟩
private def T202 : PLift (qloop (gBB 1) 2 99881 307 96116650 20606615916480 10404024674589 = true) := ⟨by decide +kernel⟩
private def S203 : PLift (segQ (gBB 1) 2 96116650 20606615916480 10404024674589 48 211 = true) := ⟨by decide +kernel⟩
private def S204 : PLift (segQ (gBB 1) 2 96116650 20606615916480 10404024674589 71 69 = true) := ⟨by decide +kernel⟩
private lemma O205 : gBB 2 69 96116650 20606615916480 10404024674589 = true :=
  gBB_succ (k := 1) (qsg 71 99929 69 S204.down (qsg 48 99881 211 S203.down T202.down))

private def C206 : PLift (caseOK 4 2 2 67 4 = true) := ⟨by decide +kernel⟩
private def C207 : PLift (caseOK 4 2 2 67 5 = true) := ⟨by decide +kernel⟩
private def C208 : PLift (caseOK 4 2 2 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH209 : qsR 4 2 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O200)
    · exact C201.down
    · exact (caseOK_of (q := 67) (e := 3) (by norm_num [PF]) O205)
    · exact C206.down
    · exact C207.down
    · exact C208.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 4 2 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS210 : PLift (qsR 4 2 2 69 1 = true) := ⟨by decide +kernel⟩
private def C211 : PLift (caseOK 4 2 2 71 1 = true) := ⟨by decide +kernel⟩
private def T212 : PLift (qloop (gBB 1) 2 99895 283 5734642343 345085900632 174378791223 = true) := ⟨by decide +kernel⟩
private def S213 : PLift (segQ (gBB 1) 2 5734642343 345085900632 174378791223 28 227 = true) := ⟨by decide +kernel⟩
private def S214 : PLift (segQ (gBB 1) 2 5734642343 345085900632 174378791223 48 131 = true) := ⟨by decide +kernel⟩
private def S215 : PLift (segQ (gBB 1) 2 5734642343 345085900632 174378791223 29 73 = true) := ⟨by decide +kernel⟩
private lemma O216 : gBB 2 73 5734642343 345085900632 174378791223 = true :=
  gBB_succ (k := 1) (qsg 29 99971 73 S215.down (qsg 48 99923 131 S214.down (qsg 28 99895 227 S213.down T212.down)))

private def C217 : PLift (caseOK 4 2 2 71 3 = true) := ⟨by decide +kernel⟩
private def C218 : PLift (caseOK 4 2 2 71 4 = true) := ⟨by decide +kernel⟩
private def C219 : PLift (caseOK 4 2 2 71 5 = true) := ⟨by decide +kernel⟩
private def C220 : PLift (caseOK 4 2 2 71 6 = true) := ⟨by decide +kernel⟩
private lemma QH221 : qsR 4 2 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C211.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O216)
    · exact C217.down
    · exact C218.down
    · exact C219.down
    · exact C220.down
  show (smallDiv 71 || (List.range' 1 6).all (fun e => caseOK 4 2 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS222 : PLift (qsR 4 2 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS223 : PLift (qsR 4 2 2 573 250 = true) := ⟨by decide +kernel⟩
private def QS224 : PLift (qsR 4 2 2 1073 250 = true) := ⟨by decide +kernel⟩
private def QS225 : PLift (qsR 4 2 2 1573 250 = true) := ⟨by decide +kernel⟩
private def QS226 : PLift (qsR 4 2 2 2073 122 = true) := ⟨by decide +kernel⟩
private def X42 : PLift (boxOK 4 2 2 = true) := ⟨box_of XB165.down (qs_cut 1142 (qs_split 33 13 1129 QS166.down (qs_split 59 1 1128 QH178 (qs_split 61 3 1125 QS179.down (qs_split 67 1 1124 QH209 (qs_split 69 1 1123 QS210.down (qs_split 71 1 1122 QH221 (qs_split 73 250 872 QS222.down (qs_split 573 250 622 QS223.down (qs_split 1073 250 372 QS224.down (qs_split 1573 250 122 QS225.down QS226.down)))))))))) (by decide +kernel))⟩

private def XB227 : PLift (baseB 4 2 3 = true) := ⟨by decide +kernel⟩
private def QS228 : PLift (qsR 4 2 3 33 13 = true) := ⟨by decide +kernel⟩
private def T229 : PLift (qloop (gBB 1) 2 99839 383 25787985775 76951353600 38777747463 = true) := ⟨by decide +kernel⟩
private def S230 : PLift (segQ (gBB 1) 2 25787985775 76951353600 38777747463 66 251 = true) := ⟨by decide +kernel⟩
private def S231 : PLift (segQ (gBB 1) 2 25787985775 76951353600 38777747463 26 199 = true) := ⟨by decide +kernel⟩
private def S232 : PLift (segQ (gBB 1) 2 25787985775 76951353600 38777747463 16 167 = true) := ⟨by decide +kernel⟩
private def S233 : PLift (segQ (gBB 1) 2 25787985775 76951353600 38777747463 5 157 = true) := ⟨by decide +kernel⟩
private def S234 : PLift (segQ (gBB 1) 2 25787985775 76951353600 38777747463 48 61 = true) := ⟨by decide +kernel⟩
private lemma O235 : gBB 2 61 25787985775 76951353600 38777747463 = true :=
  gBB_succ (k := 1) (qsg 48 99952 61 S234.down (qsg 5 99947 157 S233.down (qsg 16 99931 167 S232.down (qsg 26 99905 199 S231.down (qsg 66 99839 251 S230.down T229.down)))))

private def T236 : PLift (qloop (gBB 1) 2 99832 397 437084504 4541412384960 2287887100317 = true) := ⟨by decide +kernel⟩
private def S237 : PLift (segQ (gBB 1) 2 437084504 4541412384960 2287887100317 63 271 = true) := ⟨by decide +kernel⟩
private def S238 : PLift (segQ (gBB 1) 2 437084504 4541412384960 2287887100317 30 211 = true) := ⟨by decide +kernel⟩
private def S239 : PLift (segQ (gBB 1) 2 437084504 4541412384960 2287887100317 10 191 = true) := ⟨by decide +kernel⟩
private def S240 : PLift (segQ (gBB 1) 2 437084504 4541412384960 2287887100317 14 163 = true) := ⟨by decide +kernel⟩
private def S241 : PLift (segQ (gBB 1) 2 437084504 4541412384960 2287887100317 3 157 = true) := ⟨by decide +kernel⟩
private def S242 : PLift (segQ (gBB 1) 2 437084504 4541412384960 2287887100317 4 149 = true) := ⟨by decide +kernel⟩
private def S243 : PLift (segQ (gBB 1) 2 437084504 4541412384960 2287887100317 44 61 = true) := ⟨by decide +kernel⟩
private lemma O244 : gBB 2 61 437084504 4541412384960 2287887100317 = true :=
  gBB_succ (k := 1) (qsg 44 99956 61 S243.down (qsg 4 99952 149 S242.down (qsg 3 99949 157 S241.down (qsg 14 99935 163 S240.down (qsg 10 99925 191 S239.down (qsg 30 99895 211 S238.down (qsg 63 99832 271 S237.down T236.down)))))))

private def C245 : PLift (caseOK 4 2 3 59 3 = true) := ⟨by decide +kernel⟩
private def C246 : PLift (caseOK 4 2 3 59 4 = true) := ⟨by decide +kernel⟩
private def C247 : PLift (caseOK 4 2 3 59 5 = true) := ⟨by decide +kernel⟩
private def C248 : PLift (caseOK 4 2 3 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH249 : qsR 4 2 3 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 3 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O235)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O244)
    · exact C245.down
    · exact C246.down
    · exact C247.down
    · exact C248.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 4 2 3 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS250 : PLift (qsR 4 2 3 61 3 = true) := ⟨by decide +kernel⟩
private def T251 : PLift (qloop (gBB 0) 1 98584 2943 208337828 9593268748800 4799896435971 = true) := ⟨by decide +kernel⟩
private def S252 : PLift (segQ (gBB 0) 1 208337828 9593268748800 4799896435971 1416 111 = true) := ⟨by decide +kernel⟩
private lemma O253 : gBB 1 111 208337828 9593268748800 4799896435971 = true :=
  gBB_succ (k := 0) (qsg 1416 98584 111 S252.down T251.down)

private def H254 : PLift ((gtest 1045753505153280 523188711520839 || gBB 1 111 1911356 1045753505153280 523188711520839) = true) := ⟨by decide +kernel⟩
private def H255 : PLift ((gtest 113987219273241600 57027569555771451 || gBB 1 111 17535 113987219273241600 57027569555771451) = true) := ⟨by decide +kernel⟩
private def E256 : PLift (eloop (gBB 1) 2 109 22708823295 87211534080 44035747119 97 141158161 142465181 = true) := ⟨by decide +kernel⟩
private def T257 : PLift (qloop (gBB 1) 2 99882 305 22708823295 87211534080 44035747119 = true) := ⟨by decide +kernel⟩
private def S258 : PLift (segQ (gBB 1) 2 22708823295 87211534080 44035747119 17 271 = true) := ⟨by decide +kernel⟩
private def S259 : PLift (segQ (gBB 1) 2 22708823295 87211534080 44035747119 36 199 = true) := ⟨by decide +kernel⟩
private def S260 : PLift (segQ (gBB 1) 2 22708823295 87211534080 44035747119 18 163 = true) := ⟨by decide +kernel⟩
private def S261 : PLift (segQ (gBB 1) 2 22708823295 87211534080 44035747119 13 137 = true) := ⟨by decide +kernel⟩
private def S262 : PLift (segQ (gBB 1) 2 22708823295 87211534080 44035747119 3 131 = true) := ⟨by decide +kernel⟩
private def S263 : PLift (segQ (gBB 1) 2 22708823295 87211534080 44035747119 10 111 = true) := ⟨by decide +kernel⟩
private def S264 : PLift (segQ (gBB 1) 2 22708823295 87211534080 44035747119 20 69 = true) := ⟨by decide +kernel⟩
private lemma O265 : gBB 2 69 22708823295 87211534080 44035747119 = true :=
  gBB_succ (k := 1) (qsg 20 99980 69 S264.down (qsg 1 99979 109 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 22708823295) (num := 87211534080) (den := 44035747119) (q := 109) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 22708823295) (num := 87211534080) (den := 44035747119) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 9593268748800 4799896435971) O253) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 22708823295) (num := 87211534080) (den := 44035747119) (n := 98) (pw := 11881) (s := 11991) H254.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 22708823295) (num := 87211534080) (den := 44035747119) (n := 97) (pw := 1295029) (s := 1307020) H255.down E256.down)))) (qsg 10 99969 111 S263.down (qsg 3 99966 131 S262.down (qsg 13 99953 137 S261.down (qsg 18 99935 163 S260.down (qsg 36 99899 199 S259.down (qsg 17 99882 271 S258.down T257.down))))))))

private def C266 : PLift (caseOK 4 2 3 67 2 = true) := ⟨by decide +kernel⟩
private def C267 : PLift (caseOK 4 2 3 67 3 = true) := ⟨by decide +kernel⟩
private def C268 : PLift (caseOK 4 2 3 67 4 = true) := ⟨by decide +kernel⟩
private def C269 : PLift (caseOK 4 2 3 67 5 = true) := ⟨by decide +kernel⟩
private def C270 : PLift (caseOK 4 2 3 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH271 : qsR 4 2 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O265)
    · exact C266.down
    · exact C267.down
    · exact C268.down
    · exact C269.down
    · exact C270.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 4 2 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS272 : PLift (qsR 4 2 3 69 1 = true) := ⟨by decide +kernel⟩
private def C273 : PLift (caseOK 4 2 3 71 1 = true) := ⟨by decide +kernel⟩
private def T274 : PLift (qloop (gBB 1) 2 99893 287 301823281 6557537849280 3313197033237 = true) := ⟨by decide +kernel⟩
private def S275 : PLift (segQ (gBB 1) 2 301823281 6557537849280 3313197033237 57 173 = true) := ⟨by decide +kernel⟩
private def S276 : PLift (segQ (gBB 1) 2 301823281 6557537849280 3313197033237 21 131 = true) := ⟨by decide +kernel⟩
private def S277 : PLift (segQ (gBB 1) 2 301823281 6557537849280 3313197033237 11 109 = true) := ⟨by decide +kernel⟩
private def S278 : PLift (segQ (gBB 1) 2 301823281 6557537849280 3313197033237 18 73 = true) := ⟨by decide +kernel⟩
private lemma O279 : gBB 2 73 301823281 6557537849280 3313197033237 = true :=
  gBB_succ (k := 1) (qsg 18 99982 73 S278.down (qsg 11 99971 109 S277.down (qsg 21 99950 131 S276.down (qsg 57 99893 173 S275.down T274.down))))

private def C280 : PLift (caseOK 4 2 3 71 3 = true) := ⟨by decide +kernel⟩
private def C281 : PLift (caseOK 4 2 3 71 4 = true) := ⟨by decide +kernel⟩
private def C282 : PLift (caseOK 4 2 3 71 5 = true) := ⟨by decide +kernel⟩
private def C283 : PLift (caseOK 4 2 3 71 6 = true) := ⟨by decide +kernel⟩
private lemma QH284 : qsR 4 2 3 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 3 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C273.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O279)
    · exact C280.down
    · exact C281.down
    · exact C282.down
    · exact C283.down
  show (smallDiv 71 || (List.range' 1 6).all (fun e => caseOK 4 2 3 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS285 : PLift (qsR 4 2 3 73 250 = true) := ⟨by decide +kernel⟩
private def QS286 : PLift (qsR 4 2 3 573 250 = true) := ⟨by decide +kernel⟩
private def QS287 : PLift (qsR 4 2 3 1073 18 = true) := ⟨by decide +kernel⟩
private def X43 : PLift (boxOK 4 2 3 = true) := ⟨box_of XB227.down (qs_cut 538 (qs_split 33 13 525 QS228.down (qs_split 59 1 524 QH249 (qs_split 61 3 521 QS250.down (qs_split 67 1 520 QH271 (qs_split 69 1 519 QS272.down (qs_split 71 1 518 QH284 (qs_split 73 250 268 QS285.down (qs_split 573 250 18 QS286.down QS287.down)))))))) (by decide +kernel))⟩

private def XB288 : PLift (baseB 4 2 4 = true) := ⟨by decide +kernel⟩
private def QS289 : PLift (qsR 4 2 4 33 13 = true) := ⟨by decide +kernel⟩
private def T290 : PLift (qloop (gBB 1) 2 99839 383 1357262409 1462086347040 736777201797 = true) := ⟨by decide +kernel⟩
private def S291 : PLift (segQ (gBB 1) 2 1357262409 1462086347040 736777201797 86 211 = true) := ⟨by decide +kernel⟩
private def S292 : PLift (segQ (gBB 1) 2 1357262409 1462086347040 736777201797 24 163 = true) := ⟨by decide +kernel⟩
private def S293 : PLift (segQ (gBB 1) 2 1357262409 1462086347040 736777201797 51 61 = true) := ⟨by decide +kernel⟩
private lemma O294 : gBB 2 61 1357262409 1462086347040 736777201797 = true :=
  gBB_succ (k := 1) (qsg 51 99949 61 S293.down (qsg 24 99925 163 S292.down (qsg 86 99839 211 S291.down T290.down)))

private def C295 : PLift (caseOK 4 2 4 59 2 = true) := ⟨by decide +kernel⟩
private def C296 : PLift (caseOK 4 2 4 59 3 = true) := ⟨by decide +kernel⟩
private def C297 : PLift (caseOK 4 2 4 59 4 = true) := ⟨by decide +kernel⟩
private def C298 : PLift (caseOK 4 2 4 59 5 = true) := ⟨by decide +kernel⟩
private def C299 : PLift (caseOK 4 2 4 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH300 : qsR 4 2 4 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 4 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O294)
    · exact C295.down
    · exact C296.down
    · exact C297.down
    · exact C298.down
    · exact C299.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 4 2 4 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS301 : PLift (qsR 4 2 4 61 3 = true) := ⟨by decide +kernel⟩
private def T302 : PLift (qloop (gBB 0) 1 98568 2975 10965148 182273431264320 91198032283449 = true) := ⟨by decide +kernel⟩
private def S303 : PLift (segQ (gBB 0) 1 10965148 182273431264320 91198032283449 1432 111 = true) := ⟨by decide +kernel⟩
private lemma O304 : gBB 1 111 10965148 182273431264320 91198032283449 = true :=
  gBB_succ (k := 0) (qsg 1432 98568 111 S303.down T302.down)

private def H305 : PLift ((gtest 19869461039004192 9940585518895941 || gBB 1 111 100597 19869461039004192 9940585518895941) = true) := ⟨by decide +kernel⟩
private def E306 : PLift (eloop (gBB 1) 2 109 1195201226 1657031193312 836679195261 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T307 : PLift (qloop (gBB 1) 2 99882 305 1195201226 1657031193312 836679195261 = true) := ⟨by decide +kernel⟩
private def S308 : PLift (segQ (gBB 1) 2 1195201226 1657031193312 836679195261 66 173 = true) := ⟨by decide +kernel⟩
private def S309 : PLift (segQ (gBB 1) 2 1195201226 1657031193312 836679195261 18 137 = true) := ⟨by decide +kernel⟩
private def S310 : PLift (segQ (gBB 1) 2 1195201226 1657031193312 836679195261 13 111 = true) := ⟨by decide +kernel⟩
private def S311 : PLift (segQ (gBB 1) 2 1195201226 1657031193312 836679195261 20 69 = true) := ⟨by decide +kernel⟩
private lemma O312 : gBB 2 69 1195201226 1657031193312 836679195261 = true :=
  gBB_succ (k := 1) (qsg 20 99980 69 S311.down (qsg 1 99979 109 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1195201226) (num := 1657031193312) (den := 836679195261) (q := 109) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 1195201226) (num := 1657031193312) (den := 836679195261) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 182273431264320 91198032283449) O304) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 1195201226) (num := 1657031193312) (den := 836679195261) (n := 98) (pw := 11881) (s := 11991) H305.down E306.down))) (qsg 13 99966 111 S310.down (qsg 18 99948 137 S309.down (qsg 66 99882 173 S308.down T307.down)))))

private def C313 : PLift (caseOK 4 2 4 67 2 = true) := ⟨by decide +kernel⟩
private def C314 : PLift (caseOK 4 2 4 67 3 = true) := ⟨by decide +kernel⟩
private def C315 : PLift (caseOK 4 2 4 67 4 = true) := ⟨by decide +kernel⟩
private def C316 : PLift (caseOK 4 2 4 67 5 = true) := ⟨by decide +kernel⟩
private def C317 : PLift (caseOK 4 2 4 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH318 : qsR 4 2 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O312)
    · exact C313.down
    · exact C314.down
    · exact C315.down
    · exact C316.down
    · exact C317.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 4 2 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS319 : PLift (qsR 4 2 4 69 1 = true) := ⟨by decide +kernel⟩
private def C320 : PLift (caseOK 4 2 4 71 1 = true) := ⟨by decide +kernel⟩
private def T321 : PLift (qloop (gBB 1) 2 99910 253 15885435 124594124873592 62950743631503 = true) := ⟨by decide +kernel⟩
private def S322 : PLift (segQ (gBB 1) 2 15885435 124594124873592 62950743631503 12 229 = true) := ⟨by decide +kernel⟩
private def S323 : PLift (segQ (gBB 1) 2 15885435 124594124873592 62950743631503 78 73 = true) := ⟨by decide +kernel⟩
private lemma O324 : gBB 2 73 15885435 124594124873592 62950743631503 = true :=
  gBB_succ (k := 1) (qsg 78 99922 73 S323.down (qsg 12 99910 229 S322.down T321.down))

private def C325 : PLift (caseOK 4 2 4 71 3 = true) := ⟨by decide +kernel⟩
private def C326 : PLift (caseOK 4 2 4 71 4 = true) := ⟨by decide +kernel⟩
private def C327 : PLift (caseOK 4 2 4 71 5 = true) := ⟨by decide +kernel⟩
private def C328 : PLift (caseOK 4 2 4 71 6 = true) := ⟨by decide +kernel⟩
private lemma QH329 : qsR 4 2 4 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 4 2 4 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C320.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O324)
    · exact C325.down
    · exact C326.down
    · exact C327.down
    · exact C328.down
  show (smallDiv 71 || (List.range' 1 6).all (fun e => caseOK 4 2 4 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS330 : PLift (qsR 4 2 4 73 228 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 4 2 4 = true) := ⟨box_of XB288.down (qs_cut 248 (qs_split 33 13 235 QS289.down (qs_split 59 1 234 QH300 (qs_split 61 3 231 QS301.down (qs_split 67 1 230 QH318 (qs_split 69 1 229 QS319.down (qs_split 71 1 228 QH329 QS330.down)))))) (by decide +kernel))⟩

private def X45 : PLift (boxOK 4 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 110 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 4 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 4 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def XB331 : PLift (baseB 4 3 2 = true) := ⟨by decide +kernel⟩
private def QS332 : PLift (qsR 4 3 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS333 : PLift (qsR 4 3 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS334 : PLift (qsR 4 3 2 1033 93 = true) := ⟨by decide +kernel⟩
private def X48 : PLift (boxOK 4 3 2 = true) := ⟨box_of XB331.down (qs_cut 593 (qs_split 33 250 343 QS332.down (qs_split 533 250 93 QS333.down QS334.down)) (by decide +kernel))⟩

private def XB335 : PLift (baseB 4 3 3 = true) := ⟨by decide +kernel⟩
private def QS336 : PLift (qsR 4 3 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS337 : PLift (qsR 4 3 3 533 25 = true) := ⟨by decide +kernel⟩
private def X49 : PLift (boxOK 4 3 3 = true) := ⟨box_of XB335.down (qs_cut 275 (qs_split 33 250 25 QS336.down QS337.down) (by decide +kernel))⟩

private def X50 : PLift (boxOK 4 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 123 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 4 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 4 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def XB338 : PLift (baseB 4 4 2 = true) := ⟨by decide +kernel⟩
private def QS339 : PLift (qsR 4 4 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS340 : PLift (qsR 4 4 2 533 54 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 4 4 2 = true) := ⟨box_of XB338.down (qs_cut 304 (qs_split 33 250 54 QS339.down QS340.down) (by decide +kernel))⟩

private def X54 : PLift (boxOK 4 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 137 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 4 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 4 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 4 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 152 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 4 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 4 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 4 5 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 4 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 4 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 4 6 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 4 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 4 7 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 4 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB341 : PLift (baseB 5 1 2 = true) := ⟨by decide +kernel⟩
private def QS342 : PLift (qsR 5 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS343 : PLift (qsR 5 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS344 : PLift (qsR 5 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS345 : PLift (qsR 5 1 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS346 : PLift (qsR 5 1 2 2033 250 = true) := ⟨by decide +kernel⟩
private def QS347 : PLift (qsR 5 1 2 2533 250 = true) := ⟨by decide +kernel⟩
private def QS348 : PLift (qsR 5 1 2 3033 155 = true) := ⟨by decide +kernel⟩
private def X67 : PLift (boxOK 5 1 2 = true) := ⟨box_of XB341.down (qs_cut 1655 (qs_split 33 250 1405 QS342.down (qs_split 533 250 1155 QS343.down (qs_split 1033 250 905 QS344.down (qs_split 1533 250 655 QS345.down (qs_split 2033 250 405 QS346.down (qs_split 2533 250 155 QS347.down QS348.down)))))) (by decide +kernel))⟩

private def XB349 : PLift (baseB 5 1 3 = true) := ⟨by decide +kernel⟩
private def QS350 : PLift (qsR 5 1 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS351 : PLift (qsR 5 1 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS352 : PLift (qsR 5 1 3 1033 250 = true) := ⟨by decide +kernel⟩
private def QS353 : PLift (qsR 5 1 3 1533 34 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 5 1 3 = true) := ⟨box_of XB349.down (qs_cut 784 (qs_split 33 250 534 QS350.down (qs_split 533 250 284 QS351.down (qs_split 1033 250 34 QS352.down QS353.down))) (by decide +kernel))⟩

private def XB354 : PLift (baseB 5 1 4 = true) := ⟨by decide +kernel⟩
private def QS355 : PLift (qsR 5 1 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS356 : PLift (qsR 5 1 4 533 116 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 5 1 4 = true) := ⟨box_of XB354.down (qs_cut 366 (qs_split 33 250 116 QS355.down QS356.down) (by decide +kernel))⟩

private def X70 : PLift (boxOK 5 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 166 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 5 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 5 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 5 1 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB357 : PLift (baseB 5 2 2 = true) := ⟨by decide +kernel⟩
private def QS358 : PLift (qsR 5 2 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS359 : PLift (qsR 5 2 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS360 : PLift (qsR 5 2 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS361 : PLift (qsR 5 2 2 1533 113 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 5 2 2 = true) := ⟨box_of XB357.down (qs_cut 863 (qs_split 33 250 613 QS358.down (qs_split 533 250 363 QS359.down (qs_split 1033 250 113 QS360.down QS361.down))) (by decide +kernel))⟩

private def XB362 : PLift (baseB 5 2 3 = true) := ⟨by decide +kernel⟩
private def QS363 : PLift (qsR 5 2 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS364 : PLift (qsR 5 2 3 533 154 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 5 2 3 = true) := ⟨box_of XB362.down (qs_cut 404 (qs_split 33 250 154 QS363.down QS364.down) (by decide +kernel))⟩

private def X76 : PLift (boxOK 5 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 185 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 5 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 79 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 5 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 5 2 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB365 : PLift (baseB 5 3 2 = true) := ⟨by decide +kernel⟩
private def QS366 : PLift (qsR 5 3 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS367 : PLift (qsR 5 3 2 533 196 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 5 3 2 = true) := ⟨box_of XB365.down (qs_cut 446 (qs_split 33 250 196 QS366.down QS367.down) (by decide +kernel))⟩

private def X81 : PLift (boxOK 5 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 205 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 5 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 5 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 5 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 5 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 227 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 5 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 100 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 5 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 5 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 5 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 111 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 5 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 5 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 5 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 5 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 5 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 5 8 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB368 : PLift (baseB 6 1 2 = true) := ⟨by decide +kernel⟩
private def QS369 : PLift (qsR 6 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS370 : PLift (qsR 6 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS371 : PLift (qsR 6 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS372 : PLift (qsR 6 1 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS373 : PLift (qsR 6 1 2 2033 250 = true) := ⟨by decide +kernel⟩
private def QS374 : PLift (qsR 6 1 2 2533 4 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 6 1 2 = true) := ⟨box_of XB368.down (qs_cut 1254 (qs_split 33 250 1004 QS369.down (qs_split 533 250 754 QS370.down (qs_split 1033 250 504 QS371.down (qs_split 1533 250 254 QS372.down (qs_split 2033 250 4 QS373.down QS374.down))))) (by decide +kernel))⟩

private def XB375 : PLift (baseB 6 1 3 = true) := ⟨by decide +kernel⟩
private def QS376 : PLift (qsR 6 1 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS377 : PLift (qsR 6 1 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS378 : PLift (qsR 6 1 3 1033 91 = true) := ⟨by decide +kernel⟩
private def X97 : PLift (boxOK 6 1 3 = true) := ⟨box_of XB375.down (qs_cut 591 (qs_split 33 250 341 QS376.down (qs_split 533 250 91 QS377.down QS378.down)) (by decide +kernel))⟩

private def XB379 : PLift (baseB 6 1 4 = true) := ⟨by decide +kernel⟩
private def QS380 : PLift (qsR 6 1 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS381 : PLift (qsR 6 1 4 533 24 = true) := ⟨by decide +kernel⟩
private def X98 : PLift (boxOK 6 1 4 = true) := ⟨box_of XB379.down (qs_cut 274 (qs_split 33 250 24 QS380.down QS381.down) (by decide +kernel))⟩

private def X99 : PLift (boxOK 6 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 122 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 6 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 6 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def XB382 : PLift (baseB 6 2 2 = true) := ⟨by decide +kernel⟩
private def QS383 : PLift (qsR 6 2 2 33 13 = true) := ⟨by decide +kernel⟩
private def C384 : PLift (caseOK 6 2 2 59 1 = true) := ⟨by decide +kernel⟩
private def T385 : PLift (qloop (gBB 1) 2 99657 747 922733954 2158798666392 1083735994887 = true) := ⟨by decide +kernel⟩
private def S386 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 103 541 = true) := ⟨by decide +kernel⟩
private def S387 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 39 463 = true) := ⟨by decide +kernel⟩
private def S388 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 21 421 = true) := ⟨by decide +kernel⟩
private def S389 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 12 397 = true) := ⟨by decide +kernel⟩
private def S390 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 15 367 = true) := ⟨by decide +kernel⟩
private def S391 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 18 331 = true) := ⟨by decide +kernel⟩
private def S392 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 9 313 = true) := ⟨by decide +kernel⟩
private def S393 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 15 283 = true) := ⟨by decide +kernel⟩
private def S394 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 3 277 = true) := ⟨by decide +kernel⟩
private def S395 : PLift (segQ (gBB 1) 2 922733954 2158798666392 1083735994887 108 61 = true) := ⟨by decide +kernel⟩
private lemma O396 : gBB 2 61 922733954 2158798666392 1083735994887 = true :=
  gBB_succ (k := 1) (qsg 108 99892 61 S395.down (qsg 3 99889 277 S394.down (qsg 15 99874 283 S393.down (qsg 9 99865 313 S392.down (qsg 18 99847 331 S391.down (qsg 15 99832 367 S390.down (qsg 12 99820 397 S389.down (qsg 21 99799 421 S388.down (qsg 39 99760 463 S387.down (qsg 103 99657 541 S386.down T385.down))))))))))

private def C397 : PLift (caseOK 6 2 2 59 3 = true) := ⟨by decide +kernel⟩
private def C398 : PLift (caseOK 6 2 2 59 4 = true) := ⟨by decide +kernel⟩
private def C399 : PLift (caseOK 6 2 2 59 5 = true) := ⟨by decide +kernel⟩
private def C400 : PLift (caseOK 6 2 2 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH401 : qsR 6 2 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C384.down
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O396)
    · exact C397.down
    · exact C398.down
    · exact C399.down
    · exact C400.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 6 2 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS402 : PLift (qsR 6 2 2 61 3 = true) := ⟨by decide +kernel⟩
private def T403 : PLift (qloop (gBB 0) 1 94125 11915 294115639 6798905034624 3400023211767 = true) := ⟨by decide +kernel⟩
private def S404 : PLift (segQ (gBB 0) 1 294115639 6798905034624 3400023211767 1221 9473 = true) := ⟨by decide +kernel⟩
private def S405 : PLift (segQ (gBB 0) 1 294115639 6798905034624 3400023211767 1574 6325 = true) := ⟨by decide +kernel⟩
private def S406 : PLift (segQ (gBB 0) 1 294115639 6798905034624 3400023211767 1576 3173 = true) := ⟨by decide +kernel⟩
private def S407 : PLift (segQ (gBB 0) 1 294115639 6798905034624 3400023211767 1504 165 = true) := ⟨by decide +kernel⟩
private lemma O408 : gBB 1 165 294115639 6798905034624 3400023211767 = true :=
  gBB_succ (k := 0) (qsg 1504 98496 165 S407.down (qsg 1576 96920 3173 S406.down (qsg 1574 95346 6325 S405.down (qsg 1221 94125 9473 S404.down T403.down))))

private def H409 : PLift ((gtest 1108262977381728 554203783518021 || gBB 1 165 1804390 1108262977381728 554203783518021) = true) := ⟨by decide +kernel⟩
private def E410 : PLift (eloop (gBB 1) 2 163 47940849178 41456738016 20859038109 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T411 : PLift (qloop (gBB 1) 2 99796 477 47940849178 41456738016 20859038109 = true) := ⟨by decide +kernel⟩
private def S412 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 40 397 = true) := ⟨by decide +kernel⟩
private def S413 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 57 283 = true) := ⟨by decide +kernel⟩
private def S414 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 13 257 = true) := ⟨by decide +kernel⟩
private def S415 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 14 229 = true) := ⟨by decide +kernel⟩
private def S416 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 9 211 = true) := ⟨by decide +kernel⟩
private def S417 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 6 199 = true) := ⟨by decide +kernel⟩
private def S418 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 3 193 = true) := ⟨by decide +kernel⟩
private def S419 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 14 165 = true) := ⟨by decide +kernel⟩
private def S420 : PLift (segQ (gBB 1) 2 47940849178 41456738016 20859038109 47 69 = true) := ⟨by decide +kernel⟩
private lemma O421 : gBB 2 69 47940849178 41456738016 20859038109 = true :=
  gBB_succ (k := 1) (qsg 47 99953 69 S420.down (qsg 1 99952 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 47940849178) (num := 41456738016) (den := 20859038109) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 47940849178) (num := 41456738016) (den := 20859038109) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 6798905034624 3400023211767) O408) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 47940849178) (num := 41456738016) (den := 20859038109) (n := 98) (pw := 26569) (s := 26733) H409.down E410.down))) (qsg 14 99938 165 S419.down (qsg 3 99935 193 S418.down (qsg 6 99929 199 S417.down (qsg 9 99920 211 S416.down (qsg 14 99906 229 S415.down (qsg 13 99893 257 S414.down (qsg 57 99836 283 S413.down (qsg 40 99796 397 S412.down T411.down))))))))))

private def C422 : PLift (caseOK 6 2 2 67 2 = true) := ⟨by decide +kernel⟩
private def C423 : PLift (caseOK 6 2 2 67 3 = true) := ⟨by decide +kernel⟩
private def C424 : PLift (caseOK 6 2 2 67 4 = true) := ⟨by decide +kernel⟩
private def C425 : PLift (caseOK 6 2 2 67 5 = true) := ⟨by decide +kernel⟩
private def C426 : PLift (caseOK 6 2 2 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH427 : qsR 6 2 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O421)
    · exact C422.down
    · exact C423.down
    · exact C424.down
    · exact C425.down
    · exact C426.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 6 2 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS428 : PLift (qsR 6 2 2 69 1 = true) := ⟨by decide +kernel⟩
private def C429 : PLift (caseOK 6 2 2 71 1 = true) := ⟨by decide +kernel⟩
private def T430 : PLift (qloop (gBB 1) 2 99820 433 637182482 3117180904056 1569409121007 = true) := ⟨by decide +kernel⟩
private def S431 : PLift (segQ (gBB 1) 2 637182482 3117180904056 1569409121007 78 277 = true) := ⟨by decide +kernel⟩
private def S432 : PLift (segQ (gBB 1) 2 637182482 3117180904056 1569409121007 33 211 = true) := ⟨by decide +kernel⟩
private def S433 : PLift (segQ (gBB 1) 2 637182482 3117180904056 1569409121007 9 193 = true) := ⟨by decide +kernel⟩
private def S434 : PLift (segQ (gBB 1) 2 637182482 3117180904056 1569409121007 15 163 = true) := ⟨by decide +kernel⟩
private def S435 : PLift (segQ (gBB 1) 2 637182482 3117180904056 1569409121007 45 73 = true) := ⟨by decide +kernel⟩
private lemma O436 : gBB 2 73 637182482 3117180904056 1569409121007 = true :=
  gBB_succ (k := 1) (qsg 45 99955 73 S435.down (qsg 15 99940 163 S434.down (qsg 9 99931 193 S433.down (qsg 33 99898 211 S432.down (qsg 78 99820 277 S431.down T430.down)))))

private def C437 : PLift (caseOK 6 2 2 71 3 = true) := ⟨by decide +kernel⟩
private def C438 : PLift (caseOK 6 2 2 71 4 = true) := ⟨by decide +kernel⟩
private def C439 : PLift (caseOK 6 2 2 71 5 = true) := ⟨by decide +kernel⟩
private def C440 : PLift (caseOK 6 2 2 71 6 = true) := ⟨by decide +kernel⟩
private lemma QH441 : qsR 6 2 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C429.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O436)
    · exact C437.down
    · exact C438.down
    · exact C439.down
    · exact C440.down
  show (smallDiv 71 || (List.range' 1 6).all (fun e => caseOK 6 2 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS442 : PLift (qsR 6 2 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS443 : PLift (qsR 6 2 2 573 250 = true) := ⟨by decide +kernel⟩
private def QS444 : PLift (qsR 6 2 2 1073 132 = true) := ⟨by decide +kernel⟩
private def X102 : PLift (boxOK 6 2 2 = true) := ⟨box_of XB382.down (qs_cut 652 (qs_split 33 13 639 QS383.down (qs_split 59 1 638 QH401 (qs_split 61 3 635 QS402.down (qs_split 67 1 634 QH427 (qs_split 69 1 633 QS428.down (qs_split 71 1 632 QH441 (qs_split 73 250 382 QS442.down (qs_split 573 250 132 QS443.down QS444.down)))))))) (by decide +kernel))⟩

private def XB445 : PLift (baseB 6 2 3 = true) := ⟨by decide +kernel⟩
private def QS446 : PLift (qsR 6 2 3 33 13 = true) := ⟨by decide +kernel⟩
private def T447 : PLift (qloop (gBB 0) 1 98397 3449 11889343 168215658969600 84108934247247 = true) := ⟨by decide +kernel⟩
private def S448 : PLift (segQ (gBB 0) 1 11889343 168215658969600 84108934247247 30 3389 = true) := ⟨by decide +kernel⟩
private def S449 : PLift (segQ (gBB 0) 1 11889343 168215658969600 84108934247247 1573 243 = true) := ⟨by decide +kernel⟩
private lemma O450 : gBB 1 243 11889343 168215658969600 84108934247247 = true :=
  gBB_succ (k := 0) (qsg 1573 98427 243 S449.down (qsg 30 98397 3389 S448.down T447.down))

private def E451 : PLift (eloop (gBB 1) 2 241 2865331752 695106028800 348999727167 99 58081 58323 = true) := ⟨by decide +kernel⟩
private def T452 : PLift (qloop (gBB 0) 1 98510 3253 10573179 189068839833600 94578926062257 = true) := ⟨by decide +kernel⟩
private def S453 : PLift (segQ (gBB 0) 1 10573179 189068839833600 94578926062257 1490 273 = true) := ⟨by decide +kernel⟩
private lemma O454 : gBB 1 273 10573179 189068839833600 94578926062257 = true :=
  gBB_succ (k := 0) (qsg 1490 98510 273 S453.down T452.down)

private def E455 : PLift (eloop (gBB 1) 2 271 2865331752 695106028800 348999727167 99 73441 73713 = true) := ⟨by decide +kernel⟩
private def T456 : PLift (qloop (gBB 0) 1 98531 3217 10344157 193239476006400 96672924425259 = true) := ⟨by decide +kernel⟩
private def S457 : PLift (segQ (gBB 0) 1 10344157 193239476006400 96672924425259 1469 279 = true) := ⟨by decide +kernel⟩
private lemma O458 : gBB 1 279 10344157 193239476006400 96672924425259 = true :=
  gBB_succ (k := 0) (qsg 1469 98531 279 S457.down T456.down)

private def E459 : PLift (eloop (gBB 1) 2 277 2865331752 695106028800 348999727167 99 76729 77007 = true) := ⟨by decide +kernel⟩
private def T460 : PLift (qloop (gBB 0) 1 98551 3183 10124847 197410112179200 98766922788261 = true) := ⟨by decide +kernel⟩
private def S461 : PLift (segQ (gBB 0) 1 10124847 197410112179200 98766922788261 1449 285 = true) := ⟨by decide +kernel⟩
private lemma O462 : gBB 1 285 10124847 197410112179200 98766922788261 = true :=
  gBB_succ (k := 0) (qsg 1449 98551 285 S461.down T460.down)

private def E463 : PLift (eloop (gBB 1) 2 283 2865331752 695106028800 348999727167 99 80089 80373 = true) := ⟨by decide +kernel⟩
private def T464 : PLift (qloop (gBB 1) 2 99670 721 2865331752 695106028800 348999727167 = true) := ⟨by decide +kernel⟩
private def S465 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 30 661 = true) := ⟨by decide +kernel⟩
private def S466 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 81 499 = true) := ⟨by decide +kernel⟩
private def S467 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 30 439 = true) := ⟨by decide +kernel⟩
private def S468 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 21 397 = true) := ⟨by decide +kernel⟩
private def S469 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 15 367 = true) := ⟨by decide +kernel⟩
private def S470 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 18 331 = true) := ⟨by decide +kernel⟩
private def S471 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 23 285 = true) := ⟨by decide +kernel⟩
private def S472 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 2 279 = true) := ⟨by decide +kernel⟩
private def S473 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 2 273 = true) := ⟨by decide +kernel⟩
private def S474 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 14 243 = true) := ⟨by decide +kernel⟩
private def S475 : PLift (segQ (gBB 1) 2 2865331752 695106028800 348999727167 90 61 = true) := ⟨by decide +kernel⟩
private lemma O476 : gBB 2 61 2865331752 695106028800 348999727167 = true :=
  gBB_succ (k := 1) (qsg 90 99910 61 S475.down (qsg 1 99909 241 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2865331752) (num := 695106028800) (den := 348999727167) (q := 241) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 241) (cap := 2865331752) (num := 695106028800) (den := 348999727167) (n := 99) (pw := 241) (s := 242) (rec_ok (a := gtest 168215658969600 84108934247247) O450) E451.down)) (qsg 14 99895 243 S474.down (qsg 1 99894 271 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2865331752) (num := 695106028800) (den := 348999727167) (q := 271) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 271) (cap := 2865331752) (num := 695106028800) (den := 348999727167) (n := 99) (pw := 271) (s := 272) (rec_ok (a := gtest 189068839833600 94578926062257) O454) E455.down)) (qsg 2 99892 273 S473.down (qsg 1 99891 277 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2865331752) (num := 695106028800) (den := 348999727167) (q := 277) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 277) (cap := 2865331752) (num := 695106028800) (den := 348999727167) (n := 99) (pw := 277) (s := 278) (rec_ok (a := gtest 193239476006400 96672924425259) O458) E459.down)) (qsg 2 99889 279 S472.down (qsg 1 99888 283 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2865331752) (num := 695106028800) (den := 348999727167) (q := 283) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 283) (cap := 2865331752) (num := 695106028800) (den := 348999727167) (n := 99) (pw := 283) (s := 284) (rec_ok (a := gtest 197410112179200 98766922788261) O462) E463.down)) (qsg 23 99865 285 S471.down (qsg 18 99847 331 S470.down (qsg 15 99832 367 S469.down (qsg 21 99811 397 S468.down (qsg 30 99781 439 S467.down (qsg 81 99700 499 S466.down (qsg 30 99670 661 S465.down T464.down)))))))))))))))

private def C477 : PLift (caseOK 6 2 3 59 2 = true) := ⟨by decide +kernel⟩
private def C478 : PLift (caseOK 6 2 3 59 3 = true) := ⟨by decide +kernel⟩
private def C479 : PLift (caseOK 6 2 3 59 4 = true) := ⟨by decide +kernel⟩
private def C480 : PLift (caseOK 6 2 3 59 5 = true) := ⟨by decide +kernel⟩
private def C481 : PLift (caseOK 6 2 3 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH482 : qsR 6 2 3 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 3 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O476)
    · exact C477.down
    · exact C478.down
    · exact C479.down
    · exact C480.down
    · exact C481.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 6 2 3 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS483 : PLift (qsR 6 2 3 61 3 = true) := ⟨by decide +kernel⟩
private def T484 : PLift (qloop (gBB 0) 1 98115 3935 15479770 129197040552960 64600441023573 = true) := ⟨by decide +kernel⟩
private def S485 : PLift (segQ (gBB 0) 1 15479770 129197040552960 64600441023573 327 3281 = true) := ⟨by decide +kernel⟩
private def S486 : PLift (segQ (gBB 0) 1 15479770 129197040552960 64600441023573 1558 165 = true) := ⟨by decide +kernel⟩
private lemma O487 : gBB 1 165 15479770 129197040552960 64600441023573 = true :=
  gBB_succ (k := 0) (qsg 1558 98442 165 S486.down (qsg 327 98115 3281 S485.down T484.down))

private def H488 : PLift ((gtest 21059905396965120 10529871886842399 || gBB 1 165 94967 21059905396965120 10529871886842399) = true) := ⟨by decide +kernel⟩
private def E489 : PLift (eloop (gBB 1) 2 163 2523202588 787786832640 396321724071 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T490 : PLift (qloop (gBB 0) 1 98177 3821 14584986 137074908879360 68563658264283 = true) := ⟨by decide +kernel⟩
private def S491 : PLift (segQ (gBB 0) 1 14584986 137074908879360 68563658264283 261 3299 = true) := ⟨by decide +kernel⟩
private def S492 : PLift (segQ (gBB 0) 1 14584986 137074908879360 68563658264283 1562 175 = true) := ⟨by decide +kernel⟩
private lemma O493 : gBB 1 175 14584986 137074908879360 68563658264283 = true :=
  gBB_succ (k := 0) (qsg 1562 98438 175 S492.down (qsg 261 98177 3299 S491.down T490.down))

private def H494 : PLift ((gtest 23714747022961920 11861512879720959 || gBB 1 175 84306 23714747022961920 11861512879720959) = true) := ⟨by decide +kernel⟩
private def E495 : PLift (eloop (gBB 1) 2 173 2523202588 787786832640 396321724071 98 5177717 5207820 = true) := ⟨by decide +kernel⟩
private def T496 : PLift (qloop (gBB 1) 2 99791 487 2523202588 787786832640 396321724071 = true) := ⟨by decide +kernel⟩
private def S497 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 60 367 = true) := ⟨by decide +kernel⟩
private def S498 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 42 283 = true) := ⟨by decide +kernel⟩
private def S499 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 10 263 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 12 239 = true) := ⟨by decide +kernel⟩
private def S501 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 14 211 = true) := ⟨by decide +kernel⟩
private def S502 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 6 199 = true) := ⟨by decide +kernel⟩
private def S503 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 3 193 = true) := ⟨by decide +kernel⟩
private def S504 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 9 175 = true) := ⟨by decide +kernel⟩
private def S505 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 4 165 = true) := ⟨by decide +kernel⟩
private def S506 : PLift (segQ (gBB 1) 2 2523202588 787786832640 396321724071 47 69 = true) := ⟨by decide +kernel⟩
private lemma O507 : gBB 2 69 2523202588 787786832640 396321724071 = true :=
  gBB_succ (k := 1) (qsg 47 99953 69 S506.down (qsg 1 99952 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2523202588) (num := 787786832640) (den := 396321724071) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 2523202588) (num := 787786832640) (den := 396321724071) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 129197040552960 64600441023573) O487) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 2523202588) (num := 787786832640) (den := 396321724071) (n := 98) (pw := 26569) (s := 26733) H488.down E489.down))) (qsg 4 99948 165 S505.down (qsg 1 99947 173 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 2523202588) (num := 787786832640) (den := 396321724071) (q := 173) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 173) (cap := 2523202588) (num := 787786832640) (den := 396321724071) (n := 99) (pw := 173) (s := 174) (rec_ok (a := gtest 137074908879360 68563658264283) O493) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 173) (cap := 2523202588) (num := 787786832640) (den := 396321724071) (n := 98) (pw := 29929) (s := 30103) H494.down E495.down))) (qsg 9 99938 175 S504.down (qsg 3 99935 193 S503.down (qsg 6 99929 199 S502.down (qsg 14 99915 211 S501.down (qsg 12 99903 239 S500.down (qsg 10 99893 263 S499.down (qsg 42 99851 283 S498.down (qsg 60 99791 367 S497.down T496.down))))))))))))

private def C508 : PLift (caseOK 6 2 3 67 2 = true) := ⟨by decide +kernel⟩
private def C509 : PLift (caseOK 6 2 3 67 3 = true) := ⟨by decide +kernel⟩
private def C510 : PLift (caseOK 6 2 3 67 4 = true) := ⟨by decide +kernel⟩
private def C511 : PLift (caseOK 6 2 3 67 5 = true) := ⟨by decide +kernel⟩
private def C512 : PLift (caseOK 6 2 3 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH513 : qsR 6 2 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O507)
    · exact C508.down
    · exact C509.down
    · exact C510.down
    · exact C511.down
    · exact C512.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 6 2 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS514 : PLift (qsR 6 2 3 69 1 = true) := ⟨by decide +kernel⟩
private def C515 : PLift (caseOK 6 2 3 71 1 = true) := ⟨by decide +kernel⟩
private def T516 : PLift (qloop (gBB 1) 2 99875 323 33535920 59234618754240 29818773299133 = true) := ⟨by decide +kernel⟩
private def S517 : PLift (segQ (gBB 1) 2 33535920 59234618754240 29818773299133 42 239 = true) := ⟨by decide +kernel⟩
private def S518 : PLift (segQ (gBB 1) 2 33535920 59234618754240 29818773299133 83 73 = true) := ⟨by decide +kernel⟩
private lemma O519 : gBB 2 73 33535920 59234618754240 29818773299133 = true :=
  gBB_succ (k := 1) (qsg 83 99917 73 S518.down (qsg 42 99875 239 S517.down T516.down))

private def C520 : PLift (caseOK 6 2 3 71 3 = true) := ⟨by decide +kernel⟩
private def C521 : PLift (caseOK 6 2 3 71 4 = true) := ⟨by decide +kernel⟩
private def C522 : PLift (caseOK 6 2 3 71 5 = true) := ⟨by decide +kernel⟩
private def C523 : PLift (caseOK 6 2 3 71 6 = true) := ⟨by decide +kernel⟩
private lemma QH524 : qsR 6 2 3 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 3 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C515.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O519)
    · exact C520.down
    · exact C521.down
    · exact C522.down
    · exact C523.down
  show (smallDiv 71 || (List.range' 1 6).all (fun e => caseOK 6 2 3 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS525 : PLift (qsR 6 2 3 73 250 = true) := ⟨by decide +kernel⟩
private def QS526 : PLift (qsR 6 2 3 573 33 = true) := ⟨by decide +kernel⟩
private def X103 : PLift (boxOK 6 2 3 = true) := ⟨box_of XB445.down (qs_cut 303 (qs_split 33 13 290 QS446.down (qs_split 59 1 289 QH482 (qs_split 61 3 286 QS483.down (qs_split 67 1 285 QH513 (qs_split 69 1 284 QS514.down (qs_split 71 1 283 QH524 (qs_split 73 250 33 QS525.down QS526.down))))))) (by decide +kernel))⟩

private def XB527 : PLift (baseB 6 2 4 = true) := ⟨by decide +kernel⟩
private def QS528 : PLift (qsR 6 2 4 33 13 = true) := ⟨by decide +kernel⟩
private def T529 : PLift (qloop (gBB 1) 2 99764 533 150806934 13207110556320 6630994816173 = true) := ⟨by decide +kernel⟩
private def S530 : PLift (segQ (gBB 1) 2 150806934 13207110556320 6630994816173 17 499 = true) := ⟨by decide +kernel⟩
private def S531 : PLift (segQ (gBB 1) 2 150806934 13207110556320 6630994816173 93 313 = true) := ⟨by decide +kernel⟩
private def S532 : PLift (segQ (gBB 1) 2 150806934 13207110556320 6630994816173 126 61 = true) := ⟨by decide +kernel⟩
private lemma O533 : gBB 2 61 150806934 13207110556320 6630994816173 = true :=
  gBB_succ (k := 1) (qsg 126 99874 61 S532.down (qsg 93 99781 313 S531.down (qsg 17 99764 499 S530.down T529.down)))

private def C534 : PLift (caseOK 6 2 4 59 2 = true) := ⟨by decide +kernel⟩
private def C535 : PLift (caseOK 6 2 4 59 3 = true) := ⟨by decide +kernel⟩
private def C536 : PLift (caseOK 6 2 4 59 4 = true) := ⟨by decide +kernel⟩
private def C537 : PLift (caseOK 6 2 4 59 5 = true) := ⟨by decide +kernel⟩
private def C538 : PLift (caseOK 6 2 4 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH539 : qsR 6 2 4 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 4 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O533)
    · exact C534.down
    · exact C535.down
    · exact C536.down
    · exact C537.down
    · exact C538.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 6 2 4 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS540 : PLift (qsR 6 2 4 61 3 = true) := ⟨by decide +kernel⟩
private def T541 : PLift (qloop (gBB 1) 2 99790 489 132800136 14968058630496 7530112757349 = true) := ⟨by decide +kernel⟩
private def S542 : PLift (segQ (gBB 1) 2 132800136 14968058630496 7530112757349 25 439 = true) := ⟨by decide +kernel⟩
private def S543 : PLift (segQ (gBB 1) 2 132800136 14968058630496 7530112757349 61 317 = true) := ⟨by decide +kernel⟩
private def S544 : PLift (segQ (gBB 1) 2 132800136 14968058630496 7530112757349 23 271 = true) := ⟨by decide +kernel⟩
private def S545 : PLift (segQ (gBB 1) 2 132800136 14968058630496 7530112757349 16 239 = true) := ⟨by decide +kernel⟩
private def S546 : PLift (segQ (gBB 1) 2 132800136 14968058630496 7530112757349 23 193 = true) := ⟨by decide +kernel⟩
private def S547 : PLift (segQ (gBB 1) 2 132800136 14968058630496 7530112757349 62 69 = true) := ⟨by decide +kernel⟩
private lemma O548 : gBB 2 69 132800136 14968058630496 7530112757349 = true :=
  gBB_succ (k := 1) (qsg 62 99938 69 S547.down (qsg 23 99915 193 S546.down (qsg 16 99899 239 S545.down (qsg 23 99876 271 S544.down (qsg 61 99815 317 S543.down (qsg 25 99790 439 S542.down T541.down))))))

private def C549 : PLift (caseOK 6 2 4 67 2 = true) := ⟨by decide +kernel⟩
private def C550 : PLift (caseOK 6 2 4 67 3 = true) := ⟨by decide +kernel⟩
private def C551 : PLift (caseOK 6 2 4 67 4 = true) := ⟨by decide +kernel⟩
private def C552 : PLift (caseOK 6 2 4 67 5 = true) := ⟨by decide +kernel⟩
private def C553 : PLift (caseOK 6 2 4 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH554 : qsR 6 2 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 6 2 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O548)
    · exact C549.down
    · exact C550.down
    · exact C551.down
    · exact C552.down
    · exact C553.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 6 2 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS555 : PLift (qsR 6 2 4 69 118 = true) := ⟨by decide +kernel⟩
private def X104 : PLift (boxOK 6 2 4 = true) := ⟨box_of XB527.down (qs_cut 136 (qs_split 33 13 123 QS528.down (qs_split 59 1 122 QH539 (qs_split 61 3 119 QS540.down (qs_split 67 1 118 QH554 QS555.down)))) (by decide +kernel))⟩

private def X105 : PLift (boxOK 6 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 6 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def XB556 : PLift (baseB 6 3 2 = true) := ⟨by decide +kernel⟩
private def QS557 : PLift (qsR 6 3 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS558 : PLift (qsR 6 3 2 533 85 = true) := ⟨by decide +kernel⟩
private def X107 : PLift (boxOK 6 3 2 = true) := ⟨box_of XB556.down (qs_cut 335 (qs_split 33 250 85 QS557.down QS558.down) (by decide +kernel))⟩

private def X108 : PLift (boxOK 6 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 151 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 6 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 6 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 6 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 6 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 168 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 6 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 6 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 6 4 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 6 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 6 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 6 5 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 6 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 6 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 6 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def XB559 : PLift (baseB 7 1 2 = true) := ⟨by decide +kernel⟩
private def QS560 : PLift (qsR 7 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS561 : PLift (qsR 7 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS562 : PLift (qsR 7 1 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS563 : PLift (qsR 7 1 2 1533 198 = true) := ⟨by decide +kernel⟩
private def X122 : PLift (boxOK 7 1 2 = true) := ⟨box_of XB559.down (qs_cut 948 (qs_split 33 250 698 QS560.down (qs_split 533 250 448 QS561.down (qs_split 1033 250 198 QS562.down QS563.down))) (by decide +kernel))⟩

private def XB564 : PLift (baseB 7 1 3 = true) := ⟨by decide +kernel⟩
private def QS565 : PLift (qsR 7 1 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS566 : PLift (qsR 7 1 3 533 195 = true) := ⟨by decide +kernel⟩
private def X123 : PLift (boxOK 7 1 3 = true) := ⟨box_of XB564.down (qs_cut 445 (qs_split 33 250 195 QS565.down QS566.down) (by decide +kernel))⟩

private def X124 : PLift (boxOK 7 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 204 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 7 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 89 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 7 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 7 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB567 : PLift (baseB 7 2 2 = true) := ⟨by decide +kernel⟩
private def QS568 : PLift (qsR 7 2 2 33 13 = true) := ⟨by decide +kernel⟩
private def C569 : PLift (caseOK 7 2 2 59 1 = true) := ⟨by decide +kernel⟩
private def T570 : PLift (qloop (gBB 1) 2 99692 677 307577984 6478371112320 3251207984661 = true) := ⟨by decide +kernel⟩
private def S571 : PLift (segQ (gBB 1) 2 307577984 6478371112320 3251207984661 77 523 = true) := ⟨by decide +kernel⟩
private def S572 : PLift (segQ (gBB 1) 2 307577984 6478371112320 3251207984661 51 421 = true) := ⟨by decide +kernel⟩
private def S573 : PLift (segQ (gBB 1) 2 307577984 6478371112320 3251207984661 27 367 = true) := ⟨by decide +kernel⟩
private def S574 : PLift (segQ (gBB 1) 2 307577984 6478371112320 3251207984661 42 283 = true) := ⟨by decide +kernel⟩
private def S575 : PLift (segQ (gBB 1) 2 307577984 6478371112320 3251207984661 111 61 = true) := ⟨by decide +kernel⟩
private lemma O576 : gBB 2 61 307577984 6478371112320 3251207984661 = true :=
  gBB_succ (k := 1) (qsg 111 99889 61 S575.down (qsg 42 99847 283 S574.down (qsg 27 99820 367 S573.down (qsg 51 99769 421 S572.down (qsg 77 99692 523 S571.down T570.down)))))

private def C577 : PLift (caseOK 7 2 2 59 3 = true) := ⟨by decide +kernel⟩
private def C578 : PLift (caseOK 7 2 2 59 4 = true) := ⟨by decide +kernel⟩
private def C579 : PLift (caseOK 7 2 2 59 5 = true) := ⟨by decide +kernel⟩
private def C580 : PLift (caseOK 7 2 2 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH581 : qsR 7 2 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 7 2 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C569.down
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O576)
    · exact C577.down
    · exact C578.down
    · exact C579.down
    · exact C580.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 7 2 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS582 : PLift (qsR 7 2 2 61 3 = true) := ⟨by decide +kernel⟩
private def T583 : PLift (qloop (gBB 1) 2 99784 501 15980283059 124408143360 62577114327 = true) := ⟨by decide +kernel⟩
private def S584 : PLift (segQ (gBB 1) 2 15980283059 124408143360 62577114327 94 313 = true) := ⟨by decide +kernel⟩
private def S585 : PLift (segQ (gBB 1) 2 15980283059 124408143360 62577114327 28 257 = true) := ⟨by decide +kernel⟩
private def S586 : PLift (segQ (gBB 1) 2 15980283059 124408143360 62577114327 14 229 = true) := ⟨by decide +kernel⟩
private def S587 : PLift (segQ (gBB 1) 2 15980283059 124408143360 62577114327 9 211 = true) := ⟨by decide +kernel⟩
private def S588 : PLift (segQ (gBB 1) 2 15980283059 124408143360 62577114327 6 199 = true) := ⟨by decide +kernel⟩
private def S589 : PLift (segQ (gBB 1) 2 15980283059 124408143360 62577114327 3 193 = true) := ⟨by decide +kernel⟩
private def S590 : PLift (segQ (gBB 1) 2 15980283059 124408143360 62577114327 62 69 = true) := ⟨by decide +kernel⟩
private lemma O591 : gBB 2 69 15980283059 124408143360 62577114327 = true :=
  gBB_succ (k := 1) (qsg 62 99938 69 S590.down (qsg 3 99935 193 S589.down (qsg 6 99929 199 S588.down (qsg 9 99920 211 S587.down (qsg 14 99906 229 S586.down (qsg 28 99878 257 S585.down (qsg 94 99784 313 S584.down T583.down)))))))

private def C592 : PLift (caseOK 7 2 2 67 2 = true) := ⟨by decide +kernel⟩
private def C593 : PLift (caseOK 7 2 2 67 3 = true) := ⟨by decide +kernel⟩
private def C594 : PLift (caseOK 7 2 2 67 4 = true) := ⟨by decide +kernel⟩
private def C595 : PLift (caseOK 7 2 2 67 5 = true) := ⟨by decide +kernel⟩
private def C596 : PLift (caseOK 7 2 2 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH597 : qsR 7 2 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 7 2 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O591)
    · exact C592.down
    · exact C593.down
    · exact C594.down
    · exact C595.down
    · exact C596.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 7 2 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS598 : PLift (qsR 7 2 2 69 1 = true) := ⟨by decide +kernel⟩
private def C599 : PLift (caseOK 7 2 2 71 1 = true) := ⟨by decide +kernel⟩
private def T600 : PLift (qloop (gBB 1) 2 99810 453 212394160 9354394661760 4708227363021 = true) := ⟨by decide +kernel⟩
private def S601 : PLift (segQ (gBB 1) 2 212394160 9354394661760 4708227363021 91 271 = true) := ⟨by decide +kernel⟩
private def S602 : PLift (segQ (gBB 1) 2 212394160 9354394661760 4708227363021 30 211 = true) := ⟨by decide +kernel⟩
private def S603 : PLift (segQ (gBB 1) 2 212394160 9354394661760 4708227363021 9 193 = true) := ⟨by decide +kernel⟩
private def S604 : PLift (segQ (gBB 1) 2 212394160 9354394661760 4708227363021 60 73 = true) := ⟨by decide +kernel⟩
private lemma O605 : gBB 2 73 212394160 9354394661760 4708227363021 = true :=
  gBB_succ (k := 1) (qsg 60 99940 73 S604.down (qsg 9 99931 193 S603.down (qsg 30 99901 211 S602.down (qsg 91 99810 271 S601.down T600.down))))

private def C606 : PLift (caseOK 7 2 2 71 3 = true) := ⟨by decide +kernel⟩
private def C607 : PLift (caseOK 7 2 2 71 4 = true) := ⟨by decide +kernel⟩
private def C608 : PLift (caseOK 7 2 2 71 5 = true) := ⟨by decide +kernel⟩
private def C609 : PLift (caseOK 7 2 2 71 6 = true) := ⟨by decide +kernel⟩
private lemma QH610 : qsR 7 2 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 7 2 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C599.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O605)
    · exact C606.down
    · exact C607.down
    · exact C608.down
    · exact C609.down
  show (smallDiv 71 || (List.range' 1 6).all (fun e => caseOK 7 2 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS611 : PLift (qsR 7 2 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS612 : PLift (qsR 7 2 2 573 221 = true) := ⟨by decide +kernel⟩
private def X128 : PLift (boxOK 7 2 2 = true) := ⟨box_of XB567.down (qs_cut 491 (qs_split 33 13 478 QS568.down (qs_split 59 1 477 QH581 (qs_split 61 3 474 QS582.down (qs_split 67 1 473 QH597 (qs_split 69 1 472 QS598.down (qs_split 71 1 471 QH610 (qs_split 73 250 221 QS611.down QS612.down))))))) (by decide +kernel))⟩

private def XB613 : PLift (baseB 7 2 3 = true) := ⟨by decide +kernel⟩
private def QS614 : PLift (qsR 7 2 3 33 13 = true) := ⟨by decide +kernel⟩
private def T615 : PLift (qloop (gBB 1) 2 99641 779 955110584 2085954048000 1046999181501 = true) := ⟨by decide +kernel⟩
private def S616 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 23 733 = true) := ⟨by decide +kernel⟩
private def S617 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 93 547 = true) := ⟨by decide +kernel⟩
private def S618 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 30 487 = true) := ⟨by decide +kernel⟩
private def S619 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 24 439 = true) := ⟨by decide +kernel⟩
private def S620 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 15 409 = true) := ⟨by decide +kernel⟩
private def S621 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 18 373 = true) := ⟨by decide +kernel⟩
private def S622 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 3 367 = true) := ⟨by decide +kernel⟩
private def S623 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 18 331 = true) := ⟨by decide +kernel⟩
private def S624 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 9 313 = true) := ⟨by decide +kernel⟩
private def S625 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 15 283 = true) := ⟨by decide +kernel⟩
private def S626 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 3 277 = true) := ⟨by decide +kernel⟩
private def S627 : PLift (segQ (gBB 1) 2 955110584 2085954048000 1046999181501 108 61 = true) := ⟨by decide +kernel⟩
private lemma O628 : gBB 2 61 955110584 2085954048000 1046999181501 = true :=
  gBB_succ (k := 1) (qsg 108 99892 61 S627.down (qsg 3 99889 277 S626.down (qsg 15 99874 283 S625.down (qsg 9 99865 313 S624.down (qsg 18 99847 331 S623.down (qsg 3 99844 367 S622.down (qsg 18 99826 373 S621.down (qsg 15 99811 409 S620.down (qsg 24 99787 439 S619.down (qsg 30 99757 487 S618.down (qsg 93 99664 547 S617.down (qsg 23 99641 733 S616.down T615.down))))))))))))

private def C629 : PLift (caseOK 7 2 3 59 2 = true) := ⟨by decide +kernel⟩
private def C630 : PLift (caseOK 7 2 3 59 3 = true) := ⟨by decide +kernel⟩
private def C631 : PLift (caseOK 7 2 3 59 4 = true) := ⟨by decide +kernel⟩
private def C632 : PLift (caseOK 7 2 3 59 5 = true) := ⟨by decide +kernel⟩
private def C633 : PLift (caseOK 7 2 3 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH634 : qsR 7 2 3 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 7 2 3 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O628)
    · exact C629.down
    · exact C630.down
    · exact C631.down
    · exact C632.down
    · exact C633.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 7 2 3 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS635 : PLift (qsR 7 2 3 61 3 = true) := ⟨by decide +kernel⟩
private def T636 : PLift (qloop (gBB 1) 2 99778 513 841067529 2364081254400 1188965172213 = true) := ⟨by decide +kernel⟩
private def S637 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 46 421 = true) := ⟨by decide +kernel⟩
private def S638 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 45 331 = true) := ⟨by decide +kernel⟩
private def S639 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 25 281 = true) := ⟨by decide +kernel⟩
private def S640 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 9 263 = true) := ⟨by decide +kernel⟩
private def S641 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 11 241 = true) := ⟨by decide +kernel⟩
private def S642 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 6 229 = true) := ⟨by decide +kernel⟩
private def S643 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 9 211 = true) := ⟨by decide +kernel⟩
private def S644 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 6 199 = true) := ⟨by decide +kernel⟩
private def S645 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 3 193 = true) := ⟨by decide +kernel⟩
private def S646 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 1 191 = true) := ⟨by decide +kernel⟩
private def S647 : PLift (segQ (gBB 1) 2 841067529 2364081254400 1188965172213 61 69 = true) := ⟨by decide +kernel⟩
private lemma O648 : gBB 2 69 841067529 2364081254400 1188965172213 = true :=
  gBB_succ (k := 1) (qsg 61 99939 69 S647.down (qsg 1 99938 191 S646.down (qsg 3 99935 193 S645.down (qsg 6 99929 199 S644.down (qsg 9 99920 211 S643.down (qsg 6 99914 229 S642.down (qsg 11 99903 241 S641.down (qsg 9 99894 263 S640.down (qsg 25 99869 281 S639.down (qsg 45 99824 331 S638.down (qsg 46 99778 421 S637.down T636.down)))))))))))

private def C649 : PLift (caseOK 7 2 3 67 2 = true) := ⟨by decide +kernel⟩
private def C650 : PLift (caseOK 7 2 3 67 3 = true) := ⟨by decide +kernel⟩
private def C651 : PLift (caseOK 7 2 3 67 4 = true) := ⟨by decide +kernel⟩
private def C652 : PLift (caseOK 7 2 3 67 5 = true) := ⟨by decide +kernel⟩
private def C653 : PLift (caseOK 7 2 3 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH654 : qsR 7 2 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 7 2 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O648)
    · exact C649.down
    · exact C650.down
    · exact C651.down
    · exact C652.down
    · exact C653.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 7 2 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS655 : PLift (qsR 7 2 3 69 186 = true) := ⟨by decide +kernel⟩
private def QS656 : PLift (qsR 7 2 3 441 22 = true) := ⟨by decide +kernel⟩
private def X129 : PLift (boxOK 7 2 3 = true) := ⟨box_of XB613.down (qs_cut 226 (qs_split 33 13 213 QS614.down (qs_split 59 1 212 QH634 (qs_split 61 3 209 QS635.down (qs_split 67 1 208 QH654 (qs_split 69 186 22 QS655.down QS656.down))))) (by decide +kernel))⟩

private def XB657 : PLift (baseB 7 2 4 = true) := ⟨by decide +kernel⟩
private def QS658 : PLift (qsR 7 2 4 33 17 = true) := ⟨by decide +kernel⟩
private def T659 : PLift (qloop (gBB 1) 2 99857 355 44266712 44917870364160 22590338272047 = true) := ⟨by decide +kernel⟩
private def S660 : PLift (segQ (gBB 1) 2 44266712 44917870364160 22590338272047 46 263 = true) := ⟨by decide +kernel⟩
private def S661 : PLift (segQ (gBB 1) 2 44266712 44917870364160 22590338272047 97 69 = true) := ⟨by decide +kernel⟩
private lemma O662 : gBB 2 69 44266712 44917870364160 22590338272047 = true :=
  gBB_succ (k := 1) (qsg 97 99903 69 S661.down (qsg 46 99857 263 S660.down T659.down))

private def C663 : PLift (caseOK 7 2 4 67 2 = true) := ⟨by decide +kernel⟩
private def C664 : PLift (caseOK 7 2 4 67 3 = true) := ⟨by decide +kernel⟩
private def C665 : PLift (caseOK 7 2 4 67 4 = true) := ⟨by decide +kernel⟩
private def C666 : PLift (caseOK 7 2 4 67 5 = true) := ⟨by decide +kernel⟩
private def C667 : PLift (caseOK 7 2 4 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH668 : qsR 7 2 4 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 7 2 4 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O662)
    · exact C663.down
    · exact C664.down
    · exact C665.down
    · exact C666.down
    · exact C667.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 7 2 4 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS669 : PLift (qsR 7 2 4 69 81 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 7 2 4 = true) := ⟨box_of XB657.down (qs_cut 99 (qs_split 33 17 82 QS658.down (qs_split 67 1 81 QH668 QS669.down)) (by decide +kernel))⟩

private def X131 : PLift (boxOK 7 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 7 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 7 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 250 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 7 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 111 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 7 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 7 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 7 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 124 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 7 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 7 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 7 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 7 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 7 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 7 6 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 7 7 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB670 : PLift (baseB 8 1 2 = true) := ⟨by decide +kernel⟩
private def QS671 : PLift (qsR 8 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS672 : PLift (qsR 8 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS673 : PLift (qsR 8 1 2 1033 216 = true) := ⟨by decide +kernel⟩
private def X145 : PLift (boxOK 8 1 2 = true) := ⟨box_of XB670.down (qs_cut 716 (qs_split 33 250 466 QS671.down (qs_split 533 250 216 QS672.down QS673.down)) (by decide +kernel))⟩

private def XB674 : PLift (baseB 8 1 3 = true) := ⟨by decide +kernel⟩
private def QS675 : PLift (qsR 8 1 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS676 : PLift (qsR 8 1 3 533 84 = true) := ⟨by decide +kernel⟩
private def X146 : PLift (boxOK 8 1 3 = true) := ⟨box_of XB674.down (qs_cut 334 (qs_split 33 250 84 QS675.down QS676.down) (by decide +kernel))⟩

private def X147 : PLift (boxOK 8 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 151 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 8 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 8 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 8 1 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB677 : PLift (baseB 8 2 2 = true) := ⟨by decide +kernel⟩
private def QS678 : PLift (qsR 8 2 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS679 : PLift (qsR 8 2 2 533 119 = true) := ⟨by decide +kernel⟩
private def X151 : PLift (boxOK 8 2 2 = true) := ⟨box_of XB677.down (qs_cut 369 (qs_split 33 250 119 QS678.down QS679.down) (by decide +kernel))⟩

private def X152 : PLift (boxOK 8 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 168 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 8 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 8 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 8 2 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 8 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 186 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 8 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 8 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 8 3 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 8 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 8 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 8 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 8 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 8 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 8 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def XB680 : PLift (baseB 9 1 2 = true) := ⟨by decide +kernel⟩
private def QS681 : PLift (qsR 9 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS682 : PLift (qsR 9 1 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS683 : PLift (qsR 9 1 2 1033 40 = true) := ⟨by decide +kernel⟩
private def X166 : PLift (boxOK 9 1 2 = true) := ⟨box_of XB680.down (qs_cut 540 (qs_split 33 250 290 QS681.down (qs_split 533 250 40 QS682.down QS683.down)) (by decide +kernel))⟩

private def X167 : PLift (boxOK 9 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 250 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 9 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 110 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 9 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 9 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def XB684 : PLift (baseB 9 2 2 = true) := ⟨by decide +kernel⟩
private def QS685 : PLift (qsR 9 2 2 33 17 = true) := ⟨by decide +kernel⟩
private def T686 : PLift (qloop (gBB 0) 1 98617 2961 9199932 217246051452672 108696447585999 = true) := ⟨by decide +kernel⟩
private def S687 : PLift (segQ (gBB 0) 1 9199932 217246051452672 108696447585999 1383 195 = true) := ⟨by decide +kernel⟩
private lemma O688 : gBB 1 195 9199932 217246051452672 108696447585999 = true :=
  gBB_succ (k := 0) (qsg 1383 98617 195 S687.down T686.down)

private def H689 : PLift ((gtest 41929607755373184 20978414384097807 || gBB 1 195 47668 41929607755373184 20978414384097807) = true) := ⟨by decide +kernel⟩
private def E690 : PLift (eloop (gBB 1) 2 193 1775587006 1119825007488 563194028943 98 7189057 7226500 = true) := ⟨by decide +kernel⟩
private def T691 : PLift (qloop (gBB 1) 2 99778 513 1775587006 1119825007488 563194028943 = true) := ⟨by decide +kernel⟩
private def S692 : PLift (segQ (gBB 1) 2 1775587006 1119825007488 563194028943 91 331 = true) := ⟨by decide +kernel⟩
private def S693 : PLift (segQ (gBB 1) 2 1775587006 1119825007488 563194028943 30 271 = true) := ⟨by decide +kernel⟩
private def S694 : PLift (segQ (gBB 1) 2 1775587006 1119825007488 563194028943 21 229 = true) := ⟨by decide +kernel⟩
private def S695 : PLift (segQ (gBB 1) 2 1775587006 1119825007488 563194028943 9 211 = true) := ⟨by decide +kernel⟩
private def S696 : PLift (segQ (gBB 1) 2 1775587006 1119825007488 563194028943 8 195 = true) := ⟨by decide +kernel⟩
private def S697 : PLift (segQ (gBB 1) 2 1775587006 1119825007488 563194028943 62 69 = true) := ⟨by decide +kernel⟩
private lemma O698 : gBB 2 69 1775587006 1119825007488 563194028943 = true :=
  gBB_succ (k := 1) (qsg 62 99938 69 S697.down (qsg 1 99937 193 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1775587006) (num := 1119825007488) (den := 563194028943) (q := 193) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 193) (cap := 1775587006) (num := 1119825007488) (den := 563194028943) (n := 99) (pw := 193) (s := 194) (rec_ok (a := gtest 217246051452672 108696447585999) O688) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 193) (cap := 1775587006) (num := 1119825007488) (den := 563194028943) (n := 98) (pw := 37249) (s := 37443) H689.down E690.down))) (qsg 8 99929 195 S696.down (qsg 9 99920 211 S695.down (qsg 21 99899 229 S694.down (qsg 30 99869 271 S693.down (qsg 91 99778 331 S692.down T691.down)))))))

private def C699 : PLift (caseOK 9 2 2 67 2 = true) := ⟨by decide +kernel⟩
private def C700 : PLift (caseOK 9 2 2 67 3 = true) := ⟨by decide +kernel⟩
private def C701 : PLift (caseOK 9 2 2 67 4 = true) := ⟨by decide +kernel⟩
private def C702 : PLift (caseOK 9 2 2 67 5 = true) := ⟨by decide +kernel⟩
private def C703 : PLift (caseOK 9 2 2 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH704 : qsR 9 2 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 9 2 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O698)
    · exact C699.down
    · exact C700.down
    · exact C701.down
    · exact C702.down
    · exact C703.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 9 2 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS705 : PLift (qsR 9 2 2 69 114 = true) := ⟨by decide +kernel⟩
private def QS706 : PLift (qsR 9 2 2 297 144 = true) := ⟨by decide +kernel⟩
private def X171 : PLift (boxOK 9 2 2 = true) := ⟨box_of XB684.down (qs_cut 276 (qs_split 33 17 259 QS685.down (qs_split 67 1 258 QH704 (qs_split 69 114 144 QS705.down QS706.down))) (by decide +kernel))⟩

private def XB707 : PLift (baseB 9 2 3 = true) := ⟨by decide +kernel⟩
private def QS708 : PLift (qsR 9 2 3 33 13 = true) := ⟨by decide +kernel⟩
private def T709 : PLift (qloop (gBB 1) 2 99793 475 106123398 18776130278400 9422992633509 = true) := ⟨by decide +kernel⟩
private def S710 : PLift (segQ (gBB 1) 2 106123398 18776130278400 9422992633509 27 421 = true) := ⟨by decide +kernel⟩
private def S711 : PLift (segQ (gBB 1) 2 106123398 18776130278400 9422992633509 180 61 = true) := ⟨by decide +kernel⟩
private lemma O712 : gBB 2 61 106123398 18776130278400 9422992633509 = true :=
  gBB_succ (k := 1) (qsg 180 99820 61 S711.down (qsg 27 99793 421 S710.down T709.down))

private def C713 : PLift (caseOK 9 2 3 59 2 = true) := ⟨by decide +kernel⟩
private def C714 : PLift (caseOK 9 2 3 59 3 = true) := ⟨by decide +kernel⟩
private def C715 : PLift (caseOK 9 2 3 59 4 = true) := ⟨by decide +kernel⟩
private def C716 : PLift (caseOK 9 2 3 59 5 = true) := ⟨by decide +kernel⟩
private def C717 : PLift (caseOK 9 2 3 59 6 = true) := ⟨by decide +kernel⟩
private lemma QH718 : qsR 9 2 3 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 9 2 3 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O712)
    · exact C713.down
    · exact C714.down
    · exact C715.down
    · exact C716.down
    · exact C717.down
  show (smallDiv 59 || (List.range' 1 6).all (fun e => caseOK 9 2 3 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS719 : PLift (qsR 9 2 3 61 3 = true) := ⟨by decide +kernel⟩
private def T720 : PLift (qloop (gBB 1) 2 99807 455 93451947 21279614315520 10700686549917 = true) := ⟨by decide +kernel⟩
private def S721 : PLift (segQ (gBB 1) 2 93451947 21279614315520 10700686549917 36 383 = true) := ⟨by decide +kernel⟩
private def S722 : PLift (segQ (gBB 1) 2 93451947 21279614315520 10700686549917 53 277 = true) := ⟨by decide +kernel⟩
private def S723 : PLift (segQ (gBB 1) 2 93451947 21279614315520 10700686549917 24 229 = true) := ⟨by decide +kernel⟩
private def S724 : PLift (segQ (gBB 1) 2 93451947 21279614315520 10700686549917 80 69 = true) := ⟨by decide +kernel⟩
private lemma O725 : gBB 2 69 93451947 21279614315520 10700686549917 = true :=
  gBB_succ (k := 1) (qsg 80 99920 69 S724.down (qsg 24 99896 229 S723.down (qsg 53 99843 277 S722.down (qsg 36 99807 383 S721.down T720.down))))

private def C726 : PLift (caseOK 9 2 3 67 2 = true) := ⟨by decide +kernel⟩
private def C727 : PLift (caseOK 9 2 3 67 3 = true) := ⟨by decide +kernel⟩
private def C728 : PLift (caseOK 9 2 3 67 4 = true) := ⟨by decide +kernel⟩
private def C729 : PLift (caseOK 9 2 3 67 5 = true) := ⟨by decide +kernel⟩
private def C730 : PLift (caseOK 9 2 3 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH731 : qsR 9 2 3 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 9 2 3 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O725)
    · exact C726.down
    · exact C727.down
    · exact C728.down
    · exact C729.down
    · exact C730.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 9 2 3 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS732 : PLift (qsR 9 2 3 69 105 = true) := ⟨by decide +kernel⟩
private def X172 : PLift (boxOK 9 2 3 = true) := ⟨box_of XB707.down (qs_cut 123 (qs_split 33 13 110 QS708.down (qs_split 59 1 109 QH718 (qs_split 61 3 106 QS719.down (qs_split 67 1 105 QH731 QS732.down)))) (by decide +kernel))⟩

private def X173 : PLift (boxOK 9 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 9 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 9 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 137 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 9 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 9 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 9 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 9 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 9 4 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 9 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 9 5 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 9 6 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB733 : PLift (baseB 10 1 2 = true) := ⟨by decide +kernel⟩
private def QS734 : PLift (qsR 10 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS735 : PLift (qsR 10 1 2 533 156 = true) := ⟨by decide +kernel⟩
private def X184 : PLift (boxOK 10 1 2 = true) := ⟨box_of XB733.down (qs_cut 406 (qs_split 33 250 156 QS734.down QS735.down) (by decide +kernel))⟩

private def X185 : PLift (boxOK 10 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 185 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 10 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 10 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 10 1 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB736 : PLift (baseB 10 2 2 = true) := ⟨by decide +kernel⟩
private def QS737 : PLift (qsR 10 2 2 33 17 = true) := ⟨by decide +kernel⟩
private def T738 : PLift (qloop (gBB 1) 2 99778 513 591862335 3359512951776 1689582086829 = true) := ⟨by decide +kernel⟩
private def S739 : PLift (segQ (gBB 1) 2 591862335 3359512951776 1689582086829 91 331 = true) := ⟨by decide +kernel⟩
private def S740 : PLift (segQ (gBB 1) 2 591862335 3359512951776 1689582086829 30 271 = true) := ⟨by decide +kernel⟩
private def S741 : PLift (segQ (gBB 1) 2 591862335 3359512951776 1689582086829 21 229 = true) := ⟨by decide +kernel⟩
private def S742 : PLift (segQ (gBB 1) 2 591862335 3359512951776 1689582086829 9 211 = true) := ⟨by decide +kernel⟩
private def S743 : PLift (segQ (gBB 1) 2 591862335 3359512951776 1689582086829 6 199 = true) := ⟨by decide +kernel⟩
private def S744 : PLift (segQ (gBB 1) 2 591862335 3359512951776 1689582086829 65 69 = true) := ⟨by decide +kernel⟩
private lemma O745 : gBB 2 69 591862335 3359512951776 1689582086829 = true :=
  gBB_succ (k := 1) (qsg 65 99935 69 S744.down (qsg 6 99929 199 S743.down (qsg 9 99920 211 S742.down (qsg 21 99899 229 S741.down (qsg 30 99869 271 S740.down (qsg 91 99778 331 S739.down T738.down))))))

private def C746 : PLift (caseOK 10 2 2 67 2 = true) := ⟨by decide +kernel⟩
private def C747 : PLift (caseOK 10 2 2 67 3 = true) := ⟨by decide +kernel⟩
private def C748 : PLift (caseOK 10 2 2 67 4 = true) := ⟨by decide +kernel⟩
private def C749 : PLift (caseOK 10 2 2 67 5 = true) := ⟨by decide +kernel⟩
private def C750 : PLift (caseOK 10 2 2 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH751 : qsR 10 2 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 10 2 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O745)
    · exact C746.down
    · exact C747.down
    · exact C748.down
    · exact C749.down
    · exact C750.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 10 2 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS752 : PLift (qsR 10 2 2 69 188 = true) := ⟨by decide +kernel⟩
private def X189 : PLift (boxOK 10 2 2 = true) := ⟨box_of XB736.down (qs_cut 206 (qs_split 33 17 189 QS737.down (qs_split 67 1 188 QH751 QS752.down)) (by decide +kernel))⟩

private def XB753 : PLift (baseB 10 2 3 = true) := ⟨by decide +kernel⟩
private def QS754 : PLift (qsR 10 2 3 33 17 = true) := ⟨by decide +kernel⟩
private def QS755 : PLift (qsR 10 2 3 67 60 = true) := ⟨by decide +kernel⟩
private def QS756 : PLift (qsR 10 2 3 187 12 = true) := ⟨by decide +kernel⟩
private def X190 : PLift (boxOK 10 2 3 = true) := ⟨box_of XB753.down (qs_cut 89 (qs_split 33 17 72 QS754.down (qs_split 67 60 12 QS755.down QS756.down)) (by decide +kernel))⟩

private def X191 : PLift (boxOK 10 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 10 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 10 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 100 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 10 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 10 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 10 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 10 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 10 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def XB757 : PLift (baseB 11 1 2 = true) := ⟨by decide +kernel⟩
private def QS758 : PLift (qsR 11 1 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS759 : PLift (qsR 11 1 2 533 54 = true) := ⟨by decide +kernel⟩
private def X199 : PLift (boxOK 11 1 2 = true) := ⟨box_of XB757.down (qs_cut 304 (qs_split 33 250 54 QS758.down QS759.down) (by decide +kernel))⟩

private def X200 : PLift (boxOK 11 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 137 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 11 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 11 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 11 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 152 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 11 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 11 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 11 2 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 11 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 11 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 11 3 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 11 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 11 4 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 11 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 12 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 227 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 12 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 100 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 12 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 12 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def XB760 : PLift (baseB 12 2 2 = true) := ⟨by decide +kernel⟩
private def QS761 : PLift (qsR 12 2 2 33 17 = true) := ⟨by decide +kernel⟩
private def T762 : PLift (qloop (gBB 1) 2 99832 405 65762481 30235768283232 15206238781461 = true) := ⟨by decide +kernel⟩
private def S763 : PLift (segQ (gBB 1) 2 65762481 30235768283232 15206238781461 61 283 = true) := ⟨by decide +kernel⟩
private def S764 : PLift (segQ (gBB 1) 2 65762481 30235768283232 15206238781461 107 69 = true) := ⟨by decide +kernel⟩
private lemma O765 : gBB 2 69 65762481 30235768283232 15206238781461 = true :=
  gBB_succ (k := 1) (qsg 107 99893 69 S764.down (qsg 61 99832 283 S763.down T762.down))

private def C766 : PLift (caseOK 12 2 2 67 2 = true) := ⟨by decide +kernel⟩
private def C767 : PLift (caseOK 12 2 2 67 3 = true) := ⟨by decide +kernel⟩
private def C768 : PLift (caseOK 12 2 2 67 4 = true) := ⟨by decide +kernel⟩
private def C769 : PLift (caseOK 12 2 2 67 5 = true) := ⟨by decide +kernel⟩
private def C770 : PLift (caseOK 12 2 2 67 6 = true) := ⟨by decide +kernel⟩
private lemma QH771 : qsR 12 2 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 6, caseOK 12 2 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O765)
    · exact C766.down
    · exact C767.down
    · exact C768.down
    · exact C769.down
    · exact C770.down
  show (smallDiv 67 || (List.range' 1 6).all (fun e => caseOK 12 2 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS772 : PLift (qsR 12 2 2 69 93 = true) := ⟨by decide +kernel⟩
private def X217 : PLift (boxOK 12 2 2 = true) := ⟨box_of XB760.down (qs_cut 111 (qs_split 33 17 94 QS761.down (qs_split 67 1 93 QH771 QS772.down)) (by decide +kernel))⟩

private def X218 : PLift (boxOK 12 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 12 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 12 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 12 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 12 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 12 5 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 13 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 168 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 13 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 13 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 13 1 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 13 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 13 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 13 2 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 13 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 13 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 13 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 14 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 124 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 14 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 14 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 14 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 14 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 14 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 14 3 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 14 4 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 15 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 15 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 15 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 15 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 15 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 15 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 16 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 16 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 16 1 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 16 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 16 2 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 16 3 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 17 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 17 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 17 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 18 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 18 1 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 18 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 19 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 19 2 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 20 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 21 1 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b2, b3] => boxOK b0 b2 b3
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b2, b3] => decide (PF b0 b2 b3 * 1666665 < 10 ^ 21) && !decide (2 * PF b0 b2 b3 ≤ SF b0 b2 b3)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[3, 1, 2], [3, 1, 3], [3, 1, 4], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 1, 8], [3, 2, 2], [3, 2, 3], [3, 2, 4], [3, 2, 5], [3, 2, 6], [3, 2, 7], [3, 2, 8], [3, 3, 2], [3, 3, 3], [3, 3, 4], [3, 3, 5], [3, 3, 6], [3, 3, 7], [3, 4, 2], [3, 4, 3], [3, 4, 4], [3, 4, 5], [3, 4, 6], [3, 5, 2], [3, 5, 3], [3, 5, 4], [3, 5, 5], [3, 6, 2], [3, 6, 3], [3, 6, 4], [3, 7, 2], [3, 7, 3], [3, 8, 2]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 2 7).map (fun b3 => [3, b2, b3]))

private def cover3 : PLift ((allB3).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 3 b2 b3 < 2 * PF 3 b2 b3) (hs : PF 3 b2 b3 * 1666665 < 10 ^ 21) : boxOK 3 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 9 2 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 9 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 1 9 ≤ PF 3 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 9 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [3, b2, b3] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [3, b2, b3] ∈ liveL0 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 [3, b2, b3] hlv

private def liveL1 : List (List ℕ) :=
  [[4, 1, 2], [4, 1, 3], [4, 1, 4], [4, 1, 5], [4, 1, 6], [4, 1, 7], [4, 1, 8], [4, 2, 2], [4, 2, 3], [4, 2, 4], [4, 2, 5], [4, 2, 6], [4, 2, 7], [4, 3, 2], [4, 3, 3], [4, 3, 4], [4, 3, 5], [4, 3, 6], [4, 4, 2], [4, 4, 3], [4, 4, 4], [4, 4, 5], [4, 5, 2], [4, 5, 3], [4, 5, 4], [4, 5, 5], [4, 6, 2], [4, 6, 3], [4, 6, 4], [4, 7, 2], [4, 7, 3], [4, 8, 2]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 2 7).map (fun b3 => [4, b2, b3]))

private def cover4 : PLift ((allB4).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 4 b2 b3 < 2 * PF 4 b2 b3) (hs : PF 4 b2 b3 * 1666665 < 10 ^ 21) : boxOK 4 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 2 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 1 9 ≤ PF 4 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 9 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [4, b2, b3] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [4, b2, b3] ∈ liveL1 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 [4, b2, b3] hlv

private def liveL2 : List (List ℕ) :=
  [[5, 1, 2], [5, 1, 3], [5, 1, 4], [5, 1, 5], [5, 1, 6], [5, 1, 7], [5, 1, 8], [5, 2, 2], [5, 2, 3], [5, 2, 4], [5, 2, 5], [5, 2, 6], [5, 2, 7], [5, 3, 2], [5, 3, 3], [5, 3, 4], [5, 3, 5], [5, 3, 6], [5, 4, 2], [5, 4, 3], [5, 4, 4], [5, 4, 5], [5, 5, 2], [5, 5, 3], [5, 5, 4], [5, 6, 2], [5, 6, 3], [5, 7, 2], [5, 8, 2]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 2 7).map (fun b3 => [5, b2, b3]))

private def cover5 : PLift ((allB5).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 5 b2 b3 < 2 * PF 5 b2 b3) (hs : PF 5 b2 b3 * 1666665 < 10 ^ 21) : boxOK 5 b2 b3 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 9 2 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 9 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 5 1 9 ≤ PF 5 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 9 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [5, b2, b3] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [5, b2, b3] ∈ liveL2 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [5, b2, b3] hlv

private def liveL3 : List (List ℕ) :=
  [[6, 1, 2], [6, 1, 3], [6, 1, 4], [6, 1, 5], [6, 1, 6], [6, 1, 7], [6, 2, 2], [6, 2, 3], [6, 2, 4], [6, 2, 5], [6, 2, 6], [6, 3, 2], [6, 3, 3], [6, 3, 4], [6, 3, 5], [6, 3, 6], [6, 4, 2], [6, 4, 3], [6, 4, 4], [6, 4, 5], [6, 5, 2], [6, 5, 3], [6, 5, 4], [6, 6, 2], [6, 6, 3], [6, 7, 2]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 2 6).map (fun b3 => [6, b2, b3]))

private def cover6 : PLift ((allB6).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 6 b2 b3 < 2 * PF 6 b2 b3) (hs : PF 6 b2 b3 * 1666665 < 10 ^ 21) : boxOK 6 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 2 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 8 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 1 8 ≤ PF 6 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 8 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [6, b2, b3] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [6, b2, b3] ∈ liveL3 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [6, b2, b3] hlv

private def liveL4 : List (List ℕ) :=
  [[7, 1, 2], [7, 1, 3], [7, 1, 4], [7, 1, 5], [7, 1, 6], [7, 1, 7], [7, 2, 2], [7, 2, 3], [7, 2, 4], [7, 2, 5], [7, 2, 6], [7, 3, 2], [7, 3, 3], [7, 3, 4], [7, 3, 5], [7, 4, 2], [7, 4, 3], [7, 4, 4], [7, 5, 2], [7, 5, 3], [7, 6, 2], [7, 6, 3], [7, 7, 2]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 2 6).map (fun b3 => [7, b2, b3]))

private def cover7 : PLift ((allB7).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 7 b2 b3 < 2 * PF 7 b2 b3) (hs : PF 7 b2 b3 * 1666665 < 10 ^ 21) : boxOK 7 b2 b3 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 8 2 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 8 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 7 1 8 ≤ PF 7 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 8 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [7, b2, b3] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [7, b2, b3] ∈ liveL4 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [7, b2, b3] hlv

private def liveL5 : List (List ℕ) :=
  [[8, 1, 2], [8, 1, 3], [8, 1, 4], [8, 1, 5], [8, 1, 6], [8, 1, 7], [8, 2, 2], [8, 2, 3], [8, 2, 4], [8, 2, 5], [8, 2, 6], [8, 3, 2], [8, 3, 3], [8, 3, 4], [8, 3, 5], [8, 4, 2], [8, 4, 3], [8, 4, 4], [8, 5, 2], [8, 5, 3], [8, 6, 2]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 2 6).map (fun b3 => [8, b2, b3]))

private def cover8 : PLift ((allB8).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 8 b2 b3 < 2 * PF 8 b2 b3) (hs : PF 8 b2 b3 * 1666665 < 10 ^ 21) : boxOK 8 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 8 7 2 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 7 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 1 8 ≤ PF 8 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 8 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [8, b2, b3] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [8, b2, b3] ∈ liveL5 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [8, b2, b3] hlv

private def liveL6 : List (List ℕ) :=
  [[9, 1, 2], [9, 1, 3], [9, 1, 4], [9, 1, 5], [9, 1, 6], [9, 2, 2], [9, 2, 3], [9, 2, 4], [9, 2, 5], [9, 3, 2], [9, 3, 3], [9, 3, 4], [9, 4, 2], [9, 4, 3], [9, 4, 4], [9, 5, 2], [9, 5, 3], [9, 6, 2]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 2 5).map (fun b3 => [9, b2, b3]))

private def cover9 : PLift ((allB9).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 9 b2 b3 < 2 * PF 9 b2 b3) (hs : PF 9 b2 b3 * 1666665 < 10 ^ 21) : boxOK 9 b2 b3 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 7 2 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 7 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 9 1 7 ≤ PF 9 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 7 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [9, b2, b3] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [9, b2, b3] ∈ liveL6 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [9, b2, b3] hlv

private def liveL7 : List (List ℕ) :=
  [[10, 1, 2], [10, 1, 3], [10, 1, 4], [10, 1, 5], [10, 1, 6], [10, 2, 2], [10, 2, 3], [10, 2, 4], [10, 2, 5], [10, 3, 2], [10, 3, 3], [10, 3, 4], [10, 4, 2], [10, 4, 3], [10, 5, 2]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 2 5).map (fun b3 => [10, b2, b3]))

private def cover10 : PLift ((allB10).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 10 b2 b3 < 2 * PF 10 b2 b3) (hs : PF 10 b2 b3 * 1666665 < 10 ^ 21) : boxOK 10 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 10 6 2 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 6 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 10 1 7 ≤ PF 10 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 7 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [10, b2, b3] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [10, b2, b3] ∈ liveL7 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [10, b2, b3] hlv

private def liveL8 : List (List ℕ) :=
  [[11, 1, 2], [11, 1, 3], [11, 1, 4], [11, 1, 5], [11, 2, 2], [11, 2, 3], [11, 2, 4], [11, 2, 5], [11, 3, 2], [11, 3, 3], [11, 3, 4], [11, 4, 2], [11, 4, 3], [11, 5, 2]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 2 4).map (fun b3 => [11, b2, b3]))

private def cover11 : PLift ((allB11).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 11 b2 b3 < 2 * PF 11 b2 b3) (hs : PF 11 b2 b3 * 1666665 < 10 ^ 21) : boxOK 11 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 6 2 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 6 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 11 1 6 ≤ PF 11 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 6 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [11, b2, b3] ∈ allB11 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [11, b2, b3] ∈ liveL8 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [11, b2, b3] hlv

private def liveL9 : List (List ℕ) :=
  [[12, 1, 2], [12, 1, 3], [12, 1, 4], [12, 1, 5], [12, 2, 2], [12, 2, 3], [12, 2, 4], [12, 3, 2], [12, 3, 3], [12, 4, 2], [12, 5, 2]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 2 4).map (fun b3 => [12, b2, b3]))

private def cover12 : PLift ((allB12).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 12 b2 b3 < 2 * PF 12 b2 b3) (hs : PF 12 b2 b3 * 1666665 < 10 ^ 21) : boxOK 12 b2 b3 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 12 6 2 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 6 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 12 1 6 ≤ PF 12 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 6 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [12, b2, b3] ∈ allB12 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [12, b2, b3] ∈ liveL9 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [12, b2, b3] hlv

private def liveL10 : List (List ℕ) :=
  [[13, 1, 2], [13, 1, 3], [13, 1, 4], [13, 1, 5], [13, 2, 2], [13, 2, 3], [13, 2, 4], [13, 3, 2], [13, 3, 3], [13, 4, 2]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, List.forall_mem_cons.mpr ⟨X233.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 2 4).map (fun b3 => [13, b2, b3]))

private def cover13 : PLift ((allB13).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 13 b2 b3 < 2 * PF 13 b2 b3) (hs : PF 13 b2 b3 * 1666665 < 10 ^ 21) : boxOK 13 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 13 5 2 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 5 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 13 1 6 ≤ PF 13 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 6 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [13, b2, b3] ∈ allB13 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [13, b2, b3] ∈ liveL10 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [13, b2, b3] hlv

private def liveL11 : List (List ℕ) :=
  [[14, 1, 2], [14, 1, 3], [14, 1, 4], [14, 2, 2], [14, 2, 3], [14, 3, 2], [14, 3, 3], [14, 4, 2]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 2 3).map (fun b3 => [14, b2, b3]))

private def cover14 : PLift ((allB14).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv14 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 14 b2 b3 < 2 * PF 14 b2 b3) (hs : PF 14 b2 b3 * 1666665 < 10 ^ 21) : boxOK 14 b2 b3 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 5 2 ≤ PF 14 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 5 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 14 1 5 ≤ PF 14 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 5 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [14, b2, b3] ∈ allB14 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [14, b2, b3] ∈ liveL11 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [14, b2, b3] hlv

private def liveL12 : List (List ℕ) :=
  [[15, 1, 2], [15, 1, 3], [15, 1, 4], [15, 2, 2], [15, 2, 3], [15, 3, 2]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 2 3).map (fun b3 => [15, b2, b3]))

private def cover15 : PLift ((allB15).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv15 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 15 b2 b3 < 2 * PF 15 b2 b3) (hs : PF 15 b2 b3 * 1666665 < 10 ^ 21) : boxOK 15 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 15 4 2 ≤ PF 15 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 4 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 15 1 5 ≤ PF 15 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 5 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [15, b2, b3] ∈ allB15 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [15, b2, b3] ∈ liveL12 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [15, b2, b3] hlv

private def liveL13 : List (List ℕ) :=
  [[16, 1, 2], [16, 1, 3], [16, 1, 4], [16, 2, 2], [16, 2, 3], [16, 3, 2]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 2 3).map (fun b3 => [16, b2, b3]))

private def cover16 : PLift ((allB16).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv16 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 16 b2 b3 < 2 * PF 16 b2 b3) (hs : PF 16 b2 b3 * 1666665 < 10 ^ 21) : boxOK 16 b2 b3 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 16 4 2 ≤ PF 16 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 4 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 16 1 5 ≤ PF 16 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 5 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [16, b2, b3] ∈ allB16 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [16, b2, b3] ∈ liveL13 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [16, b2, b3] hlv

private def liveL14 : List (List ℕ) :=
  [[17, 1, 2], [17, 1, 3], [17, 2, 2]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, fun _ h => nomatch h⟩⟩⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 2 2).map (fun b3 => [17, b2, b3]))

private def cover17 : PLift ((allB17).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv17 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 17 b2 b3 < 2 * PF 17 b2 b3) (hs : PF 17 b2 b3 * 1666665 < 10 ^ 21) : boxOK 17 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 17 3 2 ≤ PF 17 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 3 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 17 1 4 ≤ PF 17 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 1 4 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [17, b2, b3] ∈ allB17 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [17, b2, b3] ∈ liveL14 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [17, b2, b3] hlv

private def liveL15 : List (List ℕ) :=
  [[18, 1, 2], [18, 1, 3], [18, 2, 2]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, fun _ h => nomatch h⟩⟩⟩

private def allB18 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 2 2).map (fun b3 => [18, b2, b3]))

private def cover18 : PLift ((allB18).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv18 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 18 b2 b3 < 2 * PF 18 b2 b3) (hs : PF 18 b2 b3 * 1666665 < 10 ^ 21) : boxOK 18 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 18 3 2 ≤ PF 18 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 3 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 18 1 4 ≤ PF 18 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 1 4 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [18, b2, b3] ∈ allB18 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [18, b2, b3] ∈ liveL15 := by
    rw [← cover18.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [18, b2, b3] hlv

private def liveL16 : List (List ℕ) :=
  [[19, 1, 2], [19, 2, 2]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, fun _ h => nomatch h⟩⟩

private def allB19 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 2 1).map (fun b3 => [19, b2, b3]))

private def cover19 : PLift ((allB19).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv19 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 19 b2 b3 < 2 * PF 19 b2 b3) (hs : PF 19 b2 b3 * 1666665 < 10 ^ 21) : boxOK 19 b2 b3 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 19 3 2 ≤ PF 19 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 3 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 19 1 3 ≤ PF 19 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 1 3 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [19, b2, b3] ∈ allB19 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [19, b2, b3] ∈ liveL16 := by
    rw [← cover19.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [19, b2, b3] hlv

private def liveL17 : List (List ℕ) :=
  [[20, 1, 2]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X262.down, fun _ h => nomatch h⟩

private def allB20 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 2 1).map (fun b3 => [20, b2, b3]))

private def cover20 : PLift ((allB20).filter liveP = liveL17) := ⟨by decide +kernel⟩

private lemma boxv20 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 20 b2 b3 < 2 * PF 20 b2 b3) (hs : PF 20 b2 b3 * 1666665 < 10 ^ 21) : boxOK 20 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 20 2 2 ≤ PF 20 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 2 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 20 1 3 ≤ PF 20 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 1 3 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [20, b2, b3] ∈ allB20 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [20, b2, b3] ∈ liveL17 := by
    rw [← cover20.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 [20, b2, b3] hlv

private def liveL18 : List (List ℕ) :=
  [[21, 1, 2]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X263.down, fun _ h => nomatch h⟩

private def allB21 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 2 1).map (fun b3 => [21, b2, b3]))

private def cover21 : PLift ((allB21).filter liveP = liveL18) := ⟨by decide +kernel⟩

private lemma boxv21 {b2 b3 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hna : SF 21 b2 b3 < 2 * PF 21 b2 b3) (hs : PF 21 b2 b3 * 1666665 < 10 ^ 21) : boxOK 21 b2 b3 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 21 2 2 ≤ PF 21 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 2 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 21 1 3 ≤ PF 21 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 1 3 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [21, b2, b3] ∈ allB21 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_map.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, rfl⟩⟩
  have hlv : [21, b2, b3] ∈ liveL18 := by
    rw [← cover21.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC18 [21, b2, b3] hlv

private lemma box_all {b0 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3) (hs : PF b0 b2 b3 * 1666665 < 10 ^ 21) : boxOK b0 b2 b3 = true := by
  have u0 : b0 ≤ 21 := by
    by_contra hc
    have k1 : PF 22 1 2 ≤ PF b0 b2 b3 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 1 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b2 b3) (2 * PF b0 b2 b3) with hna | hab
  · interval_cases b0
    · exact boxv3 hb2 hb3 hna hs
    · exact boxv4 hb2 hb3 hna hs
    · exact boxv5 hb2 hb3 hna hs
    · exact boxv6 hb2 hb3 hna hs
    · exact boxv7 hb2 hb3 hna hs
    · exact boxv8 hb2 hb3 hna hs
    · exact boxv9 hb2 hb3 hna hs
    · exact boxv10 hb2 hb3 hna hs
    · exact boxv11 hb2 hb3 hna hs
    · exact boxv12 hb2 hb3 hna hs
    · exact boxv13 hb2 hb3 hna hs
    · exact boxv14 hb2 hb3 hna hs
    · exact boxv15 hb2 hb3 hna hs
    · exact boxv16 hb2 hb3 hna hs
    · exact boxv17 hb2 hb3 hna hs
    · exact boxv18 hb2 hb3 hna hs
    · exact boxv19 hb2 hb3 hna hs
    · exact boxv20 hb2 hb3 hna hs
    · exact boxv21 hb2 hb3 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b2 b3 q e : ℕ} (h : qsOK b0 b2 b3 = true) (hq : q.Prime) (hlo : 33 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b2 b3 * q ^ e * RQ q < 10 ^ 21) (hP : 886977 ≤ PF b0 b2 b3) : caseOK b0 b2 b3 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 5791 := by
    by_contra hc
    have k1 : 5792 * RQ 5792 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 886977 * (q * RQ q) ≤ PF b0 b2 b3 * q ^ e * RQ q := by
      calc 886977 * (q * RQ q) = 886977 * q * RQ q := by ring
        _ ≤ PF b0 b2 b3 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 886977 * (5792 * RQ 5792) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 886977 k1
    omega
  have heq : e ≤ 6 := by
    by_contra hc
    have k1 : 33 ^ 7 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 886977 * 33 ^ 7 * RQ 33 ≤ PF b0 b2 b3 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 886977 * 33 ^ 7 * RQ 33 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 33 2880 2 := List.mem_range'.mpr ⟨(q - 33) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b2 b3 q e : ℕ} (h : caseOK b0 b2 b3 q e = true) (hs : PF b0 b2 b3 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b2 b3 q = false) :
    SF b0 b2 b3 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b0 b2 b3 * q ^ e) * tD (q + 2) 2 ∨ (4 * q + 41 ≤ PF b0 b2 b3 ∧ (
    (14 ≤ Nat.gcd (SF b0 b2 b3 * sigmaPE q e) (2 * (PF b0 b2 b3 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b2 b3 * sigmaPE q e) (2 * (PF b0 b2 b3 * q ^ e))) = true) ∨
    gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 b3 * q ^ e)) (SF b0 b2 b3 * sigmaPE q e) (PF b0 b2 b3 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b2 b3 : ℕ} (h : boxOK b0 b2 b3 = true) (hs : PF b0 b2 b3 * 1666665 < 10 ^ 21) :
    2 * PF b0 b2 b3 ≤ SF b0 b2 b3 ∨ (baseOK (PF b0 b2 b3) (SF b0 b2 b3) [(3, b0), (7, 1), (13, b2), (19, b3)] = true ∧ qsOK b0 b2 b3 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b2 b3 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hb3 : 2 ≤ b3)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (l1 : 33 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b2 b3 q1 = false)
    (hlt : PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21) (hw : (PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 35 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 37 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 39 ≤ q4 := by omega
  have hP := P0_le hb0 hb2 hb3
  have hPd := P0_dvd hb0 hb2 hb3
  have hPpos : 0 < PF b0 b2 b3 := by omega
  have s0 : PF b0 b2 b3 * 1666665 < 10 ^ 21 := by
    calc PF b0 b2 b3 * 1666665 = PF b0 b2 b3 * (33 * 35 * 37 * 39) := by norm_num
      _ ≤ PF b0 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 33 ≤ q1 ^ f1 by omega)) (show 35 ≤ q2 ^ f2 by omega)) (show 37 ≤ q3 ^ f3 by omega)) (show 39 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b2 b3 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b2 b3 * q1 ^ f1 * RQ q1 = PF b0 b2 b3 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) := by rfl
      _ ≤ PF b0 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b2 b3 * q1 ^ 4 < 10 ^ 21 := by
    calc PF b0 b2 b3 * q1 ^ 4 = PF b0 b2 b3 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b2 b3 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b2 b3 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF b0 b2 b3 * q1 ^ f1 * q2 ^ 3 = PF b0 b2 b3 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF b0 b2 b3 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 886977 * 33 ≤ PF b0 b2 b3 * q1 ^ f1 := Nat.mul_le_mul hP (show 33 ≤ q1 ^ f1 by omega)
  have M2 : 886977 * 33 * 35 ≤ PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 35 ≤ q2 ^ f2 by omega)
  have M3 : 886977 * 33 * 35 * 37 ≤ PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 37 ≤ q3 ^ f3 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b2 b3 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b2 b3 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have hApos : 0 < PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)
  have hlt2 : PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤ PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b2 b3 ∣ PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  rcases box_dec (box_all hb0 hb2 hb3 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b2 b3) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b2 b3) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b2 b3 * q1 ^ f1).divisors, d = SF b0 b2 b3 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 2 (q1 + 2) (PF b0 b2 b3 * q1 ^ f1) (PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b2 b3 * sigmaPE q1 f1) (2 * (PF b0 b2 b3 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b2 b3 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b2 b3 * sigmaPE q1 f1) (2 * (PF b0 b2 b3 * q1 ^ f1)) ∣ 2 * (PF b0 b2 b3 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 32449) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 987991) sz2 M2 (by norm_num) (by norm_num)) f3
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega) hf4 c2.1 c2.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 32449) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 987991) sz2 M2 (by norm_num) (by norm_num)) f3
    rw [← hσ1] at hbb
    have ht : tailC 2 (q1 + 2) (PF b0 b2 b3 * q1 ^ f1) (PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    have hNle : PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 2 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S224S1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, -, prem5, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩⟩ := hs
  subst hb1
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S224S1.covB b0 b2 b3 q1 = true
  · simp only [Erdos470S224S1.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · exact prem0 [(3, b0), (7, 1), (13, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 4 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · subst hx1
      exact prem1 [(3, b0), (7, 1), (13, b2), (19, b3), (41, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 2 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem2 [(3, b0), (7, 1), (13, b2), (19, b3), (43, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 2 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem3 [(3, b0), (7, 1), (13, b2), (19, b3), (47, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 2 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem5 [(3, b0), (7, 1), (13, b2), (19, b3)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 2 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S224S1.covB b0 b2 b3 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S224S1.PF b0 b2 b3 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S224S1.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S224S1.mainC hb0 hb2 hb3 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
