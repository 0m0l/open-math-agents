import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 4 more primes, the first at least 33. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 19, small sums other than 2, 5, 6, 15, 18 come from divisors of 46683) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). For the first later prime, each case checks directly that the prefix is large enough for the first growth step, or else closes the case by the same abundance cut applied to all primes after the prefix (s210). This link is one exponent case of its parent, fixed by an exponent split (s224). -/
namespace Erdos470S224S0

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
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 46683 % x = 0 ∧ x < 46683 := by decide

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

private lemma small_rep {B b : ℕ} (hP0 : 46683 ∣ B) (hB : 46683 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1919/1000 -/

private lemma grow' {A q : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hP : PP A)
    (hr : 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1919 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1919 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 33 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 46683 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1919 * A) = 1919 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1919 * (A * q ^ e) = (1919 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hP : PP A)
    (hr : 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q) (hs : 4 * q + 41 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1919 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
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

private lemma finish {A r e g : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hP : PP A)
    (hr0 : 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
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
  have hP0N : 46683 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 46683 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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
  decide (1919 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1919 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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
      PP A ∧ 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 46683 ≤ A → 46683 ∣ A → 39 ≤ lo + 2 * k →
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 46683 ≤ A) (hP0 : 46683 ∣ A) (hP : PP A)
    (hr0 : 1919 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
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
  have hP0N : 46683 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 46683 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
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
    tailC k lo A N → N / A ≤ cap → 46683 ≤ A → 46683 ∣ A → 33 ≤ lo → 39 ≤ lo + 2 * k →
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
    have hAq : 46683 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^e * 7^1 * 13^e * 19^1 times 4 further primes, the first at least 33. -/

private def PF (b0 b2 : ℕ) : ℕ := 3 ^ b0 * 7 ^ 1 * 13 ^ b2 * 19 ^ 1

private def SF (b0 b2 : ℕ) : ℕ := sigmaPE 3 b0 * sigmaPE 7 1 * sigmaPE 13 b2 * sigmaPE 19 1

private lemma sigPF (b0 b2 : ℕ) : ∑ d ∈ (PF b0 b2).divisors, d = SF b0 b2 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ 1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) 1,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ 1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) 1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b2 q : ℕ} (hq : q.Prime) (h : 19 < q) : ¬ q ∣ PF b0 b2 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b0 b2 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) : 46683 ≤ PF b0 b2 := by
  unfold PF
  calc (46683 : ℕ) = 3 ^ 3 * 7 ^ 1 * 13 ^ 1 * 19 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ 1 * 13 ^ b2 * 19 ^ 1 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b2 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) : 46683 ∣ PF b0 b2 := by
  unfold PF
  rw [show (46683 : ℕ) = 3 ^ 3 * 7 ^ 1 * 13 ^ 1 * 19 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (pow_dvd_pow 13 hb2)) (dvd_refl _))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (_b0 b2 q : ℕ) : Bool :=
  (decide (4 ≤ b2) && decide (33 ≤ q)) ||
  ((b2 == 2 && q == 41) ||
  ((b2 == 2 && q == 43) ||
  ((b2 == 2 && q == 47) ||
  ((b2 == 2 && decide (73 ≤ q))))))

private def caseOK (b0 b2 q e : ℕ) : Bool :=
  !decide (PF b0 b2 * q ^ e * RQ q < 10 ^ 21) || covB b0 b2 q ||
  decide (SF b0 b2 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b0 b2 * q ^ e) * tD (q + 2) 2) ||
  (decide (4 * q + 41 ≤ PF b0 b2) && (
  (decide (14 ≤ Nat.gcd (SF b0 b2 * sigmaPE q e) (2 * (PF b0 b2 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b2 * sigmaPE q e) (2 * (PF b0 b2 * q ^ e)))) ||
  gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 * q ^ e)) (SF b0 b2 * sigmaPE q e) (PF b0 b2 * q ^ e)))

private def qsR (b0 b2 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 7).all (fun e => caseOK b0 b2 q e))

private def qsOK (b0 b2 : ℕ) : Bool := qsR b0 b2 33 6031

private def boxOK (b0 b2 : ℕ) : Bool :=
  !decide (PF b0 b2 * 1666665 < 10 ^ 21) || decide (2 * PF b0 b2 ≤ SF b0 b2) ||
    (baseOK (PF b0 b2) (SF b0 b2) [(3, b0), (7, 1), (13, b2), (19, 1)] && qsOK b0 b2)

private lemma qs_cut {b0 b2 : ℕ} (c : ℕ) (h1 : qsR b0 b2 33 c = true)
    (hout : 10 ^ 21 ≤ PF b0 b2 * (33 + 2 * c) * RQ (33 + 2 * c)) : qsOK b0 b2 = true := by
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
    have k1 : PF b0 b2 * (33 + 2 * c) * RQ (33 + 2 * c) ≤ PF b0 b2 * (33 + 2 * i) ^ e * RQ (33 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b0 b2 * (33 + 2 * i) ^ e * RQ (33 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private def baseB (b0 b2 : ℕ) : Bool := baseOK (PF b0 b2) (SF b0 b2) [(3, b0), (7, 1), (13, b2), (19, 1)]

private lemma box_of {b0 b2 : ℕ} (hb : baseB b0 b2 = true) (hq : qsOK b0 b2 = true) : boxOK b0 b2 = true := by
  simp only [baseB] at hb
  simp only [boxOK, hb, hq, Bool.and_self, Bool.or_true]

private lemma qs_split {b0 b2 : ℕ} (lo a c : ℕ) (h1 : qsR b0 b2 lo a = true) (h2 : qsR b0 b2 (lo + 2 * a) c = true) : qsR b0 b2 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b0 b2 q e : ℕ} (hk : 4 * q + 41 ≤ PF b0 b2) (h : gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 * q ^ e)) (SF b0 b2 * sigmaPE q e) (PF b0 b2 * q ^ e) = true) : caseOK b0 b2 q e = true := by
  unfold caseOK
  simp only [h, decide_eq_true hk, Bool.or_true, Bool.and_true]

private def XB1 : PLift (baseB 3 1 = true) := ⟨by decide +kernel⟩
private def QS2 : PLift (qsR 3 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS3 : PLift (qsR 3 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS4 : PLift (qsR 3 1 1033 250 = true) := ⟨by decide +kernel⟩
private def QS5 : PLift (qsR 3 1 1533 250 = true) := ⟨by decide +kernel⟩
private def QS6 : PLift (qsR 3 1 2033 250 = true) := ⟨by decide +kernel⟩
private def QS7 : PLift (qsR 3 1 2533 250 = true) := ⟨by decide +kernel⟩
private def QS8 : PLift (qsR 3 1 3033 250 = true) := ⟨by decide +kernel⟩
private def QS9 : PLift (qsR 3 1 3533 250 = true) := ⟨by decide +kernel⟩
private def QS10 : PLift (qsR 3 1 4033 250 = true) := ⟨by decide +kernel⟩
private def QS11 : PLift (qsR 3 1 4533 250 = true) := ⟨by decide +kernel⟩
private def QS12 : PLift (qsR 3 1 5033 250 = true) := ⟨by decide +kernel⟩
private def QS13 : PLift (qsR 3 1 5533 250 = true) := ⟨by decide +kernel⟩
private def QS14 : PLift (qsR 3 1 6033 250 = true) := ⟨by decide +kernel⟩
private def QS15 : PLift (qsR 3 1 6533 250 = true) := ⟨by decide +kernel⟩
private def QS16 : PLift (qsR 3 1 7033 250 = true) := ⟨by decide +kernel⟩
private def QS17 : PLift (qsR 3 1 7533 250 = true) := ⟨by decide +kernel⟩
private def QS18 : PLift (qsR 3 1 8033 250 = true) := ⟨by decide +kernel⟩
private def QS19 : PLift (qsR 3 1 8533 250 = true) := ⟨by decide +kernel⟩
private def QS20 : PLift (qsR 3 1 9033 250 = true) := ⟨by decide +kernel⟩
private def QS21 : PLift (qsR 3 1 9533 250 = true) := ⟨by decide +kernel⟩
private def QS22 : PLift (qsR 3 1 10033 250 = true) := ⟨by decide +kernel⟩
private def QS23 : PLift (qsR 3 1 10533 250 = true) := ⟨by decide +kernel⟩
private def QS24 : PLift (qsR 3 1 11033 250 = true) := ⟨by decide +kernel⟩
private def QS25 : PLift (qsR 3 1 11533 250 = true) := ⟨by decide +kernel⟩
private def QS26 : PLift (qsR 3 1 12033 31 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 3 1 = true) := ⟨box_of XB1.down (qs_split 33 250 5781 QS2.down (qs_split 533 250 5531 QS3.down (qs_split 1033 250 5281 QS4.down (qs_split 1533 250 5031 QS5.down (qs_split 2033 250 4781 QS6.down (qs_split 2533 250 4531 QS7.down (qs_split 3033 250 4281 QS8.down (qs_split 3533 250 4031 QS9.down (qs_split 4033 250 3781 QS10.down (qs_split 4533 250 3531 QS11.down (qs_split 5033 250 3281 QS12.down (qs_split 5533 250 3031 QS13.down (qs_split 6033 250 2781 QS14.down (qs_split 6533 250 2531 QS15.down (qs_split 7033 250 2281 QS16.down (qs_split 7533 250 2031 QS17.down (qs_split 8033 250 1781 QS18.down (qs_split 8533 250 1531 QS19.down (qs_split 9033 250 1281 QS20.down (qs_split 9533 250 1031 QS21.down (qs_split 10033 250 781 QS22.down (qs_split 10533 250 531 QS23.down (qs_split 11033 250 281 QS24.down (qs_split 11533 250 31 QS25.down QS26.down))))))))))))))))))))))))⟩

private def XB27 : PLift (baseB 3 2 = true) := ⟨by decide +kernel⟩
private def QS28 : PLift (qsR 3 2 33 2 = true) := ⟨by decide +kernel⟩
private def C29 : PLift (caseOK 3 2 37 1 = true) := ⟨by decide +kernel⟩
private def C30 : PLift (caseOK 3 2 37 2 = true) := ⟨by decide +kernel⟩
private def C31 : PLift (caseOK 3 2 37 3 = true) := ⟨by decide +kernel⟩
private def H32 : PLift ((gtest 288766724505600 144448397096913 || gBB 1 129 6922887 288766724505600 144448397096913) = true) := ⟨by decide +kernel⟩
private def H33 : PLift ((gtest 36675630002246400 18344946431307951 || gBB 1 129 54510 36675630002246400 18344946431307951) = true) := ⟨by decide +kernel⟩
private def E34 : PLift (eloop (gBB 1) 2 127 879206710 2255990035200 1137388953519 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def H35 : PLift ((gtest 297790684646400 148997952910989 || gBB 1 133 6711501 297790684646400 148997952910989) = true) := ⟨by decide +kernel⟩
private def H36 : PLift ((gtest 39012835678713600 19518731831339559 || gBB 1 133 51232 39012835678713600 19518731831339559) = true) := ⟨by decide +kernel⟩
private def E37 : PLift (eloop (gBB 1) 2 131 879206710 2255990035200 1137388953519 98 2248091 2265384 = true) := ⟨by decide +kernel⟩
private def T38 : PLift (qloop (gBB 1) 2 99839 361 879206710 2255990035200 1137388953519 = true) := ⟨by decide +kernel⟩
private def S39 : PLift (segQ (gBB 1) 2 879206710 2255990035200 1137388953519 42 277 = true) := ⟨by decide +kernel⟩
private def S40 : PLift (segQ (gBB 1) 2 879206710 2255990035200 1137388953519 40 197 = true) := ⟨by decide +kernel⟩
private def S41 : PLift (segQ (gBB 1) 2 879206710 2255990035200 1137388953519 17 163 = true) := ⟨by decide +kernel⟩
private def S42 : PLift (segQ (gBB 1) 2 879206710 2255990035200 1137388953519 7 149 = true) := ⟨by decide +kernel⟩
private def S43 : PLift (segQ (gBB 1) 2 879206710 2255990035200 1137388953519 8 133 = true) := ⟨by decide +kernel⟩
private def S44 : PLift (segQ (gBB 1) 2 879206710 2255990035200 1137388953519 1 129 = true) := ⟨by decide +kernel⟩
private def S45 : PLift (segQ (gBB 1) 2 879206710 2255990035200 1137388953519 44 39 = true) := ⟨by decide +kernel⟩
private lemma O46 : gBB 2 39 879206710 2255990035200 1137388953519 = true :=
  gBB_succ (k := 1) (qsg 44 99956 39 S45.down (qsg 1 99955 127 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 879206710) (num := 2255990035200) (den := 1137388953519) (q := 127) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 879206710) (num := 2255990035200) (den := 1137388953519) (n := 99) (pw := 127) (s := 128) H32.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 879206710) (num := 2255990035200) (den := 1137388953519) (n := 98) (pw := 16129) (s := 16257) H33.down E34.down))) (qsg 1 99954 129 S44.down (qsg 1 99953 131 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 879206710) (num := 2255990035200) (den := 1137388953519) (q := 131) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 879206710) (num := 2255990035200) (den := 1137388953519) (n := 99) (pw := 131) (s := 132) H35.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 879206710) (num := 2255990035200) (den := 1137388953519) (n := 98) (pw := 17161) (s := 17293) H36.down E37.down))) (qsg 8 99945 133 S43.down (qsg 7 99938 149 S42.down (qsg 17 99921 163 S41.down (qsg 40 99881 197 S40.down (qsg 42 99839 277 S39.down T38.down)))))))))

private def C47 : PLift (caseOK 3 2 37 5 = true) := ⟨by decide +kernel⟩
private def C48 : PLift (caseOK 3 2 37 6 = true) := ⟨by decide +kernel⟩
private def C49 : PLift (caseOK 3 2 37 7 = true) := ⟨by decide +kernel⟩
private lemma QH50 : qsR 3 2 37 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 37 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C29.down
    · exact C30.down
    · exact C31.down
    · exact (caseOK_of (q := 37) (e := 4) (by norm_num [PF]) O46)
    · exact C47.down
    · exact C48.down
    · exact C49.down
  show (smallDiv 37 || (List.range' 1 7).all (fun e => caseOK 3 2 37 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS51 : PLift (qsR 3 2 39 7 = true) := ⟨by decide +kernel⟩
private def C52 : PLift (caseOK 3 2 53 1 = true) := ⟨by decide +kernel⟩
private def C53 : PLift (caseOK 3 2 53 2 = true) := ⟨by decide +kernel⟩
private def C54 : PLift (caseOK 3 2 53 3 = true) := ⟨by decide +kernel⟩
private def T55 : PLift (qloop (gBB 1) 2 99938 179 208830732 9419049235200 4788567218799 = true) := ⟨by decide +kernel⟩
private def S56 : PLift (segQ (gBB 1) 2 208830732 9419049235200 4788567218799 50 79 = true) := ⟨by decide +kernel⟩
private def S57 : PLift (segQ (gBB 1) 2 208830732 9419049235200 4788567218799 12 55 = true) := ⟨by decide +kernel⟩
private lemma O58 : gBB 2 55 208830732 9419049235200 4788567218799 = true :=
  gBB_succ (k := 1) (qsg 12 99988 55 S57.down (qsg 50 99938 79 S56.down T55.down))

private def C59 : PLift (caseOK 3 2 53 5 = true) := ⟨by decide +kernel⟩
private def C60 : PLift (caseOK 3 2 53 6 = true) := ⟨by decide +kernel⟩
private def C61 : PLift (caseOK 3 2 53 7 = true) := ⟨by decide +kernel⟩
private lemma QH62 : qsR 3 2 53 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 53 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C52.down
    · exact C53.down
    · exact C54.down
    · exact (caseOK_of (q := 53) (e := 4) (by norm_num [PF]) O58)
    · exact C59.down
    · exact C60.down
    · exact C61.down
  show (smallDiv 53 || (List.range' 1 7).all (fun e => caseOK 3 2 53 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS63 : PLift (qsR 3 2 55 2 = true) := ⟨by decide +kernel⟩
private def T64 : PLift (qloop (gBB 1) 2 99951 159 27928388595375 70272000 35805861 = true) := ⟨by decide +kernel⟩
private def S65 : PLift (segQ (gBB 1) 2 27928388595375 70272000 35805861 26 107 = true) := ⟨by decide +kernel⟩
private def S66 : PLift (segQ (gBB 1) 2 27928388595375 70272000 35805861 14 79 = true) := ⟨by decide +kernel⟩
private def S67 : PLift (segQ (gBB 1) 2 27928388595375 70272000 35805861 4 71 = true) := ⟨by decide +kernel⟩
private def S68 : PLift (segQ (gBB 1) 2 27928388595375 70272000 35805861 5 61 = true) := ⟨by decide +kernel⟩
private lemma O69 : gBB 2 61 27928388595375 70272000 35805861 = true :=
  gBB_succ (k := 1) (qsg 5 99995 61 S68.down (qsg 4 99991 71 S67.down (qsg 14 99977 79 S66.down (qsg 26 99951 107 S65.down T64.down))))

private def T70 : PLift (qloop (gBB 1) 2 99950 161 473362518565 4147219200 2112545799 = true) := ⟨by decide +kernel⟩
private def S71 : PLift (segQ (gBB 1) 2 473362518565 4147219200 2112545799 30 101 = true) := ⟨by decide +kernel⟩
private def S72 : PLift (segQ (gBB 1) 2 473362518565 4147219200 2112545799 14 73 = true) := ⟨by decide +kernel⟩
private def S73 : PLift (segQ (gBB 1) 2 473362518565 4147219200 2112545799 6 61 = true) := ⟨by decide +kernel⟩
private lemma O74 : gBB 2 61 473362518565 4147219200 2112545799 = true :=
  gBB_succ (k := 1) (qsg 6 99994 61 S73.down (qsg 14 99980 73 S72.down (qsg 30 99950 101 S71.down T70.down)))

private def T75 : PLift (qloop (gBB 1) 2 99950 161 8023093535 244687104000 124640202141 = true) := ⟨by decide +kernel⟩
private def S76 : PLift (segQ (gBB 1) 2 8023093535 244687104000 124640202141 26 109 = true) := ⟨by decide +kernel⟩
private def S77 : PLift (segQ (gBB 1) 2 8023093535 244687104000 124640202141 24 61 = true) := ⟨by decide +kernel⟩
private lemma O78 : gBB 2 61 8023093535 244687104000 124640202141 = true :=
  gBB_succ (k := 1) (qsg 24 99976 61 S77.down (qsg 26 99950 109 S76.down T75.down))

private def C79 : PLift (caseOK 3 2 59 4 = true) := ⟨by decide +kernel⟩
private def C80 : PLift (caseOK 3 2 59 5 = true) := ⟨by decide +kernel⟩
private def C81 : PLift (caseOK 3 2 59 6 = true) := ⟨by decide +kernel⟩
private def C82 : PLift (caseOK 3 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH83 : qsR 3 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O69)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O74)
    · exact (caseOK_of (q := 59) (e := 3) (by norm_num [PF]) O78)
    · exact C79.down
    · exact C80.down
    · exact C81.down
    · exact C82.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 3 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS84 : PLift (qsR 3 2 61 3 = true) := ⟨by decide +kernel⟩
private def T85 : PLift (qloop (gBB 1) 2 99963 143 24593655628763 79641600 40660893 = true) := ⟨by decide +kernel⟩
private def S86 : PLift (segQ (gBB 1) 2 24593655628763 79641600 40660893 30 83 = true) := ⟨by decide +kernel⟩
private def S87 : PLift (segQ (gBB 1) 2 24593655628763 79641600 40660893 7 69 = true) := ⟨by decide +kernel⟩
private lemma O88 : gBB 2 69 24593655628763 79641600 40660893 = true :=
  gBB_succ (k := 1) (qsg 7 99993 69 S87.down (qsg 30 99963 83 S86.down T85.down))

private def C89 : PLift (caseOK 3 2 67 2 = true) := ⟨by decide +kernel⟩
private def C90 : PLift (caseOK 3 2 67 3 = true) := ⟨by decide +kernel⟩
private def C91 : PLift (caseOK 3 2 67 4 = true) := ⟨by decide +kernel⟩
private def C92 : PLift (caseOK 3 2 67 5 = true) := ⟨by decide +kernel⟩
private def C93 : PLift (caseOK 3 2 67 6 = true) := ⟨by decide +kernel⟩
private def C94 : PLift (caseOK 3 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH95 : qsR 3 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O88)
    · exact C89.down
    · exact C90.down
    · exact C91.down
    · exact C92.down
    · exact C93.down
    · exact C94.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 3 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS96 : PLift (qsR 3 2 69 1 = true) := ⟨by decide +kernel⟩
private def C97 : PLift (caseOK 3 2 71 1 = true) := ⟨by decide +kernel⟩
private def C98 : PLift (caseOK 3 2 71 2 = true) := ⟨by decide +kernel⟩
private def C99 : PLift (caseOK 3 2 71 3 = true) := ⟨by decide +kernel⟩
private def C100 : PLift (caseOK 3 2 71 4 = true) := ⟨by decide +kernel⟩
private def C101 : PLift (caseOK 3 2 71 5 = true) := ⟨by decide +kernel⟩
private def C102 : PLift (caseOK 3 2 71 6 = true) := ⟨by decide +kernel⟩
private def C103 : PLift (caseOK 3 2 71 7 = true) := ⟨by decide +kernel⟩
private lemma QH104 : qsR 3 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 3 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C97.down
    · exact C98.down
    · exact C99.down
    · exact C100.down
    · exact C101.down
    · exact C102.down
    · exact C103.down
  show (smallDiv 71 || (List.range' 1 7).all (fun e => caseOK 3 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS105 : PLift (qsR 3 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS106 : PLift (qsR 3 2 573 250 = true) := ⟨by decide +kernel⟩
private def QS107 : PLift (qsR 3 2 1073 250 = true) := ⟨by decide +kernel⟩
private def QS108 : PLift (qsR 3 2 1573 250 = true) := ⟨by decide +kernel⟩
private def QS109 : PLift (qsR 3 2 2073 250 = true) := ⟨by decide +kernel⟩
private def QS110 : PLift (qsR 3 2 2573 250 = true) := ⟨by decide +kernel⟩
private def QS111 : PLift (qsR 3 2 3073 250 = true) := ⟨by decide +kernel⟩
private def QS112 : PLift (qsR 3 2 3573 250 = true) := ⟨by decide +kernel⟩
private def QS113 : PLift (qsR 3 2 4073 250 = true) := ⟨by decide +kernel⟩
private def QS114 : PLift (qsR 3 2 4573 250 = true) := ⟨by decide +kernel⟩
private def QS115 : PLift (qsR 3 2 5073 250 = true) := ⟨by decide +kernel⟩
private def QS116 : PLift (qsR 3 2 5573 250 = true) := ⟨by decide +kernel⟩
private def QS117 : PLift (qsR 3 2 6073 148 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 3 2 = true) := ⟨box_of XB27.down (qs_cut 3168 (qs_split 33 2 3166 QS28.down (qs_split 37 1 3165 QH50 (qs_split 39 7 3158 QS51.down (qs_split 53 1 3157 QH62 (qs_split 55 2 3155 QS63.down (qs_split 59 1 3154 QH83 (qs_split 61 3 3151 QS84.down (qs_split 67 1 3150 QH95 (qs_split 69 1 3149 QS96.down (qs_split 71 1 3148 QH104 (qs_split 73 250 2898 QS105.down (qs_split 573 250 2648 QS106.down (qs_split 1073 250 2398 QS107.down (qs_split 1573 250 2148 QS108.down (qs_split 2073 250 1898 QS109.down (qs_split 2573 250 1648 QS110.down (qs_split 3073 250 1398 QS111.down (qs_split 3573 250 1148 QS112.down (qs_split 4073 250 898 QS113.down (qs_split 4573 250 648 QS114.down (qs_split 5073 250 398 QS115.down (qs_split 5573 250 148 QS116.down QS117.down)))))))))))))))))))))) (by decide +kernel))⟩

private def XB118 : PLift (baseB 3 3 = true) := ⟨by decide +kernel⟩
private def QS119 : PLift (qsR 3 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS120 : PLift (qsR 3 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS121 : PLift (qsR 3 3 1033 250 = true) := ⟨by decide +kernel⟩
private def QS122 : PLift (qsR 3 3 1533 250 = true) := ⟨by decide +kernel⟩
private def QS123 : PLift (qsR 3 3 2033 250 = true) := ⟨by decide +kernel⟩
private def QS124 : PLift (qsR 3 3 2533 250 = true) := ⟨by decide +kernel⟩
private def QS125 : PLift (qsR 3 3 3033 160 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 3 3 = true) := ⟨box_of XB118.down (qs_cut 1660 (qs_split 33 250 1410 QS119.down (qs_split 533 250 1160 QS120.down (qs_split 1033 250 910 QS121.down (qs_split 1533 250 660 QS122.down (qs_split 2033 250 410 QS123.down (qs_split 2533 250 160 QS124.down QS125.down)))))) (by decide +kernel))⟩

private def XB126 : PLift (baseB 3 4 = true) := ⟨by decide +kernel⟩
private def QS127 : PLift (qsR 3 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS128 : PLift (qsR 3 4 533 250 = true) := ⟨by decide +kernel⟩
private def QS129 : PLift (qsR 3 4 1033 250 = true) := ⟨by decide +kernel⟩
private def QS130 : PLift (qsR 3 4 1533 116 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 3 4 = true) := ⟨box_of XB126.down (qs_cut 866 (qs_split 33 250 616 QS127.down (qs_split 533 250 366 QS128.down (qs_split 1033 250 116 QS129.down QS130.down))) (by decide +kernel))⟩

private def XB131 : PLift (baseB 3 5 = true) := ⟨by decide +kernel⟩
private def QS132 : PLift (qsR 3 5 33 250 = true) := ⟨by decide +kernel⟩
private def QS133 : PLift (qsR 3 5 533 198 = true) := ⟨by decide +kernel⟩
private def X4 : PLift (boxOK 3 5 = true) := ⟨box_of XB131.down (qs_cut 448 (qs_split 33 250 198 QS132.down QS133.down) (by decide +kernel))⟩

private def X5 : PLift (boxOK 3 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 228 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 3 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 112 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 3 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 3 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 3 10 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB134 : PLift (baseB 4 1 = true) := ⟨by decide +kernel⟩
private def QS135 : PLift (qsR 4 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS136 : PLift (qsR 4 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS137 : PLift (qsR 4 1 1033 250 = true) := ⟨by decide +kernel⟩
private def QS138 : PLift (qsR 4 1 1533 250 = true) := ⟨by decide +kernel⟩
private def QS139 : PLift (qsR 4 1 2033 250 = true) := ⟨by decide +kernel⟩
private def QS140 : PLift (qsR 4 1 2533 250 = true) := ⟨by decide +kernel⟩
private def QS141 : PLift (qsR 4 1 3033 250 = true) := ⟨by decide +kernel⟩
private def QS142 : PLift (qsR 4 1 3533 250 = true) := ⟨by decide +kernel⟩
private def QS143 : PLift (qsR 4 1 4033 250 = true) := ⟨by decide +kernel⟩
private def QS144 : PLift (qsR 4 1 4533 250 = true) := ⟨by decide +kernel⟩
private def QS145 : PLift (qsR 4 1 5033 250 = true) := ⟨by decide +kernel⟩
private def QS146 : PLift (qsR 4 1 5533 250 = true) := ⟨by decide +kernel⟩
private def QS147 : PLift (qsR 4 1 6033 250 = true) := ⟨by decide +kernel⟩
private def QS148 : PLift (qsR 4 1 6533 250 = true) := ⟨by decide +kernel⟩
private def QS149 : PLift (qsR 4 1 7033 250 = true) := ⟨by decide +kernel⟩
private def QS150 : PLift (qsR 4 1 7533 250 = true) := ⟨by decide +kernel⟩
private def QS151 : PLift (qsR 4 1 8033 250 = true) := ⟨by decide +kernel⟩
private def QS152 : PLift (qsR 4 1 8533 250 = true) := ⟨by decide +kernel⟩
private def QS153 : PLift (qsR 4 1 9033 79 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 4 1 = true) := ⟨box_of XB134.down (qs_cut 4579 (qs_split 33 250 4329 QS135.down (qs_split 533 250 4079 QS136.down (qs_split 1033 250 3829 QS137.down (qs_split 1533 250 3579 QS138.down (qs_split 2033 250 3329 QS139.down (qs_split 2533 250 3079 QS140.down (qs_split 3033 250 2829 QS141.down (qs_split 3533 250 2579 QS142.down (qs_split 4033 250 2329 QS143.down (qs_split 4533 250 2079 QS144.down (qs_split 5033 250 1829 QS145.down (qs_split 5533 250 1579 QS146.down (qs_split 6033 250 1329 QS147.down (qs_split 6533 250 1079 QS148.down (qs_split 7033 250 829 QS149.down (qs_split 7533 250 579 QS150.down (qs_split 8033 250 329 QS151.down (qs_split 8533 250 79 QS152.down QS153.down)))))))))))))))))) (by decide +kernel))⟩

private def XB154 : PLift (baseB 4 2 = true) := ⟨by decide +kernel⟩
private def QS155 : PLift (qsR 4 2 33 10 = true) := ⟨by decide +kernel⟩
private def C156 : PLift (caseOK 4 2 53 1 = true) := ⟨by decide +kernel⟩
private def C157 : PLift (caseOK 4 2 53 2 = true) := ⟨by decide +kernel⟩
private def C158 : PLift (caseOK 4 2 53 3 = true) := ⟨by decide +kernel⟩
private def T159 : PLift (qloop (gBB 1) 2 99848 359 69610244 28492623936480 14365701656397 = true) := ⟨by decide +kernel⟩
private def S160 : PLift (segQ (gBB 1) 2 69610244 28492623936480 14365701656397 65 229 = true) := ⟨by decide +kernel⟩
private def S161 : PLift (segQ (gBB 1) 2 69610244 28492623936480 14365701656397 33 163 = true) := ⟨by decide +kernel⟩
private def S162 : PLift (segQ (gBB 1) 2 69610244 28492623936480 14365701656397 54 55 = true) := ⟨by decide +kernel⟩
private lemma O163 : gBB 2 55 69610244 28492623936480 14365701656397 = true :=
  gBB_succ (k := 1) (qsg 54 99946 55 S162.down (qsg 33 99913 163 S161.down (qsg 65 99848 229 S160.down T159.down)))

private def C164 : PLift (caseOK 4 2 53 5 = true) := ⟨by decide +kernel⟩
private def C165 : PLift (caseOK 4 2 53 6 = true) := ⟨by decide +kernel⟩
private def C166 : PLift (caseOK 4 2 53 7 = true) := ⟨by decide +kernel⟩
private lemma QH167 : qsR 4 2 53 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 2 53 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C156.down
    · exact C157.down
    · exact C158.down
    · exact (caseOK_of (q := 53) (e := 4) (by norm_num [PF]) O163)
    · exact C164.down
    · exact C165.down
    · exact C166.down
  show (smallDiv 53 || (List.range' 1 7).all (fun e => caseOK 4 2 53 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS168 : PLift (qsR 4 2 55 2 = true) := ⟨by decide +kernel⟩
private def H169 : PLift ((gtest 21682425600 10849175883 || gBB 1 103 92172899654 21682425600 10849175883) = true) := ⟨by decide +kernel⟩
private def T170 : PLift (qloop (gBB 0) 1 98482 3139 912602966 2190137558400 1095766764183 = true) := ⟨by decide +kernel⟩
private def S171 : PLift (segQ (gBB 0) 1 912602966 2190137558400 1095766764183 73 2993 = true) := ⟨by decide +kernel⟩
private def S172 : PLift (segQ (gBB 0) 1 912602966 2190137558400 1095766764183 1445 103 = true) := ⟨by decide +kernel⟩
private lemma O173 : gBB 1 103 912602966 2190137558400 1095766764183 = true :=
  gBB_succ (k := 0) (qsg 1445 98555 103 S172.down (qsg 73 98482 2993 S171.down T170.down))

private def H174 : PLift ((gtest 221204105971200 110672443182483 || gBB 1 103 9035672 221204105971200 110672443182483) = true) := ⟨by decide +kernel⟩
private def H175 : PLift ((gtest 22341614915664000 11177916761430783 || gBB 1 103 89462 22341614915664000 11177916761430783) = true) := ⟨by decide +kernel⟩
private def E176 : PLift (eloop (gBB 1) 2 101 9309462865125 212572800 107417583 96 10510100501 10615201506 = true) := ⟨by decide +kernel⟩
private def T177 : PLift (qloop (gBB 1) 2 99889 283 9309462865125 212572800 107417583 = true) := ⟨by decide +kernel⟩
private def S178 : PLift (segQ (gBB 1) 2 9309462865125 212572800 107417583 45 193 = true) := ⟨by decide +kernel⟩
private def S179 : PLift (segQ (gBB 1) 2 9309462865125 212572800 107417583 18 157 = true) := ⟨by decide +kernel⟩
private def S180 : PLift (segQ (gBB 1) 2 9309462865125 212572800 107417583 15 127 = true) := ⟨by decide +kernel⟩
private def S181 : PLift (segQ (gBB 1) 2 9309462865125 212572800 107417583 12 103 = true) := ⟨by decide +kernel⟩
private def S182 : PLift (segQ (gBB 1) 2 9309462865125 212572800 107417583 20 61 = true) := ⟨by decide +kernel⟩
private lemma O183 : gBB 2 61 9309462865125 212572800 107417583 = true :=
  gBB_succ (k := 1) (qsg 20 99980 61 S182.down (qsg 1 99979 101 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 9309462865125) (num := 212572800) (den := 107417583) (q := 101) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 9309462865125) (num := 212572800) (den := 107417583) (n := 99) (pw := 101) (s := 102) H169.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 9309462865125) (num := 212572800) (den := 107417583) (n := 98) (pw := 10201) (s := 10303) (rec_ok (a := gtest 2190137558400 1095766764183) O173) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 9309462865125) (num := 212572800) (den := 107417583) (n := 97) (pw := 1030301) (s := 1040604) H174.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 9309462865125) (num := 212572800) (den := 107417583) (n := 96) (pw := 104060401) (s := 105101005) H175.down E176.down))))) (qsg 12 99967 103 S181.down (qsg 15 99952 127 S180.down (qsg 18 99934 157 S179.down (qsg 45 99889 193 S178.down T177.down))))))

private def T184 : PLift (qloop (gBB 0) 1 97838 4427 1562252536 1279624484160 640101377097 = true) := ⟨by decide +kernel⟩
private def S185 : PLift (segQ (gBB 0) 1 1562252536 1279624484160 640101377097 744 2939 = true) := ⟨by decide +kernel⟩
private def S186 : PLift (segQ (gBB 0) 1 1562252536 1279624484160 640101377097 1418 103 = true) := ⟨by decide +kernel⟩
private lemma O187 : gBB 1 103 1562252536 1279624484160 640101377097 = true :=
  gBB_succ (k := 0) (qsg 1418 98582 103 S186.down (qsg 744 97838 2939 S185.down T184.down))

private def T188 : PLift (qloop (gBB 0) 1 98085 3933 15467846 129254618238240 64650239086797 = true) := ⟨by decide +kernel⟩
private def S189 : PLift (segQ (gBB 0) 1 15467846 129254618238240 64650239086797 370 3193 = true) := ⟨by decide +kernel⟩
private def S190 : PLift (segQ (gBB 0) 1 15467846 129254618238240 64650239086797 1545 103 = true) := ⟨by decide +kernel⟩
private lemma O191 : gBB 1 103 15467846 129254618238240 64650239086797 = true :=
  gBB_succ (k := 0) (qsg 1545 98455 103 S190.down (qsg 370 98085 3193 S189.down T188.down))

private def H192 : PLift ((gtest 13054728987400320 6529674147766497 || gBB 1 103 153146 13054728987400320 6529674147766497) = true) := ⟨by decide +kernel⟩
private def E193 : PLift (eloop (gBB 1) 2 101 157787506188 12545338080 6337637397 97 104060401 105101005 = true) := ⟨by decide +kernel⟩
private def H194 : PLift ((gtest 1304715160320 652776651891 || gBB 1 105 1531917535 1304715160320 652776651891) = true) := ⟨by decide +kernel⟩
private def T195 : PLift (qloop (gBB 0) 1 98230 3645 14872985 134398206851040 67235995144773 = true) := ⟨by decide +kernel⟩
private def S196 : PLift (segQ (gBB 0) 1 14872985 134398206851040 67235995144773 223 3199 = true) := ⟨by decide +kernel⟩
private def S197 : PLift (segQ (gBB 0) 1 14872985 134398206851040 67235995144773 1547 105 = true) := ⟨by decide +kernel⟩
private lemma O198 : gBB 1 105 14872985 134398206851040 67235995144773 = true :=
  gBB_succ (k := 0) (qsg 1547 98453 105 S197.down (qsg 223 98230 3199 S196.down T195.down))

private def H199 : PLift ((gtest 13843027850995200 6925307499911619 || gBB 1 105 144397 13843027850995200 6925307499911619) = true) := ⟨by decide +kernel⟩
private def E200 : PLift (eloop (gBB 1) 2 103 157787506188 12545338080 6337637397 97 112550881 113654321 = true) := ⟨by decide +kernel⟩
private def T201 : PLift (qloop (gBB 1) 2 99885 291 157787506188 12545338080 6337637397 = true) := ⟨by decide +kernel⟩
private def S202 : PLift (segQ (gBB 1) 2 157787506188 12545338080 6337637397 31 229 = true) := ⟨by decide +kernel⟩
private def S203 : PLift (segQ (gBB 1) 2 157787506188 12545338080 6337637397 28 173 = true) := ⟨by decide +kernel⟩
private def S204 : PLift (segQ (gBB 1) 2 157787506188 12545338080 6337637397 12 149 = true) := ⟨by decide +kernel⟩
private def S205 : PLift (segQ (gBB 1) 2 157787506188 12545338080 6337637397 9 131 = true) := ⟨by decide +kernel⟩
private def S206 : PLift (segQ (gBB 1) 2 157787506188 12545338080 6337637397 2 127 = true) := ⟨by decide +kernel⟩
private def S207 : PLift (segQ (gBB 1) 2 157787506188 12545338080 6337637397 11 105 = true) := ⟨by decide +kernel⟩
private def S208 : PLift (segQ (gBB 1) 2 157787506188 12545338080 6337637397 20 61 = true) := ⟨by decide +kernel⟩
private lemma O209 : gBB 2 61 157787506188 12545338080 6337637397 = true :=
  gBB_succ (k := 1) (qsg 20 99980 61 S208.down (qsg 1 99979 101 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 157787506188) (num := 12545338080) (den := 6337637397) (q := 101) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 157787506188) (num := 12545338080) (den := 6337637397) (n := 99) (pw := 101) (s := 102) (rec_ok (a := gtest 1279624484160 640101377097) O187) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 157787506188) (num := 12545338080) (den := 6337637397) (n := 98) (pw := 10201) (s := 10303) (rec_ok (a := gtest 129254618238240 64650239086797) O191) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 157787506188) (num := 12545338080) (den := 6337637397) (n := 97) (pw := 1030301) (s := 1040604) H192.down E193.down)))) (qsg 1 99978 103 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 157787506188) (num := 12545338080) (den := 6337637397) (q := 103) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 103) (cap := 157787506188) (num := 12545338080) (den := 6337637397) (n := 99) (pw := 103) (s := 104) H194.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 103) (cap := 157787506188) (num := 12545338080) (den := 6337637397) (n := 98) (pw := 10609) (s := 10713) (rec_ok (a := gtest 134398206851040 67235995144773) O198) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 103) (cap := 157787506188) (num := 12545338080) (den := 6337637397) (n := 97) (pw := 1092727) (s := 1103440) H199.down E200.down)))) (qsg 11 99967 105 S207.down (qsg 2 99965 127 S206.down (qsg 9 99956 131 S205.down (qsg 12 99944 149 S204.down (qsg 28 99916 173 S203.down (qsg 31 99885 229 S202.down T201.down)))))))))

private def T210 : PLift (qloop (gBB 1) 2 99885 291 2674364511 740178489600 373920606423 = true) := ⟨by decide +kernel⟩
private def S211 : PLift (segQ (gBB 1) 2 2674364511 740178489600 373920606423 46 199 = true) := ⟨by decide +kernel⟩
private def S212 : PLift (segQ (gBB 1) 2 2674364511 740178489600 373920606423 36 127 = true) := ⟨by decide +kernel⟩
private def S213 : PLift (segQ (gBB 1) 2 2674364511 740178489600 373920606423 33 61 = true) := ⟨by decide +kernel⟩
private lemma O214 : gBB 2 61 2674364511 740178489600 373920606423 = true :=
  gBB_succ (k := 1) (qsg 33 99967 61 S213.down (qsg 36 99931 127 S212.down (qsg 46 99885 199 S211.down T210.down)))

private def T215 : PLift (qloop (gBB 1) 2 99885 291 45328212 43670534429280 22061315778957 = true) := ⟨by decide +kernel⟩
private def S216 : PLift (segQ (gBB 1) 2 45328212 43670534429280 22061315778957 46 199 = true) := ⟨by decide +kernel⟩
private def S217 : PLift (segQ (gBB 1) 2 45328212 43670534429280 22061315778957 31 137 = true) := ⟨by decide +kernel⟩
private def S218 : PLift (segQ (gBB 1) 2 45328212 43670534429280 22061315778957 38 61 = true) := ⟨by decide +kernel⟩
private lemma O219 : gBB 2 61 45328212 43670534429280 22061315778957 = true :=
  gBB_succ (k := 1) (qsg 38 99962 61 S218.down (qsg 31 99931 137 S217.down (qsg 46 99885 199 S216.down T215.down)))

private def C220 : PLift (caseOK 4 2 59 5 = true) := ⟨by decide +kernel⟩
private def C221 : PLift (caseOK 4 2 59 6 = true) := ⟨by decide +kernel⟩
private def C222 : PLift (caseOK 4 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH223 : qsR 4 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O183)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O209)
    · exact (caseOK_of (q := 59) (e := 3) (by norm_num [PF]) O214)
    · exact (caseOK_of (q := 59) (e := 4) (by norm_num [PF]) O219)
    · exact C220.down
    · exact C221.down
    · exact C222.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 4 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS224 : PLift (qsR 4 2 61 3 = true) := ⟨by decide +kernel⟩
private def H225 : PLift ((gtest 24573415680 12320250579 || gBB 1 103 81167180292 24573415680 12320250579) = true) := ⟨by decide +kernel⟩
private def H226 : PLift ((gtest 2482155899520 1244345308479 || gBB 1 103 803635448 2482155899520 1244345308479) = true) := ⟨by decide +kernel⟩
private def H227 : PLift ((gtest 250697986767360 125678876156379 || gBB 1 103 7956786 250697986767360 125678876156379) = true) := ⟨by decide +kernel⟩
private def H228 : PLift ((gtest 25320496904419200 12693566491794279 || gBB 1 103 78780 25320496904419200 12693566491794279) = true) := ⟨by decide +kernel⟩
private def E229 : PLift (eloop (gBB 1) 2 101 8197885209587 240915840 121982679 96 10510100501 10615201506 = true) := ⟨by decide +kernel⟩
private def T230 : PLift (qloop (gBB 1) 2 99915 239 8197885209587 240915840 121982679 = true) := ⟨by decide +kernel⟩
private def S231 : PLift (segQ (gBB 1) 2 8197885209587 240915840 121982679 23 193 = true) := ⟨by decide +kernel⟩
private def S232 : PLift (segQ (gBB 1) 2 8197885209587 240915840 121982679 18 157 = true) := ⟨by decide +kernel⟩
private def S233 : PLift (segQ (gBB 1) 2 8197885209587 240915840 121982679 13 131 = true) := ⟨by decide +kernel⟩
private def S234 : PLift (segQ (gBB 1) 2 8197885209587 240915840 121982679 2 127 = true) := ⟨by decide +kernel⟩
private def S235 : PLift (segQ (gBB 1) 2 8197885209587 240915840 121982679 12 103 = true) := ⟨by decide +kernel⟩
private def S236 : PLift (segQ (gBB 1) 2 8197885209587 240915840 121982679 2 97 = true) := ⟨by decide +kernel⟩
private def S237 : PLift (segQ (gBB 1) 2 8197885209587 240915840 121982679 14 69 = true) := ⟨by decide +kernel⟩
private lemma O238 : gBB 2 69 8197885209587 240915840 121982679 = true :=
  gBB_succ (k := 1) (qsg 14 99986 69 S237.down (qsg 2 99984 97 S236.down (qsg 1 99983 101 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 8197885209587) (num := 240915840) (den := 121982679) (q := 101) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 8197885209587) (num := 240915840) (den := 121982679) (n := 99) (pw := 101) (s := 102) H225.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 8197885209587) (num := 240915840) (den := 121982679) (n := 98) (pw := 10201) (s := 10303) H226.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 8197885209587) (num := 240915840) (den := 121982679) (n := 97) (pw := 1030301) (s := 1040604) H227.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 101) (cap := 8197885209587) (num := 240915840) (den := 121982679) (n := 96) (pw := 104060401) (s := 105101005) H228.down E229.down))))) (qsg 12 99971 103 S235.down (qsg 2 99969 127 S234.down (qsg 13 99956 131 S233.down (qsg 18 99938 157 S232.down (qsg 23 99915 193 S231.down T230.down))))))))

private def C239 : PLift (caseOK 4 2 67 2 = true) := ⟨by decide +kernel⟩
private def T240 : PLift (qloop (gBB 1) 2 99913 243 1826216353 1081712121600 547580246031 = true) := ⟨by decide +kernel⟩
private def S241 : PLift (segQ (gBB 1) 2 1826216353 1081712121600 547580246031 43 157 = true) := ⟨by decide +kernel⟩
private def S242 : PLift (segQ (gBB 1) 2 1826216353 1081712121600 547580246031 24 109 = true) := ⟨by decide +kernel⟩
private def S243 : PLift (segQ (gBB 1) 2 1826216353 1081712121600 547580246031 20 69 = true) := ⟨by decide +kernel⟩
private lemma O244 : gBB 2 69 1826216353 1081712121600 547580246031 = true :=
  gBB_succ (k := 1) (qsg 20 99980 69 S243.down (qsg 24 99956 109 S242.down (qsg 43 99913 157 S241.down T240.down)))

private def T245 : PLift (qloop (gBB 1) 2 99913 243 27256960 72474715690080 36687876484077 = true) := ⟨by decide +kernel⟩
private def S246 : PLift (segQ (gBB 1) 2 27256960 72474715690080 36687876484077 40 163 = true) := ⟨by decide +kernel⟩
private def S247 : PLift (segQ (gBB 1) 2 27256960 72474715690080 36687876484077 47 69 = true) := ⟨by decide +kernel⟩
private lemma O248 : gBB 2 69 27256960 72474715690080 36687876484077 = true :=
  gBB_succ (k := 1) (qsg 47 99953 69 S247.down (qsg 40 99913 163 S246.down T245.down))

private def C249 : PLift (caseOK 4 2 67 5 = true) := ⟨by decide +kernel⟩
private def C250 : PLift (caseOK 4 2 67 6 = true) := ⟨by decide +kernel⟩
private def C251 : PLift (caseOK 4 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH252 : qsR 4 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O238)
    · exact C239.down
    · exact (caseOK_of (q := 67) (e := 3) (by norm_num [PF]) O244)
    · exact (caseOK_of (q := 67) (e := 4) (by norm_num [PF]) O248)
    · exact C249.down
    · exact C250.down
    · exact C251.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 4 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS253 : PLift (qsR 4 2 69 1 = true) := ⟨by decide +kernel⟩
private def C254 : PLift (caseOK 4 2 71 1 = true) := ⟨by decide +kernel⟩
private def T255 : PLift (qloop (gBB 0) 1 98461 3159 1379217778 1449179635200 725048658243 = true) := ⟨by decide +kernel⟩
private def S256 : PLift (segQ (gBB 0) 1 1379217778 1449179635200 725048658243 124 2911 = true) := ⟨by decide +kernel⟩
private def S257 : PLift (segQ (gBB 0) 1 1379217778 1449179635200 725048658243 1415 81 = true) := ⟨by decide +kernel⟩
private lemma O258 : gBB 1 81 1379217778 1449179635200 725048658243 = true :=
  gBB_succ (k := 0) (qsg 1415 98585 81 S257.down (qsg 124 98461 2911 S256.down T255.down))

private def H259 : PLift ((gtest 114503305926240 57278844001197 || gBB 1 81 17458452 114503305926240 57278844001197) = true) := ⟨by decide +kernel⟩
private def H260 : PLift ((gtest 9045779282918400 4525028676094563 || gBB 1 81 220993 9045779282918400 4525028676094563) = true) := ⟨by decide +kernel⟩
private def E261 : PLift (eloop (gBB 1) 2 79 108958204531 18114745440 9177831117 97 38950081 39449441 = true) := ⟨by decide +kernel⟩
private def T262 : PLift (qloop (gBB 1) 2 99923 227 108958204531 18114745440 9177831117 = true) := ⟨by decide +kernel⟩
private def S263 : PLift (segQ (gBB 1) 2 108958204531 18114745440 9177831117 39 149 = true) := ⟨by decide +kernel⟩
private def S264 : PLift (segQ (gBB 1) 2 108958204531 18114745440 9177831117 20 109 = true) := ⟨by decide +kernel⟩
private def S265 : PLift (segQ (gBB 1) 2 108958204531 18114745440 9177831117 4 101 = true) := ⟨by decide +kernel⟩
private def S266 : PLift (segQ (gBB 1) 2 108958204531 18114745440 9177831117 10 81 = true) := ⟨by decide +kernel⟩
private def S267 : PLift (segQ (gBB 1) 2 108958204531 18114745440 9177831117 3 73 = true) := ⟨by decide +kernel⟩
private lemma O268 : gBB 2 73 108958204531 18114745440 9177831117 = true :=
  gBB_succ (k := 1) (qsg 3 99997 73 S267.down (qsg 1 99996 79 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 108958204531) (num := 18114745440) (den := 9177831117) (q := 79) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 79) (cap := 108958204531) (num := 18114745440) (den := 9177831117) (n := 99) (pw := 79) (s := 80) (rec_ok (a := gtest 1449179635200 725048658243) O258) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 79) (cap := 108958204531) (num := 18114745440) (den := 9177831117) (n := 98) (pw := 6241) (s := 6321) H259.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 79) (cap := 108958204531) (num := 18114745440) (den := 9177831117) (n := 97) (pw := 493039) (s := 499360) H260.down E261.down)))) (qsg 10 99986 81 S266.down (qsg 4 99982 101 S265.down (qsg 20 99962 109 S264.down (qsg 39 99923 149 S263.down T262.down))))))

private def C269 : PLift (caseOK 4 2 71 3 = true) := ⟨by decide +kernel⟩
private def T270 : PLift (qloop (gBB 1) 2 99923 227 21614402 91316686850400 46265446660797 = true) := ⟨by decide +kernel⟩
private def S271 : PLift (segQ (gBB 1) 2 21614402 91316686850400 46265446660797 32 163 = true) := ⟨by decide +kernel⟩
private def S272 : PLift (segQ (gBB 1) 2 21614402 91316686850400 46265446660797 45 73 = true) := ⟨by decide +kernel⟩
private lemma O273 : gBB 2 73 21614402 91316686850400 46265446660797 = true :=
  gBB_succ (k := 1) (qsg 45 99955 73 S272.down (qsg 32 99923 163 S271.down T270.down))

private def C274 : PLift (caseOK 4 2 71 5 = true) := ⟨by decide +kernel⟩
private def C275 : PLift (caseOK 4 2 71 6 = true) := ⟨by decide +kernel⟩
private def C276 : PLift (caseOK 4 2 71 7 = true) := ⟨by decide +kernel⟩
private lemma QH277 : qsR 4 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 4 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C254.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O268)
    · exact C269.down
    · exact (caseOK_of (q := 71) (e := 4) (by norm_num [PF]) O273)
    · exact C274.down
    · exact C275.down
    · exact C276.down
  show (smallDiv 71 || (List.range' 1 7).all (fun e => caseOK 4 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS278 : PLift (qsR 4 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS279 : PLift (qsR 4 2 573 250 = true) := ⟨by decide +kernel⟩
private def QS280 : PLift (qsR 4 2 1073 250 = true) := ⟨by decide +kernel⟩
private def QS281 : PLift (qsR 4 2 1573 250 = true) := ⟨by decide +kernel⟩
private def QS282 : PLift (qsR 4 2 2073 250 = true) := ⟨by decide +kernel⟩
private def QS283 : PLift (qsR 4 2 2573 250 = true) := ⟨by decide +kernel⟩
private def QS284 : PLift (qsR 4 2 3073 250 = true) := ⟨by decide +kernel⟩
private def QS285 : PLift (qsR 4 2 3573 250 = true) := ⟨by decide +kernel⟩
private def QS286 : PLift (qsR 4 2 4073 250 = true) := ⟨by decide +kernel⟩
private def QS287 : PLift (qsR 4 2 4573 133 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 4 2 = true) := ⟨box_of XB154.down (qs_cut 2403 (qs_split 33 10 2393 QS155.down (qs_split 53 1 2392 QH167 (qs_split 55 2 2390 QS168.down (qs_split 59 1 2389 QH223 (qs_split 61 3 2386 QS224.down (qs_split 67 1 2385 QH252 (qs_split 69 1 2384 QS253.down (qs_split 71 1 2383 QH277 (qs_split 73 250 2133 QS278.down (qs_split 573 250 1883 QS279.down (qs_split 1073 250 1633 QS280.down (qs_split 1573 250 1383 QS281.down (qs_split 2073 250 1133 QS282.down (qs_split 2573 250 883 QS283.down (qs_split 3073 250 633 QS284.down (qs_split 3573 250 383 QS285.down (qs_split 4073 250 133 QS286.down QS287.down))))))))))))))))) (by decide +kernel))⟩

private def XB288 : PLift (baseB 4 3 = true) := ⟨by decide +kernel⟩
private def QS289 : PLift (qsR 4 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS290 : PLift (qsR 4 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS291 : PLift (qsR 4 3 1033 250 = true) := ⟨by decide +kernel⟩
private def QS292 : PLift (qsR 4 3 1533 250 = true) := ⟨by decide +kernel⟩
private def QS293 : PLift (qsR 4 3 2033 250 = true) := ⟨by decide +kernel⟩
private def QS294 : PLift (qsR 4 3 2533 7 = true) := ⟨by decide +kernel⟩
private def X12 : PLift (boxOK 4 3 = true) := ⟨box_of XB288.down (qs_cut 1257 (qs_split 33 250 1007 QS289.down (qs_split 533 250 757 QS290.down (qs_split 1033 250 507 QS291.down (qs_split 1533 250 257 QS292.down (qs_split 2033 250 7 QS293.down QS294.down))))) (by decide +kernel))⟩

private def XB295 : PLift (baseB 4 4 = true) := ⟨by decide +kernel⟩
private def QS296 : PLift (qsR 4 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS297 : PLift (qsR 4 4 533 250 = true) := ⟨by decide +kernel⟩
private def QS298 : PLift (qsR 4 4 1033 154 = true) := ⟨by decide +kernel⟩
private def X13 : PLift (boxOK 4 4 = true) := ⟨box_of XB295.down (qs_cut 654 (qs_split 33 250 404 QS296.down (qs_split 533 250 154 QS297.down QS298.down)) (by decide +kernel))⟩

private def XB299 : PLift (baseB 4 5 = true) := ⟨by decide +kernel⟩
private def QS300 : PLift (qsR 4 5 33 250 = true) := ⟨by decide +kernel⟩
private def QS301 : PLift (qsR 4 5 533 86 = true) := ⟨by decide +kernel⟩
private def X14 : PLift (boxOK 4 5 = true) := ⟨box_of XB299.down (qs_cut 336 (qs_split 33 250 86 QS300.down QS301.down) (by decide +kernel))⟩

private def X15 : PLift (boxOK 4 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 169 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 4 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 4 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 4 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def XB302 : PLift (baseB 5 1 = true) := ⟨by decide +kernel⟩
private def QS303 : PLift (qsR 5 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS304 : PLift (qsR 5 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS305 : PLift (qsR 5 1 1033 250 = true) := ⟨by decide +kernel⟩
private def QS306 : PLift (qsR 5 1 1533 250 = true) := ⟨by decide +kernel⟩
private def QS307 : PLift (qsR 5 1 2033 250 = true) := ⟨by decide +kernel⟩
private def QS308 : PLift (qsR 5 1 2533 250 = true) := ⟨by decide +kernel⟩
private def QS309 : PLift (qsR 5 1 3033 250 = true) := ⟨by decide +kernel⟩
private def QS310 : PLift (qsR 5 1 3533 250 = true) := ⟨by decide +kernel⟩
private def QS311 : PLift (qsR 5 1 4033 250 = true) := ⟨by decide +kernel⟩
private def QS312 : PLift (qsR 5 1 4533 250 = true) := ⟨by decide +kernel⟩
private def QS313 : PLift (qsR 5 1 5033 250 = true) := ⟨by decide +kernel⟩
private def QS314 : PLift (qsR 5 1 5533 250 = true) := ⟨by decide +kernel⟩
private def QS315 : PLift (qsR 5 1 6033 250 = true) := ⟨by decide +kernel⟩
private def QS316 : PLift (qsR 5 1 6533 225 = true) := ⟨by decide +kernel⟩
private def X19 : PLift (boxOK 5 1 = true) := ⟨box_of XB302.down (qs_cut 3475 (qs_split 33 250 3225 QS303.down (qs_split 533 250 2975 QS304.down (qs_split 1033 250 2725 QS305.down (qs_split 1533 250 2475 QS306.down (qs_split 2033 250 2225 QS307.down (qs_split 2533 250 1975 QS308.down (qs_split 3033 250 1725 QS309.down (qs_split 3533 250 1475 QS310.down (qs_split 4033 250 1225 QS311.down (qs_split 4533 250 975 QS312.down (qs_split 5033 250 725 QS313.down (qs_split 5533 250 475 QS314.down (qs_split 6033 250 225 QS315.down QS316.down))))))))))))) (by decide +kernel))⟩

private def XB317 : PLift (baseB 5 2 = true) := ⟨by decide +kernel⟩
private def QS318 : PLift (qsR 5 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS319 : PLift (qsR 5 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS320 : PLift (qsR 5 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS321 : PLift (qsR 5 2 1533 250 = true) := ⟨by decide +kernel⟩
private def QS322 : PLift (qsR 5 2 2033 250 = true) := ⟨by decide +kernel⟩
private def QS323 : PLift (qsR 5 2 2533 250 = true) := ⟨by decide +kernel⟩
private def QS324 : PLift (qsR 5 2 3033 250 = true) := ⟨by decide +kernel⟩
private def QS325 : PLift (qsR 5 2 3533 72 = true) := ⟨by decide +kernel⟩
private def X20 : PLift (boxOK 5 2 = true) := ⟨box_of XB317.down (qs_cut 1822 (qs_split 33 250 1572 QS318.down (qs_split 533 250 1322 QS319.down (qs_split 1033 250 1072 QS320.down (qs_split 1533 250 822 QS321.down (qs_split 2033 250 572 QS322.down (qs_split 2533 250 322 QS323.down (qs_split 3033 250 72 QS324.down QS325.down))))))) (by decide +kernel))⟩

private def XB326 : PLift (baseB 5 3 = true) := ⟨by decide +kernel⟩
private def QS327 : PLift (qsR 5 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS328 : PLift (qsR 5 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS329 : PLift (qsR 5 3 1033 250 = true) := ⟨by decide +kernel⟩
private def QS330 : PLift (qsR 5 3 1533 201 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 5 3 = true) := ⟨box_of XB326.down (qs_cut 951 (qs_split 33 250 701 QS327.down (qs_split 533 250 451 QS328.down (qs_split 1033 250 201 QS329.down QS330.down))) (by decide +kernel))⟩

private def XB331 : PLift (baseB 5 4 = true) := ⟨by decide +kernel⟩
private def QS332 : PLift (qsR 5 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS333 : PLift (qsR 5 4 533 243 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 5 4 = true) := ⟨box_of XB331.down (qs_cut 493 (qs_split 33 250 243 QS332.down QS333.down) (by decide +kernel))⟩

private def XB334 : PLift (baseB 5 5 = true) := ⟨by decide +kernel⟩
private def QS335 : PLift (qsR 5 5 33 250 = true) := ⟨by decide +kernel⟩
private def QS336 : PLift (qsR 5 5 533 1 = true) := ⟨by decide +kernel⟩
private def X23 : PLift (boxOK 5 5 = true) := ⟨box_of XB334.down (qs_cut 251 (qs_split 33 250 1 QS335.down QS336.down) (by decide +kernel))⟩

private def X24 : PLift (boxOK 5 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 124 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 5 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 5 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 5 9 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB337 : PLift (baseB 6 1 = true) := ⟨by decide +kernel⟩
private def QS338 : PLift (qsR 6 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS339 : PLift (qsR 6 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS340 : PLift (qsR 6 1 1033 250 = true) := ⟨by decide +kernel⟩
private def QS341 : PLift (qsR 6 1 1533 250 = true) := ⟨by decide +kernel⟩
private def QS342 : PLift (qsR 6 1 2033 250 = true) := ⟨by decide +kernel⟩
private def QS343 : PLift (qsR 6 1 2533 250 = true) := ⟨by decide +kernel⟩
private def QS344 : PLift (qsR 6 1 3033 250 = true) := ⟨by decide +kernel⟩
private def QS345 : PLift (qsR 6 1 3533 250 = true) := ⟨by decide +kernel⟩
private def QS346 : PLift (qsR 6 1 4033 250 = true) := ⟨by decide +kernel⟩
private def QS347 : PLift (qsR 6 1 4533 250 = true) := ⟨by decide +kernel⟩
private def QS348 : PLift (qsR 6 1 5033 136 = true) := ⟨by decide +kernel⟩
private def X28 : PLift (boxOK 6 1 = true) := ⟨box_of XB337.down (qs_cut 2636 (qs_split 33 250 2386 QS338.down (qs_split 533 250 2136 QS339.down (qs_split 1033 250 1886 QS340.down (qs_split 1533 250 1636 QS341.down (qs_split 2033 250 1386 QS342.down (qs_split 2533 250 1136 QS343.down (qs_split 3033 250 886 QS344.down (qs_split 3533 250 636 QS345.down (qs_split 4033 250 386 QS346.down (qs_split 4533 250 136 QS347.down QS348.down)))))))))) (by decide +kernel))⟩

private def XB349 : PLift (baseB 6 2 = true) := ⟨by decide +kernel⟩
private def QS350 : PLift (qsR 6 2 33 13 = true) := ⟨by decide +kernel⟩
private def T351 : PLift (qloop (gBB 0) 1 98328 3503 6588437979 303388819200 151781044779 = true) := ⟨by decide +kernel⟩
private def S352 : PLift (segQ (gBB 0) 1 6588437979 303388819200 151781044779 324 2855 = true) := ⟨by decide +kernel⟩
private def S353 : PLift (segQ (gBB 0) 1 6588437979 303388819200 151781044779 1348 159 = true) := ⟨by decide +kernel⟩
private lemma O354 : gBB 1 159 6588437979 303388819200 151781044779 = true :=
  gBB_succ (k := 0) (qsg 1348 98652 159 S353.down (qsg 324 98328 2855 S352.down T351.down))

private def H355 : PLift ((gtest 47633964796800 23829624030303 || gBB 1 159 41964573 47633964796800 23829624030303) = true) := ⟨by decide +kernel⟩
private def H356 : PLift ((gtest 7478534393280000 3741250972757571 || gBB 1 159 267290 7478534393280000 3741250972757571) = true) := ⟨by decide +kernel⟩
private def E357 : PLift (eloop (gBB 1) 2 157 1034384762791 1920182400 966758247 97 607573201 611467901 = true) := ⟨by decide +kernel⟩
private def T358 : PLift (qloop (gBB 0) 1 98838 2489 6345918790 314909913600 157581594261 = true) := ⟨by decide +kernel⟩
private def S359 : PLift (segQ (gBB 0) 1 6345918790 314909913600 157581594261 1162 165 = true) := ⟨by decide +kernel⟩
private lemma O360 : gBB 1 165 6345918790 314909913600 157581594261 = true :=
  gBB_succ (k := 0) (qsg 1162 98838 165 S359.down T358.down)

private def H361 : PLift ((gtest 51332236099200 25685799864543 || gBB 1 165 38932017 51332236099200 25685799864543) = true) := ⟨by decide +kernel⟩
private def H362 : PLift ((gtest 8367156404352000 4186785377920509 || gBB 1 165 238846 8367156404352000 4186785377920509) = true) := ⟨by decide +kernel⟩
private def E363 : PLift (eloop (gBB 1) 2 163 1034384762791 1920182400 966758247 97 705911761 710269241 = true) := ⟨by decide +kernel⟩
private def T364 : PLift (qloop (gBB 1) 2 99814 433 1034384762791 1920182400 966758247 = true) := ⟨by decide +kernel⟩
private def S365 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 75 283 = true) := ⟨by decide +kernel⟩
private def S366 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 16 251 = true) := ⟨by decide +kernel⟩
private def S367 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 12 227 = true) := ⟨by decide +kernel⟩
private def S368 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 14 199 = true) := ⟨by decide +kernel⟩
private def S369 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 3 193 = true) := ⟨by decide +kernel⟩
private def S370 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 10 173 = true) := ⟨by decide +kernel⟩
private def S371 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 4 165 = true) := ⟨by decide +kernel⟩
private def S372 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 2 159 = true) := ⟨by decide +kernel⟩
private def S373 : PLift (segQ (gBB 1) 2 1034384762791 1920182400 966758247 48 61 = true) := ⟨by decide +kernel⟩
private lemma O374 : gBB 2 61 1034384762791 1920182400 966758247 = true :=
  gBB_succ (k := 1) (qsg 48 99952 61 S373.down (qsg 1 99951 157 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1034384762791) (num := 1920182400) (den := 966758247) (q := 157) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 1034384762791) (num := 1920182400) (den := 966758247) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 303388819200 151781044779) O354) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 1034384762791) (num := 1920182400) (den := 966758247) (n := 98) (pw := 24649) (s := 24807) H355.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 1034384762791) (num := 1920182400) (den := 966758247) (n := 97) (pw := 3869893) (s := 3894700) H356.down E357.down)))) (qsg 2 99949 159 S372.down (qsg 1 99948 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1034384762791) (num := 1920182400) (den := 966758247) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 1034384762791) (num := 1920182400) (den := 966758247) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 314909913600 157581594261) O360) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 1034384762791) (num := 1920182400) (den := 966758247) (n := 98) (pw := 26569) (s := 26733) H361.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 1034384762791) (num := 1920182400) (den := 966758247) (n := 97) (pw := 4330747) (s := 4357480) H362.down E363.down)))) (qsg 4 99944 165 S371.down (qsg 10 99934 173 S370.down (qsg 3 99931 193 S369.down (qsg 14 99917 199 S368.down (qsg 12 99905 227 S367.down (qsg 16 99889 251 S366.down (qsg 75 99814 283 S365.down T364.down)))))))))))

private def T375 : PLift (qloop (gBB 0) 1 96613 6933 111668440 17904996813120 8955081641961 = true) := ⟨by decide +kernel⟩
private def S376 : PLift (segQ (gBB 0) 1 111668440 17904996813120 8955081641961 286 6361 = true) := ⟨by decide +kernel⟩
private def S377 : PLift (segQ (gBB 0) 1 111668440 17904996813120 8955081641961 1575 3211 = true) := ⟨by decide +kernel⟩
private def S378 : PLift (segQ (gBB 0) 1 111668440 17904996813120 8955081641961 1526 159 = true) := ⟨by decide +kernel⟩
private lemma O379 : gBB 1 159 111668440 17904996813120 8955081641961 = true :=
  gBB_succ (k := 0) (qsg 1526 98474 159 S378.down (qsg 1575 96899 3211 S377.down (qsg 286 96613 6361 S376.down T375.down)))

private def H380 : PLift ((gtest 2811197822424480 1405947817787877 || gBB 1 159 711263 2811197822424480 1405947817787877) = true) := ⟨by decide +kernel⟩
private def E381 : PLift (eloop (gBB 1) 2 157 17531945132 113322764640 57038736573 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T382 : PLift (qloop (gBB 0) 1 98165 3835 107557945 18584933400960 9297314061399 = true) := ⟨by decide +kernel⟩
private def S383 : PLift (segQ (gBB 0) 1 107557945 18584933400960 9297314061399 307 3221 = true) := ⟨by decide +kernel⟩
private def S384 : PLift (segQ (gBB 0) 1 107557945 18584933400960 9297314061399 1528 165 = true) := ⟨by decide +kernel⟩
private lemma O385 : gBB 1 165 107557945 18584933400960 9297314061399 = true :=
  gBB_succ (k := 0) (qsg 1528 98472 165 S384.down (qsg 307 98165 3221 S383.down T382.down))

private def H386 : PLift ((gtest 3029457467121120 1515462192008037 || gBB 1 165 659864 3029457467121120 1515462192008037) = true) := ⟨by decide +kernel⟩
private def E387 : PLift (eloop (gBB 1) 2 163 17531945132 113322764640 57038736573 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def H388 : PLift ((gtest 19718161047360 9867701427129 || gBB 1 175 101340723 19718161047360 9867701427129) = true) := ⟨by decide +kernel⟩
private def H389 : PLift ((gtest 3411355183957920 1707112346893317 || gBB 1 175 585784 3411355183957920 1707112346893317) = true) := ⟨by decide +kernel⟩
private def E390 : PLift (eloop (gBB 1) 2 173 17531945132 113322764640 57038736573 98 5177717 5207820 = true) := ⟨by decide +kernel⟩
private def T391 : PLift (qloop (gBB 1) 2 99805 451 17531945132 113322764640 57038736573 = true) := ⟨by decide +kernel⟩
private def S392 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 39 373 = true) := ⟨by decide +kernel⟩
private def S393 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 45 283 = true) := ⟨by decide +kernel⟩
private def S394 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 10 263 = true) := ⟨by decide +kernel⟩
private def S395 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 11 241 = true) := ⟨by decide +kernel⟩
private def S396 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 6 229 = true) := ⟨by decide +kernel⟩
private def S397 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 9 211 = true) := ⟨by decide +kernel⟩
private def S398 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 6 199 = true) := ⟨by decide +kernel⟩
private def S399 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 3 193 = true) := ⟨by decide +kernel⟩
private def S400 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 9 175 = true) := ⟨by decide +kernel⟩
private def S401 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 4 165 = true) := ⟨by decide +kernel⟩
private def S402 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 2 159 = true) := ⟨by decide +kernel⟩
private def S403 : PLift (segQ (gBB 1) 2 17531945132 113322764640 57038736573 48 61 = true) := ⟨by decide +kernel⟩
private lemma O404 : gBB 2 61 17531945132 113322764640 57038736573 = true :=
  gBB_succ (k := 1) (qsg 48 99952 61 S403.down (qsg 1 99951 157 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (q := 157) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 17904996813120 8955081641961) O379) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (n := 98) (pw := 24649) (s := 24807) H380.down E381.down))) (qsg 2 99949 159 S402.down (qsg 1 99948 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 18584933400960 9297314061399) O385) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (n := 98) (pw := 26569) (s := 26733) H386.down E387.down))) (qsg 4 99944 165 S401.down (qsg 1 99943 173 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (q := 173) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 173) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (n := 99) (pw := 173) (s := 174) H388.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 173) (cap := 17531945132) (num := 113322764640) (den := 57038736573) (n := 98) (pw := 29929) (s := 30103) H389.down E390.down))) (qsg 9 99934 175 S400.down (qsg 3 99931 193 S399.down (qsg 6 99925 199 S398.down (qsg 9 99916 211 S397.down (qsg 6 99910 229 S396.down (qsg 11 99899 241 S395.down (qsg 10 99889 263 S394.down (qsg 45 99844 283 S393.down (qsg 39 99805 373 S392.down T391.down)))))))))))))))

private def T405 : PLift (qloop (gBB 1) 2 99805 451 297151612 6686075116800 3365285457807 = true) := ⟨by decide +kernel⟩
private def S406 : PLift (segQ (gBB 1) 2 297151612 6686075116800 3365285457807 84 283 = true) := ⟨by decide +kernel⟩
private def S407 : PLift (segQ (gBB 1) 2 297151612 6686075116800 3365285457807 27 229 = true) := ⟨by decide +kernel⟩
private def S408 : PLift (segQ (gBB 1) 2 297151612 6686075116800 3365285457807 15 199 = true) := ⟨by decide +kernel⟩
private def S409 : PLift (segQ (gBB 1) 2 297151612 6686075116800 3365285457807 18 163 = true) := ⟨by decide +kernel⟩
private def S410 : PLift (segQ (gBB 1) 2 297151612 6686075116800 3365285457807 51 61 = true) := ⟨by decide +kernel⟩
private lemma O411 : gBB 2 61 297151612 6686075116800 3365285457807 = true :=
  gBB_succ (k := 1) (qsg 51 99949 61 S410.down (qsg 18 99931 163 S409.down (qsg 15 99916 199 S408.down (qsg 27 99889 229 S407.down (qsg 84 99805 283 S406.down T405.down)))))

private def C412 : PLift (caseOK 6 2 59 4 = true) := ⟨by decide +kernel⟩
private def C413 : PLift (caseOK 6 2 59 5 = true) := ⟨by decide +kernel⟩
private def C414 : PLift (caseOK 6 2 59 6 = true) := ⟨by decide +kernel⟩
private def C415 : PLift (caseOK 6 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH416 : qsR 6 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O374)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O404)
    · exact (caseOK_of (q := 59) (e := 3) (by norm_num [PF]) O411)
    · exact C412.down
    · exact C413.down
    · exact C414.down
    · exact C415.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 6 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS417 : PLift (qsR 6 2 61 3 = true) := ⟨by decide +kernel⟩
private def H418 : PLift ((gtest 278554460160 139426202097 || gBB 1 129 7172253026 278554460160 139426202097) = true) := ⟨by decide +kernel⟩
private def H419 : PLift ((gtest 35378592647040 17707127666319 || gBB 1 129 56474433 35378592647040 17707127666319) = true) := ⟨by decide +kernel⟩
private def H420 : PLift ((gtest 4493083442380800 2248805213622513 || gBB 1 129 444680 4493083442380800 2248805213622513) = true) := ⟨by decide +kernel⟩
private def E421 : PLift (eloop (gBB 1) 2 127 910876134398 2176206720 1097844111 97 260144641 262209281 = true) := ⟨by decide +kernel⟩
private def H422 : PLift ((gtest 287259287040 143817578541 || gBB 1 133 6953252934 287259287040 143817578541) = true) := ⟨by decide +kernel⟩
private def H423 : PLift ((gtest 37633142808960 18840102788871 || gBB 1 133 53078266 37633142808960 18840102788871) = true) := ⟨by decide +kernel⟩
private def H424 : PLift ((gtest 4929943884180480 2468053465342101 || gBB 1 133 405177 4929943884180480 2468053465342101) = true) := ⟨by decide +kernel⟩
private def E425 : PLift (eloop (gBB 1) 2 131 910876134398 2176206720 1097844111 97 294499921 296765305 = true) := ⟨by decide +kernel⟩
private def T426 : PLift (qloop (gBB 1) 2 99866 337 910876134398 2176206720 1097844111 = true) := ⟨by decide +kernel⟩
private def S427 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 43 251 = true) := ⟨by decide +kernel⟩
private def S428 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 20 211 = true) := ⟨by decide +kernel⟩
private def S429 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 10 191 = true) := ⟨by decide +kernel⟩
private def S430 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 9 173 = true) := ⟨by decide +kernel⟩
private def S431 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 5 163 = true) := ⟨by decide +kernel⟩
private def S432 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 3 157 = true) := ⟨by decide +kernel⟩
private def S433 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 4 149 = true) := ⟨by decide +kernel⟩
private def S434 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 8 133 = true) := ⟨by decide +kernel⟩
private def S435 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 1 129 = true) := ⟨by decide +kernel⟩
private def S436 : PLift (segQ (gBB 1) 2 910876134398 2176206720 1097844111 29 69 = true) := ⟨by decide +kernel⟩
private lemma O437 : gBB 2 69 910876134398 2176206720 1097844111 = true :=
  gBB_succ (k := 1) (qsg 29 99971 69 S436.down (qsg 1 99970 127 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 910876134398) (num := 2176206720) (den := 1097844111) (q := 127) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 910876134398) (num := 2176206720) (den := 1097844111) (n := 99) (pw := 127) (s := 128) H418.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 910876134398) (num := 2176206720) (den := 1097844111) (n := 98) (pw := 16129) (s := 16257) H419.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 910876134398) (num := 2176206720) (den := 1097844111) (n := 97) (pw := 2048383) (s := 2064640) H420.down E421.down)))) (qsg 1 99969 129 S435.down (qsg 1 99968 131 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 910876134398) (num := 2176206720) (den := 1097844111) (q := 131) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 910876134398) (num := 2176206720) (den := 1097844111) (n := 99) (pw := 131) (s := 132) H422.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 910876134398) (num := 2176206720) (den := 1097844111) (n := 98) (pw := 17161) (s := 17293) H423.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 910876134398) (num := 2176206720) (den := 1097844111) (n := 97) (pw := 2248091) (s := 2265384) H424.down E425.down)))) (qsg 8 99960 133 S434.down (qsg 4 99956 149 S433.down (qsg 3 99953 157 S432.down (qsg 5 99948 163 S431.down (qsg 9 99939 173 S430.down (qsg 10 99929 191 S429.down (qsg 20 99909 211 S428.down (qsg 43 99866 251 S427.down T426.down))))))))))))

private def C438 : PLift (caseOK 6 2 67 2 = true) := ⟨by decide +kernel⟩
private def T439 : PLift (qloop (gBB 1) 2 99862 345 202912928 9771168172800 4928222214279 = true) := ⟨by decide +kernel⟩
private def S440 : PLift (segQ (gBB 1) 2 202912928 9771168172800 4928222214279 34 277 = true) := ⟨by decide +kernel⟩
private def S441 : PLift (segQ (gBB 1) 2 202912928 9771168172800 4928222214279 42 193 = true) := ⟨by decide +kernel⟩
private def S442 : PLift (segQ (gBB 1) 2 202912928 9771168172800 4928222214279 18 157 = true) := ⟨by decide +kernel⟩
private def S443 : PLift (segQ (gBB 1) 2 202912928 9771168172800 4928222214279 10 137 = true) := ⟨by decide +kernel⟩
private def S444 : PLift (segQ (gBB 1) 2 202912928 9771168172800 4928222214279 34 69 = true) := ⟨by decide +kernel⟩
private lemma O445 : gBB 2 69 202912928 9771168172800 4928222214279 = true :=
  gBB_succ (k := 1) (qsg 34 99966 69 S444.down (qsg 10 99956 137 S443.down (qsg 18 99938 157 S442.down (qsg 42 99896 193 S441.down (qsg 34 99862 277 S440.down T439.down)))))

private def C446 : PLift (caseOK 6 2 67 4 = true) := ⟨by decide +kernel⟩
private def C447 : PLift (caseOK 6 2 67 5 = true) := ⟨by decide +kernel⟩
private def C448 : PLift (caseOK 6 2 67 6 = true) := ⟨by decide +kernel⟩
private def C449 : PLift (caseOK 6 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH450 : qsR 6 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O437)
    · exact C438.down
    · exact (caseOK_of (q := 67) (e := 3) (by norm_num [PF]) O445)
    · exact C446.down
    · exact C447.down
    · exact C448.down
    · exact C449.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 6 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS451 : PLift (qsR 6 2 69 1 = true) := ⟨by decide +kernel⟩
private def C452 : PLift (caseOK 6 2 71 1 = true) := ⟨by decide +kernel⟩
private def T453 : PLift (qloop (gBB 0) 1 97634 4843 111068506 17999469787200 9003452325777 = true) := ⟨by decide +kernel⟩
private def S454 : PLift (segQ (gBB 0) 1 111068506 17999469787200 9003452325777 848 3147 = true) := ⟨by decide +kernel⟩
private def S455 : PLift (segQ (gBB 0) 1 111068506 17999469787200 9003452325777 1518 111 = true) := ⟨by decide +kernel⟩
private lemma O456 : gBB 1 111 111068506 17999469787200 9003452325777 = true :=
  gBB_succ (k := 0) (qsg 1518 98482 111 S455.down (qsg 848 97634 3147 S454.down T453.down))

private def H457 : PLift ((gtest 1962105838348320 981376303509693 || gBB 1 111 1018977 1962105838348320 981376303509693) = true) := ⟨by decide +kernel⟩
private def E458 : PLift (eloop (gBB 1) 2 109 12106467170 163631543520 82600480053 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T459 : PLift (qloop (gBB 1) 2 99880 313 12106467170 163631543520 82600480053 = true) := ⟨by decide +kernel⟩
private def S460 : PLift (segQ (gBB 1) 2 12106467170 163631543520 82600480053 28 257 = true) := ⟨by decide +kernel⟩
private def S461 : PLift (segQ (gBB 1) 2 12106467170 163631543520 82600480053 29 199 = true) := ⟨by decide +kernel⟩
private def S462 : PLift (segQ (gBB 1) 2 12106467170 163631543520 82600480053 13 173 = true) := ⟨by decide +kernel⟩
private def S463 : PLift (segQ (gBB 1) 2 12106467170 163631543520 82600480053 8 157 = true) := ⟨by decide +kernel⟩
private def S464 : PLift (segQ (gBB 1) 2 12106467170 163631543520 82600480053 10 137 = true) := ⟨by decide +kernel⟩
private def S465 : PLift (segQ (gBB 1) 2 12106467170 163631543520 82600480053 3 131 = true) := ⟨by decide +kernel⟩
private def S466 : PLift (segQ (gBB 1) 2 12106467170 163631543520 82600480053 10 111 = true) := ⟨by decide +kernel⟩
private def S467 : PLift (segQ (gBB 1) 2 12106467170 163631543520 82600480053 18 73 = true) := ⟨by decide +kernel⟩
private lemma O468 : gBB 2 73 12106467170 163631543520 82600480053 = true :=
  gBB_succ (k := 1) (qsg 18 99982 73 S467.down (qsg 1 99981 109 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 12106467170) (num := 163631543520) (den := 82600480053) (q := 109) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 12106467170) (num := 163631543520) (den := 82600480053) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 17999469787200 9003452325777) O456) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 12106467170) (num := 163631543520) (den := 82600480053) (n := 98) (pw := 11881) (s := 11991) H457.down E458.down))) (qsg 10 99971 111 S466.down (qsg 3 99968 131 S465.down (qsg 10 99958 137 S464.down (qsg 8 99950 157 S463.down (qsg 13 99937 173 S462.down (qsg 29 99908 199 S461.down (qsg 28 99880 257 S460.down T459.down)))))))))

private def C469 : PLift (caseOK 6 2 71 3 = true) := ⟨by decide +kernel⟩
private def C470 : PLift (caseOK 6 2 71 4 = true) := ⟨by decide +kernel⟩
private def C471 : PLift (caseOK 6 2 71 5 = true) := ⟨by decide +kernel⟩
private def C472 : PLift (caseOK 6 2 71 6 = true) := ⟨by decide +kernel⟩
private def C473 : PLift (caseOK 6 2 71 7 = true) := ⟨by decide +kernel⟩
private lemma QH474 : qsR 6 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 6 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C452.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O468)
    · exact C469.down
    · exact C470.down
    · exact C471.down
    · exact C472.down
    · exact C473.down
  show (smallDiv 71 || (List.range' 1 7).all (fun e => caseOK 6 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS475 : PLift (qsR 6 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS476 : PLift (qsR 6 2 573 250 = true) := ⟨by decide +kernel⟩
private def QS477 : PLift (qsR 6 2 1073 250 = true) := ⟨by decide +kernel⟩
private def QS478 : PLift (qsR 6 2 1573 250 = true) := ⟨by decide +kernel⟩
private def QS479 : PLift (qsR 6 2 2073 250 = true) := ⟨by decide +kernel⟩
private def QS480 : PLift (qsR 6 2 2573 110 = true) := ⟨by decide +kernel⟩
private def X29 : PLift (boxOK 6 2 = true) := ⟨box_of XB349.down (qs_cut 1380 (qs_split 33 13 1367 QS350.down (qs_split 59 1 1366 QH416 (qs_split 61 3 1363 QS417.down (qs_split 67 1 1362 QH450 (qs_split 69 1 1361 QS451.down (qs_split 71 1 1360 QH474 (qs_split 73 250 1110 QS475.down (qs_split 573 250 860 QS476.down (qs_split 1073 250 610 QS477.down (qs_split 1573 250 360 QS478.down (qs_split 2073 250 110 QS479.down QS480.down))))))))))) (by decide +kernel))⟩

private def XB481 : PLift (baseB 6 3 = true) := ⟨by decide +kernel⟩
private def QS482 : PLift (qsR 6 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS483 : PLift (qsR 6 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS484 : PLift (qsR 6 3 1033 218 = true) := ⟨by decide +kernel⟩
private def X30 : PLift (boxOK 6 3 = true) := ⟨box_of XB481.down (qs_cut 718 (qs_split 33 250 468 QS482.down (qs_split 533 250 218 QS483.down QS484.down)) (by decide +kernel))⟩

private def XB485 : PLift (baseB 6 4 = true) := ⟨by decide +kernel⟩
private def QS486 : PLift (qsR 6 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS487 : PLift (qsR 6 4 533 120 = true) := ⟨by decide +kernel⟩
private def X31 : PLift (boxOK 6 4 = true) := ⟨box_of XB485.down (qs_cut 370 (qs_split 33 250 120 QS486.down QS487.down) (by decide +kernel))⟩

private def X32 : PLift (boxOK 6 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 187 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 6 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 6 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 6 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def XB488 : PLift (baseB 7 1 = true) := ⟨by decide +kernel⟩
private def QS489 : PLift (qsR 7 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS490 : PLift (qsR 7 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS491 : PLift (qsR 7 1 1033 250 = true) := ⟨by decide +kernel⟩
private def QS492 : PLift (qsR 7 1 1533 250 = true) := ⟨by decide +kernel⟩
private def QS493 : PLift (qsR 7 1 2033 250 = true) := ⟨by decide +kernel⟩
private def QS494 : PLift (qsR 7 1 2533 250 = true) := ⟨by decide +kernel⟩
private def QS495 : PLift (qsR 7 1 3033 250 = true) := ⟨by decide +kernel⟩
private def QS496 : PLift (qsR 7 1 3533 249 = true) := ⟨by decide +kernel⟩
private def X36 : PLift (boxOK 7 1 = true) := ⟨box_of XB488.down (qs_cut 1999 (qs_split 33 250 1749 QS489.down (qs_split 533 250 1499 QS490.down (qs_split 1033 250 1249 QS491.down (qs_split 1533 250 999 QS492.down (qs_split 2033 250 749 QS493.down (qs_split 2533 250 499 QS494.down (qs_split 3033 250 249 QS495.down QS496.down))))))) (by decide +kernel))⟩

private def XB497 : PLift (baseB 7 2 = true) := ⟨by decide +kernel⟩
private def QS498 : PLift (qsR 7 2 33 13 = true) := ⟨by decide +kernel⟩
private def T499 : PLift (qloop (gBB 0) 1 96320 7519 2196145993 910444032000 455343134337 = true) := ⟨by decide +kernel⟩
private def S500 : PLift (segQ (gBB 0) 1 2196145993 910444032000 455343134337 678 6163 = true) := ⟨by decide +kernel⟩
private def S501 : PLift (segQ (gBB 0) 1 2196145993 910444032000 455343134337 1581 3001 = true) := ⟨by decide +kernel⟩
private def S502 : PLift (segQ (gBB 0) 1 2196145993 910444032000 455343134337 1421 159 = true) := ⟨by decide +kernel⟩
private lemma O503 : gBB 1 159 2196145993 910444032000 455343134337 = true :=
  gBB_succ (k := 0) (qsg 1421 98579 159 S502.down (qsg 1581 96998 3001 S501.down (qsg 678 96320 6163 S500.down T499.down)))

private def H504 : PLift ((gtest 142945475328000 71488872090909 || gBB 1 159 13988191 142945475328000 71488872090909) = true) := ⟨by decide +kernel⟩
private def H505 : PLift ((gtest 22442445388800000 11223752918272713 || gBB 1 159 89096 22442445388800000 11223752918272713) = true) := ⟨by decide +kernel⟩
private def E506 : PLift (eloop (gBB 1) 2 157 344794920930 5762304000 2900274741 97 607573201 611467901 = true) := ⟨by decide +kernel⟩
private def T507 : PLift (qloop (gBB 0) 1 98078 4009 2115306263 945017856000 472744782783 = true) := ⟨by decide +kernel⟩
private def S508 : PLift (segQ (gBB 0) 1 2115306263 945017856000 472744782783 496 3017 = true) := ⟨by decide +kernel⟩
private def S509 : PLift (segQ (gBB 0) 1 2115306263 945017856000 472744782783 1426 165 = true) := ⟨by decide +kernel⟩
private lemma O510 : gBB 1 165 2115306263 945017856000 472744782783 = true :=
  gBB_succ (k := 0) (qsg 1426 98574 165 S509.down (qsg 496 98078 3017 S508.down T507.down))

private def H511 : PLift ((gtest 154043672832000 77057399593629 || gBB 1 165 12977339 154043672832000 77057399593629) = true) := ⟨by decide +kernel⟩
private def H512 : PLift ((gtest 25109124433920000 12560356133761527 || gBB 1 165 79615 25109124433920000 12560356133761527) = true) := ⟨by decide +kernel⟩
private def E513 : PLift (eloop (gBB 1) 2 163 344794920930 5762304000 2900274741 97 705911761 710269241 = true) := ⟨by decide +kernel⟩
private def H514 : PLift ((gtest 968067072000 484345881747 || gBB 1 169 2064640245 968067072000 484345881747) = true) := ⟨by decide +kernel⟩
private def T515 : PLift (qloop (gBB 0) 1 98443 3283 12363115 161672963328000 80885762251749 = true) := ⟨by decide +kernel⟩
private def S516 : PLift (segQ (gBB 0) 1 12363115 161672963328000 80885762251749 1557 169 = true) := ⟨by decide +kernel⟩
private lemma O517 : gBB 1 169 12363115 161672963328000 80885762251749 = true :=
  gBB_succ (k := 0) (qsg 1557 98443 169 S516.down T515.down)

private def H518 : PLift ((gtest 26999390638080000 13507922296042083 || gBB 1 169 74030 26999390638080000 13507922296042083) = true) := ⟨by decide +kernel⟩
private def E519 : PLift (eloop (gBB 1) 2 167 344794920930 5762304000 2900274741 97 777796321 782481841 = true) := ⟨by decide +kernel⟩
private def T520 : PLift (qloop (gBB 1) 2 99804 453 344794920930 5762304000 2900274741 = true) := ⟨by decide +kernel⟩
private def S521 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 35 383 = true) := ⟨by decide +kernel⟩
private def S522 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 51 281 = true) := ⟨by decide +kernel⟩
private def S523 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 15 251 = true) := ⟨by decide +kernel⟩
private def S524 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 12 227 = true) := ⟨by decide +kernel⟩
private def S525 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 14 199 = true) := ⟨by decide +kernel⟩
private def S526 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 3 193 = true) := ⟨by decide +kernel⟩
private def S527 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 12 169 = true) := ⟨by decide +kernel⟩
private def S528 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 1 165 = true) := ⟨by decide +kernel⟩
private def S529 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 2 159 = true) := ⟨by decide +kernel⟩
private def S530 : PLift (segQ (gBB 1) 2 344794920930 5762304000 2900274741 48 61 = true) := ⟨by decide +kernel⟩
private lemma O531 : gBB 2 61 344794920930 5762304000 2900274741 = true :=
  gBB_succ (k := 1) (qsg 48 99952 61 S530.down (qsg 1 99951 157 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (q := 157) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 910444032000 455343134337) O503) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 98) (pw := 24649) (s := 24807) H504.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 97) (pw := 3869893) (s := 3894700) H505.down E506.down)))) (qsg 2 99949 159 S529.down (qsg 1 99948 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 945017856000 472744782783) O510) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 98) (pw := 26569) (s := 26733) H511.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 97) (pw := 4330747) (s := 4357480) H512.down E513.down)))) (qsg 1 99947 165 S528.down (qsg 1 99946 167 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (q := 167) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 167) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 99) (pw := 167) (s := 168) H514.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 167) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 98) (pw := 27889) (s := 28057) (rec_ok (a := gtest 161672963328000 80885762251749) O517) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 167) (cap := 344794920930) (num := 5762304000) (den := 2900274741) (n := 97) (pw := 4657463) (s := 4685520) H518.down E519.down)))) (qsg 12 99934 169 S527.down (qsg 3 99931 193 S526.down (qsg 14 99917 199 S525.down (qsg 12 99905 227 S524.down (qsg 15 99890 251 S523.down (qsg 51 99839 281 S522.down (qsg 35 99804 383 S521.down T520.down)))))))))))))

private def T532 : PLift (qloop (gBB 0) 1 97088 5989 35852648 55771803801600 27891942184197 = true) := ⟨by decide +kernel⟩
private def S533 : PLift (segQ (gBB 0) 1 35852648 55771803801600 27891942184197 1365 3259 = true) := ⟨by decide +kernel⟩
private def S534 : PLift (segQ (gBB 0) 1 35852648 55771803801600 27891942184197 1547 165 = true) := ⟨by decide +kernel⟩
private lemma O535 : gBB 1 165 35852648 55771803801600 27891942184197 = true :=
  gBB_succ (k := 0) (qsg 1547 98453 165 S534.down (qsg 1365 97088 3259 S533.down T532.down))

private def H536 : PLift ((gtest 9091144091635200 4546386576024111 || gBB 1 165 219954 9091144091635200 4546386576024111) = true) := ⟨by decide +kernel⟩
private def E537 : PLift (eloop (gBB 1) 2 163 5843981710 340071974400 171116209719 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T538 : PLift (qloop (gBB 0) 1 98330 3515 33780241 59172523545600 29603104281387 = true) := ⟨by decide +kernel⟩
private def S539 : PLift (segQ (gBB 0) 1 33780241 59172523545600 29603104281387 121 3273 = true) := ⟨by decide +kernel⟩
private def S540 : PLift (segQ (gBB 0) 1 33780241 59172523545600 29603104281387 1549 175 = true) := ⟨by decide +kernel⟩
private lemma O541 : gBB 1 175 33780241 59172523545600 29603104281387 = true :=
  gBB_succ (k := 0) (qsg 1549 98451 175 S540.down (qsg 121 98330 3273 S539.down T538.down))

private def H542 : PLift ((gtest 10237186645363200 5121337040679951 || gBB 1 175 195261 10237186645363200 5121337040679951) = true) := ⟨by decide +kernel⟩
private def E543 : PLift (eloop (gBB 1) 2 173 5843981710 340071974400 171116209719 98 5177717 5207820 = true) := ⟨by decide +kernel⟩
private def T544 : PLift (qloop (gBB 1) 2 99794 473 5843981710 340071974400 171116209719 = true) := ⟨by decide +kernel⟩
private def S545 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 38 397 = true) := ⟨by decide +kernel⟩
private def S546 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 57 283 = true) := ⟨by decide +kernel⟩
private def S547 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 10 263 = true) := ⟨by decide +kernel⟩
private def S548 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 12 239 = true) := ⟨by decide +kernel⟩
private def S549 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 14 211 = true) := ⟨by decide +kernel⟩
private def S550 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 6 199 = true) := ⟨by decide +kernel⟩
private def S551 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 3 193 = true) := ⟨by decide +kernel⟩
private def S552 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 9 175 = true) := ⟨by decide +kernel⟩
private def S553 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 4 165 = true) := ⟨by decide +kernel⟩
private def S554 : PLift (segQ (gBB 1) 2 5843981710 340071974400 171116209719 51 61 = true) := ⟨by decide +kernel⟩
private lemma O555 : gBB 2 61 5843981710 340071974400 171116209719 = true :=
  gBB_succ (k := 1) (qsg 51 99949 61 S554.down (qsg 1 99948 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 5843981710) (num := 340071974400) (den := 171116209719) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 5843981710) (num := 340071974400) (den := 171116209719) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 55771803801600 27891942184197) O535) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 5843981710) (num := 340071974400) (den := 171116209719) (n := 98) (pw := 26569) (s := 26733) H536.down E537.down))) (qsg 4 99944 165 S553.down (qsg 1 99943 173 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 5843981710) (num := 340071974400) (den := 171116209719) (q := 173) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 173) (cap := 5843981710) (num := 340071974400) (den := 171116209719) (n := 99) (pw := 173) (s := 174) (rec_ok (a := gtest 59172523545600 29603104281387) O541) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 173) (cap := 5843981710) (num := 340071974400) (den := 171116209719) (n := 98) (pw := 29929) (s := 30103) H542.down E543.down))) (qsg 9 99934 175 S552.down (qsg 3 99931 193 S551.down (qsg 6 99925 199 S550.down (qsg 14 99911 211 S549.down (qsg 12 99899 239 S548.down (qsg 10 99889 263 S547.down (qsg 57 99832 283 S546.down (qsg 38 99794 397 S545.down T544.down))))))))))))

private def T556 : PLift (qloop (gBB 1) 2 99799 463 99050537 20064342528000 10095856373421 = true) := ⟨by decide +kernel⟩
private def S557 : PLift (segQ (gBB 1) 2 99050537 20064342528000 10095856373421 50 363 = true) := ⟨by decide +kernel⟩
private def S558 : PLift (segQ (gBB 1) 2 99050537 20064342528000 10095856373421 67 229 = true) := ⟨by decide +kernel⟩
private def S559 : PLift (segQ (gBB 1) 2 99050537 20064342528000 10095856373421 84 61 = true) := ⟨by decide +kernel⟩
private lemma O560 : gBB 2 61 99050537 20064342528000 10095856373421 = true :=
  gBB_succ (k := 1) (qsg 84 99916 61 S559.down (qsg 67 99849 229 S558.down (qsg 50 99799 363 S557.down T556.down)))

private def C561 : PLift (caseOK 7 2 59 4 = true) := ⟨by decide +kernel⟩
private def C562 : PLift (caseOK 7 2 59 5 = true) := ⟨by decide +kernel⟩
private def C563 : PLift (caseOK 7 2 59 6 = true) := ⟨by decide +kernel⟩
private def C564 : PLift (caseOK 7 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH565 : qsR 7 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O531)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O555)
    · exact (caseOK_of (q := 59) (e := 3) (by norm_num [PF]) O560)
    · exact C561.down
    · exact C562.down
    · exact C563.down
    · exact C564.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 7 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS566 : PLift (qsR 7 2 61 3 = true) := ⟨by decide +kernel⟩
private def T567 : PLift (qloop (gBB 0) 1 98756 2617 2390751008 835918233600 418278606291 = true) := ⟨by decide +kernel⟩
private def S568 : PLift (segQ (gBB 0) 1 2390751008 835918233600 418278606291 1244 129 = true) := ⟨by decide +kernel⟩
private lemma O569 : gBB 1 129 2390751008 835918233600 418278606291 = true :=
  gBB_succ (k := 0) (qsg 1244 98756 129 S568.down T567.down)

private def T570 : PLift (qloop (gBB 0) 1 98641 2847 18824811 106168146278400 53121382998957 = true) := ⟨by decide +kernel⟩
private def S571 : PLift (segQ (gBB 0) 1 18824811 106168146278400 53121382998957 1359 129 = true) := ⟨by decide +kernel⟩
private lemma O572 : gBB 1 129 18824811 106168146278400 53121382998957 = true :=
  gBB_succ (k := 0) (qsg 1359 98641 129 S571.down T570.down)

private def H573 : PLift ((gtest 13483361107968000 6746415640867539 || gBB 1 129 148226 13483361107968000 6746415640867539) = true) := ⟨by decide +kernel⟩
private def E574 : PLift (eloop (gBB 1) 2 127 303625378132 6530611200 3293532333 97 260144641 262209281 = true) := ⟨by decide +kernel⟩
private def H575 : PLift ((gtest 862040678400 431452735623 || gBB 1 133 2317750978 862040678400 431452735623) = true) := ⟨by decide +kernel⟩
private def H576 : PLift ((gtest 112933859481600 56520308366613 || gBB 1 133 17692755 112933859481600 56520308366613) = true) := ⟨by decide +kernel⟩
private def H577 : PLift ((gtest 14794342122700800 7404160396026303 || gBB 1 133 135059 14794342122700800 7404160396026303) = true) := ⟨by decide +kernel⟩
private def E578 : PLift (eloop (gBB 1) 2 131 303625378132 6530611200 3293532333 97 294499921 296765305 = true) := ⟨by decide +kernel⟩
private def T579 : PLift (qloop (gBB 1) 2 99860 349 303625378132 6530611200 3293532333 = true) := ⟨by decide +kernel⟩
private def S580 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 39 271 = true) := ⟨by decide +kernel⟩
private def S581 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 21 229 = true) := ⟨by decide +kernel⟩
private def S582 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 18 193 = true) := ⟨by decide +kernel⟩
private def S583 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 10 173 = true) := ⟨by decide +kernel⟩
private def S584 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 5 163 = true) := ⟨by decide +kernel⟩
private def S585 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 3 157 = true) := ⟨by decide +kernel⟩
private def S586 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 4 149 = true) := ⟨by decide +kernel⟩
private def S587 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 8 133 = true) := ⟨by decide +kernel⟩
private def S588 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 1 129 = true) := ⟨by decide +kernel⟩
private def S589 : PLift (segQ (gBB 1) 2 303625378132 6530611200 3293532333 29 69 = true) := ⟨by decide +kernel⟩
private lemma O590 : gBB 2 69 303625378132 6530611200 3293532333 = true :=
  gBB_succ (k := 1) (qsg 29 99971 69 S589.down (qsg 1 99970 127 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 303625378132) (num := 6530611200) (den := 3293532333) (q := 127) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 303625378132) (num := 6530611200) (den := 3293532333) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 835918233600 418278606291) O569) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 303625378132) (num := 6530611200) (den := 3293532333) (n := 98) (pw := 16129) (s := 16257) (rec_ok (a := gtest 106168146278400 53121382998957) O572) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 303625378132) (num := 6530611200) (den := 3293532333) (n := 97) (pw := 2048383) (s := 2064640) H573.down E574.down)))) (qsg 1 99969 129 S588.down (qsg 1 99968 131 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 303625378132) (num := 6530611200) (den := 3293532333) (q := 131) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 303625378132) (num := 6530611200) (den := 3293532333) (n := 99) (pw := 131) (s := 132) H575.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 303625378132) (num := 6530611200) (den := 3293532333) (n := 98) (pw := 17161) (s := 17293) H576.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 303625378132) (num := 6530611200) (den := 3293532333) (n := 97) (pw := 2248091) (s := 2265384) H577.down E578.down)))) (qsg 8 99960 133 S587.down (qsg 4 99956 149 S586.down (qsg 3 99953 157 S585.down (qsg 5 99948 163 S584.down (qsg 10 99938 173 S583.down (qsg 18 99920 193 S582.down (qsg 21 99899 229 S581.down (qsg 39 99860 271 S580.down T579.down))))))))))))

private def C591 : PLift (caseOK 7 2 67 2 = true) := ⟨by decide +kernel⟩
private def T592 : PLift (qloop (gBB 1) 2 99856 357 67637642 29322444288000 14784666642837 = true) := ⟨by decide +kernel⟩
private def S593 : PLift (segQ (gBB 1) 2 67637642 29322444288000 14784666642837 38 281 = true) := ⟨by decide +kernel⟩
private def S594 : PLift (segQ (gBB 1) 2 67637642 29322444288000 14784666642837 41 199 = true) := ⟨by decide +kernel⟩
private def S595 : PLift (segQ (gBB 1) 2 67637642 29322444288000 14784666642837 21 157 = true) := ⟨by decide +kernel⟩
private def S596 : PLift (segQ (gBB 1) 2 67637642 29322444288000 14784666642837 44 69 = true) := ⟨by decide +kernel⟩
private lemma O597 : gBB 2 69 67637642 29322444288000 14784666642837 = true :=
  gBB_succ (k := 1) (qsg 44 99956 69 S596.down (qsg 21 99935 157 S595.down (qsg 41 99894 199 S594.down (qsg 38 99856 281 S593.down T592.down))))

private def C598 : PLift (caseOK 7 2 67 4 = true) := ⟨by decide +kernel⟩
private def C599 : PLift (caseOK 7 2 67 5 = true) := ⟨by decide +kernel⟩
private def C600 : PLift (caseOK 7 2 67 6 = true) := ⟨by decide +kernel⟩
private def C601 : PLift (caseOK 7 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH602 : qsR 7 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O590)
    · exact C591.down
    · exact (caseOK_of (q := 67) (e := 3) (by norm_num [PF]) O597)
    · exact C598.down
    · exact C599.down
    · exact C600.down
    · exact C601.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 7 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS603 : PLift (qsR 7 2 69 1 = true) := ⟨by decide +kernel⟩
private def C604 : PLift (caseOK 7 2 71 1 = true) := ⟨by decide +kernel⟩
private def T605 : PLift (qloop (gBB 0) 1 97013 6085 37022835 54014877312000 27010356977331 = true) := ⟨by decide +kernel⟩
private def S606 : PLift (segQ (gBB 0) 1 37022835 54014877312000 27010356977331 1449 3187 = true) := ⟨by decide +kernel⟩
private def S607 : PLift (segQ (gBB 0) 1 37022835 54014877312000 27010356977331 1538 111 = true) := ⟨by decide +kernel⟩
private lemma O608 : gBB 1 111 37022835 54014877312000 27010356977331 = true :=
  gBB_succ (k := 0) (qsg 1538 98462 111 S607.down (qsg 1449 97013 3187 S606.down T605.down))

private def H609 : PLift ((gtest 5888112671347200 2944128910529079 || gBB 1 111 339659 5888112671347200 2944128910529079) = true) := ⟨by decide +kernel⟩
private def E610 : PLift (eloop (gBB 1) 2 109 4035489056 491044339200 247801440159 98 1295029 1307020 = true) := ⟨by decide +kernel⟩
private def T611 : PLift (qloop (gBB 1) 2 99874 325 4035489056 491044339200 247801440159 = true) := ⟨by decide +kernel⟩
private def S612 : PLift (segQ (gBB 1) 2 4035489056 491044339200 247801440159 34 257 = true) := ⟨by decide +kernel⟩
private def S613 : PLift (segQ (gBB 1) 2 4035489056 491044339200 247801440159 38 181 = true) := ⟨by decide +kernel⟩
private def S614 : PLift (segQ (gBB 1) 2 4035489056 491044339200 247801440159 12 157 = true) := ⟨by decide +kernel⟩
private def S615 : PLift (segQ (gBB 1) 2 4035489056 491044339200 247801440159 10 137 = true) := ⟨by decide +kernel⟩
private def S616 : PLift (segQ (gBB 1) 2 4035489056 491044339200 247801440159 3 131 = true) := ⟨by decide +kernel⟩
private def S617 : PLift (segQ (gBB 1) 2 4035489056 491044339200 247801440159 10 111 = true) := ⟨by decide +kernel⟩
private def S618 : PLift (segQ (gBB 1) 2 4035489056 491044339200 247801440159 18 73 = true) := ⟨by decide +kernel⟩
private lemma O619 : gBB 2 73 4035489056 491044339200 247801440159 = true :=
  gBB_succ (k := 1) (qsg 18 99982 73 S618.down (qsg 1 99981 109 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 4035489056) (num := 491044339200) (den := 247801440159) (q := 109) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 4035489056) (num := 491044339200) (den := 247801440159) (n := 99) (pw := 109) (s := 110) (rec_ok (a := gtest 54014877312000 27010356977331) O608) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 109) (cap := 4035489056) (num := 491044339200) (den := 247801440159) (n := 98) (pw := 11881) (s := 11991) H609.down E610.down))) (qsg 10 99971 111 S617.down (qsg 3 99968 131 S616.down (qsg 10 99958 137 S615.down (qsg 12 99946 157 S614.down (qsg 38 99908 181 S613.down (qsg 34 99874 257 S612.down T611.down))))))))

private def C620 : PLift (caseOK 7 2 71 3 = true) := ⟨by decide +kernel⟩
private def C621 : PLift (caseOK 7 2 71 4 = true) := ⟨by decide +kernel⟩
private def C622 : PLift (caseOK 7 2 71 5 = true) := ⟨by decide +kernel⟩
private def C623 : PLift (caseOK 7 2 71 6 = true) := ⟨by decide +kernel⟩
private def C624 : PLift (caseOK 7 2 71 7 = true) := ⟨by decide +kernel⟩
private lemma QH625 : qsR 7 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 7 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C604.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O619)
    · exact C620.down
    · exact C621.down
    · exact C622.down
    · exact C623.down
    · exact C624.down
  show (smallDiv 71 || (List.range' 1 7).all (fun e => caseOK 7 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS626 : PLift (qsR 7 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS627 : PLift (qsR 7 2 573 250 = true) := ⟨by decide +kernel⟩
private def QS628 : PLift (qsR 7 2 1073 250 = true) := ⟨by decide +kernel⟩
private def QS629 : PLift (qsR 7 2 1573 250 = true) := ⟨by decide +kernel⟩
private def QS630 : PLift (qsR 7 2 2073 24 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 7 2 = true) := ⟨box_of XB497.down (qs_cut 1044 (qs_split 33 13 1031 QS498.down (qs_split 59 1 1030 QH565 (qs_split 61 3 1027 QS566.down (qs_split 67 1 1026 QH602 (qs_split 69 1 1025 QS603.down (qs_split 71 1 1024 QH625 (qs_split 73 250 774 QS626.down (qs_split 573 250 524 QS627.down (qs_split 1073 250 274 QS628.down (qs_split 1573 250 24 QS629.down QS630.down)))))))))) (by decide +kernel))⟩

private def XB631 : PLift (baseB 7 3 = true) := ⟨by decide +kernel⟩
private def QS632 : PLift (qsR 7 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS633 : PLift (qsR 7 3 533 250 = true) := ⟨by decide +kernel⟩
private def QS634 : PLift (qsR 7 3 1033 42 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 7 3 = true) := ⟨box_of XB631.down (qs_cut 542 (qs_split 33 250 292 QS632.down (qs_split 533 250 42 QS633.down QS634.down)) (by decide +kernel))⟩

private def XB635 : PLift (baseB 7 4 = true) := ⟨by decide +kernel⟩
private def QS636 : PLift (qsR 7 4 33 250 = true) := ⟨by decide +kernel⟩
private def QS637 : PLift (qsR 7 4 533 27 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 7 4 = true) := ⟨box_of XB635.down (qs_cut 277 (qs_split 33 250 27 QS636.down QS637.down) (by decide +kernel))⟩

private def X40 : PLift (boxOK 7 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 138 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 7 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 7 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 7 8 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def XB638 : PLift (baseB 8 1 = true) := ⟨by decide +kernel⟩
private def QS639 : PLift (qsR 8 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS640 : PLift (qsR 8 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS641 : PLift (qsR 8 1 1033 250 = true) := ⟨by decide +kernel⟩
private def QS642 : PLift (qsR 8 1 1533 250 = true) := ⟨by decide +kernel⟩
private def QS643 : PLift (qsR 8 1 2033 250 = true) := ⟨by decide +kernel⟩
private def QS644 : PLift (qsR 8 1 2533 250 = true) := ⟨by decide +kernel⟩
private def QS645 : PLift (qsR 8 1 3033 15 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 8 1 = true) := ⟨box_of XB638.down (qs_cut 1515 (qs_split 33 250 1265 QS639.down (qs_split 533 250 1015 QS640.down (qs_split 1033 250 765 QS641.down (qs_split 1533 250 515 QS642.down (qs_split 2033 250 265 QS643.down (qs_split 2533 250 15 QS644.down QS645.down)))))) (by decide +kernel))⟩

private def XB646 : PLift (baseB 8 2 = true) := ⟨by decide +kernel⟩
private def QS647 : PLift (qsR 8 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS648 : PLift (qsR 8 2 533 250 = true) := ⟨by decide +kernel⟩
private def QS649 : PLift (qsR 8 2 1033 250 = true) := ⟨by decide +kernel⟩
private def QS650 : PLift (qsR 8 2 1533 39 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 8 2 = true) := ⟨box_of XB646.down (qs_cut 789 (qs_split 33 250 539 QS647.down (qs_split 533 250 289 QS648.down (qs_split 1033 250 39 QS649.down QS650.down))) (by decide +kernel))⟩

private def XB651 : PLift (baseB 8 3 = true) := ⟨by decide +kernel⟩
private def QS652 : PLift (qsR 8 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS653 : PLift (qsR 8 3 533 157 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 8 3 = true) := ⟨box_of XB651.down (qs_cut 407 (qs_split 33 250 157 QS652.down QS653.down) (by decide +kernel))⟩

private def X47 : PLift (boxOK 8 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 206 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 8 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 100 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 8 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 8 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def XB654 : PLift (baseB 9 1 = true) := ⟨by decide +kernel⟩
private def QS655 : PLift (qsR 9 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS656 : PLift (qsR 9 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS657 : PLift (qsR 9 1 1033 250 = true) := ⟨by decide +kernel⟩
private def QS658 : PLift (qsR 9 1 1533 250 = true) := ⟨by decide +kernel⟩
private def QS659 : PLift (qsR 9 1 2033 147 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 9 1 = true) := ⟨box_of XB654.down (qs_cut 1147 (qs_split 33 250 897 QS655.down (qs_split 533 250 647 QS656.down (qs_split 1033 250 397 QS657.down (qs_split 1533 250 147 QS658.down QS659.down)))) (by decide +kernel))⟩

private def XB660 : PLift (baseB 9 2 = true) := ⟨by decide +kernel⟩
private def QS661 : PLift (qsR 9 2 33 13 = true) := ⟨by decide +kernel⟩
private def T662 : PLift (qloop (gBB 0) 1 92419 15321 244016221 8195106585600 4098088209033 = true) := ⟨by decide +kernel⟩
private def S663 : PLift (segQ (gBB 0) 1 244016221 8195106585600 4098088209033 1351 12619 = true) := ⟨by decide +kernel⟩
private def S664 : PLift (segQ (gBB 0) 1 244016221 8195106585600 4098088209033 1571 9477 = true) := ⟨by decide +kernel⟩
private def S665 : PLift (segQ (gBB 0) 1 244016221 8195106585600 4098088209033 1574 6329 = true) := ⟨by decide +kernel⟩
private def S666 : PLift (segQ (gBB 0) 1 244016221 8195106585600 4098088209033 1576 3177 = true) := ⟨by decide +kernel⟩
private def S667 : PLift (segQ (gBB 0) 1 244016221 8195106585600 4098088209033 1509 159 = true) := ⟨by decide +kernel⟩
private lemma O668 : gBB 1 159 244016221 8195106585600 4098088209033 = true :=
  gBB_succ (k := 0) (qsg 1509 98491 159 S667.down (qsg 1576 96915 3177 S666.down (qsg 1574 95341 6329 S665.down (qsg 1571 93770 9477 S664.down (qsg 1351 92419 12619 S663.down T662.down)))))

private def H669 : PLift ((gtest 1286683601702400 643399848818181 || gBB 1 159 1554243 1286683601702400 643399848818181) = true) := ⟨by decide +kernel⟩
private def E670 : PLift (eloop (gBB 1) 2 157 38310546770 51867763200 26102472669 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T671 : PLift (qloop (gBB 0) 1 97332 5501 235034029 8506313164800 4254703045047 = true) := ⟨by decide +kernel⟩
private def S672 : PLift (segQ (gBB 0) 1 235034029 8506313164800 4254703045047 1157 3187 = true) := ⟨by decide +kernel⟩
private def S673 : PLift (segQ (gBB 0) 1 235034029 8506313164800 4254703045047 1511 165 = true) := ⟨by decide +kernel⟩
private lemma O674 : gBB 1 165 235034029 8506313164800 4254703045047 = true :=
  gBB_succ (k := 0) (qsg 1511 98489 165 S673.down (qsg 1157 97332 3187 S672.down T671.down))

private def H675 : PLift ((gtest 1386580913625600 693516596342661 || gBB 1 165 1441926 1386580913625600 693516596342661) = true) := ⟨by decide +kernel⟩
private def E676 : PLift (eloop (gBB 1) 2 163 38310546770 51867763200 26102472669 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T677 : PLift (qloop (gBB 1) 2 99799 463 38310546770 51867763200 26102472669 = true) := ⟨by decide +kernel⟩
private def S678 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 40 383 = true) := ⟨by decide +kernel⟩
private def S679 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 51 281 = true) := ⟨by decide +kernel⟩
private def S680 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 15 251 = true) := ⟨by decide +kernel⟩
private def S681 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 12 227 = true) := ⟨by decide +kernel⟩
private def S682 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 14 199 = true) := ⟨by decide +kernel⟩
private def S683 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 3 193 = true) := ⟨by decide +kernel⟩
private def S684 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 14 165 = true) := ⟨by decide +kernel⟩
private def S685 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 2 159 = true) := ⟨by decide +kernel⟩
private def S686 : PLift (segQ (gBB 1) 2 38310546770 51867763200 26102472669 48 61 = true) := ⟨by decide +kernel⟩
private lemma O687 : gBB 2 61 38310546770 51867763200 26102472669 = true :=
  gBB_succ (k := 1) (qsg 48 99952 61 S686.down (qsg 1 99951 157 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 38310546770) (num := 51867763200) (den := 26102472669) (q := 157) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 38310546770) (num := 51867763200) (den := 26102472669) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 8195106585600 4098088209033) O668) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 38310546770) (num := 51867763200) (den := 26102472669) (n := 98) (pw := 24649) (s := 24807) H669.down E670.down))) (qsg 2 99949 159 S685.down (qsg 1 99948 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 38310546770) (num := 51867763200) (den := 26102472669) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 38310546770) (num := 51867763200) (den := 26102472669) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 8506313164800 4254703045047) O674) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 38310546770) (num := 51867763200) (den := 26102472669) (n := 98) (pw := 26569) (s := 26733) H675.down E676.down))) (qsg 14 99934 165 S684.down (qsg 3 99931 193 S683.down (qsg 14 99917 199 S682.down (qsg 12 99905 227 S681.down (qsg 15 99890 251 S680.down (qsg 51 99839 281 S679.down (qsg 40 99799 383 S678.down T677.down)))))))))))

private def T688 : PLift (qloop (gBB 1) 2 99789 483 649331301 3061062491520 1540045887471 = true) := ⟨by decide +kernel⟩
private def S689 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 50 383 = true) := ⟨by decide +kernel⟩
private def S690 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 50 283 = true) := ⟨by decide +kernel⟩
private def S691 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 10 263 = true) := ⟨by decide +kernel⟩
private def S692 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 12 239 = true) := ⟨by decide +kernel⟩
private def S693 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 14 211 = true) := ⟨by decide +kernel⟩
private def S694 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 6 199 = true) := ⟨by decide +kernel⟩
private def S695 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 3 193 = true) := ⟨by decide +kernel⟩
private def S696 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 1 191 = true) := ⟨by decide +kernel⟩
private def S697 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 9 173 = true) := ⟨by decide +kernel⟩
private def S698 : PLift (segQ (gBB 1) 2 649331301 3061062491520 1540045887471 56 61 = true) := ⟨by decide +kernel⟩
private lemma O699 : gBB 2 61 649331301 3061062491520 1540045887471 = true :=
  gBB_succ (k := 1) (qsg 56 99944 61 S698.down (qsg 9 99935 173 S697.down (qsg 1 99934 191 S696.down (qsg 3 99931 193 S695.down (qsg 6 99925 199 S694.down (qsg 14 99911 211 S693.down (qsg 12 99899 239 S692.down (qsg 10 99889 263 S691.down (qsg 50 99839 283 S690.down (qsg 50 99789 383 S689.down T688.down))))))))))

private def C700 : PLift (caseOK 9 2 59 3 = true) := ⟨by decide +kernel⟩
private def C701 : PLift (caseOK 9 2 59 4 = true) := ⟨by decide +kernel⟩
private def C702 : PLift (caseOK 9 2 59 5 = true) := ⟨by decide +kernel⟩
private def C703 : PLift (caseOK 9 2 59 6 = true) := ⟨by decide +kernel⟩
private def C704 : PLift (caseOK 9 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH705 : qsR 9 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 9 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O687)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O699)
    · exact C700.down
    · exact C701.down
    · exact C702.down
    · exact C703.down
    · exact C704.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 9 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS706 : PLift (qsR 9 2 61 3 = true) := ⟨by decide +kernel⟩
private def T707 : PLift (qloop (gBB 0) 1 98473 3183 265639000 7524283514880 3764507456619 = true) := ⟨by decide +kernel⟩
private def S708 : PLift (segQ (gBB 0) 1 265639000 7524283514880 3764507456619 28 3127 = true) := ⟨by decide +kernel⟩
private def S709 : PLift (segQ (gBB 0) 1 265639000 7524283514880 3764507456619 1499 129 = true) := ⟨by decide +kernel⟩
private lemma O710 : gBB 1 129 265639000 7524283514880 3764507456619 = true :=
  gBB_succ (k := 0) (qsg 1499 98501 129 S709.down (qsg 28 98473 3127 S708.down T707.down))

private def H711 : PLift ((gtest 955642789854720 478092446990613 || gBB 1 129 2091645 955642789854720 478092446990613) = true) := ⟨by decide +kernel⟩
private def H712 : PLift ((gtest 121366693095014400 60717740767807851 || gBB 1 129 16469 121366693095014400 60717740767807851) = true) := ⟨by decide +kernel⟩
private def E713 : PLift (eloop (gBB 1) 2 127 33736153125 58783464960 29641790997 97 260144641 262209281 = true) := ⟨by decide +kernel⟩
private def H714 : PLift ((gtest 7759417374720 3883074620607 || gBB 1 133 257527886 7759417374720 3883074620607) = true) := ⟨by decide +kernel⟩
private def H715 : PLift ((gtest 1016542459553280 508682775299517 || gBB 1 133 1965861 1016542459553280 508682775299517) = true) := ⟨by decide +kernel⟩
private def E716 : PLift (eloop (gBB 1) 2 131 33736153125 58783464960 29641790997 98 2248091 2265384 = true) := ⟨by decide +kernel⟩
private def T717 : PLift (qloop (gBB 1) 2 99858 353 33736153125 58783464960 29641790997 = true) := ⟨by decide +kernel⟩
private def S718 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 48 257 = true) := ⟨by decide +kernel⟩
private def S719 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 15 227 = true) := ⟨by decide +kernel⟩
private def S720 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 17 193 = true) := ⟨by decide +kernel⟩
private def S721 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 10 173 = true) := ⟨by decide +kernel⟩
private def S722 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 5 163 = true) := ⟨by decide +kernel⟩
private def S723 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 3 157 = true) := ⟨by decide +kernel⟩
private def S724 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 4 149 = true) := ⟨by decide +kernel⟩
private def S725 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 8 133 = true) := ⟨by decide +kernel⟩
private def S726 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 1 129 = true) := ⟨by decide +kernel⟩
private def S727 : PLift (segQ (gBB 1) 2 33736153125 58783464960 29641790997 29 69 = true) := ⟨by decide +kernel⟩
private lemma O728 : gBB 2 69 33736153125 58783464960 29641790997 = true :=
  gBB_succ (k := 1) (qsg 29 99971 69 S727.down (qsg 1 99970 127 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 33736153125) (num := 58783464960) (den := 29641790997) (q := 127) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 33736153125) (num := 58783464960) (den := 29641790997) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 7524283514880 3764507456619) O710) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 33736153125) (num := 58783464960) (den := 29641790997) (n := 98) (pw := 16129) (s := 16257) H711.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 33736153125) (num := 58783464960) (den := 29641790997) (n := 97) (pw := 2048383) (s := 2064640) H712.down E713.down)))) (qsg 1 99969 129 S726.down (qsg 1 99968 131 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 33736153125) (num := 58783464960) (den := 29641790997) (q := 131) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 33736153125) (num := 58783464960) (den := 29641790997) (n := 99) (pw := 131) (s := 132) H714.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 33736153125) (num := 58783464960) (den := 29641790997) (n := 98) (pw := 17161) (s := 17293) H715.down E716.down))) (qsg 8 99960 133 S725.down (qsg 4 99956 149 S724.down (qsg 3 99953 157 S723.down (qsg 5 99948 163 S722.down (qsg 10 99938 173 S721.down (qsg 17 99921 193 S720.down (qsg 15 99906 227 S719.down (qsg 48 99858 257 S718.down T717.down))))))))))))

private def C729 : PLift (caseOK 9 2 67 2 = true) := ⟨by decide +kernel⟩
private def C730 : PLift (caseOK 9 2 67 3 = true) := ⟨by decide +kernel⟩
private def C731 : PLift (caseOK 9 2 67 4 = true) := ⟨by decide +kernel⟩
private def C732 : PLift (caseOK 9 2 67 5 = true) := ⟨by decide +kernel⟩
private def C733 : PLift (caseOK 9 2 67 6 = true) := ⟨by decide +kernel⟩
private def C734 : PLift (caseOK 9 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH735 : qsR 9 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 9 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O728)
    · exact C729.down
    · exact C730.down
    · exact C731.down
    · exact C732.down
    · exact C733.down
    · exact C734.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 9 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS736 : PLift (qsR 9 2 69 1 = true) := ⟨by decide +kernel⟩
private def C737 : PLift (caseOK 9 2 71 1 = true) := ⟨by decide +kernel⟩
private def T738 : PLift (qloop (gBB 1) 2 99872 329 448387672 4419997887360 2230212961431 = true) := ⟨by decide +kernel⟩
private def S739 : PLift (segQ (gBB 1) 2 448387672 4419997887360 2230212961431 24 281 = true) := ⟨by decide +kernel⟩
private def S740 : PLift (segQ (gBB 1) 2 448387672 4419997887360 2230212961431 45 191 = true) := ⟨by decide +kernel⟩
private def S741 : PLift (segQ (gBB 1) 2 448387672 4419997887360 2230212961431 21 149 = true) := ⟨by decide +kernel⟩
private def S742 : PLift (segQ (gBB 1) 2 448387672 4419997887360 2230212961431 9 131 = true) := ⟨by decide +kernel⟩
private def S743 : PLift (segQ (gBB 1) 2 448387672 4419997887360 2230212961431 29 73 = true) := ⟨by decide +kernel⟩
private lemma O744 : gBB 2 73 448387672 4419997887360 2230212961431 = true :=
  gBB_succ (k := 1) (qsg 29 99971 73 S743.down (qsg 9 99962 131 S742.down (qsg 21 99941 149 S741.down (qsg 45 99896 191 S740.down (qsg 24 99872 281 S739.down T738.down)))))

private def C745 : PLift (caseOK 9 2 71 3 = true) := ⟨by decide +kernel⟩
private def C746 : PLift (caseOK 9 2 71 4 = true) := ⟨by decide +kernel⟩
private def C747 : PLift (caseOK 9 2 71 5 = true) := ⟨by decide +kernel⟩
private def C748 : PLift (caseOK 9 2 71 6 = true) := ⟨by decide +kernel⟩
private def C749 : PLift (caseOK 9 2 71 7 = true) := ⟨by decide +kernel⟩
private lemma QH750 : qsR 9 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 9 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C737.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O744)
    · exact C745.down
    · exact C746.down
    · exact C747.down
    · exact C748.down
    · exact C749.down
  show (smallDiv 71 || (List.range' 1 7).all (fun e => caseOK 9 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS751 : PLift (qsR 9 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS752 : PLift (qsR 9 2 573 250 = true) := ⟨by decide +kernel⟩
private def QS753 : PLift (qsR 9 2 1073 76 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 9 2 = true) := ⟨box_of XB660.down (qs_cut 596 (qs_split 33 13 583 QS661.down (qs_split 59 1 582 QH705 (qs_split 61 3 579 QS706.down (qs_split 67 1 578 QH735 (qs_split 69 1 577 QS736.down (qs_split 71 1 576 QH750 (qs_split 73 250 326 QS751.down (qs_split 573 250 76 QS752.down QS753.down)))))))) (by decide +kernel))⟩

private def XB754 : PLift (baseB 9 3 = true) := ⟨by decide +kernel⟩
private def QS755 : PLift (qsR 9 3 33 250 = true) := ⟨by decide +kernel⟩
private def QS756 : PLift (qsR 9 3 533 55 = true) := ⟨by decide +kernel⟩
private def X53 : PLift (boxOK 9 3 = true) := ⟨box_of XB754.down (qs_cut 305 (qs_split 33 250 55 QS755.down QS756.down) (by decide +kernel))⟩

private def X54 : PLift (boxOK 9 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 153 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 9 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 9 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 9 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def XB757 : PLift (baseB 10 1 = true) := ⟨by decide +kernel⟩
private def QS758 : PLift (qsR 10 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS759 : PLift (qsR 10 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS760 : PLift (qsR 10 1 1033 250 = true) := ⟨by decide +kernel⟩
private def QS761 : PLift (qsR 10 1 1533 117 = true) := ⟨by decide +kernel⟩
private def X58 : PLift (boxOK 10 1 = true) := ⟨box_of XB757.down (qs_cut 867 (qs_split 33 250 617 QS758.down (qs_split 533 250 367 QS759.down (qs_split 1033 250 117 QS760.down QS761.down))) (by decide +kernel))⟩

private def XB762 : PLift (baseB 10 2 = true) := ⟨by decide +kernel⟩
private def QS763 : PLift (qsR 10 2 33 13 = true) := ⟨by decide +kernel⟩
private def T764 : PLift (qloop (gBB 0) 1 95570 9019 81338740 24585597331200 12294264627099 = true) := ⟨by decide +kernel⟩
private def S765 : PLift (segQ (gBB 0) 1 81338740 24585597331200 12294264627099 1323 6373 = true) := ⟨by decide +kernel⟩
private def S766 : PLift (segQ (gBB 0) 1 81338740 24585597331200 12294264627099 1575 3223 = true) := ⟨by decide +kernel⟩
private def S767 : PLift (segQ (gBB 0) 1 81338740 24585597331200 12294264627099 1532 159 = true) := ⟨by decide +kernel⟩
private lemma O768 : gBB 1 159 81338740 24585597331200 12294264627099 = true :=
  gBB_succ (k := 0) (qsg 1532 98468 159 S767.down (qsg 1575 96893 3223 S766.down (qsg 1323 95570 6373 S765.down T764.down)))

private def H769 : PLift ((gtest 3860094386044800 1930199546454543 || gBB 1 159 518081 3860094386044800 1930199546454543) = true) := ⟨by decide +kernel⟩
private def E770 : PLift (eloop (gBB 1) 2 157 12770182256 155605046400 78307418007 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T771 : PLift (qloop (gBB 0) 1 97243 5679 78344676 25519227609600 12764109135141 = true) := ⟨by decide +kernel⟩
private def S772 : PLift (segQ (gBB 0) 1 78344676 25519227609600 12764109135141 1223 3233 = true) := ⟨by decide +kernel⟩
private def S773 : PLift (segQ (gBB 0) 1 78344676 25519227609600 12764109135141 1534 165 = true) := ⟨by decide +kernel⟩
private lemma O774 : gBB 1 165 78344676 25519227609600 12764109135141 = true :=
  gBB_succ (k := 0) (qsg 1534 98466 165 S773.down (qsg 1223 97243 3233 S772.down T771.down))

private def H775 : PLift ((gtest 4159789705411200 2080549789027983 || gBB 1 165 480642 4159789705411200 2080549789027983) = true) := ⟨by decide +kernel⟩
private def E776 : PLift (eloop (gBB 1) 2 163 12770182256 155605046400 78307418007 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T777 : PLift (qloop (gBB 1) 2 99799 463 12770182256 155605046400 78307418007 = true) := ⟨by decide +kernel⟩
private def S778 : PLift (segQ (gBB 1) 2 12770182256 155605046400 78307418007 45 373 = true) := ⟨by decide +kernel⟩
private def S779 : PLift (segQ (gBB 1) 2 12770182256 155605046400 78307418007 51 271 = true) := ⟨by decide +kernel⟩
private def S780 : PLift (segQ (gBB 1) 2 12770182256 155605046400 78307418007 22 227 = true) := ⟨by decide +kernel⟩
private def S781 : PLift (segQ (gBB 1) 2 12770182256 155605046400 78307418007 14 199 = true) := ⟨by decide +kernel⟩
private def S782 : PLift (segQ (gBB 1) 2 12770182256 155605046400 78307418007 17 165 = true) := ⟨by decide +kernel⟩
private def S783 : PLift (segQ (gBB 1) 2 12770182256 155605046400 78307418007 2 159 = true) := ⟨by decide +kernel⟩
private def S784 : PLift (segQ (gBB 1) 2 12770182256 155605046400 78307418007 48 61 = true) := ⟨by decide +kernel⟩
private lemma O785 : gBB 2 61 12770182256 155605046400 78307418007 = true :=
  gBB_succ (k := 1) (qsg 48 99952 61 S784.down (qsg 1 99951 157 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 12770182256) (num := 155605046400) (den := 78307418007) (q := 157) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 12770182256) (num := 155605046400) (den := 78307418007) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 24585597331200 12294264627099) O768) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 12770182256) (num := 155605046400) (den := 78307418007) (n := 98) (pw := 24649) (s := 24807) H769.down E770.down))) (qsg 2 99949 159 S783.down (qsg 1 99948 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 12770182256) (num := 155605046400) (den := 78307418007) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 12770182256) (num := 155605046400) (den := 78307418007) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 25519227609600 12764109135141) O774) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 12770182256) (num := 155605046400) (den := 78307418007) (n := 98) (pw := 26569) (s := 26733) H775.down E776.down))) (qsg 17 99931 165 S782.down (qsg 14 99917 199 S781.down (qsg 22 99895 227 S780.down (qsg 51 99844 271 S779.down (qsg 45 99799 373 S778.down T777.down)))))))))

private def T786 : PLift (qloop (gBB 1) 2 99788 485 216443767 9183291155040 4620137662413 = true) := ⟨by decide +kernel⟩
private def S787 : PLift (segQ (gBB 1) 2 216443767 9183291155040 4620137662413 59 367 = true) := ⟨by decide +kernel⟩
private def S788 : PLift (segQ (gBB 1) 2 216443767 9183291155040 4620137662413 43 281 = true) := ⟨by decide +kernel⟩
private def S789 : PLift (segQ (gBB 1) 2 216443767 9183291155040 4620137662413 12 257 = true) := ⟨by decide +kernel⟩
private def S790 : PLift (segQ (gBB 1) 2 216443767 9183291155040 4620137662413 14 229 = true) := ⟨by decide +kernel⟩
private def S791 : PLift (segQ (gBB 1) 2 216443767 9183291155040 4620137662413 15 199 = true) := ⟨by decide +kernel⟩
private def S792 : PLift (segQ (gBB 1) 2 216443767 9183291155040 4620137662413 4 191 = true) := ⟨by decide +kernel⟩
private def S793 : PLift (segQ (gBB 1) 2 216443767 9183291155040 4620137662413 65 61 = true) := ⟨by decide +kernel⟩
private lemma O794 : gBB 2 61 216443767 9183291155040 4620137662413 = true :=
  gBB_succ (k := 1) (qsg 65 99935 61 S793.down (qsg 4 99931 191 S792.down (qsg 15 99916 199 S791.down (qsg 14 99902 229 S790.down (qsg 12 99890 257 S789.down (qsg 43 99847 281 S788.down (qsg 59 99788 367 S787.down T786.down)))))))

private def C795 : PLift (caseOK 10 2 59 3 = true) := ⟨by decide +kernel⟩
private def C796 : PLift (caseOK 10 2 59 4 = true) := ⟨by decide +kernel⟩
private def C797 : PLift (caseOK 10 2 59 5 = true) := ⟨by decide +kernel⟩
private def C798 : PLift (caseOK 10 2 59 6 = true) := ⟨by decide +kernel⟩
private def C799 : PLift (caseOK 10 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH800 : qsR 10 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 10 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O785)
    · exact (caseOK_of (q := 59) (e := 2) (by norm_num [PF]) O794)
    · exact C795.down
    · exact C796.down
    · exact C797.down
    · exact C798.down
    · exact C799.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 10 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS801 : PLift (qsR 10 2 61 3 = true) := ⟨by decide +kernel⟩
private def T802 : PLift (qloop (gBB 0) 1 98444 3241 88546333 22573105397760 11293522369857 = true) := ⟨by decide +kernel⟩
private def S803 : PLift (segQ (gBB 0) 1 88546333 22573105397760 11293522369857 31 3179 = true) := ⟨by decide +kernel⟩
private def S804 : PLift (segQ (gBB 0) 1 88546333 22573105397760 11293522369857 1525 129 = true) := ⟨by decide +kernel⟩
private lemma O805 : gBB 1 129 88546333 22573105397760 11293522369857 = true :=
  gBB_succ (k := 0) (qsg 1525 98475 129 S804.down (qsg 31 98444 3179 S803.down T802.down))

private def H806 : PLift ((gtest 2866960737901440 1434277340971839 || gBB 1 129 697215 2866960737901440 1434277340971839) = true) := ⟨by decide +kernel⟩
private def E807 : PLift (eloop (gBB 1) 2 127 11245384375 176352385920 88925372991 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def H808 : PLift ((gtest 23278514941440 11649223861821 || gBB 1 133 85842628 23278514941440 11649223861821) = true) := ⟨by decide +kernel⟩
private def H809 : PLift ((gtest 3049661809714560 1526048325898551 || gBB 1 133 655287 3049661809714560 1526048325898551) = true) := ⟨by decide +kernel⟩
private def E810 : PLift (eloop (gBB 1) 2 131 11245384375 176352385920 88925372991 98 2248091 2265384 = true) := ⟨by decide +kernel⟩
private def T811 : PLift (qloop (gBB 1) 2 99857 355 11245384375 176352385920 88925372991 = true) := ⟨by decide +kernel⟩
private def S812 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 49 257 = true) := ⟨by decide +kernel⟩
private def S813 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 17 223 = true) := ⟨by decide +kernel⟩
private def S814 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 16 191 = true) := ⟨by decide +kernel⟩
private def S815 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 12 167 = true) := ⟨by decide +kernel⟩
private def S816 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 5 157 = true) := ⟨by decide +kernel⟩
private def S817 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 4 149 = true) := ⟨by decide +kernel⟩
private def S818 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 8 133 = true) := ⟨by decide +kernel⟩
private def S819 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 1 129 = true) := ⟨by decide +kernel⟩
private def S820 : PLift (segQ (gBB 1) 2 11245384375 176352385920 88925372991 29 69 = true) := ⟨by decide +kernel⟩
private lemma O821 : gBB 2 69 11245384375 176352385920 88925372991 = true :=
  gBB_succ (k := 1) (qsg 29 99971 69 S820.down (qsg 1 99970 127 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 11245384375) (num := 176352385920) (den := 88925372991) (q := 127) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 11245384375) (num := 176352385920) (den := 88925372991) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 22573105397760 11293522369857) O805) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 11245384375) (num := 176352385920) (den := 88925372991) (n := 98) (pw := 16129) (s := 16257) H806.down E807.down))) (qsg 1 99969 129 S819.down (qsg 1 99968 131 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 11245384375) (num := 176352385920) (den := 88925372991) (q := 131) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 11245384375) (num := 176352385920) (den := 88925372991) (n := 99) (pw := 131) (s := 132) H808.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 131) (cap := 11245384375) (num := 176352385920) (den := 88925372991) (n := 98) (pw := 17161) (s := 17293) H809.down E810.down))) (qsg 8 99960 133 S818.down (qsg 4 99956 149 S817.down (qsg 5 99951 157 S816.down (qsg 12 99939 167 S815.down (qsg 16 99923 191 S814.down (qsg 17 99906 223 S813.down (qsg 49 99857 257 S812.down T811.down)))))))))))

private def C822 : PLift (caseOK 10 2 67 2 = true) := ⟨by decide +kernel⟩
private def C823 : PLift (caseOK 10 2 67 3 = true) := ⟨by decide +kernel⟩
private def C824 : PLift (caseOK 10 2 67 4 = true) := ⟨by decide +kernel⟩
private def C825 : PLift (caseOK 10 2 67 5 = true) := ⟨by decide +kernel⟩
private def C826 : PLift (caseOK 10 2 67 6 = true) := ⟨by decide +kernel⟩
private def C827 : PLift (caseOK 10 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH828 : qsR 10 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 10 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O821)
    · exact C822.down
    · exact C823.down
    · exact C824.down
    · exact C825.down
    · exact C826.down
    · exact C827.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 10 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS829 : PLift (qsR 10 2 69 1 = true) := ⟨by decide +kernel⟩
private def C830 : PLift (caseOK 10 2 71 1 = true) := ⟨by decide +kernel⟩
private def T831 : PLift (qloop (gBB 1) 2 99872 329 149462557 13260143370720 6690638884293 = true) := ⟨by decide +kernel⟩
private def S832 : PLift (segQ (gBB 1) 2 149462557 13260143370720 6690638884293 50 229 = true) := ⟨by decide +kernel⟩
private def S833 : PLift (segQ (gBB 1) 2 149462557 13260143370720 6690638884293 33 163 = true) := ⟨by decide +kernel⟩
private def S834 : PLift (segQ (gBB 1) 2 149462557 13260143370720 6690638884293 13 137 = true) := ⟨by decide +kernel⟩
private def S835 : PLift (segQ (gBB 1) 2 149462557 13260143370720 6690638884293 32 73 = true) := ⟨by decide +kernel⟩
private lemma O836 : gBB 2 73 149462557 13260143370720 6690638884293 = true :=
  gBB_succ (k := 1) (qsg 32 99968 73 S835.down (qsg 13 99955 137 S834.down (qsg 33 99922 163 S833.down (qsg 50 99872 229 S832.down T831.down))))

private def C837 : PLift (caseOK 10 2 71 3 = true) := ⟨by decide +kernel⟩
private def C838 : PLift (caseOK 10 2 71 4 = true) := ⟨by decide +kernel⟩
private def C839 : PLift (caseOK 10 2 71 5 = true) := ⟨by decide +kernel⟩
private def C840 : PLift (caseOK 10 2 71 6 = true) := ⟨by decide +kernel⟩
private def C841 : PLift (caseOK 10 2 71 7 = true) := ⟨by decide +kernel⟩
private lemma QH842 : qsR 10 2 71 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 10 2 71 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C830.down
    · exact (caseOK_of (q := 71) (e := 2) (by norm_num [PF]) O836)
    · exact C837.down
    · exact C838.down
    · exact C839.down
    · exact C840.down
    · exact C841.down
  show (smallDiv 71 || (List.range' 1 7).all (fun e => caseOK 10 2 71 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS843 : PLift (qsR 10 2 73 250 = true) := ⟨by decide +kernel⟩
private def QS844 : PLift (qsR 10 2 573 178 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 10 2 = true) := ⟨box_of XB762.down (qs_cut 448 (qs_split 33 13 435 QS763.down (qs_split 59 1 434 QH800 (qs_split 61 3 431 QS801.down (qs_split 67 1 430 QH828 (qs_split 69 1 429 QS829.down (qs_split 71 1 428 QH842 (qs_split 73 250 178 QS843.down QS844.down))))))) (by decide +kernel))⟩

private def X60 : PLift (boxOK 10 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 228 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 10 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 112 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 10 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 10 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 10 7 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def XB845 : PLift (baseB 11 1 = true) := ⟨by decide +kernel⟩
private def QS846 : PLift (qsR 11 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS847 : PLift (qsR 11 1 533 250 = true) := ⟨by decide +kernel⟩
private def QS848 : PLift (qsR 11 1 1033 155 = true) := ⟨by decide +kernel⟩
private def X65 : PLift (boxOK 11 1 = true) := ⟨box_of XB845.down (qs_cut 655 (qs_split 33 250 405 QS846.down (qs_split 533 250 155 QS847.down QS848.down)) (by decide +kernel))⟩

private def XB849 : PLift (baseB 11 2 = true) := ⟨by decide +kernel⟩
private def QS850 : PLift (qsR 11 2 33 250 = true) := ⟨by decide +kernel⟩
private def QS851 : PLift (qsR 11 2 533 86 = true) := ⟨by decide +kernel⟩
private def X66 : PLift (boxOK 11 2 = true) := ⟨box_of XB849.down (qs_cut 336 (qs_split 33 250 86 QS850.down QS851.down) (by decide +kernel))⟩

private def X67 : PLift (boxOK 11 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 169 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 11 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 11 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 11 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def XB852 : PLift (baseB 12 1 = true) := ⟨by decide +kernel⟩
private def QS853 : PLift (qsR 12 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS854 : PLift (qsR 12 1 533 243 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 12 1 = true) := ⟨box_of XB852.down (qs_cut 493 (qs_split 33 250 243 QS853.down QS854.down) (by decide +kernel))⟩

private def XB855 : PLift (baseB 12 2 = true) := ⟨by decide +kernel⟩
private def QS856 : PLift (qsR 12 2 33 13 = true) := ⟨by decide +kernel⟩
private def T857 : PLift (qloop (gBB 0) 1 98576 3007 9037637 221271486278400 110648381643891 = true) := ⟨by decide +kernel⟩
private def S858 : PLift (segQ (gBB 0) 1 9037637 221271486278400 110648381643891 1424 159 = true) := ⟨by decide +kernel⟩
private lemma O859 : gBB 1 159 9037637 221271486278400 110648381643891 = true :=
  gBB_succ (k := 0) (qsg 1424 98576 159 S858.down T857.down)

private def H860 : PLift ((gtest 34741023798153600 17371795918090887 || gBB 1 159 57564 34741023798153600 17371795918090887) = true) := ⟨by decide +kernel⟩
private def E861 : PLift (eloop (gBB 1) 2 157 1418909139 1400452444800 704766762063 98 3869893 3894700 = true) := ⟨by decide +kernel⟩
private def T862 : PLift (qloop (gBB 0) 1 98607 2951 8704964 229674200947200 114876982216269 = true) := ⟨by decide +kernel⟩
private def S863 : PLift (segQ (gBB 0) 1 8704964 229674200947200 114876982216269 1393 165 = true) := ⟨by decide +kernel⟩
private lemma O864 : gBB 1 165 8704964 229674200947200 114876982216269 = true :=
  gBB_succ (k := 0) (qsg 1393 98607 165 S863.down T862.down)

private def H865 : PLift ((gtest 37438295206838400 18724948101251847 || gBB 1 165 53404 37438295206838400 18724948101251847) = true) := ⟨by decide +kernel⟩
private def E866 : PLift (eloop (gBB 1) 2 163 1418909139 1400452444800 704766762063 98 4330747 4357480 = true) := ⟨by decide +kernel⟩
private def T867 : PLift (qloop (gBB 1) 2 99799 463 1418909139 1400452444800 704766762063 = true) := ⟨by decide +kernel⟩
private def S868 : PLift (segQ (gBB 1) 2 1418909139 1400452444800 704766762063 90 283 = true) := ⟨by decide +kernel⟩
private def S869 : PLift (segQ (gBB 1) 2 1418909139 1400452444800 704766762063 27 229 = true) := ⟨by decide +kernel⟩
private def S870 : PLift (segQ (gBB 1) 2 1418909139 1400452444800 704766762063 15 199 = true) := ⟨by decide +kernel⟩
private def S871 : PLift (segQ (gBB 1) 2 1418909139 1400452444800 704766762063 17 165 = true) := ⟨by decide +kernel⟩
private def S872 : PLift (segQ (gBB 1) 2 1418909139 1400452444800 704766762063 2 159 = true) := ⟨by decide +kernel⟩
private def S873 : PLift (segQ (gBB 1) 2 1418909139 1400452444800 704766762063 48 61 = true) := ⟨by decide +kernel⟩
private lemma O874 : gBB 2 61 1418909139 1400452444800 704766762063 = true :=
  gBB_succ (k := 1) (qsg 48 99952 61 S873.down (qsg 1 99951 157 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1418909139) (num := 1400452444800) (den := 704766762063) (q := 157) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 1418909139) (num := 1400452444800) (den := 704766762063) (n := 99) (pw := 157) (s := 158) (rec_ok (a := gtest 221271486278400 110648381643891) O859) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 157) (cap := 1418909139) (num := 1400452444800) (den := 704766762063) (n := 98) (pw := 24649) (s := 24807) H860.down E861.down))) (qsg 2 99949 159 S872.down (qsg 1 99948 163 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1418909139) (num := 1400452444800) (den := 704766762063) (q := 163) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 1418909139) (num := 1400452444800) (den := 704766762063) (n := 99) (pw := 163) (s := 164) (rec_ok (a := gtest 229674200947200 114876982216269) O864) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 163) (cap := 1418909139) (num := 1400452444800) (den := 704766762063) (n := 98) (pw := 26569) (s := 26733) H865.down E866.down))) (qsg 17 99931 165 S871.down (qsg 15 99916 199 S870.down (qsg 27 99889 229 S869.down (qsg 90 99799 283 S868.down T867.down))))))))

private def C875 : PLift (caseOK 12 2 59 2 = true) := ⟨by decide +kernel⟩
private def C876 : PLift (caseOK 12 2 59 3 = true) := ⟨by decide +kernel⟩
private def C877 : PLift (caseOK 12 2 59 4 = true) := ⟨by decide +kernel⟩
private def C878 : PLift (caseOK 12 2 59 5 = true) := ⟨by decide +kernel⟩
private def C879 : PLift (caseOK 12 2 59 6 = true) := ⟨by decide +kernel⟩
private def C880 : PLift (caseOK 12 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH881 : qsR 12 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 12 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O874)
    · exact C875.down
    · exact C876.down
    · exact C877.down
    · exact C878.down
    · exact C879.down
    · exact C880.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 12 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS882 : PLift (qsR 12 2 61 3 = true) := ⟨by decide +kernel⟩
private def T883 : PLift (qloop (gBB 0) 1 98496 3137 9838481 203158967992320 101641701328713 = true) := ⟨by decide +kernel⟩
private def S884 : PLift (segQ (gBB 0) 1 9838481 203158967992320 101641701328713 1504 129 = true) := ⟨by decide +kernel⟩
private lemma O885 : gBB 1 129 9838481 203158967992320 101641701328713 = true :=
  gBB_succ (k := 0) (qsg 1504 98496 129 S884.down T883.down)

private def H886 : PLift ((gtest 25802776114462080 12908496068746551 || gBB 1 129 77468 25802776114462080 12908496068746551) = true) := ⟨by decide +kernel⟩
private def E887 : PLift (eloop (gBB 1) 2 127 1249487152 1587179437440 800328356919 98 2048383 2064640 = true) := ⟨by decide +kernel⟩
private def T888 : PLift (qloop (gBB 1) 2 99857 355 1249487152 1587179437440 800328356919 = true) := ⟨by decide +kernel⟩
private def S889 : PLift (segQ (gBB 1) 2 1249487152 1587179437440 800328356919 36 283 = true) := ⟨by decide +kernel⟩
private def S890 : PLift (segQ (gBB 1) 2 1249487152 1587179437440 800328356919 42 199 = true) := ⟨by decide +kernel⟩
private def S891 : PLift (segQ (gBB 1) 2 1249487152 1587179437440 800328356919 18 163 = true) := ⟨by decide +kernel⟩
private def S892 : PLift (segQ (gBB 1) 2 1249487152 1587179437440 800328356919 7 149 = true) := ⟨by decide +kernel⟩
private def S893 : PLift (segQ (gBB 1) 2 1249487152 1587179437440 800328356919 6 137 = true) := ⟨by decide +kernel⟩
private def S894 : PLift (segQ (gBB 1) 2 1249487152 1587179437440 800328356919 4 129 = true) := ⟨by decide +kernel⟩
private def S895 : PLift (segQ (gBB 1) 2 1249487152 1587179437440 800328356919 29 69 = true) := ⟨by decide +kernel⟩
private lemma O896 : gBB 2 69 1249487152 1587179437440 800328356919 = true :=
  gBB_succ (k := 1) (qsg 29 99971 69 S895.down (qsg 1 99970 127 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 1249487152) (num := 1587179437440) (den := 800328356919) (q := 127) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 1249487152) (num := 1587179437440) (den := 800328356919) (n := 99) (pw := 127) (s := 128) (rec_ok (a := gtest 203158967992320 101641701328713) O885) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 127) (cap := 1249487152) (num := 1587179437440) (den := 800328356919) (n := 98) (pw := 16129) (s := 16257) H886.down E887.down))) (qsg 4 99966 129 S894.down (qsg 6 99960 137 S893.down (qsg 7 99953 149 S892.down (qsg 18 99935 163 S891.down (qsg 42 99893 199 S890.down (qsg 36 99857 283 S889.down T888.down))))))))

private def C897 : PLift (caseOK 12 2 67 2 = true) := ⟨by decide +kernel⟩
private def C898 : PLift (caseOK 12 2 67 3 = true) := ⟨by decide +kernel⟩
private def C899 : PLift (caseOK 12 2 67 4 = true) := ⟨by decide +kernel⟩
private def C900 : PLift (caseOK 12 2 67 5 = true) := ⟨by decide +kernel⟩
private def C901 : PLift (caseOK 12 2 67 6 = true) := ⟨by decide +kernel⟩
private def C902 : PLift (caseOK 12 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH903 : qsR 12 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 12 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O896)
    · exact C897.down
    · exact C898.down
    · exact C899.down
    · exact C900.down
    · exact C901.down
    · exact C902.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 12 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS904 : PLift (qsR 12 2 69 39 = true) := ⟨by decide +kernel⟩
private def QS905 : PLift (qsR 12 2 147 194 = true) := ⟨by decide +kernel⟩
private def X72 : PLift (boxOK 12 2 = true) := ⟨box_of XB855.down (qs_cut 251 (qs_split 33 13 238 QS856.down (qs_split 59 1 237 QH881 (qs_split 61 3 234 QS882.down (qs_split 67 1 233 QH903 (qs_split 69 39 194 QS904.down QS905.down))))) (by decide +kernel))⟩

private def X73 : PLift (boxOK 12 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 124 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 12 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 12 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 12 6 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def XB906 : PLift (baseB 13 1 = true) := ⟨by decide +kernel⟩
private def QS907 : PLift (qsR 13 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS908 : PLift (qsR 13 1 533 121 = true) := ⟨by decide +kernel⟩
private def X77 : PLift (boxOK 13 1 = true) := ⟨box_of XB906.down (qs_cut 371 (qs_split 33 250 121 QS907.down QS908.down) (by decide +kernel))⟩

private def XB909 : PLift (baseB 13 2 = true) := ⟨by decide +kernel⟩
private def QS910 : PLift (qsR 13 2 33 13 = true) := ⟨by decide +kernel⟩
private def T911 : PLift (qloop (gBB 1) 2 99799 463 472969713 4201359091200 2114300286189 = true) := ⟨by decide +kernel⟩
private def S912 : PLift (segQ (gBB 1) 2 472969713 4201359091200 2114300286189 90 283 = true) := ⟨by decide +kernel⟩
private def S913 : PLift (segQ (gBB 1) 2 472969713 4201359091200 2114300286189 27 229 = true) := ⟨by decide +kernel⟩
private def S914 : PLift (segQ (gBB 1) 2 472969713 4201359091200 2114300286189 15 199 = true) := ⟨by decide +kernel⟩
private def S915 : PLift (segQ (gBB 1) 2 472969713 4201359091200 2114300286189 3 193 = true) := ⟨by decide +kernel⟩
private def S916 : PLift (segQ (gBB 1) 2 472969713 4201359091200 2114300286189 15 163 = true) := ⟨by decide +kernel⟩
private def S917 : PLift (segQ (gBB 1) 2 472969713 4201359091200 2114300286189 51 61 = true) := ⟨by decide +kernel⟩
private lemma O918 : gBB 2 61 472969713 4201359091200 2114300286189 = true :=
  gBB_succ (k := 1) (qsg 51 99949 61 S917.down (qsg 15 99934 163 S916.down (qsg 3 99931 193 S915.down (qsg 15 99916 199 S914.down (qsg 27 99889 229 S913.down (qsg 90 99799 283 S912.down T911.down))))))

private def C919 : PLift (caseOK 13 2 59 2 = true) := ⟨by decide +kernel⟩
private def C920 : PLift (caseOK 13 2 59 3 = true) := ⟨by decide +kernel⟩
private def C921 : PLift (caseOK 13 2 59 4 = true) := ⟨by decide +kernel⟩
private def C922 : PLift (caseOK 13 2 59 5 = true) := ⟨by decide +kernel⟩
private def C923 : PLift (caseOK 13 2 59 6 = true) := ⟨by decide +kernel⟩
private def C924 : PLift (caseOK 13 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH925 : qsR 13 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 13 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O918)
    · exact C919.down
    · exact C920.down
    · exact C921.down
    · exact C922.down
    · exact C923.down
    · exact C924.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 13 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS926 : PLift (qsR 13 2 61 3 = true) := ⟨by decide +kernel⟩
private def T927 : PLift (qloop (gBB 1) 2 99857 355 416495717 4761540303360 2400985070757 = true) := ⟨by decide +kernel⟩
private def S928 : PLift (segQ (gBB 1) 2 416495717 4761540303360 2400985070757 36 283 = true) := ⟨by decide +kernel⟩
private def S929 : PLift (segQ (gBB 1) 2 416495717 4761540303360 2400985070757 42 199 = true) := ⟨by decide +kernel⟩
private def S930 : PLift (segQ (gBB 1) 2 416495717 4761540303360 2400985070757 18 163 = true) := ⟨by decide +kernel⟩
private def S931 : PLift (segQ (gBB 1) 2 416495717 4761540303360 2400985070757 7 149 = true) := ⟨by decide +kernel⟩
private def S932 : PLift (segQ (gBB 1) 2 416495717 4761540303360 2400985070757 6 137 = true) := ⟨by decide +kernel⟩
private def S933 : PLift (segQ (gBB 1) 2 416495717 4761540303360 2400985070757 3 131 = true) := ⟨by decide +kernel⟩
private def S934 : PLift (segQ (gBB 1) 2 416495717 4761540303360 2400985070757 31 69 = true) := ⟨by decide +kernel⟩
private lemma O935 : gBB 2 69 416495717 4761540303360 2400985070757 = true :=
  gBB_succ (k := 1) (qsg 31 99969 69 S934.down (qsg 3 99966 131 S933.down (qsg 6 99960 137 S932.down (qsg 7 99953 149 S931.down (qsg 18 99935 163 S930.down (qsg 42 99893 199 S929.down (qsg 36 99857 283 S928.down T927.down)))))))

private def C936 : PLift (caseOK 13 2 67 2 = true) := ⟨by decide +kernel⟩
private def C937 : PLift (caseOK 13 2 67 3 = true) := ⟨by decide +kernel⟩
private def C938 : PLift (caseOK 13 2 67 4 = true) := ⟨by decide +kernel⟩
private def C939 : PLift (caseOK 13 2 67 5 = true) := ⟨by decide +kernel⟩
private def C940 : PLift (caseOK 13 2 67 6 = true) := ⟨by decide +kernel⟩
private def C941 : PLift (caseOK 13 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH942 : qsR 13 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 13 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O935)
    · exact C936.down
    · exact C937.down
    · exact C938.down
    · exact C939.down
    · exact C940.down
    · exact C941.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 13 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS943 : PLift (qsR 13 2 69 169 = true) := ⟨by decide +kernel⟩
private def X78 : PLift (boxOK 13 2 = true) := ⟨box_of XB909.down (qs_cut 187 (qs_split 33 13 174 QS910.down (qs_split 59 1 173 QH925 (qs_split 61 3 170 QS926.down (qs_split 67 1 169 QH942 QS943.down)))) (by decide +kernel))⟩

private def X79 : PLift (boxOK 13 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 13 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 13 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def XB944 : PLift (baseB 14 1 = true) := ⟨by decide +kernel⟩
private def QS945 : PLift (qsR 14 1 33 250 = true) := ⟨by decide +kernel⟩
private def QS946 : PLift (qsR 14 1 533 27 = true) := ⟨by decide +kernel⟩
private def X82 : PLift (boxOK 14 1 = true) := ⟨box_of XB944.down (qs_cut 277 (qs_split 33 250 27 QS945.down QS946.down) (by decide +kernel))⟩

private def X83 : PLift (boxOK 14 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 138 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 14 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 14 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 14 5 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 15 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 207 (by decide +kernel) (by decide +kernel))⟩
private def XB947 : PLift (baseB 15 2 = true) := ⟨by decide +kernel⟩
private def QS948 : PLift (qsR 15 2 33 13 = true) := ⟨by decide +kernel⟩
private def T949 : PLift (qloop (gBB 1) 2 99843 375 52552190 37812238848000 19028702575701 = true) := ⟨by decide +kernel⟩
private def S950 : PLift (segQ (gBB 1) 2 52552190 37812238848000 19028702575701 49 277 = true) := ⟨by decide +kernel⟩
private def S951 : PLift (segQ (gBB 1) 2 52552190 37812238848000 19028702575701 108 61 = true) := ⟨by decide +kernel⟩
private lemma O952 : gBB 2 61 52552190 37812238848000 19028702575701 = true :=
  gBB_succ (k := 1) (qsg 108 99892 61 S951.down (qsg 49 99843 277 S950.down T949.down))

private def C953 : PLift (caseOK 15 2 59 2 = true) := ⟨by decide +kernel⟩
private def C954 : PLift (caseOK 15 2 59 3 = true) := ⟨by decide +kernel⟩
private def C955 : PLift (caseOK 15 2 59 4 = true) := ⟨by decide +kernel⟩
private def C956 : PLift (caseOK 15 2 59 5 = true) := ⟨by decide +kernel⟩
private def C957 : PLift (caseOK 15 2 59 6 = true) := ⟨by decide +kernel⟩
private def C958 : PLift (caseOK 15 2 59 7 = true) := ⟨by decide +kernel⟩
private lemma QH959 : qsR 15 2 59 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 15 2 59 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 59) (e := 1) (by norm_num [PF]) O952)
    · exact C953.down
    · exact C954.down
    · exact C955.down
    · exact C956.down
    · exact C957.down
    · exact C958.down
  show (smallDiv 59 || (List.range' 1 7).all (fun e => caseOK 15 2 59 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS960 : PLift (qsR 15 2 61 3 = true) := ⟨by decide +kernel⟩
private def T961 : PLift (qloop (gBB 1) 2 99857 355 46277301 42853870694400 21608865636813 = true) := ⟨by decide +kernel⟩
private def S962 : PLift (segQ (gBB 1) 2 46277301 42853870694400 21608865636813 49 257 = true) := ⟨by decide +kernel⟩
private def S963 : PLift (segQ (gBB 1) 2 46277301 42853870694400 21608865636813 47 163 = true) := ⟨by decide +kernel⟩
private def S964 : PLift (segQ (gBB 1) 2 46277301 42853870694400 21608865636813 47 69 = true) := ⟨by decide +kernel⟩
private lemma O965 : gBB 2 69 46277301 42853870694400 21608865636813 = true :=
  gBB_succ (k := 1) (qsg 47 99953 69 S964.down (qsg 47 99906 163 S963.down (qsg 49 99857 257 S962.down T961.down)))

private def C966 : PLift (caseOK 15 2 67 2 = true) := ⟨by decide +kernel⟩
private def C967 : PLift (caseOK 15 2 67 3 = true) := ⟨by decide +kernel⟩
private def C968 : PLift (caseOK 15 2 67 4 = true) := ⟨by decide +kernel⟩
private def C969 : PLift (caseOK 15 2 67 5 = true) := ⟨by decide +kernel⟩
private def C970 : PLift (caseOK 15 2 67 6 = true) := ⟨by decide +kernel⟩
private def C971 : PLift (caseOK 15 2 67 7 = true) := ⟨by decide +kernel⟩
private lemma QH972 : qsR 15 2 67 1 = true := by
  have hE : ∀ e ∈ List.range' 1 7, caseOK 15 2 67 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 67) (e := 1) (by norm_num [PF]) O965)
    · exact C966.down
    · exact C967.down
    · exact C968.down
    · exact C969.down
    · exact C970.down
    · exact C971.down
  show (smallDiv 67 || (List.range' 1 7).all (fun e => caseOK 15 2 67 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS973 : PLift (qsR 15 2 69 82 = true) := ⟨by decide +kernel⟩
private def X88 : PLift (boxOK 15 2 = true) := ⟨box_of XB947.down (qs_cut 100 (qs_split 33 13 87 QS948.down (qs_split 59 1 86 QH959 (qs_split 61 3 83 QS960.down (qs_split 67 1 82 QH972 QS973.down)))) (by decide +kernel))⟩

private def X89 : PLift (boxOK 15 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 15 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 16 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 153 (by decide +kernel) (by decide +kernel))⟩
private def XB974 : PLift (baseB 16 2 = true) := ⟨by decide +kernel⟩
private def QS975 : PLift (qsR 16 2 33 17 = true) := ⟨by decide +kernel⟩
private def QS976 : PLift (qsR 16 2 67 55 = true) := ⟨by decide +kernel⟩
private def X92 : PLift (boxOK 16 2 = true) := ⟨box_of XB974.down (qs_cut 72 (qs_split 33 17 55 QS975.down QS976.down) (by decide +kernel))⟩

private def X93 : PLift (boxOK 16 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 16 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 17 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 112 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 17 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 17 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 17 4 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 18 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 18 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 18 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 19 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 19 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 19 3 = true) := ⟨box_of (by decide +kernel) (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 20 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 20 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 21 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 21 2 = true) := ⟨box_of (by decide +kernel) (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 22 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 23 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 24 1 = true) := ⟨box_of (by decide +kernel) (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b0, b2] => boxOK b0 b2
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b2] => decide (PF b0 b2 * 1666665 < 10 ^ 21) && !decide (2 * PF b0 b2 ≤ SF b0 b2)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[3, 1], [3, 2], [3, 3], [3, 4], [3, 5], [3, 6], [3, 7], [3, 8], [3, 9], [3, 10]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 10).map (fun b2 => [3, b2])

private def cover3 : PLift ((allB3).filter liveP = liveL0) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 3 b2 < 2 * PF 3 b2) (hs : PF 3 b2 * 1666665 < 10 ^ 21) : boxOK 3 b2 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 3 11 ≤ PF 3 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 11 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [3, b2] ∈ allB3 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [3, b2] ∈ liveL0 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC0 [3, b2] hlv

private def liveL1 : List (List ℕ) :=
  [[4, 1], [4, 2], [4, 3], [4, 4], [4, 5], [4, 6], [4, 7], [4, 8], [4, 9]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 9).map (fun b2 => [4, b2])

private def cover4 : PLift ((allB4).filter liveP = liveL1) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 4 b2 < 2 * PF 4 b2) (hs : PF 4 b2 * 1666665 < 10 ^ 21) : boxOK 4 b2 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 4 10 ≤ PF 4 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 10 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [4, b2] ∈ allB4 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [4, b2] ∈ liveL1 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC1 [4, b2] hlv

private def liveL2 : List (List ℕ) :=
  [[5, 1], [5, 2], [5, 3], [5, 4], [5, 5], [5, 6], [5, 7], [5, 8], [5, 9]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 9).map (fun b2 => [5, b2])

private def cover5 : PLift ((allB5).filter liveP = liveL2) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 5 b2 < 2 * PF 5 b2) (hs : PF 5 b2 * 1666665 < 10 ^ 21) : boxOK 5 b2 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 5 10 ≤ PF 5 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 10 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [5, b2] ∈ allB5 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [5, b2] ∈ liveL2 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC2 [5, b2] hlv

private def liveL3 : List (List ℕ) :=
  [[6, 1], [6, 2], [6, 3], [6, 4], [6, 5], [6, 6], [6, 7], [6, 8]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 8).map (fun b2 => [6, b2])

private def cover6 : PLift ((allB6).filter liveP = liveL3) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 6 b2 < 2 * PF 6 b2) (hs : PF 6 b2 * 1666665 < 10 ^ 21) : boxOK 6 b2 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 6 9 ≤ PF 6 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 9 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [6, b2] ∈ allB6 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [6, b2] ∈ liveL3 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [6, b2] hlv

private def liveL4 : List (List ℕ) :=
  [[7, 1], [7, 2], [7, 3], [7, 4], [7, 5], [7, 6], [7, 7], [7, 8]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 8).map (fun b2 => [7, b2])

private def cover7 : PLift ((allB7).filter liveP = liveL4) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 7 b2 < 2 * PF 7 b2) (hs : PF 7 b2 * 1666665 < 10 ^ 21) : boxOK 7 b2 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 7 9 ≤ PF 7 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 9 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [7, b2] ∈ allB7 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [7, b2] ∈ liveL4 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [7, b2] hlv

private def liveL5 : List (List ℕ) :=
  [[8, 1], [8, 2], [8, 3], [8, 4], [8, 5], [8, 6], [8, 7]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 7).map (fun b2 => [8, b2])

private def cover8 : PLift ((allB8).filter liveP = liveL5) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 8 b2 < 2 * PF 8 b2) (hs : PF 8 b2 * 1666665 < 10 ^ 21) : boxOK 8 b2 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 8 8 ≤ PF 8 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 8 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [8, b2] ∈ allB8 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [8, b2] ∈ liveL5 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [8, b2] hlv

private def liveL6 : List (List ℕ) :=
  [[9, 1], [9, 2], [9, 3], [9, 4], [9, 5], [9, 6], [9, 7]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 7).map (fun b2 => [9, b2])

private def cover9 : PLift ((allB9).filter liveP = liveL6) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 9 b2 < 2 * PF 9 b2) (hs : PF 9 b2 * 1666665 < 10 ^ 21) : boxOK 9 b2 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 9 8 ≤ PF 9 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 8 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [9, b2] ∈ allB9 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [9, b2] ∈ liveL6 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [9, b2] hlv

private def liveL7 : List (List ℕ) :=
  [[10, 1], [10, 2], [10, 3], [10, 4], [10, 5], [10, 6], [10, 7]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 7).map (fun b2 => [10, b2])

private def cover10 : PLift ((allB10).filter liveP = liveL7) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 10 b2 < 2 * PF 10 b2) (hs : PF 10 b2 * 1666665 < 10 ^ 21) : boxOK 10 b2 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 10 8 ≤ PF 10 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 8 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [10, b2] ∈ allB10 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [10, b2] ∈ liveL7 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [10, b2] hlv

private def liveL8 : List (List ℕ) :=
  [[11, 1], [11, 2], [11, 3], [11, 4], [11, 5], [11, 6]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 6).map (fun b2 => [11, b2])

private def cover11 : PLift ((allB11).filter liveP = liveL8) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 11 b2 < 2 * PF 11 b2) (hs : PF 11 b2 * 1666665 < 10 ^ 21) : boxOK 11 b2 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 11 7 ≤ PF 11 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 7 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [11, b2] ∈ allB11 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [11, b2] ∈ liveL8 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [11, b2] hlv

private def liveL9 : List (List ℕ) :=
  [[12, 1], [12, 2], [12, 3], [12, 4], [12, 5], [12, 6]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 6).map (fun b2 => [12, b2])

private def cover12 : PLift ((allB12).filter liveP = liveL9) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 12 b2 < 2 * PF 12 b2) (hs : PF 12 b2 * 1666665 < 10 ^ 21) : boxOK 12 b2 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 12 7 ≤ PF 12 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 7 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [12, b2] ∈ allB12 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [12, b2] ∈ liveL9 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [12, b2] hlv

private def liveL10 : List (List ℕ) :=
  [[13, 1], [13, 2], [13, 3], [13, 4], [13, 5]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 5).map (fun b2 => [13, b2])

private def cover13 : PLift ((allB13).filter liveP = liveL10) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 13 b2 < 2 * PF 13 b2) (hs : PF 13 b2 * 1666665 < 10 ^ 21) : boxOK 13 b2 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 13 6 ≤ PF 13 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 6 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [13, b2] ∈ allB13 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [13, b2] ∈ liveL10 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [13, b2] hlv

private def liveL11 : List (List ℕ) :=
  [[14, 1], [14, 2], [14, 3], [14, 4], [14, 5]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, fun _ h => nomatch h⟩⟩⟩⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 5).map (fun b2 => [14, b2])

private def cover14 : PLift ((allB14).filter liveP = liveL11) := ⟨by decide +kernel⟩

private lemma boxv14 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 14 b2 < 2 * PF 14 b2) (hs : PF 14 b2 * 1666665 < 10 ^ 21) : boxOK 14 b2 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 14 6 ≤ PF 14 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 6 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [14, b2] ∈ allB14 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [14, b2] ∈ liveL11 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [14, b2] hlv

private def liveL12 : List (List ℕ) :=
  [[15, 1], [15, 2], [15, 3], [15, 4]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 4).map (fun b2 => [15, b2])

private def cover15 : PLift ((allB15).filter liveP = liveL12) := ⟨by decide +kernel⟩

private lemma boxv15 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 15 b2 < 2 * PF 15 b2) (hs : PF 15 b2 * 1666665 < 10 ^ 21) : boxOK 15 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 15 5 ≤ PF 15 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 5 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [15, b2] ∈ allB15 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [15, b2] ∈ liveL12 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [15, b2] hlv

private def liveL13 : List (List ℕ) :=
  [[16, 1], [16, 2], [16, 3], [16, 4]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB16 : List (List ℕ) :=
  (List.range' 1 4).map (fun b2 => [16, b2])

private def cover16 : PLift ((allB16).filter liveP = liveL13) := ⟨by decide +kernel⟩

private lemma boxv16 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 16 b2 < 2 * PF 16 b2) (hs : PF 16 b2 * 1666665 < 10 ^ 21) : boxOK 16 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 16 5 ≤ PF 16 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 5 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [16, b2] ∈ allB16 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [16, b2] ∈ liveL13 := by
    rw [← cover16.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [16, b2] hlv

private def liveL14 : List (List ℕ) :=
  [[17, 1], [17, 2], [17, 3], [17, 4]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB17 : List (List ℕ) :=
  (List.range' 1 4).map (fun b2 => [17, b2])

private def cover17 : PLift ((allB17).filter liveP = liveL14) := ⟨by decide +kernel⟩

private lemma boxv17 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 17 b2 < 2 * PF 17 b2) (hs : PF 17 b2 * 1666665 < 10 ^ 21) : boxOK 17 b2 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 17 5 ≤ PF 17 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 17 5 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [17, b2] ∈ allB17 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [17, b2] ∈ liveL14 := by
    rw [← cover17.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC14 [17, b2] hlv

private def liveL15 : List (List ℕ) :=
  [[18, 1], [18, 2], [18, 3]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, fun _ h => nomatch h⟩⟩⟩

private def allB18 : List (List ℕ) :=
  (List.range' 1 3).map (fun b2 => [18, b2])

private def cover18 : PLift ((allB18).filter liveP = liveL15) := ⟨by decide +kernel⟩

private lemma boxv18 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 18 b2 < 2 * PF 18 b2) (hs : PF 18 b2 * 1666665 < 10 ^ 21) : boxOK 18 b2 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 18 4 ≤ PF 18 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 18 4 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [18, b2] ∈ allB18 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [18, b2] ∈ liveL15 := by
    rw [← cover18.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC15 [18, b2] hlv

private def liveL16 : List (List ℕ) :=
  [[19, 1], [19, 2], [19, 3]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, fun _ h => nomatch h⟩⟩⟩

private def allB19 : List (List ℕ) :=
  (List.range' 1 3).map (fun b2 => [19, b2])

private def cover19 : PLift ((allB19).filter liveP = liveL16) := ⟨by decide +kernel⟩

private lemma boxv19 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 19 b2 < 2 * PF 19 b2) (hs : PF 19 b2 * 1666665 < 10 ^ 21) : boxOK 19 b2 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 19 4 ≤ PF 19 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 19 4 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [19, b2] ∈ allB19 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [19, b2] ∈ liveL16 := by
    rw [← cover19.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC16 [19, b2] hlv

private def liveL17 : List (List ℕ) :=
  [[20, 1], [20, 2]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, fun _ h => nomatch h⟩⟩

private def allB20 : List (List ℕ) :=
  (List.range' 1 2).map (fun b2 => [20, b2])

private def cover20 : PLift ((allB20).filter liveP = liveL17) := ⟨by decide +kernel⟩

private lemma boxv20 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 20 b2 < 2 * PF 20 b2) (hs : PF 20 b2 * 1666665 < 10 ^ 21) : boxOK 20 b2 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 20 3 ≤ PF 20 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 20 3 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [20, b2] ∈ allB20 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [20, b2] ∈ liveL17 := by
    rw [← cover20.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC17 [20, b2] hlv

private def liveL18 : List (List ℕ) :=
  [[21, 1], [21, 2]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, fun _ h => nomatch h⟩⟩

private def allB21 : List (List ℕ) :=
  (List.range' 1 2).map (fun b2 => [21, b2])

private def cover21 : PLift ((allB21).filter liveP = liveL18) := ⟨by decide +kernel⟩

private lemma boxv21 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 21 b2 < 2 * PF 21 b2) (hs : PF 21 b2 * 1666665 < 10 ^ 21) : boxOK 21 b2 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 21 3 ≤ PF 21 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 21 3 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [21, b2] ∈ allB21 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [21, b2] ∈ liveL18 := by
    rw [← cover21.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC18 [21, b2] hlv

private def liveL19 : List (List ℕ) :=
  [[22, 1]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X109.down, fun _ h => nomatch h⟩

private def allB22 : List (List ℕ) :=
  (List.range' 1 1).map (fun b2 => [22, b2])

private def cover22 : PLift ((allB22).filter liveP = liveL19) := ⟨by decide +kernel⟩

private lemma boxv22 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 22 b2 < 2 * PF 22 b2) (hs : PF 22 b2 * 1666665 < 10 ^ 21) : boxOK 22 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 22 2 ≤ PF 22 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 22 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [22, b2] ∈ allB22 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [22, b2] ∈ liveL19 := by
    rw [← cover22.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC19 [22, b2] hlv

private def liveL20 : List (List ℕ) :=
  [[23, 1]]

private lemma LC20 : ∀ l ∈ liveL20, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X110.down, fun _ h => nomatch h⟩

private def allB23 : List (List ℕ) :=
  (List.range' 1 1).map (fun b2 => [23, b2])

private def cover23 : PLift ((allB23).filter liveP = liveL20) := ⟨by decide +kernel⟩

private lemma boxv23 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 23 b2 < 2 * PF 23 b2) (hs : PF 23 b2 * 1666665 < 10 ^ 21) : boxOK 23 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 23 2 ≤ PF 23 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 23 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [23, b2] ∈ allB23 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [23, b2] ∈ liveL20 := by
    rw [← cover23.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC20 [23, b2] hlv

private def liveL21 : List (List ℕ) :=
  [[24, 1]]

private lemma LC21 : ∀ l ∈ liveL21, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X111.down, fun _ h => nomatch h⟩

private def allB24 : List (List ℕ) :=
  (List.range' 1 1).map (fun b2 => [24, b2])

private def cover24 : PLift ((allB24).filter liveP = liveL21) := ⟨by decide +kernel⟩

private lemma boxv24 {b2 : ℕ} (hb2 : 1 ≤ b2) (hna : SF 24 b2 < 2 * PF 24 b2) (hs : PF 24 b2 * 1666665 < 10 ^ 21) : boxOK 24 b2 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 24 2 ≤ PF 24 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 24 2 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  have hm : [24, b2] ∈ allB24 := List.mem_map.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, rfl⟩
  have hlv : [24, b2] ∈ liveL21 := by
    rw [← cover24.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC21 [24, b2] hlv

private lemma box_all {b0 b2 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2) (hs : PF b0 b2 * 1666665 < 10 ^ 21) : boxOK b0 b2 = true := by
  have u0 : b0 ≤ 24 := by
    by_contra hc
    have k1 : PF 25 1 ≤ PF b0 b2 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 25 1 * 1666665 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 1666665 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b2) (2 * PF b0 b2) with hna | hab
  · interval_cases b0
    · exact boxv3 hb2 hna hs
    · exact boxv4 hb2 hna hs
    · exact boxv5 hb2 hna hs
    · exact boxv6 hb2 hna hs
    · exact boxv7 hb2 hna hs
    · exact boxv8 hb2 hna hs
    · exact boxv9 hb2 hna hs
    · exact boxv10 hb2 hna hs
    · exact boxv11 hb2 hna hs
    · exact boxv12 hb2 hna hs
    · exact boxv13 hb2 hna hs
    · exact boxv14 hb2 hna hs
    · exact boxv15 hb2 hna hs
    · exact boxv16 hb2 hna hs
    · exact boxv17 hb2 hna hs
    · exact boxv18 hb2 hna hs
    · exact boxv19 hb2 hna hs
    · exact boxv20 hb2 hna hs
    · exact boxv21 hb2 hna hs
    · exact boxv22 hb2 hna hs
    · exact boxv23 hb2 hna hs
    · exact boxv24 hb2 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b2 q e : ℕ} (h : qsOK b0 b2 = true) (hq : q.Prime) (hlo : 33 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b0 b2 * q ^ e * RQ q < 10 ^ 21) (hP : 46683 ≤ PF b0 b2) : caseOK b0 b2 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 12094 := by
    by_contra hc
    have k1 : 12095 * RQ 12095 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 46683 * (q * RQ q) ≤ PF b0 b2 * q ^ e * RQ q := by
      calc 46683 * (q * RQ q) = 46683 * q * RQ q := by ring
        _ ≤ PF b0 b2 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 46683 * (12095 * RQ 12095) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 46683 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 33 ^ 8 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 46683 * 33 ^ 8 * RQ 33 ≤ PF b0 b2 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 46683 * 33 ^ 8 * RQ 33 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 33 6031 2 := List.mem_range'.mpr ⟨(q - 33) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b2 q e : ℕ} (h : caseOK b0 b2 q e = true) (hs : PF b0 b2 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 b2 q = false) :
    SF b0 b2 * sigmaPE q e * tN (q + 2) 2 ≤ 2 * (PF b0 b2 * q ^ e) * tD (q + 2) 2 ∨ (4 * q + 41 ≤ PF b0 b2 ∧ (
    (14 ≤ Nat.gcd (SF b0 b2 * sigmaPE q e) (2 * (PF b0 b2 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b2 * sigmaPE q e) (2 * (PF b0 b2 * q ^ e))) = true) ∨
    gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b0 b2 * q ^ e)) (SF b0 b2 * sigmaPE q e) (PF b0 b2 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b2 : ℕ} (h : boxOK b0 b2 = true) (hs : PF b0 b2 * 1666665 < 10 ^ 21) :
    2 * PF b0 b2 ≤ SF b0 b2 ∨ (baseOK (PF b0 b2) (SF b0 b2) [(3, b0), (7, 1), (13, b2), (19, 1)] = true ∧ qsOK b0 b2 = true) := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b2 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ} (hb0 : 3 ≤ b0) (hb2 : 1 ≤ b2)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (l1 : 33 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hodd : q1 % 2 = 1) (hcov : covB b0 b2 q1 = false)
    (hlt : PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21) (hw : (PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) : False := by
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
  have hP := P0_le hb0 hb2
  have hPd := P0_dvd hb0 hb2
  have hPpos : 0 < PF b0 b2 := by omega
  have s0 : PF b0 b2 * 1666665 < 10 ^ 21 := by
    calc PF b0 b2 * 1666665 = PF b0 b2 * (33 * 35 * 37 * 39) := by norm_num
      _ ≤ PF b0 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 33 ≤ q1 ^ f1 by omega)) (show 35 ≤ q2 ^ f2 by omega)) (show 37 ≤ q3 ^ f3 by omega)) (show 39 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b2 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b2 * q1 ^ f1 * RQ q1 = PF b0 b2 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) := by rfl
      _ ≤ PF b0 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b0 b2 * q1 ^ 4 < 10 ^ 21 := by
    calc PF b0 b2 * q1 ^ 4 = PF b0 b2 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b0 b2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b2 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF b0 b2 * q1 ^ f1 * q2 ^ 3 = PF b0 b2 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF b0 b2 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = PF b0 b2 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF b0 b2 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega))
      _ = PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 46683 * 33 ≤ PF b0 b2 * q1 ^ f1 := Nat.mul_le_mul hP (show 33 ≤ q1 ^ f1 by omega)
  have M2 : 46683 * 33 * 35 ≤ PF b0 b2 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 35 ≤ q2 ^ f2 by omega)
  have M3 : 46683 * 33 * 35 * 37 ≤ PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 37 ≤ q3 ^ f3 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b2 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b2 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b2 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have hApos : 0 < PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)
  have hlt2 : PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤ PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b2 ∣ PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  rcases box_dec (box_all hb0 hb2 s0) s0 with hab0 | ⟨hbase, hqs⟩
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b2) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := pp_of_baseOK (sigPF b0 b2) hbase
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b2 * q1 ^ f1).divisors, d = SF b0 b2 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 2 (q1 + 2) (PF b0 b2 * q1 ^ f1) (PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b2 * sigmaPE q1 f1) (2 * (PF b0 b2 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b2 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b2 * sigmaPE q1 f1) (2 * (PF b0 b2 * q1 ^ f1)) ∣ 2 * (PF b0 b2 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 86585) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 4306552) sz2 M2 (by norm_num) (by norm_num)) f3
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega) hf4 c2.1 c2.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 86585) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 4306552) sz2 M2 (by norm_num) (by norm_num)) f3
    rw [← hσ1] at hbb
    have ht : tailC 2 (q1 + 2) (PF b0 b2 * q1 ^ f1) (PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    have hNle : PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 2 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470S224S0

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, -, prem5, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨x4, xs⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨-, rfl, -, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨-, rfl, -, hb3⟩⟩ := hs
  subst hb1 hb3
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S224S0.covB b0 b2 q1 = true
  · simp only [Erdos470S224S0.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · exact prem0 [(3, b0), (7, 1), (13, b2), (19, 1)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 4 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · subst hx1
      exact prem1 [(3, b0), (7, 1), (13, b2), (19, 1), (41, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 2 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem2 [(3, b0), (7, 1), (13, b2), (19, 1), (43, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 2 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem3 [(3, b0), (7, 1), (13, b2), (19, 1), (47, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 2 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))), hrest, by simpa using hl⟩ hpw
    · exact prem5 [(3, b0), (7, 1), (13, b2), (19, 1)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 2 ≤ b2 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S224S0.covB b0 b2 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S224S0.PF b0 b2 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S224S0.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S224S0.mainC hb0 hb2 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
