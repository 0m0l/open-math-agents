import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 4 more primes, the first at least 25. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 50, small sums other than 2, 7, 10, 11, 12, 30, 49 come from divisors of 85215) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 78 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). -/
namespace Erdos470S223A100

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

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 50) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 50 ≤ t → t + 50 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 7, 10, 11, 12, 30, 49]

private def bad (b : ℕ) : Bool := holes.any (fun h => neq h b)

private lemma bad_contains (b : ℕ) : bad b = holes.contains b := by
  unfold bad
  rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h, hm, he⟩
    rw [neq_eq, beq_iff_eq] at he
    exact he ▸ hm
  · intro hm
    exact ⟨b, hm, by rw [neq_eq, beq_iff_eq]⟩

private def holesOK (g : ℕ) : Bool := holes.all (fun h => nne (h % g) 0)

private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 5 => [5]
  | 6 => [1, 5]
  | 8 => [3, 5]
  | 9 => [1, 3, 5]
  | 13 => [13]
  | 14 => [1, 13]
  | 15 => [15]
  | 16 => [1, 15]
  | 17 => [1, 3, 13]
  | 18 => [3, 15]
  | 19 => [19]
  | 20 => [1, 19]
  | 21 => [1, 5, 15]
  | 22 => [3, 19]
  | 23 => [23]
  | 24 => [1, 23]
  | 25 => [1, 5, 19]
  | 26 => [3, 23]
  | 27 => [1, 3, 23]
  | 28 => [5, 23]
  | 29 => [1, 5, 23]
  | 31 => [3, 5, 23]
  | 32 => [13, 19]
  | 33 => [1, 13, 19]
  | 34 => [15, 19]
  | 35 => [1, 15, 19]
  | 36 => [13, 23]
  | 37 => [1, 13, 23]
  | 38 => [15, 23]
  | 39 => [39]
  | 40 => [1, 39]
  | 41 => [3, 15, 23]
  | 42 => [3, 39]
  | 43 => [1, 3, 39]
  | 44 => [5, 39]
  | 45 => [1, 5, 39]
  | 46 => [1, 3, 19, 23]
  | 47 => [3, 5, 39]
  | 48 => [1, 3, 5, 39]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 7 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 30 => 1
  | 49 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 50 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 85215 % x = 0 ∧ x < 85215 := by decide

private lemma shift_ok : ∀ b, b < 50 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 3 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
    have h2 := List.all_eq_true.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 85215 ∣ B) (hB : 85215 ≤ B) (hb : b < 50) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 85215 ≤ A) (hP0 : 85215 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 4 * q + 99 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 50 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 50) q
  have hml := Nat.mod_lt (t - 50) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 50 ≤ a ∧ a ≤ 4 * q + 49 ∧
      (b < 50 → bad b = false) ∧ q * b + 50 ≤ t := by
    by_cases hbad : (t - 50) / q < 50 ∧ bad ((t - 50) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 50) / q) ≤ q * 3 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 50) / q) ≤ q * ((t - 50) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 50) / q - shf ((t - 50) / q)) =
          q * ((t - 50) / q) - q * shf ((t - 50) / q) := Nat.mul_sub _ _ _
      exact ⟨50 + (t - 50) % q + q * shf ((t - 50) / q), (t - 50) / q - shf ((t - 50) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨50 + (t - 50) % q, (t - 50) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 50) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 50 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 50 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 85215 ≤ A) (hP0 : 85215 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 4 * q + 99 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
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

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1892/1000 -/

private lemma grow' {A q : ℕ} (hA : 85215 ≤ A) (hP0 : 85215 ∣ A) (hP : PP A)
    (hr : 1892 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q)
    (h1 : 4 * q + 99 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1892 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 100 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1892 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 25 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 85215 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1892 * A) = 1892 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1892 * (A * q ^ e) = (1892 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 85215 ≤ A) (hP0 : 85215 ∣ A) (hP : PP A)
    (hr : 1892 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 25 ≤ q) (hs : 5 * q + 111 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1892 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 5 * QB + 111 ≤ M + 5) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 5 * q + 111 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 85215 ≤ A) (hP0 : 85215 ∣ A) (hP : PP A)
    (hr0 : 1892 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 31 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 78 ≤ g) (hho : holesOK g = true)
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
  have k3 : r * 78 ≤ r * g := Nat.mul_le_mul_left r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 4 * r + 99 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 85215 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 85215 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 50 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 100) ||
    containedB [(50, S - P - 50)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1892 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1892 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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

private def svL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private def svP : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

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
  nle (2 * den) (num) || (nle (78) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (4 * min cap ((2 * A - 1) / d) + 99 + A) (S) &&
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
  | n + 1, q, cap, num, den => nlt (cap) (q ^ (j + 1)) || nle (num * tN q j) (2 * den * tD q j) ||
      ((sv q || eloop rec j q cap num den 100 q (q + 1)) && qloop rec j n (q + 2) cap num den)

private def jmp (lo num den : ℕ) : ℕ := max lo (2 * ((num / (2 * den - num) + 1) / 2) + 1)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => nle (2 * den) (num) || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den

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

private lemma gBB_succ {k lo cap num den J : ℕ} (hJ : jmp lo num den = J)
    (h : qloop (gBB k) (k + 1) 100000 J cap num den = true) :
    gBB (k + 1) lo cap num den = true := by
  rw [gBB, hJ, h]; simp

private def tailC : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, lo, A, N => ∃ r f, N = A * r ^ f ∧ r.Prime ∧ lo ≤ r ∧ ¬ r ∣ A ∧ 0 < f ∧
      PP A ∧ 1892 * A ≤ 1000 * ∑ d ∈ A.divisors, d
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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 85215 ≤ A → 85215 ∣ A → 31 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 78 ≤ g → holesOK g = true →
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
    4 * r + 99 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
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
  have hJ := Nat.mul_le_mul_left 4 hmin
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
      have hm : gap ∈ holes := List.contains_iff_mem.mp ((bad_contains _).symm.trans hb)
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 85215 ≤ A) (hP0 : 85215 ∣ A) (hP : PP A)
    (hr0 : 1892 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 25 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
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
  have hP0N : 85215 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 85215 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 50 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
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

private lemma tNtD_base {a b : ℕ} (h : a ≤ b) (h1 : 1 ≤ a) : b * (a - 1) ≤ a * (b - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = x + 1 + y := ⟨b - (x + 1), by omega⟩
  rw [show x + 1 + y - 1 = x + y by omega, Nat.add_sub_cancel]
  nlinarith

private lemma tNtD_mono : ∀ (k a b : ℕ), a ≤ b → 1 ≤ a → tN b k * tD a k ≤ tN a k * tD b k
  | 0, a, b, h, h1 => by
    simp only [tN, tD]
    exact tNtD_base h h1
  | k + 1, a, b, h, h1 => by
    simp only [tN, tD]
    have ih := tNtD_mono k (a + 2) (b + 2) (by omega) (by omega)
    have h0 := tNtD_base h h1
    calc b * tN (b + 2) k * ((a - 1) * tD (a + 2) k)
        = (b * (a - 1)) * (tN (b + 2) k * tD (a + 2) k) := by ring
      _ ≤ (a * (b - 1)) * (tN (a + 2) k * tD (b + 2) k) := Nat.mul_le_mul h0 ih
      _ = a * tN (a + 2) k * ((b - 1) * tD (b + 2) k) := by ring

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 85215 ≤ A → 85215 ∣ A → 25 ≤ lo → 31 ≤ lo + 2 * k →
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
    have hAq : 85215 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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

/- The link: n = 3^1 * 5^e * 13^e * 19^e * 23^e times 4 further primes, the first at least 25. -/

private def PF (b1 b2 b3 b4 : ℕ) : ℕ := 3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 19 ^ b3 * 23 ^ b4

private def SF (b1 b2 b3 b4 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 5 b1 * sigmaPE 13 b2 * sigmaPE 19 b3 * sigmaPE 23 b4

private lemma sigPF (b1 b2 b3 b4 : ℕ) : ∑ d ∈ (PF b1 b2 b3 b4).divisors, d = SF b1 b2 b3 b4 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 19 ^ b3) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b4,
    sig_mul_pow (A := 3 ^ 1 * 5 ^ b1 * 13 ^ b2) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 5 ^ b1) (q := 13) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 5) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 b4 q : ℕ} (hq : q.Prime) (h : 23 < q) : ¬ q ∣ PF b1 b2 b3 b4 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 85215 ≤ PF b1 b2 b3 b4 := by
  unfold PF
  calc (85215 : ℕ) = 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 19 ^ b3 * 23 ^ b4 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : 85215 ∣ PF b1 b2 b3 b4 := by
  unfold PF
  rw [show (85215 : ℕ) = 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 19 hb3)) (pow_dvd_pow 23 hb4))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b1 _b2 _b3 _b4 q : ℕ) : Bool :=
  (decide (2 ≤ b1) && decide (29 ≤ q)) ||
  ((b1 == 1 && decide (33 ≤ q)))

private def caseOK (b1 b2 b3 b4 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 b4 q ||
  (decide (78 ≤ Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e)))) ||
  gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e) ||
  decide (SF b1 b2 b3 b4 * tN q 3 ≤ 2 * PF b1 b2 b3 b4 * tD q 3)

private def qsR (b1 b2 b3 b4 lo cnt : ℕ) : Bool :=
  (List.range' lo cnt 2).all (fun q => smallDiv q || (List.range' 1 8).all (fun e => caseOK b1 b2 b3 b4 q e))

private def qsOK (b1 b2 b3 b4 : ℕ) : Bool := qsR b1 b2 b3 b4 25 5191

private def boxOK (b1 b2 b3 b4 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 * 606825 < 10 ^ 21) || decide (2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4) ||
    qsOK b1 b2 b3 b4

private lemma box_of {b1 b2 b3 b4 : ℕ} (hq : qsOK b1 b2 b3 b4 = true) : boxOK b1 b2 b3 b4 = true := by
  simp only [boxOK, hq, Bool.or_true]

private lemma qs_cut {b1 b2 b3 b4 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 b4 25 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 b3 b4 * (25 + 2 * c) * RQ (25 + 2 * c)) : qsOK b1 b2 b3 b4 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 25 + 2 * c ≤ 25 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    rw [List.mem_range'_1] at he
    have k0 : 25 + 2 * i ≤ (25 + 2 * i) ^ e := Nat.le_self_pow (by omega) _
    have k1 : PF b1 b2 b3 b4 * (25 + 2 * c) * RQ (25 + 2 * c) ≤ PF b1 b2 b3 b4 * (25 + 2 * i) ^ e * RQ (25 + 2 * i) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 b3 b4 * (25 + 2 * i) ^ e * RQ (25 + 2 * i) < 10 ^ 21) by omega, decide_false, Bool.not_false, Bool.true_or]

private lemma qs_cutA {b1 b2 b3 b4 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 b4 25 c = true)
    (hcut : SF b1 b2 b3 b4 * tN (25 + 2 * c) 3 ≤ 2 * PF b1 b2 b3 b4 * tD (25 + 2 * c) 3) : qsOK b1 b2 b3 b4 = true := by
  unfold qsOK qsR at *
  rw [List.all_eq_true] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hq
  by_cases hic : i < c
  · exact h1 _ (List.mem_range'.mpr ⟨i, hic, rfl⟩)
  · have hqq : 25 + 2 * c ≤ 25 + 2 * i := by omega
    refine Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mpr fun e he => ?_))
    have hm := tNtD_mono 3 _ _ hqq (by omega)
    have hD := tD_pos 3 (25 + 2 * c) (by omega)
    have k1 : SF b1 b2 b3 b4 * tN (25 + 2 * i) 3 ≤ 2 * PF b1 b2 b3 b4 * tD (25 + 2 * i) 3 := by
      have k2 := Nat.mul_le_mul_right (tD (25 + 2 * i) 3) hcut
      refine Nat.le_of_mul_le_mul_right ?_ hD
      calc SF b1 b2 b3 b4 * tN (25 + 2 * i) 3 * tD (25 + 2 * c) 3
          = SF b1 b2 b3 b4 * (tN (25 + 2 * i) 3 * tD (25 + 2 * c) 3) := by ring
        _ ≤ SF b1 b2 b3 b4 * (tN (25 + 2 * c) 3 * tD (25 + 2 * i) 3) := Nat.mul_le_mul_left _ hm
        _ = SF b1 b2 b3 b4 * tN (25 + 2 * c) 3 * tD (25 + 2 * i) 3 := by ring
        _ ≤ 2 * PF b1 b2 b3 b4 * tD (25 + 2 * c) 3 * tD (25 + 2 * i) 3 := k2
        _ = 2 * PF b1 b2 b3 b4 * tD (25 + 2 * i) 3 * tD (25 + 2 * c) 3 := by ring
    unfold caseOK
    simp only [k1, decide_true, Bool.or_true]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 50 + 50 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 100 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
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
  have low : ∀ t, 50 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 50 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 50 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 50 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 50 + m * q ^ a) = q * ((t - w) / q) + 50 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 50 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
          rw [e1]; omega
        exact Nat.le_of_mul_le_mul_left k1 hq.pos
      obtain ⟨V, hV, hVs⟩ := hP _ hs1lo hs1hi
      obtain ⟨T, hT, hTs⟩ := combine hm hq hqm (dvd_mul_right m _) hApos hU hV
      exact ⟨T, hT, by rw [hTs, hUs, hVs]; omega⟩
  intro t ht htle
  rw [hN] at htle ⊢
  rw [hσN] at htle
  rw [hσN] at hsN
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

private lemma run5 : ∀ s, 55 ≤ s → s ≤ 55 + 5 - 1 → ∃ U ⊆ (17043 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [57, 39, 23, 19, 13, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp5 {m a : ℕ} (hqm : ¬ 5 ∣ m) (hm0 : 17043 ∣ m) (ha : 1 ≤ a) (hA : 85215 ≤ m * 5 ^ a)
    (hP : PP (m * 5 ^ a)) (hr : 1892 * (m * 5 ^ a) ≤ 1000 * ∑ d ∈ (m * 5 ^ a).divisors, d) :
    PP (m * 5 ^ (a + 1)) ∧ 1892 * (m * 5 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 5 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 5) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 5 k
  have k1 : (∑ d ∈ m.divisors, d) * (5 + 1) ≤ ∑ d ∈ (m * 5 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 5 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 5 * ∑ d ∈ (m * 5 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 5 ^ (k + 1 + 1) = 5 * (m * 5 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 55 ≤ s → s ≤ 55 + 5 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run5 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run13 : ∀ s, 72 ≤ s → s ≤ 72 + 13 - 1 → ∃ U ⊆ (6555 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [69, 57, 23, 19, 15, 5, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp13 {m a : ℕ} (hqm : ¬ 13 ∣ m) (hm0 : 6555 ∣ m) (ha : 1 ≤ a) (hA : 85215 ≤ m * 13 ^ a)
    (hP : PP (m * 13 ^ a)) (hr : 1892 * (m * 13 ^ a) ≤ 1000 * ∑ d ∈ (m * 13 ^ a).divisors, d) :
    PP (m * 13 ^ (a + 1)) ∧ 1892 * (m * 13 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 13 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 13) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 13 k
  have k1 : (∑ d ∈ m.divisors, d) * (13 + 1) ≤ ∑ d ∈ (m * 13 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 13 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 13 * ∑ d ∈ (m * 13 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 13 ^ (k + 1 + 1) = 13 * (m * 13 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 72 ≤ s → s ≤ 72 + 13 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run13 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run19 : ∀ s, 65 ≤ s → s ≤ 65 + 19 - 1 → ∃ U ⊆ (4485 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [65, 39, 23, 15, 13, 5, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 4485 ∣ m) (ha : 1 ≤ a) (hA : 85215 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1892 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1892 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 19) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 19 k
  have k1 : (∑ d ∈ m.divisors, d) * (19 + 1) ≤ ∑ d ∈ (m * 19 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 19 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 19 * ∑ d ∈ (m * 19 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 19 ^ (k + 1 + 1) = 19 * (m * 19 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 65 ≤ s → s ≤ 65 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run23 : ∀ s, 50 ≤ s → s ≤ 50 + 23 - 1 → ∃ U ⊆ (3705 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [65, 57, 39, 19, 15, 13, 5, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp23 {m a : ℕ} (hqm : ¬ 23 ∣ m) (hm0 : 3705 ∣ m) (ha : 1 ≤ a) (hA : 85215 ≤ m * 23 ^ a)
    (hP : PP (m * 23 ^ a)) (hr : 1892 * (m * 23 ^ a) ≤ 1000 * ∑ d ∈ (m * 23 ^ a).divisors, d) :
    PP (m * 23 ^ (a + 1)) ∧ 1892 * (m * 23 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 23 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 23) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 23 k
  have k1 : (∑ d ∈ m.divisors, d) * (23 + 1) ≤ ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 23 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 23 * ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 23 ^ (k + 1 + 1) = 23 * (m * 23 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 50 ≤ s → s ≤ 50 + 23 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run23 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 1 1 1 1) ∧ 1892 * PF 1 1 1 1 ≤ 1000 * ∑ d ∈ (PF 1 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 1 1 1 1) (fs := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1)]) (by decide +kernel)

private lemma ppS1 {b1 : ℕ} (hb1 : 1 ≤ b1) : PP (PF b1 1 1 1) ∧ 1892 * PF b1 1 1 1 ≤ 1000 * ∑ d ∈ (PF b1 1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 1 = (3 ^ 1 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1) * 5 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 17043 ∣ 3 ^ 1 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1 := by norm_num
    have hA : 85215 ≤ (3 ^ 1 * 13 ^ 1 * 19 ^ 1 * 23 ^ 1) * 5 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _)
    exact bp5 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 13 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 19 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 5 ∣ 23 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b1 b2 1 1) ∧ 1892 * PF b1 b2 1 1 ≤ 1000 * ∑ d ∈ (PF b1 b2 1 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS1 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 x 1 1 = (3 ^ 1 * 5 ^ b1 * 19 ^ 1 * 23 ^ 1) * 13 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 6555 ∣ 3 ^ 1 * 5 ^ b1 * 19 ^ 1 * 23 ^ 1 := by
      rw [show (6555 : ℕ) = 3 ^ 1 * 5 ^ 1 * 19 ^ 1 * 23 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (dvd_refl _)) (dvd_refl _))
    have hA : 85215 ≤ (3 ^ 1 * 5 ^ b1 * 19 ^ 1 * 23 ^ 1) * 13 ^ n := by rw [← e1]; exact P0_le hb1 hn (le_refl _) (le_refl _)
    exact bp13 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 5 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 19 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 13 ∣ 23 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b1 b2 b3 1) ∧ 1892 * PF b1 b2 b3 1 ≤ 1000 * ∑ d ∈ (PF b1 b2 b3 1).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS2 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 b2 x 1 = (3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 23 ^ 1) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 4485 ∣ 3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 23 ^ 1 := by
      rw [show (4485 : ℕ) = 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 23 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 13 hb2)) (dvd_refl _))
    have hA : 85215 ≤ (3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 23 ^ 1) * 19 ^ n := by rw [← e1]; exact P0_le hb1 hb2 hn (le_refl _)
    exact bp19 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 5 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 13 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 19 ∣ 23 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : PP (PF b1 b2 b3 b4) ∧ 1892 * PF b1 b2 b3 b4 ≤ 1000 * ∑ d ∈ (PF b1 b2 b3 b4).divisors, d := by
  induction b4, hb4 using Nat.le_induction with
  | base => exact ppS3 hb1 hb2 hb3
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 b2 b3 x = (3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 19 ^ b3) * 23 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 3705 ∣ 3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 19 ^ b3 := by
      rw [show (3705 : ℕ) = 3 ^ 1 * 5 ^ 1 * 13 ^ 1 * 19 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 5 hb1)) (pow_dvd_pow 13 hb2)) (pow_dvd_pow 19 hb3))
    have hA : 85215 ≤ (3 ^ 1 * 5 ^ b1 * 13 ^ b2 * 19 ^ b3) * 23 ^ n := by rw [← e1]; exact P0_le hb1 hb2 hb3 hn
    exact bp23 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 5 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 13 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 19 ^ b3)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b1 b2 b3 b4 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 b4 lo a = true) (h2 : qsR b1 b2 b3 b4 (lo + 2 * a) c = true) : qsR b1 b2 b3 b4 lo (a + c) = true := by
  unfold qsR at *
  rw [← List.range'_append, List.all_append, h1, h2, Bool.and_self]

private lemma caseOK_of {b1 b2 b3 b4 q e : ℕ} (h : gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e) = true) : caseOK b1 b2 b3 b4 q e = true := by
  unfold caseOK
  simp only [h, Bool.or_true, Bool.true_or]

private def QS2 : PLift (qsR 1 1 1 1 25 2 = true) := ⟨by decide +kernel⟩
private def T3 : PLift (qloop (gBB 1) 2 99953 141 404655971609337 4838400 2471235 = true) := ⟨by decide +kernel⟩
private def S4 : PLift (segQ (gBB 1) 2 404655971609337 4838400 2471235 22 97 = true) := ⟨by decide +kernel⟩
private def S5 : PLift (segQ (gBB 1) 2 404655971609337 4838400 2471235 19 59 = true) := ⟨by decide +kernel⟩
private def S6 : PLift (segQ (gBB 1) 2 404655971609337 4838400 2471235 6 47 = true) := ⟨by decide +kernel⟩
private lemma O7 : gBB 2 31 404655971609337 4838400 2471235 = true :=
  gBB_succ (k := 1) (J := 47) (by decide +kernel) (qloop_seg (gBB 1) 2 404655971609337 4838400 2471235 6 99994 47 S6.down (qloop_seg (gBB 1) 2 404655971609337 4838400 2471235 19 99975 59 S5.down (qloop_seg (gBB 1) 2 404655971609337 4838400 2471235 22 99953 97 S4.down T3.down)))

private def C8 : PLift (caseOK 1 1 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def T9 : PLift (qloop (gBB 1) 2 99951 149 481160489428 4073932800 2078308635 = true) := ⟨by decide +kernel⟩
private def S10 : PLift (segQ (gBB 1) 2 481160489428 4073932800 2078308635 21 107 = true) := ⟨by decide +kernel⟩
private def S11 : PLift (segQ (gBB 1) 2 481160489428 4073932800 2078308635 28 51 = true) := ⟨by decide +kernel⟩
private lemma O12 : gBB 2 31 481160489428 4073932800 2078308635 = true :=
  gBB_succ (k := 1) (J := 51) (by decide +kernel) (qloop_seg (gBB 1) 2 481160489428 4073932800 2078308635 28 99972 51 S11.down (qloop_seg (gBB 1) 2 481160489428 4073932800 2078308635 21 99951 107 S10.down T9.down))

private def C13 : PLift (caseOK 1 1 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C14 : PLift (caseOK 1 1 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C15 : PLift (caseOK 1 1 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C16 : PLift (caseOK 1 1 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C17 : PLift (caseOK 1 1 1 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH18 : qsR 1 1 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O7)
    · exact C8.down
    · exact (caseOK_of (q := 29) (e := 3) O12)
    · exact C13.down
    · exact C14.down
    · exact C15.down
    · exact C16.down
    · exact C17.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T19 : PLift (qloop (gBB 1) 2 99958 127 378549134731315 5160960 2641665 = true) := ⟨by decide +kernel⟩
private def S20 : PLift (segQ (gBB 1) 2 378549134731315 5160960 2641665 28 71 = true) := ⟨by decide +kernel⟩
private def S21 : PLift (segQ (gBB 1) 2 378549134731315 5160960 2641665 14 43 = true) := ⟨by decide +kernel⟩
private lemma O22 : gBB 2 33 378549134731315 5160960 2641665 = true :=
  gBB_succ (k := 1) (J := 43) (by decide +kernel) (qloop_seg (gBB 1) 2 378549134731315 5160960 2641665 14 99986 43 S21.down (qloop_seg (gBB 1) 2 378549134731315 5160960 2641665 28 99958 71 S20.down T19.down))

private def T23 : PLift (qloop (gBB 1) 2 99956 133 12211262410687 160151040 81891615 = true) := ⟨by decide +kernel⟩
private def S24 : PLift (segQ (gBB 1) 2 12211262410687 160151040 81891615 16 101 = true) := ⟨by decide +kernel⟩
private def S25 : PLift (segQ (gBB 1) 2 12211262410687 160151040 81891615 28 45 = true) := ⟨by decide +kernel⟩
private lemma O26 : gBB 2 33 12211262410687 160151040 81891615 = true :=
  gBB_succ (k := 1) (J := 45) (by decide +kernel) (qloop_seg (gBB 1) 2 12211262410687 160151040 81891615 28 99972 45 S25.down (qloop_seg (gBB 1) 2 12211262410687 160151040 81891615 16 99956 101 S24.down T23.down))

private def C27 : PLift (caseOK 1 1 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C28 : PLift (caseOK 1 1 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C29 : PLift (caseOK 1 1 1 1 31 5 = true) := ⟨by decide +kernel⟩
private def C30 : PLift (caseOK 1 1 1 1 31 6 = true) := ⟨by decide +kernel⟩
private def C31 : PLift (caseOK 1 1 1 1 31 7 = true) := ⟨by decide +kernel⟩
private def C32 : PLift (caseOK 1 1 1 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH33 : qsR 1 1 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O22)
    · exact (caseOK_of (q := 31) (e := 2) O26)
    · exact C27.down
    · exact C28.down
    · exact C29.down
    · exact C30.down
    · exact C31.down
    · exact C32.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS34 : PLift (qsR 1 1 1 1 33 19 = true) := ⟨by decide +kernel⟩
private def X0 : PLift (boxOK 1 1 1 1 = true) := ⟨box_of (qs_cutA 23 (qs_split 25 2 21 QS2.down (qs_split 29 1 20 QH18 (qs_split 31 1 19 QH33 QS34.down))) (by decide +kernel))⟩

private def QS36 : PLift (qsR 1 1 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def T37 : PLift (qloop (gBB 1) 2 99949 153 17593737896058 111484800 56838405 = true) := ⟨by decide +kernel⟩
private def S38 : PLift (segQ (gBB 1) 2 17593737896058 111484800 56838405 46 61 = true) := ⟨by decide +kernel⟩
private def S39 : PLift (segQ (gBB 1) 2 17593737896058 111484800 56838405 5 51 = true) := ⟨by decide +kernel⟩
private lemma O40 : gBB 2 31 17593737896058 111484800 56838405 = true :=
  gBB_succ (k := 1) (J := 51) (by decide +kernel) (qloop_seg (gBB 1) 2 17593737896058 111484800 56838405 5 99995 51 S39.down (qloop_seg (gBB 1) 2 17593737896058 111484800 56838405 46 99949 61 S38.down T37.down))

private def C41 : PLift (caseOK 1 1 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def C42 : PLift (caseOK 1 1 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C43 : PLift (caseOK 1 1 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C44 : PLift (caseOK 1 1 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C45 : PLift (caseOK 1 1 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C46 : PLift (caseOK 1 1 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C47 : PLift (caseOK 1 1 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH48 : qsR 1 1 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O40)
    · exact C41.down
    · exact C42.down
    · exact C43.down
    · exact C44.down
    · exact C45.down
    · exact C46.down
    · exact C47.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def H49 : PLift ((gtest 5708021760 2855639865 || gBB 1 49 350184213442 5708021760 2855639865) = true) := ⟨by decide +kernel⟩
private def H50 : PLift ((gtest 268395939840 134215073655 || gBB 1 49 7450727945 268395939840 134215073655) = true) := ⟨by decide +kernel⟩
private def H51 : PLift ((gtest 12614728089600 6308108461785 || gBB 1 49 158526126 12614728089600 6308108461785) = true) := ⟨by decide +kernel⟩
private def H52 : PLift ((gtest 592892339128320 296481097703895 || gBB 1 49 3372896 592892339128320 296481097703895) = true) := ⟨by decide +kernel⟩
private def H53 : PLift ((gtest 27865940057948160 13934611592083065 || gBB 1 49 71763 27865940057948160 13934611592083065) = true) := ⟨by decide +kernel⟩
private def E54 : PLift (eloop (gBB 1) 2 47 16458658031796 118917120 60758295 95 10779215329 11013546097 = true) := ⟨by decide +kernel⟩
private def T55 : PLift (qloop (gBB 1) 2 99954 139 16458658031796 118917120 60758295 = true) := ⟨by decide +kernel⟩
private def S56 : PLift (segQ (gBB 1) 2 16458658031796 118917120 60758295 45 49 = true) := ⟨by decide +kernel⟩
private lemma O57 : gBB 2 33 16458658031796 118917120 60758295 = true :=
  gBB_succ (k := 1) (J := 47) (by decide +kernel) (qloop_seg (gBB 1) 2 16458658031796 118917120 60758295 1 99999 47 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 16458658031796) (num := 118917120) (den := 60758295) (q := 47) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 16458658031796) (num := 118917120) (den := 60758295) (n := 99) (pw := 47) (s := 48) H49.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 16458658031796) (num := 118917120) (den := 60758295) (n := 98) (pw := 2209) (s := 2257) H50.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 16458658031796) (num := 118917120) (den := 60758295) (n := 97) (pw := 103823) (s := 106080) H51.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 16458658031796) (num := 118917120) (den := 60758295) (n := 96) (pw := 4879681) (s := 4985761) H52.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 47) (cap := 16458658031796) (num := 118917120) (den := 60758295) (n := 95) (pw := 229345007) (s := 234330768) H53.down E54.down)))))) (qloop_seg (gBB 1) 2 16458658031796 118917120 60758295 45 99954 49 S56.down T55.down))

private def C58 : PLift (caseOK 1 1 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C59 : PLift (caseOK 1 1 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C60 : PLift (caseOK 1 1 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C61 : PLift (caseOK 1 1 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C62 : PLift (caseOK 1 1 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C63 : PLift (caseOK 1 1 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C64 : PLift (caseOK 1 1 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH65 : qsR 1 1 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O57)
    · exact C58.down
    · exact C59.down
    · exact C60.down
    · exact C61.down
    · exact C62.down
    · exact C63.down
    · exact C64.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS66 : PLift (qsR 1 1 1 2 33 20 = true) := ⟨by decide +kernel⟩
private def X1 : PLift (boxOK 1 1 1 2 = true) := ⟨box_of (qs_cutA 24 (qs_split 25 2 22 QS36.down (qs_split 29 1 21 QH48 (qs_split 31 1 20 QH65 QS66.down))) (by decide +kernel))⟩

private def QS68 : PLift (qsR 1 1 1 3 25 2 = true) := ⟨by decide +kernel⟩
private def C69 : PLift (caseOK 1 1 1 3 29 1 = true) := ⟨by decide +kernel⟩
private def C70 : PLift (caseOK 1 1 1 3 29 2 = true) := ⟨by decide +kernel⟩
private def C71 : PLift (caseOK 1 1 1 3 29 3 = true) := ⟨by decide +kernel⟩
private def C72 : PLift (caseOK 1 1 1 3 29 4 = true) := ⟨by decide +kernel⟩
private def C73 : PLift (caseOK 1 1 1 3 29 5 = true) := ⟨by decide +kernel⟩
private def C74 : PLift (caseOK 1 1 1 3 29 6 = true) := ⟨by decide +kernel⟩
private def C75 : PLift (caseOK 1 1 1 3 29 7 = true) := ⟨by decide +kernel⟩
private def C76 : PLift (caseOK 1 1 1 3 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH77 : qsR 1 1 1 3 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 1 3 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C69.down
    · exact C70.down
    · exact C71.down
    · exact C72.down
    · exact C73.down
    · exact C74.down
    · exact C75.down
    · exact C76.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 1 3 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C78 : PLift (caseOK 1 1 1 3 31 1 = true) := ⟨by decide +kernel⟩
private def C79 : PLift (caseOK 1 1 1 3 31 2 = true) := ⟨by decide +kernel⟩
private def C80 : PLift (caseOK 1 1 1 3 31 3 = true) := ⟨by decide +kernel⟩
private def C81 : PLift (caseOK 1 1 1 3 31 4 = true) := ⟨by decide +kernel⟩
private def C82 : PLift (caseOK 1 1 1 3 31 5 = true) := ⟨by decide +kernel⟩
private def C83 : PLift (caseOK 1 1 1 3 31 6 = true) := ⟨by decide +kernel⟩
private def C84 : PLift (caseOK 1 1 1 3 31 7 = true) := ⟨by decide +kernel⟩
private def C85 : PLift (caseOK 1 1 1 3 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH86 : qsR 1 1 1 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 1 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C78.down
    · exact C79.down
    · exact C80.down
    · exact C81.down
    · exact C82.down
    · exact C83.down
    · exact C84.down
    · exact C85.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 1 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS87 : PLift (qsR 1 1 1 3 33 20 = true) := ⟨by decide +kernel⟩
private def X2 : PLift (boxOK 1 1 1 3 = true) := ⟨box_of (qs_cutA 24 (qs_split 25 2 22 QS68.down (qs_split 29 1 21 QH77 (qs_split 31 1 20 QH86 QS87.down))) (by decide +kernel))⟩

private def QS89 : PLift (qsR 1 1 1 4 25 2 = true) := ⟨by decide +kernel⟩
private def C90 : PLift (caseOK 1 1 1 4 29 1 = true) := ⟨by decide +kernel⟩
private def C91 : PLift (caseOK 1 1 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def C92 : PLift (caseOK 1 1 1 4 29 3 = true) := ⟨by decide +kernel⟩
private def C93 : PLift (caseOK 1 1 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C94 : PLift (caseOK 1 1 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C95 : PLift (caseOK 1 1 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C96 : PLift (caseOK 1 1 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C97 : PLift (caseOK 1 1 1 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH98 : qsR 1 1 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C90.down
    · exact C91.down
    · exact C92.down
    · exact C93.down
    · exact C94.down
    · exact C95.down
    · exact C96.down
    · exact C97.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C99 : PLift (caseOK 1 1 1 4 31 1 = true) := ⟨by decide +kernel⟩
private def C100 : PLift (caseOK 1 1 1 4 31 2 = true) := ⟨by decide +kernel⟩
private def C101 : PLift (caseOK 1 1 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C102 : PLift (caseOK 1 1 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C103 : PLift (caseOK 1 1 1 4 31 5 = true) := ⟨by decide +kernel⟩
private def C104 : PLift (caseOK 1 1 1 4 31 6 = true) := ⟨by decide +kernel⟩
private def C105 : PLift (caseOK 1 1 1 4 31 7 = true) := ⟨by decide +kernel⟩
private def C106 : PLift (caseOK 1 1 1 4 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH107 : qsR 1 1 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C99.down
    · exact C100.down
    · exact C101.down
    · exact C102.down
    · exact C103.down
    · exact C104.down
    · exact C105.down
    · exact C106.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS108 : PLift (qsR 1 1 1 4 33 20 = true) := ⟨by decide +kernel⟩
private def X3 : PLift (boxOK 1 1 1 4 = true) := ⟨box_of (qs_cutA 24 (qs_split 25 2 22 QS89.down (qs_split 29 1 21 QH98 (qs_split 31 1 20 QH107 QS108.down))) (by decide +kernel))⟩

private def X4 : PLift (boxOK 1 1 1 5 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 1 1 1 6 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 1 1 1 7 = true) := ⟨box_of (qs_cutA 24 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 1 1 1 8 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def QS110 : PLift (qsR 1 1 2 1 25 2 = true) := ⟨by decide +kernel⟩
private def T111 : PLift (qloop (gBB 1) 2 99947 161 21297682716280 92171520 46953465 = true) := ⟨by decide +kernel⟩
private def S112 : PLift (segQ (gBB 1) 2 21297682716280 92171520 46953465 41 79 = true) := ⟨by decide +kernel⟩
private def S113 : PLift (segQ (gBB 1) 2 21297682716280 92171520 46953465 12 55 = true) := ⟨by decide +kernel⟩
private lemma O114 : gBB 2 31 21297682716280 92171520 46953465 = true :=
  gBB_succ (k := 1) (J := 55) (by decide +kernel) (qloop_seg (gBB 1) 2 21297682716280 92171520 46953465 12 99988 55 S113.down (qloop_seg (gBB 1) 2 21297682716280 92171520 46953465 41 99947 79 S112.down T111.down))

private def C115 : PLift (caseOK 1 1 2 1 29 2 = true) := ⟨by decide +kernel⟩
private def C116 : PLift (caseOK 1 1 2 1 29 3 = true) := ⟨by decide +kernel⟩
private def C117 : PLift (caseOK 1 1 2 1 29 4 = true) := ⟨by decide +kernel⟩
private def C118 : PLift (caseOK 1 1 2 1 29 5 = true) := ⟨by decide +kernel⟩
private def C119 : PLift (caseOK 1 1 2 1 29 6 = true) := ⟨by decide +kernel⟩
private def C120 : PLift (caseOK 1 1 2 1 29 7 = true) := ⟨by decide +kernel⟩
private def C121 : PLift (caseOK 1 1 2 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH122 : qsR 1 1 2 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 2 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O114)
    · exact C115.down
    · exact C116.down
    · exact C117.down
    · exact C118.down
    · exact C119.down
    · exact C120.down
    · exact C121.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 2 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T123 : PLift (qloop (gBB 1) 2 99953 143 19923638670069 98316288 50191635 = true) := ⟨by decide +kernel⟩
private def S124 : PLift (segQ (gBB 1) 2 19923638670069 98316288 50191635 23 97 = true) := ⟨by decide +kernel⟩
private def S125 : PLift (segQ (gBB 1) 2 19923638670069 98316288 50191635 24 49 = true) := ⟨by decide +kernel⟩
private lemma O126 : gBB 2 33 19923638670069 98316288 50191635 = true :=
  gBB_succ (k := 1) (J := 49) (by decide +kernel) (qloop_seg (gBB 1) 2 19923638670069 98316288 50191635 24 99976 49 S125.down (qloop_seg (gBB 1) 2 19923638670069 98316288 50191635 23 99953 97 S124.down T123.down))

private def T127 : PLift (qloop (gBB 1) 2 99950 151 642698021615 3050877312 1555940685 = true) := ⟨by decide +kernel⟩
private def S128 : PLift (segQ (gBB 1) 2 642698021615 3050877312 1555940685 21 109 = true) := ⟨by decide +kernel⟩
private def S129 : PLift (segQ (gBB 1) 2 642698021615 3050877312 1555940685 29 51 = true) := ⟨by decide +kernel⟩
private lemma O130 : gBB 2 33 642698021615 3050877312 1555940685 = true :=
  gBB_succ (k := 1) (J := 51) (by decide +kernel) (qloop_seg (gBB 1) 2 642698021615 3050877312 1555940685 29 99971 51 S129.down (qloop_seg (gBB 1) 2 642698021615 3050877312 1555940685 21 99950 109 S128.down T127.down))

private def C131 : PLift (caseOK 1 1 2 1 31 3 = true) := ⟨by decide +kernel⟩
private def C132 : PLift (caseOK 1 1 2 1 31 4 = true) := ⟨by decide +kernel⟩
private def C133 : PLift (caseOK 1 1 2 1 31 5 = true) := ⟨by decide +kernel⟩
private def C134 : PLift (caseOK 1 1 2 1 31 6 = true) := ⟨by decide +kernel⟩
private def C135 : PLift (caseOK 1 1 2 1 31 7 = true) := ⟨by decide +kernel⟩
private def C136 : PLift (caseOK 1 1 2 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH137 : qsR 1 1 2 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 2 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O126)
    · exact (caseOK_of (q := 31) (e := 2) O130)
    · exact C131.down
    · exact C132.down
    · exact C133.down
    · exact C134.down
    · exact C135.down
    · exact C136.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 2 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS138 : PLift (qsR 1 1 2 1 33 21 = true) := ⟨by decide +kernel⟩
private def X8 : PLift (boxOK 1 1 2 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 25 2 23 QS110.down (qs_split 29 1 22 QH122 (qs_split 31 1 21 QH137 QS138.down))) (by decide +kernel))⟩

private def QS140 : PLift (qsR 1 1 2 2 25 2 = true) := ⟨by decide +kernel⟩
private def T141 : PLift (qloop (gBB 0) 1 86082 55675 15694681441 127427126400 63715852005 = true) := ⟨by decide +kernel⟩
private def S142 : PLift (segQ (gBB 0) 1 15694681441 127427126400 63715852005 450 54775 = true) := ⟨by decide +kernel⟩
private def S143 : PLift (segQ (gBB 0) 1 15694681441 127427126400 63715852005 6750 41275 = true) := ⟨by decide +kernel⟩
private def S144 : PLift (segQ (gBB 0) 1 15694681441 127427126400 63715852005 6718 27839 = true) := ⟨by decide +kernel⟩
private lemma O145 : gBB 1 61 15694681441 127427126400 63715852005 = true :=
  gBB_succ (k := 0) (J := 27839) (by decide +kernel) (qloop_seg (gBB 0) 1 15694681441 127427126400 63715852005 6718 93282 27839 S144.down (qloop_seg (gBB 0) 1 15694681441 127427126400 63715852005 6750 86532 41275 S143.down (qloop_seg (gBB 0) 1 15694681441 127427126400 63715852005 450 86082 54775 S142.down T141.down)))

private def H146 : PLift ((gtest 7520324243040 3759235268295 || gBB 1 61 266011549 7520324243040 3759235268295) = true) := ⟨by decide +kernel⟩
private def H147 : PLift ((gtest 443701254124800 221794880829405 || gBB 1 61 4508670 443701254124800 221794880829405) = true) := ⟨by decide +kernel⟩
private def H148 : PLift ((gtest 26178376117148640 13085897968934895 || gBB 1 61 76418 26178376117148640 13085897968934895) = true) := ⟨by decide +kernel⟩
private def E149 : PLift (eloop (gBB 1) 2 59 925986205055 2123785440 1079929695 96 714924299 727250580 = true) := ⟨by decide +kernel⟩
private def T150 : PLift (qloop (gBB 1) 2 99941 177 925986205055 2123785440 1079929695 = true) := ⟨by decide +kernel⟩
private def S151 : PLift (segQ (gBB 1) 2 925986205055 2123785440 1079929695 34 109 = true) := ⟨by decide +kernel⟩
private def S152 : PLift (segQ (gBB 1) 2 925986205055 2123785440 1079929695 24 61 = true) := ⟨by decide +kernel⟩
private lemma O153 : gBB 2 31 925986205055 2123785440 1079929695 = true :=
  gBB_succ (k := 1) (J := 59) (by decide +kernel) (qloop_seg (gBB 1) 2 925986205055 2123785440 1079929695 1 99999 59 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 925986205055) (num := 2123785440) (den := 1079929695) (q := 59) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 59) (cap := 925986205055) (num := 2123785440) (den := 1079929695) (n := 99) (pw := 59) (s := 60) (rec_ok (a := gtest 127427126400 63715852005) O145) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 59) (cap := 925986205055) (num := 2123785440) (den := 1079929695) (n := 98) (pw := 3481) (s := 3541) H146.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 59) (cap := 925986205055) (num := 2123785440) (den := 1079929695) (n := 97) (pw := 205379) (s := 208920) H147.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 59) (cap := 925986205055) (num := 2123785440) (den := 1079929695) (n := 96) (pw := 12117361) (s := 12326281) H148.down E149.down))))) (qloop_seg (gBB 1) 2 925986205055 2123785440 1079929695 24 99975 61 S152.down (qloop_seg (gBB 1) 2 925986205055 2123785440 1079929695 34 99941 109 S151.down T150.down)))

private def C154 : PLift (caseOK 1 1 2 2 29 2 = true) := ⟨by decide +kernel⟩
private def C155 : PLift (caseOK 1 1 2 2 29 3 = true) := ⟨by decide +kernel⟩
private def C156 : PLift (caseOK 1 1 2 2 29 4 = true) := ⟨by decide +kernel⟩
private def C157 : PLift (caseOK 1 1 2 2 29 5 = true) := ⟨by decide +kernel⟩
private def C158 : PLift (caseOK 1 1 2 2 29 6 = true) := ⟨by decide +kernel⟩
private def C159 : PLift (caseOK 1 1 2 2 29 7 = true) := ⟨by decide +kernel⟩
private def C160 : PLift (caseOK 1 1 2 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH161 : qsR 1 1 2 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 2 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O153)
    · exact C154.down
    · exact C155.down
    · exact C156.down
    · exact C157.down
    · exact C158.down
    · exact C159.down
    · exact C160.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 2 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T162 : PLift (qloop (gBB 1) 2 99948 157 866245159568 2265371136 1154407605 = true) := ⟨by decide +kernel⟩
private def S163 : PLift (segQ (gBB 1) 2 866245159568 2265371136 1154407605 25 107 = true) := ⟨by decide +kernel⟩
private def S164 : PLift (segQ (gBB 1) 2 866245159568 2265371136 1154407605 27 53 = true) := ⟨by decide +kernel⟩
private lemma O165 : gBB 2 33 866245159568 2265371136 1154407605 = true :=
  gBB_succ (k := 1) (J := 53) (by decide +kernel) (qloop_seg (gBB 1) 2 866245159568 2265371136 1154407605 27 99973 53 S164.down (qloop_seg (gBB 1) 2 866245159568 2265371136 1154407605 25 99948 107 S163.down T162.down))

private def C166 : PLift (caseOK 1 1 2 2 31 2 = true) := ⟨by decide +kernel⟩
private def C167 : PLift (caseOK 1 1 2 2 31 3 = true) := ⟨by decide +kernel⟩
private def C168 : PLift (caseOK 1 1 2 2 31 4 = true) := ⟨by decide +kernel⟩
private def C169 : PLift (caseOK 1 1 2 2 31 5 = true) := ⟨by decide +kernel⟩
private def C170 : PLift (caseOK 1 1 2 2 31 6 = true) := ⟨by decide +kernel⟩
private def C171 : PLift (caseOK 1 1 2 2 31 7 = true) := ⟨by decide +kernel⟩
private def C172 : PLift (caseOK 1 1 2 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH173 : qsR 1 1 2 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 2 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O165)
    · exact C166.down
    · exact C167.down
    · exact C168.down
    · exact C169.down
    · exact C170.down
    · exact C171.down
    · exact C172.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 2 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS174 : PLift (qsR 1 1 2 2 33 22 = true) := ⟨by decide +kernel⟩
private def X9 : PLift (boxOK 1 1 2 2 = true) := ⟨box_of (qs_cutA 26 (qs_split 25 2 24 QS140.down (qs_split 29 1 23 QH161 (qs_split 31 1 22 QH173 QS174.down))) (by decide +kernel))⟩

private def QS176 : PLift (qsR 1 1 2 3 25 2 = true) := ⟨by decide +kernel⟩
private def C177 : PLift (caseOK 1 1 2 3 29 1 = true) := ⟨by decide +kernel⟩
private def C178 : PLift (caseOK 1 1 2 3 29 2 = true) := ⟨by decide +kernel⟩
private def C179 : PLift (caseOK 1 1 2 3 29 3 = true) := ⟨by decide +kernel⟩
private def C180 : PLift (caseOK 1 1 2 3 29 4 = true) := ⟨by decide +kernel⟩
private def C181 : PLift (caseOK 1 1 2 3 29 5 = true) := ⟨by decide +kernel⟩
private def C182 : PLift (caseOK 1 1 2 3 29 6 = true) := ⟨by decide +kernel⟩
private def C183 : PLift (caseOK 1 1 2 3 29 7 = true) := ⟨by decide +kernel⟩
private def C184 : PLift (caseOK 1 1 2 3 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH185 : qsR 1 1 2 3 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 2 3 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C177.down
    · exact C178.down
    · exact C179.down
    · exact C180.down
    · exact C181.down
    · exact C182.down
    · exact C183.down
    · exact C184.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 2 3 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C186 : PLift (caseOK 1 1 2 3 31 1 = true) := ⟨by decide +kernel⟩
private def C187 : PLift (caseOK 1 1 2 3 31 2 = true) := ⟨by decide +kernel⟩
private def C188 : PLift (caseOK 1 1 2 3 31 3 = true) := ⟨by decide +kernel⟩
private def C189 : PLift (caseOK 1 1 2 3 31 4 = true) := ⟨by decide +kernel⟩
private def C190 : PLift (caseOK 1 1 2 3 31 5 = true) := ⟨by decide +kernel⟩
private def C191 : PLift (caseOK 1 1 2 3 31 6 = true) := ⟨by decide +kernel⟩
private def C192 : PLift (caseOK 1 1 2 3 31 7 = true) := ⟨by decide +kernel⟩
private def C193 : PLift (caseOK 1 1 2 3 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH194 : qsR 1 1 2 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 2 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C186.down
    · exact C187.down
    · exact C188.down
    · exact C189.down
    · exact C190.down
    · exact C191.down
    · exact C192.down
    · exact C193.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 2 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS195 : PLift (qsR 1 1 2 3 33 22 = true) := ⟨by decide +kernel⟩
private def X10 : PLift (boxOK 1 1 2 3 = true) := ⟨box_of (qs_cutA 26 (qs_split 25 2 24 QS176.down (qs_split 29 1 23 QH185 (qs_split 31 1 22 QH194 QS195.down))) (by decide +kernel))⟩

private def QS197 : PLift (qsR 1 1 2 4 25 3 = true) := ⟨by decide +kernel⟩
private def QS198 : PLift (qsR 1 1 2 4 31 23 = true) := ⟨by decide +kernel⟩
private def X11 : PLift (boxOK 1 1 2 4 = true) := ⟨box_of (qs_cutA 26 (qs_split 25 3 23 QS197.down QS198.down) (by decide +kernel))⟩

private def X12 : PLift (boxOK 1 1 2 5 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 1 1 2 6 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 1 1 2 7 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def QS200 : PLift (qsR 1 1 3 1 25 2 = true) := ⟨by decide +kernel⟩
private def T201 : PLift (qloop (gBB 1) 2 99947 161 1120930669277 1751500800 892115835 = true) := ⟨by decide +kernel⟩
private def S202 : PLift (segQ (gBB 1) 2 1120930669277 1751500800 892115835 27 107 = true) := ⟨by decide +kernel⟩
private def S203 : PLift (segQ (gBB 1) 2 1120930669277 1751500800 892115835 26 55 = true) := ⟨by decide +kernel⟩
private lemma O204 : gBB 2 31 1120930669277 1751500800 892115835 = true :=
  gBB_succ (k := 1) (J := 55) (by decide +kernel) (qloop_seg (gBB 1) 2 1120930669277 1751500800 892115835 26 99974 55 S203.down (qloop_seg (gBB 1) 2 1120930669277 1751500800 892115835 27 99947 107 S202.down T201.down))

private def C205 : PLift (caseOK 1 1 3 1 29 2 = true) := ⟨by decide +kernel⟩
private def C206 : PLift (caseOK 1 1 3 1 29 3 = true) := ⟨by decide +kernel⟩
private def C207 : PLift (caseOK 1 1 3 1 29 4 = true) := ⟨by decide +kernel⟩
private def C208 : PLift (caseOK 1 1 3 1 29 5 = true) := ⟨by decide +kernel⟩
private def C209 : PLift (caseOK 1 1 3 1 29 6 = true) := ⟨by decide +kernel⟩
private def C210 : PLift (caseOK 1 1 3 1 29 7 = true) := ⟨by decide +kernel⟩
private def C211 : PLift (caseOK 1 1 3 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH212 : qsR 1 1 3 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 3 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O204)
    · exact C205.down
    · exact C206.down
    · exact C207.down
    · exact C208.down
    · exact C209.down
    · exact C210.down
    · exact C211.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 3 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C213 : PLift (caseOK 1 1 3 1 31 1 = true) := ⟨by decide +kernel⟩
private def C214 : PLift (caseOK 1 1 3 1 31 2 = true) := ⟨by decide +kernel⟩
private def C215 : PLift (caseOK 1 1 3 1 31 3 = true) := ⟨by decide +kernel⟩
private def C216 : PLift (caseOK 1 1 3 1 31 4 = true) := ⟨by decide +kernel⟩
private def C217 : PLift (caseOK 1 1 3 1 31 5 = true) := ⟨by decide +kernel⟩
private def C218 : PLift (caseOK 1 1 3 1 31 6 = true) := ⟨by decide +kernel⟩
private def C219 : PLift (caseOK 1 1 3 1 31 7 = true) := ⟨by decide +kernel⟩
private def C220 : PLift (caseOK 1 1 3 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH221 : qsR 1 1 3 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 3 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C213.down
    · exact C214.down
    · exact C215.down
    · exact C216.down
    · exact C217.down
    · exact C218.down
    · exact C219.down
    · exact C220.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 3 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS222 : PLift (qsR 1 1 3 1 33 21 = true) := ⟨by decide +kernel⟩
private def X15 : PLift (boxOK 1 1 3 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 25 2 23 QS200.down (qs_split 29 1 22 QH212 (qs_split 31 1 21 QH221 QS222.down))) (by decide +kernel))⟩

private def QS224 : PLift (qsR 1 1 3 2 25 2 = true) := ⟨by decide +kernel⟩
private def T225 : PLift (qloop (gBB 1) 2 99941 179 48736116055 40357497600 20518664205 = true) := ⟨by decide +kernel⟩
private def S226 : PLift (segQ (gBB 1) 2 48736116055 40357497600 20518664205 59 61 = true) := ⟨by decide +kernel⟩
private lemma O227 : gBB 2 31 48736116055 40357497600 20518664205 = true :=
  gBB_succ (k := 1) (J := 61) (by decide +kernel) (qloop_seg (gBB 1) 2 48736116055 40357497600 20518664205 59 99941 61 S226.down T225.down)

private def C228 : PLift (caseOK 1 1 3 2 29 2 = true) := ⟨by decide +kernel⟩
private def C229 : PLift (caseOK 1 1 3 2 29 3 = true) := ⟨by decide +kernel⟩
private def C230 : PLift (caseOK 1 1 3 2 29 4 = true) := ⟨by decide +kernel⟩
private def C231 : PLift (caseOK 1 1 3 2 29 5 = true) := ⟨by decide +kernel⟩
private def C232 : PLift (caseOK 1 1 3 2 29 6 = true) := ⟨by decide +kernel⟩
private def C233 : PLift (caseOK 1 1 3 2 29 7 = true) := ⟨by decide +kernel⟩
private def C234 : PLift (caseOK 1 1 3 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH235 : qsR 1 1 3 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 3 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O227)
    · exact C228.down
    · exact C229.down
    · exact C230.down
    · exact C231.down
    · exact C232.down
    · exact C233.down
    · exact C234.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 3 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T236 : PLift (qloop (gBB 1) 2 99947 159 45591850503 43047997440 21933744495 = true) := ⟨by decide +kernel⟩
private def S237 : PLift (segQ (gBB 1) 2 45591850503 43047997440 21933744495 35 89 = true) := ⟨by decide +kernel⟩
private def S238 : PLift (segQ (gBB 1) 2 45591850503 43047997440 21933744495 18 53 = true) := ⟨by decide +kernel⟩
private lemma O239 : gBB 2 33 45591850503 43047997440 21933744495 = true :=
  gBB_succ (k := 1) (J := 53) (by decide +kernel) (qloop_seg (gBB 1) 2 45591850503 43047997440 21933744495 18 99982 53 S238.down (qloop_seg (gBB 1) 2 45591850503 43047997440 21933744495 35 99947 89 S237.down T236.down))

private def C240 : PLift (caseOK 1 1 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C241 : PLift (caseOK 1 1 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C242 : PLift (caseOK 1 1 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C243 : PLift (caseOK 1 1 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C244 : PLift (caseOK 1 1 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C245 : PLift (caseOK 1 1 3 2 31 7 = true) := ⟨by decide +kernel⟩
private def C246 : PLift (caseOK 1 1 3 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH247 : qsR 1 1 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O239)
    · exact C240.down
    · exact C241.down
    · exact C242.down
    · exact C243.down
    · exact C244.down
    · exact C245.down
    · exact C246.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS248 : PLift (qsR 1 1 3 2 33 22 = true) := ⟨by decide +kernel⟩
private def X16 : PLift (boxOK 1 1 3 2 = true) := ⟨box_of (qs_cutA 26 (qs_split 25 2 24 QS224.down (qs_split 29 1 23 QH235 (qs_split 31 1 22 QH247 QS248.down))) (by decide +kernel))⟩

private def QS250 : PLift (qsR 1 1 3 3 25 3 = true) := ⟨by decide +kernel⟩
private def QS251 : PLift (qsR 1 1 3 3 31 23 = true) := ⟨by decide +kernel⟩
private def X17 : PLift (boxOK 1 1 3 3 = true) := ⟨box_of (qs_cutA 26 (qs_split 25 3 23 QS250.down QS251.down) (by decide +kernel))⟩

private def X18 : PLift (boxOK 1 1 3 4 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 1 1 3 5 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 1 1 3 6 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def QS253 : PLift (qsR 1 1 4 1 25 2 = true) := ⟨by decide +kernel⟩
private def C254 : PLift (caseOK 1 1 4 1 29 1 = true) := ⟨by decide +kernel⟩
private def C255 : PLift (caseOK 1 1 4 1 29 2 = true) := ⟨by decide +kernel⟩
private def C256 : PLift (caseOK 1 1 4 1 29 3 = true) := ⟨by decide +kernel⟩
private def C257 : PLift (caseOK 1 1 4 1 29 4 = true) := ⟨by decide +kernel⟩
private def C258 : PLift (caseOK 1 1 4 1 29 5 = true) := ⟨by decide +kernel⟩
private def C259 : PLift (caseOK 1 1 4 1 29 6 = true) := ⟨by decide +kernel⟩
private def C260 : PLift (caseOK 1 1 4 1 29 7 = true) := ⟨by decide +kernel⟩
private def C261 : PLift (caseOK 1 1 4 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH262 : qsR 1 1 4 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 4 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C254.down
    · exact C255.down
    · exact C256.down
    · exact C257.down
    · exact C258.down
    · exact C259.down
    · exact C260.down
    · exact C261.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 1 4 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C263 : PLift (caseOK 1 1 4 1 31 1 = true) := ⟨by decide +kernel⟩
private def C264 : PLift (caseOK 1 1 4 1 31 2 = true) := ⟨by decide +kernel⟩
private def C265 : PLift (caseOK 1 1 4 1 31 3 = true) := ⟨by decide +kernel⟩
private def C266 : PLift (caseOK 1 1 4 1 31 4 = true) := ⟨by decide +kernel⟩
private def C267 : PLift (caseOK 1 1 4 1 31 5 = true) := ⟨by decide +kernel⟩
private def C268 : PLift (caseOK 1 1 4 1 31 6 = true) := ⟨by decide +kernel⟩
private def C269 : PLift (caseOK 1 1 4 1 31 7 = true) := ⟨by decide +kernel⟩
private def C270 : PLift (caseOK 1 1 4 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH271 : qsR 1 1 4 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 1 4 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C263.down
    · exact C264.down
    · exact C265.down
    · exact C266.down
    · exact C267.down
    · exact C268.down
    · exact C269.down
    · exact C270.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 1 4 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS272 : PLift (qsR 1 1 4 1 33 21 = true) := ⟨by decide +kernel⟩
private def X21 : PLift (boxOK 1 1 4 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 25 2 23 QS253.down (qs_split 29 1 22 QH262 (qs_split 31 1 21 QH271 QS272.down))) (by decide +kernel))⟩

private def QS274 : PLift (qsR 1 1 4 2 25 3 = true) := ⟨by decide +kernel⟩
private def QS275 : PLift (qsR 1 1 4 2 31 23 = true) := ⟨by decide +kernel⟩
private def X22 : PLift (boxOK 1 1 4 2 = true) := ⟨box_of (qs_cutA 26 (qs_split 25 3 23 QS274.down QS275.down) (by decide +kernel))⟩

private def X23 : PLift (boxOK 1 1 4 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 1 1 4 4 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 1 1 4 5 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def QS277 : PLift (qsR 1 1 5 1 25 3 = true) := ⟨by decide +kernel⟩
private def QS278 : PLift (qsR 1 1 5 1 31 22 = true) := ⟨by decide +kernel⟩
private def X26 : PLift (boxOK 1 1 5 1 = true) := ⟨box_of (qs_cutA 25 (qs_split 25 3 22 QS277.down QS278.down) (by decide +kernel))⟩

private def X27 : PLift (boxOK 1 1 5 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 1 1 5 3 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 1 1 5 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 1 1 6 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 1 1 6 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 1 1 6 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 1 1 7 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 1 1 7 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 1 1 8 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 1 1 9 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def QS280 : PLift (qsR 1 2 1 1 25 2 = true) := ⟨by decide +kernel⟩
private def T281 : PLift (qloop (gBB 1) 2 99937 189 31127382431487 63244800 32126055 = true) := ⟨by decide +kernel⟩
private def S282 : PLift (segQ (gBB 1) 2 31127382431487 63244800 32126055 29 131 = true) := ⟨by decide +kernel⟩
private def S283 : PLift (segQ (gBB 1) 2 31127382431487 63244800 32126055 26 79 = true) := ⟨by decide +kernel⟩
private def S284 : PLift (segQ (gBB 1) 2 31127382431487 63244800 32126055 8 63 = true) := ⟨by decide +kernel⟩
private lemma O285 : gBB 2 31 31127382431487 63244800 32126055 = true :=
  gBB_succ (k := 1) (J := 63) (by decide +kernel) (qloop_seg (gBB 1) 2 31127382431487 63244800 32126055 8 99992 63 S284.down (qloop_seg (gBB 1) 2 31127382431487 63244800 32126055 26 99966 79 S283.down (qloop_seg (gBB 1) 2 31127382431487 63244800 32126055 29 99937 131 S282.down T281.down)))

private def C286 : PLift (caseOK 1 2 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def T287 : PLift (qloop (gBB 1) 2 99932 205 37012345340 53252121600 27018012255 = true) := ⟨by decide +kernel⟩
private def S288 : PLift (segQ (gBB 1) 2 37012345340 53252121600 27018012255 37 131 = true) := ⟨by decide +kernel⟩
private def S289 : PLift (segQ (gBB 1) 2 37012345340 53252121600 27018012255 31 69 = true) := ⟨by decide +kernel⟩
private lemma O290 : gBB 2 31 37012345340 53252121600 27018012255 = true :=
  gBB_succ (k := 1) (J := 69) (by decide +kernel) (qloop_seg (gBB 1) 2 37012345340 53252121600 27018012255 31 99969 69 S289.down (qloop_seg (gBB 1) 2 37012345340 53252121600 27018012255 37 99932 131 S288.down T287.down))

private def C291 : PLift (caseOK 1 2 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C292 : PLift (caseOK 1 2 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C293 : PLift (caseOK 1 2 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C294 : PLift (caseOK 1 2 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C295 : PLift (caseOK 1 2 1 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH296 : qsR 1 2 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O285)
    · exact C286.down
    · exact (caseOK_of (q := 29) (e := 3) O290)
    · exact C291.down
    · exact C292.down
    · exact C293.down
    · exact C294.down
    · exact C295.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 2 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T297 : PLift (qloop (gBB 1) 2 99945 167 29119164210101 67461120 34341645 = true) := ⟨by decide +kernel⟩
private def S298 : PLift (segQ (gBB 1) 2 29119164210101 67461120 34341645 42 83 = true) := ⟨by decide +kernel⟩
private def S299 : PLift (segQ (gBB 1) 2 29119164210101 67461120 34341645 13 57 = true) := ⟨by decide +kernel⟩
private lemma O300 : gBB 2 33 29119164210101 67461120 34341645 = true :=
  gBB_succ (k := 1) (J := 57) (by decide +kernel) (qloop_seg (gBB 1) 2 29119164210101 67461120 34341645 13 99987 57 S299.down (qloop_seg (gBB 1) 2 29119164210101 67461120 34341645 42 99945 83 S298.down T297.down))

private def T301 : PLift (qloop (gBB 1) 2 99941 177 939327877745 2093402880 1064590995 = true) := ⟨by decide +kernel⟩
private def S302 : PLift (segQ (gBB 1) 2 939327877745 2093402880 1064590995 52 73 = true) := ⟨by decide +kernel⟩
private def S303 : PLift (segQ (gBB 1) 2 939327877745 2093402880 1064590995 7 59 = true) := ⟨by decide +kernel⟩
private lemma O304 : gBB 2 33 939327877745 2093402880 1064590995 = true :=
  gBB_succ (k := 1) (J := 59) (by decide +kernel) (qloop_seg (gBB 1) 2 939327877745 2093402880 1064590995 7 99993 59 S303.down (qloop_seg (gBB 1) 2 939327877745 2093402880 1064590995 52 99941 73 S302.down T301.down))

private def C305 : PLift (caseOK 1 2 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C306 : PLift (caseOK 1 2 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C307 : PLift (caseOK 1 2 1 1 31 5 = true) := ⟨by decide +kernel⟩
private def C308 : PLift (caseOK 1 2 1 1 31 6 = true) := ⟨by decide +kernel⟩
private def C309 : PLift (caseOK 1 2 1 1 31 7 = true) := ⟨by decide +kernel⟩
private def C310 : PLift (caseOK 1 2 1 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH311 : qsR 1 2 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O300)
    · exact (caseOK_of (q := 31) (e := 2) O304)
    · exact C305.down
    · exact C306.down
    · exact C307.down
    · exact C308.down
    · exact C309.down
    · exact C310.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS312 : PLift (qsR 1 2 1 1 33 23 = true) := ⟨by decide +kernel⟩
private def X37 : PLift (boxOK 1 2 1 1 = true) := ⟨box_of (qs_cutA 27 (qs_split 25 2 25 QS280.down (qs_split 29 1 24 QH296 (qs_split 31 1 23 QH311 QS312.down))) (by decide +kernel))⟩

private def QS314 : PLift (qsR 1 2 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def T315 : PLift (qloop (gBB 1) 2 99929 213 1353364453542 1457265600 738899265 = true) := ⟨by decide +kernel⟩
private def S316 : PLift (segQ (gBB 1) 2 1353364453542 1457265600 738899265 17 179 = true) := ⟨by decide +kernel⟩
private def S317 : PLift (segQ (gBB 1) 2 1353364453542 1457265600 738899265 45 89 = true) := ⟨by decide +kernel⟩
private def S318 : PLift (segQ (gBB 1) 2 1353364453542 1457265600 738899265 9 71 = true) := ⟨by decide +kernel⟩
private lemma O319 : gBB 2 31 1353364453542 1457265600 738899265 = true :=
  gBB_succ (k := 1) (J := 71) (by decide +kernel) (qloop_seg (gBB 1) 2 1353364453542 1457265600 738899265 9 99991 71 S318.down (qloop_seg (gBB 1) 2 1353364453542 1457265600 738899265 45 99946 89 S317.down (qloop_seg (gBB 1) 2 1353364453542 1457265600 738899265 17 99929 179 S316.down T315.down)))

private def C320 : PLift (caseOK 1 2 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def C321 : PLift (caseOK 1 2 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C322 : PLift (caseOK 1 2 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C323 : PLift (caseOK 1 2 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C324 : PLift (caseOK 1 2 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C325 : PLift (caseOK 1 2 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C326 : PLift (caseOK 1 2 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH327 : qsR 1 2 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O319)
    · exact C320.down
    · exact C321.down
    · exact C322.down
    · exact C323.down
    · exact C324.down
    · exact C325.down
    · exact C326.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 2 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T328 : PLift (qloop (gBB 1) 2 99939 185 1266050617830 1554416640 789857835 = true) := ⟨by decide +kernel⟩
private def S329 : PLift (segQ (gBB 1) 2 1266050617830 1554416640 789857835 27 131 = true) := ⟨by decide +kernel⟩
private def S330 : PLift (segQ (gBB 1) 2 1266050617830 1554416640 789857835 34 63 = true) := ⟨by decide +kernel⟩
private lemma O331 : gBB 2 33 1266050617830 1554416640 789857835 = true :=
  gBB_succ (k := 1) (J := 63) (by decide +kernel) (qloop_seg (gBB 1) 2 1266050617830 1554416640 789857835 34 99966 63 S330.down (qloop_seg (gBB 1) 2 1266050617830 1554416640 789857835 27 99939 131 S329.down T328.down))

private def T332 : PLift (qloop (gBB 1) 2 99935 197 40840342510 48235491360 24485592885 = true) := ⟨by decide +kernel⟩
private def S333 : PLift (segQ (gBB 1) 2 40840342510 48235491360 24485592885 44 109 = true) := ⟨by decide +kernel⟩
private def S334 : PLift (segQ (gBB 1) 2 40840342510 48235491360 24485592885 21 67 = true) := ⟨by decide +kernel⟩
private lemma O335 : gBB 2 33 40840342510 48235491360 24485592885 = true :=
  gBB_succ (k := 1) (J := 67) (by decide +kernel) (qloop_seg (gBB 1) 2 40840342510 48235491360 24485592885 21 99979 67 S334.down (qloop_seg (gBB 1) 2 40840342510 48235491360 24485592885 44 99935 109 S333.down T332.down))

private def C336 : PLift (caseOK 1 2 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C337 : PLift (caseOK 1 2 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C338 : PLift (caseOK 1 2 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C339 : PLift (caseOK 1 2 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C340 : PLift (caseOK 1 2 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C341 : PLift (caseOK 1 2 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH342 : qsR 1 2 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O331)
    · exact (caseOK_of (q := 31) (e := 2) O335)
    · exact C336.down
    · exact C337.down
    · exact C338.down
    · exact C339.down
    · exact C340.down
    · exact C341.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS343 : PLift (qsR 1 2 1 2 33 25 = true) := ⟨by decide +kernel⟩
private def X38 : PLift (boxOK 1 2 1 2 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 2 27 QS314.down (qs_split 29 1 26 QH327 (qs_split 31 1 25 QH342 QS343.down))) (by decide +kernel))⟩

private def QS345 : PLift (qsR 1 2 1 3 25 2 = true) := ⟨by decide +kernel⟩
private def T346 : PLift (qloop (gBB 1) 2 99929 215 58841932762 33519744000 16994683095 = true) := ⟨by decide +kernel⟩
private def S347 : PLift (segQ (gBB 1) 2 58841932762 33519744000 16994683095 44 127 = true) := ⟨by decide +kernel⟩
private def S348 : PLift (segQ (gBB 1) 2 58841932762 33519744000 16994683095 27 73 = true) := ⟨by decide +kernel⟩
private lemma O349 : gBB 2 31 58841932762 33519744000 16994683095 = true :=
  gBB_succ (k := 1) (J := 73) (by decide +kernel) (qloop_seg (gBB 1) 2 58841932762 33519744000 16994683095 27 99973 73 S348.down (qloop_seg (gBB 1) 2 58841932762 33519744000 16994683095 44 99929 127 S347.down T346.down))

private def C350 : PLift (caseOK 1 2 1 3 29 2 = true) := ⟨by decide +kernel⟩
private def C351 : PLift (caseOK 1 2 1 3 29 3 = true) := ⟨by decide +kernel⟩
private def C352 : PLift (caseOK 1 2 1 3 29 4 = true) := ⟨by decide +kernel⟩
private def C353 : PLift (caseOK 1 2 1 3 29 5 = true) := ⟨by decide +kernel⟩
private def C354 : PLift (caseOK 1 2 1 3 29 6 = true) := ⟨by decide +kernel⟩
private def C355 : PLift (caseOK 1 2 1 3 29 7 = true) := ⟨by decide +kernel⟩
private def C356 : PLift (caseOK 1 2 1 3 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH357 : qsR 1 2 1 3 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 1 3 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O349)
    · exact C350.down
    · exact C351.down
    · exact C352.down
    · exact C353.down
    · exact C354.down
    · exact C355.down
    · exact C356.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 2 1 3 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C358 : PLift (caseOK 1 2 1 3 31 1 = true) := ⟨by decide +kernel⟩
private def C359 : PLift (caseOK 1 2 1 3 31 2 = true) := ⟨by decide +kernel⟩
private def C360 : PLift (caseOK 1 2 1 3 31 3 = true) := ⟨by decide +kernel⟩
private def C361 : PLift (caseOK 1 2 1 3 31 4 = true) := ⟨by decide +kernel⟩
private def C362 : PLift (caseOK 1 2 1 3 31 5 = true) := ⟨by decide +kernel⟩
private def C363 : PLift (caseOK 1 2 1 3 31 6 = true) := ⟨by decide +kernel⟩
private def C364 : PLift (caseOK 1 2 1 3 31 7 = true) := ⟨by decide +kernel⟩
private def C365 : PLift (caseOK 1 2 1 3 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH366 : qsR 1 2 1 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 1 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C358.down
    · exact C359.down
    · exact C360.down
    · exact C361.down
    · exact C362.down
    · exact C363.down
    · exact C364.down
    · exact C365.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 1 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS367 : PLift (qsR 1 2 1 3 33 25 = true) := ⟨by decide +kernel⟩
private def X39 : PLift (boxOK 1 2 1 3 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 2 27 QS345.down (qs_split 29 1 26 QH357 (qs_split 31 1 25 QH366 QS367.down))) (by decide +kernel))⟩

private def QS369 : PLift (qsR 1 2 1 4 25 2 = true) := ⟨by decide +kernel⟩
private def T370 : PLift (qloop (gBB 1) 2 99929 215 2558344902 770956747200 390877711185 = true) := ⟨by decide +kernel⟩
private def S371 : PLift (segQ (gBB 1) 2 2558344902 770956747200 390877711185 18 179 = true) := ⟨by decide +kernel⟩
private def S372 : PLift (segQ (gBB 1) 2 2558344902 770956747200 390877711185 53 73 = true) := ⟨by decide +kernel⟩
private lemma O373 : gBB 2 31 2558344902 770956747200 390877711185 = true :=
  gBB_succ (k := 1) (J := 73) (by decide +kernel) (qloop_seg (gBB 1) 2 2558344902 770956747200 390877711185 53 99947 73 S372.down (qloop_seg (gBB 1) 2 2558344902 770956747200 390877711185 18 99929 179 S371.down T370.down))

private def C374 : PLift (caseOK 1 2 1 4 29 2 = true) := ⟨by decide +kernel⟩
private def C375 : PLift (caseOK 1 2 1 4 29 3 = true) := ⟨by decide +kernel⟩
private def C376 : PLift (caseOK 1 2 1 4 29 4 = true) := ⟨by decide +kernel⟩
private def C377 : PLift (caseOK 1 2 1 4 29 5 = true) := ⟨by decide +kernel⟩
private def C378 : PLift (caseOK 1 2 1 4 29 6 = true) := ⟨by decide +kernel⟩
private def C379 : PLift (caseOK 1 2 1 4 29 7 = true) := ⟨by decide +kernel⟩
private def C380 : PLift (caseOK 1 2 1 4 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH381 : qsR 1 2 1 4 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 1 4 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O373)
    · exact C374.down
    · exact C375.down
    · exact C376.down
    · exact C377.down
    · exact C378.down
    · exact C379.down
    · exact C380.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 2 1 4 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C382 : PLift (caseOK 1 2 1 4 31 1 = true) := ⟨by decide +kernel⟩
private def C383 : PLift (caseOK 1 2 1 4 31 2 = true) := ⟨by decide +kernel⟩
private def C384 : PLift (caseOK 1 2 1 4 31 3 = true) := ⟨by decide +kernel⟩
private def C385 : PLift (caseOK 1 2 1 4 31 4 = true) := ⟨by decide +kernel⟩
private def C386 : PLift (caseOK 1 2 1 4 31 5 = true) := ⟨by decide +kernel⟩
private def C387 : PLift (caseOK 1 2 1 4 31 6 = true) := ⟨by decide +kernel⟩
private def C388 : PLift (caseOK 1 2 1 4 31 7 = true) := ⟨by decide +kernel⟩
private def C389 : PLift (caseOK 1 2 1 4 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH390 : qsR 1 2 1 4 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 1 4 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C382.down
    · exact C383.down
    · exact C384.down
    · exact C385.down
    · exact C386.down
    · exact C387.down
    · exact C388.down
    · exact C389.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 1 4 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS391 : PLift (qsR 1 2 1 4 33 25 = true) := ⟨by decide +kernel⟩
private def X40 : PLift (boxOK 1 2 1 4 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 2 27 QS369.down (qs_split 29 1 26 QH381 (qs_split 31 1 25 QH390 QS391.down))) (by decide +kernel))⟩

private def X41 : PLift (boxOK 1 2 1 5 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 1 2 1 6 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 1 2 1 7 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def QS393 : PLift (qsR 1 2 2 1 25 2 = true) := ⟨by decide +kernel⟩
private def T394 : PLift (qloop (gBB 1) 2 99925 227 1638283285867 1204813440 610395045 = true) := ⟨by decide +kernel⟩
private def S395 : PLift (segQ (gBB 1) 2 1638283285867 1204813440 610395045 63 101 = true) := ⟨by decide +kernel⟩
private def S396 : PLift (segQ (gBB 1) 2 1638283285867 1204813440 610395045 12 77 = true) := ⟨by decide +kernel⟩
private lemma O397 : gBB 2 31 1638283285867 1204813440 610395045 = true :=
  gBB_succ (k := 1) (J := 77) (by decide +kernel) (qloop_seg (gBB 1) 2 1638283285867 1204813440 610395045 12 99988 77 S396.down (qloop_seg (gBB 1) 2 1638283285867 1204813440 610395045 63 99925 101 S395.down T394.down))

private def C398 : PLift (caseOK 1 2 2 1 29 2 = true) := ⟨by decide +kernel⟩
private def C399 : PLift (caseOK 1 2 2 1 29 3 = true) := ⟨by decide +kernel⟩
private def C400 : PLift (caseOK 1 2 2 1 29 4 = true) := ⟨by decide +kernel⟩
private def C401 : PLift (caseOK 1 2 2 1 29 5 = true) := ⟨by decide +kernel⟩
private def C402 : PLift (caseOK 1 2 2 1 29 6 = true) := ⟨by decide +kernel⟩
private def C403 : PLift (caseOK 1 2 2 1 29 7 = true) := ⟨by decide +kernel⟩
private def C404 : PLift (caseOK 1 2 2 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH405 : qsR 1 2 2 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 2 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O397)
    · exact C398.down
    · exact C399.down
    · exact C400.down
    · exact C401.down
    · exact C402.down
    · exact C403.down
    · exact C404.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 2 2 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T406 : PLift (qloop (gBB 1) 2 99935 195 1532587590005 1285134336 652491255 = true) := ⟨by decide +kernel⟩
private def S407 : PLift (segQ (gBB 1) 2 1532587590005 1285134336 652491255 53 89 = true) := ⟨by decide +kernel⟩
private def S408 : PLift (segQ (gBB 1) 2 1532587590005 1285134336 652491255 12 65 = true) := ⟨by decide +kernel⟩
private lemma O409 : gBB 2 33 1532587590005 1285134336 652491255 = true :=
  gBB_succ (k := 1) (J := 65) (by decide +kernel) (qloop_seg (gBB 1) 2 1532587590005 1285134336 652491255 12 99988 65 S408.down (qloop_seg (gBB 1) 2 1532587590005 1285134336 652491255 53 99935 89 S407.down T406.down))

private def T410 : PLift (qloop (gBB 1) 2 99931 209 49438309355 39879324864 20227228905 = true) := ⟨by decide +kernel⟩
private def S411 : PLift (segQ (gBB 1) 2 49438309355 39879324864 20227228905 54 101 = true) := ⟨by decide +kernel⟩
private def S412 : PLift (segQ (gBB 1) 2 49438309355 39879324864 20227228905 15 71 = true) := ⟨by decide +kernel⟩
private lemma O413 : gBB 2 33 49438309355 39879324864 20227228905 = true :=
  gBB_succ (k := 1) (J := 71) (by decide +kernel) (qloop_seg (gBB 1) 2 49438309355 39879324864 20227228905 15 99985 71 S412.down (qloop_seg (gBB 1) 2 49438309355 39879324864 20227228905 54 99931 101 S411.down T410.down))

private def C414 : PLift (caseOK 1 2 2 1 31 3 = true) := ⟨by decide +kernel⟩
private def C415 : PLift (caseOK 1 2 2 1 31 4 = true) := ⟨by decide +kernel⟩
private def C416 : PLift (caseOK 1 2 2 1 31 5 = true) := ⟨by decide +kernel⟩
private def C417 : PLift (caseOK 1 2 2 1 31 6 = true) := ⟨by decide +kernel⟩
private def C418 : PLift (caseOK 1 2 2 1 31 7 = true) := ⟨by decide +kernel⟩
private def C419 : PLift (caseOK 1 2 2 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH420 : qsR 1 2 2 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 2 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O409)
    · exact (caseOK_of (q := 31) (e := 2) O413)
    · exact C414.down
    · exact C415.down
    · exact C416.down
    · exact C417.down
    · exact C418.down
    · exact C419.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 2 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS421 : PLift (qsR 1 2 2 1 33 25 = true) := ⟨by decide +kernel⟩
private def X44 : PLift (boxOK 1 2 2 1 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 2 27 QS393.down (qs_split 29 1 26 QH405 (qs_split 31 1 25 QH420 QS421.down))) (by decide +kernel))⟩

private def QS423 : PLift (qsR 1 2 2 2 25 2 = true) := ⟨by decide +kernel⟩
private def T424 : PLift (qloop (gBB 1) 2 99913 263 71229708081 27760909680 14039086035 = true) := ⟨by decide +kernel⟩
private def S425 : PLift (segQ (gBB 1) 2 71229708081 27760909680 14039086035 78 107 = true) := ⟨by decide +kernel⟩
private def S426 : PLift (segQ (gBB 1) 2 71229708081 27760909680 14039086035 9 89 = true) := ⟨by decide +kernel⟩
private lemma O427 : gBB 2 31 71229708081 27760909680 14039086035 = true :=
  gBB_succ (k := 1) (J := 89) (by decide +kernel) (qloop_seg (gBB 1) 2 71229708081 27760909680 14039086035 9 99991 89 S426.down (qloop_seg (gBB 1) 2 71229708081 27760909680 14039086035 78 99913 107 S425.down T424.down))

private def C428 : PLift (caseOK 1 2 2 2 29 2 = true) := ⟨by decide +kernel⟩
private def C429 : PLift (caseOK 1 2 2 2 29 3 = true) := ⟨by decide +kernel⟩
private def C430 : PLift (caseOK 1 2 2 2 29 4 = true) := ⟨by decide +kernel⟩
private def C431 : PLift (caseOK 1 2 2 2 29 5 = true) := ⟨by decide +kernel⟩
private def C432 : PLift (caseOK 1 2 2 2 29 6 = true) := ⟨by decide +kernel⟩
private def C433 : PLift (caseOK 1 2 2 2 29 7 = true) := ⟨by decide +kernel⟩
private def C434 : PLift (caseOK 1 2 2 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH435 : qsR 1 2 2 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 2 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O427)
    · exact C428.down
    · exact C429.down
    · exact C430.down
    · exact C431.down
    · exact C432.down
    · exact C433.down
    · exact C434.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 2 2 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C436 : PLift (caseOK 1 2 2 2 31 1 = true) := ⟨by decide +kernel⟩
private def C437 : PLift (caseOK 1 2 2 2 31 2 = true) := ⟨by decide +kernel⟩
private def C438 : PLift (caseOK 1 2 2 2 31 3 = true) := ⟨by decide +kernel⟩
private def C439 : PLift (caseOK 1 2 2 2 31 4 = true) := ⟨by decide +kernel⟩
private def C440 : PLift (caseOK 1 2 2 2 31 5 = true) := ⟨by decide +kernel⟩
private def C441 : PLift (caseOK 1 2 2 2 31 6 = true) := ⟨by decide +kernel⟩
private def C442 : PLift (caseOK 1 2 2 2 31 7 = true) := ⟨by decide +kernel⟩
private def C443 : PLift (caseOK 1 2 2 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH444 : qsR 1 2 2 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 2 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C436.down
    · exact C437.down
    · exact C438.down
    · exact C439.down
    · exact C440.down
    · exact C441.down
    · exact C442.down
    · exact C443.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 2 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS445 : PLift (qsR 1 2 2 2 33 27 = true) := ⟨by decide +kernel⟩
private def X45 : PLift (boxOK 1 2 2 2 = true) := ⟨box_of (qs_cutA 31 (qs_split 25 2 29 QS423.down (qs_split 29 1 28 QH435 (qs_split 31 1 27 QH444 QS445.down))) (by decide +kernel))⟩

private def QS447 : PLift (qsR 1 2 2 3 25 3 = true) := ⟨by decide +kernel⟩
private def C448 : PLift (caseOK 1 2 2 3 31 1 = true) := ⟨by decide +kernel⟩
private def C449 : PLift (caseOK 1 2 2 3 31 2 = true) := ⟨by decide +kernel⟩
private def C450 : PLift (caseOK 1 2 2 3 31 3 = true) := ⟨by decide +kernel⟩
private def C451 : PLift (caseOK 1 2 2 3 31 4 = true) := ⟨by decide +kernel⟩
private def C452 : PLift (caseOK 1 2 2 3 31 5 = true) := ⟨by decide +kernel⟩
private def C453 : PLift (caseOK 1 2 2 3 31 6 = true) := ⟨by decide +kernel⟩
private def C454 : PLift (caseOK 1 2 2 3 31 7 = true) := ⟨by decide +kernel⟩
private def C455 : PLift (caseOK 1 2 2 3 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH456 : qsR 1 2 2 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 2 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C448.down
    · exact C449.down
    · exact C450.down
    · exact C451.down
    · exact C452.down
    · exact C453.down
    · exact C454.down
    · exact C455.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 2 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS457 : PLift (qsR 1 2 2 3 33 27 = true) := ⟨by decide +kernel⟩
private def X46 : PLift (boxOK 1 2 2 3 = true) := ⟨box_of (qs_cutA 31 (qs_split 25 3 28 QS447.down (qs_split 31 1 27 QH456 QS457.down)) (by decide +kernel))⟩

private def X47 : PLift (boxOK 1 2 2 4 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 1 2 2 5 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 1 2 2 6 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def QS459 : PLift (qsR 1 2 3 1 25 2 = true) := ⟨by decide +kernel⟩
private def T460 : PLift (qloop (gBB 1) 2 99924 229 86225436098 22894617600 11597505855 = true) := ⟨by decide +kernel⟩
private def S461 : PLift (segQ (gBB 1) 2 86225436098 22894617600 11597505855 45 139 = true) := ⟨by decide +kernel⟩
private def S462 : PLift (segQ (gBB 1) 2 86225436098 22894617600 11597505855 31 77 = true) := ⟨by decide +kernel⟩
private lemma O463 : gBB 2 31 86225436098 22894617600 11597505855 = true :=
  gBB_succ (k := 1) (J := 77) (by decide +kernel) (qloop_seg (gBB 1) 2 86225436098 22894617600 11597505855 31 99969 77 S462.down (qloop_seg (gBB 1) 2 86225436098 22894617600 11597505855 45 99924 139 S461.down T460.down))

private def C464 : PLift (caseOK 1 2 3 1 29 2 = true) := ⟨by decide +kernel⟩
private def C465 : PLift (caseOK 1 2 3 1 29 3 = true) := ⟨by decide +kernel⟩
private def C466 : PLift (caseOK 1 2 3 1 29 4 = true) := ⟨by decide +kernel⟩
private def C467 : PLift (caseOK 1 2 3 1 29 5 = true) := ⟨by decide +kernel⟩
private def C468 : PLift (caseOK 1 2 3 1 29 6 = true) := ⟨by decide +kernel⟩
private def C469 : PLift (caseOK 1 2 3 1 29 7 = true) := ⟨by decide +kernel⟩
private def C470 : PLift (caseOK 1 2 3 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH471 : qsR 1 2 3 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 3 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O463)
    · exact C464.down
    · exact C465.down
    · exact C466.down
    · exact C467.down
    · exact C468.down
    · exact C469.down
    · exact C470.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 2 3 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T472 : PLift (qloop (gBB 1) 2 99935 197 80662504737 24420925440 12397333845 = true) := ⟨by decide +kernel⟩
private def S473 : PLift (segQ (gBB 1) 2 80662504737 24420925440 12397333845 48 101 = true) := ⟨by decide +kernel⟩
private def S474 : PLift (segQ (gBB 1) 2 80662504737 24420925440 12397333845 17 67 = true) := ⟨by decide +kernel⟩
private lemma O475 : gBB 2 33 80662504737 24420925440 12397333845 = true :=
  gBB_succ (k := 1) (J := 67) (by decide +kernel) (qloop_seg (gBB 1) 2 80662504737 24420925440 12397333845 17 99983 67 S474.down (qloop_seg (gBB 1) 2 80662504737 24420925440 12397333845 48 99935 101 S473.down T472.down))

private def C476 : PLift (caseOK 1 2 3 1 31 2 = true) := ⟨by decide +kernel⟩
private def C477 : PLift (caseOK 1 2 3 1 31 3 = true) := ⟨by decide +kernel⟩
private def C478 : PLift (caseOK 1 2 3 1 31 4 = true) := ⟨by decide +kernel⟩
private def C479 : PLift (caseOK 1 2 3 1 31 5 = true) := ⟨by decide +kernel⟩
private def C480 : PLift (caseOK 1 2 3 1 31 6 = true) := ⟨by decide +kernel⟩
private def C481 : PLift (caseOK 1 2 3 1 31 7 = true) := ⟨by decide +kernel⟩
private def C482 : PLift (caseOK 1 2 3 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH483 : qsR 1 2 3 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 3 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O475)
    · exact C476.down
    · exact C477.down
    · exact C478.down
    · exact C479.down
    · exact C480.down
    · exact C481.down
    · exact C482.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 3 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS484 : PLift (qsR 1 2 3 1 33 25 = true) := ⟨by decide +kernel⟩
private def X50 : PLift (boxOK 1 2 3 1 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 2 27 QS459.down (qs_split 29 1 26 QH471 (qs_split 31 1 25 QH483 QS484.down))) (by decide +kernel))⟩

private def QS486 : PLift (qsR 1 2 3 2 25 3 = true) := ⟨by decide +kernel⟩
private def C487 : PLift (caseOK 1 2 3 2 31 1 = true) := ⟨by decide +kernel⟩
private def C488 : PLift (caseOK 1 2 3 2 31 2 = true) := ⟨by decide +kernel⟩
private def C489 : PLift (caseOK 1 2 3 2 31 3 = true) := ⟨by decide +kernel⟩
private def C490 : PLift (caseOK 1 2 3 2 31 4 = true) := ⟨by decide +kernel⟩
private def C491 : PLift (caseOK 1 2 3 2 31 5 = true) := ⟨by decide +kernel⟩
private def C492 : PLift (caseOK 1 2 3 2 31 6 = true) := ⟨by decide +kernel⟩
private def C493 : PLift (caseOK 1 2 3 2 31 7 = true) := ⟨by decide +kernel⟩
private def C494 : PLift (caseOK 1 2 3 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH495 : qsR 1 2 3 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 3 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C487.down
    · exact C488.down
    · exact C489.down
    · exact C490.down
    · exact C491.down
    · exact C492.down
    · exact C493.down
    · exact C494.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 3 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS496 : PLift (qsR 1 2 3 2 33 27 = true) := ⟨by decide +kernel⟩
private def X51 : PLift (boxOK 1 2 3 2 = true) := ⟨box_of (qs_cutA 31 (qs_split 25 3 28 QS486.down (qs_split 31 1 27 QH495 QS496.down)) (by decide +kernel))⟩

private def QS498 : PLift (qsR 1 2 3 3 25 3 = true) := ⟨by decide +kernel⟩
private def QS499 : PLift (qsR 1 2 3 3 31 28 = true) := ⟨by decide +kernel⟩
private def X52 : PLift (boxOK 1 2 3 3 = true) := ⟨box_of (qs_cutA 31 (qs_split 25 3 28 QS498.down QS499.down) (by decide +kernel))⟩

private def X53 : PLift (boxOK 1 2 3 4 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 1 2 3 5 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def QS501 : PLift (qsR 1 2 4 1 25 2 = true) := ⟨by decide +kernel⟩
private def T502 : PLift (qloop (gBB 1) 2 99924 229 4538180847 435000896640 220352611245 = true) := ⟨by decide +kernel⟩
private def S503 : PLift (segQ (gBB 1) 2 4538180847 435000896640 220352611245 31 167 = true) := ⟨by decide +kernel⟩
private def S504 : PLift (segQ (gBB 1) 2 4538180847 435000896640 220352611245 45 77 = true) := ⟨by decide +kernel⟩
private lemma O505 : gBB 2 31 4538180847 435000896640 220352611245 = true :=
  gBB_succ (k := 1) (J := 77) (by decide +kernel) (qloop_seg (gBB 1) 2 4538180847 435000896640 220352611245 45 99955 77 S504.down (qloop_seg (gBB 1) 2 4538180847 435000896640 220352611245 31 99924 167 S503.down T502.down))

private def C506 : PLift (caseOK 1 2 4 1 29 2 = true) := ⟨by decide +kernel⟩
private def C507 : PLift (caseOK 1 2 4 1 29 3 = true) := ⟨by decide +kernel⟩
private def C508 : PLift (caseOK 1 2 4 1 29 4 = true) := ⟨by decide +kernel⟩
private def C509 : PLift (caseOK 1 2 4 1 29 5 = true) := ⟨by decide +kernel⟩
private def C510 : PLift (caseOK 1 2 4 1 29 6 = true) := ⟨by decide +kernel⟩
private def C511 : PLift (caseOK 1 2 4 1 29 7 = true) := ⟨by decide +kernel⟩
private def C512 : PLift (caseOK 1 2 4 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH513 : qsR 1 2 4 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 4 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O505)
    · exact C506.down
    · exact C507.down
    · exact C508.down
    · exact C509.down
    · exact C510.down
    · exact C511.down
    · exact C512.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 2 4 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T514 : PLift (qloop (gBB 1) 2 99935 197 4245394986 464000956416 235549343055 = true) := ⟨by decide +kernel⟩
private def S515 : PLift (segQ (gBB 1) 2 4245394986 464000956416 235549343055 20 157 = true) := ⟨by decide +kernel⟩
private def S516 : PLift (segQ (gBB 1) 2 4245394986 464000956416 235549343055 45 67 = true) := ⟨by decide +kernel⟩
private lemma O517 : gBB 2 33 4245394986 464000956416 235549343055 = true :=
  gBB_succ (k := 1) (J := 67) (by decide +kernel) (qloop_seg (gBB 1) 2 4245394986 464000956416 235549343055 45 99955 67 S516.down (qloop_seg (gBB 1) 2 4245394986 464000956416 235549343055 20 99935 157 S515.down T514.down))

private def C518 : PLift (caseOK 1 2 4 1 31 2 = true) := ⟨by decide +kernel⟩
private def C519 : PLift (caseOK 1 2 4 1 31 3 = true) := ⟨by decide +kernel⟩
private def C520 : PLift (caseOK 1 2 4 1 31 4 = true) := ⟨by decide +kernel⟩
private def C521 : PLift (caseOK 1 2 4 1 31 5 = true) := ⟨by decide +kernel⟩
private def C522 : PLift (caseOK 1 2 4 1 31 6 = true) := ⟨by decide +kernel⟩
private def C523 : PLift (caseOK 1 2 4 1 31 7 = true) := ⟨by decide +kernel⟩
private def C524 : PLift (caseOK 1 2 4 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH525 : qsR 1 2 4 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 2 4 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O517)
    · exact C518.down
    · exact C519.down
    · exact C520.down
    · exact C521.down
    · exact C522.down
    · exact C523.down
    · exact C524.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 2 4 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS526 : PLift (qsR 1 2 4 1 33 25 = true) := ⟨by decide +kernel⟩
private def X55 : PLift (boxOK 1 2 4 1 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 2 27 QS501.down (qs_split 29 1 26 QH513 (qs_split 31 1 25 QH525 QS526.down))) (by decide +kernel))⟩

private def QS528 : PLift (qsR 1 2 4 2 25 3 = true) := ⟨by decide +kernel⟩
private def QS529 : PLift (qsR 1 2 4 2 31 28 = true) := ⟨by decide +kernel⟩
private def X56 : PLift (boxOK 1 2 4 2 = true) := ⟨box_of (qs_cutA 31 (qs_split 25 3 28 QS528.down QS529.down) (by decide +kernel))⟩

private def X57 : PLift (boxOK 1 2 4 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 1 2 4 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def QS531 : PLift (qsR 1 2 5 1 25 3 = true) := ⟨by decide +kernel⟩
private def QS532 : PLift (qsR 1 2 5 1 31 26 = true) := ⟨by decide +kernel⟩
private def X59 : PLift (boxOK 1 2 5 1 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 3 26 QS531.down QS532.down) (by decide +kernel))⟩

private def X60 : PLift (boxOK 1 2 5 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 1 2 5 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 1 2 6 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 1 2 6 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 1 2 6 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 1 2 7 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 1 2 7 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 1 2 8 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS534 : PLift (qsR 1 3 1 1 25 2 = true) := ⟨by decide +kernel⟩
private def T535 : PLift (qloop (gBB 1) 2 99935 195 2394414033191 822528000 417638715 = true) := ⟨by decide +kernel⟩
private def S536 : PLift (segQ (gBB 1) 2 2394414033191 822528000 417638715 58 79 = true) := ⟨by decide +kernel⟩
private def S537 : PLift (segQ (gBB 1) 2 2394414033191 822528000 417638715 7 65 = true) := ⟨by decide +kernel⟩
private lemma O538 : gBB 2 31 2394414033191 822528000 417638715 = true :=
  gBB_succ (k := 1) (J := 65) (by decide +kernel) (qloop_seg (gBB 1) 2 2394414033191 822528000 417638715 7 99993 65 S537.down (qloop_seg (gBB 1) 2 2394414033191 822528000 417638715 58 99935 79 S536.down T535.down))

private def C539 : PLift (caseOK 1 3 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def T540 : PLift (qloop (gBB 1) 2 99930 211 2847103487 692568576000 351234159315 = true) := ⟨by decide +kernel⟩
private def S541 : PLift (segQ (gBB 1) 2 2847103487 692568576000 351234159315 22 167 = true) := ⟨by decide +kernel⟩
private def S542 : PLift (segQ (gBB 1) 2 2847103487 692568576000 351234159315 48 71 = true) := ⟨by decide +kernel⟩
private lemma O543 : gBB 2 31 2847103487 692568576000 351234159315 = true :=
  gBB_succ (k := 1) (J := 71) (by decide +kernel) (qloop_seg (gBB 1) 2 2847103487 692568576000 351234159315 48 99952 71 S542.down (qloop_seg (gBB 1) 2 2847103487 692568576000 351234159315 22 99930 167 S541.down T540.down))

private def C544 : PLift (caseOK 1 3 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C545 : PLift (caseOK 1 3 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C546 : PLift (caseOK 1 3 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C547 : PLift (caseOK 1 3 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C548 : PLift (caseOK 1 3 1 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH549 : qsR 1 3 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O538)
    · exact C539.down
    · exact (caseOK_of (q := 29) (e := 3) O543)
    · exact C544.down
    · exact C545.down
    · exact C546.down
    · exact C547.down
    · exact C548.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 3 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T550 : PLift (qloop (gBB 1) 2 99943 171 2239935708469 877363200 446441385 = true) := ⟨by decide +kernel⟩
private def S551 : PLift (segQ (gBB 1) 2 2239935708469 877363200 446441385 41 89 = true) := ⟨by decide +kernel⟩
private def S552 : PLift (segQ (gBB 1) 2 2239935708469 877363200 446441385 16 57 = true) := ⟨by decide +kernel⟩
private lemma O553 : gBB 2 33 2239935708469 877363200 446441385 = true :=
  gBB_succ (k := 1) (J := 57) (by decide +kernel) (qloop_seg (gBB 1) 2 2239935708469 877363200 446441385 16 99984 57 S552.down (qloop_seg (gBB 1) 2 2239935708469 877363200 446441385 41 99943 89 S551.down T550.down))

private def C554 : PLift (caseOK 1 3 1 1 31 2 = true) := ⟨by decide +kernel⟩
private def C555 : PLift (caseOK 1 3 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C556 : PLift (caseOK 1 3 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C557 : PLift (caseOK 1 3 1 1 31 5 = true) := ⟨by decide +kernel⟩
private def C558 : PLift (caseOK 1 3 1 1 31 6 = true) := ⟨by decide +kernel⟩
private def C559 : PLift (caseOK 1 3 1 1 31 7 = true) := ⟨by decide +kernel⟩
private def C560 : PLift (caseOK 1 3 1 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH561 : qsR 1 3 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O553)
    · exact C554.down
    · exact C555.down
    · exact C556.down
    · exact C557.down
    · exact C558.down
    · exact C559.down
    · exact C560.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 3 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS562 : PLift (qsR 1 3 1 1 33 23 = true) := ⟨by decide +kernel⟩
private def X68 : PLift (boxOK 1 3 1 1 = true) := ⟨box_of (qs_cutA 27 (qs_split 25 2 25 QS534.down (qs_split 29 1 24 QH549 (qs_split 31 1 23 QH561 QS562.down))) (by decide +kernel))⟩

private def QS564 : PLift (qsR 1 3 1 2 25 2 = true) := ⟨by decide +kernel⟩
private def C565 : PLift (caseOK 1 3 1 2 29 1 = true) := ⟨by decide +kernel⟩
private def C566 : PLift (caseOK 1 3 1 2 29 2 = true) := ⟨by decide +kernel⟩
private def C567 : PLift (caseOK 1 3 1 2 29 3 = true) := ⟨by decide +kernel⟩
private def C568 : PLift (caseOK 1 3 1 2 29 4 = true) := ⟨by decide +kernel⟩
private def C569 : PLift (caseOK 1 3 1 2 29 5 = true) := ⟨by decide +kernel⟩
private def C570 : PLift (caseOK 1 3 1 2 29 6 = true) := ⟨by decide +kernel⟩
private def C571 : PLift (caseOK 1 3 1 2 29 7 = true) := ⟨by decide +kernel⟩
private def C572 : PLift (caseOK 1 3 1 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH573 : qsR 1 3 1 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 1 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C565.down
    · exact C566.down
    · exact C567.down
    · exact C568.down
    · exact C569.down
    · exact C570.down
    · exact C571.down
    · exact C572.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 3 1 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C574 : PLift (caseOK 1 3 1 2 31 1 = true) := ⟨by decide +kernel⟩
private def C575 : PLift (caseOK 1 3 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C576 : PLift (caseOK 1 3 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C577 : PLift (caseOK 1 3 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C578 : PLift (caseOK 1 3 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C579 : PLift (caseOK 1 3 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C580 : PLift (caseOK 1 3 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C581 : PLift (caseOK 1 3 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH582 : qsR 1 3 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C574.down
    · exact C575.down
    · exact C576.down
    · exact C577.down
    · exact C578.down
    · exact C579.down
    · exact C580.down
    · exact C581.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 3 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS583 : PLift (qsR 1 3 1 2 33 25 = true) := ⟨by decide +kernel⟩
private def X69 : PLift (boxOK 1 3 1 2 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 2 27 QS564.down (qs_split 29 1 26 QH573 (qs_split 31 1 25 QH582 QS583.down))) (by decide +kernel))⟩

private def QS585 : PLift (qsR 1 3 1 3 25 3 = true) := ⟨by decide +kernel⟩
private def C586 : PLift (caseOK 1 3 1 3 31 1 = true) := ⟨by decide +kernel⟩
private def C587 : PLift (caseOK 1 3 1 3 31 2 = true) := ⟨by decide +kernel⟩
private def C588 : PLift (caseOK 1 3 1 3 31 3 = true) := ⟨by decide +kernel⟩
private def C589 : PLift (caseOK 1 3 1 3 31 4 = true) := ⟨by decide +kernel⟩
private def C590 : PLift (caseOK 1 3 1 3 31 5 = true) := ⟨by decide +kernel⟩
private def C591 : PLift (caseOK 1 3 1 3 31 6 = true) := ⟨by decide +kernel⟩
private def C592 : PLift (caseOK 1 3 1 3 31 7 = true) := ⟨by decide +kernel⟩
private def C593 : PLift (caseOK 1 3 1 3 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH594 : qsR 1 3 1 3 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 1 3 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C586.down
    · exact C587.down
    · exact C588.down
    · exact C589.down
    · exact C590.down
    · exact C591.down
    · exact C592.down
    · exact C593.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 3 1 3 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS595 : PLift (qsR 1 3 1 3 33 25 = true) := ⟨by decide +kernel⟩
private def X70 : PLift (boxOK 1 3 1 3 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 3 26 QS585.down (qs_split 31 1 25 QH594 QS595.down)) (by decide +kernel))⟩

private def QS597 : PLift (qsR 1 3 1 4 25 3 = true) := ⟨by decide +kernel⟩
private def QS598 : PLift (qsR 1 3 1 4 31 26 = true) := ⟨by decide +kernel⟩
private def X71 : PLift (boxOK 1 3 1 4 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 3 26 QS597.down QS598.down) (by decide +kernel))⟩

private def X72 : PLift (boxOK 1 3 1 5 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 1 3 1 6 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def QS600 : PLift (qsR 1 3 2 1 25 2 = true) := ⟨by decide +kernel⟩
private def T601 : PLift (qloop (gBB 1) 2 99922 235 126021791220 15669158400 7935135585 = true) := ⟨by decide +kernel⟩
private def S602 : PLift (segQ (gBB 1) 2 126021791220 15669158400 7935135585 67 101 = true) := ⟨by decide +kernel⟩
private def S603 : PLift (segQ (gBB 1) 2 126021791220 15669158400 7935135585 11 79 = true) := ⟨by decide +kernel⟩
private lemma O604 : gBB 2 31 126021791220 15669158400 7935135585 = true :=
  gBB_succ (k := 1) (J := 79) (by decide +kernel) (qloop_seg (gBB 1) 2 126021791220 15669158400 7935135585 11 99989 79 S603.down (qloop_seg (gBB 1) 2 126021791220 15669158400 7935135585 67 99922 101 S602.down T601.down))

private def C605 : PLift (caseOK 1 3 2 1 29 2 = true) := ⟨by decide +kernel⟩
private def C606 : PLift (caseOK 1 3 2 1 29 3 = true) := ⟨by decide +kernel⟩
private def C607 : PLift (caseOK 1 3 2 1 29 4 = true) := ⟨by decide +kernel⟩
private def C608 : PLift (caseOK 1 3 2 1 29 5 = true) := ⟨by decide +kernel⟩
private def C609 : PLift (caseOK 1 3 2 1 29 6 = true) := ⟨by decide +kernel⟩
private def C610 : PLift (caseOK 1 3 2 1 29 7 = true) := ⟨by decide +kernel⟩
private def C611 : PLift (caseOK 1 3 2 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH612 : qsR 1 3 2 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 2 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O604)
    · exact C605.down
    · exact C606.down
    · exact C607.down
    · exact C608.down
    · exact C609.down
    · exact C610.down
    · exact C611.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 3 2 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T613 : PLift (qloop (gBB 0) 1 94508 21969 1759572433 1136536289280 568319883105 = true) := ⟨by decide +kernel⟩
private def S614 : PLift (segQ (gBB 0) 1 1759572433 1136536289280 568319883105 5492 10985 = true) := ⟨by decide +kernel⟩
private lemma O615 : gBB 1 69 1759572433 1136536289280 568319883105 = true :=
  gBB_succ (k := 0) (J := 10985) (by decide +kernel) (qloop_seg (gBB 0) 1 1759572433 1136536289280 568319883105 5492 94508 10985 S614.down T613.down)

private def H616 : PLift ((gtest 76164645150720 38077432168035 || gBB 1 69 26262275 76164645150720 38077432168035) = true) := ⟨by decide +kernel⟩
private def H617 : PLift ((gtest 5103047938867200 2551187955258345 || gBB 1 69 391974 5103047938867200 2551187955258345) = true) := ⟨by decide +kernel⟩
private def H618 : PLift ((gtest 341904228617871360 170929593002309115 || gBB 1 69 5850 341904228617871360 170929593002309115) = true) := ⟨by decide +kernel⟩
private def E619 : PLift (eloop (gBB 1) 2 67 117891353077 16713768960 8482386315 96 1350125107 1370581548 = true) := ⟨by decide +kernel⟩
private def T620 : PLift (qloop (gBB 1) 2 99933 201 117891353077 16713768960 8482386315 = true) := ⟨by decide +kernel⟩
private def S621 : PLift (segQ (gBB 1) 2 117891353077 16713768960 8482386315 46 109 = true) := ⟨by decide +kernel⟩
private def S622 : PLift (segQ (gBB 1) 2 117891353077 16713768960 8482386315 20 69 = true) := ⟨by decide +kernel⟩
private lemma O623 : gBB 2 33 117891353077 16713768960 8482386315 = true :=
  gBB_succ (k := 1) (J := 67) (by decide +kernel) (qloop_seg (gBB 1) 2 117891353077 16713768960 8482386315 1 99999 67 (seg_one1 (rec := (gBB 1)) (j := 2) (cap := 117891353077) (num := 16713768960) (den := 8482386315) (q := 67) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 67) (cap := 117891353077) (num := 16713768960) (den := 8482386315) (n := 99) (pw := 67) (s := 68) (rec_ok (a := gtest 1136536289280 568319883105) O615) (eloop_cons (rec := (gBB 1)) (j := 2) (q := 67) (cap := 117891353077) (num := 16713768960) (den := 8482386315) (n := 98) (pw := 4489) (s := 4557) H616.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 67) (cap := 117891353077) (num := 16713768960) (den := 8482386315) (n := 97) (pw := 300763) (s := 305320) H617.down (eloop_cons (rec := (gBB 1)) (j := 2) (q := 67) (cap := 117891353077) (num := 16713768960) (den := 8482386315) (n := 96) (pw := 20151121) (s := 20456441) H618.down E619.down))))) (qloop_seg (gBB 1) 2 117891353077 16713768960 8482386315 20 99979 69 S622.down (qloop_seg (gBB 1) 2 117891353077 16713768960 8482386315 46 99933 109 S621.down T620.down)))

private def T624 : PLift (qloop (gBB 1) 2 99929 215 3802946873 518649143040 262953975765 = true) := ⟨by decide +kernel⟩
private def S625 : PLift (segQ (gBB 1) 2 3802946873 518649143040 262953975765 26 163 = true) := ⟨by decide +kernel⟩
private def S626 : PLift (segQ (gBB 1) 2 3802946873 518649143040 262953975765 45 73 = true) := ⟨by decide +kernel⟩
private lemma O627 : gBB 2 33 3802946873 518649143040 262953975765 = true :=
  gBB_succ (k := 1) (J := 73) (by decide +kernel) (qloop_seg (gBB 1) 2 3802946873 518649143040 262953975765 45 99955 73 S626.down (qloop_seg (gBB 1) 2 3802946873 518649143040 262953975765 26 99929 163 S625.down T624.down))

private def C628 : PLift (caseOK 1 3 2 1 31 3 = true) := ⟨by decide +kernel⟩
private def C629 : PLift (caseOK 1 3 2 1 31 4 = true) := ⟨by decide +kernel⟩
private def C630 : PLift (caseOK 1 3 2 1 31 5 = true) := ⟨by decide +kernel⟩
private def C631 : PLift (caseOK 1 3 2 1 31 6 = true) := ⟨by decide +kernel⟩
private def C632 : PLift (caseOK 1 3 2 1 31 7 = true) := ⟨by decide +kernel⟩
private def C633 : PLift (caseOK 1 3 2 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH634 : qsR 1 3 2 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 2 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O623)
    · exact (caseOK_of (q := 31) (e := 2) O627)
    · exact C628.down
    · exact C629.down
    · exact C630.down
    · exact C631.down
    · exact C632.down
    · exact C633.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 3 2 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS635 : PLift (qsR 1 3 2 1 33 26 = true) := ⟨by decide +kernel⟩
private def X74 : PLift (boxOK 1 3 2 1 = true) := ⟨box_of (qs_cutA 30 (qs_split 25 2 28 QS600.down (qs_split 29 1 27 QH612 (qs_split 31 1 26 QH634 QS635.down))) (by decide +kernel))⟩

private def QS637 : PLift (qsR 1 3 2 2 25 2 = true) := ⟨by decide +kernel⟩
private def T638 : PLift (qloop (gBB 1) 2 99909 273 5479208313 361043524800 182508118455 = true) := ⟨by decide +kernel⟩
private def S639 : PLift (segQ (gBB 1) 2 5479208313 361043524800 182508118455 31 211 = true) := ⟨by decide +kernel⟩
private def S640 : PLift (segQ (gBB 1) 2 5479208313 361043524800 182508118455 60 91 = true) := ⟨by decide +kernel⟩
private lemma O641 : gBB 2 31 5479208313 361043524800 182508118455 = true :=
  gBB_succ (k := 1) (J := 91) (by decide +kernel) (qloop_seg (gBB 1) 2 5479208313 361043524800 182508118455 60 99940 91 S640.down (qloop_seg (gBB 1) 2 5479208313 361043524800 182508118455 31 99909 211 S639.down T638.down))

private def C642 : PLift (caseOK 1 3 2 2 29 2 = true) := ⟨by decide +kernel⟩
private def C643 : PLift (caseOK 1 3 2 2 29 3 = true) := ⟨by decide +kernel⟩
private def C644 : PLift (caseOK 1 3 2 2 29 4 = true) := ⟨by decide +kernel⟩
private def C645 : PLift (caseOK 1 3 2 2 29 5 = true) := ⟨by decide +kernel⟩
private def C646 : PLift (caseOK 1 3 2 2 29 6 = true) := ⟨by decide +kernel⟩
private def C647 : PLift (caseOK 1 3 2 2 29 7 = true) := ⟨by decide +kernel⟩
private def C648 : PLift (caseOK 1 3 2 2 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH649 : qsR 1 3 2 2 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 2 2 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O641)
    · exact C642.down
    · exact C643.down
    · exact C644.down
    · exact C645.down
    · exact C646.down
    · exact C647.down
    · exact C648.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 3 2 2 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C650 : PLift (caseOK 1 3 2 2 31 1 = true) := ⟨by decide +kernel⟩
private def C651 : PLift (caseOK 1 3 2 2 31 2 = true) := ⟨by decide +kernel⟩
private def C652 : PLift (caseOK 1 3 2 2 31 3 = true) := ⟨by decide +kernel⟩
private def C653 : PLift (caseOK 1 3 2 2 31 4 = true) := ⟨by decide +kernel⟩
private def C654 : PLift (caseOK 1 3 2 2 31 5 = true) := ⟨by decide +kernel⟩
private def C655 : PLift (caseOK 1 3 2 2 31 6 = true) := ⟨by decide +kernel⟩
private def C656 : PLift (caseOK 1 3 2 2 31 7 = true) := ⟨by decide +kernel⟩
private def C657 : PLift (caseOK 1 3 2 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH658 : qsR 1 3 2 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 2 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C650.down
    · exact C651.down
    · exact C652.down
    · exact C653.down
    · exact C654.down
    · exact C655.down
    · exact C656.down
    · exact C657.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 3 2 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS659 : PLift (qsR 1 3 2 2 33 27 = true) := ⟨by decide +kernel⟩
private def X75 : PLift (boxOK 1 3 2 2 = true) := ⟨box_of (qs_cutA 31 (qs_split 25 2 29 QS637.down (qs_split 29 1 28 QH649 (qs_split 31 1 27 QH658 QS659.down))) (by decide +kernel))⟩

private def QS661 : PLift (qsR 1 3 2 3 25 3 = true) := ⟨by decide +kernel⟩
private def QS662 : PLift (qsR 1 3 2 3 31 28 = true) := ⟨by decide +kernel⟩
private def X76 : PLift (boxOK 1 3 2 3 = true) := ⟨box_of (qs_cutA 31 (qs_split 25 3 28 QS661.down QS662.down) (by decide +kernel))⟩

private def X77 : PLift (boxOK 1 3 2 4 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 1 3 2 5 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def QS664 : PLift (qsR 1 3 3 1 25 2 = true) := ⟨by decide +kernel⟩
private def T665 : PLift (qloop (gBB 1) 2 99921 237 6632725853 297755136000 150767576115 = true) := ⟨by decide +kernel⟩
private def S666 : PLift (segQ (gBB 1) 2 6632725853 297755136000 150767576115 22 193 = true) := ⟨by decide +kernel⟩
private def S667 : PLift (segQ (gBB 1) 2 6632725853 297755136000 150767576115 57 79 = true) := ⟨by decide +kernel⟩
private lemma O668 : gBB 2 31 6632725853 297755136000 150767576115 = true :=
  gBB_succ (k := 1) (J := 79) (by decide +kernel) (qloop_seg (gBB 1) 2 6632725853 297755136000 150767576115 57 99943 79 S667.down (qloop_seg (gBB 1) 2 6632725853 297755136000 150767576115 22 99921 193 S666.down T665.down))

private def C669 : PLift (caseOK 1 3 3 1 29 2 = true) := ⟨by decide +kernel⟩
private def C670 : PLift (caseOK 1 3 3 1 29 3 = true) := ⟨by decide +kernel⟩
private def C671 : PLift (caseOK 1 3 3 1 29 4 = true) := ⟨by decide +kernel⟩
private def C672 : PLift (caseOK 1 3 3 1 29 5 = true) := ⟨by decide +kernel⟩
private def C673 : PLift (caseOK 1 3 3 1 29 6 = true) := ⟨by decide +kernel⟩
private def C674 : PLift (caseOK 1 3 3 1 29 7 = true) := ⟨by decide +kernel⟩
private def C675 : PLift (caseOK 1 3 3 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH676 : qsR 1 3 3 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 3 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O668)
    · exact C669.down
    · exact C670.down
    · exact C671.down
    · exact C672.down
    · exact C673.down
    · exact C674.down
    · exact C675.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 3 3 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C677 : PLift (caseOK 1 3 3 1 31 1 = true) := ⟨by decide +kernel⟩
private def C678 : PLift (caseOK 1 3 3 1 31 2 = true) := ⟨by decide +kernel⟩
private def C679 : PLift (caseOK 1 3 3 1 31 3 = true) := ⟨by decide +kernel⟩
private def C680 : PLift (caseOK 1 3 3 1 31 4 = true) := ⟨by decide +kernel⟩
private def C681 : PLift (caseOK 1 3 3 1 31 5 = true) := ⟨by decide +kernel⟩
private def C682 : PLift (caseOK 1 3 3 1 31 6 = true) := ⟨by decide +kernel⟩
private def C683 : PLift (caseOK 1 3 3 1 31 7 = true) := ⟨by decide +kernel⟩
private def C684 : PLift (caseOK 1 3 3 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH685 : qsR 1 3 3 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 3 3 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C677.down
    · exact C678.down
    · exact C679.down
    · exact C680.down
    · exact C681.down
    · exact C682.down
    · exact C683.down
    · exact C684.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 3 3 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS686 : PLift (qsR 1 3 3 1 33 26 = true) := ⟨by decide +kernel⟩
private def X79 : PLift (boxOK 1 3 3 1 = true) := ⟨box_of (qs_cutA 30 (qs_split 25 2 28 QS664.down (qs_split 29 1 27 QH676 (qs_split 31 1 26 QH685 QS686.down))) (by decide +kernel))⟩

private def QS688 : PLift (qsR 1 3 3 2 25 3 = true) := ⟨by decide +kernel⟩
private def QS689 : PLift (qsR 1 3 3 2 31 29 = true) := ⟨by decide +kernel⟩
private def X80 : PLift (boxOK 1 3 3 2 = true) := ⟨box_of (qs_cutA 32 (qs_split 25 3 29 QS688.down QS689.down) (by decide +kernel))⟩

private def X81 : PLift (boxOK 1 3 3 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 1 3 3 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 1 3 3 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def QS691 : PLift (qsR 1 3 4 1 25 3 = true) := ⟨by decide +kernel⟩
private def QS692 : PLift (qsR 1 3 4 1 31 27 = true) := ⟨by decide +kernel⟩
private def X84 : PLift (boxOK 1 3 4 1 = true) := ⟨box_of (qs_cutA 30 (qs_split 25 3 27 QS691.down QS692.down) (by decide +kernel))⟩

private def X85 : PLift (boxOK 1 3 4 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 1 3 4 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 1 3 4 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 1 3 5 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 1 3 5 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 1 3 5 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 1 3 6 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 1 3 6 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 1 3 7 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def QS694 : PLift (qsR 1 4 1 1 25 2 = true) := ⟨by decide +kernel⟩
private def T695 : PLift (qloop (gBB 1) 2 99935 195 184185694860 10693209600 5429303295 = true) := ⟨by decide +kernel⟩
private def S696 : PLift (segQ (gBB 1) 2 184185694860 10693209600 5429303295 58 79 = true) := ⟨by decide +kernel⟩
private def S697 : PLift (segQ (gBB 1) 2 184185694860 10693209600 5429303295 7 65 = true) := ⟨by decide +kernel⟩
private lemma O698 : gBB 2 31 184185694860 10693209600 5429303295 = true :=
  gBB_succ (k := 1) (J := 65) (by decide +kernel) (qloop_seg (gBB 1) 2 184185694860 10693209600 5429303295 7 99993 65 S697.down (qloop_seg (gBB 1) 2 184185694860 10693209600 5429303295 58 99935 79 S696.down T695.down))

private def C699 : PLift (caseOK 1 4 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def C700 : PLift (caseOK 1 4 1 1 29 3 = true) := ⟨by decide +kernel⟩
private def C701 : PLift (caseOK 1 4 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C702 : PLift (caseOK 1 4 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C703 : PLift (caseOK 1 4 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C704 : PLift (caseOK 1 4 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C705 : PLift (caseOK 1 4 1 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH706 : qsR 1 4 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 4 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O698)
    · exact C699.down
    · exact C700.down
    · exact C701.down
    · exact C702.down
    · exact C703.down
    · exact C704.down
    · exact C705.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 4 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def T707 : PLift (qloop (gBB 1) 2 99943 171 172302746805 11406090240 5803738005 = true) := ⟨by decide +kernel⟩
private def S708 : PLift (segQ (gBB 1) 2 172302746805 11406090240 5803738005 35 101 = true) := ⟨by decide +kernel⟩
private def S709 : PLift (segQ (gBB 1) 2 172302746805 11406090240 5803738005 22 57 = true) := ⟨by decide +kernel⟩
private lemma O710 : gBB 2 33 172302746805 11406090240 5803738005 = true :=
  gBB_succ (k := 1) (J := 57) (by decide +kernel) (qloop_seg (gBB 1) 2 172302746805 11406090240 5803738005 22 99978 57 S709.down (qloop_seg (gBB 1) 2 172302746805 11406090240 5803738005 35 99943 101 S708.down T707.down))

private def C711 : PLift (caseOK 1 4 1 1 31 2 = true) := ⟨by decide +kernel⟩
private def C712 : PLift (caseOK 1 4 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C713 : PLift (caseOK 1 4 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C714 : PLift (caseOK 1 4 1 1 31 5 = true) := ⟨by decide +kernel⟩
private def C715 : PLift (caseOK 1 4 1 1 31 6 = true) := ⟨by decide +kernel⟩
private def C716 : PLift (caseOK 1 4 1 1 31 7 = true) := ⟨by decide +kernel⟩
private def C717 : PLift (caseOK 1 4 1 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH718 : qsR 1 4 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 4 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 31) (e := 1) O710)
    · exact C711.down
    · exact C712.down
    · exact C713.down
    · exact C714.down
    · exact C715.down
    · exact C716.down
    · exact C717.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 4 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS719 : PLift (qsR 1 4 1 1 33 23 = true) := ⟨by decide +kernel⟩
private def X94 : PLift (boxOK 1 4 1 1 = true) := ⟨box_of (qs_cutA 27 (qs_split 25 2 25 QS694.down (qs_split 29 1 24 QH706 (qs_split 31 1 23 QH718 QS719.down))) (by decide +kernel))⟩

private def QS721 : PLift (qsR 1 4 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def C722 : PLift (caseOK 1 4 1 2 31 1 = true) := ⟨by decide +kernel⟩
private def C723 : PLift (caseOK 1 4 1 2 31 2 = true) := ⟨by decide +kernel⟩
private def C724 : PLift (caseOK 1 4 1 2 31 3 = true) := ⟨by decide +kernel⟩
private def C725 : PLift (caseOK 1 4 1 2 31 4 = true) := ⟨by decide +kernel⟩
private def C726 : PLift (caseOK 1 4 1 2 31 5 = true) := ⟨by decide +kernel⟩
private def C727 : PLift (caseOK 1 4 1 2 31 6 = true) := ⟨by decide +kernel⟩
private def C728 : PLift (caseOK 1 4 1 2 31 7 = true) := ⟨by decide +kernel⟩
private def C729 : PLift (caseOK 1 4 1 2 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH730 : qsR 1 4 1 2 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 4 1 2 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C722.down
    · exact C723.down
    · exact C724.down
    · exact C725.down
    · exact C726.down
    · exact C727.down
    · exact C728.down
    · exact C729.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 4 1 2 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS731 : PLift (qsR 1 4 1 2 33 25 = true) := ⟨by decide +kernel⟩
private def X95 : PLift (boxOK 1 4 1 2 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 3 26 QS721.down (qs_split 31 1 25 QH730 QS731.down)) (by decide +kernel))⟩

private def QS733 : PLift (qsR 1 4 1 3 25 3 = true) := ⟨by decide +kernel⟩
private def QS734 : PLift (qsR 1 4 1 3 31 26 = true) := ⟨by decide +kernel⟩
private def X96 : PLift (boxOK 1 4 1 3 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 3 26 QS733.down QS734.down) (by decide +kernel))⟩

private def X97 : PLift (boxOK 1 4 1 4 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 1 4 1 5 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 1 4 1 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS736 : PLift (qsR 1 4 2 1 25 2 = true) := ⟨by decide +kernel⟩
private def T737 : PLift (qloop (gBB 1) 2 99922 235 9693983940 203705642880 103156762605 = true) := ⟨by decide +kernel⟩
private def S738 : PLift (segQ (gBB 1) 2 9693983940 203705642880 103156762605 63 109 = true) := ⟨by decide +kernel⟩
private def S739 : PLift (segQ (gBB 1) 2 9693983940 203705642880 103156762605 15 79 = true) := ⟨by decide +kernel⟩
private lemma O740 : gBB 2 31 9693983940 203705642880 103156762605 = true :=
  gBB_succ (k := 1) (J := 79) (by decide +kernel) (qloop_seg (gBB 1) 2 9693983940 203705642880 103156762605 15 99985 79 S739.down (qloop_seg (gBB 1) 2 9693983940 203705642880 103156762605 63 99922 109 S738.down T737.down))

private def C741 : PLift (caseOK 1 4 2 1 29 2 = true) := ⟨by decide +kernel⟩
private def C742 : PLift (caseOK 1 4 2 1 29 3 = true) := ⟨by decide +kernel⟩
private def C743 : PLift (caseOK 1 4 2 1 29 4 = true) := ⟨by decide +kernel⟩
private def C744 : PLift (caseOK 1 4 2 1 29 5 = true) := ⟨by decide +kernel⟩
private def C745 : PLift (caseOK 1 4 2 1 29 6 = true) := ⟨by decide +kernel⟩
private def C746 : PLift (caseOK 1 4 2 1 29 7 = true) := ⟨by decide +kernel⟩
private def C747 : PLift (caseOK 1 4 2 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH748 : qsR 1 4 2 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 4 2 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O740)
    · exact C741.down
    · exact C742.down
    · exact C743.down
    · exact C744.down
    · exact C745.down
    · exact C746.down
    · exact C747.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 4 2 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C749 : PLift (caseOK 1 4 2 1 31 1 = true) := ⟨by decide +kernel⟩
private def C750 : PLift (caseOK 1 4 2 1 31 2 = true) := ⟨by decide +kernel⟩
private def C751 : PLift (caseOK 1 4 2 1 31 3 = true) := ⟨by decide +kernel⟩
private def C752 : PLift (caseOK 1 4 2 1 31 4 = true) := ⟨by decide +kernel⟩
private def C753 : PLift (caseOK 1 4 2 1 31 5 = true) := ⟨by decide +kernel⟩
private def C754 : PLift (caseOK 1 4 2 1 31 6 = true) := ⟨by decide +kernel⟩
private def C755 : PLift (caseOK 1 4 2 1 31 7 = true) := ⟨by decide +kernel⟩
private def C756 : PLift (caseOK 1 4 2 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH757 : qsR 1 4 2 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 4 2 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C749.down
    · exact C750.down
    · exact C751.down
    · exact C752.down
    · exact C753.down
    · exact C754.down
    · exact C755.down
    · exact C756.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 4 2 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS758 : PLift (qsR 1 4 2 1 33 26 = true) := ⟨by decide +kernel⟩
private def X100 : PLift (boxOK 1 4 2 1 = true) := ⟨box_of (qs_cutA 30 (qs_split 25 2 28 QS736.down (qs_split 29 1 27 QH748 (qs_split 31 1 26 QH757 QS758.down))) (by decide +kernel))⟩

private def QS760 : PLift (qsR 1 4 2 2 25 3 = true) := ⟨by decide +kernel⟩
private def QS761 : PLift (qsR 1 4 2 2 31 28 = true) := ⟨by decide +kernel⟩
private def X101 : PLift (boxOK 1 4 2 2 = true) := ⟨box_of (qs_cutA 31 (qs_split 25 3 28 QS760.down QS761.down) (by decide +kernel))⟩

private def X102 : PLift (boxOK 1 4 2 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 1 4 2 4 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 1 4 2 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def QS763 : PLift (qsR 1 4 3 1 25 3 = true) := ⟨by decide +kernel⟩
private def QS764 : PLift (qsR 1 4 3 1 31 27 = true) := ⟨by decide +kernel⟩
private def X105 : PLift (boxOK 1 4 3 1 = true) := ⟨box_of (qs_cutA 30 (qs_split 25 3 27 QS763.down QS764.down) (by decide +kernel))⟩

private def X106 : PLift (boxOK 1 4 3 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 1 4 3 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 1 4 3 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 1 4 4 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 1 4 4 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 1 4 4 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 1 4 5 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 1 4 5 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 1 4 6 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def QS766 : PLift (qsR 1 5 1 1 25 2 = true) := ⟨by decide +kernel⟩
private def T767 : PLift (qloop (gBB 1) 2 99935 195 14168130373 139012070400 70580942835 = true) := ⟨by decide +kernel⟩
private def S768 : PLift (segQ (gBB 1) 2 14168130373 139012070400 70580942835 29 137 = true) := ⟨by decide +kernel⟩
private def S769 : PLift (segQ (gBB 1) 2 14168130373 139012070400 70580942835 36 65 = true) := ⟨by decide +kernel⟩
private lemma O770 : gBB 2 31 14168130373 139012070400 70580942835 = true :=
  gBB_succ (k := 1) (J := 65) (by decide +kernel) (qloop_seg (gBB 1) 2 14168130373 139012070400 70580942835 36 99964 65 S769.down (qloop_seg (gBB 1) 2 14168130373 139012070400 70580942835 29 99935 137 S768.down T767.down))

private def C771 : PLift (caseOK 1 5 1 1 29 2 = true) := ⟨by decide +kernel⟩
private def C772 : PLift (caseOK 1 5 1 1 29 3 = true) := ⟨by decide +kernel⟩
private def C773 : PLift (caseOK 1 5 1 1 29 4 = true) := ⟨by decide +kernel⟩
private def C774 : PLift (caseOK 1 5 1 1 29 5 = true) := ⟨by decide +kernel⟩
private def C775 : PLift (caseOK 1 5 1 1 29 6 = true) := ⟨by decide +kernel⟩
private def C776 : PLift (caseOK 1 5 1 1 29 7 = true) := ⟨by decide +kernel⟩
private def C777 : PLift (caseOK 1 5 1 1 29 8 = true) := ⟨by decide +kernel⟩
private lemma QH778 : qsR 1 5 1 1 29 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 5 1 1 29 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact (caseOK_of (q := 29) (e := 1) O770)
    · exact C771.down
    · exact C772.down
    · exact C773.down
    · exact C774.down
    · exact C775.down
    · exact C776.down
    · exact C777.down
  show (smallDiv 29 || (List.range' 1 8).all (fun e => caseOK 1 5 1 1 29 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def C779 : PLift (caseOK 1 5 1 1 31 1 = true) := ⟨by decide +kernel⟩
private def C780 : PLift (caseOK 1 5 1 1 31 2 = true) := ⟨by decide +kernel⟩
private def C781 : PLift (caseOK 1 5 1 1 31 3 = true) := ⟨by decide +kernel⟩
private def C782 : PLift (caseOK 1 5 1 1 31 4 = true) := ⟨by decide +kernel⟩
private def C783 : PLift (caseOK 1 5 1 1 31 5 = true) := ⟨by decide +kernel⟩
private def C784 : PLift (caseOK 1 5 1 1 31 6 = true) := ⟨by decide +kernel⟩
private def C785 : PLift (caseOK 1 5 1 1 31 7 = true) := ⟨by decide +kernel⟩
private def C786 : PLift (caseOK 1 5 1 1 31 8 = true) := ⟨by decide +kernel⟩
private lemma QH787 : qsR 1 5 1 1 31 1 = true := by
  have hE : ∀ e ∈ List.range' 1 8, caseOK 1 5 1 1 31 e = true := by
    intro e he
    rw [List.mem_range'_1] at he
    obtain ⟨h1, h2⟩ := he
    interval_cases e
    · exact C779.down
    · exact C780.down
    · exact C781.down
    · exact C782.down
    · exact C783.down
    · exact C784.down
    · exact C785.down
    · exact C786.down
  show (smallDiv 31 || (List.range' 1 8).all (fun e => caseOK 1 5 1 1 31 e)) && true = true
  rw [List.all_eq_true.mpr hE]
  simp

private def QS788 : PLift (qsR 1 5 1 1 33 23 = true) := ⟨by decide +kernel⟩
private def X115 : PLift (boxOK 1 5 1 1 = true) := ⟨box_of (qs_cutA 27 (qs_split 25 2 25 QS766.down (qs_split 29 1 24 QH778 (qs_split 31 1 23 QH787 QS788.down))) (by decide +kernel))⟩

private def QS790 : PLift (qsR 1 5 1 2 25 3 = true) := ⟨by decide +kernel⟩
private def QS791 : PLift (qsR 1 5 1 2 31 26 = true) := ⟨by decide +kernel⟩
private def X116 : PLift (boxOK 1 5 1 2 = true) := ⟨box_of (qs_cutA 29 (qs_split 25 3 26 QS790.down QS791.down) (by decide +kernel))⟩

private def X117 : PLift (boxOK 1 5 1 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 1 5 1 4 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 1 5 1 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def QS793 : PLift (qsR 1 5 2 1 25 3 = true) := ⟨by decide +kernel⟩
private def QS794 : PLift (qsR 1 5 2 1 31 27 = true) := ⟨by decide +kernel⟩
private def X120 : PLift (boxOK 1 5 2 1 = true) := ⟨box_of (qs_cutA 30 (qs_split 25 3 27 QS793.down QS794.down) (by decide +kernel))⟩

private def X121 : PLift (boxOK 1 5 2 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 1 5 2 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 1 5 2 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 1 5 3 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 1 5 3 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 1 5 3 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 1 5 4 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 1 5 4 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 1 5 5 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def QS796 : PLift (qsR 1 6 1 1 25 3 = true) := ⟨by decide +kernel⟩
private def QS797 : PLift (qsR 1 6 1 1 31 24 = true) := ⟨by decide +kernel⟩
private def X130 : PLift (boxOK 1 6 1 1 = true) := ⟨box_of (qs_cutA 27 (qs_split 25 3 24 QS796.down QS797.down) (by decide +kernel))⟩

private def X131 : PLift (boxOK 1 6 1 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 1 6 1 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 1 6 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 1 6 2 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 1 6 2 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 1 6 2 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 1 6 3 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 1 6 3 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 1 6 4 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 1 7 1 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 1 7 1 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 1 7 1 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 1 7 2 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 1 7 2 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 1 7 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 1 8 1 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 1 8 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 1 8 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 1 9 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 1 9 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 1 9 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 1 10 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 2 1 1 1 = true) := ⟨box_of (qs_cutA 76 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 2 1 1 2 = true) := ⟨box_of (qs_cutA 84 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 2 1 1 3 = true) := ⟨box_of (qs_cutA 84 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 2 1 1 4 = true) := ⟨box_of (qs_cutA 84 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 2 1 1 5 = true) := ⟨box_of (qs_cutA 84 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 2 1 1 6 = true) := ⟨box_of (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 2 1 1 7 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 2 1 1 8 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 2 1 2 1 = true) := ⟨box_of (qs_cutA 88 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 2 1 2 2 = true) := ⟨box_of (qs_cutA 98 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 2 1 2 3 = true) := ⟨box_of (qs_cutA 99 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 2 1 2 4 = true) := ⟨box_of (qs_cutA 99 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 2 1 2 5 = true) := ⟨box_of (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 2 1 2 6 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 2 1 2 7 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 2 1 3 1 = true) := ⟨box_of (qs_cutA 89 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 2 1 3 2 = true) := ⟨box_of (qs_cutA 99 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 2 1 3 3 = true) := ⟨box_of (qs_cutA 100 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 2 1 3 4 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 2 1 3 5 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 2 1 3 6 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 2 1 4 1 = true) := ⟨box_of (qs_cutA 89 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 2 1 4 2 = true) := ⟨box_of (qs_cutA 99 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 2 1 4 3 = true) := ⟨box_of (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 2 1 4 4 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 2 1 4 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 2 1 5 1 = true) := ⟨box_of (qs_cutA 89 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 2 1 5 2 = true) := ⟨box_of (qs_cut 70 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 2 1 5 3 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 2 1 5 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 2 1 6 1 = true) := ⟨box_of (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 2 1 6 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 2 1 6 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 2 1 7 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 2 1 7 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 2 1 8 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 2 2 1 1 = true) := ⟨box_of (qs_cutA 105 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 2 2 1 2 = true) := ⟨box_of (qs_cutA 119 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 2 2 1 3 = true) := ⟨box_of (qs_cutA 120 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 2 2 1 4 = true) := ⟨box_of (qs_cutA 120 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 2 2 1 5 = true) := ⟨box_of (qs_cut 66 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 2 2 1 6 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 2 2 1 7 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 2 2 2 1 = true) := ⟨box_of (qs_cutA 127 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 2 2 2 2 = true) := ⟨box_of (qs_cutA 147 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 2 2 2 3 = true) := ⟨box_of (qs_cutA 148 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 2 2 2 4 = true) := ⟨box_of (qs_cut 70 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 2 2 2 5 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 2 2 2 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 2 2 3 1 = true) := ⟨box_of (qs_cutA 128 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 2 2 3 2 = true) := ⟨box_of (qs_cutA 149 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 2 2 3 3 = true) := ⟨box_of (qs_cut 74 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 2 2 3 4 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 2 2 3 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 2 2 4 1 = true) := ⟨box_of (qs_cutA 128 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 2 2 4 2 = true) := ⟨box_of (qs_cut 78 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 2 2 4 3 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 2 2 4 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 2 2 5 1 = true) := ⟨box_of (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 2 2 5 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 2 2 5 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 2 2 6 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 2 2 6 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 2 2 7 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 2 3 1 1 = true) := ⟨box_of (qs_cutA 108 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 2 3 1 2 = true) := ⟨box_of (qs_cutA 123 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 2 3 1 3 = true) := ⟨box_of (qs_cutA 124 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 2 3 1 4 = true) := ⟨box_of (qs_cut 78 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 2 3 1 5 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 2 3 1 6 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 2 3 2 1 = true) := ⟨box_of (qs_cutA 131 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 2 3 2 2 = true) := ⟨box_of (qs_cutA 153 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 2 3 2 3 = true) := ⟨box_of (qs_cut 83 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 2 3 2 4 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 2 3 2 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 2 3 3 1 = true) := ⟨box_of (qs_cutA 132 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 2 3 3 2 = true) := ⟨box_of (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 2 3 3 3 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 2 3 3 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 2 3 4 1 = true) := ⟨box_of (qs_cut 93 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 2 3 4 2 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 2 3 4 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 2 3 5 1 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 2 3 5 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 2 3 6 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 2 4 1 1 = true) := ⟨box_of (qs_cutA 108 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 2 4 1 2 = true) := ⟨box_of (qs_cutA 123 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 2 4 1 3 = true) := ⟨box_of (qs_cut 92 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 2 4 1 4 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 2 4 1 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 2 4 2 1 = true) := ⟨box_of (qs_cutA 131 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 2 4 2 2 = true) := ⟨box_of (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 2 4 2 3 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 2 4 2 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 2 4 3 1 = true) := ⟨box_of (qs_cut 103 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 2 4 3 2 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 2 4 3 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 2 4 4 1 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 2 4 4 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 2 4 5 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 2 5 1 1 = true) := ⟨box_of (qs_cutA 108 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 2 5 1 2 = true) := ⟨box_of (qs_cut 109 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 2 5 1 3 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 2 5 1 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 2 5 2 1 = true) := ⟨box_of (qs_cut 115 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 2 5 2 2 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 2 5 2 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 2 5 3 1 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 2 5 3 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 2 5 4 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 2 5 5 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 2 6 1 1 = true) := ⟨box_of (qs_cutA 108 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 2 6 1 2 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 2 6 1 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 2 6 2 1 = true) := ⟨box_of (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 2 6 2 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 2 6 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 2 6 3 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 2 6 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 2 6 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 2 7 1 1 = true) := ⟨box_of (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 2 7 1 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 2 7 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 2 7 2 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 2 7 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 2 7 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 2 8 1 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 2 8 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 2 8 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 2 9 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 3 1 1 1 = true) := ⟨box_of (qs_cutA 112 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 3 1 1 2 = true) := ⟨box_of (qs_cutA 128 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 3 1 1 3 = true) := ⟨box_of (qs_cutA 129 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 3 1 1 4 = true) := ⟨box_of (qs_cutA 129 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 3 1 1 5 = true) := ⟨box_of (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 3 1 1 6 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 3 1 1 7 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 3 1 2 1 = true) := ⟨box_of (qs_cutA 137 (by decide +kernel) (by decide +kernel))⟩
private def X291 : PLift (boxOK 3 1 2 2 = true) := ⟨box_of (qs_cutA 160 (by decide +kernel) (by decide +kernel))⟩
private def X292 : PLift (boxOK 3 1 2 3 = true) := ⟨box_of (qs_cutA 162 (by decide +kernel) (by decide +kernel))⟩
private def X293 : PLift (boxOK 3 1 2 4 = true) := ⟨box_of (qs_cut 93 (by decide +kernel) (by decide +kernel))⟩
private def X294 : PLift (boxOK 3 1 2 5 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 3 1 2 6 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X296 : PLift (boxOK 3 1 3 1 = true) := ⟨box_of (qs_cutA 138 (by decide +kernel) (by decide +kernel))⟩
private def X297 : PLift (boxOK 3 1 3 2 = true) := ⟨box_of (qs_cutA 162 (by decide +kernel) (by decide +kernel))⟩
private def X298 : PLift (boxOK 3 1 3 3 = true) := ⟨box_of (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 3 1 3 4 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 3 1 3 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 3 1 4 1 = true) := ⟨box_of (qs_cutA 138 (by decide +kernel) (by decide +kernel))⟩
private def X302 : PLift (boxOK 3 1 4 2 = true) := ⟨box_of (qs_cut 103 (by decide +kernel) (by decide +kernel))⟩
private def X303 : PLift (boxOK 3 1 4 3 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X304 : PLift (boxOK 3 1 4 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 3 1 5 1 = true) := ⟨box_of (qs_cut 109 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 3 1 5 2 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 3 1 5 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 3 1 6 1 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 3 1 6 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 3 1 7 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 3 2 1 1 = true) := ⟨box_of (qs_cutA 178 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 3 2 1 2 = true) := ⟨box_of (qs_cutA 217 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 3 2 1 3 = true) := ⟨box_of (qs_cutA 219 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 3 2 1 4 = true) := ⟨box_of (qs_cut 103 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 3 2 1 5 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 3 2 1 6 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 3 2 2 1 = true) := ⟨box_of (qs_cutA 241 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 3 2 2 2 = true) := ⟨box_of (qs_cut 255 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 3 2 2 3 = true) := ⟨box_of (qs_cut 109 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 3 2 2 4 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 3 2 2 5 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X322 : PLift (boxOK 3 2 3 1 = true) := ⟨box_of (qs_cutA 246 (by decide +kernel) (by decide +kernel))⟩
private def X323 : PLift (boxOK 3 2 3 2 = true) := ⟨box_of (qs_cut 115 (by decide +kernel) (by decide +kernel))⟩
private def X324 : PLift (boxOK 3 2 3 3 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 3 2 3 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 3 2 4 1 = true) := ⟨box_of (qs_cut 121 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 3 2 4 2 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X328 : PLift (boxOK 3 2 4 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X329 : PLift (boxOK 3 2 5 1 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 3 2 5 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 3 2 6 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 3 2 6 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 3 2 7 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 3 3 1 1 = true) := ⟨box_of (qs_cutA 186 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 3 3 1 2 = true) := ⟨box_of (qs_cutA 229 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 3 3 1 3 = true) := ⟨box_of (qs_cut 121 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 3 3 1 4 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 3 3 1 5 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 3 3 2 1 = true) := ⟨box_of (qs_cutA 256 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 3 3 2 2 = true) := ⟨box_of (qs_cut 128 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 3 3 2 3 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 3 3 2 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 3 3 3 1 = true) := ⟨box_of (qs_cut 135 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 3 3 3 2 = true) := ⟨box_of (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 3 3 3 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 3 3 3 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 3 3 4 1 = true) := ⟨box_of (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 3 3 4 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 3 3 4 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X350 : PLift (boxOK 3 3 5 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X351 : PLift (boxOK 3 3 5 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X352 : PLift (boxOK 3 3 6 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 3 4 1 1 = true) := ⟨box_of (qs_cutA 186 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 3 4 1 2 = true) := ⟨box_of (qs_cut 142 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 3 4 1 3 = true) := ⟨box_of (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X356 : PLift (boxOK 3 4 1 4 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X357 : PLift (boxOK 3 4 1 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 3 4 2 1 = true) := ⟨box_of (qs_cut 149 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 3 4 2 2 = true) := ⟨box_of (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 3 4 2 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 3 4 2 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 3 4 3 1 = true) := ⟨box_of (qs_cut 64 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 3 4 3 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 3 4 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X365 : PLift (boxOK 3 4 4 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X366 : PLift (boxOK 3 4 4 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 3 4 5 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 3 5 1 1 = true) := ⟨box_of (qs_cut 166 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 3 5 1 2 = true) := ⟨box_of (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 3 5 1 3 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 3 5 1 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 3 5 2 1 = true) := ⟨box_of (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 3 5 2 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 3 5 2 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X375 : PLift (boxOK 3 5 3 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X376 : PLift (boxOK 3 5 3 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X377 : PLift (boxOK 3 5 4 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 3 6 1 1 = true) := ⟨box_of (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 3 6 1 2 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 3 6 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 3 6 2 1 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 3 6 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 3 6 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 3 7 1 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 3 7 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 3 7 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 3 8 1 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 4 1 1 1 = true) := ⟨box_of (qs_cutA 123 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 4 1 1 2 = true) := ⟨box_of (qs_cutA 142 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 4 1 1 3 = true) := ⟨box_of (qs_cutA 143 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 4 1 1 4 = true) := ⟨box_of (qs_cut 135 (by decide +kernel) (by decide +kernel))⟩
private def X392 : PLift (boxOK 4 1 1 5 = true) := ⟨box_of (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X393 : PLift (boxOK 4 1 1 6 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X394 : PLift (boxOK 4 1 1 7 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X395 : PLift (boxOK 4 1 2 1 = true) := ⟨box_of (qs_cutA 153 (by decide +kernel) (by decide +kernel))⟩
private def X396 : PLift (boxOK 4 1 2 2 = true) := ⟨box_of (qs_cutA 182 (by decide +kernel) (by decide +kernel))⟩
private def X397 : PLift (boxOK 4 1 2 3 = true) := ⟨box_of (qs_cut 142 (by decide +kernel) (by decide +kernel))⟩
private def X398 : PLift (boxOK 4 1 2 4 = true) := ⟨box_of (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X399 : PLift (boxOK 4 1 2 5 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X400 : PLift (boxOK 4 1 2 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X401 : PLift (boxOK 4 1 3 1 = true) := ⟨box_of (qs_cutA 155 (by decide +kernel) (by decide +kernel))⟩
private def X402 : PLift (boxOK 4 1 3 2 = true) := ⟨box_of (qs_cut 150 (by decide +kernel) (by decide +kernel))⟩
private def X403 : PLift (boxOK 4 1 3 3 = true) := ⟨box_of (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X404 : PLift (boxOK 4 1 3 4 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X405 : PLift (boxOK 4 1 3 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X406 : PLift (boxOK 4 1 4 1 = true) := ⟨box_of (qs_cutA 155 (by decide +kernel) (by decide +kernel))⟩
private def X407 : PLift (boxOK 4 1 4 2 = true) := ⟨box_of (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X408 : PLift (boxOK 4 1 4 3 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X409 : PLift (boxOK 4 1 4 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X410 : PLift (boxOK 4 1 5 1 = true) := ⟨box_of (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X411 : PLift (boxOK 4 1 5 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X412 : PLift (boxOK 4 1 5 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X413 : PLift (boxOK 4 1 6 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X414 : PLift (boxOK 4 1 6 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X415 : PLift (boxOK 4 1 7 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X416 : PLift (boxOK 4 2 1 1 = true) := ⟨box_of (qs_cutA 204 (by decide +kernel) (by decide +kernel))⟩
private def X417 : PLift (boxOK 4 2 1 2 = true) := ⟨box_of (qs_cutA 257 (by decide +kernel) (by decide +kernel))⟩
private def X418 : PLift (boxOK 4 2 1 3 = true) := ⟨box_of (qs_cut 157 (by decide +kernel) (by decide +kernel))⟩
private def X419 : PLift (boxOK 4 2 1 4 = true) := ⟨box_of (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X420 : PLift (boxOK 4 2 1 5 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X421 : PLift (boxOK 4 2 1 6 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X422 : PLift (boxOK 4 2 2 1 = true) := ⟨box_of (qs_cutA 291 (by decide +kernel) (by decide +kernel))⟩
private def X423 : PLift (boxOK 4 2 2 2 = true) := ⟨box_of (qs_cut 166 (by decide +kernel) (by decide +kernel))⟩
private def X424 : PLift (boxOK 4 2 2 3 = true) := ⟨box_of (qs_cut 68 (by decide +kernel) (by decide +kernel))⟩
private def X425 : PLift (boxOK 4 2 2 4 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X426 : PLift (boxOK 4 2 2 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X427 : PLift (boxOK 4 2 3 1 = true) := ⟨box_of (qs_cut 175 (by decide +kernel) (by decide +kernel))⟩
private def X428 : PLift (boxOK 4 2 3 2 = true) := ⟨box_of (qs_cut 72 (by decide +kernel) (by decide +kernel))⟩
private def X429 : PLift (boxOK 4 2 3 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X430 : PLift (boxOK 4 2 3 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X431 : PLift (boxOK 4 2 4 1 = true) := ⟨box_of (qs_cut 77 (by decide +kernel) (by decide +kernel))⟩
private def X432 : PLift (boxOK 4 2 4 2 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X433 : PLift (boxOK 4 2 4 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X434 : PLift (boxOK 4 2 5 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X435 : PLift (boxOK 4 2 5 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X436 : PLift (boxOK 4 2 6 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X437 : PLift (boxOK 4 3 1 1 = true) := ⟨box_of (qs_cutA 215 (by decide +kernel) (by decide +kernel))⟩
private def X438 : PLift (boxOK 4 3 1 2 = true) := ⟨box_of (qs_cut 184 (by decide +kernel) (by decide +kernel))⟩
private def X439 : PLift (boxOK 4 3 1 3 = true) := ⟨box_of (qs_cut 77 (by decide +kernel) (by decide +kernel))⟩
private def X440 : PLift (boxOK 4 3 1 4 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X441 : PLift (boxOK 4 3 1 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X442 : PLift (boxOK 4 3 2 1 = true) := ⟨box_of (qs_cut 193 (by decide +kernel) (by decide +kernel))⟩
private def X443 : PLift (boxOK 4 3 2 2 = true) := ⟨box_of (qs_cut 81 (by decide +kernel) (by decide +kernel))⟩
private def X444 : PLift (boxOK 4 3 2 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X445 : PLift (boxOK 4 3 2 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X446 : PLift (boxOK 4 3 3 1 = true) := ⟨box_of (qs_cut 86 (by decide +kernel) (by decide +kernel))⟩
private def X447 : PLift (boxOK 4 3 3 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X448 : PLift (boxOK 4 3 3 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X449 : PLift (boxOK 4 3 4 1 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X450 : PLift (boxOK 4 3 4 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X451 : PLift (boxOK 4 3 5 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X452 : PLift (boxOK 4 4 1 1 = true) := ⟨box_of (qs_cut 214 (by decide +kernel) (by decide +kernel))⟩
private def X453 : PLift (boxOK 4 4 1 2 = true) := ⟨box_of (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X454 : PLift (boxOK 4 4 1 3 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X455 : PLift (boxOK 4 4 1 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X456 : PLift (boxOK 4 4 2 1 = true) := ⟨box_of (qs_cut 95 (by decide +kernel) (by decide +kernel))⟩
private def X457 : PLift (boxOK 4 4 2 2 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X458 : PLift (boxOK 4 4 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X459 : PLift (boxOK 4 4 3 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X460 : PLift (boxOK 4 4 3 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X461 : PLift (boxOK 4 4 4 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X462 : PLift (boxOK 4 5 1 1 = true) := ⟨box_of (qs_cut 106 (by decide +kernel) (by decide +kernel))⟩
private def X463 : PLift (boxOK 4 5 1 2 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X464 : PLift (boxOK 4 5 1 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X465 : PLift (boxOK 4 5 2 1 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X466 : PLift (boxOK 4 5 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X467 : PLift (boxOK 4 5 3 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X468 : PLift (boxOK 4 6 1 1 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X469 : PLift (boxOK 4 6 1 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X470 : PLift (boxOK 4 6 2 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X471 : PLift (boxOK 4 6 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X472 : PLift (boxOK 4 7 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X473 : PLift (boxOK 4 7 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X474 : PLift (boxOK 4 7 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X475 : PLift (boxOK 4 8 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X476 : PLift (boxOK 5 1 1 1 = true) := ⟨box_of (qs_cutA 125 (by decide +kernel) (by decide +kernel))⟩
private def X477 : PLift (boxOK 5 1 1 2 = true) := ⟨box_of (qs_cutA 145 (by decide +kernel) (by decide +kernel))⟩
private def X478 : PLift (boxOK 5 1 1 3 = true) := ⟨box_of (qs_cutA 146 (by decide +kernel) (by decide +kernel))⟩
private def X479 : PLift (boxOK 5 1 1 4 = true) := ⟨box_of (qs_cut 86 (by decide +kernel) (by decide +kernel))⟩
private def X480 : PLift (boxOK 5 1 1 5 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X481 : PLift (boxOK 5 1 1 6 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X482 : PLift (boxOK 5 1 2 1 = true) := ⟨box_of (qs_cutA 156 (by decide +kernel) (by decide +kernel))⟩
private def X483 : PLift (boxOK 5 1 2 2 = true) := ⟨box_of (qs_cutA 187 (by decide +kernel) (by decide +kernel))⟩
private def X484 : PLift (boxOK 5 1 2 3 = true) := ⟨box_of (qs_cut 90 (by decide +kernel) (by decide +kernel))⟩
private def X485 : PLift (boxOK 5 1 2 4 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X486 : PLift (boxOK 5 1 2 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X487 : PLift (boxOK 5 1 3 1 = true) := ⟨box_of (qs_cutA 158 (by decide +kernel) (by decide +kernel))⟩
private def X488 : PLift (boxOK 5 1 3 2 = true) := ⟨box_of (qs_cut 96 (by decide +kernel) (by decide +kernel))⟩
private def X489 : PLift (boxOK 5 1 3 3 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X490 : PLift (boxOK 5 1 3 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X491 : PLift (boxOK 5 1 4 1 = true) := ⟨box_of (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X492 : PLift (boxOK 5 1 4 2 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X493 : PLift (boxOK 5 1 4 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X494 : PLift (boxOK 5 1 5 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X495 : PLift (boxOK 5 1 5 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X496 : PLift (boxOK 5 1 6 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X497 : PLift (boxOK 5 2 1 1 = true) := ⟨box_of (qs_cutA 210 (by decide +kernel) (by decide +kernel))⟩
private def X498 : PLift (boxOK 5 2 1 2 = true) := ⟨box_of (qs_cut 237 (by decide +kernel) (by decide +kernel))⟩
private def X499 : PLift (boxOK 5 2 1 3 = true) := ⟨box_of (qs_cut 101 (by decide +kernel) (by decide +kernel))⟩
private def X500 : PLift (boxOK 5 2 1 4 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X501 : PLift (boxOK 5 2 1 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X502 : PLift (boxOK 5 2 2 1 = true) := ⟨box_of (qs_cut 249 (by decide +kernel) (by decide +kernel))⟩
private def X503 : PLift (boxOK 5 2 2 2 = true) := ⟨box_of (qs_cut 106 (by decide +kernel) (by decide +kernel))⟩
private def X504 : PLift (boxOK 5 2 2 3 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X505 : PLift (boxOK 5 2 2 4 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X506 : PLift (boxOK 5 2 3 1 = true) := ⟨box_of (qs_cut 112 (by decide +kernel) (by decide +kernel))⟩
private def X507 : PLift (boxOK 5 2 3 2 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X508 : PLift (boxOK 5 2 3 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X509 : PLift (boxOK 5 2 4 1 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X510 : PLift (boxOK 5 2 4 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X511 : PLift (boxOK 5 2 5 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X512 : PLift (boxOK 5 3 1 1 = true) := ⟨box_of (qs_cutA 221 (by decide +kernel) (by decide +kernel))⟩
private def X513 : PLift (boxOK 5 3 1 2 = true) := ⟨box_of (qs_cut 118 (by decide +kernel) (by decide +kernel))⟩
private def X514 : PLift (boxOK 5 3 1 3 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X515 : PLift (boxOK 5 3 1 4 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X516 : PLift (boxOK 5 3 2 1 = true) := ⟨box_of (qs_cut 125 (by decide +kernel) (by decide +kernel))⟩
private def X517 : PLift (boxOK 5 3 2 2 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X518 : PLift (boxOK 5 3 2 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X519 : PLift (boxOK 5 3 3 1 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X520 : PLift (boxOK 5 3 3 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X521 : PLift (boxOK 5 3 4 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X522 : PLift (boxOK 5 3 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X523 : PLift (boxOK 5 3 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X524 : PLift (boxOK 5 4 1 1 = true) := ⟨box_of (qs_cut 139 (by decide +kernel) (by decide +kernel))⟩
private def X525 : PLift (boxOK 5 4 1 2 = true) := ⟨box_of (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X526 : PLift (boxOK 5 4 1 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X527 : PLift (boxOK 5 4 1 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X528 : PLift (boxOK 5 4 2 1 = true) := ⟨box_of (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X529 : PLift (boxOK 5 4 2 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X530 : PLift (boxOK 5 4 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X531 : PLift (boxOK 5 4 3 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X532 : PLift (boxOK 5 4 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X533 : PLift (boxOK 5 4 4 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X534 : PLift (boxOK 5 5 1 1 = true) := ⟨box_of (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X535 : PLift (boxOK 5 5 1 2 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X536 : PLift (boxOK 5 5 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X537 : PLift (boxOK 5 5 2 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X538 : PLift (boxOK 5 5 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X539 : PLift (boxOK 5 5 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X540 : PLift (boxOK 5 6 1 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X541 : PLift (boxOK 5 6 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X542 : PLift (boxOK 5 6 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X543 : PLift (boxOK 5 7 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X544 : PLift (boxOK 6 1 1 1 = true) := ⟨box_of (qs_cutA 126 (by decide +kernel) (by decide +kernel))⟩
private def X545 : PLift (boxOK 6 1 1 2 = true) := ⟨box_of (qs_cutA 146 (by decide +kernel) (by decide +kernel))⟩
private def X546 : PLift (boxOK 6 1 1 3 = true) := ⟨box_of (qs_cut 132 (by decide +kernel) (by decide +kernel))⟩
private def X547 : PLift (boxOK 6 1 1 4 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X548 : PLift (boxOK 6 1 1 5 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X549 : PLift (boxOK 6 1 2 1 = true) := ⟨box_of (qs_cutA 157 (by decide +kernel) (by decide +kernel))⟩
private def X550 : PLift (boxOK 6 1 2 2 = true) := ⟨box_of (qs_cut 139 (by decide +kernel) (by decide +kernel))⟩
private def X551 : PLift (boxOK 6 1 2 3 = true) := ⟨box_of (qs_cut 56 (by decide +kernel) (by decide +kernel))⟩
private def X552 : PLift (boxOK 6 1 2 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X553 : PLift (boxOK 6 1 2 5 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X554 : PLift (boxOK 6 1 3 1 = true) := ⟨box_of (qs_cut 146 (by decide +kernel) (by decide +kernel))⟩
private def X555 : PLift (boxOK 6 1 3 2 = true) := ⟨box_of (qs_cut 59 (by decide +kernel) (by decide +kernel))⟩
private def X556 : PLift (boxOK 6 1 3 3 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X557 : PLift (boxOK 6 1 3 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X558 : PLift (boxOK 6 1 4 1 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X559 : PLift (boxOK 6 1 4 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X560 : PLift (boxOK 6 1 4 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X561 : PLift (boxOK 6 1 5 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X562 : PLift (boxOK 6 1 5 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X563 : PLift (boxOK 6 1 6 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X564 : PLift (boxOK 6 2 1 1 = true) := ⟨box_of (qs_cutA 212 (by decide +kernel) (by decide +kernel))⟩
private def X565 : PLift (boxOK 6 2 1 2 = true) := ⟨box_of (qs_cut 154 (by decide +kernel) (by decide +kernel))⟩
private def X566 : PLift (boxOK 6 2 1 3 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X567 : PLift (boxOK 6 2 1 4 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X568 : PLift (boxOK 6 2 1 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X569 : PLift (boxOK 6 2 2 1 = true) := ⟨box_of (qs_cut 162 (by decide +kernel) (by decide +kernel))⟩
private def X570 : PLift (boxOK 6 2 2 2 = true) := ⟨box_of (qs_cut 67 (by decide +kernel) (by decide +kernel))⟩
private def X571 : PLift (boxOK 6 2 2 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X572 : PLift (boxOK 6 2 2 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X573 : PLift (boxOK 6 2 3 1 = true) := ⟨box_of (qs_cut 71 (by decide +kernel) (by decide +kernel))⟩
private def X574 : PLift (boxOK 6 2 3 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X575 : PLift (boxOK 6 2 3 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X576 : PLift (boxOK 6 2 4 1 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X577 : PLift (boxOK 6 2 4 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X578 : PLift (boxOK 6 2 5 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X579 : PLift (boxOK 6 3 1 1 = true) := ⟨box_of (qs_cut 180 (by decide +kernel) (by decide +kernel))⟩
private def X580 : PLift (boxOK 6 3 1 2 = true) := ⟨box_of (qs_cut 75 (by decide +kernel) (by decide +kernel))⟩
private def X581 : PLift (boxOK 6 3 1 3 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X582 : PLift (boxOK 6 3 1 4 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X583 : PLift (boxOK 6 3 2 1 = true) := ⟨box_of (qs_cut 79 (by decide +kernel) (by decide +kernel))⟩
private def X584 : PLift (boxOK 6 3 2 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X585 : PLift (boxOK 6 3 2 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X586 : PLift (boxOK 6 3 3 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X587 : PLift (boxOK 6 3 3 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X588 : PLift (boxOK 6 3 4 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X589 : PLift (boxOK 6 4 1 1 = true) := ⟨box_of (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X590 : PLift (boxOK 6 4 1 2 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X591 : PLift (boxOK 6 4 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X592 : PLift (boxOK 6 4 2 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X593 : PLift (boxOK 6 4 2 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X594 : PLift (boxOK 6 4 3 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X595 : PLift (boxOK 6 5 1 1 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X596 : PLift (boxOK 6 5 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X597 : PLift (boxOK 6 5 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X598 : PLift (boxOK 6 6 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X599 : PLift (boxOK 6 7 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X600 : PLift (boxOK 7 1 1 1 = true) := ⟨box_of (qs_cutA 126 (by decide +kernel) (by decide +kernel))⟩
private def X601 : PLift (boxOK 7 1 1 2 = true) := ⟨box_of (qs_cutA 146 (by decide +kernel) (by decide +kernel))⟩
private def X602 : PLift (boxOK 7 1 1 3 = true) := ⟨box_of (qs_cut 84 (by decide +kernel) (by decide +kernel))⟩
private def X603 : PLift (boxOK 7 1 1 4 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X604 : PLift (boxOK 7 1 1 5 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X605 : PLift (boxOK 7 1 2 1 = true) := ⟨box_of (qs_cutA 157 (by decide +kernel) (by decide +kernel))⟩
private def X606 : PLift (boxOK 7 1 2 2 = true) := ⟨box_of (qs_cut 88 (by decide +kernel) (by decide +kernel))⟩
private def X607 : PLift (boxOK 7 1 2 3 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X608 : PLift (boxOK 7 1 2 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X609 : PLift (boxOK 7 1 3 1 = true) := ⟨box_of (qs_cut 93 (by decide +kernel) (by decide +kernel))⟩
private def X610 : PLift (boxOK 7 1 3 2 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X611 : PLift (boxOK 7 1 3 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X612 : PLift (boxOK 7 1 4 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X613 : PLift (boxOK 7 1 4 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X614 : PLift (boxOK 7 1 5 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X615 : PLift (boxOK 7 2 1 1 = true) := ⟨box_of (qs_cutA 212 (by decide +kernel) (by decide +kernel))⟩
private def X616 : PLift (boxOK 7 2 1 2 = true) := ⟨box_of (qs_cut 98 (by decide +kernel) (by decide +kernel))⟩
private def X617 : PLift (boxOK 7 2 1 3 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X618 : PLift (boxOK 7 2 1 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X619 : PLift (boxOK 7 2 2 1 = true) := ⟨box_of (qs_cut 104 (by decide +kernel) (by decide +kernel))⟩
private def X620 : PLift (boxOK 7 2 2 2 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X621 : PLift (boxOK 7 2 2 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X622 : PLift (boxOK 7 2 3 1 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X623 : PLift (boxOK 7 2 3 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X624 : PLift (boxOK 7 2 4 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X625 : PLift (boxOK 7 3 1 1 = true) := ⟨box_of (qs_cut 116 (by decide +kernel) (by decide +kernel))⟩
private def X626 : PLift (boxOK 7 3 1 2 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X627 : PLift (boxOK 7 3 1 3 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X628 : PLift (boxOK 7 3 2 1 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X629 : PLift (boxOK 7 3 2 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X630 : PLift (boxOK 7 3 3 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X631 : PLift (boxOK 7 3 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X632 : PLift (boxOK 7 4 1 1 = true) := ⟨box_of (qs_cut 54 (by decide +kernel) (by decide +kernel))⟩
private def X633 : PLift (boxOK 7 4 1 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X634 : PLift (boxOK 7 4 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X635 : PLift (boxOK 7 4 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X636 : PLift (boxOK 7 4 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X637 : PLift (boxOK 7 4 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X638 : PLift (boxOK 7 5 1 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X639 : PLift (boxOK 7 5 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X640 : PLift (boxOK 7 5 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X641 : PLift (boxOK 7 6 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X642 : PLift (boxOK 8 1 1 1 = true) := ⟨box_of (qs_cutA 126 (by decide +kernel) (by decide +kernel))⟩
private def X643 : PLift (boxOK 8 1 1 2 = true) := ⟨box_of (qs_cut 129 (by decide +kernel) (by decide +kernel))⟩
private def X644 : PLift (boxOK 8 1 1 3 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X645 : PLift (boxOK 8 1 1 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X646 : PLift (boxOK 8 1 2 1 = true) := ⟨box_of (qs_cut 136 (by decide +kernel) (by decide +kernel))⟩
private def X647 : PLift (boxOK 8 1 2 2 = true) := ⟨box_of (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X648 : PLift (boxOK 8 1 2 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X649 : PLift (boxOK 8 1 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X650 : PLift (boxOK 8 1 3 1 = true) := ⟨box_of (qs_cut 58 (by decide +kernel) (by decide +kernel))⟩
private def X651 : PLift (boxOK 8 1 3 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X652 : PLift (boxOK 8 1 3 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X653 : PLift (boxOK 8 1 4 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X654 : PLift (boxOK 8 1 4 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X655 : PLift (boxOK 8 1 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X656 : PLift (boxOK 8 2 1 1 = true) := ⟨box_of (qs_cut 150 (by decide +kernel) (by decide +kernel))⟩
private def X657 : PLift (boxOK 8 2 1 2 = true) := ⟨box_of (qs_cut 61 (by decide +kernel) (by decide +kernel))⟩
private def X658 : PLift (boxOK 8 2 1 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X659 : PLift (boxOK 8 2 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X660 : PLift (boxOK 8 2 2 1 = true) := ⟨box_of (qs_cut 65 (by decide +kernel) (by decide +kernel))⟩
private def X661 : PLift (boxOK 8 2 2 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X662 : PLift (boxOK 8 2 2 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X663 : PLift (boxOK 8 2 3 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X664 : PLift (boxOK 8 2 3 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X665 : PLift (boxOK 8 2 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X666 : PLift (boxOK 8 3 1 1 = true) := ⟨box_of (qs_cut 73 (by decide +kernel) (by decide +kernel))⟩
private def X667 : PLift (boxOK 8 3 1 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X668 : PLift (boxOK 8 3 1 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X669 : PLift (boxOK 8 3 2 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X670 : PLift (boxOK 8 3 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X671 : PLift (boxOK 8 3 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X672 : PLift (boxOK 8 4 1 1 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X673 : PLift (boxOK 8 4 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X674 : PLift (boxOK 8 4 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X675 : PLift (boxOK 8 5 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X676 : PLift (boxOK 9 1 1 1 = true) := ⟨box_of (qs_cutA 126 (by decide +kernel) (by decide +kernel))⟩
private def X677 : PLift (boxOK 9 1 1 2 = true) := ⟨box_of (qs_cut 82 (by decide +kernel) (by decide +kernel))⟩
private def X678 : PLift (boxOK 9 1 1 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X679 : PLift (boxOK 9 1 1 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X680 : PLift (boxOK 9 1 2 1 = true) := ⟨box_of (qs_cut 86 (by decide +kernel) (by decide +kernel))⟩
private def X681 : PLift (boxOK 9 1 2 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X682 : PLift (boxOK 9 1 2 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X683 : PLift (boxOK 9 1 3 1 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X684 : PLift (boxOK 9 1 3 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X685 : PLift (boxOK 9 1 4 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X686 : PLift (boxOK 9 2 1 1 = true) := ⟨box_of (qs_cut 96 (by decide +kernel) (by decide +kernel))⟩
private def X687 : PLift (boxOK 9 2 1 2 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X688 : PLift (boxOK 9 2 1 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X689 : PLift (boxOK 9 2 2 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X690 : PLift (boxOK 9 2 2 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X691 : PLift (boxOK 9 2 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X692 : PLift (boxOK 9 3 1 1 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X693 : PLift (boxOK 9 3 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X694 : PLift (boxOK 9 3 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X695 : PLift (boxOK 9 4 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X696 : PLift (boxOK 9 4 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X697 : PLift (boxOK 9 5 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X698 : PLift (boxOK 10 1 1 1 = true) := ⟨box_of (qs_cut 126 (by decide +kernel) (by decide +kernel))⟩
private def X699 : PLift (boxOK 10 1 1 2 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X700 : PLift (boxOK 10 1 1 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X701 : PLift (boxOK 10 1 2 1 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X702 : PLift (boxOK 10 1 2 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X703 : PLift (boxOK 10 1 3 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X704 : PLift (boxOK 10 1 3 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X705 : PLift (boxOK 10 1 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X706 : PLift (boxOK 10 2 1 1 = true) := ⟨box_of (qs_cut 60 (by decide +kernel) (by decide +kernel))⟩
private def X707 : PLift (boxOK 10 2 1 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X708 : PLift (boxOK 10 2 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X709 : PLift (boxOK 10 2 2 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X710 : PLift (boxOK 10 2 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X711 : PLift (boxOK 10 2 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X712 : PLift (boxOK 10 3 1 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X713 : PLift (boxOK 10 3 1 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X714 : PLift (boxOK 10 3 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X715 : PLift (boxOK 10 4 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X716 : PLift (boxOK 11 1 1 1 = true) := ⟨box_of (qs_cut 80 (by decide +kernel) (by decide +kernel))⟩
private def X717 : PLift (boxOK 11 1 1 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X718 : PLift (boxOK 11 1 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X719 : PLift (boxOK 11 1 2 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X720 : PLift (boxOK 11 1 2 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X721 : PLift (boxOK 11 1 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X722 : PLift (boxOK 11 2 1 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X723 : PLift (boxOK 11 2 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X724 : PLift (boxOK 11 2 2 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X725 : PLift (boxOK 11 3 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X726 : PLift (boxOK 12 1 1 1 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X727 : PLift (boxOK 12 1 1 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X728 : PLift (boxOK 12 1 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X729 : PLift (boxOK 12 1 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X730 : PLift (boxOK 12 2 1 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X731 : PLift (boxOK 12 2 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X732 : PLift (boxOK 12 2 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X733 : PLift (boxOK 12 3 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X734 : PLift (boxOK 13 1 1 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X735 : PLift (boxOK 13 1 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X736 : PLift (boxOK 13 1 2 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X737 : PLift (boxOK 13 2 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X738 : PLift (boxOK 14 1 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X739 : PLift (boxOK 14 2 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X740 : PLift (boxOK 15 1 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3, b4] => boxOK b1 b2 b3 b4
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3, b4] => decide (PF b1 b2 b3 b4 * 606825 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ List.mem_filter.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 1, 3], [1, 1, 1, 4], [1, 1, 1, 5], [1, 1, 1, 6], [1, 1, 1, 7], [1, 1, 1, 8], [1, 1, 2, 1], [1, 1, 2, 2], [1, 1, 2, 3], [1, 1, 2, 4], [1, 1, 2, 5], [1, 1, 2, 6], [1, 1, 2, 7], [1, 1, 3, 1], [1, 1, 3, 2], [1, 1, 3, 3], [1, 1, 3, 4], [1, 1, 3, 5], [1, 1, 3, 6], [1, 1, 4, 1], [1, 1, 4, 2], [1, 1, 4, 3], [1, 1, 4, 4], [1, 1, 4, 5], [1, 1, 5, 1], [1, 1, 5, 2], [1, 1, 5, 3], [1, 1, 5, 4], [1, 1, 6, 1], [1, 1, 6, 2], [1, 1, 6, 3], [1, 1, 7, 1], [1, 1, 7, 2], [1, 1, 8, 1], [1, 1, 9, 1], [1, 2, 1, 1], [1, 2, 1, 2], [1, 2, 1, 3]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[1, 2, 1, 4], [1, 2, 1, 5], [1, 2, 1, 6], [1, 2, 1, 7], [1, 2, 2, 1], [1, 2, 2, 2], [1, 2, 2, 3], [1, 2, 2, 4], [1, 2, 2, 5], [1, 2, 2, 6], [1, 2, 3, 1], [1, 2, 3, 2], [1, 2, 3, 3], [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 4, 1], [1, 2, 4, 2], [1, 2, 4, 3], [1, 2, 4, 4], [1, 2, 5, 1], [1, 2, 5, 2], [1, 2, 5, 3], [1, 2, 6, 1], [1, 2, 6, 2], [1, 2, 6, 3], [1, 2, 7, 1], [1, 2, 7, 2], [1, 2, 8, 1], [1, 3, 1, 1], [1, 3, 1, 2], [1, 3, 1, 3], [1, 3, 1, 4], [1, 3, 1, 5], [1, 3, 1, 6], [1, 3, 2, 1], [1, 3, 2, 2], [1, 3, 2, 3], [1, 3, 2, 4], [1, 3, 2, 5], [1, 3, 3, 1]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL2 : List (List ℕ) :=
  [[1, 3, 3, 2], [1, 3, 3, 3], [1, 3, 3, 4], [1, 3, 3, 5], [1, 3, 4, 1], [1, 3, 4, 2], [1, 3, 4, 3], [1, 3, 4, 4], [1, 3, 5, 1], [1, 3, 5, 2], [1, 3, 5, 3], [1, 3, 6, 1], [1, 3, 6, 2], [1, 3, 7, 1], [1, 4, 1, 1], [1, 4, 1, 2], [1, 4, 1, 3], [1, 4, 1, 4], [1, 4, 1, 5], [1, 4, 1, 6], [1, 4, 2, 1], [1, 4, 2, 2], [1, 4, 2, 3], [1, 4, 2, 4], [1, 4, 2, 5], [1, 4, 3, 1], [1, 4, 3, 2], [1, 4, 3, 3], [1, 4, 3, 4], [1, 4, 4, 1], [1, 4, 4, 2], [1, 4, 4, 3], [1, 4, 5, 1], [1, 4, 5, 2], [1, 4, 6, 1], [1, 5, 1, 1], [1, 5, 1, 2], [1, 5, 1, 3], [1, 5, 1, 4], [1, 5, 1, 5]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[1, 5, 2, 1], [1, 5, 2, 2], [1, 5, 2, 3], [1, 5, 2, 4], [1, 5, 3, 1], [1, 5, 3, 2], [1, 5, 3, 3], [1, 5, 4, 1], [1, 5, 4, 2], [1, 5, 5, 1], [1, 6, 1, 1], [1, 6, 1, 2], [1, 6, 1, 3], [1, 6, 1, 4], [1, 6, 2, 1], [1, 6, 2, 2], [1, 6, 2, 3], [1, 6, 3, 1], [1, 6, 3, 2], [1, 6, 4, 1], [1, 7, 1, 1], [1, 7, 1, 2], [1, 7, 1, 3], [1, 7, 2, 1], [1, 7, 2, 2], [1, 7, 3, 1], [1, 8, 1, 1], [1, 8, 1, 2], [1, 8, 2, 1], [1, 9, 1, 1], [1, 9, 1, 2], [1, 9, 2, 1], [1, 10, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, List.forall_mem_cons.mpr ⟨X152.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (List.range' 1 10).flatMap (fun b2 => (List.range' 1 9).flatMap (fun b3 => (List.range' 1 8).map (fun b4 => [1, b2, b3, b4])))

private def cover1 : PLift ((allB1).filter liveP = liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3)))) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 1 b2 b3 b4 < 2 * PF 1 b2 b3 b4) (hs : PF 1 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 1 b2 b3 b4 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 1 11 1 1 ≤ PF 1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 11 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 9 := by
    by_contra hc
    have k1 : PF 1 1 10 1 ≤ PF 1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 10 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 8 := by
    by_contra hc
    have k1 : PF 1 1 1 9 ≤ PF 1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 1 9 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [1, b2, b3, b4] ∈ allB1 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [1, b2, b3, b4] ∈ liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3))) := by
    rw [← cover1.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC0 [1, b2, b3, b4] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC1 [1, b2, b3, b4] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC2 [1, b2, b3, b4] h
  exact LC3 [1, b2, b3, b4] hlv

private def liveL4 : List (List ℕ) :=
  [[2, 1, 1, 1], [2, 1, 1, 2], [2, 1, 1, 3], [2, 1, 1, 4], [2, 1, 1, 5], [2, 1, 1, 6], [2, 1, 1, 7], [2, 1, 1, 8], [2, 1, 2, 1], [2, 1, 2, 2], [2, 1, 2, 3], [2, 1, 2, 4], [2, 1, 2, 5], [2, 1, 2, 6], [2, 1, 2, 7], [2, 1, 3, 1], [2, 1, 3, 2], [2, 1, 3, 3], [2, 1, 3, 4], [2, 1, 3, 5], [2, 1, 3, 6], [2, 1, 4, 1], [2, 1, 4, 2], [2, 1, 4, 3], [2, 1, 4, 4], [2, 1, 4, 5], [2, 1, 5, 1], [2, 1, 5, 2], [2, 1, 5, 3], [2, 1, 5, 4], [2, 1, 6, 1], [2, 1, 6, 2], [2, 1, 6, 3], [2, 1, 7, 1], [2, 1, 7, 2], [2, 1, 8, 1], [2, 2, 1, 1], [2, 2, 1, 2], [2, 2, 1, 3], [2, 2, 1, 4]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, List.forall_mem_cons.mpr ⟨X174.down, List.forall_mem_cons.mpr ⟨X175.down, List.forall_mem_cons.mpr ⟨X176.down, List.forall_mem_cons.mpr ⟨X177.down, List.forall_mem_cons.mpr ⟨X178.down, List.forall_mem_cons.mpr ⟨X179.down, List.forall_mem_cons.mpr ⟨X180.down, List.forall_mem_cons.mpr ⟨X181.down, List.forall_mem_cons.mpr ⟨X182.down, List.forall_mem_cons.mpr ⟨X183.down, List.forall_mem_cons.mpr ⟨X184.down, List.forall_mem_cons.mpr ⟨X185.down, List.forall_mem_cons.mpr ⟨X186.down, List.forall_mem_cons.mpr ⟨X187.down, List.forall_mem_cons.mpr ⟨X188.down, List.forall_mem_cons.mpr ⟨X189.down, List.forall_mem_cons.mpr ⟨X190.down, List.forall_mem_cons.mpr ⟨X191.down, List.forall_mem_cons.mpr ⟨X192.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL5 : List (List ℕ) :=
  [[2, 2, 1, 5], [2, 2, 1, 6], [2, 2, 1, 7], [2, 2, 2, 1], [2, 2, 2, 2], [2, 2, 2, 3], [2, 2, 2, 4], [2, 2, 2, 5], [2, 2, 2, 6], [2, 2, 3, 1], [2, 2, 3, 2], [2, 2, 3, 3], [2, 2, 3, 4], [2, 2, 3, 5], [2, 2, 4, 1], [2, 2, 4, 2], [2, 2, 4, 3], [2, 2, 4, 4], [2, 2, 5, 1], [2, 2, 5, 2], [2, 2, 5, 3], [2, 2, 6, 1], [2, 2, 6, 2], [2, 2, 7, 1], [2, 3, 1, 1], [2, 3, 1, 2], [2, 3, 1, 3], [2, 3, 1, 4], [2, 3, 1, 5], [2, 3, 1, 6], [2, 3, 2, 1], [2, 3, 2, 2], [2, 3, 2, 3], [2, 3, 2, 4], [2, 3, 2, 5], [2, 3, 3, 1], [2, 3, 3, 2], [2, 3, 3, 3], [2, 3, 3, 4], [2, 3, 4, 1]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X193.down, List.forall_mem_cons.mpr ⟨X194.down, List.forall_mem_cons.mpr ⟨X195.down, List.forall_mem_cons.mpr ⟨X196.down, List.forall_mem_cons.mpr ⟨X197.down, List.forall_mem_cons.mpr ⟨X198.down, List.forall_mem_cons.mpr ⟨X199.down, List.forall_mem_cons.mpr ⟨X200.down, List.forall_mem_cons.mpr ⟨X201.down, List.forall_mem_cons.mpr ⟨X202.down, List.forall_mem_cons.mpr ⟨X203.down, List.forall_mem_cons.mpr ⟨X204.down, List.forall_mem_cons.mpr ⟨X205.down, List.forall_mem_cons.mpr ⟨X206.down, List.forall_mem_cons.mpr ⟨X207.down, List.forall_mem_cons.mpr ⟨X208.down, List.forall_mem_cons.mpr ⟨X209.down, List.forall_mem_cons.mpr ⟨X210.down, List.forall_mem_cons.mpr ⟨X211.down, List.forall_mem_cons.mpr ⟨X212.down, List.forall_mem_cons.mpr ⟨X213.down, List.forall_mem_cons.mpr ⟨X214.down, List.forall_mem_cons.mpr ⟨X215.down, List.forall_mem_cons.mpr ⟨X216.down, List.forall_mem_cons.mpr ⟨X217.down, List.forall_mem_cons.mpr ⟨X218.down, List.forall_mem_cons.mpr ⟨X219.down, List.forall_mem_cons.mpr ⟨X220.down, List.forall_mem_cons.mpr ⟨X221.down, List.forall_mem_cons.mpr ⟨X222.down, List.forall_mem_cons.mpr ⟨X223.down, List.forall_mem_cons.mpr ⟨X224.down, List.forall_mem_cons.mpr ⟨X225.down, List.forall_mem_cons.mpr ⟨X226.down, List.forall_mem_cons.mpr ⟨X227.down, List.forall_mem_cons.mpr ⟨X228.down, List.forall_mem_cons.mpr ⟨X229.down, List.forall_mem_cons.mpr ⟨X230.down, List.forall_mem_cons.mpr ⟨X231.down, List.forall_mem_cons.mpr ⟨X232.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL6 : List (List ℕ) :=
  [[2, 3, 4, 2], [2, 3, 4, 3], [2, 3, 5, 1], [2, 3, 5, 2], [2, 3, 6, 1], [2, 4, 1, 1], [2, 4, 1, 2], [2, 4, 1, 3], [2, 4, 1, 4], [2, 4, 1, 5], [2, 4, 2, 1], [2, 4, 2, 2], [2, 4, 2, 3], [2, 4, 2, 4], [2, 4, 3, 1], [2, 4, 3, 2], [2, 4, 3, 3], [2, 4, 4, 1], [2, 4, 4, 2], [2, 4, 5, 1], [2, 5, 1, 1], [2, 5, 1, 2], [2, 5, 1, 3], [2, 5, 1, 4], [2, 5, 2, 1], [2, 5, 2, 2], [2, 5, 2, 3], [2, 5, 3, 1], [2, 5, 3, 2], [2, 5, 4, 1], [2, 5, 5, 1], [2, 6, 1, 1], [2, 6, 1, 2], [2, 6, 1, 3], [2, 6, 2, 1], [2, 6, 2, 2], [2, 6, 2, 3], [2, 6, 3, 1], [2, 6, 3, 2], [2, 6, 4, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X233.down, List.forall_mem_cons.mpr ⟨X234.down, List.forall_mem_cons.mpr ⟨X235.down, List.forall_mem_cons.mpr ⟨X236.down, List.forall_mem_cons.mpr ⟨X237.down, List.forall_mem_cons.mpr ⟨X238.down, List.forall_mem_cons.mpr ⟨X239.down, List.forall_mem_cons.mpr ⟨X240.down, List.forall_mem_cons.mpr ⟨X241.down, List.forall_mem_cons.mpr ⟨X242.down, List.forall_mem_cons.mpr ⟨X243.down, List.forall_mem_cons.mpr ⟨X244.down, List.forall_mem_cons.mpr ⟨X245.down, List.forall_mem_cons.mpr ⟨X246.down, List.forall_mem_cons.mpr ⟨X247.down, List.forall_mem_cons.mpr ⟨X248.down, List.forall_mem_cons.mpr ⟨X249.down, List.forall_mem_cons.mpr ⟨X250.down, List.forall_mem_cons.mpr ⟨X251.down, List.forall_mem_cons.mpr ⟨X252.down, List.forall_mem_cons.mpr ⟨X253.down, List.forall_mem_cons.mpr ⟨X254.down, List.forall_mem_cons.mpr ⟨X255.down, List.forall_mem_cons.mpr ⟨X256.down, List.forall_mem_cons.mpr ⟨X257.down, List.forall_mem_cons.mpr ⟨X258.down, List.forall_mem_cons.mpr ⟨X259.down, List.forall_mem_cons.mpr ⟨X260.down, List.forall_mem_cons.mpr ⟨X261.down, List.forall_mem_cons.mpr ⟨X262.down, List.forall_mem_cons.mpr ⟨X263.down, List.forall_mem_cons.mpr ⟨X264.down, List.forall_mem_cons.mpr ⟨X265.down, List.forall_mem_cons.mpr ⟨X266.down, List.forall_mem_cons.mpr ⟨X267.down, List.forall_mem_cons.mpr ⟨X268.down, List.forall_mem_cons.mpr ⟨X269.down, List.forall_mem_cons.mpr ⟨X270.down, List.forall_mem_cons.mpr ⟨X271.down, List.forall_mem_cons.mpr ⟨X272.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL7 : List (List ℕ) :=
  [[2, 7, 1, 1], [2, 7, 1, 2], [2, 7, 1, 3], [2, 7, 2, 1], [2, 7, 2, 2], [2, 7, 3, 1], [2, 8, 1, 1], [2, 8, 1, 2], [2, 8, 2, 1], [2, 9, 1, 1]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X273.down, List.forall_mem_cons.mpr ⟨X274.down, List.forall_mem_cons.mpr ⟨X275.down, List.forall_mem_cons.mpr ⟨X276.down, List.forall_mem_cons.mpr ⟨X277.down, List.forall_mem_cons.mpr ⟨X278.down, List.forall_mem_cons.mpr ⟨X279.down, List.forall_mem_cons.mpr ⟨X280.down, List.forall_mem_cons.mpr ⟨X281.down, List.forall_mem_cons.mpr ⟨X282.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (List.range' 1 9).flatMap (fun b2 => (List.range' 1 8).flatMap (fun b3 => (List.range' 1 8).map (fun b4 => [2, b2, b3, b4])))

private def cover2 : PLift ((allB2).filter liveP = liveL4 ++ (liveL5 ++ (liveL6 ++ (liveL7)))) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 2 b2 b3 b4 < 2 * PF 2 b2 b3 b4) (hs : PF 2 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 2 b2 b3 b4 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 10 1 1 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 10 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 1 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 9 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 1 9 ≤ PF 2 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 9 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [2, b2, b3, b4] ∈ allB2 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [2, b2, b3, b4] ∈ liveL4 ++ (liveL5 ++ (liveL6 ++ (liveL7))) := by
    rw [← cover2.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC4 [2, b2, b3, b4] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC5 [2, b2, b3, b4] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC6 [2, b2, b3, b4] h
  exact LC7 [2, b2, b3, b4] hlv

private def liveL8 : List (List ℕ) :=
  [[3, 1, 1, 1], [3, 1, 1, 2], [3, 1, 1, 3], [3, 1, 1, 4], [3, 1, 1, 5], [3, 1, 1, 6], [3, 1, 1, 7], [3, 1, 2, 1], [3, 1, 2, 2], [3, 1, 2, 3], [3, 1, 2, 4], [3, 1, 2, 5], [3, 1, 2, 6], [3, 1, 3, 1], [3, 1, 3, 2], [3, 1, 3, 3], [3, 1, 3, 4], [3, 1, 3, 5], [3, 1, 4, 1], [3, 1, 4, 2], [3, 1, 4, 3], [3, 1, 4, 4], [3, 1, 5, 1], [3, 1, 5, 2], [3, 1, 5, 3], [3, 1, 6, 1], [3, 1, 6, 2], [3, 1, 7, 1], [3, 2, 1, 1], [3, 2, 1, 2], [3, 2, 1, 3], [3, 2, 1, 4], [3, 2, 1, 5], [3, 2, 1, 6], [3, 2, 2, 1], [3, 2, 2, 2], [3, 2, 2, 3], [3, 2, 2, 4], [3, 2, 2, 5], [3, 2, 3, 1]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X283.down, List.forall_mem_cons.mpr ⟨X284.down, List.forall_mem_cons.mpr ⟨X285.down, List.forall_mem_cons.mpr ⟨X286.down, List.forall_mem_cons.mpr ⟨X287.down, List.forall_mem_cons.mpr ⟨X288.down, List.forall_mem_cons.mpr ⟨X289.down, List.forall_mem_cons.mpr ⟨X290.down, List.forall_mem_cons.mpr ⟨X291.down, List.forall_mem_cons.mpr ⟨X292.down, List.forall_mem_cons.mpr ⟨X293.down, List.forall_mem_cons.mpr ⟨X294.down, List.forall_mem_cons.mpr ⟨X295.down, List.forall_mem_cons.mpr ⟨X296.down, List.forall_mem_cons.mpr ⟨X297.down, List.forall_mem_cons.mpr ⟨X298.down, List.forall_mem_cons.mpr ⟨X299.down, List.forall_mem_cons.mpr ⟨X300.down, List.forall_mem_cons.mpr ⟨X301.down, List.forall_mem_cons.mpr ⟨X302.down, List.forall_mem_cons.mpr ⟨X303.down, List.forall_mem_cons.mpr ⟨X304.down, List.forall_mem_cons.mpr ⟨X305.down, List.forall_mem_cons.mpr ⟨X306.down, List.forall_mem_cons.mpr ⟨X307.down, List.forall_mem_cons.mpr ⟨X308.down, List.forall_mem_cons.mpr ⟨X309.down, List.forall_mem_cons.mpr ⟨X310.down, List.forall_mem_cons.mpr ⟨X311.down, List.forall_mem_cons.mpr ⟨X312.down, List.forall_mem_cons.mpr ⟨X313.down, List.forall_mem_cons.mpr ⟨X314.down, List.forall_mem_cons.mpr ⟨X315.down, List.forall_mem_cons.mpr ⟨X316.down, List.forall_mem_cons.mpr ⟨X317.down, List.forall_mem_cons.mpr ⟨X318.down, List.forall_mem_cons.mpr ⟨X319.down, List.forall_mem_cons.mpr ⟨X320.down, List.forall_mem_cons.mpr ⟨X321.down, List.forall_mem_cons.mpr ⟨X322.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL9 : List (List ℕ) :=
  [[3, 2, 3, 2], [3, 2, 3, 3], [3, 2, 3, 4], [3, 2, 4, 1], [3, 2, 4, 2], [3, 2, 4, 3], [3, 2, 5, 1], [3, 2, 5, 2], [3, 2, 6, 1], [3, 2, 6, 2], [3, 2, 7, 1], [3, 3, 1, 1], [3, 3, 1, 2], [3, 3, 1, 3], [3, 3, 1, 4], [3, 3, 1, 5], [3, 3, 2, 1], [3, 3, 2, 2], [3, 3, 2, 3], [3, 3, 2, 4], [3, 3, 3, 1], [3, 3, 3, 2], [3, 3, 3, 3], [3, 3, 3, 4], [3, 3, 4, 1], [3, 3, 4, 2], [3, 3, 4, 3], [3, 3, 5, 1], [3, 3, 5, 2], [3, 3, 6, 1], [3, 4, 1, 1], [3, 4, 1, 2], [3, 4, 1, 3], [3, 4, 1, 4], [3, 4, 1, 5], [3, 4, 2, 1], [3, 4, 2, 2], [3, 4, 2, 3], [3, 4, 2, 4], [3, 4, 3, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X323.down, List.forall_mem_cons.mpr ⟨X324.down, List.forall_mem_cons.mpr ⟨X325.down, List.forall_mem_cons.mpr ⟨X326.down, List.forall_mem_cons.mpr ⟨X327.down, List.forall_mem_cons.mpr ⟨X328.down, List.forall_mem_cons.mpr ⟨X329.down, List.forall_mem_cons.mpr ⟨X330.down, List.forall_mem_cons.mpr ⟨X331.down, List.forall_mem_cons.mpr ⟨X332.down, List.forall_mem_cons.mpr ⟨X333.down, List.forall_mem_cons.mpr ⟨X334.down, List.forall_mem_cons.mpr ⟨X335.down, List.forall_mem_cons.mpr ⟨X336.down, List.forall_mem_cons.mpr ⟨X337.down, List.forall_mem_cons.mpr ⟨X338.down, List.forall_mem_cons.mpr ⟨X339.down, List.forall_mem_cons.mpr ⟨X340.down, List.forall_mem_cons.mpr ⟨X341.down, List.forall_mem_cons.mpr ⟨X342.down, List.forall_mem_cons.mpr ⟨X343.down, List.forall_mem_cons.mpr ⟨X344.down, List.forall_mem_cons.mpr ⟨X345.down, List.forall_mem_cons.mpr ⟨X346.down, List.forall_mem_cons.mpr ⟨X347.down, List.forall_mem_cons.mpr ⟨X348.down, List.forall_mem_cons.mpr ⟨X349.down, List.forall_mem_cons.mpr ⟨X350.down, List.forall_mem_cons.mpr ⟨X351.down, List.forall_mem_cons.mpr ⟨X352.down, List.forall_mem_cons.mpr ⟨X353.down, List.forall_mem_cons.mpr ⟨X354.down, List.forall_mem_cons.mpr ⟨X355.down, List.forall_mem_cons.mpr ⟨X356.down, List.forall_mem_cons.mpr ⟨X357.down, List.forall_mem_cons.mpr ⟨X358.down, List.forall_mem_cons.mpr ⟨X359.down, List.forall_mem_cons.mpr ⟨X360.down, List.forall_mem_cons.mpr ⟨X361.down, List.forall_mem_cons.mpr ⟨X362.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL10 : List (List ℕ) :=
  [[3, 4, 3, 2], [3, 4, 3, 3], [3, 4, 4, 1], [3, 4, 4, 2], [3, 4, 5, 1], [3, 5, 1, 1], [3, 5, 1, 2], [3, 5, 1, 3], [3, 5, 1, 4], [3, 5, 2, 1], [3, 5, 2, 2], [3, 5, 2, 3], [3, 5, 3, 1], [3, 5, 3, 2], [3, 5, 4, 1], [3, 6, 1, 1], [3, 6, 1, 2], [3, 6, 1, 3], [3, 6, 2, 1], [3, 6, 2, 2], [3, 6, 3, 1], [3, 7, 1, 1], [3, 7, 1, 2], [3, 7, 2, 1], [3, 8, 1, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X363.down, List.forall_mem_cons.mpr ⟨X364.down, List.forall_mem_cons.mpr ⟨X365.down, List.forall_mem_cons.mpr ⟨X366.down, List.forall_mem_cons.mpr ⟨X367.down, List.forall_mem_cons.mpr ⟨X368.down, List.forall_mem_cons.mpr ⟨X369.down, List.forall_mem_cons.mpr ⟨X370.down, List.forall_mem_cons.mpr ⟨X371.down, List.forall_mem_cons.mpr ⟨X372.down, List.forall_mem_cons.mpr ⟨X373.down, List.forall_mem_cons.mpr ⟨X374.down, List.forall_mem_cons.mpr ⟨X375.down, List.forall_mem_cons.mpr ⟨X376.down, List.forall_mem_cons.mpr ⟨X377.down, List.forall_mem_cons.mpr ⟨X378.down, List.forall_mem_cons.mpr ⟨X379.down, List.forall_mem_cons.mpr ⟨X380.down, List.forall_mem_cons.mpr ⟨X381.down, List.forall_mem_cons.mpr ⟨X382.down, List.forall_mem_cons.mpr ⟨X383.down, List.forall_mem_cons.mpr ⟨X384.down, List.forall_mem_cons.mpr ⟨X385.down, List.forall_mem_cons.mpr ⟨X386.down, List.forall_mem_cons.mpr ⟨X387.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB3 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).flatMap (fun b3 => (List.range' 1 7).map (fun b4 => [3, b2, b3, b4])))

private def cover3 : PLift ((allB3).filter liveP = liveL8 ++ (liveL9 ++ (liveL10))) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 3 b2 b3 b4 < 2 * PF 3 b2 b3 b4) (hs : PF 3 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 3 b2 b3 b4 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 9 1 1 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 9 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 1 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 1 8 ≤ PF 3 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 8 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [3, b2, b3, b4] ∈ allB3 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [3, b2, b3, b4] ∈ liveL8 ++ (liveL9 ++ (liveL10)) := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC8 [3, b2, b3, b4] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC9 [3, b2, b3, b4] h
  exact LC10 [3, b2, b3, b4] hlv

private def liveL11 : List (List ℕ) :=
  [[4, 1, 1, 1], [4, 1, 1, 2], [4, 1, 1, 3], [4, 1, 1, 4], [4, 1, 1, 5], [4, 1, 1, 6], [4, 1, 1, 7], [4, 1, 2, 1], [4, 1, 2, 2], [4, 1, 2, 3], [4, 1, 2, 4], [4, 1, 2, 5], [4, 1, 2, 6], [4, 1, 3, 1], [4, 1, 3, 2], [4, 1, 3, 3], [4, 1, 3, 4], [4, 1, 3, 5], [4, 1, 4, 1], [4, 1, 4, 2], [4, 1, 4, 3], [4, 1, 4, 4], [4, 1, 5, 1], [4, 1, 5, 2], [4, 1, 5, 3], [4, 1, 6, 1], [4, 1, 6, 2], [4, 1, 7, 1], [4, 2, 1, 1], [4, 2, 1, 2], [4, 2, 1, 3], [4, 2, 1, 4], [4, 2, 1, 5], [4, 2, 1, 6], [4, 2, 2, 1], [4, 2, 2, 2], [4, 2, 2, 3], [4, 2, 2, 4], [4, 2, 2, 5], [4, 2, 3, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X388.down, List.forall_mem_cons.mpr ⟨X389.down, List.forall_mem_cons.mpr ⟨X390.down, List.forall_mem_cons.mpr ⟨X391.down, List.forall_mem_cons.mpr ⟨X392.down, List.forall_mem_cons.mpr ⟨X393.down, List.forall_mem_cons.mpr ⟨X394.down, List.forall_mem_cons.mpr ⟨X395.down, List.forall_mem_cons.mpr ⟨X396.down, List.forall_mem_cons.mpr ⟨X397.down, List.forall_mem_cons.mpr ⟨X398.down, List.forall_mem_cons.mpr ⟨X399.down, List.forall_mem_cons.mpr ⟨X400.down, List.forall_mem_cons.mpr ⟨X401.down, List.forall_mem_cons.mpr ⟨X402.down, List.forall_mem_cons.mpr ⟨X403.down, List.forall_mem_cons.mpr ⟨X404.down, List.forall_mem_cons.mpr ⟨X405.down, List.forall_mem_cons.mpr ⟨X406.down, List.forall_mem_cons.mpr ⟨X407.down, List.forall_mem_cons.mpr ⟨X408.down, List.forall_mem_cons.mpr ⟨X409.down, List.forall_mem_cons.mpr ⟨X410.down, List.forall_mem_cons.mpr ⟨X411.down, List.forall_mem_cons.mpr ⟨X412.down, List.forall_mem_cons.mpr ⟨X413.down, List.forall_mem_cons.mpr ⟨X414.down, List.forall_mem_cons.mpr ⟨X415.down, List.forall_mem_cons.mpr ⟨X416.down, List.forall_mem_cons.mpr ⟨X417.down, List.forall_mem_cons.mpr ⟨X418.down, List.forall_mem_cons.mpr ⟨X419.down, List.forall_mem_cons.mpr ⟨X420.down, List.forall_mem_cons.mpr ⟨X421.down, List.forall_mem_cons.mpr ⟨X422.down, List.forall_mem_cons.mpr ⟨X423.down, List.forall_mem_cons.mpr ⟨X424.down, List.forall_mem_cons.mpr ⟨X425.down, List.forall_mem_cons.mpr ⟨X426.down, List.forall_mem_cons.mpr ⟨X427.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL12 : List (List ℕ) :=
  [[4, 2, 3, 2], [4, 2, 3, 3], [4, 2, 3, 4], [4, 2, 4, 1], [4, 2, 4, 2], [4, 2, 4, 3], [4, 2, 5, 1], [4, 2, 5, 2], [4, 2, 6, 1], [4, 3, 1, 1], [4, 3, 1, 2], [4, 3, 1, 3], [4, 3, 1, 4], [4, 3, 1, 5], [4, 3, 2, 1], [4, 3, 2, 2], [4, 3, 2, 3], [4, 3, 2, 4], [4, 3, 3, 1], [4, 3, 3, 2], [4, 3, 3, 3], [4, 3, 4, 1], [4, 3, 4, 2], [4, 3, 5, 1], [4, 4, 1, 1], [4, 4, 1, 2], [4, 4, 1, 3], [4, 4, 1, 4], [4, 4, 2, 1], [4, 4, 2, 2], [4, 4, 2, 3], [4, 4, 3, 1], [4, 4, 3, 2], [4, 4, 4, 1], [4, 5, 1, 1], [4, 5, 1, 2], [4, 5, 1, 3], [4, 5, 2, 1], [4, 5, 2, 2], [4, 5, 3, 1]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X428.down, List.forall_mem_cons.mpr ⟨X429.down, List.forall_mem_cons.mpr ⟨X430.down, List.forall_mem_cons.mpr ⟨X431.down, List.forall_mem_cons.mpr ⟨X432.down, List.forall_mem_cons.mpr ⟨X433.down, List.forall_mem_cons.mpr ⟨X434.down, List.forall_mem_cons.mpr ⟨X435.down, List.forall_mem_cons.mpr ⟨X436.down, List.forall_mem_cons.mpr ⟨X437.down, List.forall_mem_cons.mpr ⟨X438.down, List.forall_mem_cons.mpr ⟨X439.down, List.forall_mem_cons.mpr ⟨X440.down, List.forall_mem_cons.mpr ⟨X441.down, List.forall_mem_cons.mpr ⟨X442.down, List.forall_mem_cons.mpr ⟨X443.down, List.forall_mem_cons.mpr ⟨X444.down, List.forall_mem_cons.mpr ⟨X445.down, List.forall_mem_cons.mpr ⟨X446.down, List.forall_mem_cons.mpr ⟨X447.down, List.forall_mem_cons.mpr ⟨X448.down, List.forall_mem_cons.mpr ⟨X449.down, List.forall_mem_cons.mpr ⟨X450.down, List.forall_mem_cons.mpr ⟨X451.down, List.forall_mem_cons.mpr ⟨X452.down, List.forall_mem_cons.mpr ⟨X453.down, List.forall_mem_cons.mpr ⟨X454.down, List.forall_mem_cons.mpr ⟨X455.down, List.forall_mem_cons.mpr ⟨X456.down, List.forall_mem_cons.mpr ⟨X457.down, List.forall_mem_cons.mpr ⟨X458.down, List.forall_mem_cons.mpr ⟨X459.down, List.forall_mem_cons.mpr ⟨X460.down, List.forall_mem_cons.mpr ⟨X461.down, List.forall_mem_cons.mpr ⟨X462.down, List.forall_mem_cons.mpr ⟨X463.down, List.forall_mem_cons.mpr ⟨X464.down, List.forall_mem_cons.mpr ⟨X465.down, List.forall_mem_cons.mpr ⟨X466.down, List.forall_mem_cons.mpr ⟨X467.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL13 : List (List ℕ) :=
  [[4, 6, 1, 1], [4, 6, 1, 2], [4, 6, 2, 1], [4, 6, 3, 1], [4, 7, 1, 1], [4, 7, 1, 2], [4, 7, 2, 1], [4, 8, 1, 1]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X468.down, List.forall_mem_cons.mpr ⟨X469.down, List.forall_mem_cons.mpr ⟨X470.down, List.forall_mem_cons.mpr ⟨X471.down, List.forall_mem_cons.mpr ⟨X472.down, List.forall_mem_cons.mpr ⟨X473.down, List.forall_mem_cons.mpr ⟨X474.down, List.forall_mem_cons.mpr ⟨X475.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (List.range' 1 8).flatMap (fun b2 => (List.range' 1 7).flatMap (fun b3 => (List.range' 1 7).map (fun b4 => [4, b2, b3, b4])))

private def cover4 : PLift ((allB4).filter liveP = liveL11 ++ (liveL12 ++ (liveL13))) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 4 b2 b3 b4 < 2 * PF 4 b2 b3 b4) (hs : PF 4 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 4 b2 b3 b4 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 4 9 1 1 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 9 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 8 1 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 8 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 1 1 8 ≤ PF 4 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 8 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [4, b2, b3, b4] ∈ allB4 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [4, b2, b3, b4] ∈ liveL11 ++ (liveL12 ++ (liveL13)) := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC11 [4, b2, b3, b4] h
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC12 [4, b2, b3, b4] h
  exact LC13 [4, b2, b3, b4] hlv

private def liveL14 : List (List ℕ) :=
  [[5, 1, 1, 1], [5, 1, 1, 2], [5, 1, 1, 3], [5, 1, 1, 4], [5, 1, 1, 5], [5, 1, 1, 6], [5, 1, 2, 1], [5, 1, 2, 2], [5, 1, 2, 3], [5, 1, 2, 4], [5, 1, 2, 5], [5, 1, 3, 1], [5, 1, 3, 2], [5, 1, 3, 3], [5, 1, 3, 4], [5, 1, 4, 1], [5, 1, 4, 2], [5, 1, 4, 3], [5, 1, 5, 1], [5, 1, 5, 2], [5, 1, 6, 1], [5, 2, 1, 1], [5, 2, 1, 2], [5, 2, 1, 3], [5, 2, 1, 4], [5, 2, 1, 5], [5, 2, 2, 1], [5, 2, 2, 2], [5, 2, 2, 3], [5, 2, 2, 4], [5, 2, 3, 1], [5, 2, 3, 2], [5, 2, 3, 3], [5, 2, 4, 1], [5, 2, 4, 2], [5, 2, 5, 1], [5, 3, 1, 1], [5, 3, 1, 2], [5, 3, 1, 3], [5, 3, 1, 4]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X476.down, List.forall_mem_cons.mpr ⟨X477.down, List.forall_mem_cons.mpr ⟨X478.down, List.forall_mem_cons.mpr ⟨X479.down, List.forall_mem_cons.mpr ⟨X480.down, List.forall_mem_cons.mpr ⟨X481.down, List.forall_mem_cons.mpr ⟨X482.down, List.forall_mem_cons.mpr ⟨X483.down, List.forall_mem_cons.mpr ⟨X484.down, List.forall_mem_cons.mpr ⟨X485.down, List.forall_mem_cons.mpr ⟨X486.down, List.forall_mem_cons.mpr ⟨X487.down, List.forall_mem_cons.mpr ⟨X488.down, List.forall_mem_cons.mpr ⟨X489.down, List.forall_mem_cons.mpr ⟨X490.down, List.forall_mem_cons.mpr ⟨X491.down, List.forall_mem_cons.mpr ⟨X492.down, List.forall_mem_cons.mpr ⟨X493.down, List.forall_mem_cons.mpr ⟨X494.down, List.forall_mem_cons.mpr ⟨X495.down, List.forall_mem_cons.mpr ⟨X496.down, List.forall_mem_cons.mpr ⟨X497.down, List.forall_mem_cons.mpr ⟨X498.down, List.forall_mem_cons.mpr ⟨X499.down, List.forall_mem_cons.mpr ⟨X500.down, List.forall_mem_cons.mpr ⟨X501.down, List.forall_mem_cons.mpr ⟨X502.down, List.forall_mem_cons.mpr ⟨X503.down, List.forall_mem_cons.mpr ⟨X504.down, List.forall_mem_cons.mpr ⟨X505.down, List.forall_mem_cons.mpr ⟨X506.down, List.forall_mem_cons.mpr ⟨X507.down, List.forall_mem_cons.mpr ⟨X508.down, List.forall_mem_cons.mpr ⟨X509.down, List.forall_mem_cons.mpr ⟨X510.down, List.forall_mem_cons.mpr ⟨X511.down, List.forall_mem_cons.mpr ⟨X512.down, List.forall_mem_cons.mpr ⟨X513.down, List.forall_mem_cons.mpr ⟨X514.down, List.forall_mem_cons.mpr ⟨X515.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL15 : List (List ℕ) :=
  [[5, 3, 2, 1], [5, 3, 2, 2], [5, 3, 2, 3], [5, 3, 3, 1], [5, 3, 3, 2], [5, 3, 4, 1], [5, 3, 4, 2], [5, 3, 5, 1], [5, 4, 1, 1], [5, 4, 1, 2], [5, 4, 1, 3], [5, 4, 1, 4], [5, 4, 2, 1], [5, 4, 2, 2], [5, 4, 2, 3], [5, 4, 3, 1], [5, 4, 3, 2], [5, 4, 4, 1], [5, 5, 1, 1], [5, 5, 1, 2], [5, 5, 1, 3], [5, 5, 2, 1], [5, 5, 2, 2], [5, 5, 3, 1], [5, 6, 1, 1], [5, 6, 1, 2], [5, 6, 2, 1], [5, 7, 1, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X516.down, List.forall_mem_cons.mpr ⟨X517.down, List.forall_mem_cons.mpr ⟨X518.down, List.forall_mem_cons.mpr ⟨X519.down, List.forall_mem_cons.mpr ⟨X520.down, List.forall_mem_cons.mpr ⟨X521.down, List.forall_mem_cons.mpr ⟨X522.down, List.forall_mem_cons.mpr ⟨X523.down, List.forall_mem_cons.mpr ⟨X524.down, List.forall_mem_cons.mpr ⟨X525.down, List.forall_mem_cons.mpr ⟨X526.down, List.forall_mem_cons.mpr ⟨X527.down, List.forall_mem_cons.mpr ⟨X528.down, List.forall_mem_cons.mpr ⟨X529.down, List.forall_mem_cons.mpr ⟨X530.down, List.forall_mem_cons.mpr ⟨X531.down, List.forall_mem_cons.mpr ⟨X532.down, List.forall_mem_cons.mpr ⟨X533.down, List.forall_mem_cons.mpr ⟨X534.down, List.forall_mem_cons.mpr ⟨X535.down, List.forall_mem_cons.mpr ⟨X536.down, List.forall_mem_cons.mpr ⟨X537.down, List.forall_mem_cons.mpr ⟨X538.down, List.forall_mem_cons.mpr ⟨X539.down, List.forall_mem_cons.mpr ⟨X540.down, List.forall_mem_cons.mpr ⟨X541.down, List.forall_mem_cons.mpr ⟨X542.down, List.forall_mem_cons.mpr ⟨X543.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).flatMap (fun b3 => (List.range' 1 6).map (fun b4 => [5, b2, b3, b4])))

private def cover5 : PLift ((allB5).filter liveP = liveL14 ++ (liveL15)) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 5 b2 b3 b4 < 2 * PF 5 b2 b3 b4) (hs : PF 5 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 5 b2 b3 b4 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 1 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 8 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 1 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 1 7 ≤ PF 5 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 7 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [5, b2, b3, b4] ∈ allB5 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [5, b2, b3, b4] ∈ liveL14 ++ (liveL15) := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC14 [5, b2, b3, b4] h
  exact LC15 [5, b2, b3, b4] hlv

private def liveL16 : List (List ℕ) :=
  [[6, 1, 1, 1], [6, 1, 1, 2], [6, 1, 1, 3], [6, 1, 1, 4], [6, 1, 1, 5], [6, 1, 2, 1], [6, 1, 2, 2], [6, 1, 2, 3], [6, 1, 2, 4], [6, 1, 2, 5], [6, 1, 3, 1], [6, 1, 3, 2], [6, 1, 3, 3], [6, 1, 3, 4], [6, 1, 4, 1], [6, 1, 4, 2], [6, 1, 4, 3], [6, 1, 5, 1], [6, 1, 5, 2], [6, 1, 6, 1], [6, 2, 1, 1], [6, 2, 1, 2], [6, 2, 1, 3], [6, 2, 1, 4], [6, 2, 1, 5], [6, 2, 2, 1], [6, 2, 2, 2], [6, 2, 2, 3], [6, 2, 2, 4], [6, 2, 3, 1], [6, 2, 3, 2], [6, 2, 3, 3], [6, 2, 4, 1], [6, 2, 4, 2], [6, 2, 5, 1], [6, 3, 1, 1], [6, 3, 1, 2], [6, 3, 1, 3], [6, 3, 1, 4], [6, 3, 2, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X544.down, List.forall_mem_cons.mpr ⟨X545.down, List.forall_mem_cons.mpr ⟨X546.down, List.forall_mem_cons.mpr ⟨X547.down, List.forall_mem_cons.mpr ⟨X548.down, List.forall_mem_cons.mpr ⟨X549.down, List.forall_mem_cons.mpr ⟨X550.down, List.forall_mem_cons.mpr ⟨X551.down, List.forall_mem_cons.mpr ⟨X552.down, List.forall_mem_cons.mpr ⟨X553.down, List.forall_mem_cons.mpr ⟨X554.down, List.forall_mem_cons.mpr ⟨X555.down, List.forall_mem_cons.mpr ⟨X556.down, List.forall_mem_cons.mpr ⟨X557.down, List.forall_mem_cons.mpr ⟨X558.down, List.forall_mem_cons.mpr ⟨X559.down, List.forall_mem_cons.mpr ⟨X560.down, List.forall_mem_cons.mpr ⟨X561.down, List.forall_mem_cons.mpr ⟨X562.down, List.forall_mem_cons.mpr ⟨X563.down, List.forall_mem_cons.mpr ⟨X564.down, List.forall_mem_cons.mpr ⟨X565.down, List.forall_mem_cons.mpr ⟨X566.down, List.forall_mem_cons.mpr ⟨X567.down, List.forall_mem_cons.mpr ⟨X568.down, List.forall_mem_cons.mpr ⟨X569.down, List.forall_mem_cons.mpr ⟨X570.down, List.forall_mem_cons.mpr ⟨X571.down, List.forall_mem_cons.mpr ⟨X572.down, List.forall_mem_cons.mpr ⟨X573.down, List.forall_mem_cons.mpr ⟨X574.down, List.forall_mem_cons.mpr ⟨X575.down, List.forall_mem_cons.mpr ⟨X576.down, List.forall_mem_cons.mpr ⟨X577.down, List.forall_mem_cons.mpr ⟨X578.down, List.forall_mem_cons.mpr ⟨X579.down, List.forall_mem_cons.mpr ⟨X580.down, List.forall_mem_cons.mpr ⟨X581.down, List.forall_mem_cons.mpr ⟨X582.down, List.forall_mem_cons.mpr ⟨X583.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL17 : List (List ℕ) :=
  [[6, 3, 2, 2], [6, 3, 2, 3], [6, 3, 3, 1], [6, 3, 3, 2], [6, 3, 4, 1], [6, 4, 1, 1], [6, 4, 1, 2], [6, 4, 1, 3], [6, 4, 2, 1], [6, 4, 2, 2], [6, 4, 3, 1], [6, 5, 1, 1], [6, 5, 1, 2], [6, 5, 2, 1], [6, 6, 1, 1], [6, 7, 1, 1]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X584.down, List.forall_mem_cons.mpr ⟨X585.down, List.forall_mem_cons.mpr ⟨X586.down, List.forall_mem_cons.mpr ⟨X587.down, List.forall_mem_cons.mpr ⟨X588.down, List.forall_mem_cons.mpr ⟨X589.down, List.forall_mem_cons.mpr ⟨X590.down, List.forall_mem_cons.mpr ⟨X591.down, List.forall_mem_cons.mpr ⟨X592.down, List.forall_mem_cons.mpr ⟨X593.down, List.forall_mem_cons.mpr ⟨X594.down, List.forall_mem_cons.mpr ⟨X595.down, List.forall_mem_cons.mpr ⟨X596.down, List.forall_mem_cons.mpr ⟨X597.down, List.forall_mem_cons.mpr ⟨X598.down, List.forall_mem_cons.mpr ⟨X599.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (List.range' 1 7).flatMap (fun b2 => (List.range' 1 6).flatMap (fun b3 => (List.range' 1 5).map (fun b4 => [6, b2, b3, b4])))

private def cover6 : PLift ((allB6).filter liveP = liveL16 ++ (liveL17)) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 6 b2 b3 b4 < 2 * PF 6 b2 b3 b4) (hs : PF 6 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 6 b2 b3 b4 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 6 8 1 1 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 8 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 1 7 1 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 7 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 1 6 ≤ PF 6 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 6 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [6, b2, b3, b4] ∈ allB6 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [6, b2, b3, b4] ∈ liveL16 ++ (liveL17) := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC16 [6, b2, b3, b4] h
  exact LC17 [6, b2, b3, b4] hlv

private def liveL18 : List (List ℕ) :=
  [[7, 1, 1, 1], [7, 1, 1, 2], [7, 1, 1, 3], [7, 1, 1, 4], [7, 1, 1, 5], [7, 1, 2, 1], [7, 1, 2, 2], [7, 1, 2, 3], [7, 1, 2, 4], [7, 1, 3, 1], [7, 1, 3, 2], [7, 1, 3, 3], [7, 1, 4, 1], [7, 1, 4, 2], [7, 1, 5, 1], [7, 2, 1, 1], [7, 2, 1, 2], [7, 2, 1, 3], [7, 2, 1, 4], [7, 2, 2, 1], [7, 2, 2, 2], [7, 2, 2, 3], [7, 2, 3, 1], [7, 2, 3, 2], [7, 2, 4, 1], [7, 3, 1, 1], [7, 3, 1, 2], [7, 3, 1, 3], [7, 3, 2, 1], [7, 3, 2, 2], [7, 3, 3, 1], [7, 3, 4, 1], [7, 4, 1, 1], [7, 4, 1, 2], [7, 4, 1, 3], [7, 4, 2, 1], [7, 4, 2, 2], [7, 4, 3, 1], [7, 5, 1, 1], [7, 5, 1, 2]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X600.down, List.forall_mem_cons.mpr ⟨X601.down, List.forall_mem_cons.mpr ⟨X602.down, List.forall_mem_cons.mpr ⟨X603.down, List.forall_mem_cons.mpr ⟨X604.down, List.forall_mem_cons.mpr ⟨X605.down, List.forall_mem_cons.mpr ⟨X606.down, List.forall_mem_cons.mpr ⟨X607.down, List.forall_mem_cons.mpr ⟨X608.down, List.forall_mem_cons.mpr ⟨X609.down, List.forall_mem_cons.mpr ⟨X610.down, List.forall_mem_cons.mpr ⟨X611.down, List.forall_mem_cons.mpr ⟨X612.down, List.forall_mem_cons.mpr ⟨X613.down, List.forall_mem_cons.mpr ⟨X614.down, List.forall_mem_cons.mpr ⟨X615.down, List.forall_mem_cons.mpr ⟨X616.down, List.forall_mem_cons.mpr ⟨X617.down, List.forall_mem_cons.mpr ⟨X618.down, List.forall_mem_cons.mpr ⟨X619.down, List.forall_mem_cons.mpr ⟨X620.down, List.forall_mem_cons.mpr ⟨X621.down, List.forall_mem_cons.mpr ⟨X622.down, List.forall_mem_cons.mpr ⟨X623.down, List.forall_mem_cons.mpr ⟨X624.down, List.forall_mem_cons.mpr ⟨X625.down, List.forall_mem_cons.mpr ⟨X626.down, List.forall_mem_cons.mpr ⟨X627.down, List.forall_mem_cons.mpr ⟨X628.down, List.forall_mem_cons.mpr ⟨X629.down, List.forall_mem_cons.mpr ⟨X630.down, List.forall_mem_cons.mpr ⟨X631.down, List.forall_mem_cons.mpr ⟨X632.down, List.forall_mem_cons.mpr ⟨X633.down, List.forall_mem_cons.mpr ⟨X634.down, List.forall_mem_cons.mpr ⟨X635.down, List.forall_mem_cons.mpr ⟨X636.down, List.forall_mem_cons.mpr ⟨X637.down, List.forall_mem_cons.mpr ⟨X638.down, List.forall_mem_cons.mpr ⟨X639.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL19 : List (List ℕ) :=
  [[7, 5, 2, 1], [7, 6, 1, 1]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X640.down, List.forall_mem_cons.mpr ⟨X641.down, fun _ h => nomatch h⟩⟩

private def allB7 : List (List ℕ) :=
  (List.range' 1 6).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 5).map (fun b4 => [7, b2, b3, b4])))

private def cover7 : PLift ((allB7).filter liveP = liveL18 ++ (liveL19)) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 7 b2 b3 b4 < 2 * PF 7 b2 b3 b4) (hs : PF 7 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 7 b2 b3 b4 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 7 7 1 1 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 7 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 6 1 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 6 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 1 1 6 ≤ PF 7 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 6 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [7, b2, b3, b4] ∈ allB7 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [7, b2, b3, b4] ∈ liveL18 ++ (liveL19) := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  rcases List.mem_append.mp hlv with h | hlv
  · exact LC18 [7, b2, b3, b4] h
  exact LC19 [7, b2, b3, b4] hlv

private def liveL20 : List (List ℕ) :=
  [[8, 1, 1, 1], [8, 1, 1, 2], [8, 1, 1, 3], [8, 1, 1, 4], [8, 1, 2, 1], [8, 1, 2, 2], [8, 1, 2, 3], [8, 1, 2, 4], [8, 1, 3, 1], [8, 1, 3, 2], [8, 1, 3, 3], [8, 1, 4, 1], [8, 1, 4, 2], [8, 1, 5, 1], [8, 2, 1, 1], [8, 2, 1, 2], [8, 2, 1, 3], [8, 2, 1, 4], [8, 2, 2, 1], [8, 2, 2, 2], [8, 2, 2, 3], [8, 2, 3, 1], [8, 2, 3, 2], [8, 2, 4, 1], [8, 3, 1, 1], [8, 3, 1, 2], [8, 3, 1, 3], [8, 3, 2, 1], [8, 3, 2, 2], [8, 3, 3, 1], [8, 4, 1, 1], [8, 4, 1, 2], [8, 4, 2, 1], [8, 5, 1, 1]]

private lemma LC20 : ∀ l ∈ liveL20, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X642.down, List.forall_mem_cons.mpr ⟨X643.down, List.forall_mem_cons.mpr ⟨X644.down, List.forall_mem_cons.mpr ⟨X645.down, List.forall_mem_cons.mpr ⟨X646.down, List.forall_mem_cons.mpr ⟨X647.down, List.forall_mem_cons.mpr ⟨X648.down, List.forall_mem_cons.mpr ⟨X649.down, List.forall_mem_cons.mpr ⟨X650.down, List.forall_mem_cons.mpr ⟨X651.down, List.forall_mem_cons.mpr ⟨X652.down, List.forall_mem_cons.mpr ⟨X653.down, List.forall_mem_cons.mpr ⟨X654.down, List.forall_mem_cons.mpr ⟨X655.down, List.forall_mem_cons.mpr ⟨X656.down, List.forall_mem_cons.mpr ⟨X657.down, List.forall_mem_cons.mpr ⟨X658.down, List.forall_mem_cons.mpr ⟨X659.down, List.forall_mem_cons.mpr ⟨X660.down, List.forall_mem_cons.mpr ⟨X661.down, List.forall_mem_cons.mpr ⟨X662.down, List.forall_mem_cons.mpr ⟨X663.down, List.forall_mem_cons.mpr ⟨X664.down, List.forall_mem_cons.mpr ⟨X665.down, List.forall_mem_cons.mpr ⟨X666.down, List.forall_mem_cons.mpr ⟨X667.down, List.forall_mem_cons.mpr ⟨X668.down, List.forall_mem_cons.mpr ⟨X669.down, List.forall_mem_cons.mpr ⟨X670.down, List.forall_mem_cons.mpr ⟨X671.down, List.forall_mem_cons.mpr ⟨X672.down, List.forall_mem_cons.mpr ⟨X673.down, List.forall_mem_cons.mpr ⟨X674.down, List.forall_mem_cons.mpr ⟨X675.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 5).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [8, b2, b3, b4])))

private def cover8 : PLift ((allB8).filter liveP = liveL20) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 8 b2 b3 b4 < 2 * PF 8 b2 b3 b4) (hs : PF 8 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 8 b2 b3 b4 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 6 1 1 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 6 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 8 1 6 1 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 6 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 1 5 ≤ PF 8 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 5 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [8, b2, b3, b4] ∈ allB8 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [8, b2, b3, b4] ∈ liveL20 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC20 [8, b2, b3, b4] hlv

private def liveL21 : List (List ℕ) :=
  [[9, 1, 1, 1], [9, 1, 1, 2], [9, 1, 1, 3], [9, 1, 1, 4], [9, 1, 2, 1], [9, 1, 2, 2], [9, 1, 2, 3], [9, 1, 3, 1], [9, 1, 3, 2], [9, 1, 4, 1], [9, 2, 1, 1], [9, 2, 1, 2], [9, 2, 1, 3], [9, 2, 2, 1], [9, 2, 2, 2], [9, 2, 3, 1], [9, 3, 1, 1], [9, 3, 1, 2], [9, 3, 2, 1], [9, 4, 1, 1], [9, 4, 2, 1], [9, 5, 1, 1]]

private lemma LC21 : ∀ l ∈ liveL21, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X676.down, List.forall_mem_cons.mpr ⟨X677.down, List.forall_mem_cons.mpr ⟨X678.down, List.forall_mem_cons.mpr ⟨X679.down, List.forall_mem_cons.mpr ⟨X680.down, List.forall_mem_cons.mpr ⟨X681.down, List.forall_mem_cons.mpr ⟨X682.down, List.forall_mem_cons.mpr ⟨X683.down, List.forall_mem_cons.mpr ⟨X684.down, List.forall_mem_cons.mpr ⟨X685.down, List.forall_mem_cons.mpr ⟨X686.down, List.forall_mem_cons.mpr ⟨X687.down, List.forall_mem_cons.mpr ⟨X688.down, List.forall_mem_cons.mpr ⟨X689.down, List.forall_mem_cons.mpr ⟨X690.down, List.forall_mem_cons.mpr ⟨X691.down, List.forall_mem_cons.mpr ⟨X692.down, List.forall_mem_cons.mpr ⟨X693.down, List.forall_mem_cons.mpr ⟨X694.down, List.forall_mem_cons.mpr ⟨X695.down, List.forall_mem_cons.mpr ⟨X696.down, List.forall_mem_cons.mpr ⟨X697.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (List.range' 1 5).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [9, b2, b3, b4])))

private def cover9 : PLift ((allB9).filter liveP = liveL21) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 9 b2 b3 b4 < 2 * PF 9 b2 b3 b4) (hs : PF 9 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 9 b2 b3 b4 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 9 6 1 1 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 6 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 5 1 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 5 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 1 1 5 ≤ PF 9 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 5 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [9, b2, b3, b4] ∈ allB9 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [9, b2, b3, b4] ∈ liveL21 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC21 [9, b2, b3, b4] hlv

private def liveL22 : List (List ℕ) :=
  [[10, 1, 1, 1], [10, 1, 1, 2], [10, 1, 1, 3], [10, 1, 2, 1], [10, 1, 2, 2], [10, 1, 3, 1], [10, 1, 3, 2], [10, 1, 4, 1], [10, 2, 1, 1], [10, 2, 1, 2], [10, 2, 1, 3], [10, 2, 2, 1], [10, 2, 2, 2], [10, 2, 3, 1], [10, 3, 1, 1], [10, 3, 1, 2], [10, 3, 2, 1], [10, 4, 1, 1]]

private lemma LC22 : ∀ l ∈ liveL22, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X698.down, List.forall_mem_cons.mpr ⟨X699.down, List.forall_mem_cons.mpr ⟨X700.down, List.forall_mem_cons.mpr ⟨X701.down, List.forall_mem_cons.mpr ⟨X702.down, List.forall_mem_cons.mpr ⟨X703.down, List.forall_mem_cons.mpr ⟨X704.down, List.forall_mem_cons.mpr ⟨X705.down, List.forall_mem_cons.mpr ⟨X706.down, List.forall_mem_cons.mpr ⟨X707.down, List.forall_mem_cons.mpr ⟨X708.down, List.forall_mem_cons.mpr ⟨X709.down, List.forall_mem_cons.mpr ⟨X710.down, List.forall_mem_cons.mpr ⟨X711.down, List.forall_mem_cons.mpr ⟨X712.down, List.forall_mem_cons.mpr ⟨X713.down, List.forall_mem_cons.mpr ⟨X714.down, List.forall_mem_cons.mpr ⟨X715.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [10, b2, b3, b4])))

private def cover10 : PLift ((allB10).filter liveP = liveL22) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 10 b2 b3 b4 < 2 * PF 10 b2 b3 b4) (hs : PF 10 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 10 b2 b3 b4 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 10 5 1 1 ≤ PF 10 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 5 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 10 1 5 1 ≤ PF 10 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 5 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 1 1 4 ≤ PF 10 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 4 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [10, b2, b3, b4] ∈ allB10 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [10, b2, b3, b4] ∈ liveL22 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC22 [10, b2, b3, b4] hlv

private def liveL23 : List (List ℕ) :=
  [[11, 1, 1, 1], [11, 1, 1, 2], [11, 1, 1, 3], [11, 1, 2, 1], [11, 1, 2, 2], [11, 1, 3, 1], [11, 2, 1, 1], [11, 2, 1, 2], [11, 2, 2, 1], [11, 3, 1, 1]]

private lemma LC23 : ∀ l ∈ liveL23, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X716.down, List.forall_mem_cons.mpr ⟨X717.down, List.forall_mem_cons.mpr ⟨X718.down, List.forall_mem_cons.mpr ⟨X719.down, List.forall_mem_cons.mpr ⟨X720.down, List.forall_mem_cons.mpr ⟨X721.down, List.forall_mem_cons.mpr ⟨X722.down, List.forall_mem_cons.mpr ⟨X723.down, List.forall_mem_cons.mpr ⟨X724.down, List.forall_mem_cons.mpr ⟨X725.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [11, b2, b3, b4])))

private def cover11 : PLift ((allB11).filter liveP = liveL23) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 11 b2 b3 b4 < 2 * PF 11 b2 b3 b4) (hs : PF 11 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 11 b2 b3 b4 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 4 1 1 ≤ PF 11 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 4 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 4 1 ≤ PF 11 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 4 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 1 1 4 ≤ PF 11 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 4 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [11, b2, b3, b4] ∈ allB11 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [11, b2, b3, b4] ∈ liveL23 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC23 [11, b2, b3, b4] hlv

private def liveL24 : List (List ℕ) :=
  [[12, 1, 1, 1], [12, 1, 1, 2], [12, 1, 2, 1], [12, 1, 3, 1], [12, 2, 1, 1], [12, 2, 1, 2], [12, 2, 2, 1], [12, 3, 1, 1]]

private lemma LC24 : ∀ l ∈ liveL24, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X726.down, List.forall_mem_cons.mpr ⟨X727.down, List.forall_mem_cons.mpr ⟨X728.down, List.forall_mem_cons.mpr ⟨X729.down, List.forall_mem_cons.mpr ⟨X730.down, List.forall_mem_cons.mpr ⟨X731.down, List.forall_mem_cons.mpr ⟨X732.down, List.forall_mem_cons.mpr ⟨X733.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩

private def allB12 : List (List ℕ) :=
  (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [12, b2, b3, b4])))

private def cover12 : PLift ((allB12).filter liveP = liveL24) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 12 b2 b3 b4 < 2 * PF 12 b2 b3 b4) (hs : PF 12 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 12 b2 b3 b4 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 4 1 1 ≤ PF 12 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 4 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 12 1 4 1 ≤ PF 12 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 4 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 1 1 3 ≤ PF 12 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 3 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [12, b2, b3, b4] ∈ allB12 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [12, b2, b3, b4] ∈ liveL24 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC24 [12, b2, b3, b4] hlv

private def liveL25 : List (List ℕ) :=
  [[13, 1, 1, 1], [13, 1, 1, 2], [13, 1, 2, 1], [13, 2, 1, 1]]

private lemma LC25 : ∀ l ∈ liveL25, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X734.down, List.forall_mem_cons.mpr ⟨X735.down, List.forall_mem_cons.mpr ⟨X736.down, List.forall_mem_cons.mpr ⟨X737.down, fun _ h => nomatch h⟩⟩⟩⟩

private def allB13 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [13, b2, b3, b4])))

private def cover13 : PLift ((allB13).filter liveP = liveL25) := ⟨by decide +kernel⟩

private lemma boxv13 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 13 b2 b3 b4 < 2 * PF 13 b2 b3 b4) (hs : PF 13 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 13 b2 b3 b4 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 3 1 1 ≤ PF 13 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 3 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 3 1 ≤ PF 13 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 3 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 1 1 3 ≤ PF 13 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 3 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [13, b2, b3, b4] ∈ allB13 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [13, b2, b3, b4] ∈ liveL25 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC25 [13, b2, b3, b4] hlv

private def liveL26 : List (List ℕ) :=
  [[14, 1, 1, 1], [14, 2, 1, 1]]

private lemma LC26 : ∀ l ∈ liveL26, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X738.down, List.forall_mem_cons.mpr ⟨X739.down, fun _ h => nomatch h⟩⟩

private def allB14 : List (List ℕ) :=
  (List.range' 1 2).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [14, b2, b3, b4])))

private def cover14 : PLift ((allB14).filter liveP = liveL26) := ⟨by decide +kernel⟩

private lemma boxv14 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 14 b2 b3 b4 < 2 * PF 14 b2 b3 b4) (hs : PF 14 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 14 b2 b3 b4 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 14 3 1 1 ≤ PF 14 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 3 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 1 2 1 ≤ PF 14 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 2 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 14 1 1 2 ≤ PF 14 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 1 1 2 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [14, b2, b3, b4] ∈ allB14 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [14, b2, b3, b4] ∈ liveL26 := by
    rw [← cover14.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC26 [14, b2, b3, b4] hlv

private def liveL27 : List (List ℕ) :=
  [[15, 1, 1, 1]]

private lemma LC27 : ∀ l ∈ liveL27, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X740.down, fun _ h => nomatch h⟩

private def allB15 : List (List ℕ) :=
  (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [15, b2, b3, b4])))

private def cover15 : PLift ((allB15).filter liveP = liveL27) := ⟨by decide +kernel⟩

private lemma boxv15 {b2 b3 b4 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 15 b2 b3 b4 < 2 * PF 15 b2 b3 b4) (hs : PF 15 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK 15 b2 b3 b4 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 2 1 1 ≤ PF 15 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 2 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 1 2 1 ≤ PF 15 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 2 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 15 1 1 2 ≤ PF 15 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 15 1 1 2 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  have hm : [15, b2, b3, b4] ∈ allB15 := List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩
  have hlv : [15, b2, b3, b4] ∈ liveL27 := by
    rw [← cover15.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC27 [15, b2, b3, b4] hlv

private lemma box_all {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hs : PF b1 b2 b3 b4 * 606825 < 10 ^ 21) : boxOK b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 15 := by
    by_contra hc
    have k1 : PF 16 1 1 1 ≤ PF b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 16 1 1 1 * 606825 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 606825 k1
    omega
  rcases Nat.lt_or_ge (SF b1 b2 b3 b4) (2 * PF b1 b2 b3 b4) with hna | hab
  · interval_cases b1
    · exact boxv1 hb2 hb3 hb4 hna hs
    · exact boxv2 hb2 hb3 hb4 hna hs
    · exact boxv3 hb2 hb3 hb4 hna hs
    · exact boxv4 hb2 hb3 hb4 hna hs
    · exact boxv5 hb2 hb3 hb4 hna hs
    · exact boxv6 hb2 hb3 hb4 hna hs
    · exact boxv7 hb2 hb3 hb4 hna hs
    · exact boxv8 hb2 hb3 hb4 hna hs
    · exact boxv9 hb2 hb3 hb4 hna hs
    · exact boxv10 hb2 hb3 hb4 hna hs
    · exact boxv11 hb2 hb3 hb4 hna hs
    · exact boxv12 hb2 hb3 hb4 hna hs
    · exact boxv13 hb2 hb3 hb4 hna hs
    · exact boxv14 hb2 hb3 hb4 hna hs
    · exact boxv15 hb2 hb3 hb4 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b1 b2 b3 b4 q e : ℕ} (h : qsOK b1 b2 b3 b4 = true) (hq : q.Prime) (hlo : 25 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) (hP : 85215 ≤ PF b1 b2 b3 b4) : caseOK b1 b2 b3 b4 q e = true := by
  have k0 : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hqhi : q ≤ 10405 := by
    by_contra hc
    have k1 : 10406 * RQ 10406 ≤ q * RQ q := Nat.mul_le_mul (by omega) (RQ_mono (by omega))
    have k3 : 85215 * (q * RQ q) ≤ PF b1 b2 b3 b4 * q ^ e * RQ q := by
      calc 85215 * (q * RQ q) = 85215 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 b4 * q ^ e * RQ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP k0)
    have k4 : 10 ^ 21 ≤ 85215 * (10406 * RQ 10406) := by norm_num [RQ]
    have k5 := Nat.mul_le_mul_left 85215 k1
    omega
  have heq : e ≤ 8 := by
    by_contra hc
    have k1 : 25 ^ 9 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 85215 * 25 ^ 9 * RQ 25 ≤ PF b1 b2 b3 b4 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 85215 * 25 ^ 9 * RQ 25 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 25 5191 2 := List.mem_range'.mpr ⟨(q - 25) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 b4 q e : ℕ} (h : caseOK b1 b2 b3 b4 q e = true) (hs : PF b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 b4 q = false) :
    ((78 ≤ Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 * q ^ e))) = true) ∨
    gBB 2 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 * q ^ e)) (SF b1 b2 b3 b4 * sigmaPE q e) (PF b1 b2 b3 b4 * q ^ e) = true) ∨ SF b1 b2 b3 b4 * tN q 3 ≤ 2 * PF b1 b2 b3 b4 * tD q 3 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 b4 : ℕ} (h : boxOK b1 b2 b3 b4 = true) (hs : PF b1 b2 b3 b4 * 606825 < 10 ^ 21) :
    2 * PF b1 b2 b3 b4 ≤ SF b1 b2 b3 b4 ∨ qsOK b1 b2 b3 b4 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 b4 q1 q2 q3 q4 f1 f2 f3 f4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime)
    (l1 : 25 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 b4 q1 = false)
    (hlt : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 < 10 ^ 21) (hw : (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 27 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 29 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 31 ≤ q4 := by omega
  have hP := P0_le hb1 hb2 hb3 hb4
  have hPd := P0_dvd hb1 hb2 hb3 hb4
  have hPpos : 0 < PF b1 b2 b3 b4 := by omega
  have s0 : PF b1 b2 b3 b4 * 606825 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * 606825 = PF b1 b2 b3 b4 * (25 * 27 * 29 * 31) := by norm_num
      _ ≤ PF b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 25 ≤ q1 ^ f1 by omega)) (show 27 ≤ q2 ^ f2 by omega)) (show 29 ≤ q3 ^ f3 by omega)) (show 31 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 b4 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 b4 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6)) := by rfl
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 b4 * q1 ^ 4 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ 4 = PF b1 b2 b3 b4 * (q1 * q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega)) (show q1 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 3 = PF b1 b2 b3 b4 * q1 ^ f1 * (q2 * q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 2 = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 * q3) := by ring
      _ ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega))
      _ = PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 85215 * 25 ≤ PF b1 b2 b3 b4 * q1 ^ f1 := Nat.mul_le_mul hP (show 25 ≤ q1 ^ f1 by omega)
  have M2 : 85215 * 25 * 27 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 27 ≤ q2 ^ f2 by omega)
  have M3 : 85215 * 25 * 27 * 29 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 29 ≤ q3 ^ f3 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 b4 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 b4 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have hApos : 0 < PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (hPpos) (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)
  have hlt2 : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * 2 ≤ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b1 b2 b3 b4 ∣ PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 hb4 s0) s0 with hab0 | hqs
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3 b4) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS4 hb1 hb2 hb3 hb4
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1).divisors, d = SF b1 b2 b3 b4 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with (⟨hgm, hho⟩ | hbb) | hcut
  · have g1 : Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 b4 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 b4 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 10409) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 77717) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 4169559) sz2 M2 (by norm_num) (by norm_num)) f3
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) _) G3.1 G3.2 hp4 nd4 (by omega) hf4 c2.1 c2.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 10409) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 77717) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 4169559) sz2 M2 (by norm_num) (by norm_num)) f3
    rw [← hσ1] at hbb
    have ht : tailC 2 (q1 + 2) (PF b1 b2 b3 b4 * q1 ^ f1) (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    have hNle : PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 2 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 10409) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 77717) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 4169559) sz2 M2 (by norm_num) (by norm_num)) f3
    have ht : tailC 3 q1 (PF b1 b2 b3 b4) (PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, rfl, hp4, hc4, nd4, hf4, G3.1, G3.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S223A100

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, -, -, -, -, -⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩, ⟨hpa4, rfl, hb4⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S223A100.covB b1 b2 b3 b4 q1 = true
  · simp only [Erdos470S223A100.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · exact prem0 [(3, 1), (5, b1), (13, b2), (19, b3), (23, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · exact prem1 [(3, 1), (5, b1), (13, b2), (19, b3), (23, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S223A100.covB b1 b2 b3 b4 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨y5, ys⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S223A100.PF b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S223A100.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S223A100.mainC hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hc1 hc2 hc3 hc4 hf1 hf2 hf3 hf4 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
