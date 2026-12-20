import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
open ArithmeticFunction renaming sigma → 𝒻,sigma_apply → 𝓭,isMultiplicative_sigma → 𝓮
open Bool renaming and_eq_true → 𝒥,not_false → 𝒪,and_self → 𝒯,or_eq_true → 𝒰,eq_iff_iff → 𝓆,or_true → 𝓎,false_or → 𝓛,true_or → 𝓡,or_eq_true_iff → 𝓥,not_eq_true' → 𝓫,not_true → 𝓰,not_eq_false → 𝔒
open Finset renaming sdiff_subset → 𝓇,sum_insert → 𝓌,sum_sdiff → 𝓏,mem_image → 𝓧,sum_union → 𝓺,sum_range_succ → 𝓻,sum_image → 𝓼,subset_insert → 𝓽,range → 𝓾,mul_sum → 𝓿,mem_union → 𝔀,insert_subset_insert → 𝔁,empty_subset → 𝔂,disjoint_left → 𝔃
open List renaming forall_mem_cons → 𝒜,mem_range'_1 → 𝒞,mem_flatMap → 𝒢,range' → 𝒣,mem_append → 𝒤,mem_filter → 𝒨,all_eq_true → 𝒩,mem_map → 𝒱,mem_cons_of_mem → 𝒶,mem_cons_self → 𝒹,contains_iff_mem → 𝒼,mem_range' → 𝓁,mem_toFinset → 𝓃,foldr_cons → 𝓅,mem_cons → 𝓊,nodup_cons → 𝓗,nodup_nil → 𝓘,mem_singleton_self → 𝓠,mem_singleton → 𝓦,any_eq_false → 𝓪,any_eq_true → 𝓬,toFinset_cons → 𝔄,sum_toFinset → 𝔅,range'_append → 𝔆,range → 𝔇,prod_nil → 𝔈,prod_cons → 𝔉,not_mem_nil → 𝔊,nil_append → 𝔋,mem_reverse → 𝔌,map_nil → 𝔍,map_cons → 𝔎,foldr_nil → 𝔏,cons_append → 𝔐,all_append → 𝔑
open Nat renaming mul_le_mul_right → 𝒝,mul_le_mul_left → 𝒠,mul_le_mul → 𝒦,mem_properDivisors → 𝒧,le_self_pow → 𝒬,mul_pos → 𝒭,le_mul_of_pos_right → 𝒲,divisors_subset_of_dvd → 𝒳,not_le → 𝒴,dvd_of_mod_eq_zero → 𝒵,mul_lt_mul_of_pos_left → 𝒷,pow_le_pow_left → 𝒸,pos_of_ne_zero → 𝒺,le_div_iff_mul_le → 𝒽,le_induction → 𝒾,le_of_dvd → 𝒿,pow_le_pow_right → 𝓀,le_of_mul_le_mul_right → 𝓂,mul_div_cancel_left → 𝓄,mul_add → 𝓈,mul_dvd_mul_left → 𝓉,Deficient → 𝓋,eq_or_lt_of_le → 𝓍,Abundant → 𝓐,gcd_dvd_right → 𝓑,mem_divisors → 𝓒,gcd_dvd_left → 𝓓,self_notMem_properDivisors → 𝓔,insert_self_properDivisors → 𝓖,one_le_pow → 𝓙,lt_of_mul_lt_mul_right → 𝓚,lt_of_mul_lt_mul_left → 𝓜,mul_comm → 𝓢,lt_or_ge → 𝓣,mod_lt → 𝓨,add_sub_cancel → 𝓩,div_add_mod → 𝓯,sub_mul → 𝓲,dvd_sub → 𝓳,blt_eq → 𝓵


/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1 (s199, the s185 and s188 general gap method as extended by s193 and s199). The link fixes the prefix and leaves 3 more primes, the first at least 39. Premises of this step cover the listed first primes and exponent cases. Otherwise a kernel table checks, for every exponent box of the prefix, either abundance of the prefix, or a subset-sum interval for its proper divisors (threshold 17, small sums other than 2, 5, 6, 9, 13, 16 come from divisors of 2619309) and, for every first prime and exponent, either a gcd g of sigma(n1) and 2 n1 with g at least 14 and no hole a multiple of g, or a bounded search over the later primes (s199) in which every branch ends in a non-deficient proper divisor, a gcd test as above, or a last-prime check: abundance bounds the last prime, at exponent 2 or more it is forced, and the subset-sum gap left at the last step is not a hole. The gap argument then grows the subset sums along each later prime and closes with the complement lemma. Divisor-sum lemmas, subset-sum intervals and the complement lemma follow the box proofs of bdolan02 (PRs 235310, 235023) and the s185 and s188 files. A branch also stops when the current prefix is already non-deficient, and the loop over the next prime starts past every prime q for which the prefix times q is non-deficient (s223). At the top level, the first-prime loop stops at the same abundance cut (s223). In the search, a branch also stops as soon as the primes still to come cannot make n abundant, since each later prime p multiplies the abundancy by at most p/(p-1) (s206). -/
namespace Erdos470S223A86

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
    sigmaPE p e = ∑ i ∈ 𝓾 (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, 𝓻, ih]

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
  have h1 : (𝒻 1) (a * b) =
      (𝒻 1) a * (𝒻 1) b :=
    𝓮.map_mul_of_coprime h
  simpa [𝓭] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← 𝓖 hn.ne', 𝓌 𝓔]; omega
  refine ⟨hn, n.properDivisors \ T, 𝓇, ?_⟩
  have hsdiff := 𝓏 (f := fun d : ℕ => d) hT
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
    simp only [pushIv, 𝓦] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases 𝓊.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (𝒹 ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (𝒶 _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases 𝓊.mp hj with rfl | htl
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
    simp only [mergeIvsRev, 𝒤] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (𝒶 _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (𝒹 ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (𝒶 _ hj))
      (validIvs_pushIv (hys y (𝒹 ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (𝒶 _ hj)) hys
        (validIvs_pushIv (hxs x (𝒹 ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (𝒶 _ hj))
        (validIvs_pushIv (hys y (𝒹 ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (𝔌.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (𝓽 x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := 𝒱.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, 𝔁 x hT, ?_⟩
    rw [𝓌 hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, 𝓦] at hj
    subst hj
    refine ⟨∅, 𝔂 _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := 𝓗.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [𝓃] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, 𝔄] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => 𝓘
  | x :: xs, h => by
    simp only [nodupBool, 𝒥, 𝓫] at h
    refine 𝓗.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := 𝒼.mpr hmem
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
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (𝔇 (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := 𝓬.mp (𝒩.mp hc iv hiv)
  simp only [𝒥, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← 𝓖 hn.ne', 𝓌 𝓔]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases 𝔀.mp hx with hx | hx
    · have hxA := 𝓒.mp (hU hx)
      have h1 := 𝒿 hA hxA.1
      have h2 := 𝒿 hB hAB
      have h3 := hq.two_le
      rw [𝒧]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := 𝓧.mp hx
      have hv' := 𝒧.mp (hV hv)
      rw [𝒧]
      exact ⟨𝓉 q hv'.1, 𝒷 hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [𝔃]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := 𝓧.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (𝓒.mp (hU hxU)).1)
    rw [𝓺 hdisj, 𝓼
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), 𝓿]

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
  unfold nlt; rw [𝓆, 𝓵, decide_eq_true_iff]

private lemma nle_eq (a b : ℕ) : nle a b = decide (a ≤ b) := by
  unfold nle; rw [𝓆, Nat.ble_eq, decide_eq_true_iff]

private lemma neq_eq (a b : ℕ) : neq a b = (a == b) := by
  unfold neq; rw [𝓆, Nat.beq_eq, beq_iff_eq]

private lemma nne_eq (a b : ℕ) : nne a b = (a != b) := by
  unfold nne; rw [bne, ← neq_eq]; rfl

private lemma sigmaPE_one (q : ℕ) : sigmaPE q 1 = q + 1 := by
  simp only [sigmaPE]; ring

/- ### Subset sums grow along a coprime prime power (threshold 17) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 17 ≤ t → t + 17 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 9, 13, 16]

private def bad (b : ℕ) : Bool := holes.any (fun h => neq h b)

private lemma bad_contains (b : ℕ) : bad b = holes.contains b := by
  unfold bad
  rw [𝓆, 𝓬, 𝒼]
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
  | 7 => [7]
  | 8 => [1, 7]
  | 10 => [3, 7]
  | 11 => [11]
  | 12 => [1, 11]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 9 => 1
  | 13 => 1
  | 16 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 17 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2619309 % x = 0 ∧ x < 2619309 := by decide

private lemma shift_ok : ∀ b, b < 17 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma holes_bad {g G : ℕ} (hh : holesOK g = true) (hd : g ∣ G) : bad G = false := by
  cases hb : bad G
  · rfl
  · exfalso
    have hm : G ∈ holes := 𝒼.mp ((bad_contains _).symm.trans hb)
    have h2 := 𝒩.mp hh G hm
    rw [Nat.mod_eq_zero_of_dvd hd] at h2
    exact absurd h2 (by decide)

private lemma small_rep {B b : ℕ} (hP0 : 2619309 ∣ B) (hB : 2619309 ≤ B) (hb : b < 17) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (𝓃.mp hxm)
    rw [𝒧]
    exact ⟨dvd_trans (𝒵 hx'.1) hP0, by omega⟩
  · rw [𝔅 _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 2619309 ≤ A) (hP0 : 2619309 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 33 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 34 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 17 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := 𝓯 (t - 17) q
  have hml := 𝓨 (t - 17) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 17 ≤ a ∧ a ≤ 3 * q + 16 ∧
      (b < 17 → bad b = false) ∧ q * b + 17 ≤ t := by
    by_cases hbad : (t - 17) / q < 17 ∧ bad ((t - 17) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 17) / q) ≤ q * 2 := 𝒠 q hb3
      have hqb : q * shf ((t - 17) / q) ≤ q * ((t - 17) / q) := 𝒠 q hb2
      have hsub : q * ((t - 17) / q - shf ((t - 17) / q)) =
          q * ((t - 17) / q) - q * shf ((t - 17) / q) := Nat.mul_sub _ _ _
      exact ⟨17 + (t - 17) % q + q * shf ((t - 17) / q), (t - 17) / q - shf ((t - 17) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨17 + (t - 17) % q, (t - 17) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 17) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases 𝓣 b 17 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 17 + B) := 𝒷 (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) := 𝒠 q hmono
      simp only [𝓈] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 2619309 ≤ A) (hP0 : 2619309 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 33 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 34 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := 𝓙 _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := 𝒭 (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := 𝒲 A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j := 𝒠 _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j := 𝒠 _ hX
      rw [𝓲, 𝓲, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := 𝒝 _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact 𝒭 hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, 𝓇, ?_⟩
      have := 𝓏 (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1899/1000 -/

private lemma grow' {A q : ℕ} (hA : 2619309 ≤ A) (hP0 : 2619309 ∣ A) (hP : PP A)
    (hr : 1899 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q)
    (h1 : 3 * q + 33 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1899 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 34 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1899 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := 𝒠 q hr
    have k2 : 39 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := 𝒝 _ hlo
    have k3 : q * 2619309 ≤ q * A := 𝒠 q hA
    have e1 : q * (1899 * A) = 1899 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1899 * (A * q ^ e) = (1899 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := 𝒝 _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := 𝒠 _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 2619309 ≤ A) (hP0 : 2619309 ∣ A) (hP : PP A)
    (hr : 1899 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 39 ≤ q) (hs : 4 * q + 37 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1899 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 37 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 37 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := 𝒦 hM (𝒸 hq k)
  omega

private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 2619309 ≤ A) (hP0 : 2619309 ∣ A) (hP : PP A)
    (hr0 : 1899 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 43 ≤ r) (he : 0 < e)
    (hg1 : g ∣ ∑ d ∈ A.divisors, d) (hg2 : g ∣ 2 * A) (hgm : 14 ≤ g) (hho : holesOK g = true)
    (hab : (A * r ^ e).Abundant)
    (hdef : ∀ d ∈ (A * r ^ e).properDivisors, d.Deficient) :
    (A * r ^ e).Pseudoperfect := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hr2 := hr.two_le
  have hX : 1 ≤ r ^ k := 𝓙 _ _ hr.pos
  have hApos : 0 < A := by omega
  have hBpos : 0 < A * r ^ k := 𝒭 hApos (by omega)
  have hN : A * r ^ (k + 1) = r * (A * r ^ k) := by rw [pow_succ]; ring
  have hNpos : 0 < A * r ^ (k + 1) := by rw [hN]; exact 𝒭 hr.pos hBpos
  have hBmem : A * r ^ k ∈ (A * r ^ (k + 1)).properDivisors := by
    rw [𝒧, hN]
    refine ⟨dvd_mul_left _ _, ?_⟩
    have := 𝒝 (A * r ^ k) hr2
    omega
  have hBdef := hdef _ hBmem
  unfold 𝓋 at hBdef
  unfold 𝓐 at hab
  have hsB := sum_div_split hBpos
  have hsN := sum_div_split hNpos
  have hσB := sig_mul_pow hr hrA k
  have hσN : ∑ d ∈ (A * r ^ (k + 1)).divisors, d =
      (∑ d ∈ A.divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d := by
    rw [sig_mul_pow hr hrA (k + 1), sigmaPE_succ_eq, hσB]; ring
  have gB := carry (e := k) hr hrA hg1 hg2
  have gN := carry (e := k + 1) hr hrA hg1 hg2
  have gD : g ∣ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝓳 gB.2 gB.1
  have hDg : g ≤ 2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d := 𝒿 (by omega) gD
  have gG : g ∣ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := 𝓳 gN.1 gN.2
  have hGg : g ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1)) := 𝒿 (by omega) gG
  have k1 : r * g ≤ r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) := 𝒠 r hDg
  have k2 : r * (2 * (A * r ^ k) - ∑ d ∈ (A * r ^ k).divisors, d) + r * ∑ d ∈ (A * r ^ k).divisors, d =
      r * (2 * (A * r ^ k)) := by
    rw [← 𝓈]; congr 1; omega
  have k3 : r * 14 ≤ r * g := 𝒠 r hgm
  have k4 : r * (2 * (A * r ^ k)) = 2 * (r * (A * r ^ k)) := by ring
  have h1 : 3 * r + 33 + A ≤ ∑ d ∈ A.divisors, d := by omega
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 (k + 1)
  have hP0N : 2619309 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 2619309 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
  have K1 : 2 * (A * r ^ (k + 1)) < ∑ d ∈ (A * r ^ (k + 1)).divisors, d := by omega
  by_cases hbig : 17 ≤ (∑ d ∈ (A * r ^ (k + 1)).divisors, d) - 2 * (A * r ^ (k + 1))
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
    simp only [descB, 𝒥, 𝓵] at h
    rcases 𝓊.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => 𝓘
  | x :: l, h => by
    refine 𝓗.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact 𝓘
    | cons y ys =>
      simp only [descB, 𝒥] at h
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
  (decide (S < P + 34) ||
    containedB [(17, S - P - 17)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1899 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1899 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [𝒥, 𝒰] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [𝓃] at hd
    have h4 := of_decide_eq_true (𝒩.mp hdv d hd)
    have h5 := of_decide_eq_true (𝒨.mp hd).2
    exact 𝒧.mpr ⟨𝒵 h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (𝓠 _) t ht (by simp only; omega)

private lemma nd_contra {N d : ℕ} (hdef : ∀ x ∈ N.properDivisors, x.Deficient) (hd : d ∣ N)
    (hlt : d < N) (h : 2 * d ≤ ∑ x ∈ d.divisors, x) : False := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have h1 := hdef d (𝒧.mpr ⟨hd, hlt⟩)
  unfold 𝓋 at h1
  have := sum_div_split hdp
  omega

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

private lemma smallDiv_false {q : ℕ} (hq : q.Prime) : smallDiv q = false := by
  unfold smallDiv
  rw [𝓪]
  intro d _ hc
  simp only [𝒥, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hd2, hdq'⟩, hm⟩ := hc
  have hdq : d ∣ q := 𝒵 hm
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
    simp only [𝔒, 𝒥, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨hlt, hg⟩ := hc
    have hgq : Nat.gcd q svP = q := by
      rcases hq.eq_one_or_self_of_dvd _ (𝓓 q svP) with h | h
      · exact absurd h hg
      · exact h
    have hdv : q ∣ svL.prod := by
      have := 𝓑 q svP
      rw [hgq, svP_eq] at this
      exact this
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdv
    have ha2 := 𝒩.mp svL_le a ha
    simp only [𝒥, decide_eq_true_eq] at ha2
    have := 𝒿 ha2.1 hqa
    omega
  have h2 : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun d => nlt d q && neq (q % d) 0) = false := by
    simp only [nlt_eq, neq_eq]
    rw [𝓪]
    intro d hd hc
    have h2 : 2 ≤ d := by simp only [𝓊, 𝔊, or_false] at hd; omega
    simp only [𝒥, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hdq', hm⟩ := hc
    have hdq : d ∣ q := 𝒵 hm
    rcases hq.eq_one_or_self_of_dvd d hdq with h1 | h1 <;> omega
  unfold sv
  rw [h1, h2]
  simp

private def gtest (num den : ℕ) : Bool :=
  nle (2 * den) (num) || (nle (14) (Nat.gcd num (2 * den)) && holesOK (Nat.gcd num (2 * den)))

private def floop (S A r cap : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n + 1, pw, s => nlt (cap) (pw) || (!bad (S * s - 2 * (A * pw)) && floop S A r cap n (pw * r) (1 + r * s))

private def leafD (lo cap S A d : ℕ) : Bool :=
  nle (2 * A) (S) || nlt (cap) (lo) || nlt ((2 * A - 1) / d) (lo) ||
  (nle (3 * min cap ((2 * A - 1) / d) + 33 + A) (S) &&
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
    simp only [segQ, 𝒥] at hs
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
      PP A ∧ 1899 * A ≤ 1000 * ∑ d ∈ A.divisors, d
  | k + 1, lo, A, N => ∃ q e, q.Prime ∧ lo ≤ q ∧ ¬ q ∣ A ∧ 0 < e ∧ tailC k (q + 2) (A * q ^ e) N

private lemma tail_low : ∀ (k lo A N : ℕ), tailC k lo A N → ∃ M, N = A * M ∧ lo ^ (k + 1) ≤ M
  | 0, lo, A, N, h => by
    obtain ⟨r, f, rfl, -, hlo, -, hf, -⟩ := h
    refine ⟨r ^ f, rfl, ?_⟩
    calc lo ^ (0 + 1) = lo := by ring
      _ ≤ r := hlo
      _ ≤ r ^ f := 𝒬 hf.ne' r
  | k + 1, lo, A, N, h => by
    obtain ⟨q, e, -, hlo, -, he, ht⟩ := h
    obtain ⟨M, rfl, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht
    refine ⟨q ^ e * M, by ring, ?_⟩
    have k1 : lo ^ (k + 1) ≤ (q + 2) ^ (k + 1) := 𝒸 (by omega) _
    have k2 : lo ≤ q ^ e := hlo.trans (𝒬 he.ne' q)
    calc lo ^ (k + 1 + 1) = lo * lo ^ (k + 1) := by ring
      _ ≤ q ^ e * M := 𝒦 k2 (k1.trans hM)

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 2619309 ≤ A → 2619309 ∣ A → 43 ≤ lo + 2 * k →
    g ∣ ∑ d ∈ A.divisors, d → g ∣ 2 * A → 14 ≤ g → holesOK g = true →
    N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect
  | 0, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨r, f, rfl, hr, hrlo, hrA, hf, hPP, hr0⟩ := h
    exact finish hA hP0 hPP hr0 hr hrA (by omega) hf hg1 hg2 hgm hho hab hdef
  | k + 1, lo, A, N, g, h, hA, hP0, hlo, hg1, hg2, hgm, hho, hab, hdef => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have c := carry (e := e) hq hqA hg1 hg2
    have hX : 1 ≤ q ^ e := 𝓙 _ _ hq.pos
    exact gcd_tail k (q + 2) (A * q ^ e) N g ht (le_trans hA (𝒲 A hX))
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
  have k1 : s * (2 * (A * (s + 1) ^ f)) < s * (S * sigmaPE (s + 1) f) := 𝒷 K1 hs
  have k2 : s * (S * sigmaPE (s + 1) f) ≤ S * ((s + 1) * (s + 1) ^ f) := by
    rw [show s * (S * sigmaPE (s + 1) f) = S * (s * sigmaPE (s + 1) f) by ring]
    exact 𝒠 S (by omega)
  have k3 : (2 * A * s) * (s + 1) ^ f < (S * (s + 1)) * (s + 1) ^ f := by
    calc (2 * A * s) * (s + 1) ^ f = s * (2 * (A * (s + 1) ^ f)) := by ring
      _ < s * (S * sigmaPE (s + 1) f) := k1
      _ ≤ S * ((s + 1) * (s + 1) ^ f) := k2
      _ = (S * (s + 1)) * (s + 1) ^ f := by ring
  have hkey := 𝓚 k3
  have e1 : (s + 1) * (2 * A - S) + (s + 1) * S = 2 * A * s + 2 * A := by
    rw [← 𝓈, Nat.sub_add_cancel hS.le]; ring
  have e2 : S * (s + 1) = (s + 1) * S := by ring
  omega

private lemma floop_ok {S A r cap : ℕ} (hr : 1 ≤ r) : ∀ (n f F : ℕ),
    floop S A r cap n (r ^ f) (sigmaPE r f) = true → f ≤ F → r ^ F ≤ cap →
    bad (S * sigmaPE r F - 2 * (A * r ^ F)) = false
  | 0, f, F, h, _, _ => by simp [floop] at h
  | n + 1, f, F, h, hfF, hF => by
    simp only [floop, 𝒰, 𝒥, nlt_eq, decide_eq_true_eq, 𝓫] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have := 𝓀 hr hfF
      omega
    · rcases 𝓍 hfF with rfl | hlt
      · exact h1
      · rw [← pow_succ, ← sigmaPE_succ_eq] at h2
        exact floop_ok hr n (f + 1) F h2 hlt hF

private lemma leaf_bad {lo cap S A r f : ℕ} (hr2 : 2 ≤ r) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hS : S < 2 * A) (K1 : 2 * (A * r ^ f) < S * sigmaPE r f) (K2 : 2 ≤ f → S * (r + 1) < 2 * (A * r))
    (hok : leafOK lo cap S A = true) :
    3 * r + 33 + A ≤ S ∧ bad (S * sigmaPE r f - 2 * (A * r ^ f)) = false := by
  have hkey := abund_key hr2 hS K1
  have hrf : r ≤ r ^ f := 𝒬 hf.ne' r
  unfold leafOK at hok
  generalize hdd : 2 * A - S = d at hok hkey
  have hd0 : 0 < d := by omega
  have hrd : r ≤ (2 * A - 1) / d := (𝒽 hd0).mpr (by omega)
  unfold leafD at hok
  simp only [𝒰, 𝒥, nlt_eq, nle_eq, neq_eq, nne_eq, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ((ha | hb) | hc) | ⟨⟨hD, hE⟩, hF⟩
  · omega
  · omega
  · omega
  have hmin : r ≤ min cap ((2 * A - 1) / d) := le_min (by omega) hrd
  have hJ := 𝒠 3 hmin
  refine ⟨by omega, ?_⟩
  have e3 : 2 * (A * r) = r * d + r * S := by
    rw [← 𝓈, show d + S = 2 * A by omega]; ring
  have e4 : S * (r + 1) = r * S + S := by ring
  have hrd0 : 0 < r * d := 𝒭 (by omega) hd0
  rcases 𝓣 f 2 with hf1 | hf2
  · obtain rfl : f = 1 := by omega
    rw [pow_one, sigmaPE_one] at K1 ⊢
    rw [pow_one] at hcap
    generalize hg : S * (r + 1) - 2 * (A * r) = gap
    have hgS : gap + r * d = S := by omega
    cases hb : bad gap
    · rfl
    · exfalso
      have hm : gap ∈ holes := 𝒼.mp ((bad_contains _).symm.trans hb)
      have h2 := 𝒩.mp hE gap hm
      rw [show S - gap = r * d by omega, Nat.mul_mod_left, Nat.mul_div_cancel r hd0] at h2
      simp only [𝒰, decide_eq_true_eq, bne_iff_ne, ne_eq, not_true_eq_false, or_false] at h2
      rcases h2 with (h | h) | h <;> omega
  · have k2 := K2 hf2
    have hSr : S < r * d := by omega
    have hm := Nat.mod_add_div S d
    have hml := 𝓨 S hd0
    have hlt1 : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr hSr
    have hreq : S / d + 1 = r := by
      by_contra hne
      have c1 : S / d + 2 ≤ r := by omega
      have c2 := 𝒝 d c1
      have c3 : (S / d + 2) * d = d * (S / d) + 2 * d := by ring
      omega
    rcases hF with (hF | hF) | hF
    · have c1 : d * (S / d) < d * r := by rw [𝓢 d r]; omega
      have c2 : d * r < d * (S / d + 1) := by rw [𝓢 d r, 𝓈, Nat.mul_one]; omega
      have := 𝓜 c1
      have := 𝓜 c2
      omega
    · omega
    · rw [hreq] at hF
      have hs2 : 1 + r * (r + 1) = sigmaPE r 2 := by rw [sigmaPE_succ_eq, sigmaPE_one]
      rw [hs2] at hF
      exact floop_ok (by omega) 100 2 f hF hf2 hcap

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 2619309 ≤ A) (hP0 : 2619309 ∣ A) (hP : PP A)
    (hr0 : 1899 * A ≤ 1000 * ∑ d ∈ A.divisors, d) (hr : r.Prime) (hrA : ¬ r ∣ A)
    (hQ : 39 ≤ lo) (hlo : lo ≤ r) (hf : 0 < f) (hcap : r ^ f ≤ cap)
    (hok : leafOK lo cap (∑ d ∈ A.divisors, d) A = true)
    (hab : (A * r ^ f).Abundant) (hdef : ∀ d ∈ (A * r ^ f).properDivisors, d.Deficient) :
    (A * r ^ f).Pseudoperfect := by
  have hr2 := hr.two_le
  have hApos : 0 < A := by omega
  have hrf : r ≤ r ^ f := 𝒬 hf.ne' r
  have hNpos : 0 < A * r ^ f := 𝒭 hApos (by omega)
  have hAmem : A ∈ (A * r ^ f).properDivisors := by
    rw [𝒧]
    refine ⟨dvd_mul_right _ _, ?_⟩
    have := 𝒠 A (show 2 ≤ r ^ f by omega)
    omega
  have hAdef := hdef _ hAmem
  unfold 𝓋 at hAdef
  have hsA := sum_div_split hApos
  have hσN := sig_mul_pow hr hrA f
  unfold 𝓐 at hab
  have hsN := sum_div_split hNpos
  have K1 : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by omega
  have K2 : 2 ≤ f → (∑ d ∈ A.divisors, d) * (r + 1) < 2 * (A * r) := by
    intro hf2
    have hBpos : 0 < A * r := 𝒭 hApos (by omega)
    have hBmem : A * r ∈ (A * r ^ f).properDivisors := by
      rw [𝒧]
      have k1 : r ^ 2 ≤ r ^ f := 𝓀 (by omega) hf2
      have k2 : r * 2 ≤ r ^ 2 := by rw [pow_two]; exact 𝒠 r hr2
      refine ⟨𝓉 A (dvd_pow_self r (by omega)), ?_⟩
      have := 𝒠 A (show r * 2 ≤ r ^ f by omega)
      rw [show A * (r * 2) = A * r * 2 by ring] at this
      omega
    have hBdef := hdef _ hBmem
    unfold 𝓋 at hBdef
    have hsB := sum_div_split hBpos
    have hσB := sig_mul_pow hr hrA 1
    rw [pow_one, sigmaPE_one] at hσB
    omega
  rw [hσN] at K1
  obtain ⟨h1, hbad⟩ := leaf_bad hr2 hlo hf hcap (by omega) K1 K2 hok
  obtain ⟨hPN, -⟩ := grow' hA hP0 hP hr0 hr hrA (by omega) h1 f
  have hP0N : 2619309 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 2619309 ≤ A * r ^ f := le_trans hA (𝒲 A (by omega))
  have K1' : 2 * (A * r ^ f) < ∑ d ∈ (A * r ^ f).divisors, d := by rw [hσN]; exact K1
  by_cases hbig : 17 ≤ (∑ d ∈ (A * r ^ f).divisors, d) - 2 * (A * r ^ f)
  · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by omega)
    exact pseudoperfect_of_complement hNpos K1' hU hUs
  · rw [← hσN] at hbad
    obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
    exact pseudoperfect_of_complement hNpos K1' hU hUs

private lemma tD_pos : ∀ (k q : ℕ), 2 ≤ q → 0 < tD q k
  | 0, q, h => by simp only [tD]; omega
  | k + 1, q, h => by simp only [tD]; exact 𝒭 (by omega) (tD_pos k (q + 2) (by omega))

private lemma sig_ratio {q l : ℕ} (e : ℕ) (hl : 2 ≤ l) (hlq : l ≤ q) :
    sigmaPE q e * (l - 1) ≤ q ^ e * l := by
  obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := ⟨q - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  have hg := geo_sig s e
  rw [𝓩]
  have hms : m * (s + 1) ≤ (m + 1) * s := by nlinarith
  have k1 : sigmaPE (s + 1) e * m * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := by
    calc sigmaPE (s + 1) e * m * (s + 1) = sigmaPE (s + 1) e * (m * (s + 1)) := by ring
      _ ≤ sigmaPE (s + 1) e * ((m + 1) * s) := 𝒠 _ hms
      _ = (m + 1) * (s * sigmaPE (s + 1) e) := by ring
  have k2 : (m + 1) * (s * sigmaPE (s + 1) e) < (m + 1) * ((s + 1) * (s + 1) ^ e) := 𝒷 (by omega) (by omega)
  have k3 : (sigmaPE (s + 1) e * m) * (s + 1) < ((s + 1) ^ e * (m + 1)) * (s + 1) := by
    calc (sigmaPE (s + 1) e * m) * (s + 1) ≤ (m + 1) * (s * sigmaPE (s + 1) e) := k1
      _ < (m + 1) * ((s + 1) * (s + 1) ^ e) := k2
      _ = ((s + 1) ^ e * (m + 1)) * (s + 1) := by ring
  exact (𝓚 k3).le

private lemma tail_sig : ∀ (k lo A N : ℕ), tailC k lo A N → 0 < A → ∀ l, 2 ≤ l → l ≤ lo →
    (∑ d ∈ N.divisors, d) * (A * tD l k) ≤ (∑ d ∈ A.divisors, d) * (N * tN l k)
  | 0, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, -, -⟩ := h
    rw [sig_mul_pow hr hrA f]
    have kr := sig_ratio f hl (hllo.trans hlo)
    simp only [tD, tN]
    calc (∑ d ∈ A.divisors, d) * sigmaPE r f * (A * (l - 1))
        = (∑ d ∈ A.divisors, d) * A * (sigmaPE r f * (l - 1)) := by ring
      _ ≤ (∑ d ∈ A.divisors, d) * A * (r ^ f * l) := 𝒠 _ kr
      _ = (∑ d ∈ A.divisors, d) * (A * r ^ f * l) := by ring
  | k + 1, lo, A, N, h, hA, l, hl, hllo => by
    obtain ⟨q, e, hq, hqlo, hqA, he, ht⟩ := h
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have ih := tail_sig k (q + 2) (A * q ^ e) N ht (𝒭 hA hpos) (l + 2) (by omega) (by omega)
    rw [sig_mul_pow hq hqA e] at ih
    have kr := sig_ratio e hl (hllo.trans hqlo)
    simp only [tD, tN]
    have k1 : (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e ≤
        (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by
      calc (∑ d ∈ N.divisors, d) * (A * ((l - 1) * tD (l + 2) k)) * q ^ e
          = (∑ d ∈ N.divisors, d) * (A * q ^ e * tD (l + 2) k) * (l - 1) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * sigmaPE q e * (N * tN (l + 2) k) * (l - 1) := 𝒝 _ ih
        _ = (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (sigmaPE q e * (l - 1)) := by ring
        _ ≤ (∑ d ∈ A.divisors, d) * (N * tN (l + 2) k) * (q ^ e * l) := 𝒠 _ kr
        _ = (∑ d ∈ A.divisors, d) * (N * (l * tN (l + 2) k)) * q ^ e := by ring
    exact 𝓂 k1 hpos

private lemma ab_cut {k lo A N : ℕ} (ht : tailC k lo A N) (hA : 0 < A) (hlo : 2 ≤ lo)
    (hc : (∑ d ∈ A.divisors, d) * tN lo k ≤ 2 * A * tD lo k) (hab : N.Abundant) : False := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [𝓐] at hab
  have h1 := tail_sig k lo A N ht hA lo hlo le_rfl
  have hD := tD_pos k lo hlo
  have hs := sum_div_split hN
  unfold 𝓐 at hab
  have h2 : (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (2 * N) * (A * tD lo k) := by
    calc (∑ d ∈ N.divisors, d) * (A * tD lo k) ≤ (∑ d ∈ A.divisors, d) * (N * tN lo k) := h1
      _ = N * ((∑ d ∈ A.divisors, d) * tN lo k) := by ring
      _ ≤ N * (2 * A * tD lo k) := 𝒠 _ hc
      _ = (2 * N) * (A * tD lo k) := by ring
  have h3 := 𝓂 h2 (𝒭 hA hD)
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
  have h1 := (𝒽 hpos).mp h
  obtain ⟨d, hd⟩ : ∃ d, 2 * A = S + d := ⟨2 * A - S, by omega⟩
  rw [show 2 * A - S = d by omega] at h1
  have e1 : 2 * (A * q) = S * q + q * d := by rw [← mul_assoc, hd]; ring
  have e2 : S * (q + 1) = S * q + S := by ring
  rw [e1, e2]
  omega

private lemma tNtD_base {a b : ℕ} (h : a ≤ b) (h1 : 1 ≤ a) : b * (a - 1) ≤ a * (b - 1) := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1 := ⟨a - 1, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = x + 1 + y := ⟨b - (x + 1), by omega⟩
  rw [show x + 1 + y - 1 = x + y by omega, 𝓩]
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
      _ ≤ (a * (b - 1)) * (tN (a + 2) k * tD (b + 2) k) := 𝒦 h0 ih
      _ = a * tN (a + 2) k * ((b - 1) * tD (b + 2) k) := by ring

private lemma gBB_sound : ∀ (k lo cap A N : ℕ), gBB k lo cap (∑ d ∈ A.divisors, d) A = true →
    tailC k lo A N → N / A ≤ cap → 2619309 ≤ A → 2619309 ∣ A → 39 ≤ lo → 43 ≤ lo + 2 * k →
    lo % 2 = 1 → N.Abundant → (∀ d ∈ N.properDivisors, d.Deficient) → N.Pseudoperfect := by
  intro k
  induction k with
  | zero =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    obtain ⟨r, f, rfl, hr, hlo, hrA, hf, hPP, hr0⟩ := ht
    have hApos : 0 < A := by omega
    rw [𝓄 _ hApos] at hcap
    rw [gBB] at h
    exact leaf_sound hA hP0 hPP hr0 hr hrA hQ hlo hf hcap h hab hdef
  | succ k ih =>
    intro lo cap A N h ht hcap hA hP0 hQ hR hodd hab hdef
    have hApos : 0 < A := by omega
    obtain ⟨q, e, hq, hqlo, hqA, he, ht'⟩ := ht
    obtain ⟨M, hNM, hM⟩ := tail_low k (q + 2) (A * q ^ e) N ht'
    have hpos : 0 < q ^ e := pow_pos hq.pos e
    have hNdiv : N / A = q ^ e * M := by rw [hNM, mul_assoc, 𝓄 _ hApos]
    rw [hNdiv] at hcap
    have hqk : q ^ (k + 1) ≤ M := le_trans (𝒸 (by omega) _) hM
    have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (𝒬 (Nat.succ_ne_zero k) (q + 2)) hM)
    have hσq := sig_mul_pow hq hqA e
    have hdvN : A * q ^ e ∣ N := ⟨M, hNM⟩
    have hltN : A * q ^ e < N := by
      have := 𝒠 (A * q ^ e) hM2
      have := 𝒭 hApos hpos
      rw [hNM]; omega
    have hqodd : q % 2 = 1 := by
      by_contra hc
      have h2 : 2 ∣ q := by omega
      rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
    have hAq : 2619309 ≤ A * q ^ e := le_trans hA (𝒲 A hpos)
    have final_e : gtest ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true ∨
        gBB k (q + 2) (cap / q ^ e) ((∑ d ∈ A.divisors, d) * sigmaPE q e) (A * q ^ e) = true →
        N.Pseudoperfect := by
      intro hh
      rw [← hσq] at hh
      rcases hh with hg | hg
      · unfold gtest at hg
        simp only [𝒰, 𝒥, nle_eq, decide_eq_true_eq] at hg
        rcases hg with hg | ⟨hgm, hho⟩
        · exact (nd_contra hdef hdvN hltN hg).elim
        · exact gcd_tail k (q + 2) (A * q ^ e) N _ ht' hAq (Dvd.dvd.mul_right hP0 _) (by omega)
            (𝓓 _ _) (𝓑 _ _) hgm hho hab hdef
      · refine ih (q + 2) (cap / q ^ e) (A * q ^ e) N hg ht' ?_ hAq (Dvd.dvd.mul_right hP0 _)
          (by omega) (by omega) (by omega) hab hdef
        rw [hNM, 𝓄 _ (𝒭 hApos hpos), 𝒽 hpos, 𝓢]
        exact hcap
    have keyE : ∀ (n e' pw s : ℕ), pw = q ^ e' → s = sigmaPE q e' → 0 < e' → e' ≤ e →
        eloop (gBB k) (k + 1) q cap (∑ d ∈ A.divisors, d) A n pw s = true → N.Pseudoperfect := by
      intro n
      induction n with
      | zero => intro e' pw s _ _ _ _ h; simp [eloop] at h
      | succ n ihn =>
        intro e' pw s hpw hs he0 hee h
        subst hpw hs
        simp only [eloop, 𝒰, 𝒥, nlt_eq, decide_eq_true_eq] at h
        rcases h with h | ⟨h1, h2⟩
        · exfalso
          have c1 : q ^ e' ≤ q ^ e := 𝓀 hq.pos hee
          have c2 := 𝒦 c1 hqk
          omega
        · rcases 𝓍 hee with heq | hlt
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
        simp only [qloop, 𝒰, 𝒥, nlt_eq, nle_eq, decide_eq_true_eq] at h
        rcases h with (h | hc) | ⟨h1, h2⟩
        · exfalso
          have c1 : q' ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1) := 𝒸 hq'q _
          have c2 : q ^ (k + 1 + 1) ≤ q ^ e * M := by
            rw [pow_succ']
            exact 𝒦 (𝒬 he.ne' q) hqk
          omega
        · exact (ab_cut (k := k + 1) (lo := q') ⟨q, e, hq, hq'q, hqA, he, ht'⟩ hApos (by omega) hc hab).elim
        · rcases 𝓍 hq'q with heq | hlt
          · subst heq
            rcases h1 with h1 | h1
            · rw [sv_false hq] at h1; exact absurd h1 (by decide)
            · exact keyE 100 1 _ _ (pow_one _).symm (sigmaPE_one _).symm one_pos he h1
          · exact ihn (q' + 2) (by omega) (by omega) (by omega) h2
    rw [gBB] at h
    simp only [𝒰, nle_eq, decide_eq_true_eq] at h
    have hAdv : A ∣ N := Dvd.dvd.trans (dvd_mul_right A (q ^ e)) hdvN
    have hAlt : A < N := lt_of_le_of_lt (𝒲 A hpos) hltN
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
      have hd1 : A * q ∣ N := Dvd.dvd.trans (𝓉 A (dvd_pow_self q he.ne')) hdvN
      have hl1 : A * q < N := lt_of_le_of_lt (𝒠 A (𝒬 he.ne' q)) hltN
      exact nd_contra hdef hd1 hl1 (by rw [hσ1]; exact hq1)
    · exact keyQ 100000 _ hj2 hj1 (by omega) h

/- The link: n = 3^1 * 7^e * 11^e * 17^e * 23^e * 29^e times 3 further primes, the first at least 39. -/

private def PF (b1 b2 b3 b4 b5 : ℕ) : ℕ := 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 23 ^ b4 * 29 ^ b5

private def SF (b1 b2 b3 b4 b5 : ℕ) : ℕ := sigmaPE 3 1 * sigmaPE 7 b1 * sigmaPE 11 b2 * sigmaPE 17 b3 * sigmaPE 23 b4 * sigmaPE 29 b5

private lemma sigPF (b1 b2 b3 b4 b5 : ℕ) : ∑ d ∈ (PF b1 b2 b3 b4 b5).divisors, d = SF b1 b2 b3 b4 b5 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 23 ^ b4) (q := 29) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b5,
    sig_mul_pow (A := 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3) (q := 23) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b4,
    sig_mul_pow (A := 3 ^ 1 * 7 ^ b1 * 11 ^ b2) (q := 17) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ 1 * 7 ^ b1) (q := 11) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ 1) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b1 b2 b3 b4 b5 q : ℕ} (hq : q.Prime) (h : 29 < q) : ¬ q ∣ PF b1 b2 b3 b4 b5 := by
  unfold PF
  exact (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega)))

private lemma P0_le {b1 b2 b3 b4 b5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) : 2619309 ≤ PF b1 b2 b3 b4 b5 := by
  unfold PF
  calc (2619309 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1 := by norm_num
    _ ≤ 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 23 ^ b4 * 29 ^ b5 := by gcongr; all_goals omega

private lemma P0_dvd {b1 b2 b3 b4 b5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) : 2619309 ∣ PF b1 b2 b3 b4 b5 := by
  unfold PF
  rw [show (2619309 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
  exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 17 hb3)) (pow_dvd_pow 23 hb4)) (pow_dvd_pow 29 hb5))

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b1 _b2 _b3 _b4 _b5 q : ℕ) : Bool :=
  (q == 41) ||
  ((q == 43) ||
  ((q == 47) ||
  ((b1 == 1 && decide (53 ≤ q)) ||
  ((decide (2 ≤ b1) && q == 53) ||
  ((decide (2 ≤ b1) && q == 59) ||
  ((decide (2 ≤ b1) && q == 61) ||
  ((decide (2 ≤ b1) && decide (75 ≤ q)))))))))

private def caseOK (b1 b2 b3 b4 b5 q e : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 b5 * q ^ e * RQ q < 10 ^ 21) || covB b1 b2 b3 b4 b5 q ||
  (decide (14 ≤ Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 b5 * q ^ e))) &&
    holesOK (Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 b5 * q ^ e)))) ||
  gBB 1 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 b5 * q ^ e)) (SF b1 b2 b3 b4 b5 * sigmaPE q e) (PF b1 b2 b3 b4 b5 * q ^ e) ||
  decide (SF b1 b2 b3 b4 b5 * tN q 2 ≤ 2 * PF b1 b2 b3 b4 b5 * tD q 2)

private def qsR (b1 b2 b3 b4 b5 lo cnt : ℕ) : Bool :=
  (𝒣 lo cnt 2).all (fun q => smallDiv q || (𝒣 1 7).all (fun e => caseOK b1 b2 b3 b4 b5 q e))

private def qsOK (b1 b2 b3 b4 b5 : ℕ) : Bool := qsR b1 b2 b3 b4 b5 39 36252

private def boxOK (b1 b2 b3 b4 b5 : ℕ) : Bool :=
  !decide (PF b1 b2 b3 b4 b5 * 68757 < 10 ^ 21) || decide (2 * PF b1 b2 b3 b4 b5 ≤ SF b1 b2 b3 b4 b5) ||
    qsOK b1 b2 b3 b4 b5

private lemma box_of {b1 b2 b3 b4 b5 : ℕ} (hq : qsOK b1 b2 b3 b4 b5 = true) : boxOK b1 b2 b3 b4 b5 = true := by
  simp only [boxOK, hq, 𝓎]

private lemma qs_cut {b1 b2 b3 b4 b5 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 b4 b5 39 c = true)
    (hout : 10 ^ 21 ≤ PF b1 b2 b3 b4 b5 * (39 + 2 * c) * RQ (39 + 2 * c)) : qsOK b1 b2 b3 b4 b5 = true := by
  unfold qsOK qsR at *
  rw [𝒩] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := 𝓁.mp hq
  by_cases hic : i < c
  · exact h1 _ (𝓁.mpr ⟨i, hic, rfl⟩)
  · have hqq : 39 + 2 * c ≤ 39 + 2 * i := by omega
    refine 𝓥.mpr (Or.inr (𝒩.mpr fun e he => ?_))
    rw [𝒞] at he
    have k0 : 39 + 2 * i ≤ (39 + 2 * i) ^ e := 𝒬 (by omega) _
    have k1 : PF b1 b2 b3 b4 b5 * (39 + 2 * c) * RQ (39 + 2 * c) ≤ PF b1 b2 b3 b4 b5 * (39 + 2 * i) ^ e * RQ (39 + 2 * i) := 𝒦 (𝒠 _ (hqq.trans k0)) (RQ_mono hqq)
    unfold caseOK
    simp only [show ¬ (PF b1 b2 b3 b4 b5 * (39 + 2 * i) ^ e * RQ (39 + 2 * i) < 10 ^ 21) by omega, decide_false, 𝒪, 𝓡]

private lemma qs_cutA {b1 b2 b3 b4 b5 : ℕ} (c : ℕ) (h1 : qsR b1 b2 b3 b4 b5 39 c = true)
    (hcut : SF b1 b2 b3 b4 b5 * tN (39 + 2 * c) 2 ≤ 2 * PF b1 b2 b3 b4 b5 * tD (39 + 2 * c) 2) : qsOK b1 b2 b3 b4 b5 = true := by
  unfold qsOK qsR at *
  rw [𝒩] at h1 ⊢
  intro q hq
  obtain ⟨i, hi, rfl⟩ := 𝓁.mp hq
  by_cases hic : i < c
  · exact h1 _ (𝓁.mpr ⟨i, hic, rfl⟩)
  · have hqq : 39 + 2 * c ≤ 39 + 2 * i := by omega
    refine 𝓥.mpr (Or.inr (𝒩.mpr fun e he => ?_))
    have hm := tNtD_mono 2 _ _ hqq (by omega)
    have hD := tD_pos 2 (39 + 2 * c) (by omega)
    have k1 : SF b1 b2 b3 b4 b5 * tN (39 + 2 * i) 2 ≤ 2 * PF b1 b2 b3 b4 b5 * tD (39 + 2 * i) 2 := by
      have k2 := 𝒝 (tD (39 + 2 * i) 2) hcut
      refine 𝓂 ?_ hD
      calc SF b1 b2 b3 b4 b5 * tN (39 + 2 * i) 2 * tD (39 + 2 * c) 2
          = SF b1 b2 b3 b4 b5 * (tN (39 + 2 * i) 2 * tD (39 + 2 * c) 2) := by ring
        _ ≤ SF b1 b2 b3 b4 b5 * (tN (39 + 2 * c) 2 * tD (39 + 2 * i) 2) := 𝒠 _ hm
        _ = SF b1 b2 b3 b4 b5 * tN (39 + 2 * c) 2 * tD (39 + 2 * i) 2 := by ring
        _ ≤ 2 * PF b1 b2 b3 b4 b5 * tD (39 + 2 * c) 2 * tD (39 + 2 * i) 2 := k2
        _ = 2 * PF b1 b2 b3 b4 b5 * tD (39 + 2 * i) 2 * tD (39 + 2 * c) 2 := by ring
    unfold caseOK
    simp only [k1, decide_true, 𝓎]

/- ### s206: growing PP by one more power of a prime already present (no per-box tables) -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 17 + 17 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 34 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
    PP (m * q ^ (a + 1)) := by
  have hq2 := hq.two_le
  have hApos : 0 < m * q ^ a := 𝒭 hm (pow_pos hq.pos _)
  have hN : m * q ^ (a + 1) = q * (m * q ^ a) := by rw [pow_succ]; ring
  have hσN : ∑ d ∈ (q * (m * q ^ a)).divisors, d =
      (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d := by
    rw [← hN, sig_mul_pow hq hqm (a + 1), sigmaPE_succ_eq, sig_mul_pow hq hqm a]; ring
  have hsA := sum_div_split hApos
  have hsN := sum_div_split (𝒭 hq.pos hApos)
  have hsub : (m * q ^ a).properDivisors ⊆ (q * (m * q ^ a)).properDivisors := by
    intro x hx
    rw [𝒧] at hx ⊢
    exact ⟨dvd_trans hx.1 (dvd_mul_left _ _), lt_of_lt_of_le hx.2 (Nat.le_mul_of_pos_left _ hq.pos)⟩
  have low : ∀ t, 17 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 17 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := 𝓯 (t - w) q
      have hmod := 𝓨 (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 17 ≤ (t - w) / q := by
        rw [𝒽 hq.pos]; omega
      have hs1hi : (t - w) / q + 17 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 17 + m * q ^ a) = q * ((t - w) / q) + 17 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 17 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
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
    refine ⟨(q * (m * q ^ a)).properDivisors \ U, 𝓇, ?_⟩
    have := 𝓏 (f := fun d : ℕ => d) hU
    omega

private lemma run_of {M lo hi : ℕ} {ds : List ℕ} (hM : 0 < M)
    (hok : (descB ds && ds.all (fun d => decide (M % d = 0)) &&
      containedB [(lo, hi)] (subsetSumIvs ds)) = true) :
    ∀ s, lo ≤ s → s ≤ hi → ∃ U ⊆ M.divisors, ∑ d ∈ U, d = s := by
  simp only [𝒥] at hok
  obtain ⟨⟨hnd, hdv⟩, hc⟩ := hok
  have hv : ValidIvs M.divisors (subsetSumIvs ds) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ (nodup_of_descB hnd))
    intro d hd
    rw [𝓃] at hd
    have h4 := of_decide_eq_true (𝒩.mp hdv d hd)
    exact 𝓒.mpr ⟨𝒵 h4, hM.ne'⟩
  intro s h1 h2
  exact validIvs_contained hv hc _ (𝓠 _) s h1 h2

private lemma run7 : ∀ s, 26 ≤ s → s ≤ 26 + 7 - 1 → ∃ U ⊆ (374187 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [29, 23, 17, 11, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp7 {m a : ℕ} (hqm : ¬ 7 ∣ m) (hm0 : 374187 ∣ m) (ha : 1 ≤ a) (hA : 2619309 ≤ m * 7 ^ a)
    (hP : PP (m * 7 ^ a)) (hr : 1899 * (m * 7 ^ a) ≤ 1000 * ∑ d ∈ (m * 7 ^ a).divisors, d) :
    PP (m * 7 ^ (a + 1)) ∧ 1899 * (m * 7 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 7 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := 𝒺 (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 7) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 7 k
  have k1 : (∑ d ∈ m.divisors, d) * (7 + 1) ≤ ∑ d ∈ (m * 7 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact 𝒠 _ (by omega)
  have hσN : ∑ d ∈ (m * 7 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 7 * ∑ d ∈ (m * 7 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 7 ^ (k + 1 + 1) = 7 * (m * 7 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 26 ≤ s → s ≤ 26 + 7 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run7 s h1 h2
    exact ⟨U, hU.trans (𝒳 hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run11 : ∀ s, 20 ≤ s → s ≤ 20 + 11 - 1 → ∃ U ⊆ (238119 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 17, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp11 {m a : ℕ} (hqm : ¬ 11 ∣ m) (hm0 : 238119 ∣ m) (ha : 1 ≤ a) (hA : 2619309 ≤ m * 11 ^ a)
    (hP : PP (m * 11 ^ a)) (hr : 1899 * (m * 11 ^ a) ≤ 1000 * ∑ d ∈ (m * 11 ^ a).divisors, d) :
    PP (m * 11 ^ (a + 1)) ∧ 1899 * (m * 11 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 11 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := 𝒺 (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 11) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 11 k
  have k1 : (∑ d ∈ m.divisors, d) * (11 + 1) ≤ ∑ d ∈ (m * 11 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact 𝒠 _ (by omega)
  have hσN : ∑ d ∈ (m * 11 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 11 * ∑ d ∈ (m * 11 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 11 ^ (k + 1 + 1) = 11 * (m * 11 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 20 ≤ s → s ≤ 20 + 11 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run11 s h1 h2
    exact ⟨U, hU.trans (𝒳 hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run17 : ∀ s, 21 ≤ s → s ≤ 21 + 17 - 1 → ∃ U ⊆ (154077 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 11, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp17 {m a : ℕ} (hqm : ¬ 17 ∣ m) (hm0 : 154077 ∣ m) (ha : 1 ≤ a) (hA : 2619309 ≤ m * 17 ^ a)
    (hP : PP (m * 17 ^ a)) (hr : 1899 * (m * 17 ^ a) ≤ 1000 * ∑ d ∈ (m * 17 ^ a).divisors, d) :
    PP (m * 17 ^ (a + 1)) ∧ 1899 * (m * 17 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 17 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := 𝒺 (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 17) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 17 k
  have k1 : (∑ d ∈ m.divisors, d) * (17 + 1) ≤ ∑ d ∈ (m * 17 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact 𝒠 _ (by omega)
  have hσN : ∑ d ∈ (m * 17 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 17 * ∑ d ∈ (m * 17 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 17 ^ (k + 1 + 1) = 17 * (m * 17 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 21 ≤ s → s ≤ 21 + 17 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run17 s h1 h2
    exact ⟨U, hU.trans (𝒳 hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run23 : ∀ s, 27 ≤ s → s ≤ 27 + 23 - 1 → ∃ U ⊆ (113883 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [33, 29, 21, 17, 11, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp23 {m a : ℕ} (hqm : ¬ 23 ∣ m) (hm0 : 113883 ∣ m) (ha : 1 ≤ a) (hA : 2619309 ≤ m * 23 ^ a)
    (hP : PP (m * 23 ^ a)) (hr : 1899 * (m * 23 ^ a) ≤ 1000 * ∑ d ∈ (m * 23 ^ a).divisors, d) :
    PP (m * 23 ^ (a + 1)) ∧ 1899 * (m * 23 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 23 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := 𝒺 (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 23) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 23 k
  have k1 : (∑ d ∈ m.divisors, d) * (23 + 1) ≤ ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact 𝒠 _ (by omega)
  have hσN : ∑ d ∈ (m * 23 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 23 * ∑ d ∈ (m * 23 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 23 ^ (k + 1 + 1) = 23 * (m * 23 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 27 ≤ s → s ≤ 27 + 23 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run23 s h1 h2
    exact ⟨U, hU.trans (𝒳 hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma run29 : ∀ s, 17 ≤ s → s ≤ 17 + 29 - 1 → ∃ U ⊆ (90321 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [23, 21, 17, 11, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp29 {m a : ℕ} (hqm : ¬ 29 ∣ m) (hm0 : 90321 ∣ m) (ha : 1 ≤ a) (hA : 2619309 ≤ m * 29 ^ a)
    (hP : PP (m * 29 ^ a)) (hr : 1899 * (m * 29 ^ a) ≤ 1000 * ∑ d ∈ (m * 29 ^ a).divisors, d) :
    PP (m * 29 ^ (a + 1)) ∧ 1899 * (m * 29 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 29 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := 𝒺 (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 29) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 29 k
  have k1 : (∑ d ∈ m.divisors, d) * (29 + 1) ≤ ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact 𝒠 _ (by omega)
  have hσN : ∑ d ∈ (m * 29 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 29 * ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 29 ^ (k + 1 + 1) = 29 * (m * 29 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 17 ≤ s → s ≤ 17 + 29 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run29 s h1 h2
    exact ⟨U, hU.trans (𝒳 hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega


private lemma ppS0 : PP (PF 1 1 1 1 1) ∧ 1899 * PF 1 1 1 1 1 ≤ 1000 * ∑ d ∈ (PF 1 1 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 1 1 1 1 1) (fs := [(3, 1), (7, 1), (11, 1), (17, 1), (23, 1), (29, 1)]) (by decide +kernel)

private lemma ppS1 {b1 : ℕ} (hb1 : 1 ≤ b1) : PP (PF b1 1 1 1 1) ∧ 1899 * PF b1 1 1 1 1 ≤ 1000 * ∑ d ∈ (PF b1 1 1 1 1).divisors, d := by
  induction b1, hb1 using 𝒾 with
  | base => exact ppS0 
  | succ n hn ih =>
    have e1 : ∀ x, PF x 1 1 1 1 = (3 ^ 1 * 11 ^ 1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1) * 7 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 374187 ∣ 3 ^ 1 * 11 ^ 1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1 := by norm_num
    have hA : 2619309 ≤ (3 ^ 1 * 11 ^ 1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1) * 7 ^ n := by rw [← e1]; exact P0_le hn (le_refl _) (le_refl _) (le_refl _) (le_refl _)
    exact bp7 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 11 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 17 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 7 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b1 b2 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) : PP (PF b1 b2 1 1 1) ∧ 1899 * PF b1 b2 1 1 1 ≤ 1000 * ∑ d ∈ (PF b1 b2 1 1 1).divisors, d := by
  induction b2, hb2 using 𝒾 with
  | base => exact ppS1 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 x 1 1 1 = (3 ^ 1 * 7 ^ b1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1) * 11 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 238119 ∣ 3 ^ 1 * 7 ^ b1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1 := by
      rw [show (238119 : ℕ) = 3 ^ 1 * 7 ^ 1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (dvd_refl _)) (dvd_refl _)) (dvd_refl _))
    have hA : 2619309 ≤ (3 ^ 1 * 7 ^ b1 * 17 ^ 1 * 23 ^ 1 * 29 ^ 1) * 11 ^ n := by rw [← e1]; exact P0_le hb1 hn (le_refl _) (le_refl _) (le_refl _)
    exact bp11 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 17 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 11 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b1 b2 b3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) : PP (PF b1 b2 b3 1 1) ∧ 1899 * PF b1 b2 b3 1 1 ≤ 1000 * ∑ d ∈ (PF b1 b2 b3 1 1).divisors, d := by
  induction b3, hb3 using 𝒾 with
  | base => exact ppS2 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 b2 x 1 1 = (3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 23 ^ 1 * 29 ^ 1) * 17 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 154077 ∣ 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 23 ^ 1 * 29 ^ 1 := by
      rw [show (154077 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 23 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (dvd_refl _)) (dvd_refl _))
    have hA : 2619309 ≤ (3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 23 ^ 1 * 29 ^ 1) * 17 ^ n := by rw [← e1]; exact P0_le hb1 hb2 hn (le_refl _) (le_refl _)
    exact bp17 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 11 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 23 ^ 1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 17 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b1 b2 b3 b4 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) : PP (PF b1 b2 b3 b4 1) ∧ 1899 * PF b1 b2 b3 b4 1 ≤ 1000 * ∑ d ∈ (PF b1 b2 b3 b4 1).divisors, d := by
  induction b4, hb4 using 𝒾 with
  | base => exact ppS3 hb1 hb2 hb3
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 b2 b3 x 1 = (3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 29 ^ 1) * 23 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 113883 ∣ 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 29 ^ 1 := by
      rw [show (113883 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 17 ^ 1 * 29 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 17 hb3)) (dvd_refl _))
    have hA : 2619309 ≤ (3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 29 ^ 1) * 23 ^ n := by rw [← e1]; exact P0_le hb1 hb2 hb3 hn (le_refl _)
    exact bp23 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 11 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 17 ^ b3)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 23 ∣ 29 ^ 1)) hd (by omega) hA ih.1 ih.2

private lemma ppS5 {b1 b2 b3 b4 b5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) : PP (PF b1 b2 b3 b4 b5) ∧ 1899 * PF b1 b2 b3 b4 b5 ≤ 1000 * ∑ d ∈ (PF b1 b2 b3 b4 b5).divisors, d := by
  induction b5, hb5 using 𝒾 with
  | base => exact ppS4 hb1 hb2 hb3 hb4
  | succ n hn ih =>
    have e1 : ∀ x, PF b1 b2 b3 b4 x = (3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 23 ^ b4) * 29 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 90321 ∣ 3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 23 ^ b4 := by
      rw [show (90321 : ℕ) = 3 ^ 1 * 7 ^ 1 * 11 ^ 1 * 17 ^ 1 * 23 ^ 1 by norm_num]
      exact (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 11 hb2)) (pow_dvd_pow 17 hb3)) (pow_dvd_pow 23 hb4))
    have hA : 2619309 ≤ (3 ^ 1 * 7 ^ b1 * 11 ^ b2 * 17 ^ b3 * 23 ^ b4) * 29 ^ n := by rw [← e1]; exact P0_le hb1 hb2 hb3 hb4 hn
    exact bp29 (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 3 ^ 1) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 7 ^ b1)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 11 ^ b2)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 17 ^ b3)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num) : ¬ 29 ∣ 23 ^ b4)) hd (by omega) hA ih.1 ih.2

private lemma qs_split {b1 b2 b3 b4 b5 : ℕ} (lo a c : ℕ) (h1 : qsR b1 b2 b3 b4 b5 lo a = true) (h2 : qsR b1 b2 b3 b4 b5 (lo + 2 * a) c = true) : qsR b1 b2 b3 b4 b5 lo (a + c) = true := by
  unfold qsR at *
  rw [← 𝔆, 𝔑, h1, h2, 𝒯]

private lemma caseOK_of {b1 b2 b3 b4 b5 q e : ℕ} (h : gBB 1 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 b5 * q ^ e)) (SF b1 b2 b3 b4 b5 * sigmaPE q e) (PF b1 b2 b3 b4 b5 * q ^ e) = true) : caseOK b1 b2 b3 b4 b5 q e = true := by
  unfold caseOK
  simp only [h, 𝓎, 𝓡]

private def X0 : PLift (boxOK 1 1 1 1 1 = true) := ⟨box_of (qs_cutA 10 (by decide +kernel) (by decide +kernel))⟩
private def X1 : PLift (boxOK 1 1 1 1 2 = true) := ⟨box_of (qs_cutA 10 (by decide +kernel) (by decide +kernel))⟩
private def X2 : PLift (boxOK 1 1 1 1 3 = true) := ⟨box_of (qs_cutA 10 (by decide +kernel) (by decide +kernel))⟩
private def X3 : PLift (boxOK 1 1 1 1 4 = true) := ⟨box_of (qs_cutA 10 (by decide +kernel) (by decide +kernel))⟩
private def X4 : PLift (boxOK 1 1 1 1 5 = true) := ⟨box_of (qs_cutA 10 (by decide +kernel) (by decide +kernel))⟩
private def X5 : PLift (boxOK 1 1 1 1 6 = true) := ⟨box_of (qs_cutA 10 (by decide +kernel) (by decide +kernel))⟩
private def X6 : PLift (boxOK 1 1 1 1 7 = true) := ⟨box_of (qs_cutA 10 (by decide +kernel) (by decide +kernel))⟩
private def X7 : PLift (boxOK 1 1 1 2 1 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X8 : PLift (boxOK 1 1 1 2 2 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X9 : PLift (boxOK 1 1 1 2 3 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X10 : PLift (boxOK 1 1 1 2 4 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X11 : PLift (boxOK 1 1 1 2 5 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X12 : PLift (boxOK 1 1 1 2 6 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X13 : PLift (boxOK 1 1 1 3 1 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X14 : PLift (boxOK 1 1 1 3 2 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X15 : PLift (boxOK 1 1 1 3 3 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X16 : PLift (boxOK 1 1 1 3 4 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X17 : PLift (boxOK 1 1 1 3 5 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X18 : PLift (boxOK 1 1 1 4 1 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X19 : PLift (boxOK 1 1 1 4 2 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X20 : PLift (boxOK 1 1 1 4 3 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X21 : PLift (boxOK 1 1 1 4 4 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X22 : PLift (boxOK 1 1 1 5 1 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X23 : PLift (boxOK 1 1 1 5 2 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X24 : PLift (boxOK 1 1 1 5 3 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X25 : PLift (boxOK 1 1 1 6 1 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X26 : PLift (boxOK 1 1 1 6 2 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X27 : PLift (boxOK 1 1 1 6 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X28 : PLift (boxOK 1 1 1 7 1 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X29 : PLift (boxOK 1 1 1 7 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X30 : PLift (boxOK 1 1 1 8 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X31 : PLift (boxOK 1 1 2 1 1 = true) := ⟨box_of (qs_cutA 11 (by decide +kernel) (by decide +kernel))⟩
private def X32 : PLift (boxOK 1 1 2 1 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X33 : PLift (boxOK 1 1 2 1 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X34 : PLift (boxOK 1 1 2 1 4 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X35 : PLift (boxOK 1 1 2 1 5 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X36 : PLift (boxOK 1 1 2 1 6 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X37 : PLift (boxOK 1 1 2 2 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X38 : PLift (boxOK 1 1 2 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X39 : PLift (boxOK 1 1 2 2 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X40 : PLift (boxOK 1 1 2 2 4 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X41 : PLift (boxOK 1 1 2 2 5 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X42 : PLift (boxOK 1 1 2 3 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X43 : PLift (boxOK 1 1 2 3 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X44 : PLift (boxOK 1 1 2 3 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X45 : PLift (boxOK 1 1 2 3 4 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X46 : PLift (boxOK 1 1 2 4 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X47 : PLift (boxOK 1 1 2 4 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X48 : PLift (boxOK 1 1 2 4 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X49 : PLift (boxOK 1 1 2 4 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X50 : PLift (boxOK 1 1 2 5 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X51 : PLift (boxOK 1 1 2 5 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X52 : PLift (boxOK 1 1 2 5 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X53 : PLift (boxOK 1 1 2 6 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X54 : PLift (boxOK 1 1 2 6 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X55 : PLift (boxOK 1 1 2 7 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X56 : PLift (boxOK 1 1 3 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X57 : PLift (boxOK 1 1 3 1 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X58 : PLift (boxOK 1 1 3 1 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X59 : PLift (boxOK 1 1 3 1 4 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X60 : PLift (boxOK 1 1 3 1 5 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X61 : PLift (boxOK 1 1 3 2 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X62 : PLift (boxOK 1 1 3 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X63 : PLift (boxOK 1 1 3 2 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X64 : PLift (boxOK 1 1 3 2 4 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X65 : PLift (boxOK 1 1 3 2 5 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X66 : PLift (boxOK 1 1 3 3 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X67 : PLift (boxOK 1 1 3 3 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X68 : PLift (boxOK 1 1 3 3 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X69 : PLift (boxOK 1 1 3 3 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X70 : PLift (boxOK 1 1 3 4 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X71 : PLift (boxOK 1 1 3 4 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X72 : PLift (boxOK 1 1 3 4 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X73 : PLift (boxOK 1 1 3 5 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X74 : PLift (boxOK 1 1 3 5 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X75 : PLift (boxOK 1 1 3 6 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X76 : PLift (boxOK 1 1 4 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X77 : PLift (boxOK 1 1 4 1 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X78 : PLift (boxOK 1 1 4 1 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X79 : PLift (boxOK 1 1 4 1 4 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X80 : PLift (boxOK 1 1 4 1 5 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X81 : PLift (boxOK 1 1 4 2 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X82 : PLift (boxOK 1 1 4 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X83 : PLift (boxOK 1 1 4 2 3 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X84 : PLift (boxOK 1 1 4 2 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X85 : PLift (boxOK 1 1 4 3 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X86 : PLift (boxOK 1 1 4 3 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X87 : PLift (boxOK 1 1 4 3 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X88 : PLift (boxOK 1 1 4 4 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X89 : PLift (boxOK 1 1 4 4 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X90 : PLift (boxOK 1 1 4 5 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X91 : PLift (boxOK 1 1 5 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X92 : PLift (boxOK 1 1 5 1 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X93 : PLift (boxOK 1 1 5 1 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X94 : PLift (boxOK 1 1 5 1 4 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X95 : PLift (boxOK 1 1 5 2 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X96 : PLift (boxOK 1 1 5 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X97 : PLift (boxOK 1 1 5 2 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X98 : PLift (boxOK 1 1 5 3 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X99 : PLift (boxOK 1 1 5 3 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X100 : PLift (boxOK 1 1 5 4 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X101 : PLift (boxOK 1 1 6 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X102 : PLift (boxOK 1 1 6 1 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X103 : PLift (boxOK 1 1 6 1 3 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X104 : PLift (boxOK 1 1 6 2 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X105 : PLift (boxOK 1 1 6 2 2 = true) := ⟨box_of (qs_cutA 14 (by decide +kernel) (by decide +kernel))⟩
private def X106 : PLift (boxOK 1 1 6 3 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X107 : PLift (boxOK 1 1 7 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X108 : PLift (boxOK 1 1 7 1 2 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X109 : PLift (boxOK 1 1 7 2 1 = true) := ⟨box_of (qs_cutA 13 (by decide +kernel) (by decide +kernel))⟩
private def X110 : PLift (boxOK 1 1 8 1 1 = true) := ⟨box_of (qs_cutA 12 (by decide +kernel) (by decide +kernel))⟩
private def X111 : PLift (boxOK 1 2 1 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X112 : PLift (boxOK 1 2 1 1 2 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X113 : PLift (boxOK 1 2 1 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X114 : PLift (boxOK 1 2 1 1 4 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X115 : PLift (boxOK 1 2 1 1 5 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X116 : PLift (boxOK 1 2 1 1 6 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X117 : PLift (boxOK 1 2 1 2 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X118 : PLift (boxOK 1 2 1 2 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X119 : PLift (boxOK 1 2 1 2 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X120 : PLift (boxOK 1 2 1 2 4 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X121 : PLift (boxOK 1 2 1 2 5 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X122 : PLift (boxOK 1 2 1 2 6 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X123 : PLift (boxOK 1 2 1 3 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X124 : PLift (boxOK 1 2 1 3 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X125 : PLift (boxOK 1 2 1 3 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X126 : PLift (boxOK 1 2 1 3 4 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X127 : PLift (boxOK 1 2 1 3 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X128 : PLift (boxOK 1 2 1 4 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X129 : PLift (boxOK 1 2 1 4 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X130 : PLift (boxOK 1 2 1 4 3 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X131 : PLift (boxOK 1 2 1 4 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X132 : PLift (boxOK 1 2 1 5 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X133 : PLift (boxOK 1 2 1 5 2 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X134 : PLift (boxOK 1 2 1 5 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X135 : PLift (boxOK 1 2 1 6 1 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X136 : PLift (boxOK 1 2 1 6 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X137 : PLift (boxOK 1 2 1 7 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X138 : PLift (boxOK 1 2 2 1 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X139 : PLift (boxOK 1 2 2 1 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X140 : PLift (boxOK 1 2 2 1 3 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X141 : PLift (boxOK 1 2 2 1 4 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X142 : PLift (boxOK 1 2 2 1 5 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X143 : PLift (boxOK 1 2 2 1 6 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X144 : PLift (boxOK 1 2 2 2 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X145 : PLift (boxOK 1 2 2 2 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X146 : PLift (boxOK 1 2 2 2 3 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X147 : PLift (boxOK 1 2 2 2 4 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X148 : PLift (boxOK 1 2 2 2 5 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X149 : PLift (boxOK 1 2 2 3 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X150 : PLift (boxOK 1 2 2 3 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X151 : PLift (boxOK 1 2 2 3 3 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X152 : PLift (boxOK 1 2 2 3 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X153 : PLift (boxOK 1 2 2 4 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X154 : PLift (boxOK 1 2 2 4 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X155 : PLift (boxOK 1 2 2 4 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X156 : PLift (boxOK 1 2 2 5 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X157 : PLift (boxOK 1 2 2 5 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X158 : PLift (boxOK 1 2 2 6 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X159 : PLift (boxOK 1 2 3 1 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X160 : PLift (boxOK 1 2 3 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X161 : PLift (boxOK 1 2 3 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X162 : PLift (boxOK 1 2 3 1 4 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X163 : PLift (boxOK 1 2 3 1 5 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X164 : PLift (boxOK 1 2 3 2 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X165 : PLift (boxOK 1 2 3 2 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X166 : PLift (boxOK 1 2 3 2 3 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X167 : PLift (boxOK 1 2 3 2 4 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X168 : PLift (boxOK 1 2 3 3 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X169 : PLift (boxOK 1 2 3 3 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X170 : PLift (boxOK 1 2 3 3 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X171 : PLift (boxOK 1 2 3 4 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X172 : PLift (boxOK 1 2 3 4 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X173 : PLift (boxOK 1 2 3 5 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X174 : PLift (boxOK 1 2 4 1 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X175 : PLift (boxOK 1 2 4 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X176 : PLift (boxOK 1 2 4 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X177 : PLift (boxOK 1 2 4 1 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X178 : PLift (boxOK 1 2 4 2 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X179 : PLift (boxOK 1 2 4 2 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X180 : PLift (boxOK 1 2 4 2 3 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X181 : PLift (boxOK 1 2 4 3 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X182 : PLift (boxOK 1 2 4 3 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X183 : PLift (boxOK 1 2 4 4 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X184 : PLift (boxOK 1 2 5 1 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X185 : PLift (boxOK 1 2 5 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X186 : PLift (boxOK 1 2 5 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X187 : PLift (boxOK 1 2 5 2 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X188 : PLift (boxOK 1 2 5 2 2 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X189 : PLift (boxOK 1 2 5 3 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X190 : PLift (boxOK 1 2 6 1 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X191 : PLift (boxOK 1 2 6 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X192 : PLift (boxOK 1 2 6 2 1 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X193 : PLift (boxOK 1 2 7 1 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X194 : PLift (boxOK 1 2 8 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X195 : PLift (boxOK 1 3 1 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X196 : PLift (boxOK 1 3 1 1 2 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X197 : PLift (boxOK 1 3 1 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X198 : PLift (boxOK 1 3 1 1 4 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X199 : PLift (boxOK 1 3 1 1 5 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X200 : PLift (boxOK 1 3 1 1 6 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X201 : PLift (boxOK 1 3 1 2 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X202 : PLift (boxOK 1 3 1 2 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X203 : PLift (boxOK 1 3 1 2 3 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X204 : PLift (boxOK 1 3 1 2 4 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X205 : PLift (boxOK 1 3 1 2 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X206 : PLift (boxOK 1 3 1 3 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X207 : PLift (boxOK 1 3 1 3 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X208 : PLift (boxOK 1 3 1 3 3 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X209 : PLift (boxOK 1 3 1 3 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X210 : PLift (boxOK 1 3 1 4 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X211 : PLift (boxOK 1 3 1 4 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X212 : PLift (boxOK 1 3 1 4 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X213 : PLift (boxOK 1 3 1 5 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X214 : PLift (boxOK 1 3 1 5 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X215 : PLift (boxOK 1 3 1 6 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X216 : PLift (boxOK 1 3 2 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X217 : PLift (boxOK 1 3 2 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X218 : PLift (boxOK 1 3 2 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X219 : PLift (boxOK 1 3 2 1 4 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X220 : PLift (boxOK 1 3 2 1 5 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X221 : PLift (boxOK 1 3 2 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X222 : PLift (boxOK 1 3 2 2 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X223 : PLift (boxOK 1 3 2 2 3 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X224 : PLift (boxOK 1 3 2 2 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X225 : PLift (boxOK 1 3 2 3 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X226 : PLift (boxOK 1 3 2 3 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X227 : PLift (boxOK 1 3 2 3 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X228 : PLift (boxOK 1 3 2 4 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X229 : PLift (boxOK 1 3 2 4 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X230 : PLift (boxOK 1 3 2 5 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X231 : PLift (boxOK 1 3 3 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X232 : PLift (boxOK 1 3 3 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X233 : PLift (boxOK 1 3 3 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X234 : PLift (boxOK 1 3 3 1 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X235 : PLift (boxOK 1 3 3 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X236 : PLift (boxOK 1 3 3 2 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X237 : PLift (boxOK 1 3 3 2 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X238 : PLift (boxOK 1 3 3 3 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X239 : PLift (boxOK 1 3 3 3 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X240 : PLift (boxOK 1 3 3 4 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X241 : PLift (boxOK 1 3 4 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X242 : PLift (boxOK 1 3 4 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X243 : PLift (boxOK 1 3 4 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X244 : PLift (boxOK 1 3 4 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X245 : PLift (boxOK 1 3 4 2 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X246 : PLift (boxOK 1 3 4 3 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X247 : PLift (boxOK 1 3 5 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X248 : PLift (boxOK 1 3 5 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X249 : PLift (boxOK 1 3 5 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X250 : PLift (boxOK 1 3 5 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X251 : PLift (boxOK 1 3 6 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X252 : PLift (boxOK 1 3 6 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X253 : PLift (boxOK 1 3 6 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X254 : PLift (boxOK 1 3 7 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X255 : PLift (boxOK 1 4 1 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X256 : PLift (boxOK 1 4 1 1 2 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X257 : PLift (boxOK 1 4 1 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X258 : PLift (boxOK 1 4 1 1 4 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X259 : PLift (boxOK 1 4 1 1 5 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X260 : PLift (boxOK 1 4 1 2 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X261 : PLift (boxOK 1 4 1 2 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X262 : PLift (boxOK 1 4 1 2 3 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X263 : PLift (boxOK 1 4 1 2 4 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X264 : PLift (boxOK 1 4 1 3 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X265 : PLift (boxOK 1 4 1 3 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X266 : PLift (boxOK 1 4 1 3 3 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X267 : PLift (boxOK 1 4 1 4 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X268 : PLift (boxOK 1 4 1 4 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X269 : PLift (boxOK 1 4 1 5 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X270 : PLift (boxOK 1 4 2 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X271 : PLift (boxOK 1 4 2 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X272 : PLift (boxOK 1 4 2 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X273 : PLift (boxOK 1 4 2 1 4 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X274 : PLift (boxOK 1 4 2 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X275 : PLift (boxOK 1 4 2 2 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X276 : PLift (boxOK 1 4 2 2 3 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X277 : PLift (boxOK 1 4 2 3 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X278 : PLift (boxOK 1 4 2 3 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X279 : PLift (boxOK 1 4 2 4 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X280 : PLift (boxOK 1 4 3 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X281 : PLift (boxOK 1 4 3 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X282 : PLift (boxOK 1 4 3 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X283 : PLift (boxOK 1 4 3 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X284 : PLift (boxOK 1 4 3 2 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X285 : PLift (boxOK 1 4 3 3 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X286 : PLift (boxOK 1 4 3 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X287 : PLift (boxOK 1 4 4 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X288 : PLift (boxOK 1 4 4 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X289 : PLift (boxOK 1 4 4 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X290 : PLift (boxOK 1 4 4 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X291 : PLift (boxOK 1 4 4 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X292 : PLift (boxOK 1 4 4 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X293 : PLift (boxOK 1 4 5 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X294 : PLift (boxOK 1 4 5 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X295 : PLift (boxOK 1 4 5 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X296 : PLift (boxOK 1 4 6 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X297 : PLift (boxOK 1 5 1 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X298 : PLift (boxOK 1 5 1 1 2 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X299 : PLift (boxOK 1 5 1 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X300 : PLift (boxOK 1 5 1 1 4 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X301 : PLift (boxOK 1 5 1 2 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X302 : PLift (boxOK 1 5 1 2 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X303 : PLift (boxOK 1 5 1 2 3 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X304 : PLift (boxOK 1 5 1 3 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X305 : PLift (boxOK 1 5 1 3 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X306 : PLift (boxOK 1 5 1 4 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X307 : PLift (boxOK 1 5 1 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X308 : PLift (boxOK 1 5 1 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X309 : PLift (boxOK 1 5 2 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X310 : PLift (boxOK 1 5 2 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X311 : PLift (boxOK 1 5 2 1 3 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X312 : PLift (boxOK 1 5 2 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X313 : PLift (boxOK 1 5 2 2 2 = true) := ⟨box_of (qs_cutA 21 (by decide +kernel) (by decide +kernel))⟩
private def X314 : PLift (boxOK 1 5 2 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X315 : PLift (boxOK 1 5 2 3 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X316 : PLift (boxOK 1 5 2 3 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X317 : PLift (boxOK 1 5 2 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X318 : PLift (boxOK 1 5 3 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X319 : PLift (boxOK 1 5 3 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X320 : PLift (boxOK 1 5 3 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X321 : PLift (boxOK 1 5 3 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X322 : PLift (boxOK 1 5 3 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X323 : PLift (boxOK 1 5 3 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X324 : PLift (boxOK 1 5 4 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X325 : PLift (boxOK 1 5 4 1 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X326 : PLift (boxOK 1 5 4 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X327 : PLift (boxOK 1 5 5 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X328 : PLift (boxOK 1 6 1 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X329 : PLift (boxOK 1 6 1 1 2 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X330 : PLift (boxOK 1 6 1 1 3 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X331 : PLift (boxOK 1 6 1 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X332 : PLift (boxOK 1 6 1 2 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X333 : PLift (boxOK 1 6 1 2 2 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X334 : PLift (boxOK 1 6 1 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X335 : PLift (boxOK 1 6 1 3 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X336 : PLift (boxOK 1 6 1 3 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X337 : PLift (boxOK 1 6 1 4 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X338 : PLift (boxOK 1 6 2 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X339 : PLift (boxOK 1 6 2 1 2 = true) := ⟨box_of (qs_cutA 19 (by decide +kernel) (by decide +kernel))⟩
private def X340 : PLift (boxOK 1 6 2 1 3 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X341 : PLift (boxOK 1 6 2 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X342 : PLift (boxOK 1 6 2 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X343 : PLift (boxOK 1 6 2 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X344 : PLift (boxOK 1 6 3 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X345 : PLift (boxOK 1 6 3 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X346 : PLift (boxOK 1 6 3 2 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X347 : PLift (boxOK 1 6 4 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X348 : PLift (boxOK 1 7 1 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X349 : PLift (boxOK 1 7 1 1 2 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X350 : PLift (boxOK 1 7 1 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X351 : PLift (boxOK 1 7 1 2 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X352 : PLift (boxOK 1 7 1 2 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X353 : PLift (boxOK 1 7 1 3 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X354 : PLift (boxOK 1 7 2 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X355 : PLift (boxOK 1 7 2 1 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X356 : PLift (boxOK 1 7 2 2 1 = true) := ⟨box_of (qs_cutA 20 (by decide +kernel) (by decide +kernel))⟩
private def X357 : PLift (boxOK 1 7 3 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X358 : PLift (boxOK 1 8 1 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X359 : PLift (boxOK 1 8 1 1 2 = true) := ⟨box_of (qs_cutA 16 (by decide +kernel) (by decide +kernel))⟩
private def X360 : PLift (boxOK 1 8 1 2 1 = true) := ⟨box_of (qs_cutA 17 (by decide +kernel) (by decide +kernel))⟩
private def X361 : PLift (boxOK 1 8 2 1 1 = true) := ⟨box_of (qs_cutA 18 (by decide +kernel) (by decide +kernel))⟩
private def X362 : PLift (boxOK 1 9 1 1 1 = true) := ⟨box_of (qs_cutA 15 (by decide +kernel) (by decide +kernel))⟩
private def X363 : PLift (boxOK 1 9 1 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X364 : PLift (boxOK 1 9 2 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X365 : PLift (boxOK 1 10 1 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X366 : PLift (boxOK 2 1 1 1 1 = true) := ⟨box_of (qs_cutA 25 (by decide +kernel) (by decide +kernel))⟩
private def X367 : PLift (boxOK 2 1 1 1 2 = true) := ⟨box_of (qs_cutA 26 (by decide +kernel) (by decide +kernel))⟩
private def X368 : PLift (boxOK 2 1 1 1 3 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X369 : PLift (boxOK 2 1 1 1 4 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X370 : PLift (boxOK 2 1 1 1 5 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X371 : PLift (boxOK 2 1 1 1 6 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X372 : PLift (boxOK 2 1 1 1 7 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X373 : PLift (boxOK 2 1 1 2 1 = true) := ⟨box_of (qs_cutA 27 (by decide +kernel) (by decide +kernel))⟩
private def X374 : PLift (boxOK 2 1 1 2 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X375 : PLift (boxOK 2 1 1 2 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X376 : PLift (boxOK 2 1 1 2 4 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X377 : PLift (boxOK 2 1 1 2 5 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X378 : PLift (boxOK 2 1 1 2 6 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X379 : PLift (boxOK 2 1 1 3 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X380 : PLift (boxOK 2 1 1 3 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X381 : PLift (boxOK 2 1 1 3 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X382 : PLift (boxOK 2 1 1 3 4 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X383 : PLift (boxOK 2 1 1 3 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X384 : PLift (boxOK 2 1 1 4 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X385 : PLift (boxOK 2 1 1 4 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X386 : PLift (boxOK 2 1 1 4 3 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X387 : PLift (boxOK 2 1 1 4 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X388 : PLift (boxOK 2 1 1 5 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X389 : PLift (boxOK 2 1 1 5 2 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X390 : PLift (boxOK 2 1 1 5 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X391 : PLift (boxOK 2 1 1 6 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X392 : PLift (boxOK 2 1 1 6 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X393 : PLift (boxOK 2 1 1 7 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X394 : PLift (boxOK 2 1 2 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X395 : PLift (boxOK 2 1 2 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X396 : PLift (boxOK 2 1 2 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X397 : PLift (boxOK 2 1 2 1 4 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X398 : PLift (boxOK 2 1 2 1 5 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X399 : PLift (boxOK 2 1 2 1 6 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X400 : PLift (boxOK 2 1 2 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X401 : PLift (boxOK 2 1 2 2 2 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X402 : PLift (boxOK 2 1 2 2 3 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X403 : PLift (boxOK 2 1 2 2 4 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X404 : PLift (boxOK 2 1 2 2 5 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X405 : PLift (boxOK 2 1 2 3 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X406 : PLift (boxOK 2 1 2 3 2 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X407 : PLift (boxOK 2 1 2 3 3 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X408 : PLift (boxOK 2 1 2 3 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X409 : PLift (boxOK 2 1 2 4 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X410 : PLift (boxOK 2 1 2 4 2 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X411 : PLift (boxOK 2 1 2 4 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X412 : PLift (boxOK 2 1 2 5 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X413 : PLift (boxOK 2 1 2 5 2 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X414 : PLift (boxOK 2 1 2 6 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X415 : PLift (boxOK 2 1 3 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X416 : PLift (boxOK 2 1 3 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X417 : PLift (boxOK 2 1 3 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X418 : PLift (boxOK 2 1 3 1 4 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X419 : PLift (boxOK 2 1 3 1 5 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X420 : PLift (boxOK 2 1 3 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X421 : PLift (boxOK 2 1 3 2 2 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X422 : PLift (boxOK 2 1 3 2 3 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X423 : PLift (boxOK 2 1 3 2 4 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X424 : PLift (boxOK 2 1 3 3 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X425 : PLift (boxOK 2 1 3 3 2 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X426 : PLift (boxOK 2 1 3 3 3 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X427 : PLift (boxOK 2 1 3 4 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X428 : PLift (boxOK 2 1 3 4 2 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X429 : PLift (boxOK 2 1 3 5 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X430 : PLift (boxOK 2 1 4 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X431 : PLift (boxOK 2 1 4 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X432 : PLift (boxOK 2 1 4 1 3 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X433 : PLift (boxOK 2 1 4 1 4 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X434 : PLift (boxOK 2 1 4 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X435 : PLift (boxOK 2 1 4 2 2 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X436 : PLift (boxOK 2 1 4 2 3 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X437 : PLift (boxOK 2 1 4 3 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X438 : PLift (boxOK 2 1 4 3 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X439 : PLift (boxOK 2 1 4 4 1 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X440 : PLift (boxOK 2 1 5 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X441 : PLift (boxOK 2 1 5 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X442 : PLift (boxOK 2 1 5 1 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X443 : PLift (boxOK 2 1 5 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X444 : PLift (boxOK 2 1 5 2 2 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X445 : PLift (boxOK 2 1 5 3 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X446 : PLift (boxOK 2 1 6 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X447 : PLift (boxOK 2 1 6 1 2 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X448 : PLift (boxOK 2 1 6 2 1 = true) := ⟨box_of (qs_cutA 33 (by decide +kernel) (by decide +kernel))⟩
private def X449 : PLift (boxOK 2 1 6 3 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X450 : PLift (boxOK 2 1 7 1 1 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X451 : PLift (boxOK 2 1 7 1 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X452 : PLift (boxOK 2 1 7 2 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X453 : PLift (boxOK 2 1 8 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X454 : PLift (boxOK 2 2 1 1 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X455 : PLift (boxOK 2 2 1 1 2 = true) := ⟨box_of (qs_cutA 40 (by decide +kernel) (by decide +kernel))⟩
private def X456 : PLift (boxOK 2 2 1 1 3 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X457 : PLift (boxOK 2 2 1 1 4 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X458 : PLift (boxOK 2 2 1 1 5 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X459 : PLift (boxOK 2 2 1 1 6 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X460 : PLift (boxOK 2 2 1 2 1 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X461 : PLift (boxOK 2 2 1 2 2 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X462 : PLift (boxOK 2 2 1 2 3 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X463 : PLift (boxOK 2 2 1 2 4 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X464 : PLift (boxOK 2 2 1 2 5 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X465 : PLift (boxOK 2 2 1 3 1 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X466 : PLift (boxOK 2 2 1 3 2 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X467 : PLift (boxOK 2 2 1 3 3 = true) := ⟨box_of (qs_cutA 46 (by decide +kernel) (by decide +kernel))⟩
private def X468 : PLift (boxOK 2 2 1 3 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X469 : PLift (boxOK 2 2 1 4 1 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X470 : PLift (boxOK 2 2 1 4 2 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X471 : PLift (boxOK 2 2 1 4 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X472 : PLift (boxOK 2 2 1 5 1 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X473 : PLift (boxOK 2 2 1 5 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X474 : PLift (boxOK 2 2 1 6 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X475 : PLift (boxOK 2 2 2 1 1 = true) := ⟨box_of (qs_cutA 46 (by decide +kernel) (by decide +kernel))⟩
private def X476 : PLift (boxOK 2 2 2 1 2 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X477 : PLift (boxOK 2 2 2 1 3 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X478 : PLift (boxOK 2 2 2 1 4 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X479 : PLift (boxOK 2 2 2 1 5 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X480 : PLift (boxOK 2 2 2 2 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X481 : PLift (boxOK 2 2 2 2 2 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X482 : PLift (boxOK 2 2 2 2 3 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X483 : PLift (boxOK 2 2 2 2 4 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X484 : PLift (boxOK 2 2 2 3 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X485 : PLift (boxOK 2 2 2 3 2 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X486 : PLift (boxOK 2 2 2 3 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X487 : PLift (boxOK 2 2 2 4 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X488 : PLift (boxOK 2 2 2 4 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X489 : PLift (boxOK 2 2 2 5 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X490 : PLift (boxOK 2 2 3 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X491 : PLift (boxOK 2 2 3 1 2 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X492 : PLift (boxOK 2 2 3 1 3 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X493 : PLift (boxOK 2 2 3 1 4 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X494 : PLift (boxOK 2 2 3 2 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X495 : PLift (boxOK 2 2 3 2 2 = true) := ⟨box_of (qs_cutA 57 (by decide +kernel) (by decide +kernel))⟩
private def X496 : PLift (boxOK 2 2 3 2 3 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X497 : PLift (boxOK 2 2 3 3 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X498 : PLift (boxOK 2 2 3 3 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X499 : PLift (boxOK 2 2 3 4 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X500 : PLift (boxOK 2 2 4 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X501 : PLift (boxOK 2 2 4 1 2 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X502 : PLift (boxOK 2 2 4 1 3 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X503 : PLift (boxOK 2 2 4 2 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X504 : PLift (boxOK 2 2 4 2 2 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X505 : PLift (boxOK 2 2 4 3 1 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X506 : PLift (boxOK 2 2 4 4 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X507 : PLift (boxOK 2 2 5 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X508 : PLift (boxOK 2 2 5 1 2 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X509 : PLift (boxOK 2 2 5 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X510 : PLift (boxOK 2 2 5 2 1 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X511 : PLift (boxOK 2 2 5 2 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X512 : PLift (boxOK 2 2 5 3 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X513 : PLift (boxOK 2 2 6 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X514 : PLift (boxOK 2 2 6 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X515 : PLift (boxOK 2 2 6 2 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X516 : PLift (boxOK 2 2 7 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X517 : PLift (boxOK 2 3 1 1 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X518 : PLift (boxOK 2 3 1 1 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X519 : PLift (boxOK 2 3 1 1 3 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X520 : PLift (boxOK 2 3 1 1 4 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X521 : PLift (boxOK 2 3 1 1 5 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X522 : PLift (boxOK 2 3 1 2 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X523 : PLift (boxOK 2 3 1 2 2 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X524 : PLift (boxOK 2 3 1 2 3 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X525 : PLift (boxOK 2 3 1 2 4 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X526 : PLift (boxOK 2 3 1 3 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X527 : PLift (boxOK 2 3 1 3 2 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X528 : PLift (boxOK 2 3 1 3 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X529 : PLift (boxOK 2 3 1 4 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X530 : PLift (boxOK 2 3 1 4 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X531 : PLift (boxOK 2 3 1 5 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X532 : PLift (boxOK 2 3 1 6 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X533 : PLift (boxOK 2 3 2 1 1 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X534 : PLift (boxOK 2 3 2 1 2 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X535 : PLift (boxOK 2 3 2 1 3 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X536 : PLift (boxOK 2 3 2 1 4 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X537 : PLift (boxOK 2 3 2 2 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X538 : PLift (boxOK 2 3 2 2 2 = true) := ⟨box_of (qs_cutA 59 (by decide +kernel) (by decide +kernel))⟩
private def X539 : PLift (boxOK 2 3 2 2 3 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X540 : PLift (boxOK 2 3 2 3 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X541 : PLift (boxOK 2 3 2 3 2 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X542 : PLift (boxOK 2 3 2 4 1 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X543 : PLift (boxOK 2 3 2 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X544 : PLift (boxOK 2 3 2 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X545 : PLift (boxOK 2 3 3 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X546 : PLift (boxOK 2 3 3 1 2 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X547 : PLift (boxOK 2 3 3 1 3 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X548 : PLift (boxOK 2 3 3 2 1 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X549 : PLift (boxOK 2 3 3 2 2 = true) := ⟨box_of (qs_cut 46 (by decide +kernel) (by decide +kernel))⟩
private def X550 : PLift (boxOK 2 3 3 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X551 : PLift (boxOK 2 3 3 3 1 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X552 : PLift (boxOK 2 3 3 3 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X553 : PLift (boxOK 2 3 3 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X554 : PLift (boxOK 2 3 4 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X555 : PLift (boxOK 2 3 4 1 2 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X556 : PLift (boxOK 2 3 4 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X557 : PLift (boxOK 2 3 4 2 1 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X558 : PLift (boxOK 2 3 4 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X559 : PLift (boxOK 2 3 4 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X560 : PLift (boxOK 2 3 5 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X561 : PLift (boxOK 2 3 5 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X562 : PLift (boxOK 2 3 5 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X563 : PLift (boxOK 2 3 6 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X564 : PLift (boxOK 2 4 1 1 1 = true) := ⟨box_of (qs_cutA 40 (by decide +kernel) (by decide +kernel))⟩
private def X565 : PLift (boxOK 2 4 1 1 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X566 : PLift (boxOK 2 4 1 1 3 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X567 : PLift (boxOK 2 4 1 1 4 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X568 : PLift (boxOK 2 4 1 2 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X569 : PLift (boxOK 2 4 1 2 2 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X570 : PLift (boxOK 2 4 1 2 3 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X571 : PLift (boxOK 2 4 1 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X572 : PLift (boxOK 2 4 1 3 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X573 : PLift (boxOK 2 4 1 3 2 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X574 : PLift (boxOK 2 4 1 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X575 : PLift (boxOK 2 4 1 4 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X576 : PLift (boxOK 2 4 1 4 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X577 : PLift (boxOK 2 4 1 5 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X578 : PLift (boxOK 2 4 2 1 1 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X579 : PLift (boxOK 2 4 2 1 2 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X580 : PLift (boxOK 2 4 2 1 3 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X581 : PLift (boxOK 2 4 2 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X582 : PLift (boxOK 2 4 2 2 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X583 : PLift (boxOK 2 4 2 2 2 = true) := ⟨box_of (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X584 : PLift (boxOK 2 4 2 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X585 : PLift (boxOK 2 4 2 3 1 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X586 : PLift (boxOK 2 4 2 3 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X587 : PLift (boxOK 2 4 2 4 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X588 : PLift (boxOK 2 4 3 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X589 : PLift (boxOK 2 4 3 1 2 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X590 : PLift (boxOK 2 4 3 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X591 : PLift (boxOK 2 4 3 2 1 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X592 : PLift (boxOK 2 4 3 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X593 : PLift (boxOK 2 4 3 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X594 : PLift (boxOK 2 4 4 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X595 : PLift (boxOK 2 4 4 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X596 : PLift (boxOK 2 4 4 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X597 : PLift (boxOK 2 4 5 1 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X598 : PLift (boxOK 2 5 1 1 1 = true) := ⟨box_of (qs_cutA 40 (by decide +kernel) (by decide +kernel))⟩
private def X599 : PLift (boxOK 2 5 1 1 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X600 : PLift (boxOK 2 5 1 1 3 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X601 : PLift (boxOK 2 5 1 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X602 : PLift (boxOK 2 5 1 2 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X603 : PLift (boxOK 2 5 1 2 2 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X604 : PLift (boxOK 2 5 1 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X605 : PLift (boxOK 2 5 1 3 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X606 : PLift (boxOK 2 5 1 3 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X607 : PLift (boxOK 2 5 1 4 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X608 : PLift (boxOK 2 5 2 1 1 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X609 : PLift (boxOK 2 5 2 1 2 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X610 : PLift (boxOK 2 5 2 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X611 : PLift (boxOK 2 5 2 2 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X612 : PLift (boxOK 2 5 2 2 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X613 : PLift (boxOK 2 5 2 3 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X614 : PLift (boxOK 2 5 3 1 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X615 : PLift (boxOK 2 5 3 1 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X616 : PLift (boxOK 2 5 3 2 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X617 : PLift (boxOK 2 5 4 1 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X618 : PLift (boxOK 2 6 1 1 1 = true) := ⟨box_of (qs_cutA 40 (by decide +kernel) (by decide +kernel))⟩
private def X619 : PLift (boxOK 2 6 1 1 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X620 : PLift (boxOK 2 6 1 1 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X621 : PLift (boxOK 2 6 1 2 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X622 : PLift (boxOK 2 6 1 2 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X623 : PLift (boxOK 2 6 1 3 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X624 : PLift (boxOK 2 6 2 1 1 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X625 : PLift (boxOK 2 6 2 1 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X626 : PLift (boxOK 2 6 2 2 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X627 : PLift (boxOK 2 6 3 1 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X628 : PLift (boxOK 2 6 4 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X629 : PLift (boxOK 2 7 1 1 1 = true) := ⟨box_of (qs_cutA 40 (by decide +kernel) (by decide +kernel))⟩
private def X630 : PLift (boxOK 2 7 1 1 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X631 : PLift (boxOK 2 7 1 2 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X632 : PLift (boxOK 2 7 2 1 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X633 : PLift (boxOK 2 7 2 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X634 : PLift (boxOK 2 7 3 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X635 : PLift (boxOK 2 8 1 1 1 = true) := ⟨box_of (qs_cutA 40 (by decide +kernel) (by decide +kernel))⟩
private def X636 : PLift (boxOK 2 8 1 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X637 : PLift (boxOK 2 8 1 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X638 : PLift (boxOK 2 8 2 1 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X639 : PLift (boxOK 2 9 1 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X640 : PLift (boxOK 3 1 1 1 1 = true) := ⟨box_of (qs_cutA 28 (by decide +kernel) (by decide +kernel))⟩
private def X641 : PLift (boxOK 3 1 1 1 2 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X642 : PLift (boxOK 3 1 1 1 3 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X643 : PLift (boxOK 3 1 1 1 4 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X644 : PLift (boxOK 3 1 1 1 5 = true) := ⟨box_of (qs_cutA 30 (by decide +kernel) (by decide +kernel))⟩
private def X645 : PLift (boxOK 3 1 1 1 6 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X646 : PLift (boxOK 3 1 1 2 1 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X647 : PLift (boxOK 3 1 1 2 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X648 : PLift (boxOK 3 1 1 2 3 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X649 : PLift (boxOK 3 1 1 2 4 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X650 : PLift (boxOK 3 1 1 2 5 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X651 : PLift (boxOK 3 1 1 3 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X652 : PLift (boxOK 3 1 1 3 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X653 : PLift (boxOK 3 1 1 3 3 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X654 : PLift (boxOK 3 1 1 3 4 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X655 : PLift (boxOK 3 1 1 4 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X656 : PLift (boxOK 3 1 1 4 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X657 : PLift (boxOK 3 1 1 4 3 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X658 : PLift (boxOK 3 1 1 5 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X659 : PLift (boxOK 3 1 1 5 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X660 : PLift (boxOK 3 1 1 6 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X661 : PLift (boxOK 3 1 2 1 1 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X662 : PLift (boxOK 3 1 2 1 2 = true) := ⟨box_of (qs_cutA 36 (by decide +kernel) (by decide +kernel))⟩
private def X663 : PLift (boxOK 3 1 2 1 3 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X664 : PLift (boxOK 3 1 2 1 4 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X665 : PLift (boxOK 3 1 2 1 5 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X666 : PLift (boxOK 3 1 2 2 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X667 : PLift (boxOK 3 1 2 2 2 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X668 : PLift (boxOK 3 1 2 2 3 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X669 : PLift (boxOK 3 1 2 2 4 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X670 : PLift (boxOK 3 1 2 3 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X671 : PLift (boxOK 3 1 2 3 2 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X672 : PLift (boxOK 3 1 2 3 3 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X673 : PLift (boxOK 3 1 2 4 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X674 : PLift (boxOK 3 1 2 4 2 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X675 : PLift (boxOK 3 1 2 5 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X676 : PLift (boxOK 3 1 2 6 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X677 : PLift (boxOK 3 1 3 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X678 : PLift (boxOK 3 1 3 1 2 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X679 : PLift (boxOK 3 1 3 1 3 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X680 : PLift (boxOK 3 1 3 1 4 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X681 : PLift (boxOK 3 1 3 2 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X682 : PLift (boxOK 3 1 3 2 2 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X683 : PLift (boxOK 3 1 3 2 3 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X684 : PLift (boxOK 3 1 3 3 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X685 : PLift (boxOK 3 1 3 3 2 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X686 : PLift (boxOK 3 1 3 4 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X687 : PLift (boxOK 3 1 3 4 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X688 : PLift (boxOK 3 1 3 5 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X689 : PLift (boxOK 3 1 4 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X690 : PLift (boxOK 3 1 4 1 2 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X691 : PLift (boxOK 3 1 4 1 3 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X692 : PLift (boxOK 3 1 4 2 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X693 : PLift (boxOK 3 1 4 2 2 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X694 : PLift (boxOK 3 1 4 2 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X695 : PLift (boxOK 3 1 4 3 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X696 : PLift (boxOK 3 1 4 3 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X697 : PLift (boxOK 3 1 4 4 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X698 : PLift (boxOK 3 1 5 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X699 : PLift (boxOK 3 1 5 1 2 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X700 : PLift (boxOK 3 1 5 1 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X701 : PLift (boxOK 3 1 5 2 1 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X702 : PLift (boxOK 3 1 5 2 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X703 : PLift (boxOK 3 1 5 3 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X704 : PLift (boxOK 3 1 6 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X705 : PLift (boxOK 3 1 6 1 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X706 : PLift (boxOK 3 1 6 2 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X707 : PLift (boxOK 3 1 7 1 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X708 : PLift (boxOK 3 2 1 1 1 = true) := ⟨box_of (qs_cutA 44 (by decide +kernel) (by decide +kernel))⟩
private def X709 : PLift (boxOK 3 2 1 1 2 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X710 : PLift (boxOK 3 2 1 1 3 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X711 : PLift (boxOK 3 2 1 1 4 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X712 : PLift (boxOK 3 2 1 1 5 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X713 : PLift (boxOK 3 2 1 2 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X714 : PLift (boxOK 3 2 1 2 2 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X715 : PLift (boxOK 3 2 1 2 3 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X716 : PLift (boxOK 3 2 1 2 4 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X717 : PLift (boxOK 3 2 1 3 1 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X718 : PLift (boxOK 3 2 1 3 2 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X719 : PLift (boxOK 3 2 1 3 3 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X720 : PLift (boxOK 3 2 1 4 1 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X721 : PLift (boxOK 3 2 1 4 2 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X722 : PLift (boxOK 3 2 1 4 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X723 : PLift (boxOK 3 2 1 5 1 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X724 : PLift (boxOK 3 2 1 5 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X725 : PLift (boxOK 3 2 1 6 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X726 : PLift (boxOK 3 2 2 1 1 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X727 : PLift (boxOK 3 2 2 1 2 = true) := ⟨box_of (qs_cutA 59 (by decide +kernel) (by decide +kernel))⟩
private def X728 : PLift (boxOK 3 2 2 1 3 = true) := ⟨box_of (qs_cutA 59 (by decide +kernel) (by decide +kernel))⟩
private def X729 : PLift (boxOK 3 2 2 1 4 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X730 : PLift (boxOK 3 2 2 2 1 = true) := ⟨box_of (qs_cutA 61 (by decide +kernel) (by decide +kernel))⟩
private def X731 : PLift (boxOK 3 2 2 2 2 = true) := ⟨box_of (qs_cutA 67 (by decide +kernel) (by decide +kernel))⟩
private def X732 : PLift (boxOK 3 2 2 2 3 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X733 : PLift (boxOK 3 2 2 2 4 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X734 : PLift (boxOK 3 2 2 3 1 = true) := ⟨box_of (qs_cutA 62 (by decide +kernel) (by decide +kernel))⟩
private def X735 : PLift (boxOK 3 2 2 3 2 = true) := ⟨box_of (qs_cut 50 (by decide +kernel) (by decide +kernel))⟩
private def X736 : PLift (boxOK 3 2 2 3 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X737 : PLift (boxOK 3 2 2 4 1 = true) := ⟨box_of (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X738 : PLift (boxOK 3 2 2 4 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X739 : PLift (boxOK 3 2 2 5 1 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X740 : PLift (boxOK 3 2 3 1 1 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X741 : PLift (boxOK 3 2 3 1 2 = true) := ⟨box_of (qs_cutA 59 (by decide +kernel) (by decide +kernel))⟩
private def X742 : PLift (boxOK 3 2 3 1 3 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X743 : PLift (boxOK 3 2 3 1 4 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X744 : PLift (boxOK 3 2 3 2 1 = true) := ⟨box_of (qs_cutA 62 (by decide +kernel) (by decide +kernel))⟩
private def X745 : PLift (boxOK 3 2 3 2 2 = true) := ⟨box_of (qs_cut 57 (by decide +kernel) (by decide +kernel))⟩
private def X746 : PLift (boxOK 3 2 3 2 3 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X747 : PLift (boxOK 3 2 3 3 1 = true) := ⟨box_of (qs_cut 63 (by decide +kernel) (by decide +kernel))⟩
private def X748 : PLift (boxOK 3 2 3 3 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X749 : PLift (boxOK 3 2 3 4 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X750 : PLift (boxOK 3 2 4 1 1 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X751 : PLift (boxOK 3 2 4 1 2 = true) := ⟨box_of (qs_cutA 59 (by decide +kernel) (by decide +kernel))⟩
private def X752 : PLift (boxOK 3 2 4 1 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X753 : PLift (boxOK 3 2 4 2 1 = true) := ⟨box_of (qs_cutA 62 (by decide +kernel) (by decide +kernel))⟩
private def X754 : PLift (boxOK 3 2 4 2 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X755 : PLift (boxOK 3 2 4 3 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X756 : PLift (boxOK 3 2 5 1 1 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X757 : PLift (boxOK 3 2 5 1 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X758 : PLift (boxOK 3 2 5 2 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X759 : PLift (boxOK 3 2 6 1 1 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X760 : PLift (boxOK 3 3 1 1 1 = true) := ⟨box_of (qs_cutA 46 (by decide +kernel) (by decide +kernel))⟩
private def X761 : PLift (boxOK 3 3 1 1 2 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X762 : PLift (boxOK 3 3 1 1 3 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X763 : PLift (boxOK 3 3 1 1 4 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X764 : PLift (boxOK 3 3 1 1 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X765 : PLift (boxOK 3 3 1 2 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X766 : PLift (boxOK 3 3 1 2 2 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X767 : PLift (boxOK 3 3 1 2 3 = true) := ⟨box_of (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X768 : PLift (boxOK 3 3 1 2 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X769 : PLift (boxOK 3 3 1 3 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X770 : PLift (boxOK 3 3 1 3 2 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X771 : PLift (boxOK 3 3 1 3 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X772 : PLift (boxOK 3 3 1 4 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X773 : PLift (boxOK 3 3 1 4 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X774 : PLift (boxOK 3 3 1 5 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X775 : PLift (boxOK 3 3 2 1 1 = true) := ⟨box_of (qs_cutA 57 (by decide +kernel) (by decide +kernel))⟩
private def X776 : PLift (boxOK 3 3 2 1 2 = true) := ⟨box_of (qs_cutA 62 (by decide +kernel) (by decide +kernel))⟩
private def X777 : PLift (boxOK 3 3 2 1 3 = true) := ⟨box_of (qs_cutA 62 (by decide +kernel) (by decide +kernel))⟩
private def X778 : PLift (boxOK 3 3 2 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X779 : PLift (boxOK 3 3 2 2 1 = true) := ⟨box_of (qs_cutA 65 (by decide +kernel) (by decide +kernel))⟩
private def X780 : PLift (boxOK 3 3 2 2 2 = true) := ⟨box_of (qs_cut 69 (by decide +kernel) (by decide +kernel))⟩
private def X781 : PLift (boxOK 3 3 2 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X782 : PLift (boxOK 3 3 2 3 1 = true) := ⟨box_of (qs_cutA 65 (by decide +kernel) (by decide +kernel))⟩
private def X783 : PLift (boxOK 3 3 2 3 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X784 : PLift (boxOK 3 3 2 4 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X785 : PLift (boxOK 3 3 3 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X786 : PLift (boxOK 3 3 3 1 2 = true) := ⟨box_of (qs_cutA 62 (by decide +kernel) (by decide +kernel))⟩
private def X787 : PLift (boxOK 3 3 3 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X788 : PLift (boxOK 3 3 3 2 1 = true) := ⟨box_of (qs_cutA 65 (by decide +kernel) (by decide +kernel))⟩
private def X789 : PLift (boxOK 3 3 3 2 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X790 : PLift (boxOK 3 3 3 3 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X791 : PLift (boxOK 3 3 4 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X792 : PLift (boxOK 3 3 4 1 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X793 : PLift (boxOK 3 3 4 2 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X794 : PLift (boxOK 3 3 5 1 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X795 : PLift (boxOK 3 4 1 1 1 = true) := ⟨box_of (qs_cutA 46 (by decide +kernel) (by decide +kernel))⟩
private def X796 : PLift (boxOK 3 4 1 1 2 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X797 : PLift (boxOK 3 4 1 1 3 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X798 : PLift (boxOK 3 4 1 1 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X799 : PLift (boxOK 3 4 1 2 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X800 : PLift (boxOK 3 4 1 2 2 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X801 : PLift (boxOK 3 4 1 2 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X802 : PLift (boxOK 3 4 1 3 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X803 : PLift (boxOK 3 4 1 3 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X804 : PLift (boxOK 3 4 1 4 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X805 : PLift (boxOK 3 4 2 1 1 = true) := ⟨box_of (qs_cutA 57 (by decide +kernel) (by decide +kernel))⟩
private def X806 : PLift (boxOK 3 4 2 1 2 = true) := ⟨box_of (qs_cutA 62 (by decide +kernel) (by decide +kernel))⟩
private def X807 : PLift (boxOK 3 4 2 1 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X808 : PLift (boxOK 3 4 2 2 1 = true) := ⟨box_of (qs_cutA 65 (by decide +kernel) (by decide +kernel))⟩
private def X809 : PLift (boxOK 3 4 2 2 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X810 : PLift (boxOK 3 4 2 3 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X811 : PLift (boxOK 3 4 3 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X812 : PLift (boxOK 3 4 3 1 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X813 : PLift (boxOK 3 4 3 2 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X814 : PLift (boxOK 3 4 4 1 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X815 : PLift (boxOK 3 4 5 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X816 : PLift (boxOK 3 5 1 1 1 = true) := ⟨box_of (qs_cutA 46 (by decide +kernel) (by decide +kernel))⟩
private def X817 : PLift (boxOK 3 5 1 1 2 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X818 : PLift (boxOK 3 5 1 1 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X819 : PLift (boxOK 3 5 1 2 1 = true) := ⟨box_of (qs_cutA 52 (by decide +kernel) (by decide +kernel))⟩
private def X820 : PLift (boxOK 3 5 1 2 2 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X821 : PLift (boxOK 3 5 1 3 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X822 : PLift (boxOK 3 5 2 1 1 = true) := ⟨box_of (qs_cutA 57 (by decide +kernel) (by decide +kernel))⟩
private def X823 : PLift (boxOK 3 5 2 1 2 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X824 : PLift (boxOK 3 5 2 2 1 = true) := ⟨box_of (qs_cut 35 (by decide +kernel) (by decide +kernel))⟩
private def X825 : PLift (boxOK 3 5 3 1 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X826 : PLift (boxOK 3 5 3 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X827 : PLift (boxOK 3 5 4 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X828 : PLift (boxOK 3 6 1 1 1 = true) := ⟨box_of (qs_cutA 46 (by decide +kernel) (by decide +kernel))⟩
private def X829 : PLift (boxOK 3 6 1 1 2 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X830 : PLift (boxOK 3 6 1 2 1 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X831 : PLift (boxOK 3 6 1 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X832 : PLift (boxOK 3 6 1 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X833 : PLift (boxOK 3 6 2 1 1 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X834 : PLift (boxOK 3 6 2 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X835 : PLift (boxOK 3 6 2 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X836 : PLift (boxOK 3 6 3 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X837 : PLift (boxOK 3 7 1 1 1 = true) := ⟨box_of (qs_cutA 46 (by decide +kernel) (by decide +kernel))⟩
private def X838 : PLift (boxOK 3 7 1 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X839 : PLift (boxOK 3 7 1 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X840 : PLift (boxOK 3 7 2 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X841 : PLift (boxOK 3 8 1 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X842 : PLift (boxOK 4 1 1 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X843 : PLift (boxOK 4 1 1 1 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X844 : PLift (boxOK 4 1 1 1 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X845 : PLift (boxOK 4 1 1 1 4 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X846 : PLift (boxOK 4 1 1 1 5 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X847 : PLift (boxOK 4 1 1 2 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X848 : PLift (boxOK 4 1 1 2 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X849 : PLift (boxOK 4 1 1 2 3 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X850 : PLift (boxOK 4 1 1 2 4 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X851 : PLift (boxOK 4 1 1 3 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X852 : PLift (boxOK 4 1 1 3 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X853 : PLift (boxOK 4 1 1 3 3 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X854 : PLift (boxOK 4 1 1 3 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X855 : PLift (boxOK 4 1 1 4 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X856 : PLift (boxOK 4 1 1 4 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X857 : PLift (boxOK 4 1 1 4 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X858 : PLift (boxOK 4 1 1 5 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X859 : PLift (boxOK 4 1 1 5 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X860 : PLift (boxOK 4 1 1 6 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X861 : PLift (boxOK 4 1 2 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X862 : PLift (boxOK 4 1 2 1 2 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X863 : PLift (boxOK 4 1 2 1 3 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X864 : PLift (boxOK 4 1 2 1 4 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X865 : PLift (boxOK 4 1 2 1 5 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X866 : PLift (boxOK 4 1 2 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X867 : PLift (boxOK 4 1 2 2 2 = true) := ⟨box_of (qs_cutA 41 (by decide +kernel) (by decide +kernel))⟩
private def X868 : PLift (boxOK 4 1 2 2 3 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X869 : PLift (boxOK 4 1 2 2 4 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X870 : PLift (boxOK 4 1 2 3 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X871 : PLift (boxOK 4 1 2 3 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X872 : PLift (boxOK 4 1 2 3 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X873 : PLift (boxOK 4 1 2 4 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X874 : PLift (boxOK 4 1 2 4 2 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X875 : PLift (boxOK 4 1 2 5 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X876 : PLift (boxOK 4 1 3 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X877 : PLift (boxOK 4 1 3 1 2 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X878 : PLift (boxOK 4 1 3 1 3 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X879 : PLift (boxOK 4 1 3 1 4 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X880 : PLift (boxOK 4 1 3 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X881 : PLift (boxOK 4 1 3 2 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X882 : PLift (boxOK 4 1 3 2 3 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X883 : PLift (boxOK 4 1 3 3 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X884 : PLift (boxOK 4 1 3 3 2 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X885 : PLift (boxOK 4 1 3 4 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X886 : PLift (boxOK 4 1 4 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X887 : PLift (boxOK 4 1 4 1 2 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X888 : PLift (boxOK 4 1 4 1 3 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X889 : PLift (boxOK 4 1 4 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X890 : PLift (boxOK 4 1 4 2 2 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X891 : PLift (boxOK 4 1 4 3 1 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X892 : PLift (boxOK 4 1 5 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X893 : PLift (boxOK 4 1 5 1 2 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X894 : PLift (boxOK 4 1 5 2 1 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X895 : PLift (boxOK 4 1 6 1 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X896 : PLift (boxOK 4 2 1 1 1 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X897 : PLift (boxOK 4 2 1 1 2 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X898 : PLift (boxOK 4 2 1 1 3 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X899 : PLift (boxOK 4 2 1 1 4 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X900 : PLift (boxOK 4 2 1 1 5 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X901 : PLift (boxOK 4 2 1 2 1 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X902 : PLift (boxOK 4 2 1 2 2 = true) := ⟨box_of (qs_cutA 54 (by decide +kernel) (by decide +kernel))⟩
private def X903 : PLift (boxOK 4 2 1 2 3 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X904 : PLift (boxOK 4 2 1 2 4 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X905 : PLift (boxOK 4 2 1 3 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X906 : PLift (boxOK 4 2 1 3 2 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X907 : PLift (boxOK 4 2 1 3 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X908 : PLift (boxOK 4 2 1 4 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X909 : PLift (boxOK 4 2 1 4 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X910 : PLift (boxOK 4 2 1 5 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X911 : PLift (boxOK 4 2 2 1 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X912 : PLift (boxOK 4 2 2 1 2 = true) := ⟨box_of (qs_cutA 60 (by decide +kernel) (by decide +kernel))⟩
private def X913 : PLift (boxOK 4 2 2 1 3 = true) := ⟨box_of (qs_cutA 60 (by decide +kernel) (by decide +kernel))⟩
private def X914 : PLift (boxOK 4 2 2 1 4 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X915 : PLift (boxOK 4 2 2 2 1 = true) := ⟨box_of (qs_cutA 63 (by decide +kernel) (by decide +kernel))⟩
private def X916 : PLift (boxOK 4 2 2 2 2 = true) := ⟨box_of (qs_cutA 69 (by decide +kernel) (by decide +kernel))⟩
private def X917 : PLift (boxOK 4 2 2 2 3 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X918 : PLift (boxOK 4 2 2 3 1 = true) := ⟨box_of (qs_cutA 63 (by decide +kernel) (by decide +kernel))⟩
private def X919 : PLift (boxOK 4 2 2 3 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X920 : PLift (boxOK 4 2 2 4 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X921 : PLift (boxOK 4 2 3 1 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X922 : PLift (boxOK 4 2 3 1 2 = true) := ⟨box_of (qs_cutA 61 (by decide +kernel) (by decide +kernel))⟩
private def X923 : PLift (boxOK 4 2 3 1 3 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X924 : PLift (boxOK 4 2 3 2 1 = true) := ⟨box_of (qs_cutA 64 (by decide +kernel) (by decide +kernel))⟩
private def X925 : PLift (boxOK 4 2 3 2 2 = true) := ⟨box_of (qs_cut 20 (by decide +kernel) (by decide +kernel))⟩
private def X926 : PLift (boxOK 4 2 3 3 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X927 : PLift (boxOK 4 2 4 1 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X928 : PLift (boxOK 4 2 4 1 2 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X929 : PLift (boxOK 4 2 4 2 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X930 : PLift (boxOK 4 2 5 1 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X931 : PLift (boxOK 4 2 6 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X932 : PLift (boxOK 4 3 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X933 : PLift (boxOK 4 3 1 1 2 = true) := ⟨box_of (qs_cutA 50 (by decide +kernel) (by decide +kernel))⟩
private def X934 : PLift (boxOK 4 3 1 1 3 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X935 : PLift (boxOK 4 3 1 1 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X936 : PLift (boxOK 4 3 1 2 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X937 : PLift (boxOK 4 3 1 2 2 = true) := ⟨box_of (qs_cutA 57 (by decide +kernel) (by decide +kernel))⟩
private def X938 : PLift (boxOK 4 3 1 2 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X939 : PLift (boxOK 4 3 1 3 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X940 : PLift (boxOK 4 3 1 3 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X941 : PLift (boxOK 4 3 1 4 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X942 : PLift (boxOK 4 3 2 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X943 : PLift (boxOK 4 3 2 1 2 = true) := ⟨box_of (qs_cutA 63 (by decide +kernel) (by decide +kernel))⟩
private def X944 : PLift (boxOK 4 3 2 1 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X945 : PLift (boxOK 4 3 2 2 1 = true) := ⟨box_of (qs_cutA 66 (by decide +kernel) (by decide +kernel))⟩
private def X946 : PLift (boxOK 4 3 2 2 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X947 : PLift (boxOK 4 3 2 3 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X948 : PLift (boxOK 4 3 3 1 1 = true) := ⟨box_of (qs_cutA 59 (by decide +kernel) (by decide +kernel))⟩
private def X949 : PLift (boxOK 4 3 3 1 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X950 : PLift (boxOK 4 3 3 2 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X951 : PLift (boxOK 4 3 4 1 1 = true) := ⟨box_of (qs_cut 42 (by decide +kernel) (by decide +kernel))⟩
private def X952 : PLift (boxOK 4 3 4 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X953 : PLift (boxOK 4 3 5 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X954 : PLift (boxOK 4 4 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X955 : PLift (boxOK 4 4 1 1 2 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X956 : PLift (boxOK 4 4 1 1 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X957 : PLift (boxOK 4 4 1 2 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X958 : PLift (boxOK 4 4 1 2 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X959 : PLift (boxOK 4 4 1 3 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X960 : PLift (boxOK 4 4 2 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X961 : PLift (boxOK 4 4 2 1 2 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X962 : PLift (boxOK 4 4 2 2 1 = true) := ⟨box_of (qs_cut 44 (by decide +kernel) (by decide +kernel))⟩
private def X963 : PLift (boxOK 4 4 2 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X964 : PLift (boxOK 4 4 2 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X965 : PLift (boxOK 4 4 3 1 1 = true) := ⟨box_of (qs_cut 51 (by decide +kernel) (by decide +kernel))⟩
private def X966 : PLift (boxOK 4 4 3 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X967 : PLift (boxOK 4 4 3 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X968 : PLift (boxOK 4 4 4 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X969 : PLift (boxOK 4 5 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X970 : PLift (boxOK 4 5 1 1 2 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X971 : PLift (boxOK 4 5 1 1 3 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X972 : PLift (boxOK 4 5 1 2 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X973 : PLift (boxOK 4 5 1 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X974 : PLift (boxOK 4 5 1 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X975 : PLift (boxOK 4 5 2 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X976 : PLift (boxOK 4 5 2 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X977 : PLift (boxOK 4 5 2 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X978 : PLift (boxOK 4 5 3 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X979 : PLift (boxOK 4 6 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X980 : PLift (boxOK 4 6 1 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X981 : PLift (boxOK 4 6 1 2 1 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X982 : PLift (boxOK 4 6 2 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X983 : PLift (boxOK 4 7 1 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X984 : PLift (boxOK 5 1 1 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X985 : PLift (boxOK 5 1 1 1 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X986 : PLift (boxOK 5 1 1 1 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X987 : PLift (boxOK 5 1 1 1 4 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X988 : PLift (boxOK 5 1 1 1 5 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X989 : PLift (boxOK 5 1 1 2 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X990 : PLift (boxOK 5 1 1 2 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X991 : PLift (boxOK 5 1 1 2 3 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X992 : PLift (boxOK 5 1 1 2 4 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X993 : PLift (boxOK 5 1 1 3 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X994 : PLift (boxOK 5 1 1 3 2 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X995 : PLift (boxOK 5 1 1 3 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X996 : PLift (boxOK 5 1 1 4 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X997 : PLift (boxOK 5 1 1 4 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X998 : PLift (boxOK 5 1 1 5 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X999 : PLift (boxOK 5 1 2 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1000 : PLift (boxOK 5 1 2 1 2 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X1001 : PLift (boxOK 5 1 2 1 3 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X1002 : PLift (boxOK 5 1 2 1 4 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X1003 : PLift (boxOK 5 1 2 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X1004 : PLift (boxOK 5 1 2 2 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X1005 : PLift (boxOK 5 1 2 2 3 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X1006 : PLift (boxOK 5 1 2 3 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X1007 : PLift (boxOK 5 1 2 3 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X1008 : PLift (boxOK 5 1 2 4 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X1009 : PLift (boxOK 5 1 3 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1010 : PLift (boxOK 5 1 3 1 2 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X1011 : PLift (boxOK 5 1 3 1 3 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X1012 : PLift (boxOK 5 1 3 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X1013 : PLift (boxOK 5 1 3 2 2 = true) := ⟨box_of (qs_cut 27 (by decide +kernel) (by decide +kernel))⟩
private def X1014 : PLift (boxOK 5 1 3 3 1 = true) := ⟨box_of (qs_cut 31 (by decide +kernel) (by decide +kernel))⟩
private def X1015 : PLift (boxOK 5 1 4 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1016 : PLift (boxOK 5 1 4 1 2 = true) := ⟨box_of (qs_cut 32 (by decide +kernel) (by decide +kernel))⟩
private def X1017 : PLift (boxOK 5 1 4 2 1 = true) := ⟨box_of (qs_cut 36 (by decide +kernel) (by decide +kernel))⟩
private def X1018 : PLift (boxOK 5 1 5 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1019 : PLift (boxOK 5 1 5 2 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1020 : PLift (boxOK 5 1 6 1 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1021 : PLift (boxOK 5 2 1 1 1 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X1022 : PLift (boxOK 5 2 1 1 2 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X1023 : PLift (boxOK 5 2 1 1 3 = true) := ⟨box_of (qs_cutA 49 (by decide +kernel) (by decide +kernel))⟩
private def X1024 : PLift (boxOK 5 2 1 1 4 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X1025 : PLift (boxOK 5 2 1 2 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X1026 : PLift (boxOK 5 2 1 2 2 = true) := ⟨box_of (qs_cutA 55 (by decide +kernel) (by decide +kernel))⟩
private def X1027 : PLift (boxOK 5 2 1 2 3 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X1028 : PLift (boxOK 5 2 1 3 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X1029 : PLift (boxOK 5 2 1 3 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X1030 : PLift (boxOK 5 2 1 4 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X1031 : PLift (boxOK 5 2 2 1 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X1032 : PLift (boxOK 5 2 2 1 2 = true) := ⟨box_of (qs_cutA 60 (by decide +kernel) (by decide +kernel))⟩
private def X1033 : PLift (boxOK 5 2 2 1 3 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X1034 : PLift (boxOK 5 2 2 2 1 = true) := ⟨box_of (qs_cutA 63 (by decide +kernel) (by decide +kernel))⟩
private def X1035 : PLift (boxOK 5 2 2 2 2 = true) := ⟨box_of (qs_cut 34 (by decide +kernel) (by decide +kernel))⟩
private def X1036 : PLift (boxOK 5 2 2 3 1 = true) := ⟨box_of (qs_cut 39 (by decide +kernel) (by decide +kernel))⟩
private def X1037 : PLift (boxOK 5 2 2 4 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1038 : PLift (boxOK 5 2 3 1 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X1039 : PLift (boxOK 5 2 3 1 2 = true) := ⟨box_of (qs_cut 40 (by decide +kernel) (by decide +kernel))⟩
private def X1040 : PLift (boxOK 5 2 3 2 1 = true) := ⟨box_of (qs_cut 45 (by decide +kernel) (by decide +kernel))⟩
private def X1041 : PLift (boxOK 5 2 3 2 2 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1042 : PLift (boxOK 5 2 3 3 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1043 : PLift (boxOK 5 2 4 1 1 = true) := ⟨box_of (qs_cut 52 (by decide +kernel) (by decide +kernel))⟩
private def X1044 : PLift (boxOK 5 2 4 1 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1045 : PLift (boxOK 5 2 4 2 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1046 : PLift (boxOK 5 2 5 1 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1047 : PLift (boxOK 5 3 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X1048 : PLift (boxOK 5 3 1 1 2 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X1049 : PLift (boxOK 5 3 1 1 3 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X1050 : PLift (boxOK 5 3 1 2 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X1051 : PLift (boxOK 5 3 1 2 2 = true) := ⟨box_of (qs_cut 43 (by decide +kernel) (by decide +kernel))⟩
private def X1052 : PLift (boxOK 5 3 1 3 1 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X1053 : PLift (boxOK 5 3 1 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1054 : PLift (boxOK 5 3 1 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1055 : PLift (boxOK 5 3 2 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X1056 : PLift (boxOK 5 3 2 1 2 = true) := ⟨box_of (qs_cut 49 (by decide +kernel) (by decide +kernel))⟩
private def X1057 : PLift (boxOK 5 3 2 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1058 : PLift (boxOK 5 3 2 2 1 = true) := ⟨box_of (qs_cut 55 (by decide +kernel) (by decide +kernel))⟩
private def X1059 : PLift (boxOK 5 3 2 2 2 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1060 : PLift (boxOK 5 3 2 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1061 : PLift (boxOK 5 3 3 1 1 = true) := ⟨box_of (qs_cutA 59 (by decide +kernel) (by decide +kernel))⟩
private def X1062 : PLift (boxOK 5 3 3 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1063 : PLift (boxOK 5 3 3 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1064 : PLift (boxOK 5 3 4 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1065 : PLift (boxOK 5 4 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X1066 : PLift (boxOK 5 4 1 1 2 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X1067 : PLift (boxOK 5 4 1 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1068 : PLift (boxOK 5 4 1 2 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X1069 : PLift (boxOK 5 4 1 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1070 : PLift (boxOK 5 4 1 3 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1071 : PLift (boxOK 5 4 2 1 1 = true) := ⟨box_of (qs_cutA 59 (by decide +kernel) (by decide +kernel))⟩
private def X1072 : PLift (boxOK 5 4 2 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1073 : PLift (boxOK 5 4 2 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X1074 : PLift (boxOK 5 4 3 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X1075 : PLift (boxOK 5 5 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X1076 : PLift (boxOK 5 5 1 1 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X1077 : PLift (boxOK 5 5 1 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X1078 : PLift (boxOK 5 5 2 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X1079 : PLift (boxOK 5 6 1 1 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X1080 : PLift (boxOK 5 7 1 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1081 : PLift (boxOK 6 1 1 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X1082 : PLift (boxOK 6 1 1 1 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X1083 : PLift (boxOK 6 1 1 1 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X1084 : PLift (boxOK 6 1 1 1 4 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X1085 : PLift (boxOK 6 1 1 2 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X1086 : PLift (boxOK 6 1 1 2 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X1087 : PLift (boxOK 6 1 1 2 3 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X1088 : PLift (boxOK 6 1 1 3 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X1089 : PLift (boxOK 6 1 1 3 2 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1090 : PLift (boxOK 6 1 1 4 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X1091 : PLift (boxOK 6 1 1 5 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1092 : PLift (boxOK 6 1 2 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1093 : PLift (boxOK 6 1 2 1 2 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X1094 : PLift (boxOK 6 1 2 1 3 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X1095 : PLift (boxOK 6 1 2 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X1096 : PLift (boxOK 6 1 2 2 2 = true) := ⟨box_of (qs_cutA 42 (by decide +kernel) (by decide +kernel))⟩
private def X1097 : PLift (boxOK 6 1 2 2 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1098 : PLift (boxOK 6 1 2 3 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X1099 : PLift (boxOK 6 1 2 3 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1100 : PLift (boxOK 6 1 2 4 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1101 : PLift (boxOK 6 1 3 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1102 : PLift (boxOK 6 1 3 1 2 = true) := ⟨box_of (qs_cutA 38 (by decide +kernel) (by decide +kernel))⟩
private def X1103 : PLift (boxOK 6 1 3 1 3 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1104 : PLift (boxOK 6 1 3 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X1105 : PLift (boxOK 6 1 3 2 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1106 : PLift (boxOK 6 1 3 3 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1107 : PLift (boxOK 6 1 4 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1108 : PLift (boxOK 6 1 4 1 2 = true) := ⟨box_of (qs_cut 7 (by decide +kernel) (by decide +kernel))⟩
private def X1109 : PLift (boxOK 6 1 4 2 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩
private def X1110 : PLift (boxOK 6 1 5 1 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1111 : PLift (boxOK 6 2 1 1 1 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X1112 : PLift (boxOK 6 2 1 1 2 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X1113 : PLift (boxOK 6 2 1 1 3 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X1114 : PLift (boxOK 6 2 1 1 4 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1115 : PLift (boxOK 6 2 1 2 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X1116 : PLift (boxOK 6 2 1 2 2 = true) := ⟨box_of (qs_cut 53 (by decide +kernel) (by decide +kernel))⟩
private def X1117 : PLift (boxOK 6 2 1 2 3 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1118 : PLift (boxOK 6 2 1 3 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X1119 : PLift (boxOK 6 2 1 3 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1120 : PLift (boxOK 6 2 1 4 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1121 : PLift (boxOK 6 2 2 1 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X1122 : PLift (boxOK 6 2 2 1 2 = true) := ⟨box_of (qs_cutA 60 (by decide +kernel) (by decide +kernel))⟩
private def X1123 : PLift (boxOK 6 2 2 1 3 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1124 : PLift (boxOK 6 2 2 2 1 = true) := ⟨box_of (qs_cutA 63 (by decide +kernel) (by decide +kernel))⟩
private def X1125 : PLift (boxOK 6 2 2 2 2 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1126 : PLift (boxOK 6 2 2 3 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1127 : PLift (boxOK 6 2 3 1 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X1128 : PLift (boxOK 6 2 3 1 2 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1129 : PLift (boxOK 6 2 3 2 1 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X1130 : PLift (boxOK 6 2 4 1 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X1131 : PLift (boxOK 6 3 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X1132 : PLift (boxOK 6 3 1 1 2 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X1133 : PLift (boxOK 6 3 1 1 3 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1134 : PLift (boxOK 6 3 1 2 1 = true) := ⟨box_of (qs_cutA 53 (by decide +kernel) (by decide +kernel))⟩
private def X1135 : PLift (boxOK 6 3 1 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X1136 : PLift (boxOK 6 3 1 3 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1137 : PLift (boxOK 6 3 2 1 1 = true) := ⟨box_of (qs_cutA 58 (by decide +kernel) (by decide +kernel))⟩
private def X1138 : PLift (boxOK 6 3 2 1 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X1139 : PLift (boxOK 6 3 2 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X1140 : PLift (boxOK 6 3 3 1 1 = true) := ⟨box_of (qs_cut 23 (by decide +kernel) (by decide +kernel))⟩
private def X1141 : PLift (boxOK 6 4 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X1142 : PLift (boxOK 6 4 1 1 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X1143 : PLift (boxOK 6 4 1 2 1 = true) := ⟨box_of (qs_cut 25 (by decide +kernel) (by decide +kernel))⟩
private def X1144 : PLift (boxOK 6 4 2 1 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X1145 : PLift (boxOK 6 5 1 1 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X1146 : PLift (boxOK 6 5 2 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1147 : PLift (boxOK 6 6 1 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1148 : PLift (boxOK 7 1 1 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X1149 : PLift (boxOK 7 1 1 1 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X1150 : PLift (boxOK 7 1 1 1 3 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X1151 : PLift (boxOK 7 1 1 1 4 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1152 : PLift (boxOK 7 1 1 2 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X1153 : PLift (boxOK 7 1 1 2 2 = true) := ⟨box_of (qs_cutA 34 (by decide +kernel) (by decide +kernel))⟩
private def X1154 : PLift (boxOK 7 1 1 2 3 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1155 : PLift (boxOK 7 1 1 3 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X1156 : PLift (boxOK 7 1 1 3 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1157 : PLift (boxOK 7 1 1 4 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1158 : PLift (boxOK 7 1 2 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1159 : PLift (boxOK 7 1 2 1 2 = true) := ⟨box_of (qs_cutA 37 (by decide +kernel) (by decide +kernel))⟩
private def X1160 : PLift (boxOK 7 1 2 1 3 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1161 : PLift (boxOK 7 1 2 2 1 = true) := ⟨box_of (qs_cutA 39 (by decide +kernel) (by decide +kernel))⟩
private def X1162 : PLift (boxOK 7 1 2 2 2 = true) := ⟨box_of (qs_cut 13 (by decide +kernel) (by decide +kernel))⟩
private def X1163 : PLift (boxOK 7 1 2 3 1 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X1164 : PLift (boxOK 7 1 3 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1165 : PLift (boxOK 7 1 3 1 2 = true) := ⟨box_of (qs_cut 16 (by decide +kernel) (by decide +kernel))⟩
private def X1166 : PLift (boxOK 7 1 3 2 1 = true) := ⟨box_of (qs_cut 19 (by decide +kernel) (by decide +kernel))⟩
private def X1167 : PLift (boxOK 7 1 4 1 1 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X1168 : PLift (boxOK 7 2 1 1 1 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X1169 : PLift (boxOK 7 2 1 1 2 = true) := ⟨box_of (qs_cutA 48 (by decide +kernel) (by decide +kernel))⟩
private def X1170 : PLift (boxOK 7 2 1 1 3 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1171 : PLift (boxOK 7 2 1 2 1 = true) := ⟨box_of (qs_cutA 51 (by decide +kernel) (by decide +kernel))⟩
private def X1172 : PLift (boxOK 7 2 1 2 2 = true) := ⟨box_of (qs_cut 18 (by decide +kernel) (by decide +kernel))⟩
private def X1173 : PLift (boxOK 7 2 1 3 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X1174 : PLift (boxOK 7 2 2 1 1 = true) := ⟨box_of (qs_cutA 56 (by decide +kernel) (by decide +kernel))⟩
private def X1175 : PLift (boxOK 7 2 2 1 2 = true) := ⟨box_of (qs_cut 22 (by decide +kernel) (by decide +kernel))⟩
private def X1176 : PLift (boxOK 7 2 2 2 1 = true) := ⟨box_of (qs_cut 26 (by decide +kernel) (by decide +kernel))⟩
private def X1177 : PLift (boxOK 7 2 3 1 1 = true) := ⟨box_of (qs_cut 30 (by decide +kernel) (by decide +kernel))⟩
private def X1178 : PLift (boxOK 7 3 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X1179 : PLift (boxOK 7 3 1 1 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X1180 : PLift (boxOK 7 3 1 2 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X1181 : PLift (boxOK 7 3 2 1 1 = true) := ⟨box_of (qs_cut 38 (by decide +kernel) (by decide +kernel))⟩
private def X1182 : PLift (boxOK 7 3 3 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1183 : PLift (boxOK 7 4 1 1 1 = true) := ⟨box_of (qs_cut 47 (by decide +kernel) (by decide +kernel))⟩
private def X1184 : PLift (boxOK 7 4 1 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1185 : PLift (boxOK 7 4 1 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1186 : PLift (boxOK 7 4 2 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1187 : PLift (boxOK 7 5 1 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1188 : PLift (boxOK 8 1 1 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X1189 : PLift (boxOK 8 1 1 1 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X1190 : PLift (boxOK 8 1 1 1 3 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X1191 : PLift (boxOK 8 1 1 2 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X1192 : PLift (boxOK 8 1 1 2 2 = true) := ⟨box_of (qs_cut 24 (by decide +kernel) (by decide +kernel))⟩
private def X1193 : PLift (boxOK 8 1 1 3 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X1194 : PLift (boxOK 8 1 2 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1195 : PLift (boxOK 8 1 2 1 2 = true) := ⟨box_of (qs_cut 29 (by decide +kernel) (by decide +kernel))⟩
private def X1196 : PLift (boxOK 8 1 2 2 1 = true) := ⟨box_of (qs_cut 33 (by decide +kernel) (by decide +kernel))⟩
private def X1197 : PLift (boxOK 8 1 3 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1198 : PLift (boxOK 8 1 3 2 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1199 : PLift (boxOK 8 1 4 1 1 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1200 : PLift (boxOK 8 2 1 1 1 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X1201 : PLift (boxOK 8 2 1 1 2 = true) := ⟨box_of (qs_cut 37 (by decide +kernel) (by decide +kernel))⟩
private def X1202 : PLift (boxOK 8 2 1 2 1 = true) := ⟨box_of (qs_cut 41 (by decide +kernel) (by decide +kernel))⟩
private def X1203 : PLift (boxOK 8 2 1 3 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1204 : PLift (boxOK 8 2 2 1 1 = true) := ⟨box_of (qs_cut 48 (by decide +kernel) (by decide +kernel))⟩
private def X1205 : PLift (boxOK 8 2 2 1 2 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1206 : PLift (boxOK 8 2 2 2 1 = true) := ⟨box_of (qs_cut 4 (by decide +kernel) (by decide +kernel))⟩
private def X1207 : PLift (boxOK 8 2 3 1 1 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1208 : PLift (boxOK 8 3 1 1 1 = true) := ⟨box_of (qs_cutA 47 (by decide +kernel) (by decide +kernel))⟩
private def X1209 : PLift (boxOK 8 3 1 1 2 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1210 : PLift (boxOK 8 3 1 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1211 : PLift (boxOK 8 3 2 1 1 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1212 : PLift (boxOK 8 4 1 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1213 : PLift (boxOK 9 1 1 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X1214 : PLift (boxOK 9 1 1 1 2 = true) := ⟨box_of (qs_cutA 31 (by decide +kernel) (by decide +kernel))⟩
private def X1215 : PLift (boxOK 9 1 1 1 3 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1216 : PLift (boxOK 9 1 1 2 1 = true) := ⟨box_of (qs_cutA 32 (by decide +kernel) (by decide +kernel))⟩
private def X1217 : PLift (boxOK 9 1 1 2 2 = true) := ⟨box_of (qs_cut 3 (by decide +kernel) (by decide +kernel))⟩
private def X1218 : PLift (boxOK 9 1 1 3 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1219 : PLift (boxOK 9 1 2 1 1 = true) := ⟨box_of (qs_cutA 35 (by decide +kernel) (by decide +kernel))⟩
private def X1220 : PLift (boxOK 9 1 2 1 2 = true) := ⟨box_of (qs_cut 6 (by decide +kernel) (by decide +kernel))⟩
private def X1221 : PLift (boxOK 9 1 2 2 1 = true) := ⟨box_of (qs_cut 8 (by decide +kernel) (by decide +kernel))⟩
private def X1222 : PLift (boxOK 9 1 3 1 1 = true) := ⟨box_of (qs_cut 11 (by decide +kernel) (by decide +kernel))⟩
private def X1223 : PLift (boxOK 9 2 1 1 1 = true) := ⟨box_of (qs_cutA 45 (by decide +kernel) (by decide +kernel))⟩
private def X1224 : PLift (boxOK 9 2 1 1 2 = true) := ⟨box_of (qs_cut 10 (by decide +kernel) (by decide +kernel))⟩
private def X1225 : PLift (boxOK 9 2 1 2 1 = true) := ⟨box_of (qs_cut 12 (by decide +kernel) (by decide +kernel))⟩
private def X1226 : PLift (boxOK 9 2 2 1 1 = true) := ⟨box_of (qs_cut 15 (by decide +kernel) (by decide +kernel))⟩
private def X1227 : PLift (boxOK 9 3 1 1 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X1228 : PLift (boxOK 10 1 1 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X1229 : PLift (boxOK 10 1 1 1 2 = true) := ⟨box_of (qs_cut 14 (by decide +kernel) (by decide +kernel))⟩
private def X1230 : PLift (boxOK 10 1 1 2 1 = true) := ⟨box_of (qs_cut 17 (by decide +kernel) (by decide +kernel))⟩
private def X1231 : PLift (boxOK 10 1 2 1 1 = true) := ⟨box_of (qs_cut 21 (by decide +kernel) (by decide +kernel))⟩
private def X1232 : PLift (boxOK 10 2 1 1 1 = true) := ⟨box_of (qs_cut 28 (by decide +kernel) (by decide +kernel))⟩
private def X1233 : PLift (boxOK 10 3 1 1 1 = true) := ⟨box_of (qs_cut 1 (by decide +kernel) (by decide +kernel))⟩
private def X1234 : PLift (boxOK 11 1 1 1 1 = true) := ⟨box_of (qs_cutA 29 (by decide +kernel) (by decide +kernel))⟩
private def X1235 : PLift (boxOK 11 1 2 1 1 = true) := ⟨box_of (qs_cut 2 (by decide +kernel) (by decide +kernel))⟩
private def X1236 : PLift (boxOK 11 2 1 1 1 = true) := ⟨box_of (qs_cut 5 (by decide +kernel) (by decide +kernel))⟩
private def X1237 : PLift (boxOK 12 1 1 1 1 = true) := ⟨box_of (qs_cut 9 (by decide +kernel) (by decide +kernel))⟩

private def boxL : List ℕ → Bool
  | [b1, b2, b3, b4, b5] => boxOK b1 b2 b3 b4 b5
  | _ => false

private def liveP : List ℕ → Bool
  | [b1, b2, b3, b4, b5] => decide (PF b1 b2 b3 b4 b5 * 68757 < 10 ^ 21) && !decide (2 * PF b1 b2 b3 b4 b5 ≤ SF b1 b2 b3 b4 b5)
  | _ => false

private lemma cov_mem {l : List ℕ} {A G : List (List ℕ)} (hc : A.filter liveP = G) (hm : l ∈ A) (hl : liveP l = true) : l ∈ G :=
  hc ▸ 𝒨.mpr ⟨hm, hl⟩

private def liveL0 : List (List ℕ) :=
  [[1, 1, 1, 1, 1], [1, 1, 1, 1, 2], [1, 1, 1, 1, 3], [1, 1, 1, 1, 4], [1, 1, 1, 1, 5], [1, 1, 1, 1, 6], [1, 1, 1, 1, 7], [1, 1, 1, 2, 1], [1, 1, 1, 2, 2], [1, 1, 1, 2, 3], [1, 1, 1, 2, 4], [1, 1, 1, 2, 5], [1, 1, 1, 2, 6], [1, 1, 1, 3, 1], [1, 1, 1, 3, 2], [1, 1, 1, 3, 3], [1, 1, 1, 3, 4], [1, 1, 1, 3, 5], [1, 1, 1, 4, 1], [1, 1, 1, 4, 2], [1, 1, 1, 4, 3], [1, 1, 1, 4, 4], [1, 1, 1, 5, 1], [1, 1, 1, 5, 2], [1, 1, 1, 5, 3], [1, 1, 1, 6, 1], [1, 1, 1, 6, 2], [1, 1, 1, 6, 3], [1, 1, 1, 7, 1], [1, 1, 1, 7, 2], [1, 1, 1, 8, 1], [1, 1, 2, 1, 1], [1, 1, 2, 1, 2], [1, 1, 2, 1, 3], [1, 1, 2, 1, 4], [1, 1, 2, 1, 5], [1, 1, 2, 1, 6], [1, 1, 2, 2, 1], [1, 1, 2, 2, 2], [1, 1, 2, 2, 3]]

private lemma LC0 : ∀ l ∈ liveL0, boxL l = true :=
  𝒜.mpr ⟨X0.down, 𝒜.mpr ⟨X1.down, 𝒜.mpr ⟨X2.down, 𝒜.mpr ⟨X3.down, 𝒜.mpr ⟨X4.down, 𝒜.mpr ⟨X5.down, 𝒜.mpr ⟨X6.down, 𝒜.mpr ⟨X7.down, 𝒜.mpr ⟨X8.down, 𝒜.mpr ⟨X9.down, 𝒜.mpr ⟨X10.down, 𝒜.mpr ⟨X11.down, 𝒜.mpr ⟨X12.down, 𝒜.mpr ⟨X13.down, 𝒜.mpr ⟨X14.down, 𝒜.mpr ⟨X15.down, 𝒜.mpr ⟨X16.down, 𝒜.mpr ⟨X17.down, 𝒜.mpr ⟨X18.down, 𝒜.mpr ⟨X19.down, 𝒜.mpr ⟨X20.down, 𝒜.mpr ⟨X21.down, 𝒜.mpr ⟨X22.down, 𝒜.mpr ⟨X23.down, 𝒜.mpr ⟨X24.down, 𝒜.mpr ⟨X25.down, 𝒜.mpr ⟨X26.down, 𝒜.mpr ⟨X27.down, 𝒜.mpr ⟨X28.down, 𝒜.mpr ⟨X29.down, 𝒜.mpr ⟨X30.down, 𝒜.mpr ⟨X31.down, 𝒜.mpr ⟨X32.down, 𝒜.mpr ⟨X33.down, 𝒜.mpr ⟨X34.down, 𝒜.mpr ⟨X35.down, 𝒜.mpr ⟨X36.down, 𝒜.mpr ⟨X37.down, 𝒜.mpr ⟨X38.down, 𝒜.mpr ⟨X39.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL1 : List (List ℕ) :=
  [[1, 1, 2, 2, 4], [1, 1, 2, 2, 5], [1, 1, 2, 3, 1], [1, 1, 2, 3, 2], [1, 1, 2, 3, 3], [1, 1, 2, 3, 4], [1, 1, 2, 4, 1], [1, 1, 2, 4, 2], [1, 1, 2, 4, 3], [1, 1, 2, 4, 4], [1, 1, 2, 5, 1], [1, 1, 2, 5, 2], [1, 1, 2, 5, 3], [1, 1, 2, 6, 1], [1, 1, 2, 6, 2], [1, 1, 2, 7, 1], [1, 1, 3, 1, 1], [1, 1, 3, 1, 2], [1, 1, 3, 1, 3], [1, 1, 3, 1, 4], [1, 1, 3, 1, 5], [1, 1, 3, 2, 1], [1, 1, 3, 2, 2], [1, 1, 3, 2, 3], [1, 1, 3, 2, 4], [1, 1, 3, 2, 5], [1, 1, 3, 3, 1], [1, 1, 3, 3, 2], [1, 1, 3, 3, 3], [1, 1, 3, 3, 4], [1, 1, 3, 4, 1], [1, 1, 3, 4, 2], [1, 1, 3, 4, 3], [1, 1, 3, 5, 1], [1, 1, 3, 5, 2], [1, 1, 3, 6, 1], [1, 1, 4, 1, 1], [1, 1, 4, 1, 2], [1, 1, 4, 1, 3], [1, 1, 4, 1, 4]]

private lemma LC1 : ∀ l ∈ liveL1, boxL l = true :=
  𝒜.mpr ⟨X40.down, 𝒜.mpr ⟨X41.down, 𝒜.mpr ⟨X42.down, 𝒜.mpr ⟨X43.down, 𝒜.mpr ⟨X44.down, 𝒜.mpr ⟨X45.down, 𝒜.mpr ⟨X46.down, 𝒜.mpr ⟨X47.down, 𝒜.mpr ⟨X48.down, 𝒜.mpr ⟨X49.down, 𝒜.mpr ⟨X50.down, 𝒜.mpr ⟨X51.down, 𝒜.mpr ⟨X52.down, 𝒜.mpr ⟨X53.down, 𝒜.mpr ⟨X54.down, 𝒜.mpr ⟨X55.down, 𝒜.mpr ⟨X56.down, 𝒜.mpr ⟨X57.down, 𝒜.mpr ⟨X58.down, 𝒜.mpr ⟨X59.down, 𝒜.mpr ⟨X60.down, 𝒜.mpr ⟨X61.down, 𝒜.mpr ⟨X62.down, 𝒜.mpr ⟨X63.down, 𝒜.mpr ⟨X64.down, 𝒜.mpr ⟨X65.down, 𝒜.mpr ⟨X66.down, 𝒜.mpr ⟨X67.down, 𝒜.mpr ⟨X68.down, 𝒜.mpr ⟨X69.down, 𝒜.mpr ⟨X70.down, 𝒜.mpr ⟨X71.down, 𝒜.mpr ⟨X72.down, 𝒜.mpr ⟨X73.down, 𝒜.mpr ⟨X74.down, 𝒜.mpr ⟨X75.down, 𝒜.mpr ⟨X76.down, 𝒜.mpr ⟨X77.down, 𝒜.mpr ⟨X78.down, 𝒜.mpr ⟨X79.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL2 : List (List ℕ) :=
  [[1, 1, 4, 1, 5], [1, 1, 4, 2, 1], [1, 1, 4, 2, 2], [1, 1, 4, 2, 3], [1, 1, 4, 2, 4], [1, 1, 4, 3, 1], [1, 1, 4, 3, 2], [1, 1, 4, 3, 3], [1, 1, 4, 4, 1], [1, 1, 4, 4, 2], [1, 1, 4, 5, 1], [1, 1, 5, 1, 1], [1, 1, 5, 1, 2], [1, 1, 5, 1, 3], [1, 1, 5, 1, 4], [1, 1, 5, 2, 1], [1, 1, 5, 2, 2], [1, 1, 5, 2, 3], [1, 1, 5, 3, 1], [1, 1, 5, 3, 2], [1, 1, 5, 4, 1], [1, 1, 6, 1, 1], [1, 1, 6, 1, 2], [1, 1, 6, 1, 3], [1, 1, 6, 2, 1], [1, 1, 6, 2, 2], [1, 1, 6, 3, 1], [1, 1, 7, 1, 1], [1, 1, 7, 1, 2], [1, 1, 7, 2, 1], [1, 1, 8, 1, 1], [1, 2, 1, 1, 1], [1, 2, 1, 1, 2], [1, 2, 1, 1, 3], [1, 2, 1, 1, 4], [1, 2, 1, 1, 5], [1, 2, 1, 1, 6], [1, 2, 1, 2, 1], [1, 2, 1, 2, 2], [1, 2, 1, 2, 3]]

private lemma LC2 : ∀ l ∈ liveL2, boxL l = true :=
  𝒜.mpr ⟨X80.down, 𝒜.mpr ⟨X81.down, 𝒜.mpr ⟨X82.down, 𝒜.mpr ⟨X83.down, 𝒜.mpr ⟨X84.down, 𝒜.mpr ⟨X85.down, 𝒜.mpr ⟨X86.down, 𝒜.mpr ⟨X87.down, 𝒜.mpr ⟨X88.down, 𝒜.mpr ⟨X89.down, 𝒜.mpr ⟨X90.down, 𝒜.mpr ⟨X91.down, 𝒜.mpr ⟨X92.down, 𝒜.mpr ⟨X93.down, 𝒜.mpr ⟨X94.down, 𝒜.mpr ⟨X95.down, 𝒜.mpr ⟨X96.down, 𝒜.mpr ⟨X97.down, 𝒜.mpr ⟨X98.down, 𝒜.mpr ⟨X99.down, 𝒜.mpr ⟨X100.down, 𝒜.mpr ⟨X101.down, 𝒜.mpr ⟨X102.down, 𝒜.mpr ⟨X103.down, 𝒜.mpr ⟨X104.down, 𝒜.mpr ⟨X105.down, 𝒜.mpr ⟨X106.down, 𝒜.mpr ⟨X107.down, 𝒜.mpr ⟨X108.down, 𝒜.mpr ⟨X109.down, 𝒜.mpr ⟨X110.down, 𝒜.mpr ⟨X111.down, 𝒜.mpr ⟨X112.down, 𝒜.mpr ⟨X113.down, 𝒜.mpr ⟨X114.down, 𝒜.mpr ⟨X115.down, 𝒜.mpr ⟨X116.down, 𝒜.mpr ⟨X117.down, 𝒜.mpr ⟨X118.down, 𝒜.mpr ⟨X119.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL3 : List (List ℕ) :=
  [[1, 2, 1, 2, 4], [1, 2, 1, 2, 5], [1, 2, 1, 2, 6], [1, 2, 1, 3, 1], [1, 2, 1, 3, 2], [1, 2, 1, 3, 3], [1, 2, 1, 3, 4], [1, 2, 1, 3, 5], [1, 2, 1, 4, 1], [1, 2, 1, 4, 2], [1, 2, 1, 4, 3], [1, 2, 1, 4, 4], [1, 2, 1, 5, 1], [1, 2, 1, 5, 2], [1, 2, 1, 5, 3], [1, 2, 1, 6, 1], [1, 2, 1, 6, 2], [1, 2, 1, 7, 1], [1, 2, 2, 1, 1], [1, 2, 2, 1, 2], [1, 2, 2, 1, 3], [1, 2, 2, 1, 4], [1, 2, 2, 1, 5], [1, 2, 2, 1, 6], [1, 2, 2, 2, 1], [1, 2, 2, 2, 2], [1, 2, 2, 2, 3], [1, 2, 2, 2, 4], [1, 2, 2, 2, 5], [1, 2, 2, 3, 1], [1, 2, 2, 3, 2], [1, 2, 2, 3, 3], [1, 2, 2, 3, 4], [1, 2, 2, 4, 1], [1, 2, 2, 4, 2], [1, 2, 2, 4, 3], [1, 2, 2, 5, 1], [1, 2, 2, 5, 2], [1, 2, 2, 6, 1], [1, 2, 3, 1, 1]]

private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  𝒜.mpr ⟨X120.down, 𝒜.mpr ⟨X121.down, 𝒜.mpr ⟨X122.down, 𝒜.mpr ⟨X123.down, 𝒜.mpr ⟨X124.down, 𝒜.mpr ⟨X125.down, 𝒜.mpr ⟨X126.down, 𝒜.mpr ⟨X127.down, 𝒜.mpr ⟨X128.down, 𝒜.mpr ⟨X129.down, 𝒜.mpr ⟨X130.down, 𝒜.mpr ⟨X131.down, 𝒜.mpr ⟨X132.down, 𝒜.mpr ⟨X133.down, 𝒜.mpr ⟨X134.down, 𝒜.mpr ⟨X135.down, 𝒜.mpr ⟨X136.down, 𝒜.mpr ⟨X137.down, 𝒜.mpr ⟨X138.down, 𝒜.mpr ⟨X139.down, 𝒜.mpr ⟨X140.down, 𝒜.mpr ⟨X141.down, 𝒜.mpr ⟨X142.down, 𝒜.mpr ⟨X143.down, 𝒜.mpr ⟨X144.down, 𝒜.mpr ⟨X145.down, 𝒜.mpr ⟨X146.down, 𝒜.mpr ⟨X147.down, 𝒜.mpr ⟨X148.down, 𝒜.mpr ⟨X149.down, 𝒜.mpr ⟨X150.down, 𝒜.mpr ⟨X151.down, 𝒜.mpr ⟨X152.down, 𝒜.mpr ⟨X153.down, 𝒜.mpr ⟨X154.down, 𝒜.mpr ⟨X155.down, 𝒜.mpr ⟨X156.down, 𝒜.mpr ⟨X157.down, 𝒜.mpr ⟨X158.down, 𝒜.mpr ⟨X159.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL4 : List (List ℕ) :=
  [[1, 2, 3, 1, 2], [1, 2, 3, 1, 3], [1, 2, 3, 1, 4], [1, 2, 3, 1, 5], [1, 2, 3, 2, 1], [1, 2, 3, 2, 2], [1, 2, 3, 2, 3], [1, 2, 3, 2, 4], [1, 2, 3, 3, 1], [1, 2, 3, 3, 2], [1, 2, 3, 3, 3], [1, 2, 3, 4, 1], [1, 2, 3, 4, 2], [1, 2, 3, 5, 1], [1, 2, 4, 1, 1], [1, 2, 4, 1, 2], [1, 2, 4, 1, 3], [1, 2, 4, 1, 4], [1, 2, 4, 2, 1], [1, 2, 4, 2, 2], [1, 2, 4, 2, 3], [1, 2, 4, 3, 1], [1, 2, 4, 3, 2], [1, 2, 4, 4, 1], [1, 2, 5, 1, 1], [1, 2, 5, 1, 2], [1, 2, 5, 1, 3], [1, 2, 5, 2, 1], [1, 2, 5, 2, 2], [1, 2, 5, 3, 1], [1, 2, 6, 1, 1], [1, 2, 6, 1, 2], [1, 2, 6, 2, 1], [1, 2, 7, 1, 1], [1, 2, 8, 1, 1], [1, 3, 1, 1, 1], [1, 3, 1, 1, 2], [1, 3, 1, 1, 3], [1, 3, 1, 1, 4], [1, 3, 1, 1, 5]]

private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  𝒜.mpr ⟨X160.down, 𝒜.mpr ⟨X161.down, 𝒜.mpr ⟨X162.down, 𝒜.mpr ⟨X163.down, 𝒜.mpr ⟨X164.down, 𝒜.mpr ⟨X165.down, 𝒜.mpr ⟨X166.down, 𝒜.mpr ⟨X167.down, 𝒜.mpr ⟨X168.down, 𝒜.mpr ⟨X169.down, 𝒜.mpr ⟨X170.down, 𝒜.mpr ⟨X171.down, 𝒜.mpr ⟨X172.down, 𝒜.mpr ⟨X173.down, 𝒜.mpr ⟨X174.down, 𝒜.mpr ⟨X175.down, 𝒜.mpr ⟨X176.down, 𝒜.mpr ⟨X177.down, 𝒜.mpr ⟨X178.down, 𝒜.mpr ⟨X179.down, 𝒜.mpr ⟨X180.down, 𝒜.mpr ⟨X181.down, 𝒜.mpr ⟨X182.down, 𝒜.mpr ⟨X183.down, 𝒜.mpr ⟨X184.down, 𝒜.mpr ⟨X185.down, 𝒜.mpr ⟨X186.down, 𝒜.mpr ⟨X187.down, 𝒜.mpr ⟨X188.down, 𝒜.mpr ⟨X189.down, 𝒜.mpr ⟨X190.down, 𝒜.mpr ⟨X191.down, 𝒜.mpr ⟨X192.down, 𝒜.mpr ⟨X193.down, 𝒜.mpr ⟨X194.down, 𝒜.mpr ⟨X195.down, 𝒜.mpr ⟨X196.down, 𝒜.mpr ⟨X197.down, 𝒜.mpr ⟨X198.down, 𝒜.mpr ⟨X199.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL5 : List (List ℕ) :=
  [[1, 3, 1, 1, 6], [1, 3, 1, 2, 1], [1, 3, 1, 2, 2], [1, 3, 1, 2, 3], [1, 3, 1, 2, 4], [1, 3, 1, 2, 5], [1, 3, 1, 3, 1], [1, 3, 1, 3, 2], [1, 3, 1, 3, 3], [1, 3, 1, 3, 4], [1, 3, 1, 4, 1], [1, 3, 1, 4, 2], [1, 3, 1, 4, 3], [1, 3, 1, 5, 1], [1, 3, 1, 5, 2], [1, 3, 1, 6, 1], [1, 3, 2, 1, 1], [1, 3, 2, 1, 2], [1, 3, 2, 1, 3], [1, 3, 2, 1, 4], [1, 3, 2, 1, 5], [1, 3, 2, 2, 1], [1, 3, 2, 2, 2], [1, 3, 2, 2, 3], [1, 3, 2, 2, 4], [1, 3, 2, 3, 1], [1, 3, 2, 3, 2], [1, 3, 2, 3, 3], [1, 3, 2, 4, 1], [1, 3, 2, 4, 2], [1, 3, 2, 5, 1], [1, 3, 3, 1, 1], [1, 3, 3, 1, 2], [1, 3, 3, 1, 3], [1, 3, 3, 1, 4], [1, 3, 3, 2, 1], [1, 3, 3, 2, 2], [1, 3, 3, 2, 3], [1, 3, 3, 3, 1], [1, 3, 3, 3, 2]]

private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  𝒜.mpr ⟨X200.down, 𝒜.mpr ⟨X201.down, 𝒜.mpr ⟨X202.down, 𝒜.mpr ⟨X203.down, 𝒜.mpr ⟨X204.down, 𝒜.mpr ⟨X205.down, 𝒜.mpr ⟨X206.down, 𝒜.mpr ⟨X207.down, 𝒜.mpr ⟨X208.down, 𝒜.mpr ⟨X209.down, 𝒜.mpr ⟨X210.down, 𝒜.mpr ⟨X211.down, 𝒜.mpr ⟨X212.down, 𝒜.mpr ⟨X213.down, 𝒜.mpr ⟨X214.down, 𝒜.mpr ⟨X215.down, 𝒜.mpr ⟨X216.down, 𝒜.mpr ⟨X217.down, 𝒜.mpr ⟨X218.down, 𝒜.mpr ⟨X219.down, 𝒜.mpr ⟨X220.down, 𝒜.mpr ⟨X221.down, 𝒜.mpr ⟨X222.down, 𝒜.mpr ⟨X223.down, 𝒜.mpr ⟨X224.down, 𝒜.mpr ⟨X225.down, 𝒜.mpr ⟨X226.down, 𝒜.mpr ⟨X227.down, 𝒜.mpr ⟨X228.down, 𝒜.mpr ⟨X229.down, 𝒜.mpr ⟨X230.down, 𝒜.mpr ⟨X231.down, 𝒜.mpr ⟨X232.down, 𝒜.mpr ⟨X233.down, 𝒜.mpr ⟨X234.down, 𝒜.mpr ⟨X235.down, 𝒜.mpr ⟨X236.down, 𝒜.mpr ⟨X237.down, 𝒜.mpr ⟨X238.down, 𝒜.mpr ⟨X239.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL6 : List (List ℕ) :=
  [[1, 3, 3, 4, 1], [1, 3, 4, 1, 1], [1, 3, 4, 1, 2], [1, 3, 4, 1, 3], [1, 3, 4, 2, 1], [1, 3, 4, 2, 2], [1, 3, 4, 3, 1], [1, 3, 5, 1, 1], [1, 3, 5, 1, 2], [1, 3, 5, 2, 1], [1, 3, 5, 3, 1], [1, 3, 6, 1, 1], [1, 3, 6, 1, 2], [1, 3, 6, 2, 1], [1, 3, 7, 1, 1], [1, 4, 1, 1, 1], [1, 4, 1, 1, 2], [1, 4, 1, 1, 3], [1, 4, 1, 1, 4], [1, 4, 1, 1, 5], [1, 4, 1, 2, 1], [1, 4, 1, 2, 2], [1, 4, 1, 2, 3], [1, 4, 1, 2, 4], [1, 4, 1, 3, 1], [1, 4, 1, 3, 2], [1, 4, 1, 3, 3], [1, 4, 1, 4, 1], [1, 4, 1, 4, 2], [1, 4, 1, 5, 1], [1, 4, 2, 1, 1], [1, 4, 2, 1, 2], [1, 4, 2, 1, 3], [1, 4, 2, 1, 4], [1, 4, 2, 2, 1], [1, 4, 2, 2, 2], [1, 4, 2, 2, 3], [1, 4, 2, 3, 1], [1, 4, 2, 3, 2], [1, 4, 2, 4, 1]]

private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  𝒜.mpr ⟨X240.down, 𝒜.mpr ⟨X241.down, 𝒜.mpr ⟨X242.down, 𝒜.mpr ⟨X243.down, 𝒜.mpr ⟨X244.down, 𝒜.mpr ⟨X245.down, 𝒜.mpr ⟨X246.down, 𝒜.mpr ⟨X247.down, 𝒜.mpr ⟨X248.down, 𝒜.mpr ⟨X249.down, 𝒜.mpr ⟨X250.down, 𝒜.mpr ⟨X251.down, 𝒜.mpr ⟨X252.down, 𝒜.mpr ⟨X253.down, 𝒜.mpr ⟨X254.down, 𝒜.mpr ⟨X255.down, 𝒜.mpr ⟨X256.down, 𝒜.mpr ⟨X257.down, 𝒜.mpr ⟨X258.down, 𝒜.mpr ⟨X259.down, 𝒜.mpr ⟨X260.down, 𝒜.mpr ⟨X261.down, 𝒜.mpr ⟨X262.down, 𝒜.mpr ⟨X263.down, 𝒜.mpr ⟨X264.down, 𝒜.mpr ⟨X265.down, 𝒜.mpr ⟨X266.down, 𝒜.mpr ⟨X267.down, 𝒜.mpr ⟨X268.down, 𝒜.mpr ⟨X269.down, 𝒜.mpr ⟨X270.down, 𝒜.mpr ⟨X271.down, 𝒜.mpr ⟨X272.down, 𝒜.mpr ⟨X273.down, 𝒜.mpr ⟨X274.down, 𝒜.mpr ⟨X275.down, 𝒜.mpr ⟨X276.down, 𝒜.mpr ⟨X277.down, 𝒜.mpr ⟨X278.down, 𝒜.mpr ⟨X279.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL7 : List (List ℕ) :=
  [[1, 4, 3, 1, 1], [1, 4, 3, 1, 2], [1, 4, 3, 1, 3], [1, 4, 3, 2, 1], [1, 4, 3, 2, 2], [1, 4, 3, 3, 1], [1, 4, 3, 4, 1], [1, 4, 4, 1, 1], [1, 4, 4, 1, 2], [1, 4, 4, 1, 3], [1, 4, 4, 2, 1], [1, 4, 4, 2, 2], [1, 4, 4, 3, 1], [1, 4, 5, 1, 1], [1, 4, 5, 1, 2], [1, 4, 5, 2, 1], [1, 4, 6, 1, 1], [1, 5, 1, 1, 1], [1, 5, 1, 1, 2], [1, 5, 1, 1, 3], [1, 5, 1, 1, 4], [1, 5, 1, 2, 1], [1, 5, 1, 2, 2], [1, 5, 1, 2, 3], [1, 5, 1, 3, 1], [1, 5, 1, 3, 2], [1, 5, 1, 4, 1], [1, 5, 1, 4, 2], [1, 5, 1, 5, 1], [1, 5, 2, 1, 1], [1, 5, 2, 1, 2], [1, 5, 2, 1, 3], [1, 5, 2, 2, 1], [1, 5, 2, 2, 2], [1, 5, 2, 2, 3], [1, 5, 2, 3, 1], [1, 5, 2, 3, 2], [1, 5, 2, 4, 1], [1, 5, 3, 1, 1], [1, 5, 3, 1, 2]]

private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  𝒜.mpr ⟨X280.down, 𝒜.mpr ⟨X281.down, 𝒜.mpr ⟨X282.down, 𝒜.mpr ⟨X283.down, 𝒜.mpr ⟨X284.down, 𝒜.mpr ⟨X285.down, 𝒜.mpr ⟨X286.down, 𝒜.mpr ⟨X287.down, 𝒜.mpr ⟨X288.down, 𝒜.mpr ⟨X289.down, 𝒜.mpr ⟨X290.down, 𝒜.mpr ⟨X291.down, 𝒜.mpr ⟨X292.down, 𝒜.mpr ⟨X293.down, 𝒜.mpr ⟨X294.down, 𝒜.mpr ⟨X295.down, 𝒜.mpr ⟨X296.down, 𝒜.mpr ⟨X297.down, 𝒜.mpr ⟨X298.down, 𝒜.mpr ⟨X299.down, 𝒜.mpr ⟨X300.down, 𝒜.mpr ⟨X301.down, 𝒜.mpr ⟨X302.down, 𝒜.mpr ⟨X303.down, 𝒜.mpr ⟨X304.down, 𝒜.mpr ⟨X305.down, 𝒜.mpr ⟨X306.down, 𝒜.mpr ⟨X307.down, 𝒜.mpr ⟨X308.down, 𝒜.mpr ⟨X309.down, 𝒜.mpr ⟨X310.down, 𝒜.mpr ⟨X311.down, 𝒜.mpr ⟨X312.down, 𝒜.mpr ⟨X313.down, 𝒜.mpr ⟨X314.down, 𝒜.mpr ⟨X315.down, 𝒜.mpr ⟨X316.down, 𝒜.mpr ⟨X317.down, 𝒜.mpr ⟨X318.down, 𝒜.mpr ⟨X319.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL8 : List (List ℕ) :=
  [[1, 5, 3, 1, 3], [1, 5, 3, 2, 1], [1, 5, 3, 2, 2], [1, 5, 3, 3, 1], [1, 5, 4, 1, 1], [1, 5, 4, 1, 2], [1, 5, 4, 2, 1], [1, 5, 5, 1, 1], [1, 6, 1, 1, 1], [1, 6, 1, 1, 2], [1, 6, 1, 1, 3], [1, 6, 1, 1, 4], [1, 6, 1, 2, 1], [1, 6, 1, 2, 2], [1, 6, 1, 2, 3], [1, 6, 1, 3, 1], [1, 6, 1, 3, 2], [1, 6, 1, 4, 1], [1, 6, 2, 1, 1], [1, 6, 2, 1, 2], [1, 6, 2, 1, 3], [1, 6, 2, 2, 1], [1, 6, 2, 2, 2], [1, 6, 2, 3, 1], [1, 6, 3, 1, 1], [1, 6, 3, 1, 2], [1, 6, 3, 2, 1], [1, 6, 4, 1, 1], [1, 7, 1, 1, 1], [1, 7, 1, 1, 2], [1, 7, 1, 1, 3], [1, 7, 1, 2, 1], [1, 7, 1, 2, 2], [1, 7, 1, 3, 1], [1, 7, 2, 1, 1], [1, 7, 2, 1, 2], [1, 7, 2, 2, 1], [1, 7, 3, 1, 1], [1, 8, 1, 1, 1], [1, 8, 1, 1, 2]]

private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  𝒜.mpr ⟨X320.down, 𝒜.mpr ⟨X321.down, 𝒜.mpr ⟨X322.down, 𝒜.mpr ⟨X323.down, 𝒜.mpr ⟨X324.down, 𝒜.mpr ⟨X325.down, 𝒜.mpr ⟨X326.down, 𝒜.mpr ⟨X327.down, 𝒜.mpr ⟨X328.down, 𝒜.mpr ⟨X329.down, 𝒜.mpr ⟨X330.down, 𝒜.mpr ⟨X331.down, 𝒜.mpr ⟨X332.down, 𝒜.mpr ⟨X333.down, 𝒜.mpr ⟨X334.down, 𝒜.mpr ⟨X335.down, 𝒜.mpr ⟨X336.down, 𝒜.mpr ⟨X337.down, 𝒜.mpr ⟨X338.down, 𝒜.mpr ⟨X339.down, 𝒜.mpr ⟨X340.down, 𝒜.mpr ⟨X341.down, 𝒜.mpr ⟨X342.down, 𝒜.mpr ⟨X343.down, 𝒜.mpr ⟨X344.down, 𝒜.mpr ⟨X345.down, 𝒜.mpr ⟨X346.down, 𝒜.mpr ⟨X347.down, 𝒜.mpr ⟨X348.down, 𝒜.mpr ⟨X349.down, 𝒜.mpr ⟨X350.down, 𝒜.mpr ⟨X351.down, 𝒜.mpr ⟨X352.down, 𝒜.mpr ⟨X353.down, 𝒜.mpr ⟨X354.down, 𝒜.mpr ⟨X355.down, 𝒜.mpr ⟨X356.down, 𝒜.mpr ⟨X357.down, 𝒜.mpr ⟨X358.down, 𝒜.mpr ⟨X359.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL9 : List (List ℕ) :=
  [[1, 8, 1, 2, 1], [1, 8, 2, 1, 1], [1, 9, 1, 1, 1], [1, 9, 1, 2, 1], [1, 9, 2, 1, 1], [1, 10, 1, 1, 1]]

private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  𝒜.mpr ⟨X360.down, 𝒜.mpr ⟨X361.down, 𝒜.mpr ⟨X362.down, 𝒜.mpr ⟨X363.down, 𝒜.mpr ⟨X364.down, 𝒜.mpr ⟨X365.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB1 : List (List ℕ) :=
  (𝒣 1 10).flatMap (fun b2 => (𝒣 1 8).flatMap (fun b3 => (𝒣 1 8).flatMap (fun b4 => (𝒣 1 7).map (fun b5 => [1, b2, b3, b4, b5]))))

private def cover1 : PLift ((allB1).filter liveP = liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3 ++ (liveL4 ++ (liveL5 ++ (liveL6 ++ (liveL7 ++ (liveL8 ++ (liveL9)))))))))) := ⟨by decide +kernel⟩

private lemma boxv1 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 1 b2 b3 b4 b5 < 2 * PF 1 b2 b3 b4 b5) (hs : PF 1 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 1 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 10 := by
    by_contra hc
    have k1 : PF 1 11 1 1 1 ≤ PF 1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 11 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 1 1 9 1 1 ≤ PF 1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 9 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 8 := by
    by_contra hc
    have k1 : PF 1 1 1 9 1 ≤ PF 1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 1 9 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 7 := by
    by_contra hc
    have k1 : PF 1 1 1 1 8 ≤ PF 1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 1 1 1 1 8 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [1, b2, b3, b4, b5] ∈ allB1 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [1, b2, b3, b4, b5] ∈ liveL0 ++ (liveL1 ++ (liveL2 ++ (liveL3 ++ (liveL4 ++ (liveL5 ++ (liveL6 ++ (liveL7 ++ (liveL8 ++ (liveL9))))))))) := by
    rw [← cover1.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  rcases 𝒤.mp hlv with h | hlv
  · exact LC0 [1, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC1 [1, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC2 [1, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC3 [1, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC4 [1, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC5 [1, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC6 [1, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC7 [1, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC8 [1, b2, b3, b4, b5] h
  exact LC9 [1, b2, b3, b4, b5] hlv

private def liveL10 : List (List ℕ) :=
  [[2, 1, 1, 1, 1], [2, 1, 1, 1, 2], [2, 1, 1, 1, 3], [2, 1, 1, 1, 4], [2, 1, 1, 1, 5], [2, 1, 1, 1, 6], [2, 1, 1, 1, 7], [2, 1, 1, 2, 1], [2, 1, 1, 2, 2], [2, 1, 1, 2, 3], [2, 1, 1, 2, 4], [2, 1, 1, 2, 5], [2, 1, 1, 2, 6], [2, 1, 1, 3, 1], [2, 1, 1, 3, 2], [2, 1, 1, 3, 3], [2, 1, 1, 3, 4], [2, 1, 1, 3, 5], [2, 1, 1, 4, 1], [2, 1, 1, 4, 2], [2, 1, 1, 4, 3], [2, 1, 1, 4, 4], [2, 1, 1, 5, 1], [2, 1, 1, 5, 2], [2, 1, 1, 5, 3], [2, 1, 1, 6, 1], [2, 1, 1, 6, 2], [2, 1, 1, 7, 1], [2, 1, 2, 1, 1], [2, 1, 2, 1, 2], [2, 1, 2, 1, 3], [2, 1, 2, 1, 4], [2, 1, 2, 1, 5], [2, 1, 2, 1, 6], [2, 1, 2, 2, 1], [2, 1, 2, 2, 2], [2, 1, 2, 2, 3], [2, 1, 2, 2, 4], [2, 1, 2, 2, 5], [2, 1, 2, 3, 1]]

private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  𝒜.mpr ⟨X366.down, 𝒜.mpr ⟨X367.down, 𝒜.mpr ⟨X368.down, 𝒜.mpr ⟨X369.down, 𝒜.mpr ⟨X370.down, 𝒜.mpr ⟨X371.down, 𝒜.mpr ⟨X372.down, 𝒜.mpr ⟨X373.down, 𝒜.mpr ⟨X374.down, 𝒜.mpr ⟨X375.down, 𝒜.mpr ⟨X376.down, 𝒜.mpr ⟨X377.down, 𝒜.mpr ⟨X378.down, 𝒜.mpr ⟨X379.down, 𝒜.mpr ⟨X380.down, 𝒜.mpr ⟨X381.down, 𝒜.mpr ⟨X382.down, 𝒜.mpr ⟨X383.down, 𝒜.mpr ⟨X384.down, 𝒜.mpr ⟨X385.down, 𝒜.mpr ⟨X386.down, 𝒜.mpr ⟨X387.down, 𝒜.mpr ⟨X388.down, 𝒜.mpr ⟨X389.down, 𝒜.mpr ⟨X390.down, 𝒜.mpr ⟨X391.down, 𝒜.mpr ⟨X392.down, 𝒜.mpr ⟨X393.down, 𝒜.mpr ⟨X394.down, 𝒜.mpr ⟨X395.down, 𝒜.mpr ⟨X396.down, 𝒜.mpr ⟨X397.down, 𝒜.mpr ⟨X398.down, 𝒜.mpr ⟨X399.down, 𝒜.mpr ⟨X400.down, 𝒜.mpr ⟨X401.down, 𝒜.mpr ⟨X402.down, 𝒜.mpr ⟨X403.down, 𝒜.mpr ⟨X404.down, 𝒜.mpr ⟨X405.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL11 : List (List ℕ) :=
  [[2, 1, 2, 3, 2], [2, 1, 2, 3, 3], [2, 1, 2, 3, 4], [2, 1, 2, 4, 1], [2, 1, 2, 4, 2], [2, 1, 2, 4, 3], [2, 1, 2, 5, 1], [2, 1, 2, 5, 2], [2, 1, 2, 6, 1], [2, 1, 3, 1, 1], [2, 1, 3, 1, 2], [2, 1, 3, 1, 3], [2, 1, 3, 1, 4], [2, 1, 3, 1, 5], [2, 1, 3, 2, 1], [2, 1, 3, 2, 2], [2, 1, 3, 2, 3], [2, 1, 3, 2, 4], [2, 1, 3, 3, 1], [2, 1, 3, 3, 2], [2, 1, 3, 3, 3], [2, 1, 3, 4, 1], [2, 1, 3, 4, 2], [2, 1, 3, 5, 1], [2, 1, 4, 1, 1], [2, 1, 4, 1, 2], [2, 1, 4, 1, 3], [2, 1, 4, 1, 4], [2, 1, 4, 2, 1], [2, 1, 4, 2, 2], [2, 1, 4, 2, 3], [2, 1, 4, 3, 1], [2, 1, 4, 3, 2], [2, 1, 4, 4, 1], [2, 1, 5, 1, 1], [2, 1, 5, 1, 2], [2, 1, 5, 1, 3], [2, 1, 5, 2, 1], [2, 1, 5, 2, 2], [2, 1, 5, 3, 1]]

private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  𝒜.mpr ⟨X406.down, 𝒜.mpr ⟨X407.down, 𝒜.mpr ⟨X408.down, 𝒜.mpr ⟨X409.down, 𝒜.mpr ⟨X410.down, 𝒜.mpr ⟨X411.down, 𝒜.mpr ⟨X412.down, 𝒜.mpr ⟨X413.down, 𝒜.mpr ⟨X414.down, 𝒜.mpr ⟨X415.down, 𝒜.mpr ⟨X416.down, 𝒜.mpr ⟨X417.down, 𝒜.mpr ⟨X418.down, 𝒜.mpr ⟨X419.down, 𝒜.mpr ⟨X420.down, 𝒜.mpr ⟨X421.down, 𝒜.mpr ⟨X422.down, 𝒜.mpr ⟨X423.down, 𝒜.mpr ⟨X424.down, 𝒜.mpr ⟨X425.down, 𝒜.mpr ⟨X426.down, 𝒜.mpr ⟨X427.down, 𝒜.mpr ⟨X428.down, 𝒜.mpr ⟨X429.down, 𝒜.mpr ⟨X430.down, 𝒜.mpr ⟨X431.down, 𝒜.mpr ⟨X432.down, 𝒜.mpr ⟨X433.down, 𝒜.mpr ⟨X434.down, 𝒜.mpr ⟨X435.down, 𝒜.mpr ⟨X436.down, 𝒜.mpr ⟨X437.down, 𝒜.mpr ⟨X438.down, 𝒜.mpr ⟨X439.down, 𝒜.mpr ⟨X440.down, 𝒜.mpr ⟨X441.down, 𝒜.mpr ⟨X442.down, 𝒜.mpr ⟨X443.down, 𝒜.mpr ⟨X444.down, 𝒜.mpr ⟨X445.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL12 : List (List ℕ) :=
  [[2, 1, 6, 1, 1], [2, 1, 6, 1, 2], [2, 1, 6, 2, 1], [2, 1, 6, 3, 1], [2, 1, 7, 1, 1], [2, 1, 7, 1, 2], [2, 1, 7, 2, 1], [2, 1, 8, 1, 1], [2, 2, 1, 1, 1], [2, 2, 1, 1, 2], [2, 2, 1, 1, 3], [2, 2, 1, 1, 4], [2, 2, 1, 1, 5], [2, 2, 1, 1, 6], [2, 2, 1, 2, 1], [2, 2, 1, 2, 2], [2, 2, 1, 2, 3], [2, 2, 1, 2, 4], [2, 2, 1, 2, 5], [2, 2, 1, 3, 1], [2, 2, 1, 3, 2], [2, 2, 1, 3, 3], [2, 2, 1, 3, 4], [2, 2, 1, 4, 1], [2, 2, 1, 4, 2], [2, 2, 1, 4, 3], [2, 2, 1, 5, 1], [2, 2, 1, 5, 2], [2, 2, 1, 6, 1], [2, 2, 2, 1, 1], [2, 2, 2, 1, 2], [2, 2, 2, 1, 3], [2, 2, 2, 1, 4], [2, 2, 2, 1, 5], [2, 2, 2, 2, 1], [2, 2, 2, 2, 2], [2, 2, 2, 2, 3], [2, 2, 2, 2, 4], [2, 2, 2, 3, 1], [2, 2, 2, 3, 2]]

private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  𝒜.mpr ⟨X446.down, 𝒜.mpr ⟨X447.down, 𝒜.mpr ⟨X448.down, 𝒜.mpr ⟨X449.down, 𝒜.mpr ⟨X450.down, 𝒜.mpr ⟨X451.down, 𝒜.mpr ⟨X452.down, 𝒜.mpr ⟨X453.down, 𝒜.mpr ⟨X454.down, 𝒜.mpr ⟨X455.down, 𝒜.mpr ⟨X456.down, 𝒜.mpr ⟨X457.down, 𝒜.mpr ⟨X458.down, 𝒜.mpr ⟨X459.down, 𝒜.mpr ⟨X460.down, 𝒜.mpr ⟨X461.down, 𝒜.mpr ⟨X462.down, 𝒜.mpr ⟨X463.down, 𝒜.mpr ⟨X464.down, 𝒜.mpr ⟨X465.down, 𝒜.mpr ⟨X466.down, 𝒜.mpr ⟨X467.down, 𝒜.mpr ⟨X468.down, 𝒜.mpr ⟨X469.down, 𝒜.mpr ⟨X470.down, 𝒜.mpr ⟨X471.down, 𝒜.mpr ⟨X472.down, 𝒜.mpr ⟨X473.down, 𝒜.mpr ⟨X474.down, 𝒜.mpr ⟨X475.down, 𝒜.mpr ⟨X476.down, 𝒜.mpr ⟨X477.down, 𝒜.mpr ⟨X478.down, 𝒜.mpr ⟨X479.down, 𝒜.mpr ⟨X480.down, 𝒜.mpr ⟨X481.down, 𝒜.mpr ⟨X482.down, 𝒜.mpr ⟨X483.down, 𝒜.mpr ⟨X484.down, 𝒜.mpr ⟨X485.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL13 : List (List ℕ) :=
  [[2, 2, 2, 3, 3], [2, 2, 2, 4, 1], [2, 2, 2, 4, 2], [2, 2, 2, 5, 1], [2, 2, 3, 1, 1], [2, 2, 3, 1, 2], [2, 2, 3, 1, 3], [2, 2, 3, 1, 4], [2, 2, 3, 2, 1], [2, 2, 3, 2, 2], [2, 2, 3, 2, 3], [2, 2, 3, 3, 1], [2, 2, 3, 3, 2], [2, 2, 3, 4, 1], [2, 2, 4, 1, 1], [2, 2, 4, 1, 2], [2, 2, 4, 1, 3], [2, 2, 4, 2, 1], [2, 2, 4, 2, 2], [2, 2, 4, 3, 1], [2, 2, 4, 4, 1], [2, 2, 5, 1, 1], [2, 2, 5, 1, 2], [2, 2, 5, 1, 3], [2, 2, 5, 2, 1], [2, 2, 5, 2, 2], [2, 2, 5, 3, 1], [2, 2, 6, 1, 1], [2, 2, 6, 1, 2], [2, 2, 6, 2, 1], [2, 2, 7, 1, 1], [2, 3, 1, 1, 1], [2, 3, 1, 1, 2], [2, 3, 1, 1, 3], [2, 3, 1, 1, 4], [2, 3, 1, 1, 5], [2, 3, 1, 2, 1], [2, 3, 1, 2, 2], [2, 3, 1, 2, 3], [2, 3, 1, 2, 4]]

private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  𝒜.mpr ⟨X486.down, 𝒜.mpr ⟨X487.down, 𝒜.mpr ⟨X488.down, 𝒜.mpr ⟨X489.down, 𝒜.mpr ⟨X490.down, 𝒜.mpr ⟨X491.down, 𝒜.mpr ⟨X492.down, 𝒜.mpr ⟨X493.down, 𝒜.mpr ⟨X494.down, 𝒜.mpr ⟨X495.down, 𝒜.mpr ⟨X496.down, 𝒜.mpr ⟨X497.down, 𝒜.mpr ⟨X498.down, 𝒜.mpr ⟨X499.down, 𝒜.mpr ⟨X500.down, 𝒜.mpr ⟨X501.down, 𝒜.mpr ⟨X502.down, 𝒜.mpr ⟨X503.down, 𝒜.mpr ⟨X504.down, 𝒜.mpr ⟨X505.down, 𝒜.mpr ⟨X506.down, 𝒜.mpr ⟨X507.down, 𝒜.mpr ⟨X508.down, 𝒜.mpr ⟨X509.down, 𝒜.mpr ⟨X510.down, 𝒜.mpr ⟨X511.down, 𝒜.mpr ⟨X512.down, 𝒜.mpr ⟨X513.down, 𝒜.mpr ⟨X514.down, 𝒜.mpr ⟨X515.down, 𝒜.mpr ⟨X516.down, 𝒜.mpr ⟨X517.down, 𝒜.mpr ⟨X518.down, 𝒜.mpr ⟨X519.down, 𝒜.mpr ⟨X520.down, 𝒜.mpr ⟨X521.down, 𝒜.mpr ⟨X522.down, 𝒜.mpr ⟨X523.down, 𝒜.mpr ⟨X524.down, 𝒜.mpr ⟨X525.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL14 : List (List ℕ) :=
  [[2, 3, 1, 3, 1], [2, 3, 1, 3, 2], [2, 3, 1, 3, 3], [2, 3, 1, 4, 1], [2, 3, 1, 4, 2], [2, 3, 1, 5, 1], [2, 3, 1, 6, 1], [2, 3, 2, 1, 1], [2, 3, 2, 1, 2], [2, 3, 2, 1, 3], [2, 3, 2, 1, 4], [2, 3, 2, 2, 1], [2, 3, 2, 2, 2], [2, 3, 2, 2, 3], [2, 3, 2, 3, 1], [2, 3, 2, 3, 2], [2, 3, 2, 4, 1], [2, 3, 2, 4, 2], [2, 3, 2, 5, 1], [2, 3, 3, 1, 1], [2, 3, 3, 1, 2], [2, 3, 3, 1, 3], [2, 3, 3, 2, 1], [2, 3, 3, 2, 2], [2, 3, 3, 2, 3], [2, 3, 3, 3, 1], [2, 3, 3, 3, 2], [2, 3, 3, 4, 1], [2, 3, 4, 1, 1], [2, 3, 4, 1, 2], [2, 3, 4, 1, 3], [2, 3, 4, 2, 1], [2, 3, 4, 2, 2], [2, 3, 4, 3, 1], [2, 3, 5, 1, 1], [2, 3, 5, 1, 2], [2, 3, 5, 2, 1], [2, 3, 6, 1, 1], [2, 4, 1, 1, 1], [2, 4, 1, 1, 2]]

private lemma LC14 : ∀ l ∈ liveL14, boxL l = true :=
  𝒜.mpr ⟨X526.down, 𝒜.mpr ⟨X527.down, 𝒜.mpr ⟨X528.down, 𝒜.mpr ⟨X529.down, 𝒜.mpr ⟨X530.down, 𝒜.mpr ⟨X531.down, 𝒜.mpr ⟨X532.down, 𝒜.mpr ⟨X533.down, 𝒜.mpr ⟨X534.down, 𝒜.mpr ⟨X535.down, 𝒜.mpr ⟨X536.down, 𝒜.mpr ⟨X537.down, 𝒜.mpr ⟨X538.down, 𝒜.mpr ⟨X539.down, 𝒜.mpr ⟨X540.down, 𝒜.mpr ⟨X541.down, 𝒜.mpr ⟨X542.down, 𝒜.mpr ⟨X543.down, 𝒜.mpr ⟨X544.down, 𝒜.mpr ⟨X545.down, 𝒜.mpr ⟨X546.down, 𝒜.mpr ⟨X547.down, 𝒜.mpr ⟨X548.down, 𝒜.mpr ⟨X549.down, 𝒜.mpr ⟨X550.down, 𝒜.mpr ⟨X551.down, 𝒜.mpr ⟨X552.down, 𝒜.mpr ⟨X553.down, 𝒜.mpr ⟨X554.down, 𝒜.mpr ⟨X555.down, 𝒜.mpr ⟨X556.down, 𝒜.mpr ⟨X557.down, 𝒜.mpr ⟨X558.down, 𝒜.mpr ⟨X559.down, 𝒜.mpr ⟨X560.down, 𝒜.mpr ⟨X561.down, 𝒜.mpr ⟨X562.down, 𝒜.mpr ⟨X563.down, 𝒜.mpr ⟨X564.down, 𝒜.mpr ⟨X565.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL15 : List (List ℕ) :=
  [[2, 4, 1, 1, 3], [2, 4, 1, 1, 4], [2, 4, 1, 2, 1], [2, 4, 1, 2, 2], [2, 4, 1, 2, 3], [2, 4, 1, 2, 4], [2, 4, 1, 3, 1], [2, 4, 1, 3, 2], [2, 4, 1, 3, 3], [2, 4, 1, 4, 1], [2, 4, 1, 4, 2], [2, 4, 1, 5, 1], [2, 4, 2, 1, 1], [2, 4, 2, 1, 2], [2, 4, 2, 1, 3], [2, 4, 2, 1, 4], [2, 4, 2, 2, 1], [2, 4, 2, 2, 2], [2, 4, 2, 2, 3], [2, 4, 2, 3, 1], [2, 4, 2, 3, 2], [2, 4, 2, 4, 1], [2, 4, 3, 1, 1], [2, 4, 3, 1, 2], [2, 4, 3, 1, 3], [2, 4, 3, 2, 1], [2, 4, 3, 2, 2], [2, 4, 3, 3, 1], [2, 4, 4, 1, 1], [2, 4, 4, 1, 2], [2, 4, 4, 2, 1], [2, 4, 5, 1, 1], [2, 5, 1, 1, 1], [2, 5, 1, 1, 2], [2, 5, 1, 1, 3], [2, 5, 1, 1, 4], [2, 5, 1, 2, 1], [2, 5, 1, 2, 2], [2, 5, 1, 2, 3], [2, 5, 1, 3, 1]]

private lemma LC15 : ∀ l ∈ liveL15, boxL l = true :=
  𝒜.mpr ⟨X566.down, 𝒜.mpr ⟨X567.down, 𝒜.mpr ⟨X568.down, 𝒜.mpr ⟨X569.down, 𝒜.mpr ⟨X570.down, 𝒜.mpr ⟨X571.down, 𝒜.mpr ⟨X572.down, 𝒜.mpr ⟨X573.down, 𝒜.mpr ⟨X574.down, 𝒜.mpr ⟨X575.down, 𝒜.mpr ⟨X576.down, 𝒜.mpr ⟨X577.down, 𝒜.mpr ⟨X578.down, 𝒜.mpr ⟨X579.down, 𝒜.mpr ⟨X580.down, 𝒜.mpr ⟨X581.down, 𝒜.mpr ⟨X582.down, 𝒜.mpr ⟨X583.down, 𝒜.mpr ⟨X584.down, 𝒜.mpr ⟨X585.down, 𝒜.mpr ⟨X586.down, 𝒜.mpr ⟨X587.down, 𝒜.mpr ⟨X588.down, 𝒜.mpr ⟨X589.down, 𝒜.mpr ⟨X590.down, 𝒜.mpr ⟨X591.down, 𝒜.mpr ⟨X592.down, 𝒜.mpr ⟨X593.down, 𝒜.mpr ⟨X594.down, 𝒜.mpr ⟨X595.down, 𝒜.mpr ⟨X596.down, 𝒜.mpr ⟨X597.down, 𝒜.mpr ⟨X598.down, 𝒜.mpr ⟨X599.down, 𝒜.mpr ⟨X600.down, 𝒜.mpr ⟨X601.down, 𝒜.mpr ⟨X602.down, 𝒜.mpr ⟨X603.down, 𝒜.mpr ⟨X604.down, 𝒜.mpr ⟨X605.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL16 : List (List ℕ) :=
  [[2, 5, 1, 3, 2], [2, 5, 1, 4, 1], [2, 5, 2, 1, 1], [2, 5, 2, 1, 2], [2, 5, 2, 1, 3], [2, 5, 2, 2, 1], [2, 5, 2, 2, 2], [2, 5, 2, 3, 1], [2, 5, 3, 1, 1], [2, 5, 3, 1, 2], [2, 5, 3, 2, 1], [2, 5, 4, 1, 1], [2, 6, 1, 1, 1], [2, 6, 1, 1, 2], [2, 6, 1, 1, 3], [2, 6, 1, 2, 1], [2, 6, 1, 2, 2], [2, 6, 1, 3, 1], [2, 6, 2, 1, 1], [2, 6, 2, 1, 2], [2, 6, 2, 2, 1], [2, 6, 3, 1, 1], [2, 6, 4, 1, 1], [2, 7, 1, 1, 1], [2, 7, 1, 1, 2], [2, 7, 1, 2, 1], [2, 7, 2, 1, 1], [2, 7, 2, 2, 1], [2, 7, 3, 1, 1], [2, 8, 1, 1, 1], [2, 8, 1, 1, 2], [2, 8, 1, 2, 1], [2, 8, 2, 1, 1], [2, 9, 1, 1, 1]]

private lemma LC16 : ∀ l ∈ liveL16, boxL l = true :=
  𝒜.mpr ⟨X606.down, 𝒜.mpr ⟨X607.down, 𝒜.mpr ⟨X608.down, 𝒜.mpr ⟨X609.down, 𝒜.mpr ⟨X610.down, 𝒜.mpr ⟨X611.down, 𝒜.mpr ⟨X612.down, 𝒜.mpr ⟨X613.down, 𝒜.mpr ⟨X614.down, 𝒜.mpr ⟨X615.down, 𝒜.mpr ⟨X616.down, 𝒜.mpr ⟨X617.down, 𝒜.mpr ⟨X618.down, 𝒜.mpr ⟨X619.down, 𝒜.mpr ⟨X620.down, 𝒜.mpr ⟨X621.down, 𝒜.mpr ⟨X622.down, 𝒜.mpr ⟨X623.down, 𝒜.mpr ⟨X624.down, 𝒜.mpr ⟨X625.down, 𝒜.mpr ⟨X626.down, 𝒜.mpr ⟨X627.down, 𝒜.mpr ⟨X628.down, 𝒜.mpr ⟨X629.down, 𝒜.mpr ⟨X630.down, 𝒜.mpr ⟨X631.down, 𝒜.mpr ⟨X632.down, 𝒜.mpr ⟨X633.down, 𝒜.mpr ⟨X634.down, 𝒜.mpr ⟨X635.down, 𝒜.mpr ⟨X636.down, 𝒜.mpr ⟨X637.down, 𝒜.mpr ⟨X638.down, 𝒜.mpr ⟨X639.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB2 : List (List ℕ) :=
  (𝒣 1 9).flatMap (fun b2 => (𝒣 1 8).flatMap (fun b3 => (𝒣 1 7).flatMap (fun b4 => (𝒣 1 7).map (fun b5 => [2, b2, b3, b4, b5]))))

private def cover2 : PLift ((allB2).filter liveP = liveL10 ++ (liveL11 ++ (liveL12 ++ (liveL13 ++ (liveL14 ++ (liveL15 ++ (liveL16))))))) := ⟨by decide +kernel⟩

private lemma boxv2 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 2 b2 b3 b4 b5 < 2 * PF 2 b2 b3 b4 b5) (hs : PF 2 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 2 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 9 := by
    by_contra hc
    have k1 : PF 2 10 1 1 1 ≤ PF 2 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 10 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 8 := by
    by_contra hc
    have k1 : PF 2 1 9 1 1 ≤ PF 2 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 9 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 7 := by
    by_contra hc
    have k1 : PF 2 1 1 8 1 ≤ PF 2 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 8 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 7 := by
    by_contra hc
    have k1 : PF 2 1 1 1 8 ≤ PF 2 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 2 1 1 1 8 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [2, b2, b3, b4, b5] ∈ allB2 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [2, b2, b3, b4, b5] ∈ liveL10 ++ (liveL11 ++ (liveL12 ++ (liveL13 ++ (liveL14 ++ (liveL15 ++ (liveL16)))))) := by
    rw [← cover2.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  rcases 𝒤.mp hlv with h | hlv
  · exact LC10 [2, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC11 [2, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC12 [2, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC13 [2, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC14 [2, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC15 [2, b2, b3, b4, b5] h
  exact LC16 [2, b2, b3, b4, b5] hlv

private def liveL17 : List (List ℕ) :=
  [[3, 1, 1, 1, 1], [3, 1, 1, 1, 2], [3, 1, 1, 1, 3], [3, 1, 1, 1, 4], [3, 1, 1, 1, 5], [3, 1, 1, 1, 6], [3, 1, 1, 2, 1], [3, 1, 1, 2, 2], [3, 1, 1, 2, 3], [3, 1, 1, 2, 4], [3, 1, 1, 2, 5], [3, 1, 1, 3, 1], [3, 1, 1, 3, 2], [3, 1, 1, 3, 3], [3, 1, 1, 3, 4], [3, 1, 1, 4, 1], [3, 1, 1, 4, 2], [3, 1, 1, 4, 3], [3, 1, 1, 5, 1], [3, 1, 1, 5, 2], [3, 1, 1, 6, 1], [3, 1, 2, 1, 1], [3, 1, 2, 1, 2], [3, 1, 2, 1, 3], [3, 1, 2, 1, 4], [3, 1, 2, 1, 5], [3, 1, 2, 2, 1], [3, 1, 2, 2, 2], [3, 1, 2, 2, 3], [3, 1, 2, 2, 4], [3, 1, 2, 3, 1], [3, 1, 2, 3, 2], [3, 1, 2, 3, 3], [3, 1, 2, 4, 1], [3, 1, 2, 4, 2], [3, 1, 2, 5, 1], [3, 1, 2, 6, 1], [3, 1, 3, 1, 1], [3, 1, 3, 1, 2], [3, 1, 3, 1, 3]]

private lemma LC17 : ∀ l ∈ liveL17, boxL l = true :=
  𝒜.mpr ⟨X640.down, 𝒜.mpr ⟨X641.down, 𝒜.mpr ⟨X642.down, 𝒜.mpr ⟨X643.down, 𝒜.mpr ⟨X644.down, 𝒜.mpr ⟨X645.down, 𝒜.mpr ⟨X646.down, 𝒜.mpr ⟨X647.down, 𝒜.mpr ⟨X648.down, 𝒜.mpr ⟨X649.down, 𝒜.mpr ⟨X650.down, 𝒜.mpr ⟨X651.down, 𝒜.mpr ⟨X652.down, 𝒜.mpr ⟨X653.down, 𝒜.mpr ⟨X654.down, 𝒜.mpr ⟨X655.down, 𝒜.mpr ⟨X656.down, 𝒜.mpr ⟨X657.down, 𝒜.mpr ⟨X658.down, 𝒜.mpr ⟨X659.down, 𝒜.mpr ⟨X660.down, 𝒜.mpr ⟨X661.down, 𝒜.mpr ⟨X662.down, 𝒜.mpr ⟨X663.down, 𝒜.mpr ⟨X664.down, 𝒜.mpr ⟨X665.down, 𝒜.mpr ⟨X666.down, 𝒜.mpr ⟨X667.down, 𝒜.mpr ⟨X668.down, 𝒜.mpr ⟨X669.down, 𝒜.mpr ⟨X670.down, 𝒜.mpr ⟨X671.down, 𝒜.mpr ⟨X672.down, 𝒜.mpr ⟨X673.down, 𝒜.mpr ⟨X674.down, 𝒜.mpr ⟨X675.down, 𝒜.mpr ⟨X676.down, 𝒜.mpr ⟨X677.down, 𝒜.mpr ⟨X678.down, 𝒜.mpr ⟨X679.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL18 : List (List ℕ) :=
  [[3, 1, 3, 1, 4], [3, 1, 3, 2, 1], [3, 1, 3, 2, 2], [3, 1, 3, 2, 3], [3, 1, 3, 3, 1], [3, 1, 3, 3, 2], [3, 1, 3, 4, 1], [3, 1, 3, 4, 2], [3, 1, 3, 5, 1], [3, 1, 4, 1, 1], [3, 1, 4, 1, 2], [3, 1, 4, 1, 3], [3, 1, 4, 2, 1], [3, 1, 4, 2, 2], [3, 1, 4, 2, 3], [3, 1, 4, 3, 1], [3, 1, 4, 3, 2], [3, 1, 4, 4, 1], [3, 1, 5, 1, 1], [3, 1, 5, 1, 2], [3, 1, 5, 1, 3], [3, 1, 5, 2, 1], [3, 1, 5, 2, 2], [3, 1, 5, 3, 1], [3, 1, 6, 1, 1], [3, 1, 6, 1, 2], [3, 1, 6, 2, 1], [3, 1, 7, 1, 1], [3, 2, 1, 1, 1], [3, 2, 1, 1, 2], [3, 2, 1, 1, 3], [3, 2, 1, 1, 4], [3, 2, 1, 1, 5], [3, 2, 1, 2, 1], [3, 2, 1, 2, 2], [3, 2, 1, 2, 3], [3, 2, 1, 2, 4], [3, 2, 1, 3, 1], [3, 2, 1, 3, 2], [3, 2, 1, 3, 3]]

private lemma LC18 : ∀ l ∈ liveL18, boxL l = true :=
  𝒜.mpr ⟨X680.down, 𝒜.mpr ⟨X681.down, 𝒜.mpr ⟨X682.down, 𝒜.mpr ⟨X683.down, 𝒜.mpr ⟨X684.down, 𝒜.mpr ⟨X685.down, 𝒜.mpr ⟨X686.down, 𝒜.mpr ⟨X687.down, 𝒜.mpr ⟨X688.down, 𝒜.mpr ⟨X689.down, 𝒜.mpr ⟨X690.down, 𝒜.mpr ⟨X691.down, 𝒜.mpr ⟨X692.down, 𝒜.mpr ⟨X693.down, 𝒜.mpr ⟨X694.down, 𝒜.mpr ⟨X695.down, 𝒜.mpr ⟨X696.down, 𝒜.mpr ⟨X697.down, 𝒜.mpr ⟨X698.down, 𝒜.mpr ⟨X699.down, 𝒜.mpr ⟨X700.down, 𝒜.mpr ⟨X701.down, 𝒜.mpr ⟨X702.down, 𝒜.mpr ⟨X703.down, 𝒜.mpr ⟨X704.down, 𝒜.mpr ⟨X705.down, 𝒜.mpr ⟨X706.down, 𝒜.mpr ⟨X707.down, 𝒜.mpr ⟨X708.down, 𝒜.mpr ⟨X709.down, 𝒜.mpr ⟨X710.down, 𝒜.mpr ⟨X711.down, 𝒜.mpr ⟨X712.down, 𝒜.mpr ⟨X713.down, 𝒜.mpr ⟨X714.down, 𝒜.mpr ⟨X715.down, 𝒜.mpr ⟨X716.down, 𝒜.mpr ⟨X717.down, 𝒜.mpr ⟨X718.down, 𝒜.mpr ⟨X719.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL19 : List (List ℕ) :=
  [[3, 2, 1, 4, 1], [3, 2, 1, 4, 2], [3, 2, 1, 4, 3], [3, 2, 1, 5, 1], [3, 2, 1, 5, 2], [3, 2, 1, 6, 1], [3, 2, 2, 1, 1], [3, 2, 2, 1, 2], [3, 2, 2, 1, 3], [3, 2, 2, 1, 4], [3, 2, 2, 2, 1], [3, 2, 2, 2, 2], [3, 2, 2, 2, 3], [3, 2, 2, 2, 4], [3, 2, 2, 3, 1], [3, 2, 2, 3, 2], [3, 2, 2, 3, 3], [3, 2, 2, 4, 1], [3, 2, 2, 4, 2], [3, 2, 2, 5, 1], [3, 2, 3, 1, 1], [3, 2, 3, 1, 2], [3, 2, 3, 1, 3], [3, 2, 3, 1, 4], [3, 2, 3, 2, 1], [3, 2, 3, 2, 2], [3, 2, 3, 2, 3], [3, 2, 3, 3, 1], [3, 2, 3, 3, 2], [3, 2, 3, 4, 1], [3, 2, 4, 1, 1], [3, 2, 4, 1, 2], [3, 2, 4, 1, 3], [3, 2, 4, 2, 1], [3, 2, 4, 2, 2], [3, 2, 4, 3, 1], [3, 2, 5, 1, 1], [3, 2, 5, 1, 2], [3, 2, 5, 2, 1], [3, 2, 6, 1, 1]]

private lemma LC19 : ∀ l ∈ liveL19, boxL l = true :=
  𝒜.mpr ⟨X720.down, 𝒜.mpr ⟨X721.down, 𝒜.mpr ⟨X722.down, 𝒜.mpr ⟨X723.down, 𝒜.mpr ⟨X724.down, 𝒜.mpr ⟨X725.down, 𝒜.mpr ⟨X726.down, 𝒜.mpr ⟨X727.down, 𝒜.mpr ⟨X728.down, 𝒜.mpr ⟨X729.down, 𝒜.mpr ⟨X730.down, 𝒜.mpr ⟨X731.down, 𝒜.mpr ⟨X732.down, 𝒜.mpr ⟨X733.down, 𝒜.mpr ⟨X734.down, 𝒜.mpr ⟨X735.down, 𝒜.mpr ⟨X736.down, 𝒜.mpr ⟨X737.down, 𝒜.mpr ⟨X738.down, 𝒜.mpr ⟨X739.down, 𝒜.mpr ⟨X740.down, 𝒜.mpr ⟨X741.down, 𝒜.mpr ⟨X742.down, 𝒜.mpr ⟨X743.down, 𝒜.mpr ⟨X744.down, 𝒜.mpr ⟨X745.down, 𝒜.mpr ⟨X746.down, 𝒜.mpr ⟨X747.down, 𝒜.mpr ⟨X748.down, 𝒜.mpr ⟨X749.down, 𝒜.mpr ⟨X750.down, 𝒜.mpr ⟨X751.down, 𝒜.mpr ⟨X752.down, 𝒜.mpr ⟨X753.down, 𝒜.mpr ⟨X754.down, 𝒜.mpr ⟨X755.down, 𝒜.mpr ⟨X756.down, 𝒜.mpr ⟨X757.down, 𝒜.mpr ⟨X758.down, 𝒜.mpr ⟨X759.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL20 : List (List ℕ) :=
  [[3, 3, 1, 1, 1], [3, 3, 1, 1, 2], [3, 3, 1, 1, 3], [3, 3, 1, 1, 4], [3, 3, 1, 1, 5], [3, 3, 1, 2, 1], [3, 3, 1, 2, 2], [3, 3, 1, 2, 3], [3, 3, 1, 2, 4], [3, 3, 1, 3, 1], [3, 3, 1, 3, 2], [3, 3, 1, 3, 3], [3, 3, 1, 4, 1], [3, 3, 1, 4, 2], [3, 3, 1, 5, 1], [3, 3, 2, 1, 1], [3, 3, 2, 1, 2], [3, 3, 2, 1, 3], [3, 3, 2, 1, 4], [3, 3, 2, 2, 1], [3, 3, 2, 2, 2], [3, 3, 2, 2, 3], [3, 3, 2, 3, 1], [3, 3, 2, 3, 2], [3, 3, 2, 4, 1], [3, 3, 3, 1, 1], [3, 3, 3, 1, 2], [3, 3, 3, 1, 3], [3, 3, 3, 2, 1], [3, 3, 3, 2, 2], [3, 3, 3, 3, 1], [3, 3, 4, 1, 1], [3, 3, 4, 1, 2], [3, 3, 4, 2, 1], [3, 3, 5, 1, 1], [3, 4, 1, 1, 1], [3, 4, 1, 1, 2], [3, 4, 1, 1, 3], [3, 4, 1, 1, 4], [3, 4, 1, 2, 1]]

private lemma LC20 : ∀ l ∈ liveL20, boxL l = true :=
  𝒜.mpr ⟨X760.down, 𝒜.mpr ⟨X761.down, 𝒜.mpr ⟨X762.down, 𝒜.mpr ⟨X763.down, 𝒜.mpr ⟨X764.down, 𝒜.mpr ⟨X765.down, 𝒜.mpr ⟨X766.down, 𝒜.mpr ⟨X767.down, 𝒜.mpr ⟨X768.down, 𝒜.mpr ⟨X769.down, 𝒜.mpr ⟨X770.down, 𝒜.mpr ⟨X771.down, 𝒜.mpr ⟨X772.down, 𝒜.mpr ⟨X773.down, 𝒜.mpr ⟨X774.down, 𝒜.mpr ⟨X775.down, 𝒜.mpr ⟨X776.down, 𝒜.mpr ⟨X777.down, 𝒜.mpr ⟨X778.down, 𝒜.mpr ⟨X779.down, 𝒜.mpr ⟨X780.down, 𝒜.mpr ⟨X781.down, 𝒜.mpr ⟨X782.down, 𝒜.mpr ⟨X783.down, 𝒜.mpr ⟨X784.down, 𝒜.mpr ⟨X785.down, 𝒜.mpr ⟨X786.down, 𝒜.mpr ⟨X787.down, 𝒜.mpr ⟨X788.down, 𝒜.mpr ⟨X789.down, 𝒜.mpr ⟨X790.down, 𝒜.mpr ⟨X791.down, 𝒜.mpr ⟨X792.down, 𝒜.mpr ⟨X793.down, 𝒜.mpr ⟨X794.down, 𝒜.mpr ⟨X795.down, 𝒜.mpr ⟨X796.down, 𝒜.mpr ⟨X797.down, 𝒜.mpr ⟨X798.down, 𝒜.mpr ⟨X799.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL21 : List (List ℕ) :=
  [[3, 4, 1, 2, 2], [3, 4, 1, 2, 3], [3, 4, 1, 3, 1], [3, 4, 1, 3, 2], [3, 4, 1, 4, 1], [3, 4, 2, 1, 1], [3, 4, 2, 1, 2], [3, 4, 2, 1, 3], [3, 4, 2, 2, 1], [3, 4, 2, 2, 2], [3, 4, 2, 3, 1], [3, 4, 3, 1, 1], [3, 4, 3, 1, 2], [3, 4, 3, 2, 1], [3, 4, 4, 1, 1], [3, 4, 5, 1, 1], [3, 5, 1, 1, 1], [3, 5, 1, 1, 2], [3, 5, 1, 1, 3], [3, 5, 1, 2, 1], [3, 5, 1, 2, 2], [3, 5, 1, 3, 1], [3, 5, 2, 1, 1], [3, 5, 2, 1, 2], [3, 5, 2, 2, 1], [3, 5, 3, 1, 1], [3, 5, 3, 2, 1], [3, 5, 4, 1, 1], [3, 6, 1, 1, 1], [3, 6, 1, 1, 2], [3, 6, 1, 2, 1], [3, 6, 1, 2, 2], [3, 6, 1, 3, 1], [3, 6, 2, 1, 1], [3, 6, 2, 1, 2], [3, 6, 2, 2, 1], [3, 6, 3, 1, 1], [3, 7, 1, 1, 1], [3, 7, 1, 1, 2], [3, 7, 1, 2, 1]]

private lemma LC21 : ∀ l ∈ liveL21, boxL l = true :=
  𝒜.mpr ⟨X800.down, 𝒜.mpr ⟨X801.down, 𝒜.mpr ⟨X802.down, 𝒜.mpr ⟨X803.down, 𝒜.mpr ⟨X804.down, 𝒜.mpr ⟨X805.down, 𝒜.mpr ⟨X806.down, 𝒜.mpr ⟨X807.down, 𝒜.mpr ⟨X808.down, 𝒜.mpr ⟨X809.down, 𝒜.mpr ⟨X810.down, 𝒜.mpr ⟨X811.down, 𝒜.mpr ⟨X812.down, 𝒜.mpr ⟨X813.down, 𝒜.mpr ⟨X814.down, 𝒜.mpr ⟨X815.down, 𝒜.mpr ⟨X816.down, 𝒜.mpr ⟨X817.down, 𝒜.mpr ⟨X818.down, 𝒜.mpr ⟨X819.down, 𝒜.mpr ⟨X820.down, 𝒜.mpr ⟨X821.down, 𝒜.mpr ⟨X822.down, 𝒜.mpr ⟨X823.down, 𝒜.mpr ⟨X824.down, 𝒜.mpr ⟨X825.down, 𝒜.mpr ⟨X826.down, 𝒜.mpr ⟨X827.down, 𝒜.mpr ⟨X828.down, 𝒜.mpr ⟨X829.down, 𝒜.mpr ⟨X830.down, 𝒜.mpr ⟨X831.down, 𝒜.mpr ⟨X832.down, 𝒜.mpr ⟨X833.down, 𝒜.mpr ⟨X834.down, 𝒜.mpr ⟨X835.down, 𝒜.mpr ⟨X836.down, 𝒜.mpr ⟨X837.down, 𝒜.mpr ⟨X838.down, 𝒜.mpr ⟨X839.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL22 : List (List ℕ) :=
  [[3, 7, 2, 1, 1], [3, 8, 1, 1, 1]]

private lemma LC22 : ∀ l ∈ liveL22, boxL l = true :=
  𝒜.mpr ⟨X840.down, 𝒜.mpr ⟨X841.down, fun _ h => nomatch h⟩⟩

private def allB3 : List (List ℕ) :=
  (𝒣 1 8).flatMap (fun b2 => (𝒣 1 7).flatMap (fun b3 => (𝒣 1 6).flatMap (fun b4 => (𝒣 1 6).map (fun b5 => [3, b2, b3, b4, b5]))))

private def cover3 : PLift ((allB3).filter liveP = liveL17 ++ (liveL18 ++ (liveL19 ++ (liveL20 ++ (liveL21 ++ (liveL22)))))) := ⟨by decide +kernel⟩

private lemma boxv3 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 3 b2 b3 b4 b5 < 2 * PF 3 b2 b3 b4 b5) (hs : PF 3 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 3 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 8 := by
    by_contra hc
    have k1 : PF 3 9 1 1 1 ≤ PF 3 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 9 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 1 8 1 1 ≤ PF 3 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 8 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 1 1 7 1 ≤ PF 3 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 7 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 6 := by
    by_contra hc
    have k1 : PF 3 1 1 1 7 ≤ PF 3 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 1 1 1 7 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [3, b2, b3, b4, b5] ∈ allB3 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [3, b2, b3, b4, b5] ∈ liveL17 ++ (liveL18 ++ (liveL19 ++ (liveL20 ++ (liveL21 ++ (liveL22))))) := by
    rw [← cover3.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  rcases 𝒤.mp hlv with h | hlv
  · exact LC17 [3, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC18 [3, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC19 [3, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC20 [3, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC21 [3, b2, b3, b4, b5] h
  exact LC22 [3, b2, b3, b4, b5] hlv

private def liveL23 : List (List ℕ) :=
  [[4, 1, 1, 1, 1], [4, 1, 1, 1, 2], [4, 1, 1, 1, 3], [4, 1, 1, 1, 4], [4, 1, 1, 1, 5], [4, 1, 1, 2, 1], [4, 1, 1, 2, 2], [4, 1, 1, 2, 3], [4, 1, 1, 2, 4], [4, 1, 1, 3, 1], [4, 1, 1, 3, 2], [4, 1, 1, 3, 3], [4, 1, 1, 3, 4], [4, 1, 1, 4, 1], [4, 1, 1, 4, 2], [4, 1, 1, 4, 3], [4, 1, 1, 5, 1], [4, 1, 1, 5, 2], [4, 1, 1, 6, 1], [4, 1, 2, 1, 1], [4, 1, 2, 1, 2], [4, 1, 2, 1, 3], [4, 1, 2, 1, 4], [4, 1, 2, 1, 5], [4, 1, 2, 2, 1], [4, 1, 2, 2, 2], [4, 1, 2, 2, 3], [4, 1, 2, 2, 4], [4, 1, 2, 3, 1], [4, 1, 2, 3, 2], [4, 1, 2, 3, 3], [4, 1, 2, 4, 1], [4, 1, 2, 4, 2], [4, 1, 2, 5, 1], [4, 1, 3, 1, 1], [4, 1, 3, 1, 2], [4, 1, 3, 1, 3], [4, 1, 3, 1, 4], [4, 1, 3, 2, 1], [4, 1, 3, 2, 2]]

private lemma LC23 : ∀ l ∈ liveL23, boxL l = true :=
  𝒜.mpr ⟨X842.down, 𝒜.mpr ⟨X843.down, 𝒜.mpr ⟨X844.down, 𝒜.mpr ⟨X845.down, 𝒜.mpr ⟨X846.down, 𝒜.mpr ⟨X847.down, 𝒜.mpr ⟨X848.down, 𝒜.mpr ⟨X849.down, 𝒜.mpr ⟨X850.down, 𝒜.mpr ⟨X851.down, 𝒜.mpr ⟨X852.down, 𝒜.mpr ⟨X853.down, 𝒜.mpr ⟨X854.down, 𝒜.mpr ⟨X855.down, 𝒜.mpr ⟨X856.down, 𝒜.mpr ⟨X857.down, 𝒜.mpr ⟨X858.down, 𝒜.mpr ⟨X859.down, 𝒜.mpr ⟨X860.down, 𝒜.mpr ⟨X861.down, 𝒜.mpr ⟨X862.down, 𝒜.mpr ⟨X863.down, 𝒜.mpr ⟨X864.down, 𝒜.mpr ⟨X865.down, 𝒜.mpr ⟨X866.down, 𝒜.mpr ⟨X867.down, 𝒜.mpr ⟨X868.down, 𝒜.mpr ⟨X869.down, 𝒜.mpr ⟨X870.down, 𝒜.mpr ⟨X871.down, 𝒜.mpr ⟨X872.down, 𝒜.mpr ⟨X873.down, 𝒜.mpr ⟨X874.down, 𝒜.mpr ⟨X875.down, 𝒜.mpr ⟨X876.down, 𝒜.mpr ⟨X877.down, 𝒜.mpr ⟨X878.down, 𝒜.mpr ⟨X879.down, 𝒜.mpr ⟨X880.down, 𝒜.mpr ⟨X881.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL24 : List (List ℕ) :=
  [[4, 1, 3, 2, 3], [4, 1, 3, 3, 1], [4, 1, 3, 3, 2], [4, 1, 3, 4, 1], [4, 1, 4, 1, 1], [4, 1, 4, 1, 2], [4, 1, 4, 1, 3], [4, 1, 4, 2, 1], [4, 1, 4, 2, 2], [4, 1, 4, 3, 1], [4, 1, 5, 1, 1], [4, 1, 5, 1, 2], [4, 1, 5, 2, 1], [4, 1, 6, 1, 1], [4, 2, 1, 1, 1], [4, 2, 1, 1, 2], [4, 2, 1, 1, 3], [4, 2, 1, 1, 4], [4, 2, 1, 1, 5], [4, 2, 1, 2, 1], [4, 2, 1, 2, 2], [4, 2, 1, 2, 3], [4, 2, 1, 2, 4], [4, 2, 1, 3, 1], [4, 2, 1, 3, 2], [4, 2, 1, 3, 3], [4, 2, 1, 4, 1], [4, 2, 1, 4, 2], [4, 2, 1, 5, 1], [4, 2, 2, 1, 1], [4, 2, 2, 1, 2], [4, 2, 2, 1, 3], [4, 2, 2, 1, 4], [4, 2, 2, 2, 1], [4, 2, 2, 2, 2], [4, 2, 2, 2, 3], [4, 2, 2, 3, 1], [4, 2, 2, 3, 2], [4, 2, 2, 4, 1], [4, 2, 3, 1, 1]]

private lemma LC24 : ∀ l ∈ liveL24, boxL l = true :=
  𝒜.mpr ⟨X882.down, 𝒜.mpr ⟨X883.down, 𝒜.mpr ⟨X884.down, 𝒜.mpr ⟨X885.down, 𝒜.mpr ⟨X886.down, 𝒜.mpr ⟨X887.down, 𝒜.mpr ⟨X888.down, 𝒜.mpr ⟨X889.down, 𝒜.mpr ⟨X890.down, 𝒜.mpr ⟨X891.down, 𝒜.mpr ⟨X892.down, 𝒜.mpr ⟨X893.down, 𝒜.mpr ⟨X894.down, 𝒜.mpr ⟨X895.down, 𝒜.mpr ⟨X896.down, 𝒜.mpr ⟨X897.down, 𝒜.mpr ⟨X898.down, 𝒜.mpr ⟨X899.down, 𝒜.mpr ⟨X900.down, 𝒜.mpr ⟨X901.down, 𝒜.mpr ⟨X902.down, 𝒜.mpr ⟨X903.down, 𝒜.mpr ⟨X904.down, 𝒜.mpr ⟨X905.down, 𝒜.mpr ⟨X906.down, 𝒜.mpr ⟨X907.down, 𝒜.mpr ⟨X908.down, 𝒜.mpr ⟨X909.down, 𝒜.mpr ⟨X910.down, 𝒜.mpr ⟨X911.down, 𝒜.mpr ⟨X912.down, 𝒜.mpr ⟨X913.down, 𝒜.mpr ⟨X914.down, 𝒜.mpr ⟨X915.down, 𝒜.mpr ⟨X916.down, 𝒜.mpr ⟨X917.down, 𝒜.mpr ⟨X918.down, 𝒜.mpr ⟨X919.down, 𝒜.mpr ⟨X920.down, 𝒜.mpr ⟨X921.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL25 : List (List ℕ) :=
  [[4, 2, 3, 1, 2], [4, 2, 3, 1, 3], [4, 2, 3, 2, 1], [4, 2, 3, 2, 2], [4, 2, 3, 3, 1], [4, 2, 4, 1, 1], [4, 2, 4, 1, 2], [4, 2, 4, 2, 1], [4, 2, 5, 1, 1], [4, 2, 6, 1, 1], [4, 3, 1, 1, 1], [4, 3, 1, 1, 2], [4, 3, 1, 1, 3], [4, 3, 1, 1, 4], [4, 3, 1, 2, 1], [4, 3, 1, 2, 2], [4, 3, 1, 2, 3], [4, 3, 1, 3, 1], [4, 3, 1, 3, 2], [4, 3, 1, 4, 1], [4, 3, 2, 1, 1], [4, 3, 2, 1, 2], [4, 3, 2, 1, 3], [4, 3, 2, 2, 1], [4, 3, 2, 2, 2], [4, 3, 2, 3, 1], [4, 3, 3, 1, 1], [4, 3, 3, 1, 2], [4, 3, 3, 2, 1], [4, 3, 4, 1, 1], [4, 3, 4, 2, 1], [4, 3, 5, 1, 1], [4, 4, 1, 1, 1], [4, 4, 1, 1, 2], [4, 4, 1, 1, 3], [4, 4, 1, 2, 1], [4, 4, 1, 2, 2], [4, 4, 1, 3, 1], [4, 4, 2, 1, 1], [4, 4, 2, 1, 2]]

private lemma LC25 : ∀ l ∈ liveL25, boxL l = true :=
  𝒜.mpr ⟨X922.down, 𝒜.mpr ⟨X923.down, 𝒜.mpr ⟨X924.down, 𝒜.mpr ⟨X925.down, 𝒜.mpr ⟨X926.down, 𝒜.mpr ⟨X927.down, 𝒜.mpr ⟨X928.down, 𝒜.mpr ⟨X929.down, 𝒜.mpr ⟨X930.down, 𝒜.mpr ⟨X931.down, 𝒜.mpr ⟨X932.down, 𝒜.mpr ⟨X933.down, 𝒜.mpr ⟨X934.down, 𝒜.mpr ⟨X935.down, 𝒜.mpr ⟨X936.down, 𝒜.mpr ⟨X937.down, 𝒜.mpr ⟨X938.down, 𝒜.mpr ⟨X939.down, 𝒜.mpr ⟨X940.down, 𝒜.mpr ⟨X941.down, 𝒜.mpr ⟨X942.down, 𝒜.mpr ⟨X943.down, 𝒜.mpr ⟨X944.down, 𝒜.mpr ⟨X945.down, 𝒜.mpr ⟨X946.down, 𝒜.mpr ⟨X947.down, 𝒜.mpr ⟨X948.down, 𝒜.mpr ⟨X949.down, 𝒜.mpr ⟨X950.down, 𝒜.mpr ⟨X951.down, 𝒜.mpr ⟨X952.down, 𝒜.mpr ⟨X953.down, 𝒜.mpr ⟨X954.down, 𝒜.mpr ⟨X955.down, 𝒜.mpr ⟨X956.down, 𝒜.mpr ⟨X957.down, 𝒜.mpr ⟨X958.down, 𝒜.mpr ⟨X959.down, 𝒜.mpr ⟨X960.down, 𝒜.mpr ⟨X961.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL26 : List (List ℕ) :=
  [[4, 4, 2, 2, 1], [4, 4, 2, 2, 2], [4, 4, 2, 3, 1], [4, 4, 3, 1, 1], [4, 4, 3, 1, 2], [4, 4, 3, 2, 1], [4, 4, 4, 1, 1], [4, 5, 1, 1, 1], [4, 5, 1, 1, 2], [4, 5, 1, 1, 3], [4, 5, 1, 2, 1], [4, 5, 1, 2, 2], [4, 5, 1, 3, 1], [4, 5, 2, 1, 1], [4, 5, 2, 1, 2], [4, 5, 2, 2, 1], [4, 5, 3, 1, 1], [4, 6, 1, 1, 1], [4, 6, 1, 1, 2], [4, 6, 1, 2, 1], [4, 6, 2, 1, 1], [4, 7, 1, 1, 1]]

private lemma LC26 : ∀ l ∈ liveL26, boxL l = true :=
  𝒜.mpr ⟨X962.down, 𝒜.mpr ⟨X963.down, 𝒜.mpr ⟨X964.down, 𝒜.mpr ⟨X965.down, 𝒜.mpr ⟨X966.down, 𝒜.mpr ⟨X967.down, 𝒜.mpr ⟨X968.down, 𝒜.mpr ⟨X969.down, 𝒜.mpr ⟨X970.down, 𝒜.mpr ⟨X971.down, 𝒜.mpr ⟨X972.down, 𝒜.mpr ⟨X973.down, 𝒜.mpr ⟨X974.down, 𝒜.mpr ⟨X975.down, 𝒜.mpr ⟨X976.down, 𝒜.mpr ⟨X977.down, 𝒜.mpr ⟨X978.down, 𝒜.mpr ⟨X979.down, 𝒜.mpr ⟨X980.down, 𝒜.mpr ⟨X981.down, 𝒜.mpr ⟨X982.down, 𝒜.mpr ⟨X983.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB4 : List (List ℕ) :=
  (𝒣 1 7).flatMap (fun b2 => (𝒣 1 6).flatMap (fun b3 => (𝒣 1 6).flatMap (fun b4 => (𝒣 1 5).map (fun b5 => [4, b2, b3, b4, b5]))))

private def cover4 : PLift ((allB4).filter liveP = liveL23 ++ (liveL24 ++ (liveL25 ++ (liveL26)))) := ⟨by decide +kernel⟩

private lemma boxv4 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 4 b2 b3 b4 b5 < 2 * PF 4 b2 b3 b4 b5) (hs : PF 4 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 4 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 8 1 1 1 ≤ PF 4 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 8 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 1 7 1 1 ≤ PF 4 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 7 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 6 := by
    by_contra hc
    have k1 : PF 4 1 1 7 1 ≤ PF 4 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 7 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 5 := by
    by_contra hc
    have k1 : PF 4 1 1 1 6 ≤ PF 4 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 1 1 1 6 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [4, b2, b3, b4, b5] ∈ allB4 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [4, b2, b3, b4, b5] ∈ liveL23 ++ (liveL24 ++ (liveL25 ++ (liveL26))) := by
    rw [← cover4.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  rcases 𝒤.mp hlv with h | hlv
  · exact LC23 [4, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC24 [4, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC25 [4, b2, b3, b4, b5] h
  exact LC26 [4, b2, b3, b4, b5] hlv

private def liveL27 : List (List ℕ) :=
  [[5, 1, 1, 1, 1], [5, 1, 1, 1, 2], [5, 1, 1, 1, 3], [5, 1, 1, 1, 4], [5, 1, 1, 1, 5], [5, 1, 1, 2, 1], [5, 1, 1, 2, 2], [5, 1, 1, 2, 3], [5, 1, 1, 2, 4], [5, 1, 1, 3, 1], [5, 1, 1, 3, 2], [5, 1, 1, 3, 3], [5, 1, 1, 4, 1], [5, 1, 1, 4, 2], [5, 1, 1, 5, 1], [5, 1, 2, 1, 1], [5, 1, 2, 1, 2], [5, 1, 2, 1, 3], [5, 1, 2, 1, 4], [5, 1, 2, 2, 1], [5, 1, 2, 2, 2], [5, 1, 2, 2, 3], [5, 1, 2, 3, 1], [5, 1, 2, 3, 2], [5, 1, 2, 4, 1], [5, 1, 3, 1, 1], [5, 1, 3, 1, 2], [5, 1, 3, 1, 3], [5, 1, 3, 2, 1], [5, 1, 3, 2, 2], [5, 1, 3, 3, 1], [5, 1, 4, 1, 1], [5, 1, 4, 1, 2], [5, 1, 4, 2, 1], [5, 1, 5, 1, 1], [5, 1, 5, 2, 1], [5, 1, 6, 1, 1], [5, 2, 1, 1, 1], [5, 2, 1, 1, 2], [5, 2, 1, 1, 3]]

private lemma LC27 : ∀ l ∈ liveL27, boxL l = true :=
  𝒜.mpr ⟨X984.down, 𝒜.mpr ⟨X985.down, 𝒜.mpr ⟨X986.down, 𝒜.mpr ⟨X987.down, 𝒜.mpr ⟨X988.down, 𝒜.mpr ⟨X989.down, 𝒜.mpr ⟨X990.down, 𝒜.mpr ⟨X991.down, 𝒜.mpr ⟨X992.down, 𝒜.mpr ⟨X993.down, 𝒜.mpr ⟨X994.down, 𝒜.mpr ⟨X995.down, 𝒜.mpr ⟨X996.down, 𝒜.mpr ⟨X997.down, 𝒜.mpr ⟨X998.down, 𝒜.mpr ⟨X999.down, 𝒜.mpr ⟨X1000.down, 𝒜.mpr ⟨X1001.down, 𝒜.mpr ⟨X1002.down, 𝒜.mpr ⟨X1003.down, 𝒜.mpr ⟨X1004.down, 𝒜.mpr ⟨X1005.down, 𝒜.mpr ⟨X1006.down, 𝒜.mpr ⟨X1007.down, 𝒜.mpr ⟨X1008.down, 𝒜.mpr ⟨X1009.down, 𝒜.mpr ⟨X1010.down, 𝒜.mpr ⟨X1011.down, 𝒜.mpr ⟨X1012.down, 𝒜.mpr ⟨X1013.down, 𝒜.mpr ⟨X1014.down, 𝒜.mpr ⟨X1015.down, 𝒜.mpr ⟨X1016.down, 𝒜.mpr ⟨X1017.down, 𝒜.mpr ⟨X1018.down, 𝒜.mpr ⟨X1019.down, 𝒜.mpr ⟨X1020.down, 𝒜.mpr ⟨X1021.down, 𝒜.mpr ⟨X1022.down, 𝒜.mpr ⟨X1023.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL28 : List (List ℕ) :=
  [[5, 2, 1, 1, 4], [5, 2, 1, 2, 1], [5, 2, 1, 2, 2], [5, 2, 1, 2, 3], [5, 2, 1, 3, 1], [5, 2, 1, 3, 2], [5, 2, 1, 4, 1], [5, 2, 2, 1, 1], [5, 2, 2, 1, 2], [5, 2, 2, 1, 3], [5, 2, 2, 2, 1], [5, 2, 2, 2, 2], [5, 2, 2, 3, 1], [5, 2, 2, 4, 1], [5, 2, 3, 1, 1], [5, 2, 3, 1, 2], [5, 2, 3, 2, 1], [5, 2, 3, 2, 2], [5, 2, 3, 3, 1], [5, 2, 4, 1, 1], [5, 2, 4, 1, 2], [5, 2, 4, 2, 1], [5, 2, 5, 1, 1], [5, 3, 1, 1, 1], [5, 3, 1, 1, 2], [5, 3, 1, 1, 3], [5, 3, 1, 2, 1], [5, 3, 1, 2, 2], [5, 3, 1, 3, 1], [5, 3, 1, 3, 2], [5, 3, 1, 4, 1], [5, 3, 2, 1, 1], [5, 3, 2, 1, 2], [5, 3, 2, 1, 3], [5, 3, 2, 2, 1], [5, 3, 2, 2, 2], [5, 3, 2, 3, 1], [5, 3, 3, 1, 1], [5, 3, 3, 1, 2], [5, 3, 3, 2, 1]]

private lemma LC28 : ∀ l ∈ liveL28, boxL l = true :=
  𝒜.mpr ⟨X1024.down, 𝒜.mpr ⟨X1025.down, 𝒜.mpr ⟨X1026.down, 𝒜.mpr ⟨X1027.down, 𝒜.mpr ⟨X1028.down, 𝒜.mpr ⟨X1029.down, 𝒜.mpr ⟨X1030.down, 𝒜.mpr ⟨X1031.down, 𝒜.mpr ⟨X1032.down, 𝒜.mpr ⟨X1033.down, 𝒜.mpr ⟨X1034.down, 𝒜.mpr ⟨X1035.down, 𝒜.mpr ⟨X1036.down, 𝒜.mpr ⟨X1037.down, 𝒜.mpr ⟨X1038.down, 𝒜.mpr ⟨X1039.down, 𝒜.mpr ⟨X1040.down, 𝒜.mpr ⟨X1041.down, 𝒜.mpr ⟨X1042.down, 𝒜.mpr ⟨X1043.down, 𝒜.mpr ⟨X1044.down, 𝒜.mpr ⟨X1045.down, 𝒜.mpr ⟨X1046.down, 𝒜.mpr ⟨X1047.down, 𝒜.mpr ⟨X1048.down, 𝒜.mpr ⟨X1049.down, 𝒜.mpr ⟨X1050.down, 𝒜.mpr ⟨X1051.down, 𝒜.mpr ⟨X1052.down, 𝒜.mpr ⟨X1053.down, 𝒜.mpr ⟨X1054.down, 𝒜.mpr ⟨X1055.down, 𝒜.mpr ⟨X1056.down, 𝒜.mpr ⟨X1057.down, 𝒜.mpr ⟨X1058.down, 𝒜.mpr ⟨X1059.down, 𝒜.mpr ⟨X1060.down, 𝒜.mpr ⟨X1061.down, 𝒜.mpr ⟨X1062.down, 𝒜.mpr ⟨X1063.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL29 : List (List ℕ) :=
  [[5, 3, 4, 1, 1], [5, 4, 1, 1, 1], [5, 4, 1, 1, 2], [5, 4, 1, 1, 3], [5, 4, 1, 2, 1], [5, 4, 1, 2, 2], [5, 4, 1, 3, 1], [5, 4, 2, 1, 1], [5, 4, 2, 1, 2], [5, 4, 2, 2, 1], [5, 4, 3, 1, 1], [5, 5, 1, 1, 1], [5, 5, 1, 1, 2], [5, 5, 1, 2, 1], [5, 5, 2, 1, 1], [5, 6, 1, 1, 1], [5, 7, 1, 1, 1]]

private lemma LC29 : ∀ l ∈ liveL29, boxL l = true :=
  𝒜.mpr ⟨X1064.down, 𝒜.mpr ⟨X1065.down, 𝒜.mpr ⟨X1066.down, 𝒜.mpr ⟨X1067.down, 𝒜.mpr ⟨X1068.down, 𝒜.mpr ⟨X1069.down, 𝒜.mpr ⟨X1070.down, 𝒜.mpr ⟨X1071.down, 𝒜.mpr ⟨X1072.down, 𝒜.mpr ⟨X1073.down, 𝒜.mpr ⟨X1074.down, 𝒜.mpr ⟨X1075.down, 𝒜.mpr ⟨X1076.down, 𝒜.mpr ⟨X1077.down, 𝒜.mpr ⟨X1078.down, 𝒜.mpr ⟨X1079.down, 𝒜.mpr ⟨X1080.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB5 : List (List ℕ) :=
  (𝒣 1 7).flatMap (fun b2 => (𝒣 1 6).flatMap (fun b3 => (𝒣 1 5).flatMap (fun b4 => (𝒣 1 5).map (fun b5 => [5, b2, b3, b4, b5]))))

private def cover5 : PLift ((allB5).filter liveP = liveL27 ++ (liveL28 ++ (liveL29))) := ⟨by decide +kernel⟩

private lemma boxv5 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 5 b2 b3 b4 b5 < 2 * PF 5 b2 b3 b4 b5) (hs : PF 5 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 5 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 7 := by
    by_contra hc
    have k1 : PF 5 8 1 1 1 ≤ PF 5 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 8 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 1 7 1 1 ≤ PF 5 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 7 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 1 6 1 ≤ PF 5 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 6 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 5 := by
    by_contra hc
    have k1 : PF 5 1 1 1 6 ≤ PF 5 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 1 1 1 6 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [5, b2, b3, b4, b5] ∈ allB5 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [5, b2, b3, b4, b5] ∈ liveL27 ++ (liveL28 ++ (liveL29)) := by
    rw [← cover5.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  rcases 𝒤.mp hlv with h | hlv
  · exact LC27 [5, b2, b3, b4, b5] h
  rcases 𝒤.mp hlv with h | hlv
  · exact LC28 [5, b2, b3, b4, b5] h
  exact LC29 [5, b2, b3, b4, b5] hlv

private def liveL30 : List (List ℕ) :=
  [[6, 1, 1, 1, 1], [6, 1, 1, 1, 2], [6, 1, 1, 1, 3], [6, 1, 1, 1, 4], [6, 1, 1, 2, 1], [6, 1, 1, 2, 2], [6, 1, 1, 2, 3], [6, 1, 1, 3, 1], [6, 1, 1, 3, 2], [6, 1, 1, 4, 1], [6, 1, 1, 5, 1], [6, 1, 2, 1, 1], [6, 1, 2, 1, 2], [6, 1, 2, 1, 3], [6, 1, 2, 2, 1], [6, 1, 2, 2, 2], [6, 1, 2, 2, 3], [6, 1, 2, 3, 1], [6, 1, 2, 3, 2], [6, 1, 2, 4, 1], [6, 1, 3, 1, 1], [6, 1, 3, 1, 2], [6, 1, 3, 1, 3], [6, 1, 3, 2, 1], [6, 1, 3, 2, 2], [6, 1, 3, 3, 1], [6, 1, 4, 1, 1], [6, 1, 4, 1, 2], [6, 1, 4, 2, 1], [6, 1, 5, 1, 1], [6, 2, 1, 1, 1], [6, 2, 1, 1, 2], [6, 2, 1, 1, 3], [6, 2, 1, 1, 4], [6, 2, 1, 2, 1], [6, 2, 1, 2, 2], [6, 2, 1, 2, 3], [6, 2, 1, 3, 1], [6, 2, 1, 3, 2], [6, 2, 1, 4, 1]]

private lemma LC30 : ∀ l ∈ liveL30, boxL l = true :=
  𝒜.mpr ⟨X1081.down, 𝒜.mpr ⟨X1082.down, 𝒜.mpr ⟨X1083.down, 𝒜.mpr ⟨X1084.down, 𝒜.mpr ⟨X1085.down, 𝒜.mpr ⟨X1086.down, 𝒜.mpr ⟨X1087.down, 𝒜.mpr ⟨X1088.down, 𝒜.mpr ⟨X1089.down, 𝒜.mpr ⟨X1090.down, 𝒜.mpr ⟨X1091.down, 𝒜.mpr ⟨X1092.down, 𝒜.mpr ⟨X1093.down, 𝒜.mpr ⟨X1094.down, 𝒜.mpr ⟨X1095.down, 𝒜.mpr ⟨X1096.down, 𝒜.mpr ⟨X1097.down, 𝒜.mpr ⟨X1098.down, 𝒜.mpr ⟨X1099.down, 𝒜.mpr ⟨X1100.down, 𝒜.mpr ⟨X1101.down, 𝒜.mpr ⟨X1102.down, 𝒜.mpr ⟨X1103.down, 𝒜.mpr ⟨X1104.down, 𝒜.mpr ⟨X1105.down, 𝒜.mpr ⟨X1106.down, 𝒜.mpr ⟨X1107.down, 𝒜.mpr ⟨X1108.down, 𝒜.mpr ⟨X1109.down, 𝒜.mpr ⟨X1110.down, 𝒜.mpr ⟨X1111.down, 𝒜.mpr ⟨X1112.down, 𝒜.mpr ⟨X1113.down, 𝒜.mpr ⟨X1114.down, 𝒜.mpr ⟨X1115.down, 𝒜.mpr ⟨X1116.down, 𝒜.mpr ⟨X1117.down, 𝒜.mpr ⟨X1118.down, 𝒜.mpr ⟨X1119.down, 𝒜.mpr ⟨X1120.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def liveL31 : List (List ℕ) :=
  [[6, 2, 2, 1, 1], [6, 2, 2, 1, 2], [6, 2, 2, 1, 3], [6, 2, 2, 2, 1], [6, 2, 2, 2, 2], [6, 2, 2, 3, 1], [6, 2, 3, 1, 1], [6, 2, 3, 1, 2], [6, 2, 3, 2, 1], [6, 2, 4, 1, 1], [6, 3, 1, 1, 1], [6, 3, 1, 1, 2], [6, 3, 1, 1, 3], [6, 3, 1, 2, 1], [6, 3, 1, 2, 2], [6, 3, 1, 3, 1], [6, 3, 2, 1, 1], [6, 3, 2, 1, 2], [6, 3, 2, 2, 1], [6, 3, 3, 1, 1], [6, 4, 1, 1, 1], [6, 4, 1, 1, 2], [6, 4, 1, 2, 1], [6, 4, 2, 1, 1], [6, 5, 1, 1, 1], [6, 5, 2, 1, 1], [6, 6, 1, 1, 1]]

private lemma LC31 : ∀ l ∈ liveL31, boxL l = true :=
  𝒜.mpr ⟨X1121.down, 𝒜.mpr ⟨X1122.down, 𝒜.mpr ⟨X1123.down, 𝒜.mpr ⟨X1124.down, 𝒜.mpr ⟨X1125.down, 𝒜.mpr ⟨X1126.down, 𝒜.mpr ⟨X1127.down, 𝒜.mpr ⟨X1128.down, 𝒜.mpr ⟨X1129.down, 𝒜.mpr ⟨X1130.down, 𝒜.mpr ⟨X1131.down, 𝒜.mpr ⟨X1132.down, 𝒜.mpr ⟨X1133.down, 𝒜.mpr ⟨X1134.down, 𝒜.mpr ⟨X1135.down, 𝒜.mpr ⟨X1136.down, 𝒜.mpr ⟨X1137.down, 𝒜.mpr ⟨X1138.down, 𝒜.mpr ⟨X1139.down, 𝒜.mpr ⟨X1140.down, 𝒜.mpr ⟨X1141.down, 𝒜.mpr ⟨X1142.down, 𝒜.mpr ⟨X1143.down, 𝒜.mpr ⟨X1144.down, 𝒜.mpr ⟨X1145.down, 𝒜.mpr ⟨X1146.down, 𝒜.mpr ⟨X1147.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB6 : List (List ℕ) :=
  (𝒣 1 6).flatMap (fun b2 => (𝒣 1 5).flatMap (fun b3 => (𝒣 1 5).flatMap (fun b4 => (𝒣 1 4).map (fun b5 => [6, b2, b3, b4, b5]))))

private def cover6 : PLift ((allB6).filter liveP = liveL30 ++ (liveL31)) := ⟨by decide +kernel⟩

private lemma boxv6 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 6 b2 b3 b4 b5 < 2 * PF 6 b2 b3 b4 b5) (hs : PF 6 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 6 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 7 1 1 1 ≤ PF 6 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 7 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 6 1 1 ≤ PF 6 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 6 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 5 := by
    by_contra hc
    have k1 : PF 6 1 1 6 1 ≤ PF 6 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 6 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 4 := by
    by_contra hc
    have k1 : PF 6 1 1 1 5 ≤ PF 6 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 1 1 1 5 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [6, b2, b3, b4, b5] ∈ allB6 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [6, b2, b3, b4, b5] ∈ liveL30 ++ (liveL31) := by
    rw [← cover6.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  rcases 𝒤.mp hlv with h | hlv
  · exact LC30 [6, b2, b3, b4, b5] h
  exact LC31 [6, b2, b3, b4, b5] hlv

private def liveL32 : List (List ℕ) :=
  [[7, 1, 1, 1, 1], [7, 1, 1, 1, 2], [7, 1, 1, 1, 3], [7, 1, 1, 1, 4], [7, 1, 1, 2, 1], [7, 1, 1, 2, 2], [7, 1, 1, 2, 3], [7, 1, 1, 3, 1], [7, 1, 1, 3, 2], [7, 1, 1, 4, 1], [7, 1, 2, 1, 1], [7, 1, 2, 1, 2], [7, 1, 2, 1, 3], [7, 1, 2, 2, 1], [7, 1, 2, 2, 2], [7, 1, 2, 3, 1], [7, 1, 3, 1, 1], [7, 1, 3, 1, 2], [7, 1, 3, 2, 1], [7, 1, 4, 1, 1], [7, 2, 1, 1, 1], [7, 2, 1, 1, 2], [7, 2, 1, 1, 3], [7, 2, 1, 2, 1], [7, 2, 1, 2, 2], [7, 2, 1, 3, 1], [7, 2, 2, 1, 1], [7, 2, 2, 1, 2], [7, 2, 2, 2, 1], [7, 2, 3, 1, 1], [7, 3, 1, 1, 1], [7, 3, 1, 1, 2], [7, 3, 1, 2, 1], [7, 3, 2, 1, 1], [7, 3, 3, 1, 1], [7, 4, 1, 1, 1], [7, 4, 1, 1, 2], [7, 4, 1, 2, 1], [7, 4, 2, 1, 1], [7, 5, 1, 1, 1]]

private lemma LC32 : ∀ l ∈ liveL32, boxL l = true :=
  𝒜.mpr ⟨X1148.down, 𝒜.mpr ⟨X1149.down, 𝒜.mpr ⟨X1150.down, 𝒜.mpr ⟨X1151.down, 𝒜.mpr ⟨X1152.down, 𝒜.mpr ⟨X1153.down, 𝒜.mpr ⟨X1154.down, 𝒜.mpr ⟨X1155.down, 𝒜.mpr ⟨X1156.down, 𝒜.mpr ⟨X1157.down, 𝒜.mpr ⟨X1158.down, 𝒜.mpr ⟨X1159.down, 𝒜.mpr ⟨X1160.down, 𝒜.mpr ⟨X1161.down, 𝒜.mpr ⟨X1162.down, 𝒜.mpr ⟨X1163.down, 𝒜.mpr ⟨X1164.down, 𝒜.mpr ⟨X1165.down, 𝒜.mpr ⟨X1166.down, 𝒜.mpr ⟨X1167.down, 𝒜.mpr ⟨X1168.down, 𝒜.mpr ⟨X1169.down, 𝒜.mpr ⟨X1170.down, 𝒜.mpr ⟨X1171.down, 𝒜.mpr ⟨X1172.down, 𝒜.mpr ⟨X1173.down, 𝒜.mpr ⟨X1174.down, 𝒜.mpr ⟨X1175.down, 𝒜.mpr ⟨X1176.down, 𝒜.mpr ⟨X1177.down, 𝒜.mpr ⟨X1178.down, 𝒜.mpr ⟨X1179.down, 𝒜.mpr ⟨X1180.down, 𝒜.mpr ⟨X1181.down, 𝒜.mpr ⟨X1182.down, 𝒜.mpr ⟨X1183.down, 𝒜.mpr ⟨X1184.down, 𝒜.mpr ⟨X1185.down, 𝒜.mpr ⟨X1186.down, 𝒜.mpr ⟨X1187.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB7 : List (List ℕ) :=
  (𝒣 1 5).flatMap (fun b2 => (𝒣 1 4).flatMap (fun b3 => (𝒣 1 4).flatMap (fun b4 => (𝒣 1 4).map (fun b5 => [7, b2, b3, b4, b5]))))

private def cover7 : PLift ((allB7).filter liveP = liveL32) := ⟨by decide +kernel⟩

private lemma boxv7 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 7 b2 b3 b4 b5 < 2 * PF 7 b2 b3 b4 b5) (hs : PF 7 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 7 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 6 1 1 1 ≤ PF 7 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 6 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 5 1 1 ≤ PF 7 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 5 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 1 5 1 ≤ PF 7 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 5 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 4 := by
    by_contra hc
    have k1 : PF 7 1 1 1 5 ≤ PF 7 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 1 1 1 5 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [7, b2, b3, b4, b5] ∈ allB7 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [7, b2, b3, b4, b5] ∈ liveL32 := by
    rw [← cover7.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  exact LC32 [7, b2, b3, b4, b5] hlv

private def liveL33 : List (List ℕ) :=
  [[8, 1, 1, 1, 1], [8, 1, 1, 1, 2], [8, 1, 1, 1, 3], [8, 1, 1, 2, 1], [8, 1, 1, 2, 2], [8, 1, 1, 3, 1], [8, 1, 2, 1, 1], [8, 1, 2, 1, 2], [8, 1, 2, 2, 1], [8, 1, 3, 1, 1], [8, 1, 3, 2, 1], [8, 1, 4, 1, 1], [8, 2, 1, 1, 1], [8, 2, 1, 1, 2], [8, 2, 1, 2, 1], [8, 2, 1, 3, 1], [8, 2, 2, 1, 1], [8, 2, 2, 1, 2], [8, 2, 2, 2, 1], [8, 2, 3, 1, 1], [8, 3, 1, 1, 1], [8, 3, 1, 1, 2], [8, 3, 1, 2, 1], [8, 3, 2, 1, 1], [8, 4, 1, 1, 1]]

private lemma LC33 : ∀ l ∈ liveL33, boxL l = true :=
  𝒜.mpr ⟨X1188.down, 𝒜.mpr ⟨X1189.down, 𝒜.mpr ⟨X1190.down, 𝒜.mpr ⟨X1191.down, 𝒜.mpr ⟨X1192.down, 𝒜.mpr ⟨X1193.down, 𝒜.mpr ⟨X1194.down, 𝒜.mpr ⟨X1195.down, 𝒜.mpr ⟨X1196.down, 𝒜.mpr ⟨X1197.down, 𝒜.mpr ⟨X1198.down, 𝒜.mpr ⟨X1199.down, 𝒜.mpr ⟨X1200.down, 𝒜.mpr ⟨X1201.down, 𝒜.mpr ⟨X1202.down, 𝒜.mpr ⟨X1203.down, 𝒜.mpr ⟨X1204.down, 𝒜.mpr ⟨X1205.down, 𝒜.mpr ⟨X1206.down, 𝒜.mpr ⟨X1207.down, 𝒜.mpr ⟨X1208.down, 𝒜.mpr ⟨X1209.down, 𝒜.mpr ⟨X1210.down, 𝒜.mpr ⟨X1211.down, 𝒜.mpr ⟨X1212.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB8 : List (List ℕ) :=
  (𝒣 1 4).flatMap (fun b2 => (𝒣 1 4).flatMap (fun b3 => (𝒣 1 3).flatMap (fun b4 => (𝒣 1 3).map (fun b5 => [8, b2, b3, b4, b5]))))

private def cover8 : PLift ((allB8).filter liveP = liveL33) := ⟨by decide +kernel⟩

private lemma boxv8 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 8 b2 b3 b4 b5 < 2 * PF 8 b2 b3 b4 b5) (hs : PF 8 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 8 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 1 1 1 ≤ PF 8 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 5 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 1 5 1 1 ≤ PF 8 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 5 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 8 1 1 4 1 ≤ PF 8 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 4 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 3 := by
    by_contra hc
    have k1 : PF 8 1 1 1 4 ≤ PF 8 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 1 1 1 4 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [8, b2, b3, b4, b5] ∈ allB8 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [8, b2, b3, b4, b5] ∈ liveL33 := by
    rw [← cover8.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  exact LC33 [8, b2, b3, b4, b5] hlv

private def liveL34 : List (List ℕ) :=
  [[9, 1, 1, 1, 1], [9, 1, 1, 1, 2], [9, 1, 1, 1, 3], [9, 1, 1, 2, 1], [9, 1, 1, 2, 2], [9, 1, 1, 3, 1], [9, 1, 2, 1, 1], [9, 1, 2, 1, 2], [9, 1, 2, 2, 1], [9, 1, 3, 1, 1], [9, 2, 1, 1, 1], [9, 2, 1, 1, 2], [9, 2, 1, 2, 1], [9, 2, 2, 1, 1], [9, 3, 1, 1, 1]]

private lemma LC34 : ∀ l ∈ liveL34, boxL l = true :=
  𝒜.mpr ⟨X1213.down, 𝒜.mpr ⟨X1214.down, 𝒜.mpr ⟨X1215.down, 𝒜.mpr ⟨X1216.down, 𝒜.mpr ⟨X1217.down, 𝒜.mpr ⟨X1218.down, 𝒜.mpr ⟨X1219.down, 𝒜.mpr ⟨X1220.down, 𝒜.mpr ⟨X1221.down, 𝒜.mpr ⟨X1222.down, 𝒜.mpr ⟨X1223.down, 𝒜.mpr ⟨X1224.down, 𝒜.mpr ⟨X1225.down, 𝒜.mpr ⟨X1226.down, 𝒜.mpr ⟨X1227.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def allB9 : List (List ℕ) :=
  (𝒣 1 3).flatMap (fun b2 => (𝒣 1 3).flatMap (fun b3 => (𝒣 1 3).flatMap (fun b4 => (𝒣 1 3).map (fun b5 => [9, b2, b3, b4, b5]))))

private def cover9 : PLift ((allB9).filter liveP = liveL34) := ⟨by decide +kernel⟩

private lemma boxv9 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 9 b2 b3 b4 b5 < 2 * PF 9 b2 b3 b4 b5) (hs : PF 9 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 9 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 4 1 1 1 ≤ PF 9 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 4 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 4 1 1 ≤ PF 9 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 4 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 1 4 1 ≤ PF 9 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 4 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 3 := by
    by_contra hc
    have k1 : PF 9 1 1 1 4 ≤ PF 9 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 1 1 1 4 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [9, b2, b3, b4, b5] ∈ allB9 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [9, b2, b3, b4, b5] ∈ liveL34 := by
    rw [← cover9.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  exact LC34 [9, b2, b3, b4, b5] hlv

private def liveL35 : List (List ℕ) :=
  [[10, 1, 1, 1, 1], [10, 1, 1, 1, 2], [10, 1, 1, 2, 1], [10, 1, 2, 1, 1], [10, 2, 1, 1, 1], [10, 3, 1, 1, 1]]

private lemma LC35 : ∀ l ∈ liveL35, boxL l = true :=
  𝒜.mpr ⟨X1228.down, 𝒜.mpr ⟨X1229.down, 𝒜.mpr ⟨X1230.down, 𝒜.mpr ⟨X1231.down, 𝒜.mpr ⟨X1232.down, 𝒜.mpr ⟨X1233.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩

private def allB10 : List (List ℕ) :=
  (𝒣 1 3).flatMap (fun b2 => (𝒣 1 2).flatMap (fun b3 => (𝒣 1 2).flatMap (fun b4 => (𝒣 1 2).map (fun b5 => [10, b2, b3, b4, b5]))))

private def cover10 : PLift ((allB10).filter liveP = liveL35) := ⟨by decide +kernel⟩

private lemma boxv10 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 10 b2 b3 b4 b5 < 2 * PF 10 b2 b3 b4 b5) (hs : PF 10 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 10 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 1 1 ≤ PF 10 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 1 3 1 1 ≤ PF 10 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 3 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 1 1 3 1 ≤ PF 10 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 3 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 1 1 1 3 ≤ PF 10 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 1 1 1 3 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [10, b2, b3, b4, b5] ∈ allB10 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [10, b2, b3, b4, b5] ∈ liveL35 := by
    rw [← cover10.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  exact LC35 [10, b2, b3, b4, b5] hlv

private def liveL36 : List (List ℕ) :=
  [[11, 1, 1, 1, 1], [11, 1, 2, 1, 1], [11, 2, 1, 1, 1]]

private lemma LC36 : ∀ l ∈ liveL36, boxL l = true :=
  𝒜.mpr ⟨X1234.down, 𝒜.mpr ⟨X1235.down, 𝒜.mpr ⟨X1236.down, fun _ h => nomatch h⟩⟩⟩

private def allB11 : List (List ℕ) :=
  (𝒣 1 2).flatMap (fun b2 => (𝒣 1 2).flatMap (fun b3 => (𝒣 1 1).flatMap (fun b4 => (𝒣 1 1).map (fun b5 => [11, b2, b3, b4, b5]))))

private def cover11 : PLift ((allB11).filter liveP = liveL36) := ⟨by decide +kernel⟩

private lemma boxv11 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 11 b2 b3 b4 b5 < 2 * PF 11 b2 b3 b4 b5) (hs : PF 11 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 11 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 3 1 1 1 ≤ PF 11 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 3 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 11 1 3 1 1 ≤ PF 11 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 3 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 11 1 1 2 1 ≤ PF 11 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 2 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 1 := by
    by_contra hc
    have k1 : PF 11 1 1 1 2 ≤ PF 11 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 1 1 1 2 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [11, b2, b3, b4, b5] ∈ allB11 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [11, b2, b3, b4, b5] ∈ liveL36 := by
    rw [← cover11.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  exact LC36 [11, b2, b3, b4, b5] hlv

private def liveL37 : List (List ℕ) :=
  [[12, 1, 1, 1, 1]]

private lemma LC37 : ∀ l ∈ liveL37, boxL l = true :=
  𝒜.mpr ⟨X1237.down, fun _ h => nomatch h⟩

private def allB12 : List (List ℕ) :=
  (𝒣 1 1).flatMap (fun b2 => (𝒣 1 1).flatMap (fun b3 => (𝒣 1 1).flatMap (fun b4 => (𝒣 1 1).map (fun b5 => [12, b2, b3, b4, b5]))))

private def cover12 : PLift ((allB12).filter liveP = liveL37) := ⟨by decide +kernel⟩

private lemma boxv12 {b2 b3 b4 b5 : ℕ} (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hna : SF 12 b2 b3 b4 b5 < 2 * PF 12 b2 b3 b4 b5) (hs : PF 12 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK 12 b2 b3 b4 b5 = true := by
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 2 1 1 1 ≤ PF 12 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 1 2 1 1 ≤ PF 12 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 2 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 1 1 2 1 ≤ PF 12 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 2 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have u5 : b5 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 1 1 1 2 ≤ PF 12 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 1 1 1 2 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  have hm : [12, b2, b3, b4, b5] ∈ allB12 := 𝒢.mpr ⟨b2, 𝒞.mpr ⟨hb2, by omega⟩, 𝒢.mpr ⟨b3, 𝒞.mpr ⟨hb3, by omega⟩, 𝒢.mpr ⟨b4, 𝒞.mpr ⟨hb4, by omega⟩, 𝒱.mpr ⟨b5, 𝒞.mpr ⟨hb5, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [12, b2, b3, b4, b5] ∈ liveL37 := by
    rw [← cover12.down]
    refine 𝒨.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (𝒴.mpr hna), 𝒪, 𝒯]
  exact LC37 [12, b2, b3, b4, b5] hlv

private lemma box_all {b1 b2 b3 b4 b5 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5) (hs : PF b1 b2 b3 b4 b5 * 68757 < 10 ^ 21) : boxOK b1 b2 b3 b4 b5 = true := by
  have u1 : b1 ≤ 12 := by
    by_contra hc
    have k1 : PF 13 1 1 1 1 ≤ PF b1 b2 b3 b4 b5 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 1 1 1 1 * 68757 := by norm_num [PF]
    have k3 := 𝒝 68757 k1
    omega
  rcases 𝓣 (SF b1 b2 b3 b4 b5) (2 * PF b1 b2 b3 b4 b5) with hna | hab
  · interval_cases b1
    · exact boxv1 hb2 hb3 hb4 hb5 hna hs
    · exact boxv2 hb2 hb3 hb4 hb5 hna hs
    · exact boxv3 hb2 hb3 hb4 hb5 hna hs
    · exact boxv4 hb2 hb3 hb4 hb5 hna hs
    · exact boxv5 hb2 hb3 hb4 hb5 hna hs
    · exact boxv6 hb2 hb3 hb4 hb5 hna hs
    · exact boxv7 hb2 hb3 hb4 hb5 hna hs
    · exact boxv8 hb2 hb3 hb4 hb5 hna hs
    · exact boxv9 hb2 hb3 hb4 hb5 hna hs
    · exact boxv10 hb2 hb3 hb4 hb5 hna hs
    · exact boxv11 hb2 hb3 hb4 hb5 hna hs
    · exact boxv12 hb2 hb3 hb4 hb5 hna hs
  · simp only [boxOK, decide_eq_true hab, 𝓎, 𝓡]

private lemma qs_dec {b1 b2 b3 b4 b5 q e : ℕ} (h : qsOK b1 b2 b3 b4 b5 = true) (hq : q.Prime) (hlo : 39 ≤ q) (hodd : q % 2 = 1)
    (he : 0 < e) (hs : PF b1 b2 b3 b4 b5 * q ^ e * RQ q < 10 ^ 21) (hP : 2619309 ≤ PF b1 b2 b3 b4 b5) : caseOK b1 b2 b3 b4 b5 q e = true := by
  have k0 : q ≤ q ^ e := 𝒬 he.ne' q
  have hqhi : q ≤ 72542 := by
    by_contra hc
    have k1 : 72543 * RQ 72543 ≤ q * RQ q := 𝒦 (by omega) (RQ_mono (by omega))
    have k3 : 2619309 * (q * RQ q) ≤ PF b1 b2 b3 b4 b5 * q ^ e * RQ q := by
      calc 2619309 * (q * RQ q) = 2619309 * q * RQ q := by ring
        _ ≤ PF b1 b2 b3 b4 b5 * q ^ e * RQ q := 𝒝 _ (𝒦 hP k0)
    have k4 : 10 ^ 21 ≤ 2619309 * (72543 * RQ 72543) := by norm_num [RQ]
    have k5 := 𝒠 2619309 k1
    omega
  have heq : e ≤ 7 := by
    by_contra hc
    have k1 : 39 ^ 8 ≤ q ^ e := (𝒸 hlo _).trans (𝓀 (by omega) (by omega))
    have k2 : 2619309 * 39 ^ 8 * RQ 39 ≤ PF b1 b2 b3 b4 b5 * q ^ e * RQ q := 𝒦 (𝒦 hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 2619309 * 39 ^ 8 * RQ 39 := by norm_num [RQ]
    omega
  have hmem : q ∈ 𝒣 39 36252 2 := 𝓁.mpr ⟨(q - 39) / 2, by omega, by omega⟩
  have h1 := 𝒩.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, 𝓛] at h1
  exact 𝒩.mp h1 e (𝒞.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b1 b2 b3 b4 b5 q e : ℕ} (h : caseOK b1 b2 b3 b4 b5 q e = true) (hs : PF b1 b2 b3 b4 b5 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b1 b2 b3 b4 b5 q = false) :
    ((14 ≤ Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 b5 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q e) (2 * (PF b1 b2 b3 b4 b5 * q ^ e))) = true) ∨
    gBB 1 (q + 2) ((10 ^ 21 - 1) / (PF b1 b2 b3 b4 b5 * q ^ e)) (SF b1 b2 b3 b4 b5 * sigmaPE q e) (PF b1 b2 b3 b4 b5 * q ^ e) = true) ∨ SF b1 b2 b3 b4 b5 * tN q 2 ≤ 2 * PF b1 b2 b3 b4 b5 * tD q 2 := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [𝓰, 𝓛, 𝒰, 𝒥, decide_eq_true_eq] using h

private lemma box_dec {b1 b2 b3 b4 b5 : ℕ} (h : boxOK b1 b2 b3 b4 b5 = true) (hs : PF b1 b2 b3 b4 b5 * 68757 < 10 ^ 21) :
    2 * PF b1 b2 b3 b4 b5 ≤ SF b1 b2 b3 b4 b5 ∨ qsOK b1 b2 b3 b4 b5 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [𝓰, 𝓛, 𝒰, 𝒥, decide_eq_true_eq] using h

private lemma mainC {b1 b2 b3 b4 b5 q1 q2 q3 f1 f2 f3 : ℕ} (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hb5 : 1 ≤ b5)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime)
    (l1 : 39 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3)
    (hodd : q1 % 2 = 1) (hcov : covB b1 b2 b3 b4 b5 q1 = false)
    (hlt : PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21) (hw : (PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).Weird)
    (hdef : ∀ d ∈ (PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3).properDivisors, d.Deficient) : False := by
  have k1 := 𝒬 hf1.ne' q1
  have z1 := hp1.pos
  have k2 := 𝒬 hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 41 ≤ q2 := by omega
  have k3 := 𝒬 hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 43 ≤ q3 := by omega
  have hP := P0_le hb1 hb2 hb3 hb4 hb5
  have hPd := P0_dvd hb1 hb2 hb3 hb4 hb5
  have hPpos : 0 < PF b1 b2 b3 b4 b5 := by omega
  have s0 : PF b1 b2 b3 b4 b5 * 68757 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 b5 * 68757 = PF b1 b2 b3 b4 b5 * (39 * 41 * 43) := by norm_num
      _ ≤ PF b1 b2 b3 b4 b5 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := 𝒠 _ (𝒦 (𝒦 ((show 39 ≤ q1 ^ f1 by omega)) (show 41 ≤ q2 ^ f2 by omega)) (show 43 ≤ q3 ^ f3 by omega))
      _ = PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b1 b2 b3 b4 b5 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 b5 * q1 ^ f1 * RQ q1 = PF b1 b2 b3 b4 b5 * q1 ^ f1 * ((q1 + 2) * (q1 + 4)) := by rfl
      _ ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3) := 𝒠 _ (𝒦 ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega))
      _ = PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have sz0 : PF b1 b2 b3 b4 b5 * q1 ^ 3 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 b5 * q1 ^ 3 = PF b1 b2 b3 b4 b5 * (q1 * q1 * q1) := by ring
      _ ≤ PF b1 b2 b3 b4 b5 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := 𝒠 _ (𝒦 (𝒦 ((show q1 ≤ q1 ^ f1 by omega)) (show q1 ≤ q2 ^ f2 by omega)) (show q1 ≤ q3 ^ f3 by omega))
      _ = PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ 2 < 10 ^ 21 := by
    calc PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ 2 = PF b1 b2 b3 b4 b5 * q1 ^ f1 * (q2 * q2) := by ring
      _ ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3) := 𝒠 _ (𝒦 ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega))
      _ = PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 2619309 * 39 ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 := 𝒦 hP (show 39 ≤ q1 ^ f1 by omega)
  have M2 : 2619309 * 39 * 41 ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 := 𝒦 M1 (show 41 ≤ q2 ^ f2 by omega)
  have nd1 : ¬ q1 ∣ PF b1 b2 b3 b4 b5 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b1 b2 b3 b4 b5 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have hApos : 0 < PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 := 𝒭 (𝒭 (hPpos) (pow_pos z1 _)) (pow_pos z2 _)
  have hlt2 : PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * 2 ≤ PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := 𝒠 _ (by omega)
  have hPA : PF b1 b2 b3 b4 b5 ∣ PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 := Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _
  rcases box_dec (box_all hb1 hb2 hb3 hb4 hb5 s0) s0 with hab0 | hqs
  · have := 𝒿 hApos hPA
    exact nd_contra hdef (d := PF b1 b2 b3 b4 b5) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS5 hb1 hb2 hb3 hb4 hb5
  have hcase := case_dec (qs_dec hqs hp1 l1 hodd hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b1 b2 b3 b4 b5 * q1 ^ f1).divisors, d = SF b1 b2 b3 b4 b5 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with (⟨hgm, hho⟩ | hbb) | hcut
  · have g1 : Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 b5 * q1 ^ f1)) ∣ ∑ d ∈ (PF b1 b2 b3 b4 b5 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact 𝓓 _ _
    have g2 : Nat.gcd (SF b1 b2 b3 b4 b5 * sigmaPE q1 f1) (2 * (PF b1 b2 b3 b4 b5 * q1 ^ f1)) ∣ 2 * (PF b1 b2 b3 b4 b5 * q1 ^ f1) := 𝓑 _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 72545) sz0 hP (by norm_num) (by norm_num)) f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 3128775) sz1 M1 (by norm_num) (by norm_num)) f2
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hPd) _) _) G2.1 G2.2 hp3 nd3 (by omega) hf3 c1.1 c1.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 72545) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 3128775) sz1 M1 (by norm_num) (by norm_num)) f2
    rw [← hσ1] at hbb
    have ht : tailC 1 (q1 + 2) (PF b1 b2 b3 b4 b5 * q1 ^ f1) (PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, rfl, hp3, hc3, nd3, hf3, G2.1, G2.2⟩
    have hNle : PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 1 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (𝒲 _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 l1 (size_ok (QB := 72545) sz0 hP (by norm_num) (by norm_num)) f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right (hPd) _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 3128775) sz1 M1 (by norm_num) (by norm_num)) f2
    have ht : tailC 2 q1 (PF b1 b2 b3 b4 b5) (PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
      simp only [tailC]
      exact ⟨q1, f1, hp1, le_rfl, nd1, hf1, q2, f2, hp2, hc2, nd2, hf2, q3, f3, rfl, hp3, hc3, nd3, hf3, G2.1, G2.2⟩
    exact ab_cut ht hPpos (by omega) (by rw [sigPF]; exact hcut) hw.1

end Erdos470S223A86

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, prem4, prem5, prem6, prem7⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨⟨a5, b5⟩, _ | ⟨x6, xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩, ⟨hpa4, rfl, hb4⟩, ⟨hpa5, rfl, hb5⟩⟩ := hs
  subst hb0
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [𝓅] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470S223A86.covB b1 b2 b3 b4 b5 q1 = true
  · simp only [Erdos470S223A86.covB, 𝒰, 𝒥, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with hx0 | hx0 | hx0 | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
    · subst hx0
      exact prem0 [(3, 1), (7, b1), (11, b2), (17, b3), (23, b4), (29, b5), (41, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa5, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem1 [(3, 1), (7, b1), (11, b2), (17, b3), (23, b4), (29, b5), (43, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa5, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))))), hrest, by simpa using hl⟩ hpw
    · subst hx0
      exact prem2 [(3, 1), (7, b1), (11, b2), (17, b3), (23, b4), (29, b5), (47, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa5, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))))), hrest, by simpa using hl⟩ hpw
    · exact prem3 [(3, 1), (7, b1), (11, b2), (17, b3), (23, b4), (29, b5)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 1 ≤ b1 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa5, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))),
        by simp only [𝓅]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · subst hx1
      exact prem4 [(3, 1), (7, b1), (11, b2), (17, b3), (23, b4), (29, b5), (53, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa5, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem5 [(3, 1), (7, b1), (11, b2), (17, b3), (23, b4), (29, b5), (59, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa5, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))))), hrest, by simpa using hl⟩ hpw
    · subst hx1
      exact prem6 [(3, 1), (7, b1), (11, b2), (17, b3), (23, b4), (29, b5), (61, f1)] ys ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa5, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))))), hrest, by simpa using hl⟩ hpw
    · exact prem7 [(3, 1), (7, b1), (11, b2), (17, b3), (23, b4), (29, b5)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨by norm_num, rfl, by norm_num, fun _ => rfl⟩ (List.Forall₂.cons ⟨hpa1, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa5, rfl, by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))),
        by simp only [𝓅]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470S223A86.covB b1 b2 b3 b4 b5 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨y4, ys⟩⟩⟩ <;> simp at hl
    simp only [𝓅, 𝔏] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470S223A86.PF b1 b2 b3 b4 b5 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470S223A86.PF, 𝔐, 𝔋, 𝔎, 𝔍, 𝔉, 𝔈]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470S223A86.mainC hb1 hb2 hb3 hb4 hb5 hp1 hp2 hp3 hc1 hc2 hc3 hf1 hf2 hf3 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
