import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1

namespace Erdos470H3

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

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

private def validSeed (M L : ℕ) (l : List ℕ) : Bool :=
  nodupBool l &&
  l.all (fun d => decide (0 < d ∧ d < M ∧ M % d = 0)) &&
  (subsetSumIvs l).any (fun iv => decide (iv.1 ≤ 7 ∧ L ≤ iv.2))

private lemma seed_of_validSeed {M L : ℕ} {l : List ℕ} (hv : validSeed M L l = true) :
    ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ M ∧ d < M) ∧
      ∀ t, 7 ≤ t → t ≤ L → ∃ T ⊆ S, ∑ d ∈ T, d = t := by
  simp only [validSeed, Bool.and_eq_true] at hv
  rcases hv with ⟨⟨hnd_b, hall⟩, hany⟩
  have hnd := nodup_of_nodupBool hnd_b
  have hvalid := validIvs_subsetSumIvs l hnd
  rw [List.any_eq_true] at hany
  obtain ⟨iv, hiv_mem, hiv_dec⟩ := hany
  have hiv := of_decide_eq_true hiv_dec
  rw [List.all_eq_true] at hall
  refine ⟨l.toFinset, ?_, fun t ht1 ht2 => hvalid iv hiv_mem t (by omega) (by omega)⟩
  intro d hd
  have hdl : d ∈ l := List.mem_toFinset.mp hd
  have hprop := of_decide_eq_true (hall d hdl)
  exact ⟨Nat.dvd_of_mod_eq_zero hprop.2.2, hprop.2.1⟩

private def pds_3_1 : List ℕ :=
  [6666891, 2857239, 2222297, 1818243, 1052667, 952413, 645183, 606081, 408177, 350889,
   317471, 259749, 215061, 202027, 150381, 136059, 116963, 95697, 92169, 86583, 71687,
   58653, 58311, 50127, 45353, 37107, 33957, 31899, 30723, 28861, 21483, 19551, 19437,
   16709, 13671, 13167, 12369, 11319, 10633, 10241, 8379, 7161, 6517, 6479, 5301, 4851,
   4557, 4389, 4123, 3773, 3087, 3069, 2793, 2387, 1953, 1881, 1767, 1617, 1519, 1463,
   1197, 1029, 1023, 931, 693, 651, 627, 589, 539, 441, 399, 343, 341, 279, 231, 217,
   209, 171, 147, 133, 99, 93, 77, 63, 57, 49, 33, 31, 21, 19, 11, 9, 7, 3, 1]

private def pds_4_1 : List ℕ :=
  [46668237, 20000673, 15556079, 12727701, 7368669, 6666891, 4516281, 4242567, 2857239,
   2456223, 2222297, 1818243, 1505427, 1414189, 1052667, 952413, 818741, 669879, 645183,
   606081, 501809, 410571, 408177, 350889, 317471, 259749, 237699, 223293, 215061, 202027,
   150381, 136857, 136059, 116963, 95697, 92169, 86583, 79233, 74431, 71687, 58653, 58311,
   50127, 45619, 45353, 37107, 33957, 31899, 30723, 28861, 26411, 21609, 21483, 19551,
   19437, 16709, 13671, 13167, 12369, 11319, 10633, 10241, 8379, 7203, 7161, 6517, 6479,
   5301, 4851, 4557, 4389, 4123, 3773, 3087, 3069, 2793, 2401, 2387, 1953, 1881, 1767,
   1617, 1519, 1463, 1197, 1029, 1023, 931, 693, 651, 627, 589, 539, 441, 399, 343, 341,
   279, 231, 217, 209, 171, 147, 133, 99, 93, 77, 63, 57, 49, 33, 31, 21, 19, 11, 9, 7,
   3, 1]

private def pds_5_1 : List ℕ :=
  [326677659, 140004711, 108892553, 89093907, 51580683, 46668237, 31613967, 29697969,
   20000673, 17193561, 15556079, 12727701, 10537989, 9899323, 7368669, 6666891, 5731187,
   4689153, 4516281, 4242567, 3512663, 2873997, 2857239, 2456223, 2222297, 1818243, 1663893,
   1563051, 1505427, 1414189, 1052667, 957999, 952413, 818741, 669879, 645183, 606081,
   554631, 521017, 501809, 410571, 408177, 350889, 319333, 317471, 259749, 237699, 223293,
   215061, 202027, 184877, 151263, 150381, 136857, 136059, 116963, 95697, 92169, 86583,
   79233, 74431, 71687, 58653, 58311, 50421, 50127, 45619, 45353, 37107, 33957, 31899,
   30723, 28861, 26411, 21609, 21483, 19551, 19437, 16807, 16709, 13671, 13167, 12369,
   11319, 10633, 10241, 8379, 7203, 7161, 6517, 6479, 5301, 4851, 4557, 4389, 4123, 3773,
   3087, 3069, 2793, 2401, 2387, 1953, 1881, 1767, 1617, 1519, 1463, 1197, 1029, 1023,
   931, 693, 651, 627, 589, 539, 441, 399, 343, 341, 279, 231, 217, 209, 171, 147, 133,
   99, 93, 77, 63, 57, 49, 33, 31, 21, 19, 11, 9, 7, 3, 1]

private def pds_3_2 : List ℕ :=
  [206673621, 88574409, 68891207, 56365533, 32632677, 29524803, 20000673, 18788511,
   12653487, 10877559, 9841601, 8052219, 6666891, 6262837, 4661811, 4217829, 3625853,
   2966607, 2857239, 2684073, 2222297, 1818243, 1807641, 1553937, 1405943, 1150317,
   1052667, 988869, 952413, 894691, 665973, 645183, 606081, 602547, 517979, 423801,
   408177, 383439, 350889, 329623, 317471, 259749, 221991, 215061, 202027, 200849,
   164331, 150381, 141267, 136059, 127813, 116963, 95697, 95139, 92169, 86583, 73997,
   71687, 60543, 58653, 58311, 54777, 50127, 47089, 45353, 37107, 33957, 31899, 31713,
   30723, 28861, 21483, 20181, 19551, 19437, 18259, 16709, 13671, 13167, 12369, 11319,
   10633, 10571, 10241, 8649, 8379, 7161, 6727, 6517, 6479, 5301, 4851, 4557, 4389,
   4123, 3773, 3087, 3069, 2883, 2793, 2387, 1953, 1881, 1767, 1617, 1519, 1463, 1197,
   1029, 1023, 961, 931, 693, 651, 627, 589, 539, 441, 399, 343, 341, 279, 231, 217,
   209, 171, 147, 133, 99, 93, 77, 63, 57, 49, 33, 31, 21, 19, 11, 9, 7, 3, 1]

private lemma seed_3_1 :
    ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ 20000673 ∧ d < 20000673) ∧
      ∀ t, 7 ≤ t → t ≤ 19935320 → ∃ T ⊆ S, ∑ d ∈ T, d = t :=
  seed_of_validSeed (l := pds_3_1) (by decide +kernel)

private lemma seed_4_1 :
    ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ 140004711 ∧ d < 140004711) ∧
      ∀ t, 7 ≤ t → t ≤ 139647122 → ∃ T ⊆ S, ∑ d ∈ T, d = t :=
  seed_of_validSeed (l := pds_4_1) (by decide +kernel)

private lemma seed_5_1 :
    ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ 980032977 ∧ d < 980032977) ∧
      ∀ t, 7 ≤ t → t ≤ 977629736 → ∃ T ⊆ S, ∑ d ∈ T, d = t :=
  seed_of_validSeed (l := pds_5_1) (by decide +kernel)

private lemma seed_3_2 :
    ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ 620020863 ∧ d < 620020863) ∧
      ∀ t, 7 ≤ t → t ≤ 619243130 → ∃ T ⊆ S, ∑ d ∈ T, d = t :=
  seed_of_validSeed (l := pds_3_2) (by decide +kernel)

private lemma lift_cov {D L p : ℕ} {S : Finset ℕ}
    (hS : ∀ d ∈ S, d ∣ D ∧ d < D)
    (hcov : ∀ t, 7 ≤ t → t ≤ L → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hL : 7 ≤ L) (hp_pos : 0 < p) (hp_ndvd : ¬ p ∣ D) (hp_step : 7 * p + 7 ≤ L) :
    ∃ S' : Finset ℕ, (∀ d ∈ S', d ∣ D * p ∧ d < D * p) ∧
      ∀ t, 7 ≤ t → t ≤ (p + 1) * L → ∃ T ⊆ S', ∑ d ∈ T, d = t := by
  let S' := S ∪ S.image (p * ·)
  have hS' : ∀ d ∈ S', d ∣ D * p ∧ d < D * p := by
    intro d hd
    rcases Finset.mem_union.mp hd with hdS | hdImg
    · obtain ⟨hdvd, hlt⟩ := hS d hdS
      exact ⟨dvd_mul_of_dvd_left hdvd p, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right D hp_pos)⟩
    · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hdImg
      obtain ⟨hdvd, hlt⟩ := hS x hxS
      exact ⟨by rw [Nat.mul_comm p x]; exact mul_dvd_mul_right hdvd p,
        by rw [Nat.mul_comm D p]; exact Nat.mul_lt_mul_of_pos_left hlt hp_pos⟩
  have hcombine : ∀ a b : ℕ, (a = 0 ∨ (7 ≤ a ∧ a ≤ L)) → (b = 0 ∨ (7 ≤ b ∧ b ≤ L)) →
      ∃ T ⊆ S', ∑ d ∈ T, d = a + p * b := by
    intro a b ha hb
    have getT : ∀ c : ℕ, (c = 0 ∨ (7 ≤ c ∧ c ≤ L)) → ∃ T ⊆ S, ∑ d ∈ T, d = c := by
      rintro c (rfl | ⟨hc1, hc2⟩)
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact hcov c hc1 hc2
    obtain ⟨Ta, hTaS, hTa_sum⟩ := getT a ha
    obtain ⟨Tb, hTbS, hTb_sum⟩ := getT b hb
    have hdisj : Disjoint Ta (Tb.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxTa hxTb
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxTb
      have hdvdD : p * y ∣ D := (hS (p * y) (hTaS hxTa)).1
      exact hp_ndvd (dvd_trans (dvd_mul_right p y) hdvdD)
    refine ⟨Ta ∪ Tb.image (p * ·), Finset.union_subset (Finset.Subset.trans hTaS Finset.subset_union_left)
      (Finset.Subset.trans (Finset.image_subset_image hTbS) Finset.subset_union_right), ?_⟩
    rw [Finset.sum_union hdisj, hTa_sum,
      Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp_pos hxy),
      ← Finset.mul_sum, hTb_sum]
  refine ⟨S', hS', fun t ht1 ht2 => ?_⟩
  by_cases h1 : t ≤ L
  · simpa using hcombine t 0 (Or.inr ⟨ht1, h1⟩) (Or.inl rfl)
  · by_cases h2 : t < p * L + 7
    · let b := (t - 7) / p
      let a := t - p * b
      have hb_lo : 7 ≤ b := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
      have hdiv_mod := Nat.div_add_mod (t - 7) p
      have hmod_lt := Nat.mod_lt (t - 7) hp_pos
      have hb_hi : b < L := by
        by_contra hge
        have hL_le : L ≤ b := Nat.le_of_not_gt hge
        have hpL : p * L ≤ p * b := Nat.mul_le_mul_left p hL_le
        have hb_eq : (t - 7) / p = b := rfl
        rw [hb_eq] at hdiv_mod
        omega
      have ha_lo : 7 ≤ a := by
        change 7 ≤ t - p * ((t - 7) / p)
        omega
      have ha_hi : a ≤ L := by
        change t - p * ((t - 7) / p) ≤ L
        omega
      have hsum : a + p * b = t := by
        change (t - p * ((t - 7) / p)) + p * ((t - 7) / p) = t
        omega
      rw [← hsum]
      exact hcombine a b (Or.inr ⟨ha_lo, ha_hi⟩) (Or.inr ⟨hb_lo, hb_hi.le⟩)
    · have hb_hi : L ≤ L := le_rfl
      let a := t - p * L
      have ha_lo : 7 ≤ a := by omega
      have ha_hi : a ≤ L := by
        have : (p + 1) * L = p * L + L := by ring
        omega
      have hsum : a + p * L = t := by omega
      rw [← hsum]
      exact hcombine a L (Or.inr ⟨ha_lo, ha_hi⟩) (Or.inr ⟨hL, hb_hi⟩)

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    ring
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma abundant_sigma {n : ℕ} (hn : 0 < n) (h : n.Abundant) :
    2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    ring
  unfold Nat.Abundant at h
  omega

private lemma am_gm_3 (x y z : ℕ) : 27 * x * y * z ≤ (x + y + z) ^ 3 := by
  zify
  have h1 : 3 * ((x : ℤ) * y + y * z + z * x) ≤ (x + y + z) ^ 2 := by
    nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((y : ℤ) - z), sq_nonneg ((z : ℤ) - x)]
  have h2 : 9 * ((x : ℤ) * y * z) ≤ (x + y + z) * (x * y + y * z + z * x) := by
    nlinarith [mul_nonneg (Int.natCast_nonneg x) (sq_nonneg ((y : ℤ) - z)),
      mul_nonneg (Int.natCast_nonneg y) (sq_nonneg ((z : ℤ) - x)),
      mul_nonneg (Int.natCast_nonneg z) (sq_nonneg ((x : ℤ) - y))]
  nlinarith [Int.natCast_nonneg x, Int.natCast_nonneg y, Int.natCast_nonneg z]

private lemma excess_lower_of_cube {D sigD q₁ q₂ q₃ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₃ : 1 ≤ q₃) (hD0 : 0 < D) (hsig7 : 7 ≤ sigD)
    (hn : D * q₁ * q₂ * q₃ < 10 ^ 21)
    (hcube : sigD < 2 * D → (2 * D - sigD) ^ 3 * 10 ^ 21 < 27 * D * sigD ^ 3) :
    2 * (D * q₁ * q₂ * q₃) + 7 ≤ sigD * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) := by
  by_cases hge : 2 * D ≤ sigD
  · have hprod1 : 2 * (D * q₁ * q₂ * q₃) ≤ sigD * (q₁ * q₂ * q₃) := by
      have : 2 * (D * q₁ * q₂ * q₃) = (2 * D) * (q₁ * q₂ * q₃) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hge
    have hpos_sum : 1 ≤ q₁ * q₂ + q₁ * q₃ + q₂ * q₃ + q₁ + q₂ + q₃ + 1 := by omega
    have hrem : 7 ≤ sigD * (q₁ * q₂ + q₁ * q₃ + q₂ * q₃ + q₁ + q₂ + q₃ + 1) :=
      le_trans hsig7 (Nat.le_mul_of_pos_right _ hpos_sum)
    have hexp : sigD * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) =
        sigD * (q₁ * q₂ * q₃) + sigD * (q₁ * q₂ + q₁ * q₃ + q₂ * q₃ + q₁ + q₂ + q₃ + 1) := by ring
    omega
  · have hlt : sigD < 2 * D := Nat.lt_of_not_ge hge
    have hc := hcube hlt
    let A := 2 * D - sigD
    have hA_pos : 0 < A := by omega
    let P := q₁ * q₂ * q₃
    let S := q₁ * q₂ + q₁ * q₃ + q₂ * q₃
    have hP_pos : 0 < P := by positivity
    have hDP : D * P < 10 ^ 21 := by
      dsimp only [P]
      calc D * (q₁ * q₂ * q₃) = D * q₁ * q₂ * q₃ := by ring
        _ < 10 ^ 21 := hn
    have h1 : A ^ 3 * (D * P) < A ^ 3 * 10 ^ 21 := Nat.mul_lt_mul_of_pos_left hDP (pow_pos hA_pos 3)
    have h2 : D * (A ^ 3 * P) < D * (27 * sigD ^ 3) := by
      calc D * (A ^ 3 * P) = A ^ 3 * (D * P) := by ring
        _ < 27 * D * sigD ^ 3 := lt_trans h1 hc
        _ = D * (27 * sigD ^ 3) := by ring
    have h3 : A ^ 3 * P < 27 * sigD ^ 3 := Nat.lt_of_mul_lt_mul_left h2
    have h4 : (A * P) ^ 3 < 27 * sigD ^ 3 * P ^ 2 := by
      calc (A * P) ^ 3 = (A ^ 3 * P) * P ^ 2 := by ring
        _ < (27 * sigD ^ 3) * P ^ 2 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hP_pos 2)
        _ = 27 * sigD ^ 3 * P ^ 2 := by ring
    have ham := am_gm_3 (q₁ * q₂) (q₁ * q₃) (q₂ * q₃)
    have ham' : 27 * P ^ 2 ≤ S ^ 3 := by
      calc 27 * P ^ 2 = 27 * (q₁ * q₂) * (q₁ * q₃) * (q₂ * q₃) := by dsimp only [P]; ring
        _ ≤ (q₁ * q₂ + q₁ * q₃ + q₂ * q₃) ^ 3 := ham
    have h5 : (A * P) ^ 3 < (sigD * S) ^ 3 := by
      calc (A * P) ^ 3 < sigD ^ 3 * (27 * P ^ 2) := by linarith
        _ ≤ sigD ^ 3 * S ^ 3 := Nat.mul_le_mul_left _ ham'
        _ = (sigD * S) ^ 3 := by ring
    have hAP_lt : A * P < sigD * S := by
      by_contra hcon
      have hpow : (sigD * S) ^ 3 ≤ (A * P) ^ 3 := Nat.pow_le_pow_left (Nat.le_of_not_gt hcon) 3
      omega
    have hexp : sigD * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) =
        sigD * P + sigD * S + sigD * (q₁ + q₂ + q₃ + 1) := by
      dsimp only [P, S]; ring
    have h2n : 2 * (D * q₁ * q₂ * q₃) = (sigD + A) * P := by
      have hD_eq : 2 * D = sigD + A := by omega
      calc 2 * (D * q₁ * q₂ * q₃) = (2 * D) * P := by dsimp only [P]; ring
        _ = (sigD + A) * P := by rw [hD_eq]
    have hsig_ge : 7 ≤ sigD * (q₁ + q₂ + q₃ + 1) := by nlinarith
    nlinarith

private lemma prime_not_dvd_mul_pow {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    ¬ p ∣ q ^ e := by
  intro hdvd
  have h1 : p ∣ q := hp.dvd_of_dvd_pow hdvd
  rcases (Nat.dvd_prime hq).mp h1 with rfl | rfl
  · exact absurd hp (by decide)
  · omega

private lemma prime_not_dvd_prefix {p₀ e₇ e₃₁ : ℕ} (hp₀ : p₀.Prime) (h31 : 31 < p₀) :
    ¬ p₀ ∣ 9 * 7 ^ e₇ * 11 * 19 * 31 ^ e₃₁ := by
  have h3 : ¬ p₀ ∣ 3 ^ 2 := prime_not_dvd_mul_pow hp₀ (by decide) (by omega)
  have h7 : ¬ p₀ ∣ 7 ^ e₇ := prime_not_dvd_mul_pow hp₀ (by decide) (by omega)
  have h11 : ¬ p₀ ∣ 11 ^ 1 := prime_not_dvd_mul_pow hp₀ (by decide) (by omega)
  have h19 : ¬ p₀ ∣ 19 ^ 1 := prime_not_dvd_mul_pow hp₀ (by decide) (by omega)
  have h31' : ¬ p₀ ∣ 31 ^ e₃₁ := prime_not_dvd_mul_pow hp₀ (by decide) h31
  intro hdvd
  rw [show 9 * 7 ^ e₇ * 11 * 19 * 31 ^ e₃₁ = 3 ^ 2 * 7 ^ e₇ * 11 ^ 1 * 19 ^ 1 * 31 ^ e₃₁ by ring] at hdvd
  rcases hp₀.dvd_mul.mp hdvd with h | h
  · rcases hp₀.dvd_mul.mp h with h | h
    · rcases hp₀.dvd_mul.mp h with h | h
      · rcases hp₀.dvd_mul.mp h with h | h
        · exact h3 h
        · exact h7 h
      · exact h11 h
    · exact h19 h
  · exact h31' h

private lemma prime_not_dvd_prefix_p {p M₀ p₀ : ℕ} (hp : p.Prime) (hp₀ : 0 < p₀)
    (hM : ¬ p ∣ M₀) (hlt : p₀ < p) :
    ¬ p ∣ M₀ * p₀ := by
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact hM h
  · have := Nat.le_of_dvd hp₀ h; omega

private lemma solve_core {p₀ e₇ e₃₁ M₀ sigM₀ L₀ q₁ q₂ q₃ : ℕ}
    (hp₀_lo : 877 ≤ p₀) (hp₀_hi : p₀ ≤ 907)
    (hp₀_pr : p₀.Prime) (hq₁_pr : q₁.Prime) (hq₂_pr : q₂.Prime) (hq₃_pr : q₃.Prime)
    (hpq₁ : p₀ + 2 ≤ q₁) (hq₁₂ : q₁ + 2 ≤ q₂) (hq₂₃ : q₂ + 2 ≤ q₃)
    (hM₀_eq : M₀ = 9 * 7 ^ e₇ * 11 * 19 * 31 ^ e₃₁)
    (hsigM₀_eq : sigM₀ = 13 * sigmaPE 7 e₇ * 12 * 20 * sigmaPE 31 e₃₁)
    (hL₀_eq : L₀ = sigM₀ - M₀ - 7)
    (hM₀_lo : 20000673 ≤ M₀) (hL₀_lo : 19935320 ≤ L₀) (hL₀_le : L₀ + M₀ + 7 = sigM₀)
    (hcube : sigM₀ * (p₀ + 1) < 2 * (M₀ * p₀) →
      (2 * (M₀ * p₀) - sigM₀ * (p₀ + 1)) ^ 3 * 10 ^ 21 < 27 * (M₀ * p₀) * (sigM₀ * (p₀ + 1)) ^ 3)
    (hseed : ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ M₀ ∧ d < M₀) ∧
      ∀ t, 7 ≤ t → t ≤ L₀ → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hn_eq : M₀ * p₀ * q₁ * q₂ * q₃ < 10 ^ 21)
    (hW : (M₀ * p₀ * q₁ * q₂ * q₃).Weird)
    (hsig_eq : ∑ d ∈ (M₀ * p₀ * q₁ * q₂ * q₃).divisors, d =
      sigM₀ * (p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1)) :
    False := by
  have hM₀_pos : 0 < M₀ := by omega
  have hp₀_pos : 0 < p₀ := by omega
  have hq₁_pos : 0 < q₁ := by omega
  have hq₂_pos : 0 < q₂ := by omega
  have hq₃_pos : 0 < q₃ := by omega
  have hpos : 0 < M₀ * p₀ * q₁ * q₂ * q₃ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM₀_pos hp₀_pos) hq₁_pos) hq₂_pos) hq₃_pos
  have hAb := abundant_sigma hpos hW.1
  rw [hsig_eq] at hAb
  have hq₃_lt : q₃ < 73620 := by
    by_contra hge
    have hq₃_ge : 73620 ≤ q₃ := Nat.le_of_not_gt hge
    have hq₁_ge : 879 ≤ q₁ := by omega
    have hq₂_ge : 881 ≤ q₂ := by omega
    have hbig : 10 ^ 21 ≤ M₀ * p₀ * q₁ * q₂ * q₃ := by
      calc 10 ^ 21 ≤ 20000673 * 877 * 879 * 881 * 73620 := by norm_num
        _ ≤ M₀ * p₀ * q₁ * q₂ * q₃ := by gcongr
    omega
  have hq₁_lt : q₁ < 73620 := by omega
  have hq₂_lt : q₂ < 73620 := by omega
  have hnd_p₀ : ¬ p₀ ∣ M₀ := by rw [hM₀_eq]; exact prime_not_dvd_prefix hp₀_pr (by omega)
  have hnd_q₁_M : ¬ q₁ ∣ M₀ := by rw [hM₀_eq]; exact prime_not_dvd_prefix hq₁_pr (by omega)
  have hnd_q₂_M : ¬ q₂ ∣ M₀ := by rw [hM₀_eq]; exact prime_not_dvd_prefix hq₂_pr (by omega)
  have hnd_q₃_M : ¬ q₃ ∣ M₀ := by rw [hM₀_eq]; exact prime_not_dvd_prefix hq₃_pr (by omega)
  have hnd_q₁ : ¬ q₁ ∣ M₀ * p₀ := prime_not_dvd_prefix_p hq₁_pr hp₀_pos hnd_q₁_M (by omega)
  have hnd_q₂ : ¬ q₂ ∣ M₀ * p₀ * q₁ :=
    prime_not_dvd_prefix_p hq₂_pr hq₁_pos
      (prime_not_dvd_prefix_p hq₂_pr hp₀_pos hnd_q₂_M (by omega)) (by omega)
  have hnd_q₃ : ¬ q₃ ∣ M₀ * p₀ * q₁ * q₂ :=
    prime_not_dvd_prefix_p hq₃_pr hq₂_pos
      (prime_not_dvd_prefix_p hq₃_pr hq₁_pos
        (prime_not_dvd_prefix_p hq₃_pr hp₀_pos hnd_q₃_M (by omega)) (by omega))
      (by omega)
  obtain ⟨S₀, hS₀, hcov₀⟩ := hseed
  have hp₀_step : 7 * p₀ + 7 ≤ L₀ := by
    calc 7 * p₀ + 7 ≤ 7 * 907 + 7 := by omega
      _ ≤ 19935320 := by norm_num
      _ ≤ L₀ := hL₀_lo
  obtain ⟨S₁, hS₁, hcov₁⟩ := lift_cov hS₀ hcov₀ (by omega) hp₀_pos hnd_p₀ hp₀_step
  have hL₁_lo : 7 ≤ (p₀ + 1) * L₀ :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  have hL₁_step : 7 * q₁ + 7 ≤ (p₀ + 1) * L₀ := by
    calc 7 * q₁ + 7 ≤ 7 * 73620 + 7 := by omega
      _ ≤ 878 * 19935320 := by norm_num
      _ ≤ (p₀ + 1) * L₀ := Nat.mul_le_mul (by omega) hL₀_lo
  obtain ⟨S₂, hS₂, hcov₂⟩ := lift_cov hS₁ hcov₁ hL₁_lo hq₁_pos hnd_q₁ hL₁_step
  have hL₂_lo : 7 ≤ (q₁ + 1) * ((p₀ + 1) * L₀) :=
    le_trans hL₁_lo (Nat.le_mul_of_pos_left _ (by omega))
  have hL₂_step : 7 * q₂ + 7 ≤ (q₁ + 1) * ((p₀ + 1) * L₀) := by
    calc 7 * q₂ + 7 ≤ 7 * 73620 + 7 := by omega
      _ ≤ 880 * (878 * 19935320) := by norm_num
      _ ≤ (q₁ + 1) * ((p₀ + 1) * L₀) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hL₀_lo)
  obtain ⟨S₃, hS₃, hcov₃⟩ := lift_cov hS₂ hcov₂ hL₂_lo hq₂_pos hnd_q₂ hL₂_step
  have hL₃_lo : 7 ≤ (q₂ + 1) * ((q₁ + 1) * ((p₀ + 1) * L₀)) :=
    le_trans hL₂_lo (Nat.le_mul_of_pos_left _ (by omega))
  have hL₃_step : 7 * q₃ + 7 ≤ (q₂ + 1) * ((q₁ + 1) * ((p₀ + 1) * L₀)) := by
    calc 7 * q₃ + 7 ≤ 7 * 73620 + 7 := by omega
      _ ≤ 882 * (880 * (878 * 19935320)) := by norm_num
      _ ≤ (q₂ + 1) * ((q₁ + 1) * ((p₀ + 1) * L₀)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hL₀_lo))
  obtain ⟨S₄, hS₄, hcov₄⟩ := lift_cov hS₃ hcov₃ hL₃_lo hq₃_pos hnd_q₃ hL₃_step
  have hS₄_prop : S₄ ⊆ (M₀ * p₀ * q₁ * q₂ * q₃).properDivisors := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := hS₄ d hd
    exact Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
  have he_lo : 2 * (M₀ * p₀ * q₁ * q₂ * q₃) + 7 ≤
      sigM₀ * (p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) := by
    have hD_pos : 0 < M₀ * p₀ := Nat.mul_pos hM₀_pos hp₀_pos
    have hsigM₀_lo : 7 ≤ sigM₀ := by omega
    have hsigD_lo : 7 ≤ sigM₀ * (p₀ + 1) :=
      le_trans hsigM₀_lo (Nat.le_mul_of_pos_right _ (by omega))
    have hD_assoc : M₀ * p₀ * q₁ * q₂ * q₃ = (M₀ * p₀) * q₁ * q₂ * q₃ := by ring
    have hsig_assoc : sigM₀ * (p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) =
        (sigM₀ * (p₀ + 1)) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) := by ring
    rw [hD_assoc, hsig_assoc]
    exact excess_lower_of_cube hq₁_pos hq₂_pos hq₃_pos hD_pos hsigD_lo
      (by rwa [← hD_assoc]) hcube
  have he_hi : sigM₀ * (p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) - 2 * (M₀ * p₀ * q₁ * q₂ * q₃) ≤
      (q₃ + 1) * ((q₂ + 1) * ((q₁ + 1) * ((p₀ + 1) * L₀))) := by
    have hp₀_r : 877 * (p₀ + 1) ≤ 878 * p₀ := by omega
    have hq₁_r : 879 * (q₁ + 1) ≤ 880 * q₁ := by omega
    have hq₂_r : 881 * (q₂ + 1) ≤ 882 * q₂ := by omega
    have hq₃_r : 883 * (q₃ + 1) ≤ 884 * q₃ := by omega
    have hprod_le : (877 * 879 * 881 * 883) * ((M₀ + 7) * ((p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1))) ≤
        (M₀ + 7) * ((878 * p₀) * (880 * q₁) * (882 * q₂) * (884 * q₃)) := by
      calc (877 * 879 * 881 * 883) * ((M₀ + 7) * ((p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1)))
          = (M₀ + 7) * ((877 * (p₀ + 1)) * (879 * (q₁ + 1)) * (881 * (q₂ + 1)) * (883 * (q₃ + 1))) := by ring
        _ ≤ (M₀ + 7) * ((878 * p₀) * (880 * q₁) * (882 * q₂) * (884 * q₃)) := by gcongr
    have hM_le : (M₀ + 7) * (878 * 880 * 882 * 884) ≤ 2 * M₀ * (877 * 879 * 881 * 883) := by omega
    have hcomb : (877 * 879 * 881 * 883) * ((M₀ + 7) * ((p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1))) ≤
        (877 * 879 * 881 * 883) * (2 * (M₀ * p₀ * q₁ * q₂ * q₃)) := by
      calc (877 * 879 * 881 * 883) * ((M₀ + 7) * ((p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1)))
          ≤ (M₀ + 7) * ((878 * p₀) * (880 * q₁) * (882 * q₂) * (884 * q₃)) := hprod_le
        _ = ((M₀ + 7) * (878 * 880 * 882 * 884)) * (p₀ * q₁ * q₂ * q₃) := by ring
        _ ≤ (2 * M₀ * (877 * 879 * 881 * 883)) * (p₀ * q₁ * q₂ * q₃) := Nat.mul_le_mul_right _ hM_le
        _ = (877 * 879 * 881 * 883) * (2 * (M₀ * p₀ * q₁ * q₂ * q₃)) := by ring
    have hle := Nat.le_of_mul_le_mul_left hcomb (by norm_num)
    have hsplit : sigM₀ * (p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) =
        (q₃ + 1) * ((q₂ + 1) * ((q₁ + 1) * ((p₀ + 1) * L₀))) +
          (M₀ + 7) * ((p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1)) := by
      rw [← hL₀_le]; ring
    omega
  obtain ⟨T, hTS₄, hTsum⟩ := hcov₄
    (sigM₀ * (p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1) - 2 * (M₀ * p₀ * q₁ * q₂ * q₃))
    (by omega) he_hi
  exact hW.2 (pseudoperfect_of_complement hpos (by rw [hsig_eq]; exact hAb)
    (Finset.Subset.trans hTS₄ hS₄_prop) (by rw [hsig_eq]; exact hTsum))

private lemma solve_branch {p₀ e₇ e₃₁ M₀ sigM₀ L₀ q₁ q₂ q₃ : ℕ}
    (hp₀_lo : 877 ≤ p₀) (hp₀_hi : p₀ ≤ 907)
    (hp₀_pr : p₀.Prime) (hq₁_pr : q₁.Prime) (hq₂_pr : q₂.Prime) (hq₃_pr : q₃.Prime)
    (hpq₁ : p₀ + 2 ≤ q₁) (hq₁₂ : q₁ + 2 ≤ q₂) (hq₂₃ : q₂ + 2 ≤ q₃)
    (hM₀_eq : M₀ = 9 * 7 ^ e₇ * 11 * 19 * 31 ^ e₃₁)
    (hsigM₀_eq : sigM₀ = 13 * sigmaPE 7 e₇ * 12 * 20 * sigmaPE 31 e₃₁)
    (hL₀_eq : L₀ = sigM₀ - M₀ - 7)
    (hM₀_lo : 20000673 ≤ M₀) (hL₀_lo : 19935320 ≤ L₀) (hL₀_le : L₀ + M₀ + 7 = sigM₀)
    (hcube : sigM₀ * (p₀ + 1) < 2 * (M₀ * p₀) →
      (2 * (M₀ * p₀) - sigM₀ * (p₀ + 1)) ^ 3 * 10 ^ 21 < 27 * (M₀ * p₀) * (sigM₀ * (p₀ + 1)) ^ 3)
    (hseed : ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ M₀ ∧ d < M₀) ∧
      ∀ t, 7 ≤ t → t ≤ L₀ → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hn_eq : 9 * 7 ^ e₇ * 11 * 19 * 31 ^ e₃₁ * p₀ * q₁ * q₂ * q₃ < 10 ^ 21)
    (hW : (9 * 7 ^ e₇ * 11 * 19 * 31 ^ e₃₁ * p₀ * q₁ * q₂ * q₃).Weird)
    (hsig_eq : ∑ d ∈ (9 * 7 ^ e₇ * 11 * 19 * 31 ^ e₃₁ * p₀ * q₁ * q₂ * q₃).divisors, d =
      (13 * sigmaPE 7 e₇ * 12 * 20 * sigmaPE 31 e₃₁) * (p₀ + 1) * (q₁ + 1) * (q₂ + 1) * (q₃ + 1)) :
    False := by
  rw [← hM₀_eq] at hn_eq hW hsig_eq
  rw [← hsigM₀_eq] at hsig_eq
  exact solve_core hp₀_lo hp₀_hi hp₀_pr hq₁_pr hq₂_pr hq₃_pr hpq₁ hq₁₂ hq₂₃
    hM₀_eq hsigM₀_eq hL₀_eq hM₀_lo hL₀_lo hL₀_le hcube hseed hn_eq hW hsig_eq

private lemma solve_p0 (p₀ : ℕ) (hp0 : p₀ = 877 ∨ p₀ = 883 ∨ p₀ = 907)
    (xs ys : List (ℕ × ℕ))
    (hxs : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 2, true), (7, 3, false), (11, 1, true), (19, 1, true), (31, 1, false), (p₀, 1, false)] xs)
    (hys : ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) (p₀ + 2) ∧ ys.length = 3)
    (hord : (∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1))
    (hn : ((xs ++ ys).map fun (p, e) => (p ^ e : ℕ)).prod < 10 ^ 21)
    (hW : Nat.Weird (((xs ++ ys).map fun (p, e) => (p ^ e : ℕ)).prod)) : False := by
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p7, e7⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11, e11⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p19, e19⟩, xs4, h19, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p31, e31⟩, xs5, h31, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pp0, f0⟩, xs6, hp0_s, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h7 with ⟨_, rfl, he7_lo, _⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases h19 with ⟨_, rfl, _, he19_eq⟩
  rcases h31 with ⟨_, rfl, he31_lo, _⟩
  rcases hp0_s with ⟨hp0_pr, rfl, hf0_lo, _⟩
  dsimp only at he3_eq he7_lo he11_eq he19_eq he31_lo hp0_pr hf0_lo hord hn hW
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  have he19 : e19 = 1 := (he19_eq rfl).symm
  subst he3 he11 he19
  rcases hys with ⟨hys_fold, hys_len⟩
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hys_len
  simp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hpq1, _, hq1_pr, _, hf1_lo, hq12, _, hq2_pr, _, hf2_lo, hq23, _, hq3_pr, _, hf3_lo, _⟩
  have hp0_lo : 877 ≤ p₀ := by rcases hp0 with rfl | rfl | rfl <;> omega
  have hp0_hi : p₀ ≤ 907 := by rcases hp0 with rfl | rfl | rfl <;> omega
  have hn_eq : (([(3, 2), (7, e7), (11, 1), (19, 1), (31, e31), (p₀, f0)] ++ [(q1, f1), (q2, f2), (q3, f3)]).map
      fun (p, e) => p ^ e).prod =
      9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    norm_num
    ring
  have hn_lt0 : 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 < 10 ^ 21 := by
    calc 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3
        = (([(3, 2), (7, e7), (11, 1), (19, 1), (31, e31), (p₀, f0)] ++ [(q1, f1), (q2, f2), (q3, f3)]).map
            fun (p, e) => p ^ e).prod := hn_eq.symm
      _ < 10 ^ 21 := hn
  have hq1_lo : 879 ≤ q1 := by omega
  have hq2_lo : 881 ≤ q2 := by omega
  have hq3_lo : 883 ≤ q3 := by omega
  have h7_pow : 7 ^ 3 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by norm_num) he7_lo
  have h31_pow : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by norm_num) he31_lo
  have hp0_pow : 877 ≤ p₀ ^ f0 := le_trans hp0_lo (by simpa using Nat.pow_le_pow_right (by omega) hf0_lo)
  have hq1_pow : 879 ≤ q1 ^ f1 := le_trans hq1_lo (by simpa using Nat.pow_le_pow_right (by omega) hf1_lo)
  have hq2_pow : 881 ≤ q2 ^ f2 := le_trans hq2_lo (by simpa using Nat.pow_le_pow_right (by omega) hf2_lo)
  have hq3_pow : 883 ≤ q3 ^ f3 := le_trans hq3_lo (by simpa using Nat.pow_le_pow_right (by omega) hf3_lo)
  have hf0_eq : f0 = 1 := by
    by_contra hne
    have hf0_ge : 2 ≤ f0 := by omega
    have hp0_sq : 877 ^ 2 ≤ p₀ ^ f0 :=
      le_trans (Nat.pow_le_pow_left hp0_lo 2) (Nat.pow_le_pow_right (by omega) hf0_ge)
    have hbig : 10 ^ 21 ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc 10 ^ 21 ≤ 9 * 7 ^ 3 * 11 * 19 * 31 * 877 ^ 2 * 879 * 881 * 883 := by norm_num
        _ ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
          gcongr
    exact absurd hbig (not_le_of_gt hn_lt0)
  have hf1_eq : f1 = 1 := by
    by_contra hne
    have hf1_ge : 2 ≤ f1 := by omega
    have hq1_sq : 879 ^ 2 ≤ q1 ^ f1 :=
      le_trans (Nat.pow_le_pow_left hq1_lo 2) (Nat.pow_le_pow_right (by omega) hf1_ge)
    have hbig : 10 ^ 21 ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc 10 ^ 21 ≤ 9 * 7 ^ 3 * 11 * 19 * 31 * 877 * 879 ^ 2 * 881 * 883 := by norm_num
        _ ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
          gcongr
    exact absurd hbig (not_le_of_gt hn_lt0)
  have hf2_eq : f2 = 1 := by
    by_contra hne
    have hf2_ge : 2 ≤ f2 := by omega
    have hq2_sq : 881 ^ 2 ≤ q2 ^ f2 :=
      le_trans (Nat.pow_le_pow_left hq2_lo 2) (Nat.pow_le_pow_right (by omega) hf2_ge)
    have hbig : 10 ^ 21 ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc 10 ^ 21 ≤ 9 * 7 ^ 3 * 11 * 19 * 31 * 877 * 879 * 881 ^ 2 * 883 := by norm_num
        _ ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
          gcongr
    exact absurd hbig (not_le_of_gt hn_lt0)
  have hf3_eq : f3 = 1 := by
    by_contra hne
    have hf3_ge : 2 ≤ f3 := by omega
    have hq3_sq : 883 ^ 2 ≤ q3 ^ f3 :=
      le_trans (Nat.pow_le_pow_left hq3_lo 2) (Nat.pow_le_pow_right (by omega) hf3_ge)
    have hbig : 10 ^ 21 ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc 10 ^ 21 ≤ 9 * 7 ^ 3 * 11 * 19 * 31 * 877 * 879 * 881 * 883 ^ 2 := by norm_num
        _ ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
          gcongr
    exact absurd hbig (not_le_of_gt hn_lt0)
  subst hf0_eq hf1_eq hf2_eq hf3_eq
  have he7_hi : e7 ≤ 5 := by
    by_contra hgt
    have he7_ge : 6 ≤ e7 := Nat.lt_of_not_ge hgt
    have h7_6 : 7 ^ 6 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by norm_num) he7_ge
    have hbig : 10 ^ 21 ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ 1 * q1 ^ 1 * q2 ^ 1 * q3 ^ 1 := by
      calc 10 ^ 21 ≤ 9 * 7 ^ 6 * 11 * 19 * 31 * 877 * 879 * 881 * 883 := by norm_num
        _ ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ 1 * q1 ^ 1 * q2 ^ 1 * q3 ^ 1 := by
          gcongr
    exact absurd hbig (not_le_of_gt hn_lt0)
  have he31_hi : e31 ≤ 2 := by
    by_contra hgt
    have he31_ge : 3 ≤ e31 := Nat.lt_of_not_ge hgt
    have h31_3 : 31 ^ 3 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by norm_num) he31_ge
    have hbig : 10 ^ 21 ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ 1 * q1 ^ 1 * q2 ^ 1 * q3 ^ 1 := by
      calc 10 ^ 21 ≤ 9 * 7 ^ 3 * 11 * 19 * 31 ^ 3 * 877 * 879 * 881 * 883 := by norm_num
        _ ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ 1 * q1 ^ 1 * q2 ^ 1 * q3 ^ 1 := by
          gcongr
    exact absurd hbig (not_le_of_gt hn_lt0)
  have hnot_both : ¬ (4 ≤ e7 ∧ 2 ≤ e31) := by
    rintro ⟨he7_ge, he31_ge⟩
    have h7_4 : 7 ^ 4 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by norm_num) he7_ge
    have h31_2 : 31 ^ 2 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by norm_num) he31_ge
    have hbig : 10 ^ 21 ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ 1 * q1 ^ 1 * q2 ^ 1 * q3 ^ 1 := by
      calc 10 ^ 21 ≤ 9 * 7 ^ 4 * 11 * 19 * 31 ^ 2 * 877 * 879 * 881 * 883 := by norm_num
        _ ≤ 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ ^ 1 * q1 ^ 1 * q2 ^ 1 * q3 ^ 1 := by
          gcongr
    exact absurd hbig (not_le_of_gt hn_lt0)
  let ys1 : List (ℕ × ℕ) := [(3, 2), (7, e7), (11, 1), (19, 1), (31, e31), (p₀, 1)] ++ [(q1, 1), (q2, 1), (q3, 1)]
  have hsig := sum_divisors_eq_prod_sigmaPE ys1 hord.1 hord.2
  have hsig_rw : ∑ d ∈ (9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ * q1 * q2 * q3).divisors, d =
      (13 * sigmaPE 7 e7 * 12 * 20 * sigmaPE 31 e31) * (p₀ + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    have hprod_eq : (ys1.map fun (p, e) => p ^ e).prod =
        9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ * q1 * q2 * q3 := by
      simpa [ys1, pow_one] using hn_eq
    have hsig_prod : (ys1.map fun (p, e) => sigmaPE p e).prod =
        (13 * sigmaPE 7 e7 * 12 * 20 * sigmaPE 31 e31) * (p₀ + 1) * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
      simp only [ys1, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]
      have hs3 : sigmaPE 3 2 = 13 := by decide
      have hs11 : sigmaPE 11 1 = 12 := by decide
      have hs19 : sigmaPE 19 1 = 20 := by decide
      have hsp0 : sigmaPE p₀ 1 = p₀ + 1 := by simp [sigmaPE]; ring
      have hsq1 : sigmaPE q1 1 = q1 + 1 := by simp [sigmaPE]; ring
      have hsq2 : sigmaPE q2 1 = q2 + 1 := by simp [sigmaPE]; ring
      have hsq3 : sigmaPE q3 1 = q3 + 1 := by simp [sigmaPE]; ring
      rw [hs3, hs11, hs19, hsp0, hsq1, hsq2, hsq3]
      ring
    rw [← hprod_eq, hsig, hsig_prod]
  have hW' : (9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ * q1 * q2 * q3).Weird := by
    have hEq : (ys1.map fun (p, e) => (p ^ e : ℕ)).prod =
        9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ * q1 * q2 * q3 := by
      simpa [ys1, pow_one] using hn_eq
    rw [← hEq]
    exact hW
  have hn_lt : 9 * 7 ^ e7 * 11 * 19 * 31 ^ e31 * p₀ * q1 * q2 * q3 < 10 ^ 21 := by
    simpa [pow_one] using hn_lt0
  have hcases : (e7 = 3 ∧ e31 = 1) ∨ (e7 = 4 ∧ e31 = 1) ∨ (e7 = 5 ∧ e31 = 1) ∨ (e7 = 3 ∧ e31 = 2) := by
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine solve_branch (sigM₀ := 39936000) hp0_lo hp0_hi hp0_pr hq1_pr hq2_pr hq3_pr hpq1 hq12 hq23
      (by norm_num) (by simp only [sigmaPE]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ seed_3_1 hn_lt hW' hsig_rw
    intro _; rcases hp0 with rfl | rfl | rfl <;> norm_num
  · refine solve_branch (sigM₀ := 279651840) hp0_lo hp0_hi hp0_pr hq1_pr hq2_pr hq3_pr hpq1 hq12 hq23
      (by norm_num) (by simp only [sigmaPE]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ seed_4_1 hn_lt hW' hsig_rw
    intro _; rcases hp0 with rfl | rfl | rfl <;> norm_num
  · refine solve_branch (sigM₀ := 1957662720) hp0_lo hp0_hi hp0_pr hq1_pr hq2_pr hq3_pr hpq1 hq12 hq23
      (by norm_num) (by simp only [sigmaPE]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ seed_5_1 hn_lt hW' hsig_rw
    intro _; rcases hp0 with rfl | rfl | rfl <;> norm_num
  · refine solve_branch (sigM₀ := 1239264000) hp0_lo hp0_hi hp0_pr hq1_pr hq2_pr hq3_pr hpq1 hq12 hq23
      (by norm_num) (by simp only [sigmaPE]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ?_ seed_3_2 hn_lt hW' hsig_rw
    intro hlt
    rcases hp0 with rfl | rfl | rfl <;> norm_num at hlt

end Erdos470H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys h1 h2 n hn hW _
    exact Erdos470H3.solve_p0 877 (Or.inl rfl) xs ys h1.1 h1.2 h2 hn hW
  · intro xs ys h1 h2 n hn hW _
    exact Erdos470H3.solve_p0 883 (Or.inr (Or.inl rfl)) xs ys h1.1 h1.2 h2 hn hW
  · intro xs ys h1 h2 n hn hW _
    exact Erdos470H3.solve_p0 907 (Or.inr (Or.inr rfl)) xs ys h1.1 h1.2 h2 hn hW
