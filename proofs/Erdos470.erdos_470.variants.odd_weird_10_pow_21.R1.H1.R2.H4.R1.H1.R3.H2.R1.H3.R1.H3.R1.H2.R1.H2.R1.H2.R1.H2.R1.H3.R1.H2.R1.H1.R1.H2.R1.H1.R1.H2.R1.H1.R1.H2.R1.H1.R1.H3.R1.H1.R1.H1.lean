import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1 (s199/s206/s224 gap+complement+ab_cut+gBB method, adapted from Erdos470S224S1). Dispatches prem0..prem5 leaving q1 in {53,61,79,83,89}; proves PP via baseOK 22598163 + bp3/bp7/bp19/bp29/bp31 and closes all 176 boxes via qsOK + gBB 3. -/
namespace Erdos470C155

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
  | 10 => [1, 9]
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

private lemma rep_ok : ∀ b, b < 19 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 22598163 % x = 0 ∧ x < 22598163 := by decide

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

private lemma small_rep {B b : ℕ} (hP0 : 22598163 ∣ B) (hB : 22598163 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 22598163 ≤ A) (hP0 : 22598163 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 22598163 ≤ A) (hP0 : 22598163 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

private lemma grow' {A q : ℕ} (hA : 22598163 ≤ A) (hP0 : 22598163 ∣ A) (hP : PP A)
    (hr : 1924 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 33 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1924 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1924 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 33 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 22598163 ≤ q * A := Nat.mul_le_mul_left q hA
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

private lemma grow {A q : ℕ} (hA : 22598163 ≤ A) (hP0 : 22598163 ∣ A) (hP : PP A)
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

private lemma finish {A r e g : ℕ} (hA : 22598163 ≤ A) (hP0 : 22598163 ∣ A) (hP : PP A)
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
  have hP0N : 22598163 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 22598163 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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

private def jmp (lo num den : ℕ) : ℕ := max lo (2 * ((num / (2 * den - num) + 1) / 2) + 1)

private def gBB : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, cap, num, den => leafOK lo cap num den
  | k + 1, lo, cap, num, den => decide (2 * den ≤ num) || qloop (gBB k) (k + 1) 100000 (jmp lo num den) cap num den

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

private lemma gcd_tail : ∀ (k lo A N g : ℕ), tailC k lo A N → 22598163 ≤ A → 22598163 ∣ A → 39 ≤ lo + 2 * k →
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

private lemma leaf_sound {lo cap A r f : ℕ} (hA : 22598163 ≤ A) (hP0 : 22598163 ∣ A) (hP : PP A)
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
  have hP0N : 22598163 ∣ A * r ^ f := Dvd.dvd.mul_right hP0 _
  have hP0le : 22598163 ≤ A * r ^ f := le_trans hA (Nat.le_mul_of_pos_right A (by omega))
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
    tailC k lo A N → N / A ≤ cap → 22598163 ≤ A → 22598163 ∣ A → 33 ≤ lo → 39 ≤ lo + 2 * k →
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
    have hAq : 22598163 ≤ A * q ^ e := le_trans hA (Nat.le_mul_of_pos_right A hpos)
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
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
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


/- ### Growing PP along powers of 3, 7, 19, 29, 31 from baseOK on 22598163 -/

private lemma bump {m a q w : ℕ} (hq : q.Prime) (hqm : ¬ q ∣ m) (hm : 0 < m) (hP : PP (m * q ^ a))
    (hrun : ∀ s, w ≤ s → s ≤ w + q - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s)
    (hH : w + q * 19 + 19 ≤ (∑ d ∈ (m * q ^ a).divisors, d) - m * q ^ a + 1)
    (hM : (∑ d ∈ m.divisors, d) + 38 * q + q * (m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d) :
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
  have low : ∀ t, 19 ≤ t → 2 * t + q * (m * q ^ a) ≤ (∑ d ∈ m.divisors, d) + q * ∑ d ∈ (m * q ^ a).divisors, d →
      ∃ U ⊆ (q * (m * q ^ a)).properDivisors, ∑ d ∈ U, d = t := by
    intro t ht hle
    by_cases hlow : t + 19 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d
    · obtain ⟨U, hU, hs⟩ := hP t ht hlow
      exact ⟨U, hU.trans hsub, hs⟩
    · have hdm := Nat.div_add_mod (t - w) q
      have hmod := Nat.mod_lt (t - w) hq.pos
      obtain ⟨U, hU, hUs⟩ := hrun (w + (t - w) % q) (by omega) (by omega)
      have hs1lo : 19 ≤ (t - w) / q := by
        rw [Nat.le_div_iff_mul_le hq.pos]; omega
      have hs1hi : (t - w) / q + 19 + m * q ^ a ≤ ∑ d ∈ (m * q ^ a).divisors, d := by
        have e1 : q * ((t - w) / q + 19 + m * q ^ a) = q * ((t - w) / q) + 19 * q + q * (m * q ^ a) := by ring
        have k1 : q * ((t - w) / q + 19 + m * q ^ a) ≤ q * ∑ d ∈ (m * q ^ a).divisors, d := by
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

private def PF (b0 b1 b2 b3 b4 : ℕ) : ℕ := 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ b3 * 31 ^ b4

private def SF (b0 b1 b2 b3 b4 : ℕ) : ℕ :=
  sigmaPE 3 b0 * sigmaPE 7 b1 * sigmaPE 19 b2 * sigmaPE 29 b3 * sigmaPE 31 b4

private lemma sigPF (b0 b1 b2 b3 b4 : ℕ) : ∑ d ∈ (PF b0 b1 b2 b3 b4).divisors, d = SF b0 b1 b2 b3 b4 := by
  unfold PF SF
  rw [sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ b3) (q := 31) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b4,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1 * 19 ^ b2) (q := 29) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b3,
    sig_mul_pow (A := 3 ^ b0 * 7 ^ b1) (q := 19) (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) b2,
    sig_mul_pow (A := 3 ^ b0) (q := 7) (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) b1,
    sum_divisors_prime_pow_eq_sigmaPE (by norm_num)]

private lemma ndvdPF {b0 b1 b2 b3 b4 q : ℕ} (hq : q.Prime) (h : 31 < q) : ¬ q ∣ PF b0 b1 b2 b3 b4 := by
  unfold PF
  exact ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_mul2 hq (ndvd_pow hq (by norm_num) (by omega)) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))) (ndvd_pow hq (by norm_num) (by omega))

private lemma P0_le {b0 b1 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) :
    22598163 ≤ PF b0 b1 b2 b3 b4 := by
  unfold PF
  calc (22598163 : ℕ) = 3 ^ 3 * 7 ^ 2 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 := by norm_num
    _ ≤ 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ b3 * 31 ^ b4 := by gcongr; all_goals omega

private lemma P0_dvd {b0 b1 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) :
    22598163 ∣ PF b0 b1 b2 b3 b4 := by
  unfold PF
  rw [show (22598163 : ℕ) = 3 ^ 3 * 7 ^ 2 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 by norm_num]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (pow_dvd_pow 29 hb3)) (pow_dvd_pow 31 hb4)

private lemma run3 : ∀ s, 29 ≤ s → s ≤ 29 + 3 - 1 → ∃ U ⊆ (836969 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [31, 29, 1]) (by norm_num) (by decide +kernel)

private lemma bp3 {m a : ℕ} (hqm : ¬ 3 ∣ m) (hm0 : 836969 ∣ m) (ha : 1 ≤ a) (hA : 22598163 ≤ m * 3 ^ a)
    (hP : PP (m * 3 ^ a)) (hr : 1924 * (m * 3 ^ a) ≤ 1000 * ∑ d ∈ (m * 3 ^ a).divisors, d) :
    PP (m * 3 ^ (a + 1)) ∧ 1924 * (m * 3 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 3 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 3) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 3 k
  have k1 : (∑ d ∈ m.divisors, d) * (3 + 1) ≤ ∑ d ∈ (m * 3 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 3 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 3 * ∑ d ∈ (m * 3 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 3 ^ (k + 1 + 1) = 3 * (m * 3 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 29 ≤ s → s ≤ 29 + 3 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run3 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega

private lemma run7 : ∀ s, 27 ≤ s → s ≤ 27 + 7 - 1 → ∃ U ⊆ (461187 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [31, 29, 27, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp7 {m a : ℕ} (hqm : ¬ 7 ∣ m) (hm0 : 461187 ∣ m) (ha : 1 ≤ a) (hA : 22598163 ≤ m * 7 ^ a)
    (hP : PP (m * 7 ^ a)) (hr : 1924 * (m * 7 ^ a) ≤ 1000 * ∑ d ∈ (m * 7 ^ a).divisors, d) :
    PP (m * 7 ^ (a + 1)) ∧ 1924 * (m * 7 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 7 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 7) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 7 k
  have k1 : (∑ d ∈ m.divisors, d) * (7 + 1) ≤ ∑ d ∈ (m * 7 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 7 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 7 * ∑ d ∈ (m * 7 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 7 ^ (k + 1 + 1) = 7 * (m * 7 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 27 ≤ s → s ≤ 27 + 7 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run7 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega

private lemma run19 : ∀ s, 27 ≤ s → s ≤ 27 + 19 - 1 → ∃ U ⊆ (1189377 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [49, 31, 29, 27, 21, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp19 {m a : ℕ} (hqm : ¬ 19 ∣ m) (hm0 : 1189377 ∣ m) (ha : 1 ≤ a) (hA : 22598163 ≤ m * 19 ^ a)
    (hP : PP (m * 19 ^ a)) (hr : 1924 * (m * 19 ^ a) ≤ 1000 * ∑ d ∈ (m * 19 ^ a).divisors, d) :
    PP (m * 19 ^ (a + 1)) ∧ 1924 * (m * 19 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 19 ^ (a + 1)).divisors, d := by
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
  have hrun : ∀ s, 27 ≤ s → s ≤ 27 + 19 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run19 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega

private lemma run29 : ∀ s, 46 ≤ s → s ≤ 46 + 29 - 1 → ∃ U ⊆ (779247 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [49, 31, 27, 21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp29 {m a : ℕ} (hqm : ¬ 29 ∣ m) (hm0 : 779247 ∣ m) (ha : 1 ≤ a) (hA : 22598163 ≤ m * 29 ^ a)
    (hP : PP (m * 29 ^ a)) (hr : 1924 * (m * 29 ^ a) ≤ 1000 * ∑ d ∈ (m * 29 ^ a).divisors, d) :
    PP (m * 29 ^ (a + 1)) ∧ 1924 * (m * 29 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 29 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 29) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 29 k
  have k1 : (∑ d ∈ m.divisors, d) * (29 + 1) ≤ ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 29 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 29 * ∑ d ∈ (m * 29 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 29 ^ (k + 1 + 1) = 29 * (m * 29 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 46 ≤ s → s ≤ 46 + 29 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run29 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega

private lemma run31 : ∀ s, 19 ≤ s → s ≤ 19 + 31 - 1 → ∃ U ⊆ (728973 : ℕ).divisors, ∑ d ∈ U, d = s :=
  run_of (ds := [49, 29, 27, 21, 19, 9, 7, 3, 1]) (by norm_num) (by decide +kernel)

private lemma bp31 {m a : ℕ} (hqm : ¬ 31 ∣ m) (hm0 : 728973 ∣ m) (ha : 1 ≤ a) (hA : 22598163 ≤ m * 31 ^ a)
    (hP : PP (m * 31 ^ a)) (hr : 1924 * (m * 31 ^ a) ≤ 1000 * ∑ d ∈ (m * 31 ^ a).divisors, d) :
    PP (m * 31 ^ (a + 1)) ∧ 1924 * (m * 31 ^ (a + 1)) ≤ 1000 * ∑ d ∈ (m * 31 ^ (a + 1)).divisors, d := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  have hσA := sig_mul_pow (A := m) (q := 31) (by norm_num) hqm (k + 1)
  have hge := sigmaPE_pos 31 k
  have k1 : (∑ d ∈ m.divisors, d) * (31 + 1) ≤ ∑ d ∈ (m * 31 ^ (k + 1)).divisors, d := by
    rw [hσA, sigmaPE_succ_eq]; exact Nat.mul_le_mul_left _ (by omega)
  have hσN : ∑ d ∈ (m * 31 ^ (k + 1 + 1)).divisors, d =
      (∑ d ∈ m.divisors, d) + 31 * ∑ d ∈ (m * 31 ^ (k + 1)).divisors, d := by
    rw [sig_mul_pow (by norm_num) hqm (k + 1 + 1), sigmaPE_succ_eq, hσA]; ring
  have hN : m * 31 ^ (k + 1 + 1) = 31 * (m * 31 ^ (k + 1)) := by rw [pow_succ]; ring
  have hrun : ∀ s, 19 ≤ s → s ≤ 19 + 31 - 1 → ∃ U ⊆ m.divisors, ∑ d ∈ U, d = s := fun s h1 h2 => by
    obtain ⟨U, hU, hs⟩ := run31 s h1 h2
    exact ⟨U, hU.trans (Nat.divisors_subset_of_dvd hm.ne' hm0), hs⟩
  refine ⟨bump (by norm_num) hqm hm hP hrun (by omega) (by omega), ?_⟩
  rw [hσN, hN]; omega

private lemma ppS0 : PP (PF 3 2 1 1 1) ∧ 1924 * PF 3 2 1 1 1 ≤ 1000 * ∑ d ∈ (PF 3 2 1 1 1).divisors, d :=
  pp_of_baseOK (sigPF 3 2 1 1 1) (fs := [(3, 3), (7, 2), (19, 1), (29, 1), (31, 1)]) (by decide +kernel)

private lemma ppS1 {b0 : ℕ} (hb0 : 3 ≤ b0) :
    PP (PF b0 2 1 1 1) ∧ 1924 * PF b0 2 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 2 1 1 1).divisors, d := by
  induction b0, hb0 using Nat.le_induction with
  | base => exact ppS0
  | succ n hn ih =>
    have e1 : ∀ x, PF x 2 1 1 1 = (7 ^ 2 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1) * 3 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 836969 ∣ 7 ^ 2 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 := by norm_num
    have hA : 22598163 ≤ (7 ^ 2 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1) * 3 ^ n := by rw [← e1]; exact P0_le hn le_rfl le_rfl le_rfl le_rfl
    have hnd : ¬ 3 ∣ 7 ^ 2 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 :=
      ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
    exact bp3 hnd hd (by omega) hA ih.1 ih.2

private lemma ppS2 {b0 b1 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) :
    PP (PF b0 b1 1 1 1) ∧ 1924 * PF b0 b1 1 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 1 1 1).divisors, d := by
  induction b1, hb1 using Nat.le_induction with
  | base => exact ppS1 hb0
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 x 1 1 1 = (3 ^ b0 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1) * 7 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 461187 ∣ 3 ^ b0 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 := by
      rw [show (461187 : ℕ) = 3 ^ 3 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 by norm_num]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (dvd_refl _)) (dvd_refl _)) (dvd_refl _)
    have hA : 22598163 ≤ (3 ^ b0 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1) * 7 ^ n := by rw [← e1]; exact P0_le hb0 hn le_rfl le_rfl le_rfl
    have hnd : ¬ 7 ∣ 3 ^ b0 * 19 ^ 1 * 29 ^ 1 * 31 ^ 1 :=
      ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
    exact bp7 hnd hd (by omega) hA ih.1 ih.2

private lemma ppS3 {b0 b1 b2 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) :
    PP (PF b0 b1 b2 1 1) ∧ 1924 * PF b0 b1 b2 1 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 1 1).divisors, d := by
  induction b2, hb2 using Nat.le_induction with
  | base => exact ppS2 hb0 hb1
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 x 1 1 = (3 ^ b0 * 7 ^ b1 * 29 ^ 1 * 31 ^ 1) * 19 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 1189377 ∣ 3 ^ b0 * 7 ^ b1 * 29 ^ 1 * 31 ^ 1 := by
      rw [show (1189377 : ℕ) = 3 ^ 3 * 7 ^ 2 * 29 ^ 1 * 31 ^ 1 by norm_num]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (dvd_refl _)) (dvd_refl _)
    have hA : 22598163 ≤ (3 ^ b0 * 7 ^ b1 * 29 ^ 1 * 31 ^ 1) * 19 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hn le_rfl le_rfl
    have hnd : ¬ 19 ∣ 3 ^ b0 * 7 ^ b1 * 29 ^ 1 * 31 ^ 1 :=
      ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
    exact bp19 hnd hd (by omega) hA ih.1 ih.2

private lemma ppS4 {b0 b1 b2 b3 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) :
    PP (PF b0 b1 b2 b3 1) ∧ 1924 * PF b0 b1 b2 b3 1 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 b3 1).divisors, d := by
  induction b3, hb3 using Nat.le_induction with
  | base => exact ppS3 hb0 hb1 hb2
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 b2 x 1 = (3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 31 ^ 1) * 29 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 779247 ∣ 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 31 ^ 1 := by
      rw [show (779247 : ℕ) = 3 ^ 3 * 7 ^ 2 * 19 ^ 1 * 31 ^ 1 by norm_num]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (dvd_refl _)
    have hA : 22598163 ≤ (3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 31 ^ 1) * 29 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hb2 hn le_rfl
    have hnd : ¬ 29 ∣ 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 31 ^ 1 :=
      ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
    exact bp29 hnd hd (by omega) hA ih.1 ih.2

private lemma ppS5 {b0 b1 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) :
    PP (PF b0 b1 b2 b3 b4) ∧ 1924 * PF b0 b1 b2 b3 b4 ≤ 1000 * ∑ d ∈ (PF b0 b1 b2 b3 b4).divisors, d := by
  induction b4, hb4 using Nat.le_induction with
  | base => exact ppS4 hb0 hb1 hb2 hb3
  | succ n hn ih =>
    have e1 : ∀ x, PF b0 b1 b2 b3 x = (3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ b3) * 31 ^ x := fun x => by unfold PF; ring
    rw [e1] at ih ⊢
    have hd : 728973 ∣ 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ b3 := by
      rw [show (728973 : ℕ) = 3 ^ 3 * 7 ^ 2 * 19 ^ 1 * 29 ^ 1 by norm_num]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 3 hb0) (pow_dvd_pow 7 hb1)) (pow_dvd_pow 19 hb2)) (pow_dvd_pow 29 hb3)
    have hA : 22598163 ≤ (3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ b3) * 31 ^ n := by rw [← e1]; exact P0_le hb0 hb1 hb2 hb3 hn
    have hnd : ¬ 31 ∣ 3 ^ b0 * 7 ^ b1 * 19 ^ b2 * 29 ^ b3 :=
      ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_mul2 (by norm_num) (ndvd_pow (by norm_num) (by norm_num) (by norm_num)) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))) (ndvd_pow (by norm_num) (by norm_num) (by norm_num))
    exact bp31 hnd hd (by omega) hA ih.1 ih.2

private def RQ (q : ℕ) : ℕ := (q + 2) * (q + 4) * (q + 6) * (q + 8)

private lemma RQ_mono {a b : ℕ} (h : a ≤ b) : RQ a ≤ RQ b := by
  unfold RQ; gcongr

private def covB (b0 q : ℕ) : Bool :=
  (q == 59) || (q == 67) || (q == 71) || (q == 73) ||
  (decide (4 ≤ b0) && decide (83 ≤ q)) ||
  (b0 == 3 && decide (91 ≤ q))

private def caseOK (b0 b1 b2 b3 b4 q e : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) || covB b0 q ||
  decide (SF b0 b1 b2 b3 b4 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b0 b1 b2 b3 b4 * q ^ e) * tD (q + 2) 3) ||
  (decide (4 * q + 41 ≤ PF b0 b1 b2 b3 b4) && (
  (decide (14 ≤ Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 b4 * q ^ e))) &&
    holesOK (Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 b4 * q ^ e)))) ||
  gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 b4 * q ^ e)) (SF b0 b1 b2 b3 b4 * sigmaPE q e) (PF b0 b1 b2 b3 b4 * q ^ e)))

private def qsOK (b0 b1 b2 b3 b4 : ℕ) : Bool :=
  (List.range' 53 19 2).all (fun q => smallDiv q || (List.range' 1 4).all (fun e => caseOK b0 b1 b2 b3 b4 q e))

private def boxOK (b0 b1 b2 b3 b4 : ℕ) : Bool :=
  !decide (PF b0 b1 b2 b3 b4 * 597991845 < 10 ^ 21) || decide (2 * PF b0 b1 b2 b3 b4 ≤ SF b0 b1 b2 b3 b4) ||
    qsOK b0 b1 b2 b3 b4

private lemma box_of {b0 b1 b2 b3 b4 : ℕ} (hq : qsOK b0 b1 b2 b3 b4 = true) : boxOK b0 b1 b2 b3 b4 = true := by
  simp only [boxOK, hq, Bool.or_true]
private def X0 : PLift (boxOK 3 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X1 : PLift (boxOK 3 2 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X2 : PLift (boxOK 3 2 1 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X3 : PLift (boxOK 3 2 1 1 4 = true) := ⟨box_of (by decide +kernel)⟩
private def X4 : PLift (boxOK 3 2 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X5 : PLift (boxOK 3 2 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X6 : PLift (boxOK 3 2 1 2 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X7 : PLift (boxOK 3 2 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X8 : PLift (boxOK 3 2 1 3 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X9 : PLift (boxOK 3 2 1 4 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X10 : PLift (boxOK 3 2 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X11 : PLift (boxOK 3 2 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X12 : PLift (boxOK 3 2 2 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X13 : PLift (boxOK 3 2 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X14 : PLift (boxOK 3 2 2 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X15 : PLift (boxOK 3 2 2 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X16 : PLift (boxOK 3 2 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X17 : PLift (boxOK 3 2 3 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X18 : PLift (boxOK 3 2 3 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X19 : PLift (boxOK 3 2 4 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X20 : PLift (boxOK 3 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X21 : PLift (boxOK 3 3 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X22 : PLift (boxOK 3 3 1 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X23 : PLift (boxOK 3 3 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X24 : PLift (boxOK 3 3 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X25 : PLift (boxOK 3 3 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X26 : PLift (boxOK 3 3 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X27 : PLift (boxOK 3 3 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X28 : PLift (boxOK 3 3 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X29 : PLift (boxOK 3 3 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X30 : PLift (boxOK 3 3 3 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X31 : PLift (boxOK 3 3 4 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X32 : PLift (boxOK 3 4 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X33 : PLift (boxOK 3 4 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X34 : PLift (boxOK 3 4 1 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X35 : PLift (boxOK 3 4 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X36 : PLift (boxOK 3 4 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X37 : PLift (boxOK 3 4 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X38 : PLift (boxOK 3 4 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X39 : PLift (boxOK 3 4 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X40 : PLift (boxOK 3 4 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X41 : PLift (boxOK 3 4 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X42 : PLift (boxOK 3 5 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X43 : PLift (boxOK 3 5 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X44 : PLift (boxOK 3 5 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X45 : PLift (boxOK 3 5 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X46 : PLift (boxOK 3 6 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X47 : PLift (boxOK 3 6 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X48 : PLift (boxOK 3 6 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X49 : PLift (boxOK 3 7 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X50 : PLift (boxOK 4 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X51 : PLift (boxOK 4 2 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X52 : PLift (boxOK 4 2 1 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X53 : PLift (boxOK 4 2 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X54 : PLift (boxOK 4 2 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X55 : PLift (boxOK 4 2 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X56 : PLift (boxOK 4 2 1 4 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X57 : PLift (boxOK 4 2 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X58 : PLift (boxOK 4 2 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X59 : PLift (boxOK 4 2 2 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X60 : PLift (boxOK 4 2 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X61 : PLift (boxOK 4 2 2 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X62 : PLift (boxOK 4 2 2 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X63 : PLift (boxOK 4 2 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X64 : PLift (boxOK 4 2 3 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X65 : PLift (boxOK 4 2 3 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X66 : PLift (boxOK 4 2 4 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X67 : PLift (boxOK 4 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X68 : PLift (boxOK 4 3 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X69 : PLift (boxOK 4 3 1 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X70 : PLift (boxOK 4 3 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X71 : PLift (boxOK 4 3 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X72 : PLift (boxOK 4 3 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X73 : PLift (boxOK 4 3 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X74 : PLift (boxOK 4 3 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X75 : PLift (boxOK 4 3 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X76 : PLift (boxOK 4 3 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X77 : PLift (boxOK 4 4 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X78 : PLift (boxOK 4 4 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X79 : PLift (boxOK 4 4 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X80 : PLift (boxOK 4 4 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X81 : PLift (boxOK 4 4 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X82 : PLift (boxOK 4 5 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X83 : PLift (boxOK 4 5 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X84 : PLift (boxOK 4 5 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X85 : PLift (boxOK 4 5 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X86 : PLift (boxOK 4 6 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X87 : PLift (boxOK 4 7 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X88 : PLift (boxOK 5 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X89 : PLift (boxOK 5 2 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X90 : PLift (boxOK 5 2 1 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X91 : PLift (boxOK 5 2 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X92 : PLift (boxOK 5 2 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X93 : PLift (boxOK 5 2 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X94 : PLift (boxOK 5 2 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X95 : PLift (boxOK 5 2 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X96 : PLift (boxOK 5 2 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X97 : PLift (boxOK 5 2 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X98 : PLift (boxOK 5 2 4 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X99 : PLift (boxOK 5 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X100 : PLift (boxOK 5 3 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X101 : PLift (boxOK 5 3 1 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X102 : PLift (boxOK 5 3 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X103 : PLift (boxOK 5 3 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X104 : PLift (boxOK 5 3 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X105 : PLift (boxOK 5 3 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X106 : PLift (boxOK 5 3 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X107 : PLift (boxOK 5 3 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X108 : PLift (boxOK 5 3 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X109 : PLift (boxOK 5 4 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X110 : PLift (boxOK 5 4 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X111 : PLift (boxOK 5 4 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X112 : PLift (boxOK 5 4 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X113 : PLift (boxOK 5 5 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X114 : PLift (boxOK 5 5 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X115 : PLift (boxOK 5 6 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X116 : PLift (boxOK 6 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X117 : PLift (boxOK 6 2 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X118 : PLift (boxOK 6 2 1 1 3 = true) := ⟨box_of (by decide +kernel)⟩
private def X119 : PLift (boxOK 6 2 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X120 : PLift (boxOK 6 2 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X121 : PLift (boxOK 6 2 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X122 : PLift (boxOK 6 2 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X123 : PLift (boxOK 6 2 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X124 : PLift (boxOK 6 2 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X125 : PLift (boxOK 6 2 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X126 : PLift (boxOK 6 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X127 : PLift (boxOK 6 3 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X128 : PLift (boxOK 6 3 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X129 : PLift (boxOK 6 3 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X130 : PLift (boxOK 6 3 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X131 : PLift (boxOK 6 4 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X132 : PLift (boxOK 6 4 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X133 : PLift (boxOK 6 4 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X134 : PLift (boxOK 6 4 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X135 : PLift (boxOK 6 5 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X136 : PLift (boxOK 6 6 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X137 : PLift (boxOK 7 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X138 : PLift (boxOK 7 2 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X139 : PLift (boxOK 7 2 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X140 : PLift (boxOK 7 2 1 2 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X141 : PLift (boxOK 7 2 1 3 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X142 : PLift (boxOK 7 2 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X143 : PLift (boxOK 7 2 2 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X144 : PLift (boxOK 7 2 2 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X145 : PLift (boxOK 7 2 3 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X146 : PLift (boxOK 7 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X147 : PLift (boxOK 7 3 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X148 : PLift (boxOK 7 3 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X149 : PLift (boxOK 7 3 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X150 : PLift (boxOK 7 4 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X151 : PLift (boxOK 7 5 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X152 : PLift (boxOK 8 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X153 : PLift (boxOK 8 2 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X154 : PLift (boxOK 8 2 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X155 : PLift (boxOK 8 2 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X156 : PLift (boxOK 8 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X157 : PLift (boxOK 8 3 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X158 : PLift (boxOK 8 3 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X159 : PLift (boxOK 8 3 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X160 : PLift (boxOK 8 4 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X161 : PLift (boxOK 9 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X162 : PLift (boxOK 9 2 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X163 : PLift (boxOK 9 2 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X164 : PLift (boxOK 9 2 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X165 : PLift (boxOK 9 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X166 : PLift (boxOK 9 4 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X167 : PLift (boxOK 10 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X168 : PLift (boxOK 10 2 1 1 2 = true) := ⟨box_of (by decide +kernel)⟩
private def X169 : PLift (boxOK 10 2 1 2 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X170 : PLift (boxOK 10 2 2 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X171 : PLift (boxOK 10 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X172 : PLift (boxOK 11 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X173 : PLift (boxOK 11 3 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X174 : PLift (boxOK 12 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩
private def X175 : PLift (boxOK 13 2 1 1 1 = true) := ⟨box_of (by decide +kernel)⟩

private def boxL : List ℕ → Bool
  | [b0, b1, b2, b3, b4] => boxOK b0 b1 b2 b3 b4
  | _ => false

private def liveP : List ℕ → Bool
  | [b0, b1, b2, b3, b4] => decide (PF b0 b1 b2 b3 b4 * 597991845 < 10 ^ 21) && !decide (2 * PF b0 b1 b2 b3 b4 ≤ SF b0 b1 b2 b3 b4)
  | _ => false

private def liveL3 : List (List ℕ) :=
  [[3, 2, 1, 1, 1], [3, 2, 1, 1, 2], [3, 2, 1, 1, 3], [3, 2, 1, 1, 4], [3, 2, 1, 2, 1], [3, 2, 1, 2, 2], [3, 2, 1, 2, 3], [3, 2, 1, 3, 1], [3, 2, 1, 3, 2], [3, 2, 1, 4, 1], [3, 2, 2, 1, 1], [3, 2, 2, 1, 2], [3, 2, 2, 1, 3], [3, 2, 2, 2, 1], [3, 2, 2, 2, 2], [3, 2, 2, 3, 1], [3, 2, 3, 1, 1], [3, 2, 3, 1, 2], [3, 2, 3, 2, 1], [3, 2, 4, 1, 1], [3, 3, 1, 1, 1], [3, 3, 1, 1, 2], [3, 3, 1, 1, 3], [3, 3, 1, 2, 1], [3, 3, 1, 2, 2], [3, 3, 1, 3, 1], [3, 3, 2, 1, 1], [3, 3, 2, 1, 2], [3, 3, 2, 2, 1], [3, 3, 3, 1, 1], [3, 3, 3, 2, 1], [3, 3, 4, 1, 1], [3, 4, 1, 1, 1], [3, 4, 1, 1, 2], [3, 4, 1, 1, 3], [3, 4, 1, 2, 1], [3, 4, 1, 2, 2], [3, 4, 1, 3, 1], [3, 4, 2, 1, 1], [3, 4, 2, 1, 2], [3, 4, 2, 2, 1], [3, 4, 3, 1, 1], [3, 5, 1, 1, 1], [3, 5, 1, 1, 2], [3, 5, 1, 2, 1], [3, 5, 2, 1, 1], [3, 6, 1, 1, 1], [3, 6, 1, 2, 1], [3, 6, 2, 1, 1], [3, 7, 1, 1, 1]]
private lemma LC3 : ∀ l ∈ liveL3, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X0.down, List.forall_mem_cons.mpr ⟨X1.down, List.forall_mem_cons.mpr ⟨X2.down, List.forall_mem_cons.mpr ⟨X3.down, List.forall_mem_cons.mpr ⟨X4.down, List.forall_mem_cons.mpr ⟨X5.down, List.forall_mem_cons.mpr ⟨X6.down, List.forall_mem_cons.mpr ⟨X7.down, List.forall_mem_cons.mpr ⟨X8.down, List.forall_mem_cons.mpr ⟨X9.down, List.forall_mem_cons.mpr ⟨X10.down, List.forall_mem_cons.mpr ⟨X11.down, List.forall_mem_cons.mpr ⟨X12.down, List.forall_mem_cons.mpr ⟨X13.down, List.forall_mem_cons.mpr ⟨X14.down, List.forall_mem_cons.mpr ⟨X15.down, List.forall_mem_cons.mpr ⟨X16.down, List.forall_mem_cons.mpr ⟨X17.down, List.forall_mem_cons.mpr ⟨X18.down, List.forall_mem_cons.mpr ⟨X19.down, List.forall_mem_cons.mpr ⟨X20.down, List.forall_mem_cons.mpr ⟨X21.down, List.forall_mem_cons.mpr ⟨X22.down, List.forall_mem_cons.mpr ⟨X23.down, List.forall_mem_cons.mpr ⟨X24.down, List.forall_mem_cons.mpr ⟨X25.down, List.forall_mem_cons.mpr ⟨X26.down, List.forall_mem_cons.mpr ⟨X27.down, List.forall_mem_cons.mpr ⟨X28.down, List.forall_mem_cons.mpr ⟨X29.down, List.forall_mem_cons.mpr ⟨X30.down, List.forall_mem_cons.mpr ⟨X31.down, List.forall_mem_cons.mpr ⟨X32.down, List.forall_mem_cons.mpr ⟨X33.down, List.forall_mem_cons.mpr ⟨X34.down, List.forall_mem_cons.mpr ⟨X35.down, List.forall_mem_cons.mpr ⟨X36.down, List.forall_mem_cons.mpr ⟨X37.down, List.forall_mem_cons.mpr ⟨X38.down, List.forall_mem_cons.mpr ⟨X39.down, List.forall_mem_cons.mpr ⟨X40.down, List.forall_mem_cons.mpr ⟨X41.down, List.forall_mem_cons.mpr ⟨X42.down, List.forall_mem_cons.mpr ⟨X43.down, List.forall_mem_cons.mpr ⟨X44.down, List.forall_mem_cons.mpr ⟨X45.down, List.forall_mem_cons.mpr ⟨X46.down, List.forall_mem_cons.mpr ⟨X47.down, List.forall_mem_cons.mpr ⟨X48.down, List.forall_mem_cons.mpr ⟨X49.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB3 : List (List ℕ) :=
  (List.range' 2 6).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 4).map (fun b4 => [3, b1, b2, b3, b4]))))
private def cover3 : PLift ((allB3).filter liveP = liveL3) := ⟨by decide +kernel⟩
private lemma boxv3 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 3 b1 b2 b3 b4 < 2 * PF 3 b1 b2 b3 b4) (hs : PF 3 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 3 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 3 8 1 1 1 ≤ PF 3 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 8 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 2 5 1 1 ≤ PF 3 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 2 5 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 2 1 5 1 ≤ PF 3 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 2 1 5 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 4 := by
    by_contra hc
    have k1 : PF 3 2 1 1 5 ≤ PF 3 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 3 2 1 1 5 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [3, b1, b2, b3, b4] ∈ allB3 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [3, b1, b2, b3, b4] ∈ liveL3 := by
    rw [← cover3.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC3 [3, b1, b2, b3, b4] hlv

private def liveL4 : List (List ℕ) :=
  [[4, 2, 1, 1, 1], [4, 2, 1, 1, 2], [4, 2, 1, 1, 3], [4, 2, 1, 2, 1], [4, 2, 1, 2, 2], [4, 2, 1, 3, 1], [4, 2, 1, 4, 1], [4, 2, 2, 1, 1], [4, 2, 2, 1, 2], [4, 2, 2, 1, 3], [4, 2, 2, 2, 1], [4, 2, 2, 2, 2], [4, 2, 2, 3, 1], [4, 2, 3, 1, 1], [4, 2, 3, 1, 2], [4, 2, 3, 2, 1], [4, 2, 4, 1, 1], [4, 3, 1, 1, 1], [4, 3, 1, 1, 2], [4, 3, 1, 1, 3], [4, 3, 1, 2, 1], [4, 3, 1, 2, 2], [4, 3, 1, 3, 1], [4, 3, 2, 1, 1], [4, 3, 2, 1, 2], [4, 3, 2, 2, 1], [4, 3, 3, 1, 1], [4, 4, 1, 1, 1], [4, 4, 1, 1, 2], [4, 4, 1, 2, 1], [4, 4, 2, 1, 1], [4, 4, 3, 1, 1], [4, 5, 1, 1, 1], [4, 5, 1, 1, 2], [4, 5, 1, 2, 1], [4, 5, 2, 1, 1], [4, 6, 1, 1, 1], [4, 7, 1, 1, 1]]
private lemma LC4 : ∀ l ∈ liveL4, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X50.down, List.forall_mem_cons.mpr ⟨X51.down, List.forall_mem_cons.mpr ⟨X52.down, List.forall_mem_cons.mpr ⟨X53.down, List.forall_mem_cons.mpr ⟨X54.down, List.forall_mem_cons.mpr ⟨X55.down, List.forall_mem_cons.mpr ⟨X56.down, List.forall_mem_cons.mpr ⟨X57.down, List.forall_mem_cons.mpr ⟨X58.down, List.forall_mem_cons.mpr ⟨X59.down, List.forall_mem_cons.mpr ⟨X60.down, List.forall_mem_cons.mpr ⟨X61.down, List.forall_mem_cons.mpr ⟨X62.down, List.forall_mem_cons.mpr ⟨X63.down, List.forall_mem_cons.mpr ⟨X64.down, List.forall_mem_cons.mpr ⟨X65.down, List.forall_mem_cons.mpr ⟨X66.down, List.forall_mem_cons.mpr ⟨X67.down, List.forall_mem_cons.mpr ⟨X68.down, List.forall_mem_cons.mpr ⟨X69.down, List.forall_mem_cons.mpr ⟨X70.down, List.forall_mem_cons.mpr ⟨X71.down, List.forall_mem_cons.mpr ⟨X72.down, List.forall_mem_cons.mpr ⟨X73.down, List.forall_mem_cons.mpr ⟨X74.down, List.forall_mem_cons.mpr ⟨X75.down, List.forall_mem_cons.mpr ⟨X76.down, List.forall_mem_cons.mpr ⟨X77.down, List.forall_mem_cons.mpr ⟨X78.down, List.forall_mem_cons.mpr ⟨X79.down, List.forall_mem_cons.mpr ⟨X80.down, List.forall_mem_cons.mpr ⟨X81.down, List.forall_mem_cons.mpr ⟨X82.down, List.forall_mem_cons.mpr ⟨X83.down, List.forall_mem_cons.mpr ⟨X84.down, List.forall_mem_cons.mpr ⟨X85.down, List.forall_mem_cons.mpr ⟨X86.down, List.forall_mem_cons.mpr ⟨X87.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB4 : List (List ℕ) :=
  (List.range' 2 6).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 4).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [4, b1, b2, b3, b4]))))
private def cover4 : PLift ((allB4).filter liveP = liveL4) := ⟨by decide +kernel⟩
private lemma boxv4 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 4 b1 b2 b3 b4 < 2 * PF 4 b1 b2 b3 b4) (hs : PF 4 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 4 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 7 := by
    by_contra hc
    have k1 : PF 4 8 1 1 1 ≤ PF 4 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 8 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 2 5 1 1 ≤ PF 4 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 2 5 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 4 := by
    by_contra hc
    have k1 : PF 4 2 1 5 1 ≤ PF 4 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 2 1 5 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 4 2 1 1 4 ≤ PF 4 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 4 2 1 1 4 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [4, b1, b2, b3, b4] ∈ allB4 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [4, b1, b2, b3, b4] ∈ liveL4 := by
    rw [← cover4.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC4 [4, b1, b2, b3, b4] hlv

private def liveL5 : List (List ℕ) :=
  [[5, 2, 1, 1, 1], [5, 2, 1, 1, 2], [5, 2, 1, 1, 3], [5, 2, 1, 2, 1], [5, 2, 1, 2, 2], [5, 2, 1, 3, 1], [5, 2, 2, 1, 1], [5, 2, 2, 1, 2], [5, 2, 2, 2, 1], [5, 2, 3, 1, 1], [5, 2, 4, 1, 1], [5, 3, 1, 1, 1], [5, 3, 1, 1, 2], [5, 3, 1, 1, 3], [5, 3, 1, 2, 1], [5, 3, 1, 2, 2], [5, 3, 1, 3, 1], [5, 3, 2, 1, 1], [5, 3, 2, 1, 2], [5, 3, 2, 2, 1], [5, 3, 3, 1, 1], [5, 4, 1, 1, 1], [5, 4, 1, 1, 2], [5, 4, 1, 2, 1], [5, 4, 2, 1, 1], [5, 5, 1, 1, 1], [5, 5, 2, 1, 1], [5, 6, 1, 1, 1]]
private lemma LC5 : ∀ l ∈ liveL5, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X88.down, List.forall_mem_cons.mpr ⟨X89.down, List.forall_mem_cons.mpr ⟨X90.down, List.forall_mem_cons.mpr ⟨X91.down, List.forall_mem_cons.mpr ⟨X92.down, List.forall_mem_cons.mpr ⟨X93.down, List.forall_mem_cons.mpr ⟨X94.down, List.forall_mem_cons.mpr ⟨X95.down, List.forall_mem_cons.mpr ⟨X96.down, List.forall_mem_cons.mpr ⟨X97.down, List.forall_mem_cons.mpr ⟨X98.down, List.forall_mem_cons.mpr ⟨X99.down, List.forall_mem_cons.mpr ⟨X100.down, List.forall_mem_cons.mpr ⟨X101.down, List.forall_mem_cons.mpr ⟨X102.down, List.forall_mem_cons.mpr ⟨X103.down, List.forall_mem_cons.mpr ⟨X104.down, List.forall_mem_cons.mpr ⟨X105.down, List.forall_mem_cons.mpr ⟨X106.down, List.forall_mem_cons.mpr ⟨X107.down, List.forall_mem_cons.mpr ⟨X108.down, List.forall_mem_cons.mpr ⟨X109.down, List.forall_mem_cons.mpr ⟨X110.down, List.forall_mem_cons.mpr ⟨X111.down, List.forall_mem_cons.mpr ⟨X112.down, List.forall_mem_cons.mpr ⟨X113.down, List.forall_mem_cons.mpr ⟨X114.down, List.forall_mem_cons.mpr ⟨X115.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB5 : List (List ℕ) :=
  (List.range' 2 5).flatMap (fun b1 => (List.range' 1 4).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [5, b1, b2, b3, b4]))))
private def cover5 : PLift ((allB5).filter liveP = liveL5) := ⟨by decide +kernel⟩
private lemma boxv5 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 5 b1 b2 b3 b4 < 2 * PF 5 b1 b2 b3 b4) (hs : PF 5 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 5 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 5 7 1 1 1 ≤ PF 5 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 7 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 4 := by
    by_contra hc
    have k1 : PF 5 2 5 1 1 ≤ PF 5 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 2 5 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 5 2 1 4 1 ≤ PF 5 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 2 1 4 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 5 2 1 1 4 ≤ PF 5 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 5 2 1 1 4 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [5, b1, b2, b3, b4] ∈ allB5 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [5, b1, b2, b3, b4] ∈ liveL5 := by
    rw [← cover5.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC5 [5, b1, b2, b3, b4] hlv

private def liveL6 : List (List ℕ) :=
  [[6, 2, 1, 1, 1], [6, 2, 1, 1, 2], [6, 2, 1, 1, 3], [6, 2, 1, 2, 1], [6, 2, 1, 2, 2], [6, 2, 1, 3, 1], [6, 2, 2, 1, 1], [6, 2, 2, 1, 2], [6, 2, 2, 2, 1], [6, 2, 3, 1, 1], [6, 3, 1, 1, 1], [6, 3, 1, 1, 2], [6, 3, 1, 2, 1], [6, 3, 2, 1, 1], [6, 3, 3, 1, 1], [6, 4, 1, 1, 1], [6, 4, 1, 1, 2], [6, 4, 1, 2, 1], [6, 4, 2, 1, 1], [6, 5, 1, 1, 1], [6, 6, 1, 1, 1]]
private lemma LC6 : ∀ l ∈ liveL6, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X116.down, List.forall_mem_cons.mpr ⟨X117.down, List.forall_mem_cons.mpr ⟨X118.down, List.forall_mem_cons.mpr ⟨X119.down, List.forall_mem_cons.mpr ⟨X120.down, List.forall_mem_cons.mpr ⟨X121.down, List.forall_mem_cons.mpr ⟨X122.down, List.forall_mem_cons.mpr ⟨X123.down, List.forall_mem_cons.mpr ⟨X124.down, List.forall_mem_cons.mpr ⟨X125.down, List.forall_mem_cons.mpr ⟨X126.down, List.forall_mem_cons.mpr ⟨X127.down, List.forall_mem_cons.mpr ⟨X128.down, List.forall_mem_cons.mpr ⟨X129.down, List.forall_mem_cons.mpr ⟨X130.down, List.forall_mem_cons.mpr ⟨X131.down, List.forall_mem_cons.mpr ⟨X132.down, List.forall_mem_cons.mpr ⟨X133.down, List.forall_mem_cons.mpr ⟨X134.down, List.forall_mem_cons.mpr ⟨X135.down, List.forall_mem_cons.mpr ⟨X136.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB6 : List (List ℕ) :=
  (List.range' 2 5).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 3).map (fun b4 => [6, b1, b2, b3, b4]))))
private def cover6 : PLift ((allB6).filter liveP = liveL6) := ⟨by decide +kernel⟩
private lemma boxv6 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 6 b1 b2 b3 b4 < 2 * PF 6 b1 b2 b3 b4) (hs : PF 6 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 6 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 6 := by
    by_contra hc
    have k1 : PF 6 7 1 1 1 ≤ PF 6 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 7 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 2 4 1 1 ≤ PF 6 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 2 4 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 2 1 4 1 ≤ PF 6 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 2 1 4 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 3 := by
    by_contra hc
    have k1 : PF 6 2 1 1 4 ≤ PF 6 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 6 2 1 1 4 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [6, b1, b2, b3, b4] ∈ allB6 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [6, b1, b2, b3, b4] ∈ liveL6 := by
    rw [← cover6.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC6 [6, b1, b2, b3, b4] hlv

private def liveL7 : List (List ℕ) :=
  [[7, 2, 1, 1, 1], [7, 2, 1, 1, 2], [7, 2, 1, 2, 1], [7, 2, 1, 2, 2], [7, 2, 1, 3, 1], [7, 2, 2, 1, 1], [7, 2, 2, 1, 2], [7, 2, 2, 2, 1], [7, 2, 3, 1, 1], [7, 3, 1, 1, 1], [7, 3, 1, 1, 2], [7, 3, 1, 2, 1], [7, 3, 2, 1, 1], [7, 4, 1, 1, 1], [7, 5, 1, 1, 1]]
private lemma LC7 : ∀ l ∈ liveL7, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X137.down, List.forall_mem_cons.mpr ⟨X138.down, List.forall_mem_cons.mpr ⟨X139.down, List.forall_mem_cons.mpr ⟨X140.down, List.forall_mem_cons.mpr ⟨X141.down, List.forall_mem_cons.mpr ⟨X142.down, List.forall_mem_cons.mpr ⟨X143.down, List.forall_mem_cons.mpr ⟨X144.down, List.forall_mem_cons.mpr ⟨X145.down, List.forall_mem_cons.mpr ⟨X146.down, List.forall_mem_cons.mpr ⟨X147.down, List.forall_mem_cons.mpr ⟨X148.down, List.forall_mem_cons.mpr ⟨X149.down, List.forall_mem_cons.mpr ⟨X150.down, List.forall_mem_cons.mpr ⟨X151.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB7 : List (List ℕ) :=
  (List.range' 2 4).flatMap (fun b1 => (List.range' 1 3).flatMap (fun b2 => (List.range' 1 3).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [7, b1, b2, b3, b4]))))
private def cover7 : PLift ((allB7).filter liveP = liveL7) := ⟨by decide +kernel⟩
private lemma boxv7 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 7 b1 b2 b3 b4 < 2 * PF 7 b1 b2 b3 b4) (hs : PF 7 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 7 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 5 := by
    by_contra hc
    have k1 : PF 7 6 1 1 1 ≤ PF 7 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 6 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 3 := by
    by_contra hc
    have k1 : PF 7 2 4 1 1 ≤ PF 7 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 2 4 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 3 := by
    by_contra hc
    have k1 : PF 7 2 1 4 1 ≤ PF 7 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 2 1 4 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 7 2 1 1 3 ≤ PF 7 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 7 2 1 1 3 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [7, b1, b2, b3, b4] ∈ allB7 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [7, b1, b2, b3, b4] ∈ liveL7 := by
    rw [← cover7.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC7 [7, b1, b2, b3, b4] hlv

private def liveL8 : List (List ℕ) :=
  [[8, 2, 1, 1, 1], [8, 2, 1, 1, 2], [8, 2, 1, 2, 1], [8, 2, 2, 1, 1], [8, 3, 1, 1, 1], [8, 3, 1, 1, 2], [8, 3, 1, 2, 1], [8, 3, 2, 1, 1], [8, 4, 1, 1, 1]]
private lemma LC8 : ∀ l ∈ liveL8, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X152.down, List.forall_mem_cons.mpr ⟨X153.down, List.forall_mem_cons.mpr ⟨X154.down, List.forall_mem_cons.mpr ⟨X155.down, List.forall_mem_cons.mpr ⟨X156.down, List.forall_mem_cons.mpr ⟨X157.down, List.forall_mem_cons.mpr ⟨X158.down, List.forall_mem_cons.mpr ⟨X159.down, List.forall_mem_cons.mpr ⟨X160.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩
private def allB8 : List (List ℕ) :=
  (List.range' 2 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [8, b1, b2, b3, b4]))))
private def cover8 : PLift ((allB8).filter liveP = liveL8) := ⟨by decide +kernel⟩
private lemma boxv8 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 8 b1 b2 b3 b4 < 2 * PF 8 b1 b2 b3 b4) (hs : PF 8 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 8 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 8 5 1 1 1 ≤ PF 8 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 5 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 2 3 1 1 ≤ PF 8 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 2 3 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 2 1 3 1 ≤ PF 8 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 2 1 3 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 8 2 1 1 3 ≤ PF 8 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 8 2 1 1 3 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [8, b1, b2, b3, b4] ∈ allB8 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [8, b1, b2, b3, b4] ∈ liveL8 := by
    rw [← cover8.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC8 [8, b1, b2, b3, b4] hlv

private def liveL9 : List (List ℕ) :=
  [[9, 2, 1, 1, 1], [9, 2, 1, 1, 2], [9, 2, 1, 2, 1], [9, 2, 2, 1, 1], [9, 3, 1, 1, 1], [9, 4, 1, 1, 1]]
private lemma LC9 : ∀ l ∈ liveL9, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X161.down, List.forall_mem_cons.mpr ⟨X162.down, List.forall_mem_cons.mpr ⟨X163.down, List.forall_mem_cons.mpr ⟨X164.down, List.forall_mem_cons.mpr ⟨X165.down, List.forall_mem_cons.mpr ⟨X166.down, fun _ h => nomatch h⟩⟩⟩⟩⟩⟩
private def allB9 : List (List ℕ) :=
  (List.range' 2 3).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [9, b1, b2, b3, b4]))))
private def cover9 : PLift ((allB9).filter liveP = liveL9) := ⟨by decide +kernel⟩
private lemma boxv9 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 9 b1 b2 b3 b4 < 2 * PF 9 b1 b2 b3 b4) (hs : PF 9 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 9 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 4 := by
    by_contra hc
    have k1 : PF 9 5 1 1 1 ≤ PF 9 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 5 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 9 2 3 1 1 ≤ PF 9 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 2 3 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 9 2 1 3 1 ≤ PF 9 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 2 1 3 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 9 2 1 1 3 ≤ PF 9 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 9 2 1 1 3 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [9, b1, b2, b3, b4] ∈ allB9 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [9, b1, b2, b3, b4] ∈ liveL9 := by
    rw [← cover9.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC9 [9, b1, b2, b3, b4] hlv

private def liveL10 : List (List ℕ) :=
  [[10, 2, 1, 1, 1], [10, 2, 1, 1, 2], [10, 2, 1, 2, 1], [10, 2, 2, 1, 1], [10, 3, 1, 1, 1]]
private lemma LC10 : ∀ l ∈ liveL10, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X167.down, List.forall_mem_cons.mpr ⟨X168.down, List.forall_mem_cons.mpr ⟨X169.down, List.forall_mem_cons.mpr ⟨X170.down, List.forall_mem_cons.mpr ⟨X171.down, fun _ h => nomatch h⟩⟩⟩⟩⟩
private def allB10 : List (List ℕ) :=
  (List.range' 2 2).flatMap (fun b1 => (List.range' 1 2).flatMap (fun b2 => (List.range' 1 2).flatMap (fun b3 => (List.range' 1 2).map (fun b4 => [10, b1, b2, b3, b4]))))
private def cover10 : PLift ((allB10).filter liveP = liveL10) := ⟨by decide +kernel⟩
private lemma boxv10 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 10 b1 b2 b3 b4 < 2 * PF 10 b1 b2 b3 b4) (hs : PF 10 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 10 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 10 4 1 1 1 ≤ PF 10 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 4 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 2 3 1 1 ≤ PF 10 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 2 3 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 2 1 3 1 ≤ PF 10 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 2 1 3 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 2 := by
    by_contra hc
    have k1 : PF 10 2 1 1 3 ≤ PF 10 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 10 2 1 1 3 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [10, b1, b2, b3, b4] ∈ allB10 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [10, b1, b2, b3, b4] ∈ liveL10 := by
    rw [← cover10.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC10 [10, b1, b2, b3, b4] hlv

private def liveL11 : List (List ℕ) :=
  [[11, 2, 1, 1, 1], [11, 3, 1, 1, 1]]
private lemma LC11 : ∀ l ∈ liveL11, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X172.down, List.forall_mem_cons.mpr ⟨X173.down, fun _ h => nomatch h⟩⟩
private def allB11 : List (List ℕ) :=
  (List.range' 2 2).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [11, b1, b2, b3, b4]))))
private def cover11 : PLift ((allB11).filter liveP = liveL11) := ⟨by decide +kernel⟩
private lemma boxv11 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 11 b1 b2 b3 b4 < 2 * PF 11 b1 b2 b3 b4) (hs : PF 11 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 11 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 3 := by
    by_contra hc
    have k1 : PF 11 4 1 1 1 ≤ PF 11 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 4 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 11 2 2 1 1 ≤ PF 11 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 2 2 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 11 2 1 2 1 ≤ PF 11 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 2 1 2 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 11 2 1 1 2 ≤ PF 11 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 11 2 1 1 2 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [11, b1, b2, b3, b4] ∈ allB11 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [11, b1, b2, b3, b4] ∈ liveL11 := by
    rw [← cover11.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC11 [11, b1, b2, b3, b4] hlv

private def liveL12 : List (List ℕ) :=
  [[12, 2, 1, 1, 1]]
private lemma LC12 : ∀ l ∈ liveL12, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X174.down, fun _ h => nomatch h⟩
private def allB12 : List (List ℕ) :=
  (List.range' 2 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [12, b1, b2, b3, b4]))))
private def cover12 : PLift ((allB12).filter liveP = liveL12) := ⟨by decide +kernel⟩
private lemma boxv12 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 12 b1 b2 b3 b4 < 2 * PF 12 b1 b2 b3 b4) (hs : PF 12 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 12 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 12 3 1 1 1 ≤ PF 12 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 3 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 2 2 1 1 ≤ PF 12 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 2 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 2 1 2 1 ≤ PF 12 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 1 2 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 12 2 1 1 2 ≤ PF 12 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 12 2 1 1 2 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [12, b1, b2, b3, b4] ∈ allB12 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [12, b1, b2, b3, b4] ∈ liveL12 := by
    rw [← cover12.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC12 [12, b1, b2, b3, b4] hlv

private def liveL13 : List (List ℕ) :=
  [[13, 2, 1, 1, 1]]
private lemma LC13 : ∀ l ∈ liveL13, boxL l = true :=
  List.forall_mem_cons.mpr ⟨X175.down, fun _ h => nomatch h⟩
private def allB13 : List (List ℕ) :=
  (List.range' 2 1).flatMap (fun b1 => (List.range' 1 1).flatMap (fun b2 => (List.range' 1 1).flatMap (fun b3 => (List.range' 1 1).map (fun b4 => [13, b1, b2, b3, b4]))))
private def cover13 : PLift ((allB13).filter liveP = liveL13) := ⟨by decide +kernel⟩
private lemma boxv13 {b1 b2 b3 b4 : ℕ} (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4) (hna : SF 13 b1 b2 b3 b4 < 2 * PF 13 b1 b2 b3 b4) (hs : PF 13 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK 13 b1 b2 b3 b4 = true := by
  have u1 : b1 ≤ 2 := by
    by_contra hc
    have k1 : PF 13 3 1 1 1 ≤ PF 13 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 3 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u2 : b2 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 2 1 1 ≤ PF 13 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 2 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u3 : b3 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 2 1 ≤ PF 13 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 1 2 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have u4 : b4 ≤ 1 := by
    by_contra hc
    have k1 : PF 13 2 1 1 2 ≤ PF 13 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 13 2 1 1 2 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  have hm : [13, b1, b2, b3, b4] ∈ allB13 := List.mem_flatMap.mpr ⟨b1, List.mem_range'_1.mpr ⟨hb1, by omega⟩, List.mem_flatMap.mpr ⟨b2, List.mem_range'_1.mpr ⟨hb2, by omega⟩, List.mem_flatMap.mpr ⟨b3, List.mem_range'_1.mpr ⟨hb3, by omega⟩, List.mem_map.mpr ⟨b4, List.mem_range'_1.mpr ⟨hb4, by omega⟩, rfl⟩⟩⟩⟩
  have hlv : [13, b1, b2, b3, b4] ∈ liveL13 := by
    rw [← cover13.down]
    refine List.mem_filter.mpr ⟨hm, ?_⟩
    simp only [liveP, decide_eq_true hs, decide_eq_false (Nat.not_le.mpr hna), Bool.not_false, Bool.and_self]
  exact LC13 [13, b1, b2, b3, b4] hlv

private lemma box_all {b0 b1 b2 b3 b4 : ℕ} (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hs : PF b0 b1 b2 b3 b4 * 597991845 < 10 ^ 21) : boxOK b0 b1 b2 b3 b4 = true := by
  have u0 : b0 ≤ 13 := by
    by_contra hc
    have k1 : PF 14 2 1 1 1 ≤ PF b0 b1 b2 b3 b4 := by unfold PF; gcongr; all_goals omega
    have k2 : 10 ^ 21 ≤ PF 14 2 1 1 1 * 597991845 := by norm_num [PF]
    have k3 := Nat.mul_le_mul_right 597991845 k1
    omega
  rcases Nat.lt_or_ge (SF b0 b1 b2 b3 b4) (2 * PF b0 b1 b2 b3 b4) with hna | hab
  · interval_cases b0
    · exact boxv3 hb1 hb2 hb3 hb4 hna hs
    · exact boxv4 hb1 hb2 hb3 hb4 hna hs
    · exact boxv5 hb1 hb2 hb3 hb4 hna hs
    · exact boxv6 hb1 hb2 hb3 hb4 hna hs
    · exact boxv7 hb1 hb2 hb3 hb4 hna hs
    · exact boxv8 hb1 hb2 hb3 hb4 hna hs
    · exact boxv9 hb1 hb2 hb3 hb4 hna hs
    · exact boxv10 hb1 hb2 hb3 hb4 hna hs
    · exact boxv11 hb1 hb2 hb3 hb4 hna hs
    · exact boxv12 hb1 hb2 hb3 hb4 hna hs
    · exact boxv13 hb1 hb2 hb3 hb4 hna hs
  · simp only [boxOK, decide_eq_true hab, Bool.or_true, Bool.true_or]

private lemma qs_dec {b0 b1 b2 b3 b4 q e : ℕ} (hb0 : 3 ≤ b0) (h : qsOK b0 b1 b2 b3 b4 = true)
    (hq : q.Prime) (hlo : 53 ≤ q) (hodd : q % 2 = 1) (hc : covB b0 q = false)
    (he : 0 < e) (hs : PF b0 b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21) (hP : 22598163 ≤ PF b0 b1 b2 b3 b4) :
    caseOK b0 b1 b2 b3 b4 q e = true := by
  have hqhi : q ≤ 89 := by
    by_contra hc'
    have hcovt : covB b0 q = true := by
      simp only [covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rcases Nat.eq_or_lt_of_le hb0 with rfl | hgt
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
    rw [hcovt] at hc; cases hc
  have heq : e ≤ 4 := by
    by_contra hc'
    have k1 : 53 ^ 5 ≤ q ^ e := (Nat.pow_le_pow_left hlo _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have k2 : 22598163 * 53 ^ 5 * RQ 53 ≤ PF b0 b1 b2 b3 b4 * q ^ e * RQ q :=
      Nat.mul_le_mul (Nat.mul_le_mul hP k1) (RQ_mono hlo)
    have k4 : 10 ^ 21 ≤ 22598163 * 53 ^ 5 * RQ 53 := by norm_num [RQ]
    omega
  have hmem : q ∈ List.range' 53 19 2 := List.mem_range'.mpr ⟨(q - 53) / 2, by omega, by omega⟩
  have h1 := List.all_eq_true.mp h q hmem
  have h2 : smallDiv q = false := smallDiv_false hq
  simp only [h2, Bool.false_or] at h1
  exact List.all_eq_true.mp h1 e (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

private lemma case_dec {b0 b1 b2 b3 b4 q e : ℕ} (h : caseOK b0 b1 b2 b3 b4 q e = true) (hs : PF b0 b1 b2 b3 b4 * q ^ e * RQ q < 10 ^ 21)
    (hc : covB b0 q = false) :
    SF b0 b1 b2 b3 b4 * sigmaPE q e * tN (q + 2) 3 ≤ 2 * (PF b0 b1 b2 b3 b4 * q ^ e) * tD (q + 2) 3 ∨ (4 * q + 41 ≤ PF b0 b1 b2 b3 b4 ∧ (
    (14 ≤ Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 b4 * q ^ e)) ∧
      holesOK (Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q e) (2 * (PF b0 b1 b2 b3 b4 * q ^ e))) = true) ∨
    gBB 3 (q + 2) ((10 ^ 21 - 1) / (PF b0 b1 b2 b3 b4 * q ^ e)) (SF b0 b1 b2 b3 b4 * sigmaPE q e) (PF b0 b1 b2 b3 b4 * q ^ e) = true)) := by
  unfold caseOK at h
  rw [hc, decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h

private lemma box_dec {b0 b1 b2 b3 b4 : ℕ} (h : boxOK b0 b1 b2 b3 b4 = true) (hs : PF b0 b1 b2 b3 b4 * 597991845 < 10 ^ 21) :
    2 * PF b0 b1 b2 b3 b4 ≤ SF b0 b1 b2 b3 b4 ∨ qsOK b0 b1 b2 b3 b4 = true := by
  unfold boxOK at h
  rw [decide_eq_true hs] at h
  simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] using h

private lemma mainC {b0 b1 b2 b3 b4 q1 q2 q3 q4 q5 f1 f2 f3 f4 f5 : ℕ}
    (hb0 : 3 ≤ b0) (hb1 : 2 ≤ b1) (hb2 : 1 ≤ b2) (hb3 : 1 ≤ b3) (hb4 : 1 ≤ b4)
    (hp1 : q1.Prime) (hp2 : q2.Prime) (hp3 : q3.Prime) (hp4 : q4.Prime) (hp5 : q5.Prime)
    (l1 : 53 ≤ q1) (hc2 : q1 + 2 ≤ q2) (hc3 : q2 + 2 ≤ q3) (hc4 : q3 + 2 ≤ q4) (hc5 : q4 + 2 ≤ q5)
    (hf1 : 0 < f1) (hf2 : 0 < f2) (hf3 : 0 < f3) (hf4 : 0 < f4) (hf5 : 0 < f5)
    (hodd : q1 % 2 = 1) (hcov : covB b0 q1 = false)
    (hlt : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 < 10 ^ 21)
    (hw : (PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).Weird)
    (hdef : ∀ d ∈ (PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5).properDivisors, d.Deficient) : False := by
  have k1 := Nat.le_self_pow hf1.ne' q1
  have z1 := hp1.pos
  have k2 := Nat.le_self_pow hf2.ne' q2
  have z2 := hp2.pos
  have l2 : 55 ≤ q2 := by omega
  have k3 := Nat.le_self_pow hf3.ne' q3
  have z3 := hp3.pos
  have l3 : 57 ≤ q3 := by omega
  have k4 := Nat.le_self_pow hf4.ne' q4
  have z4 := hp4.pos
  have l4 : 59 ≤ q4 := by omega
  have k5 := Nat.le_self_pow hf5.ne' q5
  have z5 := hp5.pos
  have l5 : 61 ≤ q5 := by omega
  have hP := P0_le hb0 hb1 hb2 hb3 hb4
  have hPd := P0_dvd hb0 hb1 hb2 hb3 hb4
  have hPpos : 0 < PF b0 b1 b2 b3 b4 := by omega
  have s0 : PF b0 b1 b2 b3 b4 * 597991845 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * 597991845 = PF b0 b1 b2 b3 b4 * (53 * 55 * 57 * 59 * 61) := by norm_num
      _ ≤ PF b0 b1 b2 b3 b4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show 53 ≤ q1 ^ f1 by omega)) (show 55 ≤ q2 ^ f2 by omega)) (show 57 ≤ q3 ^ f3 by omega)) (show 59 ≤ q4 ^ f4 by omega)) (show 61 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have s1 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * RQ q1 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ f1 * RQ q1 = PF b0 b1 b2 b3 b4 * q1 ^ f1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) := by rfl
      _ ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q1 + 2 ≤ q2 ^ f2 by omega)) (show q1 + 4 ≤ q3 ^ f3 by omega)) (show q1 + 6 ≤ q4 ^ f4 by omega)) (show q1 + 8 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz1 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ 4 = PF b0 b1 b2 b3 b4 * q1 ^ f1 * (q2 * q2 * q2 * q2) := by ring
      _ ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ((show q2 ≤ q2 ^ f2 by omega)) (show q2 ≤ q3 ^ f3 by omega)) (show q2 ≤ q4 ^ f4 by omega)) (show q2 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz2 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ 3 = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 * q3 * q3) := by ring
      _ ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ((show q3 ≤ q3 ^ f3 by omega)) (show q3 ≤ q4 ^ f4 by omega)) (show q3 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have sz3 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 < 10 ^ 21 := by
    calc PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ 2 = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 * q4) := by ring
      _ ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ((show q4 ≤ q4 ^ f4 by omega)) (show q4 ≤ q5 ^ f5 by omega))
      _ = PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by ring
      _ < 10 ^ 21 := hlt
  have M1 : 22598163 * 53 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 := Nat.mul_le_mul hP (show 53 ≤ q1 ^ f1 by omega)
  have M2 : 22598163 * 53 * 55 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul M1 (show 55 ≤ q2 ^ f2 by omega)
  have M3 : 22598163 * 53 * 55 * 57 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul M2 (show 57 ≤ q3 ^ f3 by omega)
  have M4 : 22598163 * 53 * 55 * 57 * 59 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul M3 (show 59 ≤ q4 ^ f4 by omega)
  have nd1 : ¬ q1 ∣ PF b0 b1 b2 b3 b4 := ndvdPF hp1 (by omega)
  have nd2 : ¬ q2 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 := ndvd_mul2 hp2 (ndvdPF hp2 (by omega)) (ndvd_pow hp2 hp1 (by omega))
  have nd3 : ¬ q3 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 := ndvd_mul2 hp3 (ndvd_mul2 hp3 (ndvdPF hp3 (by omega)) (ndvd_pow hp3 hp1 (by omega))) (ndvd_pow hp3 hp2 (by omega))
  have nd4 : ¬ q4 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvd_mul2 hp4 (ndvdPF hp4 (by omega)) (ndvd_pow hp4 hp1 (by omega))) (ndvd_pow hp4 hp2 (by omega))) (ndvd_pow hp4 hp3 (by omega))
  have nd5 : ¬ q5 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvd_mul2 hp5 (ndvdPF hp5 (by omega)) (ndvd_pow hp5 hp1 (by omega))) (ndvd_pow hp5 hp2 (by omega))) (ndvd_pow hp5 hp3 (by omega))) (ndvd_pow hp5 hp4 (by omega))
  have hApos : 0 < PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hPpos (pow_pos z1 _)) (pow_pos z2 _)) (pow_pos z3 _)) (pow_pos z4 _)
  have hlt2 : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * 2 ≤ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul_left _ (by omega)
  have hPA : PF b0 b1 b2 b3 b4 ∣ PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _) _) _
  rcases box_dec (box_all hb0 hb1 hb2 hb3 hb4 s0) s0 with hab0 | hqs
  · have := Nat.le_of_dvd hApos hPA
    exact nd_contra hdef (d := PF b0 b1 b2 b3 b4) (Dvd.dvd.mul_right hPA _) (by omega) (by rw [sigPF]; exact hab0)
  obtain ⟨PB, RB⟩ := ppS5 hb0 hb1 hb2 hb3 hb4
  have hcase := case_dec (qs_dec hb0 hqs hp1 l1 hodd hcov hf1 s1 hP) s1 hcov
  have hσ1 : ∑ d ∈ (PF b0 b1 b2 b3 b4 * q1 ^ f1).divisors, d = SF b0 b1 b2 b3 b4 * sigmaPE q1 f1 := by rw [sig_mul_pow hp1 nd1 f1, sigPF]
  rcases hcase with hcut | ⟨hk1, hcase⟩
  · have ht : tailA 3 (q1 + 2) (PF b0 b1 b2 b3 b4 * q1 ^ f1) (PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailA]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5⟩
    rw [← hσ1] at hcut
    exact (ab_cutA ht (Nat.mul_pos hPpos (pow_pos z1 _)) (by omega) hcut hw.1).elim
  rcases hcase with ⟨hgm, hho⟩ | hbb
  · have g1 : Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 b4 * q1 ^ f1)) ∣ ∑ d ∈ (PF b0 b1 b2 b3 b4 * q1 ^ f1).divisors, d := by
      rw [hσ1]; exact Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd (SF b0 b1 b2 b3 b4 * sigmaPE q1 f1) (2 * (PF b0 b1 b2 b3 b4 * q1 ^ f1)) ∣ 2 * (PF b0 b1 b2 b3 b4 * q1 ^ f1) := Nat.gcd_dvd_right _ _
    have G1 := grow (by omega) hPd PB RB hp1 nd1 (by omega) hk1 f1
    have c1 := carry (e := f2) hp2 nd2 g1 g2
    have G2 := grow (by omega) (Dvd.dvd.mul_right hPd _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 956) sz1 M1 (by norm_num) (by norm_num)) f2
    have c2 := carry (e := f3) hp3 nd3 c1.1 c1.2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2477) sz2 M2 (by norm_num) (by norm_num)) f3
    have c3 := carry (e := f4) hp4 nd4 c2.1 c2.2
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 16320) sz3 M3 (by norm_num) (by norm_num)) f4
    exact hw.2 (finish (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) _) _) G4.1 G4.2 hp5 nd5 (by omega) hf5 c3.1 c3.2 hgm hho hw.1 hdef)
  · have G1 := grow (by omega) hPd PB RB hp1 nd1 (by omega) hk1 f1
    have G2 := grow (by omega) (Dvd.dvd.mul_right hPd _) G1.1 G1.2 hp2 nd2 (by omega)
      (size_ok (QB := 956) sz1 M1 (by norm_num) (by norm_num)) f2
    have G3 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) G2.1 G2.2 hp3 nd3 (by omega)
      (size_ok (QB := 2477) sz2 M2 (by norm_num) (by norm_num)) f3
    have G4 := grow (by omega) (Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right hPd _) _) _) G3.1 G3.2 hp4 nd4 (by omega)
      (size_ok (QB := 16320) sz3 M3 (by norm_num) (by norm_num)) f4
    rw [← hσ1] at hbb
    have ht : tailC 3 (q1 + 2) (PF b0 b1 b2 b3 b4 * q1 ^ f1) (PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
      simp only [tailC]
      exact ⟨q2, f2, hp2, hc2, nd2, hf2, q3, f3, hp3, hc3, nd3, hf3, q4, f4, hp4, hc4, nd4, hf4, q5, f5, rfl, hp5, hc5, nd5, hf5, G4.1, G4.2⟩
    have hNle : PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 ≤ 10 ^ 21 - 1 := by omega
    exact hw.2 (gBB_sound 3 (q1 + 2) _ _ _ hbb ht (Nat.div_le_div_right hNle)
      (le_trans hP (Nat.le_mul_of_pos_right _ (pow_pos z1 _))) (Dvd.dvd.mul_right hPd _)
      (by omega) (by omega) (by omega) hw.1 hdef)

end Erdos470C155

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1]
  intro hprem xs ys hm hpw
  obtain ⟨prem0, prem1, prem2, prem3, prem4, prem5⟩ := hprem
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a0, b0⟩, _ | ⟨⟨a1, b1⟩, _ | ⟨⟨a2, b2⟩, _ | ⟨⟨a3, b3⟩, _ | ⟨⟨a4, b4⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨hpa0, rfl, hb0⟩, ⟨hpa1, rfl, hb1⟩, ⟨hpa2, rfl, hb2⟩, ⟨hpa3, rfl, hb3⟩, ⟨hpa4, rfl, hb4⟩⟩ := hs
  rcases ys with _ | ⟨⟨q1, f1⟩, ys⟩
  · simp at hl
  have ht' := ht
  simp only [List.foldr_cons] at ht'
  obtain ⟨hc1, h2q1, hp1, hodd1, hf1, hrest⟩ := ht'
  by_cases hcv : Erdos470C155.covB b0 q1 = true
  · simp only [Erdos470C155.covB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcv
    rcases hcv with ((((hx | hx) | hx) | hx) | ⟨hx0, hx1⟩) | ⟨hx0, hx1⟩
    · subst hx
      exact prem0 [(3, b0), (7, b1), (19, b2), (29, b3), (31, b4), (59, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx
      exact prem1 [(3, b0), (7, b1), (19, b2), (29, b3), (31, b4), (67, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx
      exact prem2 [(3, b0), (7, b1), (19, b2), (29, b3), (31, b4), (71, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · subst hx
      exact prem3 [(3, b0), (7, b1), (19, b2), (29, b3), (31, b4), (73, f1)] ys ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hp1, rfl, show 1 ≤ f1 by omega, fun h => absurd h (by decide)⟩ (List.Forall₂.nil)))))), hrest, by simpa using hl⟩ hpw
    · exact prem4 [(3, b0), (7, b1), (19, b2), (29, b3), (31, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 4 ≤ b0 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
    · exact prem5 [(3, b0), (7, b1), (19, b2), (29, b3), (31, b4)] ((q1, f1) :: ys) ⟨List.Forall₂.cons ⟨hpa0, rfl, (show 3 ≤ b0 by omega), fun _ => hx0.symm⟩ (List.Forall₂.cons ⟨hpa1, rfl, (show 2 ≤ b1 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa2, rfl, (show 1 ≤ b2 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa3, rfl, (show 1 ≤ b3 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.cons ⟨hpa4, rfl, (show 1 ≤ b4 by omega), fun h => absurd h (by decide)⟩ (List.Forall₂.nil))))),
        by simp only [List.foldr_cons]; exact ⟨by omega, h2q1, hp1, hodd1, hf1, hrest⟩, hl⟩ hpw
  · have hcv' : Erdos470C155.covB b0 q1 = false := by simpa using hcv
    rcases ys with _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨y6, ys⟩⟩⟩⟩⟩ <;> simp at hl
    simp only [List.foldr_cons, List.foldr_nil] at hrest
    obtain ⟨hc2, -, hp2, -, hf2, hc3, -, hp3, -, hf3, hc4, -, hp4, -, hf4, hc5, -, hp5, -, hf5, -⟩ := hrest
    suffices H : ∀ N : ℕ, N = Erdos470C155.PF b0 b1 b2 b3 b4 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 → N < 10 ^ 21 → N.Weird →
        (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact H _ (by simp only [Erdos470C155.PF, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hlt hw hdef
    exact Erdos470C155.mainC hb0 hb1 hb2 hb3 hb4 hp1 hp2 hp3 hp4 hp5 hc1 hc2 hc3 hc4 hc5 hf1 hf2 hf3 hf4 hf5 (Nat.odd_iff.mp hodd1) hcv' hlt hw hdef
