import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-!
Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1`.
-/

namespace Erdos470S276898H1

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
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 4347 % x = 0 ∧ x < 4347 := by decide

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

private lemma small_rep {B b : ℕ} (hP0 : 4347 ∣ B) (hB : 4347 ≤ B) (hb : b < 19) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 4347 ≤ A) (hP0 : 4347 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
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

private lemma step {A q : ℕ} (hA : 4347 ≤ A) (hP0 : 4347 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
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

private lemma grow' {A q : ℕ} (hA : 4347 ≤ A) (hP0 : 4347 ∣ A) (hP : PP A)
    (hr : 1766 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q)
    (h1 : 3 * q + 37 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1766 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 38 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1766 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 29 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 4347 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1766 * A) = 1766 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1766 * (A * q ^ e) = (1766 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 4347 ≤ A) (hP0 : 4347 ∣ A) (hP : PP A)
    (hr : 1766 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 29 ≤ q) (hs : 4 * q + 49 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1766 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private lemma size_ok {A q k M : ℕ} (QB : ℕ) (h : A * q ^ k < 10 ^ 21) (hM : M ≤ A)
    (hc : 4 * QB + 49 ≤ M + 4) (hbig : 10 ^ 21 ≤ M * QB ^ k) : 4 * q + 49 ≤ A := by
  by_contra hc'
  have hq : QB ≤ q := by omega
  have := Nat.mul_le_mul hM (Nat.pow_le_pow_left hq k)
  omega
private lemma carry {A q g e : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (h1 : g ∣ ∑ d ∈ A.divisors, d)
    (h2 : g ∣ 2 * A) : g ∣ ∑ d ∈ (A * q ^ e).divisors, d ∧ g ∣ 2 * (A * q ^ e) :=
  ⟨by rw [sig_mul_pow hq hqA e]; exact Dvd.dvd.mul_right h1 _,
   by rw [← mul_assoc]; exact Dvd.dvd.mul_right h2 _⟩

/- ### The last prime: g divides sigma(n) - 2n and 2b - sigma(b) for b = n/r -/

private lemma finish {A r e g : ℕ} (hA : 4347 ≤ A) (hP0 : 4347 ∣ A) (hP : PP A)
    (hr0 : 1766 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hr : r.Prime) (hrA : ¬ r ∣ A) (hlo : 37 ≤ r) (he : 0 < e)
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
  have hP0N : 4347 ∣ A * r ^ (k + 1) := Dvd.dvd.mul_right hP0 _
  have hP0le : 4347 ≤ A * r ^ (k + 1) := by rw [hN]; nlinarith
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

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 38) ||
    containedB [(19, S - P - 19)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1766 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1766 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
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

private def smallDiv (q : ℕ) : Bool := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53].any (fun d => decide (2 ≤ d) && decide (d < q) && q % d == 0)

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

private def bound21 : ℕ := 10 ^ 21

private def GapCover (S : Finset ℕ) (gap : ℕ) : Prop :=
  ∀ T ≤ ∑ x ∈ S, x, ∃ U ⊆ S, ∑ x ∈ U, x ≤ T ∧ T ≤ (∑ x ∈ U, x) + gap

private lemma gapCover_empty (gap : ℕ) : GapCover ∅ gap := by
  intro T hT
  simp only [Finset.sum_empty, Nat.le_zero] at hT
  exact ⟨∅, Finset.Subset.refl _, by simp [hT]⟩

private lemma gapCover_insert {S : Finset ℕ} {gap d : ℕ} (hd : d ∉ S)
    (hle : d ≤ (∑ x ∈ S, x) + gap) (hS : GapCover S gap) :
    GapCover (insert d S) gap := by
  intro T hT
  rw [Finset.sum_insert hd] at hT
  by_cases h1 : T ≤ ∑ x ∈ S, x
  · obtain ⟨U, hU, hU1, hU2⟩ := hS T h1
    exact ⟨U, hU.trans (Finset.subset_insert d S), hU1, hU2⟩
  · by_cases h2 : T < d
    · exact ⟨S, Finset.subset_insert d S, by omega, by omega⟩
    · obtain ⟨U, hU, hU1, hU2⟩ := hS (T - d) (by omega)
      have hdU : d ∉ U := fun h => hd (hU h)
      refine ⟨insert d U, Finset.insert_subset_insert d hU, ?_, ?_⟩ <;>
        rw [Finset.sum_insert hdU] <;> omega

private lemma gapCover_of_le {S : Finset ℕ} {gap : ℕ} (h : ∀ x ∈ S, x ≤ gap) :
    GapCover S gap := by
  induction S using Finset.induction_on with
  | empty => exact gapCover_empty gap
  | insert a s ha ih =>
    exact gapCover_insert ha (Nat.le_trans (h a (Finset.mem_insert_self a s)) (Nat.le_add_left _ _))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma combine_pow {p k B : ℕ} (hp : p.Prime) (hpB : ¬ p ∣ B) (hB : 0 < B) (_hk : 1 ≤ k)
    {U V : Finset ℕ} (hU : U ⊆ (p ^ k * B).divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (p * (p ^ k * B)).properDivisors,
      ∑ d ∈ T, d = ∑ d ∈ U, d + p ^ (k + 1) * ∑ d ∈ V, d := by
  have hp2 := hp.two_le
  have hApos : 0 < p ^ k * B := Nat.mul_pos (pow_pos hp.pos k) hB
  refine ⟨U ∪ V.image (fun v => p ^ (k + 1) * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := (Nat.mem_divisors.mp (hU hx)).1
      have hxle := Nat.le_of_dvd hApos hxA
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA (dvd_mul_left _ p), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      have hmul : p * (p ^ k * B) = p ^ (k + 1) * B := by rw [pow_succ']; ring
      rw [hmul]
      exact ⟨Nat.mul_dvd_mul_left _ hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 (pow_pos hp.pos _)⟩
  · have hdisj : Disjoint U (V.image (fun v => p ^ (k + 1) * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      have hdvd : p ^ (k + 1) ∣ p ^ k * B :=
        dvd_trans (dvd_mul_right _ v) (Nat.mem_divisors.mp (hU hxU)).1
      rw [pow_succ'] at hdvd
      rw [mul_comm (p ^ k) B] at hdvd
      exact hpB ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos k)).mp hdvd)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h), Finset.mul_sum]

private lemma pp_mul_prime {p k B gap : ℕ} (hp : p.Prime) (hpB : ¬ p ∣ B) (hB : 0 < B) (hk : 1 ≤ k)
    (hPA : PP (p ^ k * B)) (hgap : GapCover B.properDivisors gap)
    (h1 : p ^ (k + 1) * (gap + 1) + 38 + p ^ k * B ≤ ∑ d ∈ (p ^ k * B).divisors, d)
    (h2 : 2 * (p ^ k * B) + 38 ≤ (∑ d ∈ (p ^ k * B).divisors, d) +
      p ^ (k + 1) * ∑ d ∈ B.properDivisors, d) :
    PP (p * (p ^ k * B)) := by
  set A := p ^ k * B
  set M := ∑ d ∈ B.properDivisors, d
  set step := p ^ (k + 1)
  have hp2 := hp.two_le
  have hApos : 0 < A := Nat.mul_pos (pow_pos hp.pos k) hB
  have hNpos : 0 < p * A := Nat.mul_pos hp.pos hApos
  have hsB := sum_div_split hB
  have hsN := sum_div_split hNpos
  have hσA : ∑ d ∈ A.divisors, d = (∑ d ∈ B.divisors, d) * sigmaPE p k := by
    dsimp [A]
    rw [mul_comm (p ^ k) B]
    exact sig_mul_pow hp hpB k
  have hσN : ∑ d ∈ (p * A).divisors, d =
      (∑ d ∈ A.divisors, d) + step * ∑ d ∈ B.divisors, d := by
    have hmul : p * A = B * p ^ (k + 1) := by dsimp [A]; rw [pow_succ']; ring
    rw [hmul, sig_mul_pow hp hpB (k + 1), sigmaPE, hσA]; ring
  have hNpA : p * A = step * B := by dsimp [A, step]; rw [pow_succ']; ring
  have hdiff : ∑ d ∈ (p * A).properDivisors, d =
      (∑ d ∈ A.divisors, d) + step * M := by
    have := Nat.mul_add step M B
    rw [← hsB] at this
    omega
  have hlower : ∀ t, 19 ≤ t → 2 * t ≤ (∑ d ∈ A.divisors, d) + step * M →
      ∃ T ⊆ (p * A).properDivisors, ∑ d ∈ T, d = t := by
    intro t ht hhalf
    by_cases ht1 : t + 19 + A ≤ ∑ d ∈ A.divisors, d
    · obtain ⟨U, hU, hUs⟩ := hPA t ht ht1
      refine ⟨U, ?_, hUs⟩
      intro x hx
      have hxA := Nat.mem_properDivisors.mp (hU hx)
      rw [Nat.mem_properDivisors]
      exact ⟨dvd_trans hxA.1 (dvd_mul_left A p), by nlinarith⟩
    · by_cases ht2 : t - 19 ≤ step * M
      · have hstep_pos : 0 < step := pow_pos hp.pos _
        have hTle : (t - 19) / step ≤ M := Nat.div_le_of_le_mul ht2
        obtain ⟨V, hV, hV1, hV2⟩ := hgap ((t - 19) / step) hTle
        set v := ∑ d ∈ V, d
        have hdm := Nat.div_add_mod (t - 19) step
        have hml := Nat.mod_lt (t - 19) hstep_pos
        have hmul1 : step * v ≤ step * ((t - 19) / step) := Nat.mul_le_mul_left step hV1
        have hmul2 : step * ((t - 19) / step) ≤ step * (v + gap) := Nat.mul_le_mul_left step hV2
        have hu1 : 19 ≤ t - step * v := by omega
        have hu2 : t - step * v + 19 + A ≤ ∑ d ∈ A.divisors, d := by
          have : step * (v + gap) + step = step * v + step * (gap + 1) := by ring
          omega
        obtain ⟨U, hU, hUs⟩ := hPA (t - step * v) hu1 hu2
        obtain ⟨W, hW, hWs⟩ := combine_pow hp hpB hB hk (hU.trans Nat.properDivisors_subset_divisors) hV
        refine ⟨W, hW, ?_⟩
        have hle : step * v ≤ t := by omega
        dsimp [step, v] at hUs hWs hle ⊢
        rw [hWs, hUs]
        exact Nat.sub_add_cancel hle
      · have hu1 : 19 ≤ t - step * M := by omega
        have hu2 : t - step * M + 19 + A ≤ ∑ d ∈ A.divisors, d := by omega
        obtain ⟨U, hU, hUs⟩ := hPA (t - step * M) hu1 hu2
        obtain ⟨W, hW, hWs⟩ := combine_pow hp hpB hB hk
          (hU.trans Nat.properDivisors_subset_divisors) (Finset.Subset.refl _)
        refine ⟨W, hW, ?_⟩
        have hle : step * M ≤ t := by omega
        dsimp [step, M] at hUs hWs hle ⊢
        rw [hWs, hUs]
        exact Nat.sub_add_cancel hle
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ (∑ d ∈ A.divisors, d) + step * M
  · exact hlower t ht1 hh
  · obtain ⟨T, hT, hTs⟩ := hlower ((∑ d ∈ A.divisors, d) + step * M - t) (by omega) (by omega)
    refine ⟨(p * A).properDivisors \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

/- ### Base 4347 and growth to all 27 * 7^b * 23^c * 29^d * 31^e * q1^e1 * q2^e2 * q3^e3 -/

private lemma base_4347_ok : baseOK 4347 7680 [(3, 3), (7, 1), (23, 1)] = true := by
  decide +kernel

private lemma sigma_4347 : ∑ d ∈ (4347 : ℕ).divisors, d = 7680 := by
  have h1 : (4347 : ℕ) = (3 ^ 3 * 7 ^ 1) * 23 ^ 1 := by norm_num
  rw [h1, sum_divisors_mul_coprime (by decide), sum_divisors_mul_coprime (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  decide

private lemma base_4347 : PP 4347 ∧ 1766 * 4347 ≤ 1000 * ∑ d ∈ (4347 : ℕ).divisors, d :=
  pp_of_baseOK sigma_4347 base_4347_ok

private lemma sigmaPE_ge_two_step (p e : ℕ) (he : 1 ≤ e) : p * sigmaPE p e ≥ (p + 1) * p ^ e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  change p * (sigmaPE p k + p ^ (k + 1)) ≥ (p + 1) * p ^ (k + 1)
  have h1 := sigmaPE_ge_pow p k
  have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
  nlinarith

private lemma pp_29_31 {d e : ℕ} (_hd : 1 ≤ d) (_he : 1 ≤ e) :
    PP (4347 * 29 ^ d * 31 ^ e) ∧
      1766 * (4347 * 29 ^ d * 31 ^ e) ≤ 1000 * ∑ x ∈ (4347 * 29 ^ d * 31 ^ e).divisors, x := by
  have h29 := grow (q := 29) (by omega) (dvd_refl 4347) base_4347.1 base_4347.2
    (by decide) (by decide) (by omega) (by omega) d
  have h4347_le : 4347 ≤ 4347 * 29 ^ d := Nat.le_mul_of_pos_right 4347 (pow_pos (by omega) d)
  have h31 := grow (q := 31) h4347_le (dvd_mul_right 4347 _) h29.1 h29.2
    (by decide) (ndvd_mul2 (by decide) (by decide) (ndvd_pow (by decide) (by decide) (by decide)))
    (by omega) (by omega) e
  simpa [mul_assoc] using h31

private lemma pp_step_7 {b d e : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    PP (27 * 7 ^ b * 23 * 29 ^ d * 31 ^ e) := by
  set B := 27 * 23 * 29 ^ d * 31 ^ e
  have hBpos : 0 < B := by positivity
  have h7B : ¬ 7 ∣ B := by
    refine ndvd_mul2 (by decide) (ndvd_mul2 (by decide) (ndvd_mul2 (by decide) (by decide) (by decide))
      (ndvd_pow (by decide) (by decide) (by decide)))
      (ndvd_pow (by decide) (by decide) (by decide))
  have hBdiv : 27 * 23 ∣ B := ⟨29 ^ d * 31 ^ e, by dsimp [B]; ring⟩
  have hB_sigma : 558279 * ∑ x ∈ B.divisors, x ≥ 921600 * B := by
    have hcop1 : Nat.Coprime (27 * 23) (29 ^ d) :=
      Nat.Coprime.pow_right d (by decide : Nat.Coprime (27 * 23) 29)
    have hcop2 : Nat.Coprime (27 * 23 * 29 ^ d) (31 ^ e) :=
      Nat.Coprime.pow_right e (Nat.Coprime.mul_left (by decide : Nat.Coprime (27 * 23) 31)
        (Nat.Coprime.pow_left d (by decide : Nat.Coprime 29 31)))
    have hsig : ∑ x ∈ B.divisors, x = 960 * sigmaPE 29 d * sigmaPE 31 e := by
      dsimp [B]
      rw [sum_divisors_mul_coprime hcop2, sum_divisors_mul_coprime hcop1,
        sum_divisors_prime_pow_eq_sigmaPE (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide)]
      have h621 : ∑ x ∈ (27 * 23 : ℕ).divisors, x = 960 := by
        rw [show (27 * 23 : ℕ) = 3 ^ 3 * 23 ^ 1 by norm_num, sum_divisors_mul_coprime (by decide),
          sum_divisors_prime_pow_eq_sigmaPE (by decide),
          sum_divisors_prime_pow_eq_sigmaPE (by decide)]
        decide
      rw [h621]
    have h29s := sigmaPE_ge_two_step 29 d hd
    have h31s := sigmaPE_ge_two_step 31 e he
    have hmul : 960 * ((29 + 1) * 29 ^ d) * ((31 + 1) * 31 ^ e) ≤
        960 * (29 * sigmaPE 29 d) * (31 * sigmaPE 31 e) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 960 h29s) h31s
    rw [hsig]
    have hB2 : 29 * 31 * B = 621 * 29 ^ d * 31 ^ e * 29 * 31 := by dsimp [B]; ring
    nlinarith
  have hgap : GapCover B.properDivisors (B / 23) := by
    set S0 := B.properDivisors.filter (fun x => x ≤ B / 23)
    have hS0 : GapCover S0 (B / 23) := gapCover_of_le (fun x hx => (Finset.mem_filter.mp hx).2)
    have h3dvd : 3 ∣ B := dvd_trans ⟨9 * 23, by norm_num⟩ hBdiv
    have h9dvd : 9 ∣ B := dvd_trans ⟨3 * 23, by norm_num⟩ hBdiv
    have h23dvd : 23 ∣ B := dvd_trans ⟨27, by norm_num⟩ hBdiv
    have h_div3 : 3 * (B / 3) = B := Nat.mul_div_cancel' h3dvd
    have h_div9 : 9 * (B / 9) = B := Nat.mul_div_cancel' h9dvd
    have h_div23 : 23 * (B / 23) = B := Nat.mul_div_cancel' h23dvd
    have hB_ge : 621 ≤ B := Nat.le_of_dvd hBpos hBdiv
    have hm3 : B / 3 ∈ B.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h3dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hm9 : B / 9 ∈ B.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h9dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hnm3 : B / 3 ∉ S0 := by
      simp only [S0, Finset.mem_filter, not_and, not_le]
      intro _; omega
    have hnm9 : B / 9 ∉ S0 := by
      simp only [S0, Finset.mem_filter, not_and, not_le]
      intro _; omega
    have hne39 : B / 3 ≠ B / 9 := by omega
    have h_eq : B.properDivisors = insert (B / 3) (insert (B / 9) S0) := by
      ext x
      simp only [Finset.mem_insert, S0, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hxle : x ≤ B / 23
        · right; right; exact ⟨hx, hxle⟩
        · have hxp := Nat.mem_properDivisors.mp hx
          have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hxp.1 hBpos
          obtain ⟨q, hq⟩ := hxp.1
          have hq1 : 1 < q := by nlinarith
          have hq23 : q < 23 := by nlinarith
          have hq_dvd_B : q ∣ 27 * (23 * 29 ^ d * 31 ^ e) := ⟨x, by dsimp [B] at hq; linarith⟩
          have hcop : Nat.Coprime q (23 * 29 ^ d * 31 ^ e) := by
            refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
            · exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 23)).mpr (fun hdvd => by
                have := Nat.le_of_dvd (by omega) hdvd; omega)).symm
            · exact Nat.Coprime.pow_right d (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 29)).mpr (fun hdvd => by
                have := Nat.le_of_dvd (by omega) hdvd; omega)).symm)
            · exact Nat.Coprime.pow_right e (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 31)).mpr (fun hdvd => by
                have := Nat.le_of_dvd (by omega) hdvd; omega)).symm)
          have hq27 : q ∣ 27 := hcop.dvd_of_dvd_mul_right hq_dvd_B
          have hq_cases : q = 3 ∨ q = 9 := by
            have : q ≤ 27 := Nat.le_of_dvd (by omega) hq27
            interval_cases q <;> simp_all
          rcases hq_cases with rfl | rfl
          · left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 3)).symm
          · right; left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 9)).symm
      · rintro (rfl | rfl | ⟨hx, _⟩)
        · exact hm3
        · exact hm9
        · exact hx
    have hsplit_B := sum_div_split hBpos
    have hsum_all : ∑ x ∈ B.properDivisors, x = B / 3 + B / 9 + ∑ x ∈ S0, x := by
      rw [h_eq, Finset.sum_insert (by simp [hne39, hnm3]), Finset.sum_insert hnm9]; ring
    have hins9 : GapCover (insert (B / 9) S0) (B / 23) :=
      gapCover_insert hnm9 (by omega) hS0
    have hsum9 : ∑ x ∈ insert (B / 9) S0, x = B / 9 + ∑ x ∈ S0, x := Finset.sum_insert hnm9
    have hins3 : GapCover (insert (B / 3) (insert (B / 9) S0)) (B / 23) :=
      gapCover_insert (by simp [hne39, hnm3]) (by omega) hins9
    rwa [← h_eq] at hins3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
  clear hb
  induction k with
  | zero =>
    have hmul : 27 * 7 ^ (0 + 1) * 23 * 29 ^ d * 31 ^ e = 4347 * 29 ^ d * 31 ^ e := by ring
    rw [hmul]
    exact (pp_29_31 hd he).1
  | succ k ih =>
    have hmul : 27 * 7 ^ (k + 1 + 1) * 23 * 29 ^ d * 31 ^ e = 7 * (7 ^ (k + 1) * B) := by
      dsimp [B]; ring
    rw [hmul]
    have hih : PP (7 ^ (k + 1) * B) := by
      have heq : 7 ^ (k + 1) * B = 27 * 7 ^ (k + 1) * 23 * 29 ^ d * 31 ^ e := by dsimp [B]; ring
      rw [heq]; exact ih
    have hsig_k : ∑ x ∈ (7 ^ (k + 1) * B).divisors, x = (∑ x ∈ B.divisors, x) * sigmaPE 7 (k + 1) := by
      rw [mul_comm (7 ^ (k + 1)) B]
      exact sig_mul_pow (by decide) h7B (k + 1)
    have h7s := sigmaPE_ge_two_step 7 (k + 1) (by omega)
    have h7p : 7 ≤ 7 ^ (k + 1) := by
      have : 7 ^ 1 ≤ 7 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hB_ge : 621 ≤ B := Nat.le_of_dvd hBpos hBdiv
    have h23dvd : 23 ∣ B := dvd_trans ⟨27, by norm_num⟩ hBdiv
    have h_div23 : 23 * (B / 23) = B := Nat.mul_div_cancel' h23dvd
    have hpow_succ : 7 ^ (k + 1 + 1) = 7 * 7 ^ (k + 1) := by rw [pow_succ']
    have h1 : 7 ^ (k + 1 + 1) * (B / 23 + 1) + 38 + 7 ^ (k + 1) * B ≤
        ∑ x ∈ (7 ^ (k + 1) * B).divisors, x := by
      rw [hsig_k]
      have ha : 7 * ((∑ x ∈ B.divisors, x) * sigmaPE 7 (k + 1)) ≥
          (∑ x ∈ B.divisors, x) * (8 * 7 ^ (k + 1)) := by nlinarith
      have hb1 : 558279 * 7 * ((∑ x ∈ B.divisors, x) * sigmaPE 7 (k + 1)) ≥
          921600 * 8 * (7 ^ (k + 1) * B) := by nlinarith
      have hc1 : 7 ^ (k + 1 + 1) * (B / 23) ≤ 7 ^ (k + 1) * B := by
        rw [hpow_succ]; nlinarith
      nlinarith
    have h2 : 2 * (7 ^ (k + 1) * B) + 38 ≤ (∑ x ∈ (7 ^ (k + 1) * B).divisors, x) +
        7 ^ (k + 1 + 1) * ∑ x ∈ B.properDivisors, x := by
      rw [hsig_k]
      have hsplit_B := sum_div_split hBpos
      have hsig_ge : ∑ x ∈ B.divisors, x ≥ B + 1 := by nlinarith
      have h7s2 : sigmaPE 7 (k + 1) ≥ 7 ^ (k + 1) := sigmaPE_ge_pow 7 (k + 1)
      nlinarith
    exact pp_mul_prime (by decide) h7B hBpos (by omega) hih hgap h1 h2

private lemma dvd_27_gt1 {q : ℕ} (hq : q ∣ 27) (hq1 : 1 < q) : q = 3 ∨ q = 9 ∨ q = 27 := by
  have hle : q ≤ 27 := Nat.le_of_dvd (by omega) hq
  interval_cases q <;> simp_all

private lemma dvd_27_gt1_lt7 {r : ℕ} (hr : r ∣ 27) (h7r : 7 * r < 49) (hr0 : 0 < r) : r = 1 ∨ r = 3 := by
  have hle : r ≤ 6 := by omega
  interval_cases r <;> simp_all

private lemma pp_step_23 {b c d e : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    PP (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e) := by
  set B := 27 * 7 ^ b * 29 ^ d * 31 ^ e
  have hBpos : 0 < B := by positivity
  have h23B : ¬ 23 ∣ B := by
    refine ndvd_mul2 (by decide) (ndvd_mul2 (by decide) (ndvd_mul2 (by decide) (by decide)
      (ndvd_pow (by decide) (by decide) (by decide)))
      (ndvd_pow (by decide) (by decide) (by decide)))
      (ndvd_pow (by decide) (by decide) (by decide))
  have hBdiv : 27 * 7 * 29 * 31 ∣ B := by
    refine ⟨7 ^ (b - 1) * 29 ^ (d - 1) * 31 ^ (e - 1), ?_⟩
    have hb1 : 7 ^ b = 7 * 7 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hd1 : 29 ^ d = 29 * 29 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have he1 : 31 ^ e = 31 * 31 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    dsimp [B]; rw [hb1, hd1, he1]; ring
  have hB_sigma : 169911 * ∑ x ∈ B.divisors, x ≥ 307200 * B := by
    have hcop0 : Nat.Coprime 27 (7 ^ b) :=
      Nat.Coprime.pow_right b (by decide : Nat.Coprime 27 7)
    have hcop1 : Nat.Coprime (27 * 7 ^ b) (29 ^ d) :=
      Nat.Coprime.pow_right d (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 29)
        (Nat.Coprime.pow_left b (by decide : Nat.Coprime 7 29)))
    have hcop2 : Nat.Coprime (27 * 7 ^ b * 29 ^ d) (31 ^ e) :=
      Nat.Coprime.pow_right e (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 31)
        (Nat.Coprime.pow_left b (by decide : Nat.Coprime 7 31)))
        (Nat.Coprime.pow_left d (by decide : Nat.Coprime 29 31)))
    have hsig : ∑ x ∈ B.divisors, x = 40 * sigmaPE 7 b * sigmaPE 29 d * sigmaPE 31 e := by
      dsimp [B]
      rw [sum_divisors_mul_coprime hcop2, sum_divisors_mul_coprime hcop1,
        sum_divisors_mul_coprime hcop0,
        sum_divisors_prime_pow_eq_sigmaPE (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide),
        sum_divisors_prime_pow_eq_sigmaPE (by decide)]
      have h27 : ∑ x ∈ (27 : ℕ).divisors, x = 40 := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
        decide
      rw [h27]
    have h7s := sigmaPE_ge_two_step 7 b hb
    have h29s := sigmaPE_ge_two_step 29 d hd
    have h31s := sigmaPE_ge_two_step 31 e he
    have hmul : 40 * ((7 + 1) * 7 ^ b) * ((29 + 1) * 29 ^ d) * ((31 + 1) * 31 ^ e) ≤
        40 * (7 * sigmaPE 7 b) * (29 * sigmaPE 29 d) * (31 * sigmaPE 31 e) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 40 h7s) h29s) h31s
    rw [hsig]
    have hB2 : 7 * 29 * 31 * B = 27 * 7 ^ b * 29 ^ d * 31 ^ e * 7 * 29 * 31 := by dsimp [B]; ring
    nlinarith
  have hgap : GapCover B.properDivisors (B / 49) := by
    set S0 := B.properDivisors.filter (fun x => x ≤ B / 49)
    have hS0 : GapCover S0 (B / 49) := gapCover_of_le (fun x hx => (Finset.mem_filter.mp hx).2)
    have h31dvd : 31 ∣ B := dvd_trans ⟨27 * 7 * 29, by norm_num⟩ hBdiv
    have h29dvd : 29 ∣ B := dvd_trans ⟨27 * 7 * 31, by norm_num⟩ hBdiv
    have h27dvd : 27 ∣ B := dvd_trans ⟨7 * 29 * 31, by norm_num⟩ hBdiv
    have h21dvd : 21 ∣ B := dvd_trans ⟨9 * 29 * 31, by norm_num⟩ hBdiv
    have h9dvd : 9 ∣ B := dvd_trans ⟨3 * 7 * 29 * 31, by norm_num⟩ hBdiv
    have h7dvd : 7 ∣ B := dvd_trans ⟨27 * 29 * 31, by norm_num⟩ hBdiv
    have h3dvd : 3 ∣ B := dvd_trans ⟨9 * 7 * 29 * 31, by norm_num⟩ hBdiv
    have h_div31 : 31 * (B / 31) = B := Nat.mul_div_cancel' h31dvd
    have h_div29 : 29 * (B / 29) = B := Nat.mul_div_cancel' h29dvd
    have h_div27 : 27 * (B / 27) = B := Nat.mul_div_cancel' h27dvd
    have h_div21 : 21 * (B / 21) = B := Nat.mul_div_cancel' h21dvd
    have h_div9 : 9 * (B / 9) = B := Nat.mul_div_cancel' h9dvd
    have h_div7 : 7 * (B / 7) = B := Nat.mul_div_cancel' h7dvd
    have h_div3 : 3 * (B / 3) = B := Nat.mul_div_cancel' h3dvd
    have h_div49 : 49 * (B / 49) ≤ B := Nat.mul_div_le B 49
    have hB_ge : 169911 ≤ B := Nat.le_of_dvd hBpos hBdiv
    have hm31 : B / 31 ∈ B.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h31dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hm29 : B / 29 ∈ B.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h29dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hm27 : B / 27 ∈ B.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h27dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hm21 : B / 21 ∈ B.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h21dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hm9 : B / 9 ∈ B.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h9dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hm7 : B / 7 ∈ B.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h7dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hm3 : B / 3 ∈ B.properDivisors := Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd h3dvd, Nat.div_lt_self hBpos (by omega)⟩
    have hnm31 : B / 31 ∉ S0 := by simp only [S0, Finset.mem_filter, not_and, not_le]; intro _; omega
    have hnm29 : B / 29 ∉ S0 := by simp only [S0, Finset.mem_filter, not_and, not_le]; intro _; omega
    have hnm27 : B / 27 ∉ S0 := by simp only [S0, Finset.mem_filter, not_and, not_le]; intro _; omega
    have hnm21 : B / 21 ∉ S0 := by simp only [S0, Finset.mem_filter, not_and, not_le]; intro _; omega
    have hnm9 : B / 9 ∉ S0 := by simp only [S0, Finset.mem_filter, not_and, not_le]; intro _; omega
    have hnm7 : B / 7 ∉ S0 := by simp only [S0, Finset.mem_filter, not_and, not_le]; intro _; omega
    have hnm3 : B / 3 ∉ S0 := by simp only [S0, Finset.mem_filter, not_and, not_le]; intro _; omega
    have h_eq : B.properDivisors =
        insert (B / 3) (insert (B / 7) (insert (B / 9) (insert (B / 21) (insert (B / 27)
          (insert (B / 29) (insert (B / 31) S0)))))) := by
      ext x
      simp only [Finset.mem_insert, S0, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hxle : x ≤ B / 49
        · right; right; right; right; right; right; right; exact ⟨hx, hxle⟩
        · have hxp := Nat.mem_properDivisors.mp hx
          have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hxp.1 hBpos
          obtain ⟨q, hq⟩ := hxp.1
          have hq1 : 1 < q := by nlinarith
          have hq49 : q < 49 := by
            by_contra hge
            have h1 : B < 49 * x := by omega
            have h2 : 49 * x ≤ q * x := Nat.mul_le_mul_right x (by omega)
            linarith
          have hq_dvd_B : q ∣ 27 * 7 ^ b * 29 ^ d * 31 ^ e := ⟨x, by dsimp [B] at hq; linarith⟩
          have hq_cases : q = 3 ∨ q = 7 ∨ q = 9 ∨ q = 21 ∨ q = 27 ∨ q = 29 ∨ q = 31 := by
            by_cases h31q : 31 ∣ q
            · obtain ⟨r, rfl⟩ := h31q
              have hr1 : r = 1 := by omega
              subst hr1; right; right; right; right; right; right; rfl
            · by_cases h29q : 29 ∣ q
              · obtain ⟨r, rfl⟩ := h29q
                have hr1 : r = 1 := by omega
                subst hr1; right; right; right; right; right; left; rfl
              · have hcop29 : Nat.Coprime q (29 ^ d) :=
                  Nat.Coprime.pow_right d (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 29)).mpr h29q).symm)
                have hcop31 : Nat.Coprime q (31 ^ e) :=
                  Nat.Coprime.pow_right e (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 31)).mpr h31q).symm)
                have hq27_7b : q ∣ 27 * 7 ^ b :=
                  hcop29.dvd_of_dvd_mul_right (hcop31.dvd_of_dvd_mul_right hq_dvd_B)
                have h49nq : ¬ 49 ∣ q := fun hdvd => by
                  have := Nat.le_of_dvd (by omega) hdvd; omega
                by_cases h7q : 7 ∣ q
                · obtain ⟨r, rfl⟩ := h7q
                  have h7nr : ¬ 7 ∣ r := fun hr7 => h49nq (mul_dvd_mul_left 7 hr7)
                  have hr27 : r ∣ 27 := by
                    have h7r_dvd : 7 * r ∣ 27 * 7 ^ b := hq27_7b
                    have hb1 : 7 ^ b = 7 * 7 ^ (b - 1) := by
                      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
                    rw [hb1, show 27 * (7 * 7 ^ (b - 1)) = 7 * (27 * 7 ^ (b - 1)) by ring] at h7r_dvd
                    have hr_dvd := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 7)).mp h7r_dvd
                    exact (Nat.Coprime.pow_right (b - 1)
                      (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7nr).symm)).dvd_of_dvd_mul_right hr_dvd
                  rcases dvd_27_gt1_lt7 hr27 hq49 (by omega) with rfl | rfl
                  · right; left; rfl
                  · right; right; right; left; rfl
                · have hcop7b : Nat.Coprime q (7 ^ b) :=
                    Nat.Coprime.pow_right b (((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7q).symm)
                  have hq27 : q ∣ 27 := hcop7b.dvd_of_dvd_mul_right hq27_7b
                  rcases dvd_27_gt1 hq27 hq1 with rfl | rfl | rfl
                  · left; rfl
                  · right; right; left; rfl
                  · right; right; right; right; left; rfl
          rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 3)).symm
          · right; left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 7)).symm
          · right; right; left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 9)).symm
          · right; right; right; left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 21)).symm
          · right; right; right; right; left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 27)).symm
          · right; right; right; right; right; left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 29)).symm
          · right; right; right; right; right; right; left; rw [hq]; exact (Nat.mul_div_cancel x (by omega : 0 < 31)).symm
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨hx, _⟩)
        · exact hm3
        · exact hm7
        · exact hm9
        · exact hm21
        · exact hm27
        · exact hm29
        · exact hm31
        · exact hx
    have hsplit_B := sum_div_split hBpos
    have hsum_all : ∑ x ∈ B.properDivisors, x =
        B / 3 + B / 7 + B / 9 + B / 21 + B / 27 + B / 29 + B / 31 + ∑ x ∈ S0, x := by
      have hne3 : B / 3 ∉ insert (B / 7) (insert (B / 9) (insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0))))) := by
        simp only [Finset.mem_insert, hnm3, or_false]; omega
      have hne7 : B / 7 ∉ insert (B / 9) (insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0)))) := by
        simp only [Finset.mem_insert, hnm7, or_false]; omega
      have hne9 : B / 9 ∉ insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0))) := by
        simp only [Finset.mem_insert, hnm9, or_false]; omega
      have hne21 : B / 21 ∉ insert (B / 27) (insert (B / 29) (insert (B / 31) S0)) := by
        simp only [Finset.mem_insert, hnm21, or_false]; omega
      have hne27 : B / 27 ∉ insert (B / 29) (insert (B / 31) S0) := by
        simp only [Finset.mem_insert, hnm27, or_false]; omega
      have hne29 : B / 29 ∉ insert (B / 31) S0 := by
        simp only [Finset.mem_insert, hnm29, or_false]; omega
      rw [h_eq, Finset.sum_insert hne3, Finset.sum_insert hne7, Finset.sum_insert hne9,
        Finset.sum_insert hne21, Finset.sum_insert hne27, Finset.sum_insert hne29,
        Finset.sum_insert hnm31]
      ring
    have hins31 : GapCover (insert (B / 31) S0) (B / 49) :=
      gapCover_insert hnm31 (by omega) hS0
    have hsum31 : ∑ x ∈ insert (B / 31) S0, x = B / 31 + ∑ x ∈ S0, x := Finset.sum_insert hnm31
    have hins29 : GapCover (insert (B / 29) (insert (B / 31) S0)) (B / 49) :=
      gapCover_insert (by simp only [Finset.mem_insert, hnm29, or_false]; omega) (by omega) hins31
    have hsum29 : ∑ x ∈ insert (B / 29) (insert (B / 31) S0), x = B / 29 + B / 31 + ∑ x ∈ S0, x := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, hnm29, or_false]; omega), hsum31]; ring
    have hins27 : GapCover (insert (B / 27) (insert (B / 29) (insert (B / 31) S0))) (B / 49) :=
      gapCover_insert (by simp only [Finset.mem_insert, hnm27, or_false]; omega) (by omega) hins29
    have hsum27 : ∑ x ∈ insert (B / 27) (insert (B / 29) (insert (B / 31) S0)), x =
        B / 27 + B / 29 + B / 31 + ∑ x ∈ S0, x := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, hnm27, or_false]; omega), hsum29]; ring
    have hins21 : GapCover (insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0)))) (B / 49) :=
      gapCover_insert (by simp only [Finset.mem_insert, hnm21, or_false]; omega) (by omega) hins27
    have hsum21 : ∑ x ∈ insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0))), x =
        B / 21 + B / 27 + B / 29 + B / 31 + ∑ x ∈ S0, x := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, hnm21, or_false]; omega), hsum27]; ring
    have hins9 : GapCover (insert (B / 9) (insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0))))) (B / 49) :=
      gapCover_insert (by simp only [Finset.mem_insert, hnm9, or_false]; omega) (by omega) hins21
    have hsum9 : ∑ x ∈ insert (B / 9) (insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0)))), x =
        B / 9 + B / 21 + B / 27 + B / 29 + B / 31 + ∑ x ∈ S0, x := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, hnm9, or_false]; omega), hsum21]; ring
    have hins7 : GapCover (insert (B / 7) (insert (B / 9) (insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0)))))) (B / 49) :=
      gapCover_insert (by simp only [Finset.mem_insert, hnm7, or_false]; omega) (by omega) hins9
    have hsum7 : ∑ x ∈ insert (B / 7) (insert (B / 9) (insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0))))), x =
        B / 7 + B / 9 + B / 21 + B / 27 + B / 29 + B / 31 + ∑ x ∈ S0, x := by
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, hnm7, or_false]; omega), hsum9]; ring
    have hins3 : GapCover (insert (B / 3) (insert (B / 7) (insert (B / 9) (insert (B / 21) (insert (B / 27) (insert (B / 29) (insert (B / 31) S0))))))) (B / 49) :=
      gapCover_insert (by simp only [Finset.mem_insert, hnm3, or_false]; omega) (by omega) hins7
    rwa [← h_eq] at hins3
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hc
  clear hc
  induction k with
  | zero =>
    have hmul : 27 * 7 ^ b * 23 ^ (0 + 1) * 29 ^ d * 31 ^ e = 27 * 7 ^ b * 23 * 29 ^ d * 31 ^ e := by ring
    rw [hmul]
    exact pp_step_7 hb hd he
  | succ k ih =>
    have hmul : 27 * 7 ^ b * 23 ^ (k + 1 + 1) * 29 ^ d * 31 ^ e = 23 * (23 ^ (k + 1) * B) := by
      dsimp [B]; ring
    rw [hmul]
    have hih : PP (23 ^ (k + 1) * B) := by
      have heq : 23 ^ (k + 1) * B = 27 * 7 ^ b * 23 ^ (k + 1) * 29 ^ d * 31 ^ e := by dsimp [B]; ring
      rw [heq]; exact ih
    have hsig_k : ∑ x ∈ (23 ^ (k + 1) * B).divisors, x = (∑ x ∈ B.divisors, x) * sigmaPE 23 (k + 1) := by
      rw [mul_comm (23 ^ (k + 1)) B]
      exact sig_mul_pow (by decide) h23B (k + 1)
    have h23s := sigmaPE_ge_two_step 23 (k + 1) (by omega)
    have h23p : 23 ≤ 23 ^ (k + 1) := by
      have : 23 ^ 1 ≤ 23 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    have hB_ge : 169911 ≤ B := Nat.le_of_dvd hBpos hBdiv
    have h49le : 49 * (B / 49) ≤ B := Nat.mul_div_le B 49
    have hpow_succ : 23 ^ (k + 1 + 1) = 23 * 23 ^ (k + 1) := by rw [pow_succ']
    have h1 : 23 ^ (k + 1 + 1) * (B / 49 + 1) + 38 + 23 ^ (k + 1) * B ≤
        ∑ x ∈ (23 ^ (k + 1) * B).divisors, x := by
      rw [hsig_k]
      have ha : 23 * ((∑ x ∈ B.divisors, x) * sigmaPE 23 (k + 1)) ≥
          (∑ x ∈ B.divisors, x) * (24 * 23 ^ (k + 1)) := by nlinarith
      have hb1 : 169911 * 23 * ((∑ x ∈ B.divisors, x) * sigmaPE 23 (k + 1)) ≥
          307200 * 24 * (23 ^ (k + 1) * B) := by nlinarith
      have hc1 : 49 * (23 ^ (k + 1 + 1) * (B / 49)) ≤ 23 * (23 ^ (k + 1) * B) := by
        rw [hpow_succ]; nlinarith
      nlinarith
    have h2 : 2 * (23 ^ (k + 1) * B) + 38 ≤ (∑ x ∈ (23 ^ (k + 1) * B).divisors, x) +
        23 ^ (k + 1 + 1) * ∑ x ∈ B.properDivisors, x := by
      rw [hsig_k]
      have hsplit_B := sum_div_split hBpos
      have hsig_ge : ∑ x ∈ B.divisors, x ≥ B + 1 := by nlinarith
      have h23s2 : sigmaPE 23 (k + 1) ≥ 23 ^ (k + 1) := sigmaPE_ge_pow 23 (k + 1)
      nlinarith
    exact pp_mul_prime (by decide) h23B hBpos (by omega) hih hgap h1 h2

private lemma pp_base_37232931 {b c d e : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    PP (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e) ∧
      1766 * (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e) ≤
        1000 * ∑ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e).divisors, x := by
  refine ⟨pp_step_23 hb hc hd he, ?_⟩
  set N := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e
  have hcop0 : Nat.Coprime 27 (7 ^ b) :=
    Nat.Coprime.pow_right b (by decide : Nat.Coprime 27 7)
  have hcop1 : Nat.Coprime (27 * 7 ^ b) (23 ^ c) :=
    Nat.Coprime.pow_right c (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 23)
      (Nat.Coprime.pow_left b (by decide : Nat.Coprime 7 23)))
  have hcop2 : Nat.Coprime (27 * 7 ^ b * 23 ^ c) (29 ^ d) :=
    Nat.Coprime.pow_right d (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 29)
      (Nat.Coprime.pow_left b (by decide : Nat.Coprime 7 29)))
      (Nat.Coprime.pow_left c (by decide : Nat.Coprime 23 29)))
  have hcop3 : Nat.Coprime (27 * 7 ^ b * 23 ^ c * 29 ^ d) (31 ^ e) :=
    Nat.Coprime.pow_right e (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 31)
        (Nat.Coprime.pow_left b (by decide : Nat.Coprime 7 31)))
      (Nat.Coprime.pow_left c (by decide : Nat.Coprime 23 31)))
      (Nat.Coprime.pow_left d (by decide : Nat.Coprime 29 31)))
  have hsig : ∑ x ∈ N.divisors, x = 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e := by
    dsimp [N]
    rw [sum_divisors_mul_coprime hcop3, sum_divisors_mul_coprime hcop2,
      sum_divisors_mul_coprime hcop1, sum_divisors_mul_coprime hcop0,
      sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide),
      sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    have h27 : ∑ x ∈ (27 : ℕ).divisors, x = 40 := by decide
    rw [h27]
  have h7s := sigmaPE_ge_two_step 7 b hb
  have h23s := sigmaPE_ge_two_step 23 c hc
  have h29s := sigmaPE_ge_two_step 29 d hd
  have h31s := sigmaPE_ge_two_step 31 e he
  have hmul : 40 * ((7 + 1) * 7 ^ b) * ((23 + 1) * 23 ^ c) * ((29 + 1) * 29 ^ d) * ((31 + 1) * 31 ^ e) ≤
      40 * (7 * sigmaPE 7 b) * (23 * sigmaPE 23 c) * (29 * sigmaPE 29 d) * (31 * sigmaPE 31 e) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 40 h7s) h23s) h29s) h31s
  rw [hsig]
  have hN2 : 7 * 23 * 29 * 31 * N = 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * 7 * 23 * 29 * 31 := by
    dsimp [N]; ring
  nlinarith

private lemma pp_of_all {b c d e q1 e1 q2 e2 q3 e3 : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_lo : 37 ≤ q1) (hq1_s : 4 * q1 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
    (hq2 : q2.Prime) (hq12 : q1 < q2) (hq2_s : 4 * q2 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1)
    (hq3 : q3.Prime) (hq23 : q2 < q3) (hq3_s : 4 * q3 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2) :
    let A := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3
    4347 ≤ A ∧ 4347 ∣ A ∧ PP A ∧ 1766 * A ≤ 1000 * ∑ d ∈ A.divisors, d := by
  set n0 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e
  have hn0_dvd : 4347 ∣ n0 := by
    refine ⟨7 ^ (b - 1) * 23 ^ (c - 1) * 29 ^ d * 31 ^ e, ?_⟩
    have hb1 : 7 ^ b = 7 * 7 ^ (b - 1) := by conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hc1 : 23 ^ c = 23 * 23 ^ (c - 1) := by conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ']
    dsimp [n0]; rw [hb1, hc1]; ring
  have hn0_le : 4347 ≤ n0 := Nat.le_of_dvd (by positivity) hn0_dvd
  have hpp0 := pp_base_37232931 hb hc hd he
  have hq1n0 : ¬ q1 ∣ n0 := by
    have h27 : ¬ q1 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq1 (by decide) (by omega)
    refine ndvd_mul2 hq1 (ndvd_mul2 hq1 (ndvd_mul2 hq1 (ndvd_mul2 hq1 h27
      (ndvd_pow hq1 (by decide) (by omega)))
      (ndvd_pow hq1 (by decide) (by omega)))
      (ndvd_pow hq1 (by decide) (by omega)))
      (ndvd_pow hq1 (by decide) (by omega))
  have hpp1 := grow (q := q1) hn0_le hn0_dvd hpp0.1 hpp0.2 hq1 hq1n0 (by omega) hq1_s e1
  set n1 := n0 * q1 ^ e1
  have hn1_dvd : 4347 ∣ n1 := dvd_mul_of_dvd_left hn0_dvd _
  have hn1_le : 4347 ≤ n1 := Nat.le_trans hn0_le (Nat.le_mul_of_pos_right n0 (pow_pos hq1.pos e1))
  have hq2n1 : ¬ q2 ∣ n1 := by
    have h27 : ¬ q2 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq2 (by decide) (by omega)
    refine ndvd_mul2 hq2 ?_ (ndvd_pow hq2 hq1 (by omega))
    refine ndvd_mul2 hq2 (ndvd_mul2 hq2 (ndvd_mul2 hq2 (ndvd_mul2 hq2 h27
      (ndvd_pow hq2 (by decide) (by omega)))
      (ndvd_pow hq2 (by decide) (by omega)))
      (ndvd_pow hq2 (by decide) (by omega)))
      (ndvd_pow hq2 (by decide) (by omega))
  have hpp2 := grow (q := q2) hn1_le hn1_dvd hpp1.1 hpp1.2 hq2 hq2n1 (by omega) hq2_s e2
  set n2 := n1 * q2 ^ e2
  have hn2_dvd : 4347 ∣ n2 := dvd_mul_of_dvd_left hn1_dvd _
  have hn2_le : 4347 ≤ n2 := Nat.le_trans hn1_le (Nat.le_mul_of_pos_right n1 (pow_pos hq2.pos e2))
  have hq3n2 : ¬ q3 ∣ n2 := by
    have h27 : ¬ q3 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq3 (by decide) (by omega)
    refine ndvd_mul2 hq3 (ndvd_mul2 hq3 ?_ (ndvd_pow hq3 hq1 (by omega))) (ndvd_pow hq3 hq2 (by omega))
    refine ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 h27
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega))
  have hpp3 := grow (q := q3) hn2_le hn2_dvd hpp2.1 hpp2.2 hq3 hq3n2 (by omega) hq3_s e3
  set n3 := n2 * q3 ^ e3
  have hn3_dvd : 4347 ∣ n3 := dvd_mul_of_dvd_left hn2_dvd _
  have hn3_le : 4347 ≤ n3 := Nat.le_trans hn2_le (Nat.le_mul_of_pos_right n2 (pow_pos hq3.pos e3))
  exact ⟨hn3_le, hn3_dvd, hpp3.1, hpp3.2⟩

/- ### Pruned search tree over (b, c, d, e, q1, e1, q2, e2, q3, e3) -/

private def sv4400 : List ℕ :=
  (List.range 4401).filter (fun n => decide (37 ≤ n) && !sv n)

private lemma sv4400_complete {q : ℕ} (hq : q.Prime) (hlo : 37 ≤ q) (hhi : q ≤ 4400) :
    q ∈ sv4400 := by
  simp only [sv4400, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  exact ⟨by omega, hlo, sv_false hq⟩

private def sv4400_43 : List ℕ := sv4400.filter (fun q => decide (43 ≤ q))
private def sv4400_53 : List ℕ := sv4400.filter (fun q => decide (53 ≤ q))

private lemma sv4400_43_complete {q : ℕ} (hq : q.Prime) (hlo : 43 ≤ q) (hhi : q ≤ 4400) :
    q ∈ sv4400_43 := by
  simp only [sv4400_43, List.mem_filter, decide_eq_true_eq]
  exact ⟨sv4400_complete hq (by omega) hhi, hlo⟩

private lemma sv4400_53_complete {q : ℕ} (hq : q.Prime) (hlo : 53 ≤ q) (hhi : q ≤ 4400) :
    q ∈ sv4400_53 := by
  simp only [sv4400_53, List.mem_filter, decide_eq_true_eq]
  exact ⟨sv4400_complete hq (by omega) hhi, hlo⟩

private lemma sv4400_le4400 : ∀ q ∈ sv4400, q ≤ 4400 := by
  intro q hq
  simp only [sv4400, List.mem_filter, List.mem_range] at hq
  omega

private lemma sv4400_43_le4400 : ∀ q ∈ sv4400_43, q ≤ 4400 := fun q hq =>
  sv4400_le4400 q (List.mem_filter.mp hq).1

private lemma sv4400_53_le4400 : ∀ q ∈ sv4400_53, q ≤ 4400 := fun q hq =>
  sv4400_le4400 q (List.mem_filter.mp hq).1

private lemma sv4400_sorted : sv4400.Pairwise (· ≤ ·) := by
  have hrange : (List.range 4401).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr (fun i j _ _ hij => by simp; omega)
  exact hrange.filter _

private lemma sv4400_43_sorted : sv4400_43.Pairwise (· ≤ ·) :=
  sv4400_sorted.filter _

private lemma sv4400_53_sorted : sv4400_53.Pairwise (· ≤ ·) :=
  sv4400_sorted.filter _

private lemma sigmaPE_mul_sub_lt {p e : ℕ} (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE, mul_add]
    have hpow : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 2) := by
      zify [show 1 ≤ p by omega]; rw [pow_succ']; ring
    rw [show e + 1 + 1 = e + 2 by omega]
    omega

private lemma abund_q4_le {n3 s3 q4 e4 : ℕ} (hn3 : 0 < n3) (hs3 : ∑ d ∈ n3.divisors, d = s3)
    (hq4 : q4.Prime) (hq4n3 : ¬ q4 ∣ n3) (hab : (n3 * q4 ^ e4).Abundant) :
    2 * n3 * (q4 - 1) < s3 * q4 := by
  unfold Nat.Abundant at hab
  have hsp := sum_div_split (Nat.mul_pos hn3 (pow_pos hq4.pos e4))
  have hab2 : 2 * (n3 * q4 ^ e4) < ∑ d ∈ (n3 * q4 ^ e4).divisors, d := by omega
  rw [sig_mul_pow hq4 hq4n3 e4, hs3] at hab2
  have h1 := sigmaPE_mul_sub_lt (p := q4) (e := e4) hq4.two_le
  have h2 : 2 * (n3 * q4 ^ e4) * (q4 - 1) < s3 * sigmaPE q4 e4 * (q4 - 1) :=
    Nat.mul_lt_mul_of_pos_right hab2 (by have := hq4.two_le; omega)
  have h3 : s3 * sigmaPE q4 e4 * (q4 - 1) = s3 * ((q4 - 1) * sigmaPE q4 e4) := by ring
  have h4 : s3 * ((q4 - 1) * sigmaPE q4 e4) ≤ s3 * (q4 ^ (e4 + 1)) :=
    Nat.mul_le_mul_left s3 (le_of_lt h1)
  have h5 : s3 * q4 ^ (e4 + 1) = (s3 * q4) * q4 ^ e4 := by rw [pow_succ']; ring
  have h6 : 2 * (n3 * q4 ^ e4) * (q4 - 1) = (2 * n3 * (q4 - 1)) * q4 ^ e4 := by ring
  have hlt : (2 * n3 * (q4 - 1)) * q4 ^ e4 < (s3 * q4) * q4 ^ e4 := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma abund_q3_lt {n2 s2 q3 e3 q4 e4 : ℕ} (hn2 : 0 < n2) (hs2 : ∑ d ∈ n2.divisors, d = s2)
    (hq3 : q3.Prime) (hq3n2 : ¬ q3 ∣ n2) (hq4 : q4.Prime) (hq4n2 : ¬ q4 ∣ n2)
    (hq34 : q3 + 2 ≤ q4) (hab : (n2 * q3 ^ e3 * q4 ^ e4).Abundant) :
    2 * n2 * (q3 - 1) * (q3 + 1) < s2 * q3 * (q3 + 2) := by
  have hsig3 : ∑ d ∈ (n2 * q3 ^ e3).divisors, d = s2 * sigmaPE q3 e3 := by
    rw [sig_mul_pow hq3 hq3n2 e3, hs2]
  have hq4n3 : ¬ q4 ∣ n2 * q3 ^ e3 :=
    ndvd_mul2 hq4 hq4n2 (ndvd_pow hq4 hq3 (by omega))
  have hq4_bd := abund_q4_le (Nat.mul_pos hn2 (pow_pos hq3.pos e3)) hsig3 hq4 hq4n3 hab
  have h1 := sigmaPE_mul_sub_lt (p := q3) (e := e3) hq3.two_le
  have hq3_sub : (q3 - 1) + 1 = q3 := by have := hq3.two_le; omega
  have hq4_sub : (q4 - 1) + 1 = q4 := by have := hq4.two_le; omega
  have hmul : (q3 + 1) * q4 ≤ (q3 + 2) * (q4 - 1) := by
    zify [hq4.pos]; nlinarith
  have hk1 : 2 * (n2 * q3 ^ e3) * (q4 - 1) * (q3 - 1) < s2 * sigmaPE q3 e3 * q4 * (q3 - 1) :=
    Nat.mul_lt_mul_of_pos_right hq4_bd (by have := hq3.two_le; omega)
  have hk2 : s2 * sigmaPE q3 e3 * q4 * (q3 - 1) ≤ s2 * q3 ^ (e3 + 1) * q4 := by
    have : s2 * sigmaPE q3 e3 * q4 * (q3 - 1) = s2 * q4 * ((q3 - 1) * sigmaPE q3 e3) := by ring
    rw [this]
    have := Nat.mul_le_mul_left (s2 * q4) (le_of_lt h1)
    linarith [show s2 * q4 * q3 ^ (e3 + 1) = s2 * q3 ^ (e3 + 1) * q4 by ring]
  have hpow : q3 ^ (e3 + 1) = q3 * q3 ^ e3 := by rw [pow_succ']
  have hk2' : s2 * sigmaPE q3 e3 * q4 * (q3 - 1) ≤ s2 * q3 * q4 * q3 ^ e3 := by
    rw [hpow] at hk2; linarith [show s2 * (q3 * q3 ^ e3) * q4 = s2 * q3 * q4 * q3 ^ e3 by ring]
  have hk3 : 2 * n2 * (q3 - 1) * (q4 - 1) * q3 ^ e3 < s2 * q3 * q4 * q3 ^ e3 := by
    have ha : 2 * n2 * (q3 - 1) * (q4 - 1) * q3 ^ e3 =
        2 * (n2 * q3 ^ e3) * (q4 - 1) * (q3 - 1) := by ring
    linarith
  have hk4 : 2 * n2 * (q3 - 1) * (q4 - 1) < s2 * q3 * q4 :=
    Nat.lt_of_mul_lt_mul_right hk3
  have hk5 : 2 * n2 * (q3 - 1) * ((q3 + 1) * q4) < s2 * q3 * q4 * (q3 + 2) := by
    have ha : 2 * n2 * (q3 - 1) * ((q3 + 1) * q4) ≤ 2 * n2 * (q3 - 1) * ((q3 + 2) * (q4 - 1)) :=
      Nat.mul_le_mul_left _ hmul
    have hb : 2 * n2 * (q3 - 1) * ((q3 + 2) * (q4 - 1)) = (2 * n2 * (q3 - 1) * (q4 - 1)) * (q3 + 2) := by ring
    have hc : (2 * n2 * (q3 - 1) * (q4 - 1)) * (q3 + 2) < (s2 * q3 * q4) * (q3 + 2) :=
      Nat.mul_lt_mul_of_pos_right hk4 (by omega)
    omega
  have hk6 : (2 * n2 * (q3 - 1) * (q3 + 1)) * q4 < (s2 * q3 * (q3 + 2)) * q4 := by
    linarith [show (2 * n2 * (q3 - 1) * (q3 + 1)) * q4 = 2 * n2 * (q3 - 1) * ((q3 + 1) * q4) by ring,
      show (s2 * q3 * (q3 + 2)) * q4 = s2 * q3 * q4 * (q3 + 2) by ring]
  exact Nat.lt_of_mul_lt_mul_right hk6

private lemma abund_q2_lt {n1 s1 q2 e2 q3 e3 q4 e4 : ℕ} (hn1 : 0 < n1) (hs1 : ∑ d ∈ n1.divisors, d = s1)
    (hq2 : q2.Prime) (hq2n1 : ¬ q2 ∣ n1) (hq3 : q3.Prime) (hq3n1 : ¬ q3 ∣ n1)
    (hq4 : q4.Prime) (hq4n1 : ¬ q4 ∣ n1)
    (hq23 : q2 + 2 ≤ q3) (hq34 : q3 + 2 ≤ q4)
    (hab : (n1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Abundant) :
    2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3) < s1 * q2 * (q2 + 2) * (q2 + 4) := by
  have hsig2 : ∑ d ∈ (n1 * q2 ^ e2).divisors, d = s1 * sigmaPE q2 e2 := by
    rw [sig_mul_pow hq2 hq2n1 e2, hs1]
  have hq3n2 : ¬ q3 ∣ n1 * q2 ^ e2 := ndvd_mul2 hq3 hq3n1 (ndvd_pow hq3 hq2 (by omega))
  have hq4n2 : ¬ q4 ∣ n1 * q2 ^ e2 := ndvd_mul2 hq4 hq4n1 (ndvd_pow hq4 hq2 (by omega))
  have hq3_bd := abund_q3_lt (Nat.mul_pos hn1 (pow_pos hq2.pos e2)) hsig2 hq3 hq3n2 hq4 hq4n2 hq34 hab
  have h1 := sigmaPE_mul_sub_lt (p := q2) (e := e2) hq2.two_le
  have hmul1 : (q2 + 1) * q3 ≤ (q2 + 2) * (q3 - 1) := by zify [hq3.pos]; nlinarith
  have hmul2 : (q2 + 3) * (q3 + 2) ≤ (q2 + 4) * (q3 + 1) := by nlinarith
  have hmul3 : (q2 + 1) * (q2 + 3) * q3 * (q3 + 2) ≤ (q2 + 2) * (q2 + 4) * (q3 - 1) * (q3 + 1) := by
    have := Nat.mul_le_mul hmul1 hmul2
    linarith [show (q2 + 1) * q3 * ((q2 + 3) * (q3 + 2)) = (q2 + 1) * (q2 + 3) * q3 * (q3 + 2) by ring,
      show (q2 + 2) * (q3 - 1) * ((q2 + 4) * (q3 + 1)) = (q2 + 2) * (q2 + 4) * (q3 - 1) * (q3 + 1) by ring]
  have hk1 : 2 * (n1 * q2 ^ e2) * (q3 - 1) * (q3 + 1) * (q2 - 1) <
      s1 * sigmaPE q2 e2 * q3 * (q3 + 2) * (q2 - 1) :=
    Nat.mul_lt_mul_of_pos_right hq3_bd (by have := hq2.two_le; omega)
  have hk2 : s1 * sigmaPE q2 e2 * q3 * (q3 + 2) * (q2 - 1) ≤
      s1 * q2 ^ (e2 + 1) * q3 * (q3 + 2) := by
    have : s1 * sigmaPE q2 e2 * q3 * (q3 + 2) * (q2 - 1) =
        s1 * q3 * (q3 + 2) * ((q2 - 1) * sigmaPE q2 e2) := by ring
    rw [this]
    have := Nat.mul_le_mul_left (s1 * q3 * (q3 + 2)) (le_of_lt h1)
    linarith [show s1 * q3 * (q3 + 2) * q2 ^ (e2 + 1) = s1 * q2 ^ (e2 + 1) * q3 * (q3 + 2) by ring]
  have hpow : q2 ^ (e2 + 1) = q2 * q2 ^ e2 := by rw [pow_succ']
  have hk3 : 2 * n1 * (q2 - 1) * (q3 - 1) * (q3 + 1) * q2 ^ e2 <
      s1 * q2 * q3 * (q3 + 2) * q2 ^ e2 := by
    have ha : 2 * n1 * (q2 - 1) * (q3 - 1) * (q3 + 1) * q2 ^ e2 =
        2 * (n1 * q2 ^ e2) * (q3 - 1) * (q3 + 1) * (q2 - 1) := by ring
    have hb : s1 * q2 ^ (e2 + 1) * q3 * (q3 + 2) = s1 * q2 * q3 * (q3 + 2) * q2 ^ e2 := by
      rw [hpow]; ring
    omega
  have hk4 : 2 * n1 * (q2 - 1) * (q3 - 1) * (q3 + 1) < s1 * q2 * q3 * (q3 + 2) :=
    Nat.lt_of_mul_lt_mul_right hk3
  have hk5 : 2 * n1 * (q2 - 1) * ((q2 + 1) * (q2 + 3) * q3 * (q3 + 2)) <
      s1 * q2 * q3 * (q3 + 2) * ((q2 + 2) * (q2 + 4)) := by
    have ha : 2 * n1 * (q2 - 1) * ((q2 + 1) * (q2 + 3) * q3 * (q3 + 2)) ≤
        2 * n1 * (q2 - 1) * ((q2 + 2) * (q2 + 4) * (q3 - 1) * (q3 + 1)) :=
      Nat.mul_le_mul_left _ hmul3
    have hb : 2 * n1 * (q2 - 1) * ((q2 + 2) * (q2 + 4) * (q3 - 1) * (q3 + 1)) =
        (2 * n1 * (q2 - 1) * (q3 - 1) * (q3 + 1)) * ((q2 + 2) * (q2 + 4)) := by ring
    have hc : (2 * n1 * (q2 - 1) * (q3 - 1) * (q3 + 1)) * ((q2 + 2) * (q2 + 4)) <
        (s1 * q2 * q3 * (q3 + 2)) * ((q2 + 2) * (q2 + 4)) :=
      Nat.mul_lt_mul_of_pos_right hk4 (by positivity)
    omega
  have hk6 : (2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3)) * (q3 * (q3 + 2)) <
      (s1 * q2 * (q2 + 2) * (q2 + 4)) * (q3 * (q3 + 2)) := by
    linarith [show (2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3)) * (q3 * (q3 + 2)) =
        2 * n1 * (q2 - 1) * ((q2 + 1) * (q2 + 3) * q3 * (q3 + 2)) by ring,
      show (s1 * q2 * (q2 + 2) * (q2 + 4)) * (q3 * (q3 + 2)) =
        s1 * q2 * q3 * (q3 + 2) * ((q2 + 2) * (q2 + 4)) by ring]
  exact Nat.lt_of_mul_lt_mul_right hk6

private def checkQ4E1 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n3, s3, q4, hi =>
    if hi < q4 || bound21 ≤ n3 * q4 then true
    else
      (if q4 % 2 == 0 || sv q4 || s3 * (q4 + 1) ≤ 2 * (n3 * q4) then true
       else decide (19 ≤ s3 * (q4 + 1) - 2 * (n3 * q4)) || !bad (s3 * (q4 + 1) - 2 * (n3 * q4))) &&
      checkQ4E1 fuel n3 s3 (q4 + 1) hi

private lemma checkQ4E1_sound {fuel n3 s3 q4 lo hi : ℕ} (h : checkQ4E1 fuel n3 s3 lo hi = true)
    (hlo : lo ≤ q4) (hhi : q4 ≤ hi) (hq4 : q4.Prime) (hq4_odd : q4 % 2 = 1)
    (hlt : n3 * q4 < bound21) (hab : 2 * (n3 * q4) < s3 * (q4 + 1)) :
    19 ≤ s3 * (q4 + 1) - 2 * (n3 * q4) ∨ bad (s3 * (q4 + 1) - 2 * (n3 * q4)) = false := by
  induction fuel generalizing lo with
  | zero => simp [checkQ4E1] at h
  | succ fuel ih =>
    unfold checkQ4E1 at h
    have hnot : ¬ hi < lo := by omega
    have hlt_lo_bd : n3 * lo < bound21 := lt_of_le_of_lt (Nat.mul_le_mul_left n3 hlo) hlt
    simp only [hnot, Nat.not_le_of_lt hlt_lo_bd, decide_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt_lo
    · have h1 := h.1
      have hsv : sv lo = false := sv_false hq4
      have hmod : (lo % 2 == 0) = false := by simp [hq4_odd]
      simp only [hmod, hsv, Nat.not_le_of_lt hab, decide_eq_true_eq,
        Bool.false_eq_true, or_self, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at h1
      exact h1
    · exact ih h.2 hlt_lo

private def checkE4Ge2 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n3, s3, q4, e4 =>
    if n3 == 0 || q4 < 2 || bound21 ≤ n3 * q4 ^ e4 then true
    else
      let n4 := n3 * q4 ^ e4
      let s4 := s3 * sigmaPE q4 e4
      (if s4 ≤ 2 * n4 then true
       else decide (19 ≤ s4 - 2 * n4) || !bad (s4 - 2 * n4)) &&
      checkE4Ge2 fuel n3 s3 q4 (e4 + 1)

private lemma checkE4Ge2_sound {fuel n3 s3 q4 e4_lo e4 : ℕ} (h : checkE4Ge2 fuel n3 s3 q4 e4_lo = true)
    (hn3 : 0 < n3) (hq4 : q4.Prime) (hle : e4_lo ≤ e4) (hlt : n3 * q4 ^ e4 < bound21)
    (hab : 2 * (n3 * q4 ^ e4) < s3 * sigmaPE q4 e4) :
    19 ≤ s3 * sigmaPE q4 e4 - 2 * (n3 * q4 ^ e4) ∨
      bad (s3 * sigmaPE q4 e4 - 2 * (n3 * q4 ^ e4)) = false := by
  induction fuel generalizing e4_lo with
  | zero => simp [checkE4Ge2] at h
  | succ fuel ih =>
    unfold checkE4Ge2 at h
    have hn0 : (n3 == 0) = false := beq_false_of_ne hn3.ne'
    have hq2 : ¬ q4 < 2 := by have := hq4.two_le; omega
    have hpow : n3 * q4 ^ e4_lo < bound21 := by
      have : q4 ^ e4_lo ≤ q4 ^ e4 := Nat.pow_le_pow_right hq4.pos hle
      have : n3 * q4 ^ e4_lo ≤ n3 * q4 ^ e4 := Nat.mul_le_mul_left n3 this
      omega
    simp only [hn0, hq2, Nat.not_le_of_lt hpow, decide_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt_lo
    · have h1 := h.1
      simp only [Nat.not_le_of_lt hab, ↓reduceIte, decide_eq_true_eq, Bool.or_eq_true,
        Bool.not_eq_true'] at h1
      exact h1
    · exact ih h.2 hlt_lo

private def checkQ4Ge2 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n3, s3, lim, q4 =>
    if lim < q4 || bound21 ≤ n3 * q4 * q4 then true
    else
      (if sv q4 then true else checkE4Ge2 10 n3 s3 q4 2) &&
      checkQ4Ge2 fuel n3 s3 lim (q4 + 2)

private lemma checkQ4Ge2_sound {fuel n3 s3 lim q4_lo q4 e4 : ℕ}
    (h : checkQ4Ge2 fuel n3 s3 lim q4_lo = true)
    (hn3 : 0 < n3) (hlo : q4_lo ≤ q4) (hpar : q4 % 2 = q4_lo % 2)
    (hhi : q4 ≤ lim) (hq4 : q4.Prime) (he4 : 2 ≤ e4) (hlt : n3 * q4 ^ e4 < bound21)
    (hab : 2 * (n3 * q4 ^ e4) < s3 * sigmaPE q4 e4) :
    19 ≤ s3 * sigmaPE q4 e4 - 2 * (n3 * q4 ^ e4) ∨
      bad (s3 * sigmaPE q4 e4 - 2 * (n3 * q4 ^ e4)) = false := by
  induction fuel generalizing q4_lo with
  | zero => simp [checkQ4Ge2] at h
  | succ fuel ih =>
    unfold checkQ4Ge2 at h
    have hnot_lim : ¬ lim < q4_lo := by omega
    have hlt2 : n3 * q4_lo * q4_lo < bound21 := by
      have hq4_2 : q4 ^ 2 ≤ q4 ^ e4 := Nat.pow_le_pow_right hq4.pos he4
      have hq_le : q4_lo ^ 2 ≤ q4 ^ 2 := Nat.pow_le_pow_left hlo 2
      have hmul : n3 * q4_lo * q4_lo = n3 * q4_lo ^ 2 := by ring
      have hmul2 : n3 * q4 ^ 2 ≤ n3 * q4 ^ e4 := Nat.mul_le_mul_left n3 hq4_2
      have hmul3 : n3 * q4_lo ^ 2 ≤ n3 * q4 ^ 2 := Nat.mul_le_mul_left n3 hq_le
      omega
    simp only [decide_eq_false hnot_lim, Nat.not_le_of_lt hlt2, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt_lo
    · have h1 := h.1
      rw [sv_false hq4] at h1
      exact checkE4Ge2_sound h1 hn3 hq4 he4 hlt hab
    · have hlo2 : q4_lo + 2 ≤ q4 := by omega
      exact ih h.2 hlo2 (by omega)

private def checkQ4 (n3 s3 q3 : ℕ) : Bool :=
  let g := Nat.gcd s3 (2 * n3)
  if 14 ≤ g && holesOK g then true
  else
    let d := 2 * n3 - s3
    let lim := s3 / d + 1
    14 ≤ d && 3 * lim + 37 + n3 ≤ s3 &&
    checkQ4E1 1000000 n3 s3 (max (q3 + 2) ((s3 - 19) / d + 1)) lim &&
    checkQ4Ge2 100000 n3 s3 lim (q3 + 2)

private lemma checkQ4_sound {n3 s3 q3 q4 e4 : ℕ} (hcheck : checkQ4 n3 s3 q3 = true)
    (hA : 4347 ≤ n3) (hP0 : 4347 ∣ n3) (hPP : PP n3) (hr0 : 1766 * n3 ≤ 1000 * s3)
    (hs3 : ∑ d ∈ n3.divisors, d = s3) (hn3_def : s3 < 2 * n3)
    (hq3_lo : 37 ≤ q3) (hq3_odd : q3 % 2 = 1) (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4)
    (hq4_odd : q4 % 2 = 1) (hq4n3 : ¬ q4 ∣ n3) (he4 : 1 ≤ e4) (hlt : n3 * q4 ^ e4 < bound21)
    (hweird : (n3 * q4 ^ e4).Weird) (hdef : ∀ d ∈ (n3 * q4 ^ e4).properDivisors, d.Deficient) :
    False := by
  have hab := hweird.1
  have hnpp := hweird.2
  unfold checkQ4 at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with hg
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    have hpp := finish hA hP0 hPP (by rw [hs3]; exact hr0) hq4 hq4n3 (by omega) he4
      (by rw [hs3]; exact Nat.gcd_dvd_left s3 (2 * n3)) (Nat.gcd_dvd_right s3 (2 * n3))
      hg.1 hg.2 hab hdef
    exact hnpp hpp
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hd14, hlim_ok⟩, he1⟩, hge2⟩ := hcheck
    have hq4_bd := abund_q4_le (by omega) hs3 hq4 hq4n3 hab
    have hq4_le : q4 ≤ s3 / (2 * n3 - s3) + 1 := by
      have h1 : q4 - 1 ≤ s3 / (2 * n3 - s3) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hsub : (2 * n3 - s3) * (q4 - 1) = 2 * n3 * (q4 - 1) - s3 * (q4 - 1) := Nat.sub_mul _ _ _
        have hs : s3 * (q4 - 1) = s3 * q4 - s3 * 1 := Nat.mul_sub _ _ _
        simp only [mul_one] at hs
        have hs_le : s3 ≤ s3 * q4 := Nat.le_mul_of_pos_right s3 hq4.pos
        rw [mul_comm, hsub, hs]
        omega
      omega
    have h1 : 3 * q4 + 37 + n3 ≤ ∑ d ∈ n3.divisors, d := by
      rw [hs3]
      have : 3 * q4 ≤ 3 * (s3 / (2 * n3 - s3) + 1) := Nat.mul_le_mul_left 3 hq4_le
      omega
    obtain ⟨hPN, -⟩ := grow' hA hP0 hPP (by rw [hs3]; exact hr0) hq4 hq4n3 (by omega) h1 e4
    have hsig4 : ∑ d ∈ (n3 * q4 ^ e4).divisors, d = s3 * sigmaPE q4 e4 := by
      rw [sig_mul_pow hq4 hq4n3 e4, hs3]
    have hNpos : 0 < n3 * q4 ^ e4 := Nat.mul_pos (by omega) (pow_pos hq4.pos e4)
    have hP0N : 4347 ∣ n3 * q4 ^ e4 := Dvd.dvd.mul_right hP0 _
    have hP0le : 4347 ≤ n3 * q4 ^ e4 := Nat.le_trans hA (Nat.le_mul_of_pos_right n3 (pow_pos hq4.pos e4))
    have hab' : 2 * (n3 * q4 ^ e4) < s3 * sigmaPE q4 e4 := by
      unfold Nat.Abundant at hab
      have hsp := sum_div_split hNpos
      omega
    by_cases hbig : 19 ≤ s3 * sigmaPE q4 e4 - 2 * (n3 * q4 ^ e4)
    · obtain ⟨U, hU, hUs⟩ := hPN _ hbig (by rw [hsig4]; omega)
      exact hnpp (pseudoperfect_of_complement hNpos (by rw [hsig4]; exact hab') hU (by rw [hsig4]; exact hUs))
    · have hbad : bad (s3 * sigmaPE q4 e4 - 2 * (n3 * q4 ^ e4)) = false := by
        rcases eq_or_lt_of_le he4 with rfl | he4_ge2
        · rw [pow_one] at hlt
          rw [sigmaPE_one, pow_one] at hab' hbig
          have hlo : (s3 - 19) / (2 * n3 - s3) + 1 ≤ q4 := by
            by_contra hlt_q
            have hle_q : q4 ≤ (s3 - 19) / (2 * n3 - s3) := by omega
            have hmul : q4 * (2 * n3 - s3) ≤ s3 - 19 :=
              (Nat.le_div_iff_mul_le (by omega)).mp hle_q
            have hsub : q4 * (2 * n3 - s3) = 2 * n3 * q4 - s3 * q4 := by
              rw [mul_comm, Nat.sub_mul]
            rw [hsub] at hmul
            have h1' : s3 * (q4 + 1) = s3 * q4 + s3 := by ring
            have h2' : 2 * (n3 * q4) = 2 * n3 * q4 := by ring
            have h2n3_le : s3 * q4 ≤ 2 * n3 * q4 := Nat.mul_le_mul_right q4 (by omega)
            omega
          have hres := checkQ4E1_sound he1 (max_le hq34 hlo)
            hq4_le hq4 hq4_odd hlt hab'
          rcases hres with h19 | hfalse
          · exact absurd h19 hbig
          · simpa [sigmaPE_one] using hfalse
        · have hres := checkQ4Ge2_sound hge2 (by omega) hq34 (by omega) hq4_le hq4 he4_ge2 hlt hab'
          rcases hres with h19 | hfalse
          · exact absurd h19 hbig
          · exact hfalse
      obtain ⟨U, hU, hUs⟩ := small_rep hP0N hP0le (by omega) hbad
      exact hnpp (pseudoperfect_of_complement hNpos (by rw [hsig4]; exact hab') hU (by rw [hsig4]; exact hUs))

private def checkE3 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n2, s2, q3, e3 =>
    if n2 == 0 || q3 < 2 || bound21 ≤ n2 * q3 ^ e3 * (q3 + 2) then true
    else
      let n3 := n2 * q3 ^ e3
      let s3 := s2 * sigmaPE q3 e3
      (if 2 * n3 ≤ s3 then true else checkQ4 n3 s3 q3) &&
      checkE3 fuel n2 s2 q3 (e3 + 1)

private lemma checkE3_sound {fuel b c d e q1 e1 q2 e2 q3 e3_lo e3 q4 e4 : ℕ}
    (h : checkE3 fuel (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2)
      q3 e3_lo = true)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_lo : 37 ≤ q1) (hq1_s : 4 * q1 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
    (hq2 : q2.Prime) (hq12 : q1 < q2) (hq2_s : 4 * q2 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1)
    (hq3 : q3.Prime) (hq23 : q2 < q3) (hq3_odd : q3 % 2 = 1)
    (hq3_s : 4 * q3 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2)
    (hs2 : ∑ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2).divisors, x =
      40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2)
    (hle : e3_lo ≤ e3) (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  set n2 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2
  set s2 := 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2
  induction fuel generalizing e3_lo with
  | zero => simp [checkE3] at h
  | succ fuel ih =>
    unfold checkE3 at h
    have hn0 : (n2 == 0) = false := beq_false_of_ne (by dsimp [n2]; have := hq1.pos; have := hq2.pos; positivity)
    have hq3_2 : ¬ q3 < 2 := by have := hq3.two_le; omega
    have hlt3 : n2 * q3 ^ e3_lo * (q3 + 2) < bound21 := by
      have h1 : q3 ^ e3_lo ≤ q3 ^ e3 := Nat.pow_le_pow_right hq3.pos hle
      have h2 : q3 + 2 ≤ q4 ^ e4 :=
        le_trans hq34 (Nat.le_self_pow (by omega) _)
      have h3 : n2 * q3 ^ e3_lo * (q3 + 2) ≤ n2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left n2 h1) h2
      omega
    simp only [hn0, hq3_2, Nat.not_le_of_lt hlt3, decide_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt_lo
    · set n3 := n2 * q3 ^ e3_lo
      set s3 := s2 * sigmaPE q3 e3_lo
      have hq3n2 : ¬ q3 ∣ n2 := by
        have h27 : ¬ q3 ∣ 27 := by
          rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
          exact ndvd_pow hq3 (by decide) (by omega)
        refine ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 h27
          (ndvd_pow hq3 (by decide) (by omega)))
          (ndvd_pow hq3 (by decide) (by omega)))
          (ndvd_pow hq3 (by decide) (by omega)))
          (ndvd_pow hq3 (by decide) (by omega)))
          (ndvd_pow hq3 hq1 (by omega)))
          (ndvd_pow hq3 hq2 (by omega))
      have hs3 : ∑ x ∈ n3.divisors, x = s3 := by
        dsimp [n3, s3]; rw [sig_mul_pow hq3 hq3n2 e3_lo, hs2]
      have h1 := h.1
      split_ifs at h1 with h2n3
      · have hdvd : n3 ∣ n3 * q4 ^ e4 := dvd_mul_right n3 _
        have hlt_n : n3 < n3 * q4 ^ e4 :=
          lt_mul_of_one_lt_right (by dsimp [n3]; have := hq1.pos; have := hq2.pos; have := hq3.pos; positivity)
            (one_lt_pow₀ hq4.one_lt (by omega))
        exact nd_contra hdef hdvd hlt_n (by rw [hs3]; exact h2n3)
      · have hpp := pp_of_all (b := b) (c := c) (d := d) (e := e) (q1 := q1) (e1 := e1)
          (q2 := q2) (e2 := e2) (q3 := q3) (e3 := e3_lo) hb hc hd he hq1 (by omega) hq1_s
          hq2 hq12 hq2_s hq3 hq23 hq3_s
        exact checkQ4_sound h1 hpp.1 hpp.2.1 hpp.2.2.1 (by rw [← hs3]; exact hpp.2.2.2) hs3 (by omega)
          (by omega) hq3_odd hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
    · exact ih hlt_lo h.2

private def checkQ3Tail : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, n2, s2, q3 =>
    if n2 == 0 || bound21 ≤ n2 * q3 * (q3 + 2) ||
        s2 * q3 * (q3 + 2) ≤ 2 * n2 * (q3 - 1) * (q3 + 1) then true
    else
      (if sv q3 then true else
        let n3 := n2 * q3
        let s3 := s2 * (q3 + 1)
        decide (4 * q3 + 49 ≤ n2) && (decide (2 * n3 ≤ s3) || checkQ4 n3 s3 q3)) &&
      checkQ3Tail fuel n2 s2 (q3 + 2)

private lemma checkQ3Tail_sound {fuel b c d e q1 e1 q2 e2 q3_lo q3 e3 q4 e4 : ℕ}
    (h : checkQ3Tail fuel (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2)
      q3_lo = true)
    (htail_big : bound21 ≤ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2) * 4400 * 4402 * 4402)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_lo : 37 ≤ q1) (hq1_s : 4 * q1 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
    (hq2 : q2.Prime) (hq12 : q1 < q2) (hq2_s : 4 * q2 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1)
    (hq3 : q3.Prime) (hq23 : q2 < q3) (hq3_odd : q3 % 2 = 1)
    (hlo : q3_lo ≤ q3) (hpar : q3 % 2 = q3_lo % 2) (hq3_ge4401 : 4401 ≤ q3_lo)
    (hs2 : ∑ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2).divisors, x =
      40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2)
    (he3 : 1 ≤ e3) (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  set n2 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2
  set s2 := 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2
  have he3_eq1 : e3 = 1 := by
    by_contra hne
    have he3_2 : 2 ≤ e3 := by omega
    have h1 : 4400 * 4402 ≤ q3 ^ e3 := by
      have : 4400 ≤ q3 := by omega
      have hq3_2 : 4400 ^ 2 ≤ q3 ^ 2 := Nat.pow_le_pow_left this 2
      have hq3_e : q3 ^ 2 ≤ q3 ^ e3 := Nat.pow_le_pow_right hq3.pos he3_2
      nlinarith
    have h2 : 4402 ≤ q4 ^ e4 :=
      le_trans (by omega) (Nat.le_self_pow (by omega) _)
    have h3 : n2 * 4400 * 4402 * 4402 ≤ n2 * q3 ^ e3 * q4 ^ e4 := by
      have : 4400 * 4402 * 4402 ≤ q3 ^ e3 * q4 ^ e4 := by nlinarith
      nlinarith
    omega
  subst he3_eq1
  have hq3n2 : ¬ q3 ∣ n2 := by
    have h27 : ¬ q3 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq3 (by decide) (by omega)
    refine ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 h27
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 hq1 (by omega)))
      (ndvd_pow hq3 hq2 (by omega))
  have hq4n2 : ¬ q4 ∣ n2 := by
    have h27 : ¬ q4 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq4 (by decide) (by omega)
    refine ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 h27
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 hq1 (by omega)))
      (ndvd_pow hq4 hq2 (by omega))
  have hab_q3 := abund_q3_lt (by dsimp [n2]; have := hq1.pos; have := hq2.pos; positivity) hs2 hq3 hq3n2 hq4 hq4n2 hq34 hweird.1
  have hn0 : (n2 == 0) = false := beq_false_of_ne (by dsimp [n2]; have := hq1.pos; have := hq2.pos; positivity)
  induction fuel generalizing q3_lo with
  | zero => simp [checkQ3Tail] at h
  | succ fuel ih =>
    have hlt1 : n2 * q3_lo * (q3_lo + 2) < bound21 := by
      have hq4_le : q3_lo + 2 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have : n2 * q3_lo * (q3_lo + 2) ≤ n2 * q3 ^ 1 * q4 ^ e4 := by
        have : q3_lo * (q3_lo + 2) ≤ q3 * q4 ^ e4 := Nat.mul_le_mul hlo hq4_le
        nlinarith
      omega
    have hab_q3_lo : 2 * n2 * (q3_lo - 1) * (q3_lo + 1) < s2 * q3_lo * (q3_lo + 2) := by
      rcases eq_or_lt_of_le hlo with rfl | hlt_q
      · exact hab_q3
      · have hid : ((q3 : ℤ) - 1) * (q3 + 1) * q3_lo * (q3_lo + 2) -
            (q3_lo - 1) * (q3_lo + 1) * q3 * (q3 + 2) =
            (q3 - q3_lo) * (2 * q3 * q3_lo + q3 + q3_lo + 2) := by ring
        have h1 : (q3_lo - 1) * (q3_lo + 1) * q3 * (q3 + 2) ≤ (q3 - 1) * (q3 + 1) * q3_lo * (q3_lo + 2) := by
          have hle_z : (q3_lo : ℤ) ≤ q3 := Int.ofNat_le.mpr hlo
          have h0_z : (0 : ℤ) ≤ q3_lo := Int.natCast_nonneg q3_lo
          have hprod : (0 : ℤ) ≤ (q3 - q3_lo) * (2 * q3 * q3_lo + q3 + q3_lo + 2) :=
            mul_nonneg (by linarith) (by positivity)
          zify [show 1 ≤ q3_lo by omega, hq3.pos]; linarith [hid, hprod]
        have h2 : 2 * n2 * (q3_lo - 1) * (q3_lo + 1) * (q3 * (q3 + 2)) <
            s2 * q3_lo * (q3_lo + 2) * (q3 * (q3 + 2)) := by
          have hqpos : 0 < q3 * (q3 + 2) := Nat.mul_pos hq3.pos (by omega)
          have ha : 2 * n2 * (q3_lo - 1) * (q3_lo + 1) * (q3 * (q3 + 2)) =
              2 * n2 * ((q3_lo - 1) * (q3_lo + 1) * q3 * (q3 + 2)) := by ring
          have hb : 2 * n2 * ((q3_lo - 1) * (q3_lo + 1) * q3 * (q3 + 2)) ≤
              2 * n2 * ((q3 - 1) * (q3 + 1) * q3_lo * (q3_lo + 2)) := Nat.mul_le_mul_left _ h1
          have hc : 2 * n2 * ((q3 - 1) * (q3 + 1) * q3_lo * (q3_lo + 2)) =
              (2 * n2 * (q3 - 1) * (q3 + 1)) * (q3_lo * (q3_lo + 2)) := by ring
          have hd : (2 * n2 * (q3 - 1) * (q3 + 1)) * (q3_lo * (q3_lo + 2)) <
              (s2 * q3 * (q3 + 2)) * (q3_lo * (q3_lo + 2)) :=
            Nat.mul_lt_mul_of_pos_right hab_q3 (Nat.mul_pos (by omega) (by omega))
          have he : (s2 * q3 * (q3 + 2)) * (q3_lo * (q3_lo + 2)) =
              s2 * q3_lo * (q3_lo + 2) * (q3 * (q3 + 2)) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_right h2
    unfold checkQ3Tail at h
    simp only [hn0, Nat.not_le_of_lt hlt1, Nat.not_le_of_lt hab_q3_lo, decide_false,
      Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt_lo
    · have h1 := h.1
      rw [sv_false hq3] at h1
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at h1
      have hq3_s := h1.1
      set n3 := n2 * q3_lo
      set s3 := s2 * (q3_lo + 1)
      have hs3 : ∑ x ∈ n3.divisors, x = s3 := by
        dsimp [n3, s3]
        rw [show (n2 * q3_lo) = n2 * q3_lo ^ 1 by ring, sig_mul_pow hq3 hq3n2 1, sigmaPE_one, hs2]
      by_cases h2n3 : 2 * n3 ≤ s3
      · have hdvd : n3 ∣ n2 * q3_lo ^ 1 * q4 ^ e4 := by
          rw [pow_one]; exact dvd_mul_right n3 _
        have hlt_n : n3 < n2 * q3_lo ^ 1 * q4 ^ e4 := by
          rw [pow_one]
          exact lt_mul_of_one_lt_right (by dsimp [n3]; have := hq1.pos; have := hq2.pos; have := hq3.pos; positivity)
            (one_lt_pow₀ hq4.one_lt (by omega))
        exact nd_contra hdef hdvd hlt_n (by rw [hs3]; exact h2n3)
      · simp only [h2n3, decide_false, Bool.false_eq_true, false_or] at h1
        have hpp := pp_of_all (b := b) (c := c) (d := d) (e := e) (q1 := q1) (e1 := e1)
          (q2 := q2) (e2 := e2) (q3 := q3_lo) (e3 := 1) hb hc hd he hq1 (by omega) hq1_s
          hq2 hq12 hq2_s hq3 hq23 hq3_s
        simp only [pow_one] at hpp hq4n3 hlt hweird hdef
        exact checkQ4_sound h1.2 hpp.1 hpp.2.1 hpp.2.2.1 (by rw [← hs3]; exact hpp.2.2.2) hs3
          (Nat.lt_of_not_le h2n3) (by omega) hq3_odd hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
    · have hlo2 : q3_lo + 2 ≤ q3 := by omega
      exact ih hlo2 (by omega) (by omega) h.2

private def checkQ3L (n2 s2 q2 : ℕ) : List ℕ → Bool
  | [] => decide (bound21 ≤ n2 * 4400 * 4402 * 4402) && checkQ3Tail 500000 n2 s2 4401
  | q3 :: rest =>
    if q3 < q2 + 2 then checkQ3L n2 s2 q2 rest
    else if bound21 ≤ n2 * q3 * (q3 + 2) ||
        s2 * q3 * (q3 + 2) ≤ 2 * n2 * (q3 - 1) * (q3 + 1) then true
    else decide (4 * q3 + 49 ≤ n2) && checkE3 10 n2 s2 q3 1 && checkQ3L n2 s2 q2 rest

private lemma checkQ3L_sound {b c d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (L : List ℕ) (hsorted : L.Pairwise (· ≤ ·)) (hbound : ∀ y ∈ L, y ≤ 4400)
    (hL : q3 ≤ 4400 → q3 ∈ L)
    (h : checkQ3L (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2)
      q2 L = true)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_lo : 37 ≤ q1) (hq1_s : 4 * q1 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
    (hq2 : q2.Prime) (hq12 : q1 < q2) (hq2_s : 4 * q2 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1)
    (hs2 : ∑ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2).divisors, x =
      40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2)
    (hq3 : q3.Prime) (hq23 : q2 + 2 ≤ q3) (hq3_odd : q3 % 2 = 1) (he3 : 1 ≤ e3)
    (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  set n2 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2
  set s2 := 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1 * sigmaPE q2 e2
  have hq3n2 : ¬ q3 ∣ n2 := by
    have h27 : ¬ q3 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq3 (by decide) (by omega)
    refine ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 h27
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 hq1 (by omega)))
      (ndvd_pow hq3 hq2 (by omega))
  have hq4n2 : ¬ q4 ∣ n2 := by
    have h27 : ¬ q4 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq4 (by decide) (by omega)
    refine ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 h27
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 hq1 (by omega)))
      (ndvd_pow hq4 hq2 (by omega))
  have hab_q3 := abund_q3_lt (by dsimp [n2]; have := hq1.pos; have := hq2.pos; positivity) hs2 hq3 hq3n2 hq4 hq4n2 hq34 hweird.1
  induction L with
  | nil =>
    unfold checkQ3L at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hq3_ge : 4401 ≤ q3 := by
      by_contra hlt_q
      have hmem := hL (by omega)
      simp at hmem
    exact checkQ3Tail_sound h.2 h.1 hb hc hd he hq1 hq1_lo hq1_s hq2 hq12 hq2_s
      hq3 (by omega) hq3_odd hq3_ge (by omega) (by omega) hs2 he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
  | cons x rest ih =>
    unfold checkQ3L at h
    have hpair := List.pairwise_cons.mp hsorted
    have hx4400 : x ≤ 4400 := hbound x (List.mem_cons_self ..)
    have hrest_le : ∀ y ∈ rest, y ≤ 4400 := fun y hy => hbound y (List.mem_cons_of_mem _ hy)
    split_ifs at h with h1 h2
    · refine ih hpair.2 hrest_le (fun hle => ?_) h
      rcases List.mem_cons.mp (hL hle) with rfl | hmem
      · omega
      · exact hmem
    · have hxq3 : x ≤ q3 := by
        by_cases hle : q3 ≤ 4400
        · rcases List.mem_cons.mp (hL hle) with rfl | hmem
          · exact le_refl _
          · exact hpair.1 q3 hmem
        · omega
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases h2 with hbig | hdef_x
      · have hq3_le : q3 ≤ q3 ^ e3 := Nat.le_self_pow (by omega) _
        have hq4_le : q3 + 2 ≤ q4 ^ e4 := le_trans hq34 (Nat.le_self_pow (by omega) _)
        have hx_le : x * (x + 2) ≤ q3 ^ e3 * q4 ^ e4 :=
          Nat.mul_le_mul (le_trans hxq3 hq3_le) (le_trans (by omega) hq4_le)
        have : n2 * x * (x + 2) ≤ n2 * q3 ^ e3 * q4 ^ e4 := by nlinarith
        omega
      · have hx2 : 2 ≤ x := by omega
        have hxq3_z : (x : ℤ) ≤ q3 := Int.ofNat_le.mpr hxq3
        have hx0_z : (0 : ℤ) ≤ x := Int.natCast_nonneg x
        have hid : ((q3 : ℤ) - 1) * (q3 + 1) * x * (x + 2) - (x - 1) * (x + 1) * q3 * (q3 + 2) =
            (q3 - x) * (2 * q3 * x + q3 + x + 2) := by ring
        have h1 : (x - 1) * (x + 1) * q3 * (q3 + 2) ≤ (q3 - 1) * (q3 + 1) * x * (x + 2) := by
          have hprod : (0 : ℤ) ≤ (q3 - x) * (2 * q3 * x + q3 + x + 2) :=
            mul_nonneg (by linarith) (by positivity)
          zify [show 1 ≤ x by omega, hq3.pos]; linarith [hid, hprod]
        have h2 : 2 * n2 * (x - 1) * (x + 1) * (q3 * (q3 + 2)) <
            s2 * x * (x + 2) * (q3 * (q3 + 2)) := by
          have ha : 2 * n2 * (x - 1) * (x + 1) * (q3 * (q3 + 2)) =
              2 * n2 * ((x - 1) * (x + 1) * q3 * (q3 + 2)) := by ring
          have hb : 2 * n2 * ((x - 1) * (x + 1) * q3 * (q3 + 2)) ≤
              2 * n2 * ((q3 - 1) * (q3 + 1) * x * (x + 2)) := Nat.mul_le_mul_left _ h1
          have hc : 2 * n2 * ((q3 - 1) * (q3 + 1) * x * (x + 2)) =
              (2 * n2 * (q3 - 1) * (q3 + 1)) * (x * (x + 2)) := by ring
          have hd : (2 * n2 * (q3 - 1) * (q3 + 1)) * (x * (x + 2)) <
              (s2 * q3 * (q3 + 2)) * (x * (x + 2)) :=
            Nat.mul_lt_mul_of_pos_right hab_q3 (Nat.mul_pos (by omega) (by omega))
          have he : (s2 * q3 * (q3 + 2)) * (x * (x + 2)) =
              s2 * x * (x + 2) * (q3 * (q3 + 2)) := by ring
          omega
        have : 2 * n2 * (x - 1) * (x + 1) < s2 * x * (x + 2) :=
          Nat.lt_of_mul_lt_mul_right h2
        omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hq3_eq : q3 = x
      · subst hq3_eq
        exact checkE3_sound h.1.2 hb hc hd he hq1 hq1_lo hq1_s hq2 hq12 hq2_s
          hq3 (by omega) hq3_odd h.1.1 hs2 he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
      · refine ih hpair.2 hrest_le (fun hle => ?_) h.2
        rcases List.mem_cons.mp (hL hle) with rfl | hmem
        · exact absurd rfl hq3_eq
        · exact hmem

private def checkE2 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n1, s1, q2, e2 =>
    if n1 == 0 || q2 < 2 || bound21 ≤ n1 * q2 ^ e2 * (q2 + 2) * (q2 + 4) then true
    else
      let n2 := n1 * q2 ^ e2
      let s2 := s1 * sigmaPE q2 e2
      (if 2 * n2 ≤ s2 then true else checkQ3L n2 s2 q2 sv4400) &&
      checkE2 fuel n1 s1 q2 (e2 + 1)

private lemma checkE2_sound {fuel b c d e q1 e1 q2 e2_lo e2 q3 e3 q4 e4 : ℕ}
    (h : checkE2 fuel (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1)
      q2 e2_lo = true)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_lo : 37 ≤ q1) (hq1_s : 4 * q1 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
    (hq2 : q2.Prime) (hq12 : q1 < q2) (hq2_s : 4 * q2 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1)
    (hs1 : ∑ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1).divisors, x =
      40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1)
    (hle : e2_lo ≤ e2)
    (hq3 : q3.Prime) (hq23 : q2 + 2 ≤ q3) (hq3_odd : q3 % 2 = 1) (he3 : 1 ≤ e3)
    (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  set n1 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1
  set s1 := 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1
  induction fuel generalizing e2_lo with
  | zero => simp [checkE2] at h
  | succ fuel ih =>
    unfold checkE2 at h
    have hn0 : (n1 == 0) = false := beq_false_of_ne (by dsimp [n1]; have := hq1.pos; positivity)
    have hq2_2 : ¬ q2 < 2 := by have := hq2.two_le; omega
    have hlt2 : n1 * q2 ^ e2_lo * (q2 + 2) * (q2 + 4) < bound21 := by
      have h1 : q2 ^ e2_lo ≤ q2 ^ e2 := Nat.pow_le_pow_right hq2.pos hle
      have h2 : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (Nat.le_self_pow (by omega) _)
      have h3 : q2 + 4 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have h4 : n1 * q2 ^ e2_lo * (q2 + 2) * (q2 + 4) ≤ n1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
        have : q2 ^ e2_lo * (q2 + 2) * (q2 + 4) ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        nlinarith
      omega
    simp only [hn0, hq2_2, Nat.not_le_of_lt hlt2, decide_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt_lo
    · set n2 := n1 * q2 ^ e2_lo
      set s2 := s1 * sigmaPE q2 e2_lo
      have hq2n1 : ¬ q2 ∣ n1 := by
        have h27 : ¬ q2 ∣ 27 := by
          rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
          exact ndvd_pow hq2 (by decide) (by omega)
        refine ndvd_mul2 hq2 (ndvd_mul2 hq2 (ndvd_mul2 hq2 (ndvd_mul2 hq2 (ndvd_mul2 hq2 h27
          (ndvd_pow hq2 (by decide) (by omega)))
          (ndvd_pow hq2 (by decide) (by omega)))
          (ndvd_pow hq2 (by decide) (by omega)))
          (ndvd_pow hq2 (by decide) (by omega)))
          (ndvd_pow hq2 hq1 (by omega))
      have hs2 : ∑ x ∈ n2.divisors, x = s2 := by
        dsimp [n2, s2]; rw [sig_mul_pow hq2 hq2n1 e2_lo, hs1]
      have h1 := h.1
      split_ifs at h1 with h2n2
      · have hdvd : n2 ∣ n2 * q3 ^ e3 * q4 ^ e4 := by
          rw [mul_assoc]; exact dvd_mul_right n2 _
        have hlt_n : n2 < n2 * q3 ^ e3 * q4 ^ e4 := by
          rw [mul_assoc]
          refine lt_mul_of_one_lt_right (by dsimp [n2]; have := hq1.pos; have := hq2.pos; positivity) ?_
          calc 1 < q3 ^ e3 := one_lt_pow₀ hq3.one_lt (by omega)
            _ = q3 ^ e3 * 1 := (mul_one _).symm
            _ ≤ q3 ^ e3 * q4 ^ e4 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hq4.pos)
        exact nd_contra hdef hdvd hlt_n (by rw [hs2]; exact h2n2)
      · exact checkQ3L_sound sv4400 sv4400_sorted sv4400_le4400
          (fun hle_q => sv4400_complete hq3 (by omega) hle_q) h1 hb hc hd he hq1 hq1_lo hq1_s
          hq2 hq12 hq2_s hs2 hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
    · exact ih hlt_lo h.2

private def checkQ2L (n1 s1 q1 : ℕ) : List ℕ → Bool
  | [] => decide (bound21 ≤ n1 * 4400 * 4402 * 4404 ||
      s1 * 4400 * 4402 * 4404 ≤ 2 * n1 * 4399 * 4401 * 4403)
  | q2 :: rest =>
    if bound21 ≤ n1 * q2 * (q2 + 2) * (q2 + 4) ||
        s1 * q2 * (q2 + 2) * (q2 + 4) ≤ 2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3) then true
    else decide (4 * q2 + 49 ≤ n1) && checkE2 10 n1 s1 q2 1 && checkQ2L n1 s1 q1 rest

private lemma checkQ2L_sound {b c d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (L : List ℕ) (hsorted : L.Pairwise (· ≤ ·)) (hlo_y : ∀ y ∈ L, 2 ≤ y) (hbound : ∀ y ∈ L, y ≤ 4400)
    (hL : q2 ≤ 4400 → q2 ∈ L)
    (h : checkQ2L (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1)
      q1 L = true)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_lo : 37 ≤ q1) (hq1_s : 4 * q1 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
    (hs1 : ∑ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1).divisors, x =
      40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1)
    (hq2 : q2.Prime) (hq12 : q1 + 2 ≤ q2) (he2 : 1 ≤ e2)
    (hq3 : q3.Prime) (hq23 : q2 + 2 ≤ q3) (hq3_odd : q3 % 2 = 1) (he3 : 1 ≤ e3)
    (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  set n1 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1
  set s1 := 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e * sigmaPE q1 e1
  have hq2n1 : ¬ q2 ∣ n1 := by
    have h27 : ¬ q2 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq2 (by decide) (by omega)
    refine ndvd_mul2 hq2 (ndvd_mul2 hq2 (ndvd_mul2 hq2 (ndvd_mul2 hq2 (ndvd_mul2 hq2 h27
      (ndvd_pow hq2 (by decide) (by omega)))
      (ndvd_pow hq2 (by decide) (by omega)))
      (ndvd_pow hq2 (by decide) (by omega)))
      (ndvd_pow hq2 (by decide) (by omega)))
      (ndvd_pow hq2 hq1 (by omega))
  have hq3n1 : ¬ q3 ∣ n1 := by
    have h27 : ¬ q3 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq3 (by decide) (by omega)
    refine ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 (ndvd_mul2 hq3 h27
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 (by decide) (by omega)))
      (ndvd_pow hq3 hq1 (by omega))
  have hq4n1 : ¬ q4 ∣ n1 := by
    have h27 : ¬ q4 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact ndvd_pow hq4 (by decide) (by omega)
    refine ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 (ndvd_mul2 hq4 h27
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 (by decide) (by omega)))
      (ndvd_pow hq4 hq1 (by omega))
  have hab_q2 := abund_q2_lt (by dsimp [n1]; have := hq1.pos; positivity) hs1 hq2 hq2n1 hq3 hq3n1 hq4 hq4n1 hq23 hq34 hweird.1
  induction L with
  | nil =>
    unfold checkQ2L at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    have hq2_ge : 4401 ≤ q2 := by
      by_contra hlt_q
      have hmem := hL (by omega)
      simp at hmem
    rcases h with hbig | hdef_x
    · have hq2_le : 4400 ≤ q2 ^ e2 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have hq3_le : 4402 ≤ q3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have hq4_le : 4404 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have hx_le : 4400 * 4402 * 4404 ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul hq2_le hq3_le) hq4_le
      have : n1 * 4400 * 4402 * 4404 ≤ n1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by nlinarith
      omega
    · have h1a : 4399 * q2 ≤ (q2 - 1) * 4400 := by zify [hq2.pos]; nlinarith
      have h1b : 4401 * (q2 + 2) ≤ (q2 + 1) * 4402 := by nlinarith
      have h1c : 4403 * (q2 + 4) ≤ (q2 + 3) * 4404 := by nlinarith
      have h1 : 4399 * 4401 * 4403 * (q2 * (q2 + 2) * (q2 + 4)) ≤
          (q2 - 1) * (q2 + 1) * (q2 + 3) * (4400 * 4402 * 4404) := by
        have hm := Nat.mul_le_mul (Nat.mul_le_mul h1a h1b) h1c
        linarith [show 4399 * q2 * (4401 * (q2 + 2)) * (4403 * (q2 + 4)) =
            4399 * 4401 * 4403 * (q2 * (q2 + 2) * (q2 + 4)) by ring,
          show (q2 - 1) * 4400 * ((q2 + 1) * 4402) * ((q2 + 3) * 4404) =
            (q2 - 1) * (q2 + 1) * (q2 + 3) * (4400 * 4402 * 4404) by ring]
      have h2 : 2 * n1 * 4399 * 4401 * 4403 * (q2 * (q2 + 2) * (q2 + 4)) <
          s1 * 4400 * 4402 * 4404 * (q2 * (q2 + 2) * (q2 + 4)) := by
        have ha : 2 * n1 * 4399 * 4401 * 4403 * (q2 * (q2 + 2) * (q2 + 4)) =
            2 * n1 * (4399 * 4401 * 4403 * (q2 * (q2 + 2) * (q2 + 4))) := by ring
        have hb : 2 * n1 * (4399 * 4401 * 4403 * (q2 * (q2 + 2) * (q2 + 4))) ≤
            2 * n1 * ((q2 - 1) * (q2 + 1) * (q2 + 3) * (4400 * 4402 * 4404)) :=
          Nat.mul_le_mul_left _ h1
        have hc : 2 * n1 * ((q2 - 1) * (q2 + 1) * (q2 + 3) * (4400 * 4402 * 4404)) =
            (2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3)) * (4400 * 4402 * 4404) := by ring
        have hd : (2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3)) * (4400 * 4402 * 4404) <
            (s1 * q2 * (q2 + 2) * (q2 + 4)) * (4400 * 4402 * 4404) :=
          Nat.mul_lt_mul_of_pos_right hab_q2 (by decide)
        have he : (s1 * q2 * (q2 + 2) * (q2 + 4)) * (4400 * 4402 * 4404) =
            s1 * 4400 * 4402 * 4404 * (q2 * (q2 + 2) * (q2 + 4)) := by ring
        omega
      have : 2 * n1 * 4399 * 4401 * 4403 < s1 * 4400 * 4402 * 4404 :=
        Nat.lt_of_mul_lt_mul_right h2
      omega
  | cons x rest ih =>
    unfold checkQ2L at h
    have hpair := List.pairwise_cons.mp hsorted
    have hx2_y : 2 ≤ x := hlo_y x (List.mem_cons_self ..)
    have hrest_lo : ∀ y ∈ rest, 2 ≤ y := fun y hy => hlo_y y (List.mem_cons_of_mem _ hy)
    have hx4400 : x ≤ 4400 := hbound x (List.mem_cons_self ..)
    have hrest_le : ∀ y ∈ rest, y ≤ 4400 := fun y hy => hbound y (List.mem_cons_of_mem _ hy)
    split_ifs at h with h2
    · have hxq2 : x ≤ q2 := by
        by_cases hle : q2 ≤ 4400
        · rcases List.mem_cons.mp (hL hle) with rfl | hmem
          · exact le_refl _
          · exact hpair.1 q2 hmem
        · omega
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases h2 with hbig | hdef_x
      · have hq2_le : q2 ≤ q2 ^ e2 := Nat.le_self_pow (by omega) _
        have hq3_le : q2 + 2 ≤ q3 ^ e3 := le_trans hq23 (Nat.le_self_pow (by omega) _)
        have hq4_le : q2 + 4 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
        have hx_le : x * (x + 2) * (x + 4) ≤ q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_trans hxq2 hq2_le) (le_trans (by omega) hq3_le))
            (le_trans (by omega) hq4_le)
        have : n1 * x * (x + 2) * (x + 4) ≤ n1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
          calc n1 * x * (x + 2) * (x + 4)
              = n1 * (x * (x + 2) * (x + 4)) := by ring
            _ ≤ n1 * (q2 ^ e2 * q3 ^ e3 * q4 ^ e4) := Nat.mul_le_mul_left n1 hx_le
            _ = n1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by ring
        omega
      · have hx2 : 2 ≤ x := hx2_y
        have h1a : (x - 1) * q2 ≤ (q2 - 1) * x := by
          zify [show 1 ≤ x by omega, hq2.pos]
          linarith [show ((x : ℤ) - 1) * q2 = (q2 - 1) * x - (q2 - x) by ring, Int.ofNat_le.mpr hxq2]
        have h1b : (x + 1) * (q2 + 2) ≤ (q2 + 1) * (x + 2) := by
          zify
          linarith [show ((x : ℤ) + 1) * (q2 + 2) = (q2 + 1) * (x + 2) - (q2 - x) by ring, Int.ofNat_le.mpr hxq2]
        have h1c : (x + 3) * (q2 + 4) ≤ (q2 + 3) * (x + 4) := by
          zify
          linarith [show ((x : ℤ) + 3) * (q2 + 4) = (q2 + 3) * (x + 4) - (q2 - x) by ring, Int.ofNat_le.mpr hxq2]
        have h1 : (x - 1) * (x + 1) * (x + 3) * (q2 * (q2 + 2) * (q2 + 4)) ≤
            (q2 - 1) * (q2 + 1) * (q2 + 3) * (x * (x + 2) * (x + 4)) := by
          have hm := Nat.mul_le_mul (Nat.mul_le_mul h1a h1b) h1c
          linarith [show (x - 1) * q2 * ((x + 1) * (q2 + 2)) * ((x + 3) * (q2 + 4)) =
              (x - 1) * (x + 1) * (x + 3) * (q2 * (q2 + 2) * (q2 + 4)) by ring,
            show (q2 - 1) * x * ((q2 + 1) * (x + 2)) * ((q2 + 3) * (x + 4)) =
              (q2 - 1) * (q2 + 1) * (q2 + 3) * (x * (x + 2) * (x + 4)) by ring]
        have h2 : 2 * n1 * (x - 1) * (x + 1) * (x + 3) * (q2 * (q2 + 2) * (q2 + 4)) <
            s1 * x * (x + 2) * (x + 4) * (q2 * (q2 + 2) * (q2 + 4)) := by
          have ha : 2 * n1 * (x - 1) * (x + 1) * (x + 3) * (q2 * (q2 + 2) * (q2 + 4)) =
              2 * n1 * ((x - 1) * (x + 1) * (x + 3) * (q2 * (q2 + 2) * (q2 + 4))) := by ring
          have hb : 2 * n1 * ((x - 1) * (x + 1) * (x + 3) * (q2 * (q2 + 2) * (q2 + 4))) ≤
              2 * n1 * ((q2 - 1) * (q2 + 1) * (q2 + 3) * (x * (x + 2) * (x + 4))) :=
            Nat.mul_le_mul_left _ h1
          have hc : 2 * n1 * ((q2 - 1) * (q2 + 1) * (q2 + 3) * (x * (x + 2) * (x + 4))) =
              (2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3)) * (x * (x + 2) * (x + 4)) := by ring
          have hd : (2 * n1 * (q2 - 1) * (q2 + 1) * (q2 + 3)) * (x * (x + 2) * (x + 4)) <
              (s1 * q2 * (q2 + 2) * (q2 + 4)) * (x * (x + 2) * (x + 4)) :=
            Nat.mul_lt_mul_of_pos_right hab_q2 (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
          have he : (s1 * q2 * (q2 + 2) * (q2 + 4)) * (x * (x + 2) * (x + 4)) =
              s1 * x * (x + 2) * (x + 4) * (q2 * (q2 + 2) * (q2 + 4)) := by ring
          omega
        have hlt_x : 2 * n1 * (x - 1) * (x + 1) * (x + 3) < s1 * x * (x + 2) * (x + 4) :=
          Nat.lt_of_mul_lt_mul_right h2
        exact Nat.not_le_of_lt hlt_x hdef_x
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hq2_eq : q2 = x
      · subst hq2_eq
        exact checkE2_sound h.1.2 hb hc hd he hq1 hq1_lo hq1_s hq2 (by omega) h.1.1 hs1
          he2 hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
      · refine ih hpair.2 hrest_lo hrest_le (fun hle => ?_) h.2
        rcases List.mem_cons.mp (hL hle) with rfl | hmem
        · exact absurd rfl hq2_eq
        · exact hmem

private def checkE1 : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, n0, s0, q1, e1 =>
    if n0 == 0 || q1 < 2 || bound21 ≤ n0 * q1 ^ e1 * (q1 + 2) * (q1 + 4) * (q1 + 6) then true
    else
      let n1 := n0 * q1 ^ e1
      let s1 := s0 * sigmaPE q1 e1
      (if 2 * n1 ≤ s1 then true else
        if q1 == 37 then checkQ2L n1 s1 q1 [41, 43]
        else if q1 == 41 then checkQ2L n1 s1 q1 sv4400_43
        else checkQ2L n1 s1 q1 sv4400_53) &&
      checkE1 fuel n0 s0 q1 (e1 + 1)

private def checkE : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, b, c, d, e =>
    let n0 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e
    if bound21 ≤ n0 * 37 * 41 * 43 * 45 then true
    else
      let s0 := 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e
      (if 2 * n0 ≤ s0 then true else
        checkE1 10 n0 s0 37 1 && checkE1 10 n0 s0 41 1 && checkE1 10 n0 s0 47 1) &&
      checkE fuel b c d (e + 1)

private def checkD : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, b, c, d =>
    let n0 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31
    if bound21 ≤ n0 * 37 * 41 * 43 * 45 then true
    else checkE 15 b c d 1 && checkD fuel b c (d + 1)

private def checkC : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, b, c =>
    let n0 := 27 * 7 ^ b * 23 ^ c * 29 * 31
    if bound21 ≤ n0 * 37 * 41 * 43 * 45 then true
    else checkD 15 b c 1 && checkC fuel b (c + 1)

private def checkB : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b =>
    let n0 := 27 * 7 ^ b * 23 * 29 * 31
    if bound21 ≤ n0 * 37 * 41 * 43 * 45 then true
    else checkC 15 b 1 && checkB fuel (b + 1)

private lemma checkE1_sound {fuel b c d e q1 e1_lo e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (h : checkE1 fuel (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e) q1 e1_lo = true)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_cases : (q1 = 37 ∧ (q2 = 41 ∨ q2 = 43)) ∨ (q1 = 41 ∧ 43 ≤ q2) ∨ (q1 = 47 ∧ 53 ≤ q2))
    (hq1_s : 4 * q1 + 49 ≤ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
    (hs0 : ∑ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e).divisors, x =
      40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e)
    (hle : e1_lo ≤ e1)
    (hq2 : q2.Prime) (hq12 : q1 + 2 ≤ q2) (he2 : 1 ≤ e2)
    (hq3 : q3.Prime) (hq23 : q2 + 2 ≤ q3) (hq3_odd : q3 % 2 = 1) (he3 : 1 ≤ e3)
    (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  set n0 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e
  set s0 := 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e
  have hq1_lo : 37 ≤ q1 := by rcases hq1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  induction fuel generalizing e1_lo with
  | zero => simp [checkE1] at h
  | succ fuel ih =>
    unfold checkE1 at h
    have hn0 : (n0 == 0) = false := beq_false_of_ne (by dsimp [n0]; positivity)
    have hq1_2 : ¬ q1 < 2 := by omega
    have hlt1 : n0 * q1 ^ e1_lo * (q1 + 2) * (q1 + 4) * (q1 + 6) < bound21 := by
      have h1 : q1 ^ e1_lo ≤ q1 ^ e1 := Nat.pow_le_pow_right hq1.pos hle
      have h2 : q1 + 2 ≤ q2 ^ e2 := le_trans hq12 (Nat.le_self_pow (by omega) _)
      have h3 : q1 + 4 ≤ q3 ^ e3 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have h4 : q1 + 6 ≤ q4 ^ e4 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have : q1 ^ e1_lo * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤ q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      have : n0 * q1 ^ e1_lo * (q1 + 2) * (q1 + 4) * (q1 + 6) ≤
          n0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by nlinarith
      omega
    simp only [hn0, hq1_2, Nat.not_le_of_lt hlt1, decide_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with rfl | hlt_lo
    · set n1 := n0 * q1 ^ e1_lo
      set s1 := s0 * sigmaPE q1 e1_lo
      have hq1n0 : ¬ q1 ∣ n0 := by
        have h27 : ¬ q1 ∣ 27 := by
          rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
          exact ndvd_pow hq1 (by decide) (by omega)
        refine ndvd_mul2 hq1 (ndvd_mul2 hq1 (ndvd_mul2 hq1 (ndvd_mul2 hq1 h27
          (ndvd_pow hq1 (by decide) (by omega)))
          (ndvd_pow hq1 (by decide) (by omega)))
          (ndvd_pow hq1 (by decide) (by omega)))
          (ndvd_pow hq1 (by decide) (by omega))
      have hs1 : ∑ x ∈ n1.divisors, x = s1 := by
        dsimp [n1, s1]; rw [sig_mul_pow hq1 hq1n0 e1_lo, hs0]
      have h1 := h.1
      by_cases h2n1 : 2 * n1 ≤ s1
      · have hdvd : n1 ∣ n1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
          rw [mul_assoc, mul_assoc]; exact dvd_mul_right n1 _
        have hlt_n : n1 < n1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
          rw [mul_assoc, mul_assoc]
          refine lt_mul_of_one_lt_right (by dsimp [n1]; positivity) ?_
          calc 1 < q2 ^ e2 := one_lt_pow₀ hq2.one_lt (by omega)
            _ = q2 ^ e2 * (1 * 1) := by ring
            _ ≤ q2 ^ e2 * (q3 ^ e3 * q4 ^ e4) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hq3.pos) (Nat.one_le_pow _ _ hq4.pos))
        exact nd_contra hdef hdvd hlt_n (by rw [hs1]; exact h2n1)
      · simp only [h2n1, ↓reduceIte] at h1
        rcases hq1_cases with ⟨rfl, hq2_37⟩ | ⟨rfl, hq2_41⟩ | ⟨rfl, hq2_47⟩
        · simp only [show ((37 : ℕ) == 37) = true by decide, ↓reduceIte] at h1
          exact checkQ2L_sound [41, 43] (by decide) (fun _ hx => by simp at hx; omega)
            (fun _ hx => by simp at hx; omega)
            (fun _ => by rcases hq2_37 with rfl | rfl <;> simp) h1 hb hc hd he hq1 hq1_lo hq1_s hs1
            hq2 hq12 he2 hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
        · simp only [show ((41 : ℕ) == 37) = false by decide,
            show ((41 : ℕ) == 41) = true by decide, Bool.false_eq_true, ↓reduceIte] at h1
          exact checkQ2L_sound sv4400_43 sv4400_43_sorted
            (fun q hq => by simp only [sv4400_43, List.mem_filter, decide_eq_true_eq] at hq; omega)
            sv4400_43_le4400
            (fun hle_q => sv4400_43_complete hq2 hq2_41 hle_q) h1 hb hc hd he hq1 hq1_lo hq1_s hs1
            hq2 hq12 he2 hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
        · simp only [show ((47 : ℕ) == 37) = false by decide,
            show ((47 : ℕ) == 41) = false by decide, Bool.false_eq_true, ↓reduceIte] at h1
          exact checkQ2L_sound sv4400_53 sv4400_53_sorted
            (fun q hq => by simp only [sv4400_53, List.mem_filter, decide_eq_true_eq] at hq; omega)
            sv4400_53_le4400
            (fun hle_q => sv4400_53_complete hq2 hq2_47 hle_q) h1 hb hc hd he hq1 hq1_lo hq1_s hs1
            hq2 hq12 he2 hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
    · exact ih hlt_lo h.2

private lemma sigma_n0 {b c d e : ℕ} :
    ∑ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e).divisors, x =
      40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e := by
  have hcop0 : Nat.Coprime 27 (7 ^ b) :=
    Nat.Coprime.pow_right b (by decide : Nat.Coprime 27 7)
  have hcop1 : Nat.Coprime (27 * 7 ^ b) (23 ^ c) :=
    Nat.Coprime.pow_right c (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 23)
      (Nat.Coprime.pow_left b (by decide : Nat.Coprime 7 23)))
  have hcop2 : Nat.Coprime (27 * 7 ^ b * 23 ^ c) (29 ^ d) :=
    Nat.Coprime.pow_right d (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 29)
      (Nat.Coprime.pow_left b (by decide : Nat.Coprime 7 29)))
      (Nat.Coprime.pow_left c (by decide : Nat.Coprime 23 29)))
  have hcop3 : Nat.Coprime (27 * 7 ^ b * 23 ^ c * 29 ^ d) (31 ^ e) :=
    Nat.Coprime.pow_right e (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (by decide : Nat.Coprime 27 31)
        (Nat.Coprime.pow_left b (by decide : Nat.Coprime 7 31)))
      (Nat.Coprime.pow_left c (by decide : Nat.Coprime 23 31)))
      (Nat.Coprime.pow_left d (by decide : Nat.Coprime 29 31)))
  rw [sum_divisors_mul_coprime hcop3, sum_divisors_mul_coprime hcop2,
    sum_divisors_mul_coprime hcop1, sum_divisors_mul_coprime hcop0,
    sum_divisors_prime_pow_eq_sigmaPE (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  have h27 : ∑ x ∈ (27 : ℕ).divisors, x = 40 := by
    rw [show (27 : ℕ) = 3 ^ 3 by norm_num, sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    decide
  rw [h27]

private lemma checkE_sound {fuel b c d e_lo e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (h : checkE fuel b c d e_lo = true)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : e_lo ≤ e) (he1_ge : 1 ≤ e_lo)
    (hq1 : q1.Prime) (hq1_cases : (q1 = 37 ∧ (q2 = 41 ∨ q2 = 43)) ∨ (q1 = 41 ∧ 43 ≤ q2) ∨ (q1 = 47 ∧ 53 ≤ q2))
    (he1 : 1 ≤ e1)
    (hq2 : q2.Prime) (hq12 : q1 + 2 ≤ q2) (he2 : 1 ≤ e2)
    (hq3 : q3.Prime) (hq23 : q2 + 2 ≤ q3) (hq3_odd : q3 % 2 = 1) (he3 : 1 ≤ e3)
    (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  have hq1_37 : 37 ≤ q1 := by rcases hq1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hq2_41 : 41 ≤ q2 := by rcases hq1_cases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have hq3_43 : 43 ≤ q3 := by omega
  have hq4_45 : 45 ≤ q4 := by omega
  induction fuel generalizing e_lo with
  | zero => simp [checkE] at h
  | succ fuel ih =>
    have hlt0 : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e_lo * 37 * 41 * 43 * 45 < bound21 := by
      have h1 : 31 ^ e_lo ≤ 31 ^ e := Nat.pow_le_pow_right (by omega) he
      have h2 : 37 ≤ q1 ^ e1 := le_trans hq1_37 (Nat.le_self_pow (by omega) _)
      have h3 : 41 ≤ q2 ^ e2 := le_trans hq2_41 (Nat.le_self_pow (by omega) _)
      have h4 : 43 ≤ q3 ^ e3 := le_trans hq3_43 (Nat.le_self_pow (by omega) _)
      have h5 : 45 ≤ q4 ^ e4 := le_trans hq4_45 (Nat.le_self_pow (by omega) _)
      have : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e_lo * 37 * 41 * 43 * 45 ≤
          27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
        have hmul : 31 ^ e_lo * 37 * 41 * 43 * 45 ≤ 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
        have ha : 27 * 7 ^ b * 23 ^ c * 29 ^ d * (31 ^ e_lo * 37 * 41 * 43 * 45) ≤
            27 * 7 ^ b * 23 ^ c * 29 ^ d * (31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) :=
          Nat.mul_le_mul_left _ hmul
        linarith [show 27 * 7 ^ b * 23 ^ c * 29 ^ d * (31 ^ e_lo * 37 * 41 * 43 * 45) =
            27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e_lo * 37 * 41 * 43 * 45 by ring,
          show 27 * 7 ^ b * 23 ^ c * 29 ^ d * (31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
            27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 by ring]
      omega
    unfold checkE at h
    simp only [Nat.not_le_of_lt hlt0, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le he with rfl | hlt_lo
    · set n0 := 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e_lo
      set s0 := 40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e_lo
      have hs0 : ∑ x ∈ n0.divisors, x = s0 := sigma_n0
      have h1 := h.1
      by_cases h2n0 : 2 * n0 ≤ s0
      · have hdvd : n0 ∣ n0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
          rw [mul_assoc, mul_assoc, mul_assoc]; exact dvd_mul_right n0 _
        have hlt_n : n0 < n0 * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
          rw [mul_assoc, mul_assoc, mul_assoc]
          refine lt_mul_of_one_lt_right (by dsimp [n0]; positivity) ?_
          calc 1 < q1 ^ e1 := one_lt_pow₀ hq1.one_lt (by omega)
            _ = q1 ^ e1 * (1 * (1 * 1)) := by ring
            _ ≤ q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.one_le_pow _ _ hq2.pos)
                (Nat.mul_le_mul (Nat.one_le_pow _ _ hq3.pos) (Nat.one_le_pow _ _ hq4.pos)))
        exact nd_contra hdef hdvd hlt_n (by rw [hs0]; exact h2n0)
      · simp only [h2n0, ↓reduceIte, Bool.and_eq_true] at h1
        have hn0_ge : 4 * 47 + 49 ≤ n0 := by
          have h7 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by omega) hb
          have h23 : 23 ^ 1 ≤ 23 ^ c := Nat.pow_le_pow_right (by omega) hc
          have h29 : 29 ^ 1 ≤ 29 ^ d := Nat.pow_le_pow_right (by omega) hd
          have h31 : 31 ^ 1 ≤ 31 ^ e_lo := Nat.pow_le_pow_right (by omega) he1_ge
          have hmul : 7 ^ 1 * 23 ^ 1 * 29 ^ 1 * 31 ^ 1 ≤ 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e_lo :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h7 h23) h29) h31
          have hmul27 := Nat.mul_le_mul_left 27 hmul
          dsimp [n0]
          linarith [show 27 * (7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e_lo) =
              27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e_lo by ring]
        have hq1_s : 4 * q1 + 49 ≤ n0 := by rcases hq1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
        rcases hq1_cases with ⟨rfl, h37⟩ | ⟨rfl, h41⟩ | ⟨rfl, h47⟩
        · exact checkE1_sound h1.1.1 hb hc hd he1_ge hq1 (Or.inl ⟨rfl, h37⟩) hq1_s hs0
            he1 hq2 hq12 he2 hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
        · exact checkE1_sound h1.1.2 hb hc hd he1_ge hq1 (Or.inr (Or.inl ⟨rfl, h41⟩)) hq1_s hs0
            he1 hq2 hq12 he2 hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
        · exact checkE1_sound h1.2 hb hc hd he1_ge hq1 (Or.inr (Or.inr ⟨rfl, h47⟩)) hq1_s hs0
            he1 hq2 hq12 he2 hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
    · exact ih h.2 hlt_lo (by omega)

private lemma checkD_sound {fuel b c d_lo d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (h : checkD fuel b c d_lo = true)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : d_lo ≤ d) (hd1_ge : 1 ≤ d_lo) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_cases : (q1 = 37 ∧ (q2 = 41 ∨ q2 = 43)) ∨ (q1 = 41 ∧ 43 ≤ q2) ∨ (q1 = 47 ∧ 53 ≤ q2))
    (he1 : 1 ≤ e1)
    (hq2 : q2.Prime) (hq12 : q1 + 2 ≤ q2) (he2 : 1 ≤ e2)
    (hq3 : q3.Prime) (hq23 : q2 + 2 ≤ q3) (hq3_odd : q3 % 2 = 1) (he3 : 1 ≤ e3)
    (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  have hq1_37 : 37 ≤ q1 := by rcases hq1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hq2_41 : 41 ≤ q2 := by rcases hq1_cases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have hq3_43 : 43 ≤ q3 := by omega
  have hq4_45 : 45 ≤ q4 := by omega
  induction fuel generalizing d_lo with
  | zero => simp [checkD] at h
  | succ fuel ih =>
    have hlt0 : 27 * 7 ^ b * 23 ^ c * 29 ^ d_lo * 31 * 37 * 41 * 43 * 45 < bound21 := by
      have h1 : 29 ^ d_lo ≤ 29 ^ d := Nat.pow_le_pow_right (by omega) hd
      have h1' : 31 ≤ 31 ^ e := Nat.le_self_pow (by omega) _
      have h2 : 37 ≤ q1 ^ e1 := le_trans hq1_37 (Nat.le_self_pow (by omega) _)
      have h3 : 41 ≤ q2 ^ e2 := le_trans hq2_41 (Nat.le_self_pow (by omega) _)
      have h4 : 43 ≤ q3 ^ e3 := le_trans hq3_43 (Nat.le_self_pow (by omega) _)
      have h5 : 45 ≤ q4 ^ e4 := le_trans hq4_45 (Nat.le_self_pow (by omega) _)
      have hmul : 29 ^ d_lo * 31 * 37 * 41 * 43 * 45 ≤
          29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h1') h2) h3) h4) h5
      have ha := Nat.mul_le_mul_left (27 * 7 ^ b * 23 ^ c) hmul
      linarith [show 27 * 7 ^ b * 23 ^ c * (29 ^ d_lo * 31 * 37 * 41 * 43 * 45) =
          27 * 7 ^ b * 23 ^ c * 29 ^ d_lo * 31 * 37 * 41 * 43 * 45 by ring,
        show 27 * 7 ^ b * 23 ^ c * (29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
          27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 by ring]
    unfold checkD at h
    simp only [Nat.not_le_of_lt hlt0, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hd with rfl | hlt_lo
    · exact checkE_sound h.1 hb hc hd1_ge he (by omega) hq1 hq1_cases he1 hq2 hq12 he2
        hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
    · exact ih h.2 hlt_lo (by omega)

private lemma checkC_sound {fuel b c_lo c d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (h : checkC fuel b c_lo = true)
    (hb : 1 ≤ b) (hc : c_lo ≤ c) (hc1_ge : 1 ≤ c_lo) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_cases : (q1 = 37 ∧ (q2 = 41 ∨ q2 = 43)) ∨ (q1 = 41 ∧ 43 ≤ q2) ∨ (q1 = 47 ∧ 53 ≤ q2))
    (he1 : 1 ≤ e1)
    (hq2 : q2.Prime) (hq12 : q1 + 2 ≤ q2) (he2 : 1 ≤ e2)
    (hq3 : q3.Prime) (hq23 : q2 + 2 ≤ q3) (hq3_odd : q3 % 2 = 1) (he3 : 1 ≤ e3)
    (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  have hq1_37 : 37 ≤ q1 := by rcases hq1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hq2_41 : 41 ≤ q2 := by rcases hq1_cases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have hq3_43 : 43 ≤ q3 := by omega
  have hq4_45 : 45 ≤ q4 := by omega
  induction fuel generalizing c_lo with
  | zero => simp [checkC] at h
  | succ fuel ih =>
    have hlt0 : 27 * 7 ^ b * 23 ^ c_lo * 29 * 31 * 37 * 41 * 43 * 45 < bound21 := by
      have h1 : 23 ^ c_lo ≤ 23 ^ c := Nat.pow_le_pow_right (by omega) hc
      have h1a : 29 ≤ 29 ^ d := Nat.le_self_pow (by omega) _
      have h1b : 31 ≤ 31 ^ e := Nat.le_self_pow (by omega) _
      have h2 : 37 ≤ q1 ^ e1 := le_trans hq1_37 (Nat.le_self_pow (by omega) _)
      have h3 : 41 ≤ q2 ^ e2 := le_trans hq2_41 (Nat.le_self_pow (by omega) _)
      have h4 : 43 ≤ q3 ^ e3 := le_trans hq3_43 (Nat.le_self_pow (by omega) _)
      have h5 : 45 ≤ q4 ^ e4 := le_trans hq4_45 (Nat.le_self_pow (by omega) _)
      have hmul : 23 ^ c_lo * 29 * 31 * 37 * 41 * 43 * 45 ≤
          23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h1a) h1b) h2) h3) h4) h5
      have ha := Nat.mul_le_mul_left (27 * 7 ^ b) hmul
      linarith [show 27 * 7 ^ b * (23 ^ c_lo * 29 * 31 * 37 * 41 * 43 * 45) =
          27 * 7 ^ b * 23 ^ c_lo * 29 * 31 * 37 * 41 * 43 * 45 by ring,
        show 27 * 7 ^ b * (23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4) =
          27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 by ring]
    unfold checkC at h
    simp only [Nat.not_le_of_lt hlt0, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hc with rfl | hlt_lo
    · exact checkD_sound h.1 hb hc1_ge hd (by omega) he hq1 hq1_cases he1 hq2 hq12 he2
        hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
    · exact ih h.2 hlt_lo (by omega)

private lemma checkB_sound {fuel b_lo b c d e q1 e1 q2 e2 q3 e3 q4 e4 : ℕ}
    (h : checkB fuel b_lo = true)
    (hb : b_lo ≤ b) (hb1_ge : 1 ≤ b_lo) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hq1 : q1.Prime) (hq1_cases : (q1 = 37 ∧ (q2 = 41 ∨ q2 = 43)) ∨ (q1 = 41 ∧ 43 ≤ q2) ∨ (q1 = 47 ∧ 53 ≤ q2))
    (he1 : 1 ≤ e1)
    (hq2 : q2.Prime) (hq12 : q1 + 2 ≤ q2) (he2 : 1 ≤ e2)
    (hq3 : q3.Prime) (hq23 : q2 + 2 ≤ q3) (hq3_odd : q3 % 2 = 1) (he3 : 1 ≤ e3)
    (hq4 : q4.Prime) (hq34 : q3 + 2 ≤ q4) (hq4_odd : q4 % 2 = 1)
    (hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3)
    (he4 : 1 ≤ e4) (hlt : 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 < bound21)
    (hweird : (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).Weird)
    (hdef : ∀ x ∈ (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4).properDivisors, x.Deficient) :
    False := by
  have hq1_37 : 37 ≤ q1 := by rcases hq1_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hq2_41 : 41 ≤ q2 := by rcases hq1_cases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
  have hq3_43 : 43 ≤ q3 := by omega
  have hq4_45 : 45 ≤ q4 := by omega
  induction fuel generalizing b_lo with
  | zero => simp [checkB] at h
  | succ fuel ih =>
    have hlt0 : 27 * 7 ^ b_lo * 23 * 29 * 31 * 37 * 41 * 43 * 45 < bound21 := by
      have h1 : 7 ^ b_lo ≤ 7 ^ b := Nat.pow_le_pow_right (by omega) hb
      have h1a : 23 ≤ 23 ^ c := Nat.le_self_pow (by omega) _
      have h1b : 29 ≤ 29 ^ d := Nat.le_self_pow (by omega) _
      have h1c : 31 ≤ 31 ^ e := Nat.le_self_pow (by omega) _
      have h2 : 37 ≤ q1 ^ e1 := le_trans hq1_37 (Nat.le_self_pow (by omega) _)
      have h3 : 41 ≤ q2 ^ e2 := le_trans hq2_41 (Nat.le_self_pow (by omega) _)
      have h4 : 43 ≤ q3 ^ e3 := le_trans hq3_43 (Nat.le_self_pow (by omega) _)
      have h5 : 45 ≤ q4 ^ e4 := le_trans hq4_45 (Nat.le_self_pow (by omega) _)
      have : 7 ^ b_lo * 23 * 29 * 31 * 37 * 41 * 43 * 45 ≤
          7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h1a) h1b) h1c) h2) h3) h4) h5
      nlinarith
    unfold checkB at h
    simp only [Nat.not_le_of_lt hlt0, ↓reduceIte, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hb with rfl | hlt_lo
    · exact checkC_sound h.1 hb1_ge hc (by omega) hd he hq1 hq1_cases he1 hq2 hq12 he2
        hq3 hq23 hq3_odd he3 hq4 hq34 hq4_odd hq4n3 he4 hlt hweird hdef
    · exact ih h.2 hlt_lo (by omega)

private lemma checkE_step {fuel b c d e : ℕ}
    (h37 : checkE1 10 (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e) 37 1 = true)
    (h41 : checkE1 10 (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e) 41 1 = true)
    (h47 : checkE1 10 (27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e)
      (40 * sigmaPE 7 b * sigmaPE 23 c * sigmaPE 29 d * sigmaPE 31 e) 47 1 = true)
    (hrest : checkE fuel b c d (e + 1) = true) :
    checkE (fuel + 1) b c d e = true := by
  unfold checkE; dsimp only; split_ifs <;> simp [h37, h41, h47, hrest]

private lemma checkD_step {fuel b c d : ℕ}
    (h1 : checkE 15 b c d 1 = true) (h2 : checkD fuel b c (d + 1) = true) :
    checkD (fuel + 1) b c d = true := by
  unfold checkD; dsimp only; split_ifs <;> simp [h1, h2]

private lemma checkC_step {fuel b c : ℕ}
    (h1 : checkD 15 b c 1 = true) (h2 : checkC fuel b (c + 1) = true) :
    checkC (fuel + 1) b c = true := by
  unfold checkC; dsimp only; split_ifs <;> simp [h1, h2]

private lemma checkB_step {fuel b : ℕ}
    (h1 : checkC 15 b 1 = true) (h2 : checkB fuel (b + 1) = true) :
    checkB (fuel + 1) b = true := by
  unfold checkB; dsimp only; split_ifs <;> simp [h1, h2]

private lemma ok_b5 : checkB 16 5 = true := by decide +kernel
private lemma ok_b4 : checkC 15 4 1 = true := by decide +kernel
private lemma ok_b3 : checkC 15 3 1 = true := by decide +kernel
private lemma ok_2_c2 : checkC 14 2 2 = true := by decide +kernel
private lemma ok_2_1_d2 : checkD 14 2 1 2 = true := by decide +kernel
private lemma ok_2_1_1_e2 : checkE 14 2 1 1 2 = true := by decide +kernel
private lemma ok_2_1_1_1_37 : checkE1 10 (27 * 7 ^ 2 * 23 ^ 1 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 2 * sigmaPE 23 1 * sigmaPE 29 1 * sigmaPE 31 1) 37 1 = true := by decide +kernel
private lemma ok_2_1_1_1_41 : checkE1 10 (27 * 7 ^ 2 * 23 ^ 1 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 2 * sigmaPE 23 1 * sigmaPE 29 1 * sigmaPE 31 1) 41 1 = true := by decide +kernel
private lemma ok_2_1_1_1_47 : checkE1 10 (27 * 7 ^ 2 * 23 ^ 1 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 2 * sigmaPE 23 1 * sigmaPE 29 1 * sigmaPE 31 1) 47 1 = true := by decide +kernel
private lemma ok_1_c3 : checkC 13 1 3 = true := by decide +kernel
private lemma ok_1_2_d2 : checkD 14 1 2 2 = true := by decide +kernel
private lemma ok_1_2_1_e2 : checkE 14 1 2 1 2 = true := by decide +kernel
private lemma ok_1_2_1_1_37 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 2 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 2 * sigmaPE 29 1 * sigmaPE 31 1) 37 1 = true := by decide +kernel
private lemma ok_1_2_1_1_41 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 2 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 2 * sigmaPE 29 1 * sigmaPE 31 1) 41 1 = true := by decide +kernel
private lemma ok_1_2_1_1_47 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 2 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 2 * sigmaPE 29 1 * sigmaPE 31 1) 47 1 = true := by decide +kernel
private lemma ok_1_1_d3 : checkD 13 1 1 3 = true := by decide +kernel
private lemma ok_1_1_2_e2 : checkE 14 1 1 2 2 = true := by decide +kernel
private lemma ok_1_1_2_1_37 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 1 * 29 ^ 2 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 1 * sigmaPE 29 2 * sigmaPE 31 1) 37 1 = true := by decide +kernel
private lemma ok_1_1_2_1_41 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 1 * 29 ^ 2 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 1 * sigmaPE 29 2 * sigmaPE 31 1) 41 1 = true := by decide +kernel
private lemma ok_1_1_2_1_47 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 1 * 29 ^ 2 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 1 * sigmaPE 29 2 * sigmaPE 31 1) 47 1 = true := by decide +kernel
private lemma ok_1_1_1_e2 : checkE 14 1 1 1 2 = true := by decide +kernel
private lemma ok_1_1_1_1_37 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 1 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 1 * sigmaPE 29 1 * sigmaPE 31 1) 37 1 = true := by decide +kernel
private lemma ok_1_1_1_1_41 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 1 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 1 * sigmaPE 29 1 * sigmaPE 31 1) 41 1 = true := by decide +kernel
private lemma ok_1_1_1_1_47 : checkE1 10 (27 * 7 ^ 1 * 23 ^ 1 * 29 ^ 1 * 31 ^ 1)
    (40 * sigmaPE 7 1 * sigmaPE 23 1 * sigmaPE 29 1 * sigmaPE 31 1) 47 1 = true := by decide +kernel

private lemma checkB_ok : checkB 20 1 = true :=
  checkB_step
    (checkC_step
      (checkD_step
        (checkE_step ok_1_1_1_1_37 ok_1_1_1_1_41 ok_1_1_1_1_47 ok_1_1_1_e2)
        (checkD_step
          (checkE_step ok_1_1_2_1_37 ok_1_1_2_1_41 ok_1_1_2_1_47 ok_1_1_2_e2)
          ok_1_1_d3))
      (checkC_step
        (checkD_step
          (checkE_step ok_1_2_1_1_37 ok_1_2_1_1_41 ok_1_2_1_1_47 ok_1_2_1_e2)
          ok_1_2_d2)
        ok_1_c3))
    (checkB_step
      (checkC_step
        (checkD_step
          (checkE_step ok_2_1_1_1_37 ok_2_1_1_1_41 ok_2_1_1_1_47 ok_2_1_1_e2)
          ok_2_1_d2)
        ok_2_c2)
      (checkB_step ok_b3 (checkB_step ok_b4 ok_b5)))

end Erdos470S276898H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro ⟨h43, h49, h37⟩
  intro xs ys ⟨hslots, hys, hlen⟩ hpw n hn_lt hweird hdef
  rcases ys with _ | ⟨⟨q1, e1⟩, ys1⟩; · simp at hlen
  rcases ys1 with _ | ⟨⟨q2, e2⟩, ys2⟩; · simp at hlen
  rcases ys2 with _ | ⟨⟨q3, e3⟩, ys3⟩; · simp at hlen
  rcases ys3 with _ | ⟨⟨q4, e4⟩, ys4⟩; · simp at hlen
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hlen
  dsimp only [List.foldr] at hys
  rcases hys with ⟨hq1_lo, _, hq1_p, hq1_odd, he1,
    hq2_lo, _, hq2_p, hq2_odd, he2,
    hq3_lo, _, hq3_p, hq3_odd, he3,
    hq4_lo, _, hq4_p, hq4_odd, he4, _⟩
  by_cases hq1_49 : 49 ≤ q1
  · exact h49 xs [(q1, e1), (q2, e2), (q3, e3), (q4, e4)]
      ⟨hslots, ⟨hq1_49, by omega, hq1_p, hq1_odd, he1,
        hq2_lo, by omega, hq2_p, hq2_odd, he2,
        hq3_lo, by omega, hq3_p, hq3_odd, he3,
        hq4_lo, by omega, hq4_p, hq4_odd, he4, trivial⟩, rfl⟩
      hpw hn_lt hweird hdef
  have hq1_lt49 : q1 ≤ 48 := by omega
  have hq1_37_41_43_47 : q1 = 37 ∨ q1 = 41 ∨ q1 = 43 ∨ q1 = 47 := by
    interval_cases q1 <;> first | exact absurd hq1_p (by decide) | omega
  rcases xs with _ | ⟨⟨p0, a⟩, xs1⟩; · cases hslots
  rcases hslots with _ | ⟨hs0, hslots1⟩
  rcases xs1 with _ | ⟨⟨p1, b⟩, xs2⟩; · cases hslots1
  rcases hslots1 with _ | ⟨hs1, hslots2⟩
  rcases xs2 with _ | ⟨⟨p2, c⟩, xs3⟩; · cases hslots2
  rcases hslots2 with _ | ⟨hs2, hslots3⟩
  rcases xs3 with _ | ⟨⟨p3, d⟩, xs4⟩; · cases hslots3
  rcases hslots3 with _ | ⟨hs3, hslots4⟩
  rcases xs4 with _ | ⟨⟨p4, e⟩, xs5⟩; · cases hslots4
  rcases hslots4 with _ | ⟨hs4, hslots5⟩
  rcases xs5 with _ | ⟨_, _⟩; swap; · cases hslots5
  dsimp only at hs0 hs1 hs2 hs3 hs4
  rcases hs0 with ⟨_, rfl, ha1, ha2⟩; have ha : a = 3 := (ha2 rfl).symm; subst ha
  rcases hs1 with ⟨_, rfl, hb, _⟩
  rcases hs2 with ⟨_, rfl, hc, _⟩
  rcases hs3 with ⟨_, rfl, hd, _⟩
  rcases hs4 with ⟨_, rfl, he, _⟩
  by_cases h37_45 : q1 = 37 ∧ 45 ≤ q2
  · rcases h37_45 with ⟨rfl, hq2_45⟩
    have hprod37 : (List.map (fun x : ℕ × ℕ => match x with | (p, e) => p ^ e)
        ([(3, 3), (7, b), (23, c), (29, d), (31, e)] ++ [(37, e1)] ++ [(q2, e2), (q3, e3), (q4, e4)])).prod = n := by
      dsimp [n]
    rw [← hprod37] at hn_lt hweird hdef
    exact h37 ([(3, 3), (7, b), (23, c), (29, d), (31, e)] ++ [(37, e1)]) [(q2, e2), (q3, e3), (q4, e4)]
      ⟨by simp only [List.cons_append, List.nil_append, List.forall₂_cons, List.forall₂_nil_left_iff]
          refine ⟨⟨by decide, trivial, le_refl 3, fun _ => trivial⟩,
            ⟨by decide, trivial, hb, fun h => absurd h (by decide)⟩,
            ⟨by decide, trivial, hc, fun h => absurd h (by decide)⟩,
            ⟨by decide, trivial, hd, fun h => absurd h (by decide)⟩,
            ⟨by decide, trivial, he, fun h => absurd h (by decide)⟩,
            ⟨hq1_p, trivial, he1, fun h => absurd h (by decide)⟩, trivial⟩,
        ⟨hq2_45, by omega, hq2_p, hq2_odd, he2,
          hq3_lo, by omega, hq3_p, hq3_odd, he3,
          hq4_lo, by omega, hq4_p, hq4_odd, he4, trivial⟩, rfl⟩
      (by simpa [List.append_assoc] using hpw)
      hn_lt hweird hdef
  by_cases h43_45 : q1 = 43 ∧ 45 ≤ q2
  · rcases h43_45 with ⟨rfl, hq2_45⟩
    have hprod43 : (List.map (fun x : ℕ × ℕ => match x with | (p, e) => p ^ e)
        ([(3, 3), (7, b), (23, c), (29, d), (31, e)] ++ [(43, e1)] ++ [(q2, e2), (q3, e3), (q4, e4)])).prod = n := by
      dsimp [n]
    rw [← hprod43] at hn_lt hweird hdef
    exact h43 ([(3, 3), (7, b), (23, c), (29, d), (31, e)] ++ [(43, e1)]) [(q2, e2), (q3, e3), (q4, e4)]
      ⟨by simp only [List.cons_append, List.nil_append, List.forall₂_cons, List.forall₂_nil_left_iff]
          refine ⟨⟨by decide, trivial, le_refl 3, fun _ => trivial⟩,
            ⟨by decide, trivial, hb, fun h => absurd h (by decide)⟩,
            ⟨by decide, trivial, hc, fun h => absurd h (by decide)⟩,
            ⟨by decide, trivial, hd, fun h => absurd h (by decide)⟩,
            ⟨by decide, trivial, he, fun h => absurd h (by decide)⟩,
            ⟨hq1_p, trivial, he1, fun h => absurd h (by decide)⟩, trivial⟩,
        ⟨hq2_45, by omega, hq2_p, hq2_odd, he2,
          hq3_lo, by omega, hq3_p, hq3_odd, he3,
          hq4_lo, by omega, hq4_p, hq4_odd, he4, trivial⟩, rfl⟩
      (by simpa [List.append_assoc] using hpw)
      hn_lt hweird hdef
  have hq1_cases : (q1 = 37 ∧ (q2 = 41 ∨ q2 = 43)) ∨ (q1 = 41 ∧ 43 ≤ q2) ∨ (q1 = 47 ∧ 53 ≤ q2) := by
    rcases hq1_37_41_43_47 with rfl | rfl | rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      have hq2_lt : q2 ≤ 44 := by omega
      interval_cases q2 <;> first | exact absurd hq2_p (by decide) | omega
    · right; left; refine ⟨rfl, ?_⟩
      omega
    · exfalso
      have : 45 ≤ q2 := by
        by_contra hlt
        have hq2_le : q2 ≤ 44 := by omega
        interval_cases q2 <;> first | exact absurd hq2_p (by decide) | omega
      exact h43_45 ⟨rfl, this⟩
    · right; right; refine ⟨rfl, ?_⟩
      by_contra hlt
      have hq2_le : q2 ≤ 52 := by omega
      interval_cases q2 <;> first | exact absurd hq2_p (by decide) | omega
  have hn_eq : n = 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 * q4 ^ e4 := by
    dsimp [n]; simp [List.prod_cons]; ring
  rw [hn_eq] at hn_lt hweird hdef
  have hq3_odd' : q3 % 2 = 1 := Nat.odd_iff.mp hq3_odd
  have hq4_odd' : q4 % 2 = 1 := Nat.odd_iff.mp hq4_odd
  have hq4n3 : ¬ q4 ∣ 27 * 7 ^ b * 23 ^ c * 29 ^ d * 31 ^ e * q1 ^ e1 * q2 ^ e2 * q3 ^ e3 := by
    have h27 : ¬ q4 ∣ 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact Erdos470S276898H1.ndvd_pow hq4_p (by decide) (by omega)
    refine Erdos470S276898H1.ndvd_mul2 hq4_p (Erdos470S276898H1.ndvd_mul2 hq4_p
      (Erdos470S276898H1.ndvd_mul2 hq4_p (Erdos470S276898H1.ndvd_mul2 hq4_p
      (Erdos470S276898H1.ndvd_mul2 hq4_p (Erdos470S276898H1.ndvd_mul2 hq4_p
      (Erdos470S276898H1.ndvd_mul2 hq4_p h27
        (Erdos470S276898H1.ndvd_pow hq4_p (by decide) (by omega)))
        (Erdos470S276898H1.ndvd_pow hq4_p (by decide) (by omega)))
        (Erdos470S276898H1.ndvd_pow hq4_p (by decide) (by omega)))
        (Erdos470S276898H1.ndvd_pow hq4_p (by decide) (by omega)))
        (Erdos470S276898H1.ndvd_pow hq4_p hq1_p (by omega)))
        (Erdos470S276898H1.ndvd_pow hq4_p hq2_p (by omega)))
        (Erdos470S276898H1.ndvd_pow hq4_p hq3_p (by omega))
  exact Erdos470S276898H1.checkB_sound Erdos470S276898H1.checkB_ok
    hb (by omega) hc hd he hq1_p hq1_cases he1 hq2_p hq2_lo he2 hq3_p hq3_lo hq3_odd' he3
    hq4_p hq4_lo hq4_odd' hq4n3 he4 hn_lt hweird hdef
