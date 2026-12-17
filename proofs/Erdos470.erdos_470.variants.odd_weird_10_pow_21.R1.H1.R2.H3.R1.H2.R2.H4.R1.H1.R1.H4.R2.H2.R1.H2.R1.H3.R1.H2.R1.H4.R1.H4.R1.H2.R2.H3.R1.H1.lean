import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H3.R1
-- Credit: @dr-jun

private def sigmaPE (p e : ℕ) : ℕ :=
  (Finset.range (e + 1)).sum (fun i => p ^ i)

private lemma sigmaPE_zero (p : ℕ) : sigmaPE p 0 = 1 := by
  simp [sigmaPE]

private lemma sigmaPE_succ (p e : ℕ) : sigmaPE p (e + 1) = sigmaPE p e + p ^ (e + 1) := by
  simp [sigmaPE, Finset.sum_range_succ]

private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  rw [sigmaPE, Finset.sum_range_succ', pow_zero, add_comm]
  congr 1
  simp only [sigmaPE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => rw [sigmaPE_zero]; omega
  | succ k _ => rw [sigmaPE_succ]; omega

private lemma sigmaPE_ge_self (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  rw [sigmaPE]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self e))

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  simp [sigmaPE, Finset.sum_range_succ, pow_zero, pow_one, add_comm]

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) : p + 1 ≤ sigmaPE p e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [sigmaPE_succ_eq]
  have hpos := sigmaPE_pos p k
  nlinarith

private lemma sigmaPE_ge_pow_pred_mul_add_one {p e : ℕ} (he : 1 ≤ e) :
    p ^ (e - 1) * (p + 1) ≤ sigmaPE p e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  simp only [Nat.add_sub_cancel]
  rw [sigmaPE_succ]
  have hle := sigmaPE_ge_self p k
  calc p ^ k * (p + 1) = p ^ k + p ^ (k + 1) := by rw [pow_succ]; ring
    _ ≤ sigmaPE p k + p ^ (k + 1) := Nat.add_le_add_right hle _

private lemma sigmaPE_mul_sub (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) = p ^ (e + 1) - 1 := by
  induction e with
  | zero => simp [sigmaPE_zero]
  | succ k ih =>
    rw [sigmaPE_succ, add_mul, ih]
    have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp
    zify [hp, hpow, Nat.one_le_pow (k + 2) p hp]
    ring

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ e * p := by
  rw [sigmaPE_mul_sub p e (by omega), pow_succ]
  have hp1 : 1 ≤ p := by omega
  have hpow : 1 ≤ p ^ e * p := Nat.mul_pos (Nat.one_le_pow e p hp1) hp1
  omega

private lemma sigmaPE_mul_sub_lt_of_le {b p : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp2 : 2 ≤ p := le_trans hb hbp
  have hlt := sigmaPE_mul_sub_lt hp2 e
  have h1 : sigmaPE p e * (b - 1) * (p - 1) < (p ^ e * p) * (b - 1) := by
    calc sigmaPE p e * (b - 1) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (b - 1) := by ring
      _ < (p ^ e * p) * (b - 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have h2 : p * (b - 1) ≤ b * (p - 1) := by
    zify [show 1 ≤ b by omega, show 1 ≤ p by omega]
    nlinarith
  have h3 : (p ^ e * p) * (b - 1) ≤ (p ^ e * b) * (p - 1) := by
    calc (p ^ e * p) * (b - 1) = p ^ e * (p * (b - 1)) := by ring
      _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = (p ^ e * b) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h3)

private lemma sum_divisors_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  by_cases ha : a = 0
  · subst ha; simp [show b = 1 by simpa using hab]
  by_cases hb : b = 0
  · subst hb; simp [show a = 1 by simpa using hab]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp1) (Nat.dvd_of_mem_divisors hp2), hab0⟩
  · intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp2 with ⟨h2a, h2b⟩
    have hu1 : p1.1 ∣ a := Nat.dvd_of_mem_divisors h1a
    have hv1 : p1.2 ∣ b := Nat.dvd_of_mem_divisors h1b
    have hu2 : p2.1 ∣ a := Nat.dvd_of_mem_divisors h2a
    have hv2 : p2.2 ∣ b := Nat.dvd_of_mem_divisors h2b
    have hcop12 : Nat.Coprime p1.1 p2.2 := (hab.coprime_dvd_left hu1).coprime_dvd_right hv2
    have hcop21 : Nat.Coprime p2.1 p1.2 := (hab.coprime_dvd_left hu2).coprime_dvd_right hv1
    have hd1 : p1.1 ∣ p2.1 := hcop12.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
    have hd2 : p2.1 ∣ p1.1 := hcop21.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
    have hu : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
    have hpos : 0 < p2.1 := Nat.pos_of_mem_divisors h2a
    have hv : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [hu] at heq; exact heq)
    exact Prod.ext hu hv
  · intro d hd
    have hdvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hdvd
    exact ⟨(u, v), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, ha⟩, Nat.mem_divisors.mpr ⟨hv, hb⟩⟩, rfl⟩

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma coprime_prod_prime_pow {p : ℕ} (hp : p.Prime) {l : List (ℕ × ℕ)}
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, k) => q ^ k).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨q, k⟩
    obtain ⟨hq, hpq⟩ := hl (q, k) (List.mem_cons_self ..)
    have htl := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.prod_cons]
    refine Nat.Coprime.mul_right (Nat.Coprime.pow_right k ?_) htl
    exact (Nat.coprime_primes hp hq).mpr (by omega)

private lemma sum_divisors_eq_prod_sigmaPE (l : List (ℕ × ℕ)) :
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
      (l.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod := by
  induction l with
  | nil => intro _ _; simp
  | cons hd tl ih =>
    rcases hd with ⟨p, e⟩
    intro hprimes hpw
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      ih htl_primes hpw'.2]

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
  refine validIvs_mergeIvs ?_ ?_
  · intro iv hiv t ht1 ht2
    obtain ⟨T, hTS, hsum⟩ := h iv hiv t ht1 ht2
    exact ⟨T, Finset.Subset.trans hTS (Finset.subset_insert x S), hsum⟩
  · intro iv hiv t ht1 ht2
    obtain ⟨iv0, hiv0, rfl⟩ := List.mem_map.mp hiv
    have ht_sub : iv0.1 ≤ t - x ∧ t - x ≤ iv0.2 := by omega
    obtain ⟨T, hTS, hsum⟩ := h iv0 hiv0 (t - x) ht_sub.1 ht_sub.2
    have hxT : x ∉ T := fun hmem => hx (hTS hmem)
    refine ⟨insert x T, Finset.insert_subset_insert x hTS, ?_⟩
    rw [Finset.sum_insert hxT, hsum]
    omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs :
    ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro iv hiv t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hiv
    subst hiv
    have ht0 : t = 0 := by omega
    subst ht0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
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
    rw [h.1] at this
    cases this

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      A ⊆ B ∧
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, Finset.Subset.rfl, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE_zero, S]
    · simpa [sigmaPE_zero, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, _, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, Finset.subset_union_left, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum, sigmaPE_succ_eq]
      dsimp only [Sk, S]
      ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]
          omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]
          omega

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

private def baseList : List ℕ :=
  [8775, 5265, 2925, 2025, 1755, 1053, 975, 675, 585, 405, 351, 325, 225, 195, 135,
   117, 81, 75, 65, 45, 39, 27, 25, 15, 13, 9, 5, 3, 1]

private def baseCheckBool : Bool :=
  let ivs := subsetSumIvs baseList
  nodupBool baseList &&
  decide (baseList.sum = 26189) &&
  baseList.all (fun d => decide (26325 % d = 0) && decide (d < 26325)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (6 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 8) && decide (10 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (26177 ≤ iv.2))

private lemma baseCheck_ok : baseCheckBool = true := by decide +kernel

private lemma baseList_nodup : baseList.Nodup := by
  have h := baseCheck_ok
  simp only [baseCheckBool, Bool.and_eq_true] at h
  exact nodup_of_nodupBool h.1.1.1.1.1

private lemma baseList_sum_eq : ∑ d ∈ baseList.toFinset, d = 26189 := by
  have h := baseCheck_ok
  simp only [baseCheckBool, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [List.sum_toFinset _ baseList_nodup]
  exact h.1.1.1.1.2

private lemma baseList_dvd_lt : ∀ d ∈ baseList.toFinset, d ∣ 26325 ∧ d < 26325 := by
  have h := baseCheck_ok
  simp only [baseCheckBool, Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.1.1.1.2
  intro d hd
  rw [List.mem_toFinset] at hd
  have h1 := hall d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma no_large_prime_dvd_26325 :
    ∀ p : ℕ, p.Prime → 13 < p → ¬ p ∣ 26325 := by
  intro p hp h13 hd
  have h26325 : 26325 = 3 ^ 4 * (5 ^ 2 * 13) := by norm_num
  rw [h26325] at hd
  rcases hp.dvd_mul.mp hd with h3 | h513
  · have : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h3) |>.resolve_left hp.ne_one
    omega
  · rcases hp.dvd_mul.mp h513 with h5 | h13d
    · have : p = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h5) |>.resolve_left hp.ne_one
      omega
    · have : p = 13 := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13d |>.resolve_left hp.ne_one
      omega

private lemma baseList_cov_small :
    ∀ t : ℕ, (3 ≤ t ∧ t ≤ 6) ∨ (8 ≤ t ∧ t ≤ 10) ∨ (12 ≤ t ∧ t ≤ 26177) →
      ∃ T ⊆ baseList.toFinset, ∑ d ∈ T, d = t := by
  have h := baseCheck_ok
  simp only [baseCheckBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  have hval := validIvs_subsetSumIvs baseList baseList_nodup
  intro t ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨iv, hiv, hlo, hhi⟩ := h.1.1.2
    exact hval iv hiv t (le_trans hlo h1) (le_trans h2 hhi)
  · obtain ⟨iv, hiv, hlo, hhi⟩ := h.1.2
    exact hval iv hiv t (le_trans hlo h1) (le_trans h2 hhi)
  · obtain ⟨iv, hiv, hlo, hhi⟩ := h.2
    exact hval iv hiv t (le_trans hlo h1) (le_trans h2 hhi)

private lemma base_abstract :
    ∃ A0 : Finset ℕ,
      (∀ d ∈ A0, d ∣ 26325 ∧ d < 26325) ∧
      ∑ d ∈ A0, d = 26189 ∧
      (∀ q : ℕ, q.Prime → 13 < q → ∀ d ∈ A0, ¬ q ∣ d) ∧
      (∀ t : ℕ, (3 ≤ t ∧ t ≤ 6) ∨ (8 ≤ t ∧ t ≤ 10) ∨ (12 ≤ t ∧ t ≤ 26177) →
        ∃ T ⊆ A0, ∑ d ∈ T, d = t) := by
  refine ⟨baseList.toFinset, baseList_dvd_lt, baseList_sum_eq, ?_, baseList_cov_small⟩
  intro q hq hq13 d hd hqd
  exact no_large_prime_dvd_26325 q hq hq13 (dvd_trans hqd (baseList_dvd_lt d hd).1)

private lemma unpack_xs {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 4, true), (5, 2, true), (13, 1, true), (397, 1, false)] xs) :
    ∃ e4, 1 ≤ e4 ∧ xs = [(3, 4), (5, 2), (13, 1), (397, e4)] := by
  cases h with
  | cons h1 t1 => cases t1 with
    | cons h2 t2 => cases t2 with
      | cons h3 t3 => cases t3 with
        | cons h4 t4 => cases t4 with
          | nil =>
            dsimp only at h1 h2 h3 h4
            rcases h1 with ⟨_, hp1, _, he1⟩
            rcases h2 with ⟨_, hp2, _, he2⟩
            rcases h3 with ⟨_, hp3, _, he3⟩
            rcases h4 with ⟨_, hp4, he4, _⟩
            refine ⟨_, he4, ?_⟩
            have he1' : 4 = _ := he1 rfl
            have he2' : 2 = _ := he2 rfl
            have he3' : 1 = _ := he3 rfl
            refine congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_) rfl)))
            · exact Prod.ext hp1.symm he1'.symm
            · exact Prod.ext hp2.symm he2'.symm
            · exact Prod.ext hp3.symm he3'.symm
            · exact Prod.ext hp4.symm rfl

private lemma unpack_ys {ys : List (ℕ × ℕ)}
    (hfold : ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) 399)
    (hlen : ys.length = 3) :
    ∃ p5 e5 p6 e6 p7 e7,
      ys = [(p5, e5), (p6, e6), (p7, e7)] ∧
      399 ≤ p5 ∧ p5.Prime ∧ 1 ≤ e5 ∧
      p5 + 2 ≤ p6 ∧ p6.Prime ∧ 1 ≤ e6 ∧
      p6 + 2 ≤ p7 ∧ p7.Prime ∧ 1 ≤ e7 := by
  match ys with
  | [(p5, e5), (p6, e6), (p7, e7)] =>
    dsimp only [List.foldr] at hfold
    rcases hfold with ⟨hp5_lo, _, hp5, _, he5, hp6_lo, _, hp6, _, he6, hp7_lo, _, hp7, _, he7, _⟩
    exact ⟨p5, e5, p6, e6, p7, e7, rfl, hp5_lo, hp5, he5, hp6_lo, hp6, he6, hp7_lo, hp7, he7⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_nil, List.length_cons] at hlen
    omega

private lemma poly_p5_cap (k : ℕ) :
    52514 * 397 * (k + 46608) ^ 3 ≤ 2 * 26325 * 396 * (k + 46607) ^ 3 := by
  have h : 52514 * 397 * (k + 46608) ^ 3 +
      (1342 * k ^ 3 + 125095608 * k ^ 2 + 2915272140264 * k + 2341736960904) =
      2 * 26325 * 396 * (k + 46607) ^ 3 := by ring
  rw [← h]
  exact Nat.le_add_right _ _

private lemma poly_d2_p5_cap (k : ℕ) :
    10450286 * (k + 42426) ^ 3 ≤ 10451025 * (k + 42425) ^ 3 := by
  have h : 10450286 * (k + 42426) ^ 3 +
      (739 * k ^ 3 + 62705367 * k ^ 2 + 1330183693467 * k + 860384119689) =
      10451025 * (k + 42425) ^ 3 := by ring
  rw [← h]
  exact Nat.le_add_right _ _

private lemma poly_d2_lo_excl {p5 : ℕ} (hp5_lo : 14142 ≤ p5) (hp5_hi : p5 ≤ 26892) :
    10 ^ 21 * (739 * p5 - 10450286) ^ 2 ≤
      4 * 10451025 * p5 * (10450286 * (p5 + 1)) ^ 2 := by
  have hd : 10450286 ≤ 739 * p5 := by omega
  zify [hd]
  have hp5_lo' : (14142 : ℤ) ≤ p5 := by exact_mod_cast hp5_lo
  have hp5_hi' : (p5 : ℤ) ≤ 26892 := by exact_mod_cast hp5_hi
  have hid :
      (4 : ℤ) * 10451025 * p5 * (10450286 * ((p5 : ℤ) + 1)) ^ 2 -
        10 ^ 21 * (739 * (p5 : ℤ) - 10450286) ^ 2 =
      (1530915480887141949151743108800 : ℤ) +
        (1012762146713579305189209820400 : ℤ) * (26892 - p5) +
        (177796715407309351657079200 : ℤ) * (26892 - p5) * (p5 - 14142) +
        (4565362113496748163600 : ℤ) * (26892 - p5) * ((p5 - 14142) * (39642 - p5)) := by ring
  have hnonneg :
      (0 : ℤ) ≤
        (1530915480887141949151743108800 : ℤ) +
        (1012762146713579305189209820400 : ℤ) * (26892 - p5) +
        (177796715407309351657079200 : ℤ) * (26892 - p5) * (p5 - 14142) +
        (4565362113496748163600 : ℤ) * (26892 - p5) * ((p5 - 14142) * (39642 - p5)) := by
    have h1 : (0 : ℤ) ≤ 26892 - p5 := by linarith
    have h2 : (0 : ℤ) ≤ p5 - 14142 := by linarith
    have h3 : (0 : ℤ) ≤ 39642 - p5 := by linarith
    positivity
  linarith

private def u0 : ℕ := 10451025
private def H0 : ℕ := 10450286
private def B21 : ℕ := 10 ^ 21

private def chkOne (D5 H5 p6 : ℕ) : Bool :=
  if p6 % 7 == 0 || p6 % 11 == 0 || (p6 + 1) % 13 == 0 ||
     (p6 + 1) % 397 == 0 then true
  else
    let D := D5 * p6 - H5
    let N := H5 * (p6 + 1) - 1
    N % D != 0

private def stepOk (r D5 H5 b : ℕ) : Bool :=
  if r == 1 then chkOne D5 H5 (b + 1) && chkOne D5 H5 (b + 13)
  else if r == 2 then chkOne D5 H5 (b + 7) && chkOne D5 H5 (b + 13)
  else chkOne D5 H5 (b + 1) && chkOne D5 H5 (b + 7)

private def chkRangeGo (r D5 H5 : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | b, k + 1 => stepOk r D5 H5 b && chkRangeGo r D5 H5 (b + 30) k

private def chkRange (p5 lo30 nsteps : ℕ) : Bool :=
  let H5 := H0 * (p5 + 1)
  let D5 := u0 * p5 - H5
  chkRangeGo (p5 % 5) D5 H5 lo30 nsteps

private lemma chkRangeGo_ok {r D5 H5 : ℕ} :
    ∀ (m b k : ℕ), k < m → chkRangeGo r D5 H5 b m = true → stepOk r D5 H5 (b + 30 * k) = true
  | 0, _, _, hk, _ => by omega
  | _ + 1, b, 0, _, hok => by
    simp only [chkRangeGo, Bool.and_eq_true, mul_zero, add_zero] at hok ⊢
    exact hok.1
  | m + 1, b, k' + 1, hk, hok => by
    simp only [chkRangeGo, Bool.and_eq_true] at hok
    have ih := chkRangeGo_ok m (b + 30) k' (by omega) hok.2
    have heq : (b + 30) + 30 * k' = b + 30 * (k' + 1) := by ring
    rwa [heq] at ih

private def smallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

private lemma smallPrimes_bounds :
    smallPrimes.all (fun d => decide (2 ≤ d) && decide (d ≤ 199)) = true := by decide

private def p5Pass (p : ℕ) : Bool :=
  decide (26893 ≤ p) && decide (p ≤ 42424) &&
  !(smallPrimes.any (fun d => p % d == 0)) &&
  (p + 1) % 13 != 0 && (p + 1) % 397 != 0

private def popP5 (p : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Option (List (ℕ × ℕ × ℕ)) :=
  if p5Pass p then
    match ts with
    | t :: rest => if t.1 == p then some rest else none
    | [] => none
  else some ts

private def popStep (b : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Option (List (ℕ × ℕ × ℕ)) :=
  match popP5 (b + 1) ts with
  | none => none
  | some ts1 => match popP5 (b + 7) ts1 with
    | none => none
    | some ts2 => popP5 (b + 13) ts2

private def coverLoop : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, 0, _ => true
  | b, m + 1, ts =>
    match popStep b ts with
    | none => false
    | some rest => coverLoop (b + 30) m rest

private lemma popP5_mem {p : ℕ} {ts rest : List (ℕ × ℕ × ℕ)} (h : popP5 p ts = some rest) :
    (p5Pass p = true → ∃ l n, (p, l, n) ∈ ts) ∧ (∀ t ∈ rest, t ∈ ts) := by
  dsimp only [popP5] at h
  split_ifs at h with hp
  · cases ts with
    | nil => cases h
    | cons hd tl =>
      rcases hd with ⟨p', l, n⟩
      dsimp only at h
      by_cases heq : (p' == p)
      · rw [heq] at h
        cases h
        have hp' : p' = p := beq_iff_eq.mp heq
        subst hp'
        exact ⟨fun _ => ⟨l, n, List.mem_cons_self ..⟩, fun t ht => List.mem_cons_of_mem _ ht⟩
      · have heqf : (p' == p) = false := Bool.eq_false_iff.mpr heq
        rw [heqf] at h; cases h
  · cases h
    exact ⟨fun hp' => absurd hp' hp, fun t ht => ht⟩

private lemma popStep_mem {b : ℕ} {ts rest : List (ℕ × ℕ × ℕ)} (h : popStep b ts = some rest) :
    (∀ r ∈ ([1, 7, 13] : List ℕ), p5Pass (b + r) = true → ∃ l n, (b + r, l, n) ∈ ts) ∧
    (∀ t ∈ rest, t ∈ ts) := by
  dsimp only [popStep] at h
  cases h1 : popP5 (b + 1) ts with
  | none => rw [h1] at h; cases h
  | some ts1 =>
    rw [h1] at h; dsimp only at h
    cases h2 : popP5 (b + 7) ts1 with
    | none => rw [h2] at h; cases h
    | some ts2 =>
      rw [h2] at h; dsimp only at h
      obtain ⟨hp1, hs1⟩ := popP5_mem h1
      obtain ⟨hp2, hs2⟩ := popP5_mem h2
      obtain ⟨hp3, hs3⟩ := popP5_mem h
      refine ⟨?_, fun t ht => hs1 t (hs2 t (hs3 t ht))⟩
      intro r hr hpass
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hp1 hpass
      · obtain ⟨l, n, hmem⟩ := hp2 hpass; exact ⟨l, n, hs1 _ hmem⟩
      · obtain ⟨l, n, hmem⟩ := hp3 hpass; exact ⟨l, n, hs1 _ (hs2 _ hmem)⟩

private lemma coverLoop_mem :
    ∀ (m b : ℕ) (ts : List (ℕ × ℕ × ℕ)),
      coverLoop b m ts = true →
      ∀ k r, k < m → r ∈ ([1, 7, 13] : List ℕ) → p5Pass (b + 30 * k + r) = true →
        ∃ l n, (b + 30 * k + r, l, n) ∈ ts
  | 0, _, _, _, _, _, hk, _, _ => by omega
  | m + 1, b, ts, hcov, k, r, hk, hr, hpass => by
    dsimp only [coverLoop] at hcov
    cases hstep : popStep b ts with
    | none => rw [hstep] at hcov; cases hcov
    | some rest =>
      rw [hstep] at hcov
      obtain ⟨hcur, hsub⟩ := popStep_mem hstep
      cases k with
      | zero =>
        simp only [mul_zero, add_zero] at hpass ⊢
        exact hcur r hr hpass
      | succ k' =>
        have hpass' : p5Pass ((b + 30) + 30 * k' + r) = true := by
          have : (b + 30) + 30 * k' + r = b + 30 * (k' + 1) + r := by ring
          rwa [this]
        obtain ⟨l, n, hmem⟩ := coverLoop_mem m (b + 30) rest hcov k' r (by omega) hr hpass'
        have : (b + 30) + 30 * k' + r = b + 30 * (k' + 1) + r := by ring
        rw [this] at hmem
        exact ⟨l, n, hsub _ hmem⟩

private def validBounds (t : ℕ × ℕ × ℕ) : Bool :=
  let p5 := t.1
  let lo30 := t.2.1
  let nsteps := t.2.2
  let H5 := H0 * (p5 + 1)
  let D5 := u0 * p5 - H5
  let A2 := u0 * p5 * H5
  let B2p := u0 * p5 * (H5 - 1)
  let B2n := B21 * D5
  let loM1 := lo30 - 1
  let loOk :=
    decide (lo30 ≤ p5 + 2) ||
    decide (D5 * lo30 ≤ H5) ||
    (decide (1 ≤ lo30) && decide (H5 < D5 * loM1) &&
      decide (2 * A2 * loM1 + B2p ≤ B2n) &&
      decide (B21 * (D5 * loM1 - H5) ≤ u0 * p5 * loM1 * (H5 * (loM1 + 1) - 1)))
  let hi30 := lo30 + 30 * nsteps
  let hiOk1 := decide (H5 < D5 * hi30) && decide (H5 ≤ D5 * (hi30 + 1)) &&
    decide (H5 * (hi30 + 1) - 1 < (D5 * hi30 - H5) * (hi30 + 2))
  let hiOk2 := decide (H5 < D5 * hi30) && decide (B2n ≤ 2 * A2 * hi30 + B2p) &&
    decide (B21 * (D5 * hi30 - H5) ≤ u0 * p5 * hi30 * (H5 * (hi30 + 1) - 1))
  decide (26893 ≤ p5) && decide (p5 ≤ 42424) && decide (lo30 % 30 = 0) && loOk && (hiOk1 || hiOk2)

private lemma bounds_of_validBounds {p5 lo30 nsteps p6 : ℕ}
    (hvb : validBounds (p5, lo30, nsteps) = true)
    (hp5p6 : p5 + 2 ≤ p6)
    (hH5D5 : H0 * (p5 + 1) < (u0 * p5 - H0 * (p5 + 1)) * p6)
    (hleN : ((u0 * p5 - H0 * (p5 + 1)) * p6 - H0 * (p5 + 1)) * (p6 + 2) ≤ H0 * (p5 + 1) * (p6 + 1) - 1)
    (hsz : u0 * p5 * p6 * (H0 * (p5 + 1) * (p6 + 1) - 1) < B21 * ((u0 * p5 - H0 * (p5 + 1)) * p6 - H0 * (p5 + 1))) :
    lo30 % 30 = 0 ∧ lo30 ≤ p6 ∧ p6 < lo30 + 30 * nsteps := by
  dsimp only [validBounds] at hvb
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hvb
  rcases hvb with ⟨⟨⟨⟨_, _⟩, hmod⟩, hloOk⟩, hhiOk⟩
  refine ⟨hmod, ?_, ?_⟩
  · set H5 : ℕ := H0 * (p5 + 1)
    set D5 : ℕ := u0 * p5 - H5
    have hD5_pos : 0 < D5 := by
      rcases Nat.eq_zero_or_pos D5 with h0 | hpos
      · rw [h0, zero_mul] at hH5D5; omega
      · exact hpos
    by_contra hlt
    have hp6_lt : p6 < lo30 := Nat.lt_of_not_le hlt
    rcases hloOk with (h1 | h2) | ⟨⟨⟨_, hDlo⟩, hvert⟩, hqlo⟩
    · omega
    · have hmul : D5 * p6 < D5 * lo30 := Nat.mul_lt_mul_of_pos_left hp6_lt hD5_pos
      omega
    · set loM1 : ℕ := lo30 - 1
      have hp6_le : p6 ≤ loM1 := by omega
      have hH5_pos : 1 ≤ H5 := by dsimp [H5, H0]; omega
      have hprod_p6 : 1 ≤ H5 * (p6 + 1) := Nat.mul_pos hH5_pos (by omega)
      have hprod_lo : 1 ≤ H5 * (loM1 + 1) := Nat.mul_pos hH5_pos (by omega)
      have hDlo_le : H5 ≤ D5 * loM1 := le_of_lt hDlo
      have hsz_z : ((u0 * p5 * p6 * (H5 * (p6 + 1) - 1) : ℕ) : ℤ) <
          (B21 * (D5 * p6 - H5) : ℕ) := by exact_mod_cast hsz
      have hqlo_z : ((B21 * (D5 * loM1 - H5) : ℕ) : ℤ) ≤
          (u0 * p5 * loM1 * (H5 * (loM1 + 1) - 1) : ℕ) := by exact_mod_cast hqlo
      have hvert_z : ((2 * (u0 * p5 * H5) * loM1 + u0 * p5 * (H5 - 1) : ℕ) : ℤ) ≤
          (B21 * D5 : ℕ) := by exact_mod_cast hvert
      zify [hprod_p6, hprod_lo, le_of_lt hH5D5, hDlo_le, hH5_pos] at hsz_z hqlo_z hvert_z
      have hsub : (0 : ℤ) ≤ (loM1 : ℤ) - p6 := by omega
      have hdiff_le : (0 : ℤ) ≤ (B21 : ℤ) * D5 - (2 * (u0 * p5 * H5) * loM1 + u0 * p5 * (H5 - 1)) := by linarith
      have hqlo_diff : (0 : ℤ) ≤ (u0 : ℤ) * p5 * loM1 * (H5 * (loM1 + 1) - 1) - B21 * (D5 * loM1 - H5) := by linarith
      have hid :
          (u0 : ℤ) * p5 * p6 * (H5 * (p6 + 1) - 1) - B21 * (D5 * p6 - H5) =
          ((u0 : ℤ) * p5 * loM1 * (H5 * (loM1 + 1) - 1) - B21 * (D5 * loM1 - H5)) +
          ((B21 : ℤ) * D5 - (2 * (u0 * p5 * H5) * loM1 + u0 * p5 * (H5 - 1))) * ((loM1 : ℤ) - p6) +
          (u0 : ℤ) * p5 * H5 * ((loM1 : ℤ) - p6) ^ 2 := by ring
      have hsq : (0 : ℤ) ≤ (u0 : ℤ) * p5 * H5 * ((loM1 : ℤ) - p6) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (sq_nonneg _)
      have hmid : (0 : ℤ) ≤ ((B21 : ℤ) * D5 - (2 * (u0 * p5 * H5) * loM1 + u0 * p5 * (H5 - 1))) * ((loM1 : ℤ) - p6) :=
        mul_nonneg hdiff_le hsub
      linarith
  · set H5 : ℕ := H0 * (p5 + 1)
    set D5 : ℕ := u0 * p5 - H5
    set hi30 : ℕ := lo30 + 30 * nsteps
    by_contra hlt
    have hhi_le : hi30 ≤ p6 := Nat.le_of_not_lt hlt
    have hH5_pos : 1 ≤ H5 := by dsimp [H5, H0]; omega
    have hprod_p6 : 1 ≤ H5 * (p6 + 1) := Nat.mul_pos hH5_pos (by omega)
    rcases hhiOk with ⟨⟨hDhi, hderiv⟩, hq1hi⟩ | ⟨⟨hDhi, hvert⟩, hq2hi⟩
    · have hprod_hi : 1 ≤ H5 * (hi30 + 1) := Nat.mul_pos hH5_pos (by omega)
      have hleN_z : (((D5 * p6 - H5) * (p6 + 2) : ℕ) : ℤ) ≤ (H5 * (p6 + 1) - 1 : ℕ) := by
        exact_mod_cast hleN
      have hq1hi_z : ((H5 * (hi30 + 1) - 1 : ℕ) : ℤ) < ((D5 * hi30 - H5) * (hi30 + 2) : ℕ) := by
        exact_mod_cast hq1hi
      have hderiv_z : ((H5 : ℕ) : ℤ) ≤ (D5 * (hi30 + 1) : ℕ) := by exact_mod_cast hderiv
      zify [hprod_p6, hprod_hi, le_of_lt hH5D5, le_of_lt hDhi] at hleN_z hq1hi_z hderiv_z
      have hsub : (0 : ℤ) ≤ (p6 : ℤ) - hi30 := by omega
      have hpos1 : (0 : ℤ) < (D5 * hi30 - H5) * (hi30 + 2) - (H5 * (hi30 + 1) - 1) := by linarith
      have hlin : (0 : ℤ) ≤ 2 * (D5 : ℤ) * hi30 + 2 * D5 - 2 * H5 := by
        have : (0 : ℤ) ≤ (D5 : ℤ) * hi30 := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        linarith
      have hid :
          ((D5 : ℤ) * p6 - H5) * (p6 + 2) - (H5 * (p6 + 1) - 1) =
          ((D5 * hi30 - H5) * (hi30 + 2) - (H5 * (hi30 + 1) - 1)) +
          (2 * (D5 : ℤ) * hi30 + 2 * D5 - 2 * H5) * ((p6 : ℤ) - hi30) +
          (D5 : ℤ) * ((p6 : ℤ) - hi30) ^ 2 := by ring
      have hlin_mul : (0 : ℤ) ≤ (2 * (D5 : ℤ) * hi30 + 2 * D5 - 2 * H5) * ((p6 : ℤ) - hi30) :=
        mul_nonneg hlin hsub
      have hsq : (0 : ℤ) ≤ (D5 : ℤ) * ((p6 : ℤ) - hi30) ^ 2 :=
        mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _)
      linarith
    · have hprod_hi : 1 ≤ H5 * (hi30 + 1) := Nat.mul_pos hH5_pos (by omega)
      have hsz_z : ((u0 * p5 * p6 * (H5 * (p6 + 1) - 1) : ℕ) : ℤ) <
          (B21 * (D5 * p6 - H5) : ℕ) := by exact_mod_cast hsz
      have hq2hi_z : ((B21 * (D5 * hi30 - H5) : ℕ) : ℤ) ≤
          (u0 * p5 * hi30 * (H5 * (hi30 + 1) - 1) : ℕ) := by exact_mod_cast hq2hi
      have hvert_z : ((B21 * D5 : ℕ) : ℤ) ≤
          (2 * (u0 * p5 * H5) * hi30 + u0 * p5 * (H5 - 1) : ℕ) := by exact_mod_cast hvert
      zify [hprod_p6, hprod_hi, le_of_lt hH5D5, le_of_lt hDhi, hH5_pos] at hsz_z hq2hi_z hvert_z
      have hsub : (0 : ℤ) ≤ (p6 : ℤ) - hi30 := by omega
      have hdiff_ge : (0 : ℤ) ≤ (2 * (u0 * p5 * H5) * hi30 + u0 * p5 * (H5 - 1)) - B21 * D5 := by linarith
      have hq2_ge : (0 : ℤ) ≤ (u0 : ℤ) * p5 * hi30 * (H5 * (hi30 + 1) - 1) - B21 * (D5 * hi30 - H5) := by linarith
      have hid :
          (u0 : ℤ) * p5 * p6 * (H5 * (p6 + 1) - 1) - B21 * (D5 * p6 - H5) =
          ((u0 : ℤ) * p5 * hi30 * (H5 * (hi30 + 1) - 1) - B21 * (D5 * hi30 - H5)) +
          ((2 * (u0 * p5 * H5) * hi30 + u0 * p5 * (H5 - 1)) - B21 * D5) * ((p6 : ℤ) - hi30) +
          (u0 : ℤ) * p5 * H5 * ((p6 : ℤ) - hi30) ^ 2 := by ring
      have hmid : (0 : ℤ) ≤ ((2 * (u0 * p5 * H5) * hi30 + u0 * p5 * (H5 - 1)) - B21 * D5) * ((p6 : ℤ) - hi30) :=
        mul_nonneg hdiff_ge hsub
      have hsq : (0 : ℤ) ≤ (u0 : ℤ) * p5 * H5 * ((p6 : ℤ) - hi30) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)) (sq_nonneg _)
      linarith

private def triplesC0 : List (ℕ × ℕ × ℕ) :=
  [(26893, 59430, 8), (26947, 56700, 94), (26953, 56550, 99), (27031, 54990, 145), (27043, 54780, 151), (27061, 54510, 158), (27067, 54420, 161), (27073, 54330, 163), (27103, 53910, 175), (27127, 53610, 183), (27211, 52650, 208), (27241, 52350, 216), (27253, 52230, 219), (27271, 52050, 224), (27277, 51990, 225), (27283, 51930, 227), (27337, 51450, 239), (27361, 51240, 244), (27367, 51210, 244), (27397, 50940, 251), (27427, 50700, 257), (27457, 50490, 261), (27487, 50250, 267), (27541, 49860, 276), (27583, 49590, 282), (27631, 49260, 290), (27673, 48990, 295), (27691, 48900, 297), (27697, 48840, 299), (27733, 48630, 303), (27751, 48540, 305), (27763, 48450, 307), (27817, 48150, 313), (27823, 48120, 314), (27847, 47970, 317), (27883, 47790, 320), (27901, 47700, 322), (27943, 47460, 327), (27961, 47370, 329), (27967, 47340, 330), (27997, 47190, 332), (28051, 46920, 338)]

private lemma triplesC0_chk : triplesC0.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC0_bounds : triplesC0.all validBounds = true := by
  decide +kernel

private def triplesC1 : List (ℕ × ℕ × ℕ) :=
  [(28057, 46890, 338), (28081, 46770, 341), (28087, 46740, 341), (28111, 46650, 343), (28123, 46590, 344), (28201, 46230, 350), (28297, 45810, 358), (28351, 45570, 362), (28387, 45420, 365), (28393, 45420, 365), (28411, 45330, 367), (28447, 45180, 369), (28477, 45060, 371), (28513, 44940, 373), (28537, 44850, 374), (28591, 44640, 378), (28597, 44610, 379), (28603, 44580, 379), (28621, 44520, 380), (28627, 44490, 381), (28657, 44400, 382), (28663, 44370, 382), (28687, 44280, 384), (28711, 44190, 385), (28723, 44160, 386), (28753, 44040, 388), (28771, 43980, 389), (28813, 43830, 391)]

private lemma triplesC1_chk : triplesC1.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC1_bounds : triplesC1.all validBounds = true := by
  decide +kernel

private def triplesC2 : List (ℕ × ℕ × ℕ) :=
  [(28837, 43770, 391), (28843, 43740, 392), (28867, 43650, 394), (28921, 43470, 396), (28927, 43470, 396), (28933, 43440, 397), (29017, 43170, 400), (29023, 43170, 400), (29077, 42990, 403), (29101, 42900, 404), (29131, 42810, 406), (29137, 42810, 405), (29167, 42720, 407), (29173, 42690, 407), (29191, 42630, 408), (29221, 42540, 409), (29251, 42450, 411), (29287, 42360, 411), (29311, 42300, 412), (29347, 42180, 414), (29383, 42090, 415), (29401, 42030, 416), (29437, 41940, 417), (29443, 41910, 418), (29473, 41850, 418)]

private lemma triplesC2_chk : triplesC2.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC2_bounds : triplesC2.all validBounds = true := by
  decide +kernel

private def triplesC3 : List (ℕ × ℕ × ℕ) :=
  [(29527, 41700, 420), (29581, 41550, 422), (29611, 41460, 423), (29641, 41400, 423), (29671, 41310, 425), (29683, 41280, 425), (29761, 41100, 427), (29803, 40980, 428), (29833, 40920, 429), (29851, 40860, 430), (29863, 40830, 430), (29881, 40800, 430), (29917, 40710, 431), (29947, 40650, 432), (29983, 40560, 433), (30013, 40470, 434), (30091, 40320, 435), (30097, 40290, 436), (30103, 40290, 435), (30181, 40110, 437), (30187, 40080, 438), (30223, 40020, 438), (30241, 39960, 439), (30253, 39960, 439)]

private lemma triplesC3_chk : triplesC3.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC3_bounds : triplesC3.all validBounds = true := by
  decide +kernel

private def triplesC4 : List (ℕ × ℕ × ℕ) :=
  [(30271, 39900, 440), (30307, 39840, 440), (30313, 39810, 441), (30391, 39660, 442), (30403, 39630, 442), (30427, 39570, 443), (30493, 39450, 444), (30517, 39390, 444), (30553, 39330, 445), (30577, 39270, 445), (30631, 39150, 447), (30637, 39150, 446), (30643, 39150, 446), (30661, 39090, 447), (30697, 39030, 448), (30703, 39030, 447), (30727, 38970, 448), (30763, 38910, 448), (30781, 38880, 448), (30817, 38790, 450), (30841, 38760, 450), (30853, 38730, 450), (30871, 38700, 450)]

private lemma triplesC4_chk : triplesC4.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC4_bounds : triplesC4.all validBounds = true := by
  decide +kernel

private def triplesC5 : List (ℕ × ℕ × ℕ) :=
  [(30931, 38580, 451), (30937, 38580, 451), (31033, 38400, 453), (31051, 38370, 453), (31063, 38340, 453), (31081, 38310, 453), (31123, 38250, 453), (31153, 38190, 454), (31177, 38160, 454), (31183, 38130, 455), (31231, 38040, 455), (31237, 38040, 455), (31267, 37980, 456), (31321, 37890, 456), (31327, 37890, 456), (31333, 37890, 456), (31357, 37830, 457), (31387, 37800, 456), (31393, 37770, 457), (31477, 37650, 457), (31513, 37590, 458), (31531, 37560, 458), (31543, 37530, 458)]

private lemma triplesC5_chk : triplesC5.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC5_bounds : triplesC5.all validBounds = true := by
  decide +kernel

private def triplesC6 : List (ℕ × ℕ × ℕ) :=
  [(31567, 37500, 458), (31573, 37470, 459), (31627, 37410, 459), (31657, 37350, 459), (31663, 37350, 459), (31687, 37290, 460), (31723, 37260, 460), (31741, 37230, 460), (31873, 37020, 461), (31891, 36990, 461), (31957, 36900, 462), (31963, 36870, 462), (31981, 36870, 462), (32077, 36720, 463), (32143, 36630, 463), (32173, 36570, 464), (32191, 36540, 464), (32203, 36540, 463), (32233, 36480, 464), (32251, 36480, 463), (32257, 36450, 464), (32323, 36360, 465)]

private lemma triplesC6_chk : triplesC6.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC6_bounds : triplesC6.all validBounds = true := by
  decide +kernel

private def triplesC7 : List (ℕ × ℕ × ℕ) :=
  [(32341, 36330, 465), (32353, 36330, 464), (32371, 36300, 465), (32377, 36300, 464), (32401, 36270, 464), (32413, 36240, 465), (32443, 36210, 465), (32467, 36180, 465), (32491, 36150, 465), (32497, 36120, 466), (32503, 36120, 465), (32533, 36090, 465), (32563, 36030, 466), (32587, 36000, 466), (32611, 35970, 466), (32647, 35940, 466), (32653, 35940, 465), (32713, 35850, 466), (32797, 35730, 467), (32803, 35730, 467), (32833, 35700, 466), (32887, 35640, 466)]

private lemma triplesC7_chk : triplesC7.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC7_bounds : triplesC7.all validBounds = true := by
  decide +kernel

private def triplesC8 : List (ℕ × ℕ × ℕ) :=
  [(32911, 35610, 467), (32917, 35580, 467), (32971, 35520, 467), (32983, 35520, 467), (33013, 35460, 468), (33037, 35430, 468), (33073, 35400, 467), (33091, 35370, 468), (33151, 35310, 468), (33181, 35280, 467), (33211, 35250, 467), (33223, 35220, 468), (33247, 35190, 468), (33301, 35130, 468), (33343, 35070, 469), (33391, 35040, 468), (33403, 35010, 468), (33427, 34980, 469), (33457, 34950, 468), (33493, 34920, 468), (33547, 34860, 468), (33577, 34830, 468)]

private lemma triplesC8_chk : triplesC8.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC8_bounds : triplesC8.all validBounds = true := by
  decide +kernel

private def triplesC9 : List (ℕ × ℕ × ℕ) :=
  [(33601, 34800, 468), (33613, 34770, 469), (33637, 34740, 469), (33703, 34680, 469), (33751, 34620, 469), (33757, 34620, 469), (33811, 34560, 469), (33871, 34500, 469), (33931, 34440, 469), (33937, 34440, 469), (33961, 34410, 469), (33967, 34410, 469), (33997, 34380, 469), (34057, 34320, 469), (34123, 34230, 469), (34147, 34230, 469), (34171, 34200, 469), (34183, 34170, 469), (34213, 34200, 467), (34231, 34230, 466), (34261, 34260, 464), (34273, 34260, 463)]

private lemma triplesC9_chk : triplesC9.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC9_bounds : triplesC9.all validBounds = true := by
  decide +kernel

private def triplesC10 : List (ℕ × ℕ × ℕ) :=
  [(34297, 34290, 462), (34303, 34290, 461), (34327, 34320, 460), (34351, 34350, 458), (34381, 34380, 456), (34471, 34470, 450), (34483, 34470, 450), (34513, 34500, 448), (34537, 34530, 446), (34543, 34530, 446), (34591, 34590, 442), (34603, 34590, 442), (34651, 34650, 438), (34687, 34680, 436), (34693, 34680, 436), (34747, 34740, 432), (34807, 34800, 428), (34843, 34830, 426), (34897, 34890, 423), (34963, 34950, 419), (34981, 34980, 417), (35023, 35010, 415), (35053, 35040, 413)]

private lemma triplesC10_chk : triplesC10.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC10_bounds : triplesC10.all validBounds = true := by
  decide +kernel

private def triplesC11 : List (ℕ × ℕ × ℕ) :=
  [(35083, 35070, 411), (35107, 35100, 409), (35221, 35220, 402), (35227, 35220, 402), (35251, 35250, 400), (35257, 35250, 400), (35311, 35310, 396), (35317, 35310, 396), (35323, 35310, 396), (35353, 35340, 394), (35401, 35400, 390), (35407, 35400, 390), (35461, 35460, 387), (35491, 35490, 385), (35521, 35520, 383), (35527, 35520, 383), (35533, 35520, 382), (35617, 35610, 377), (35677, 35670, 373), (35731, 35730, 370), (35797, 35790, 366), (35803, 35790, 366), (35851, 35850, 362), (35863, 35850, 362), (35911, 35910, 359), (35923, 35910, 358), (35977, 35970, 355)]

private lemma triplesC11_chk : triplesC11.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC11_bounds : triplesC11.all validBounds = true := by
  decide +kernel

private def triplesC12 : List (ℕ × ℕ × ℕ) :=
  [(36007, 36000, 353), (36013, 36000, 353), (36037, 36030, 351), (36067, 36060, 349), (36073, 36060, 349), (36097, 36090, 347), (36151, 36150, 344), (36187, 36180, 342), (36241, 36240, 339), (36277, 36270, 337), (36307, 36300, 335), (36313, 36300, 335), (36343, 36330, 333), (36433, 36420, 327), (36457, 36450, 326), (36493, 36480, 324), (36541, 36540, 320), (36571, 36570, 319), (36583, 36570, 318), (36637, 36630, 315), (36643, 36630, 315), (36691, 36690, 311), (36697, 36690, 311), (36721, 36720, 310), (36781, 36780, 306), (36787, 36780, 306), (36793, 36780, 306), (36847, 36840, 302), (36871, 36870, 301), (36877, 36870, 301), (36901, 36900, 299), (36913, 36900, 299)]

private lemma triplesC12_chk : triplesC12.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC12_bounds : triplesC12.all validBounds = true := by
  decide +kernel

private def triplesC13 : List (ℕ × ℕ × ℕ) :=
  [(36931, 36930, 297), (36943, 36930, 297), (36973, 36960, 295), (37003, 36990, 293), (37021, 37020, 292), (37057, 37050, 290), (37087, 37080, 288), (37117, 37110, 287), (37123, 37110, 286), (37171, 37170, 283), (37201, 37200, 281), (37243, 37230, 279), (37273, 37260, 278), (37321, 37320, 274), (37357, 37350, 273), (37363, 37350, 272), (37423, 37410, 269), (37441, 37440, 267), (37447, 37440, 267), (37483, 37470, 265), (37501, 37500, 264), (37507, 37500, 264), (37537, 37530, 262), (37561, 37560, 260), (37567, 37560, 260), (37573, 37560, 260), (37591, 37590, 259), (37633, 37620, 257), (37657, 37650, 255), (37663, 37650, 255), (37693, 37680, 253), (37717, 37710, 252), (37747, 37740, 250), (37783, 37770, 248), (37813, 37800, 246), (37831, 37830, 245), (37861, 37860, 243), (37897, 37890, 241), (37951, 37950, 238)]

private lemma triplesC13_chk : triplesC13.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC13_bounds : triplesC13.all validBounds = true := by
  decide +kernel

private def triplesC14 : List (ℕ × ℕ × ℕ) :=
  [(37957, 37950, 238), (37963, 37950, 238), (37987, 37980, 236), (37993, 37980, 236), (38047, 38040, 233), (38053, 38040, 233), (38083, 38070, 231), (38113, 38100, 229), (38197, 38190, 224), (38281, 38280, 220), (38287, 38280, 219), (38317, 38310, 218), (38371, 38370, 214), (38377, 38370, 214), (38431, 38430, 211), (38461, 38460, 209), (38593, 38580, 202), (38611, 38610, 201), (38653, 38640, 199), (38671, 38670, 198), (38677, 38670, 198), (38707, 38700, 196), (38737, 38730, 194), (38767, 38760, 193), (38803, 38790, 191), (38821, 38820, 189), (38833, 38820, 189), (38851, 38850, 188), (38917, 38910, 184), (38923, 38910, 184), (38953, 38940, 183), (38971, 38970, 181), (38977, 38970, 181), (39043, 39030, 178), (39097, 39090, 174), (39133, 39120, 173), (39157, 39150, 171), (39163, 39150, 171), (39217, 39210, 168), (39241, 39240, 166), (39301, 39300, 163), (39313, 39300, 163), (39343, 39330, 161), (39367, 39360, 160), (39373, 39360, 160), (39397, 39390, 158), (39451, 39450, 155), (39511, 39510, 152), (39541, 39540, 150), (39607, 39600, 147), (39631, 39630, 145), (39667, 39660, 144), (39703, 39690, 142), (39733, 39720, 140), (39841, 39840, 134), (39847, 39840, 134)]

private lemma triplesC14_chk : triplesC14.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC14_bounds : triplesC14.all validBounds = true := by
  decide +kernel

private def triplesC15 : List (ℕ × ℕ × ℕ) :=
  [(39877, 39870, 132), (39901, 39900, 131), (39937, 39930, 129), (40063, 40050, 123), (40087, 40080, 121), (40093, 40080, 121), (40111, 40110, 120), (40123, 40110, 119), (40153, 40140, 118), (40177, 40170, 116), (40213, 40200, 115), (40231, 40230, 113), (40237, 40230, 113), (40357, 40350, 107), (40387, 40380, 105), (40423, 40410, 104), (40471, 40470, 101), (40483, 40470, 100), (40531, 40530, 97), (40543, 40530, 97), (40591, 40590, 94), (40597, 40590, 94), (40627, 40620, 93), (40693, 40680, 89), (40771, 40770, 85), (40801, 40800, 83), (40813, 40800, 83), (40867, 40860, 80), (40903, 40890, 78), (40927, 40920, 77), (40933, 40920, 77), (40993, 40980, 74), (41011, 41010, 72), (41017, 41010, 72), (41023, 41010, 72), (41047, 41040, 71), (41077, 41070, 69), (41113, 41100, 68), (41143, 41130, 66), (41161, 41160, 65), (41203, 41190, 63), (41221, 41220, 62), (41227, 41220, 61), (41233, 41220, 61), (41257, 41250, 60), (41263, 41250, 60), (41281, 41280, 58), (41341, 41340, 55), (41413, 41400, 52), (41467, 41460, 49), (41491, 41490, 48), (41593, 41580, 43), (41611, 41610, 42), (41617, 41610, 41), (41641, 41640, 40), (41647, 41640, 40), (41737, 41730, 35), (41761, 41760, 34), (41851, 41850, 29), (41863, 41850, 29), (41887, 41880, 28), (41893, 41880, 28), (41941, 41940, 25), (41947, 41940, 25), (41953, 41940, 25), (41983, 41970, 23), (42013, 42000, 22), (42043, 42030, 20), (42061, 42060, 19), (42073, 42060, 19), (42157, 42150, 14), (42181, 42180, 13), (42187, 42180, 13), (42193, 42180, 12), (42283, 42270, 8), (42307, 42300, 7), (42331, 42330, 5), (42337, 42330, 5), (42373, 42360, 3), (42391, 42390, 2), (42397, 42390, 2), (42403, 42390, 2)]

private lemma triplesC15_chk : triplesC15.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  decide +kernel

private lemma triplesC15_bounds : triplesC15.all validBounds = true := by
  decide +kernel

private def allTriples : List (ℕ × ℕ × ℕ) :=
  triplesC0 ++ triplesC1 ++ triplesC2 ++ triplesC3 ++ triplesC4 ++ triplesC5 ++ triplesC6 ++ triplesC7 ++ triplesC8 ++ triplesC9 ++ triplesC10 ++ triplesC11 ++ triplesC12 ++ triplesC13 ++ triplesC14 ++ triplesC15

private lemma allTriples_cover_ok : coverLoop 26880 519 allTriples = true := by
  decide +kernel

private lemma allTriples_chk : allTriples.all (fun t => chkRange t.1 t.2.1 t.2.2) = true := by
  simp only [allTriples, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨triplesC0_chk, triplesC1_chk⟩, triplesC2_chk⟩, triplesC3_chk⟩, triplesC4_chk⟩, triplesC5_chk⟩, triplesC6_chk⟩, triplesC7_chk⟩, triplesC8_chk⟩, triplesC9_chk⟩, triplesC10_chk⟩, triplesC11_chk⟩, triplesC12_chk⟩, triplesC13_chk⟩, triplesC14_chk⟩, triplesC15_chk⟩

private lemma allTriples_bounds : allTriples.all validBounds = true := by
  simp only [allTriples, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨triplesC0_bounds, triplesC1_bounds⟩, triplesC2_bounds⟩, triplesC3_bounds⟩, triplesC4_bounds⟩, triplesC5_bounds⟩, triplesC6_bounds⟩, triplesC7_bounds⟩, triplesC8_bounds⟩, triplesC9_bounds⟩, triplesC10_bounds⟩, triplesC11_bounds⟩, triplesC12_bounds⟩, triplesC13_bounds⟩, triplesC14_bounds⟩, triplesC15_bounds⟩

private lemma delta2_e4_one_lin {p5 p6 p7 : ℕ}
    (hp397 : Nat.Prime 397) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6) (hp7 : Nat.Prime p7)
    (hp5_lo : 14142 ≤ p5) (hp6_lo : p5 + 2 ≤ p6) (hp7_lo : p6 + 2 ≤ p7)
    (hn_lt : u0 * p5 * p6 * p7 < B21)
    (heq_main : H0 * (p5 + 1) * (p6 + 1) * (p7 + 1) = u0 * p5 * p6 * p7 + 1)
    (hdef : ∀ d ∈ (u0 * p5 * p6 * p7).properDivisors, d.Deficient) : False := by
  have hp5_hi_42424 : p5 ≤ 42424 := by
    have h6_ineq : (p6 + 1) * p5 < (p5 + 1) * p6 := by nlinarith
    have h7_ineq : (p7 + 1) * p5 < (p5 + 1) * p7 := by nlinarith
    have h12 : ((p6 + 1) * p5) * ((p7 + 1) * p5) < ((p5 + 1) * p6) * ((p5 + 1) * p7) :=
      Nat.mul_lt_mul'' h6_ineq h7_ineq
    have h3 : u0 * p5 ^ 3 * (p6 * p7) < H0 * (p5 + 1) ^ 3 * (p6 * p7) := by
      calc u0 * p5 ^ 3 * (p6 * p7)
          < (u0 * p5 * p6 * p7 + 1) * p5 ^ 2 := by nlinarith
        _ = H0 * (p5 + 1) * (p6 + 1) * (p7 + 1) * p5 ^ 2 := by rw [← heq_main]
        _ = H0 * (p5 + 1) * (((p6 + 1) * p5) * ((p7 + 1) * p5)) := by ring
        _ < H0 * (p5 + 1) * (((p5 + 1) * p6) * ((p5 + 1) * p7)) :=
            Nat.mul_lt_mul_of_pos_left h12 (by dsimp [H0]; positivity)
        _ = H0 * (p5 + 1) ^ 3 * (p6 * p7) := by ring
    have h4 : u0 * p5 ^ 3 < H0 * (p5 + 1) ^ 3 :=
      Nat.lt_of_mul_lt_mul_right h3
    by_contra hgt
    have hge : 42425 ≤ p5 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
    have hcap := poly_d2_p5_cap k
    have hadd : k + 42425 + 1 = k + 42426 := by omega
    dsimp only [u0, H0] at h4
    rw [hadd] at h4
    exact not_lt_of_ge hcap h4
  set H5 : ℕ := H0 * (p5 + 1)
  set D5 : ℕ := u0 * p5 - H5
  have hD5_eq : D5 + H5 = u0 * p5 := by
    dsimp only [D5, H5, u0, H0]
    omega
  have hD5_val : D5 = 739 * p5 - 10450286 := by
    dsimp only [D5, H5, u0, H0]
    omega
  have hH5D5 : H5 < D5 * p6 := by
    set d6 : ℕ := u0 * p5 * p6
    have hd6_pos : 0 < d6 := Nat.mul_pos (Nat.mul_pos (by dsimp [u0]; omega) hp5.pos) hp6.pos
    have hd6_prop : d6 ∈ (u0 * p5 * p6 * p7).properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p7, rfl⟩, ?_⟩
      calc d6 = d6 * 1 := by ring
        _ < d6 * p7 := Nat.mul_lt_mul_of_pos_left (by omega) hd6_pos
        _ = u0 * p5 * p6 * p7 := rfl
    have hd6_def : ∑ d ∈ d6.divisors, d < 2 * d6 := by
      have hlt := hdef d6 hd6_prop
      change ∑ d ∈ d6.properDivisors, d < d6 at hlt
      have hsplit : ∑ d ∈ d6.divisors, d = (∑ d ∈ d6.properDivisors, d) + d6 := by
        rw [← Nat.insert_self_properDivisors hd6_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      omega
    let l6 : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (397, 1), (p5, 1), (p6, 1)]
    have hl6_prod : (l6.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = d6 := by
      simp only [l6, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one, d6, u0]
      ring
    have hl6_primes : ∀ x ∈ l6, x.1.Prime := by
      intro x hx
      simp only [l6, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact hp397
      · exact hp5
      · exact hp6
    have hl6_pw : l6.Pairwise (fun x y => x.1 < y.1) := by
      simp only [l6, List.pairwise_cons, List.mem_cons, List.mem_nil_iff,
        or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil]
      exact ⟨⟨by omega, by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩,
        ⟨by omega, by omega⟩,
        by omega, fun _ h => False.elim h, trivial⟩
    have hd6_sig : ∑ d ∈ d6.divisors, d = 2 * (H5 * (p6 + 1)) := by
      rw [← hl6_prod, sum_divisors_eq_prod_sigmaPE l6 hl6_primes hl6_pw]
      simp only [l6, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sigmaPE_one]
      have hc : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 397 1 = 2 * H0 := by decide
      calc sigmaPE 3 4 * (sigmaPE 5 2 * (sigmaPE 13 1 * (sigmaPE 397 1 * ((p5 + 1) * (p6 + 1)))))
          = (sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 397 1) * (p5 + 1) * (p6 + 1) := by ring
        _ = 2 * H0 * (p5 + 1) * (p6 + 1) := by rw [hc]
        _ = 2 * (H5 * (p6 + 1)) := by dsimp [H5]; ring
    rw [hd6_sig] at hd6_def
    have hdiv2 : H5 * (p6 + 1) < u0 * p5 * p6 := by omega
    nlinarith
  set D : ℕ := D5 * p6 - H5
  set N : ℕ := H5 * (p6 + 1) - 1
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hH5_pos : 1 ≤ H5 := by dsimp [H5, H0]; omega
  have hDp7 : D * p7 = N := by
    have h1 : H5 ≤ D5 * p6 := le_of_lt hH5D5
    have h2 : 1 ≤ H5 * (p6 + 1) := Nat.mul_pos hH5_pos (by omega)
    have heq_main' : H5 * (p6 + 1) * (p7 + 1) = u0 * p5 * p6 * p7 + 1 := by
      dsimp [H5]; exact heq_main
    have hD5_z : (D5 : ℤ) = (u0 : ℤ) * p5 - H5 := by
      have hcast : ((D5 + H5 : ℕ) : ℤ) = ((u0 * p5 : ℕ) : ℤ) := congrArg Nat.cast hD5_eq
      push_cast at hcast
      linarith
    dsimp only [D, N]
    zify [h1, h2]
    have heq_z : (H5 : ℤ) * (p6 + 1) * (p7 + 1) = u0 * p5 * p6 * p7 + 1 := by
      exact_mod_cast heq_main'
    rw [hD5_z]
    linarith
  have hleN : D * (p6 + 2) ≤ N := by
    rw [← hDp7]
    exact Nat.mul_le_mul_left D hp7_lo
  have hsz : u0 * p5 * p6 * N < B21 * D := by
    calc u0 * p5 * p6 * N = u0 * p5 * p6 * (D * p7) := by rw [hDp7]
      _ = (u0 * p5 * p6 * p7) * D := by ring
      _ < B21 * D := Nat.mul_lt_mul_of_pos_right hn_lt hD_pos
  have hp5_lo_26893 : 26893 ≤ p5 := by
    by_contra hlt
    have hp5_le2 : p5 ≤ 26892 := by omega
    have hpoly := poly_d2_lo_excl hp5_lo hp5_le2
    have hD_add : D + H5 = D5 * p6 := by dsimp [D]; omega
    have hDN_gt : H5 * (D + H5) < D5 * N := by
      have h1 : 1 ≤ H5 * (p6 + 1) := Nat.mul_pos hH5_pos (by omega)
      have hD5_pos : 0 < D5 := by dsimp [D5, H5, u0, H0]; omega
      have hH5_gt1 : 1 < H5 := by dsimp [H5, H0]; omega
      dsimp only [N]
      zify [h1]
      have hD_z : (D5 : ℤ) * p6 = D + H5 := by exact_mod_cast hD_add.symm
      have hprod_pos : (0 : ℤ) < ((H5 : ℤ) - 1) * D5 := by
        exact mul_pos (by omega) (by omega)
      have hid : (D5 : ℤ) * (H5 * (p6 + 1) - 1) - H5 * (D + H5) =
          H5 * (D5 * p6 - (D + H5)) + (H5 - 1) * D5 := by ring
      rw [hD_z] at hid
      linarith
    have hamgm : 4 * H5 * D ≤ (D + H5) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((D : ℤ) - H5)]
    have hmul_D5 : u0 * p5 * (D + H5) * (H5 * (D + H5)) < B21 * D5 ^ 2 * D := by
      have hD5_pos : 0 < D5 := by dsimp [D5, H5, u0, H0]; omega
      have huD5_pos : 0 < u0 * p5 * (D + H5) :=
        Nat.mul_pos (Nat.mul_pos (by dsimp [u0]; omega) hp5.pos) (by omega)
      calc u0 * p5 * (D + H5) * (H5 * (D + H5))
          < u0 * p5 * (D + H5) * (D5 * N) := Nat.mul_lt_mul_of_pos_left hDN_gt huD5_pos
        _ = D5 ^ 2 * (u0 * p5 * p6 * N) := by rw [hD_add]; ring
        _ < D5 ^ 2 * (B21 * D) := Nat.mul_lt_mul_of_pos_left hsz (pow_pos hD5_pos 2)
        _ = B21 * D5 ^ 2 * D := by ring
    have hmul_lo : 4 * u0 * p5 * H5 ^ 2 * D ≤ u0 * p5 * (D + H5) * (H5 * (D + H5)) := by
      calc 4 * u0 * p5 * H5 ^ 2 * D
          = u0 * p5 * H5 * (4 * H5 * D) := by ring
        _ ≤ u0 * p5 * H5 * (D + H5) ^ 2 := Nat.mul_le_mul_left _ hamgm
        _ = u0 * p5 * (D + H5) * (H5 * (D + H5)) := by ring
    have hlt_D : (4 * u0 * p5 * H5 ^ 2) * D < (B21 * D5 ^ 2) * D := lt_of_le_of_lt hmul_lo hmul_D5
    have hlt_fin : 4 * u0 * p5 * H5 ^ 2 < B21 * D5 ^ 2 := Nat.lt_of_mul_lt_mul_right hlt_D
    rw [hD5_val] at hlt_fin
    dsimp only [u0, H5, H0, B21] at hlt_fin
    exact not_lt_of_ge hpoly hlt_fin
  have hnot_dvd_succ : ∀ q : ℕ, 1 < q → q ∣ u0 →
      ¬ q ∣ (p5 + 1) ∧ ¬ q ∣ (p6 + 1) ∧ ¬ q ∣ (p7 + 1) := by
    intro q hq1 hqu
    have hbot : ∀ x : ℕ, q ∣ x → q ∣ u0 * p5 * p6 * p7 + 1 → False := by
      intro x _ hqsum
      have hqmul : q ∣ u0 * p5 * p6 * p7 :=
        dvd_trans hqu ⟨p5 * p6 * p7, by ring⟩
      have hqone : q ∣ 1 := (Nat.dvd_add_right hqmul).mp hqsum
      have : q ≤ 1 := Nat.le_of_dvd (by decide) hqone
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro hd
      exact hbot _ hd (heq_main ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd H0) (p6 + 1)) (p7 + 1))
    · intro hd
      exact hbot _ hd (heq_main ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd (H0 * (p5 + 1))) (p7 + 1))
    · intro hd
      exact hbot _ hd (heq_main ▸ dvd_mul_of_dvd_right hd (H0 * (p5 + 1) * (p6 + 1)))
  have hndvd3 := hnot_dvd_succ 3 (by decide) (by decide)
  have hndvd5 := hnot_dvd_succ 5 (by decide) (by decide)
  have hndvd13 := hnot_dvd_succ 13 (by decide) (by decide)
  have hndvd397 := hnot_dvd_succ 397 (by decide) (by decide)
  have hp5_mod13 : (p5 + 1) % 13 ≠ 0 := fun h => hndvd13.1 (Nat.dvd_of_mod_eq_zero h)
  have hp5_mod397 : (p5 + 1) % 397 ≠ 0 := fun h => hndvd397.1 (Nat.dvd_of_mod_eq_zero h)
  have hp6_mod13 : (p6 + 1) % 13 ≠ 0 := fun h => hndvd13.2.1 (Nat.dvd_of_mod_eq_zero h)
  have hp6_mod397 : (p6 + 1) % 397 ≠ 0 := fun h => hndvd397.2.1 (Nat.dvd_of_mod_eq_zero h)
  have hprime_ndvd : ∀ p q : ℕ, p.Prime → q.Prime → q < p → p % q ≠ 0 := by
    intro p q hp hq hqp hmod
    have hd := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hp).mp hd with h1 | heqp
    · exact hq.ne_one h1
    · omega
  have hp5_2 : p5 % 2 = 1 := by
    have := hprime_ndvd p5 2 hp5 (by decide) (by omega)
    omega
  have hp6_2 : p6 % 2 = 1 := by
    have := hprime_ndvd p6 2 hp6 (by decide) (by omega)
    omega
  have hp5_3 : p5 % 3 = 1 := by
    have hne0 := hprime_ndvd p5 3 hp5 (by decide) (by omega)
    have hne2 : (p5 + 1) % 3 ≠ 0 := fun h => hndvd3.1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp6_3 : p6 % 3 = 1 := by
    have hne0 := hprime_ndvd p6 3 hp6 (by decide) (by omega)
    have hne2 : (p6 + 1) % 3 ≠ 0 := fun h => hndvd3.2.1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp5_5 : p5 % 5 = 1 ∨ p5 % 5 = 2 ∨ p5 % 5 = 3 := by
    have hne0 := hprime_ndvd p5 5 hp5 (by decide) (by omega)
    have hne4 : (p5 + 1) % 5 ≠ 0 := fun h => hndvd5.1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp6_5 : p6 % 5 = 1 ∨ p6 % 5 = 2 ∨ p6 % 5 = 3 := by
    have hne0 := hprime_ndvd p6 5 hp6 (by decide) (by omega)
    have hne4 : (p6 + 1) % 5 ≠ 0 := fun h => hndvd5.2.1 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp7_5 : p7 % 5 ≠ 0 := hprime_ndvd p7 5 hp7 (by decide) (by omega)
  have hprod5_ne1 : ((p5 + 1) * (p6 + 1)) % 5 ≠ 1 := by
    intro h1
    have hmod5 := congrArg (· % 5) heq_main
    have h5u0 : u0 % 5 = 0 := by decide
    have h5H0 : H0 % 5 = 1 := by decide
    have hrhs5 : (u0 * p5 * p6 * p7 + 1) % 5 = 1 := by
      have hmul0 : u0 * p5 * p6 * p7 = u0 * (p5 * p6 * p7) := by ring
      rw [hmul0, Nat.add_mod, Nat.mul_mod u0, h5u0]
      simp
    have hlhs5 : (H0 * (p5 + 1) * (p6 + 1) * (p7 + 1)) % 5 = (p7 + 1) % 5 := by
      have hmul_assoc : H0 * (p5 + 1) * (p6 + 1) * (p7 + 1) =
          (H0 * ((p5 + 1) * (p6 + 1))) * (p7 + 1) := by ring
      rw [hmul_assoc, Nat.mul_mod (H0 * _), Nat.mul_mod H0, h5H0, h1]
      simp
    rw [hlhs5, hrhs5] at hmod5
    omega
  have hp5_30 : p5 % 30 = 1 ∨ p5 % 30 = 7 ∨ p5 % 30 = 13 := by omega
  have hp6_30 : p6 % 30 = 1 ∨ p6 % 30 = 7 ∨ p6 % 30 = 13 := by omega
  have hp6_7 : p6 % 7 ≠ 0 := hprime_ndvd p6 7 hp6 (by decide) (by omega)
  have hp6_11 : p6 % 11 ≠ 0 := hprime_ndvd p6 11 hp6 (by decide) (by omega)
  have hp5_small : smallPrimes.any (fun d => p5 % d == 0) = false := by
    by_contra htrue
    have htrue' : smallPrimes.any (fun d => p5 % d == 0) = true :=
      Bool.eq_true_of_not_eq_false htrue
    obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp htrue'
    have hbnd := List.all_eq_true.mp smallPrimes_bounds d hd_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbnd
    have hdvd : d ∣ p5 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd_mod)
    rcases (Nat.dvd_prime hp5).mp hdvd with h1 | heqp
    · omega
    · omega
  have hp5_pass : p5Pass p5 = true := by
    dsimp only [p5Pass]
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, decide_eq_true_eq]
    exact ⟨⟨⟨⟨hp5_lo_26893, hp5_hi_42424⟩, hp5_small⟩, hp5_mod13⟩, hp5_mod397⟩
  let k5 : ℕ := (p5 - 26880) / 30
  let r5 : ℕ := p5 % 30
  have hk5_lt : k5 < 519 := by dsimp [k5]; omega
  have hr5_mem : r5 ∈ ([1, 7, 13] : List ℕ) := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    exact hp5_30
  have hp5_decomp : 26880 + 30 * k5 + r5 = p5 := by dsimp [k5, r5]; omega
  have hp5_pass' : p5Pass (26880 + 30 * k5 + r5) = true := by rwa [hp5_decomp]
  obtain ⟨lo30, nsteps, hmem⟩ := coverLoop_mem 519 26880 allTriples allTriples_cover_ok
    k5 r5 hk5_lt hr5_mem hp5_pass'
  rw [hp5_decomp] at hmem
  have hvb : validBounds (p5, lo30, nsteps) = true :=
    List.all_eq_true.mp allTriples_bounds (p5, lo30, nsteps) hmem
  have hchk_r : chkRange p5 lo30 nsteps = true := by
    have h := List.all_eq_true.mp allTriples_chk (p5, lo30, nsteps) hmem
    dsimp only at h
    exact h
  obtain ⟨hlo_mod, hlo_le, hhi_lt⟩ := bounds_of_validBounds hvb hp6_lo hH5D5 hleN hsz
  let k6 : ℕ := (p6 - lo30) / 30
  have hk6_lt : k6 < nsteps := by dsimp [k6]; omega
  have hstep_ok : stepOk (p5 % 5) D5 H5 (lo30 + 30 * k6) = true :=
    chkRangeGo_ok nsteps lo30 k6 hk6_lt hchk_r
  have hchk_one : chkOne D5 H5 p6 = true := by
    dsimp only [stepOk] at hstep_ok
    rcases hp5_5 with hr1 | hr2 | hr3
    · have h1 : (p5 % 5 == 1) = true := beq_iff_eq.mpr hr1
      rw [h1] at hstep_ok
      simp only [ite_true, Bool.and_eq_true] at hstep_ok
      rcases hp6_30 with h6_1 | h6_7 | h6_13
      · have heq6 : lo30 + 30 * k6 + 1 = p6 := by dsimp [k6]; omega
        rw [← heq6]; exact hstep_ok.1
      · exfalso
        have hmod5p : p5 % 5 = 1 := hr1
        have hmod5q : p6 % 5 = 2 := by omega
        have hbad : ((p5 + 1) * (p6 + 1)) % 5 = 1 := by
          rw [Nat.mul_mod, Nat.add_mod p5, Nat.add_mod p6, hmod5p, hmod5q]
        exact hprod5_ne1 hbad
      · have heq6 : lo30 + 30 * k6 + 13 = p6 := by dsimp [k6]; omega
        rw [← heq6]; exact hstep_ok.2
    · have h1 : (p5 % 5 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h2 : (p5 % 5 == 2) = true := beq_iff_eq.mpr hr2
      rw [h1, h2] at hstep_ok
      simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte, Bool.and_eq_true] at hstep_ok
      rcases hp6_30 with h6_1 | h6_7 | h6_13
      · exfalso
        have hmod5p : p5 % 5 = 2 := hr2
        have hmod5q : p6 % 5 = 1 := by omega
        have hbad : ((p5 + 1) * (p6 + 1)) % 5 = 1 := by
          rw [Nat.mul_mod, Nat.add_mod p5, Nat.add_mod p6, hmod5p, hmod5q]
        exact hprod5_ne1 hbad
      · have heq6 : lo30 + 30 * k6 + 7 = p6 := by dsimp [k6]; omega
        rw [← heq6]; exact hstep_ok.1
      · have heq6 : lo30 + 30 * k6 + 13 = p6 := by dsimp [k6]; omega
        rw [← heq6]; exact hstep_ok.2
    · have h1 : (p5 % 5 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
      have h2 : (p5 % 5 == 2) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [h1, h2] at hstep_ok
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hstep_ok
      rcases hp6_30 with h6_1 | h6_7 | h6_13
      · have heq6 : lo30 + 30 * k6 + 1 = p6 := by dsimp [k6]; omega
        rw [← heq6]; exact hstep_ok.1
      · have heq6 : lo30 + 30 * k6 + 7 = p6 := by dsimp [k6]; omega
        rw [← heq6]; exact hstep_ok.2
      · exfalso
        have hmod5p : p5 % 5 = 3 := hr3
        have hmod5q : p6 % 5 = 3 := by omega
        have hbad : ((p5 + 1) * (p6 + 1)) % 5 = 1 := by
          rw [Nat.mul_mod, Nat.add_mod p5, Nat.add_mod p6, hmod5p, hmod5q]
        exact hprod5_ne1 hbad
  dsimp only [chkOne] at hchk_one
  have hflt : (p6 % 7 == 0 || p6 % 11 == 0 || (p6 + 1) % 13 == 0 || (p6 + 1) % 397 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    exact ⟨⟨⟨hp6_7, hp6_11⟩, hp6_mod13⟩, hp6_mod397⟩
  rw [hflt] at hchk_one
  simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hchk_one
  have hzero : (H5 * (p6 + 1) - 1) % (D5 * p6 - H5) = 0 := by
    change N % D = 0
    rw [← hDp7, Nat.mul_mod_right]
  exact hchk_one hzero

private lemma delta2_e4_one {p5 e5 p6 e6 p7 e7 : ℕ}
    (hp397 : Nat.Prime 397) (hp5 : Nat.Prime p5) (hp6 : Nat.Prime p6) (hp7 : Nat.Prime p7)
    (hp5_lo : 399 ≤ p5) (hp6_lo : p5 + 2 ≤ p6) (hp7_lo : p6 + 2 ≤ p7)
    (he5 : 1 ≤ e5) (he6 : 1 ≤ e6) (he7 : 1 ≤ e7)
    (hn_lt : u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < B21)
    (hsigma_eq : 2 * H0 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 =
      2 * (u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) + 2)
    (hdef : ∀ d ∈ (u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).properDivisors, d.Deficient) : False := by
  have hp6_lo' : 401 ≤ p6 := by omega
  have hp7_lo' : 403 ≤ p7 := by omega
  have hp5_lo_14142 : 14142 ≤ p5 := by
    set d5 : ℕ := u0 * p5 ^ e5
    have hd5_pos : 0 < d5 := by dsimp [d5, u0]; positivity
    have hd5_prop : d5 ∈ (u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨p6 ^ e6 * p7 ^ e7, by dsimp [d5]; ring⟩, ?_⟩
      have hgt1 : 1 < p6 ^ e6 * p7 ^ e7 := by
        have hp6_p : 401 ≤ p6 ^ e6 := le_trans hp6_lo' (Nat.le_self_pow (by omega) p6)
        have hp7_p : 403 ≤ p7 ^ e7 := le_trans hp7_lo' (Nat.le_self_pow (by omega) p7)
        have hmul_p := Nat.mul_le_mul hp6_p hp7_p
        omega
      calc d5 = d5 * 1 := by ring
        _ < d5 * (p6 ^ e6 * p7 ^ e7) := Nat.mul_lt_mul_of_pos_left hgt1 hd5_pos
        _ = u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by dsimp [d5]; ring
    have hd5_def : ∑ d ∈ d5.divisors, d < 2 * d5 := by
      have hlt := hdef d5 hd5_prop
      change ∑ d ∈ d5.properDivisors, d < d5 at hlt
      have hsplit : ∑ d ∈ d5.divisors, d = (∑ d ∈ d5.properDivisors, d) + d5 := by
        rw [← Nat.insert_self_properDivisors hd5_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      omega
    let l5 : List (ℕ × ℕ) := [(3, 4), (5, 2), (13, 1), (397, 1), (p5, e5)]
    have hl5_prod : (l5.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = d5 := by
      simp only [l5, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, d5, u0]
      ring
    have hl5_primes : ∀ x ∈ l5, x.1.Prime := by
      intro x hx
      simp only [l5, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · exact hp397
      · exact hp5
    have hl5_pw : l5.Pairwise (fun x y => x.1 < y.1) := by
      simp only [l5, List.pairwise_cons, List.mem_cons, List.mem_nil_iff,
        or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil]
      exact ⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by omega, by omega, by omega⟩,
        ⟨by omega, by omega⟩,
        by omega, fun _ h => False.elim h, trivial⟩
    have hd5_sig : ∑ d ∈ d5.divisors, d = 2 * (H0 * sigmaPE p5 e5) := by
      rw [← hl5_prod, sum_divisors_eq_prod_sigmaPE l5 hl5_primes hl5_pw]
      simp only [l5, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have hc : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 397 1 = 2 * H0 := by decide
      calc sigmaPE 3 4 * (sigmaPE 5 2 * (sigmaPE 13 1 * (sigmaPE 397 1 * sigmaPE p5 e5)))
          = (sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 * sigmaPE 397 1) * sigmaPE p5 e5 := by ring
        _ = 2 * H0 * sigmaPE p5 e5 := by rw [hc]
        _ = 2 * (H0 * sigmaPE p5 e5) := by ring
    rw [hd5_sig] at hd5_def
    have hdiv2 : H0 * sigmaPE p5 e5 < u0 * p5 ^ e5 := by omega
    have hle_sig := sigmaPE_ge_pow_pred_mul_add_one he5 (p := p5)
    have hpow_pred : p5 ^ e5 = p5 ^ (e5 - 1) * p5 := by
      conv_lhs => rw [show e5 = (e5 - 1) + 1 by omega, pow_succ]
    have hpow_pos : 0 < p5 ^ (e5 - 1) := pow_pos hp5.pos _
    have h1 : p5 ^ (e5 - 1) * (H0 * (p5 + 1)) < p5 ^ (e5 - 1) * (u0 * p5) := by
      calc p5 ^ (e5 - 1) * (H0 * (p5 + 1))
          = H0 * (p5 ^ (e5 - 1) * (p5 + 1)) := by ring
        _ ≤ H0 * sigmaPE p5 e5 := Nat.mul_le_mul_left H0 hle_sig
        _ < u0 * p5 ^ e5 := hdiv2
        _ = p5 ^ (e5 - 1) * (u0 * p5) := by rw [hpow_pred]; ring
    have h2 : H0 * (p5 + 1) < u0 * p5 := Nat.lt_of_mul_lt_mul_left h1
    dsimp only [H0, u0] at h2
    omega
  have hp6_lo2 : 14144 ≤ p6 := by omega
  have hp7_lo2 : 14146 ≤ p7 := by omega
  have he5_1 : e5 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ e5 := by omega
    have hmul : 10451025 * 14142 ^ 2 * 14144 * 14146 ≤ u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      have h1 : 14142 ^ 2 ≤ p5 ^ e5 :=
        le_trans (Nat.pow_le_pow_left hp5_lo_14142 2) (Nat.pow_le_pow_right hp5.pos hge2)
      have h2 : 14144 ≤ p6 ^ e6 := le_trans hp6_lo2 (Nat.le_self_pow (by omega) p6)
      have h3 : 14146 ≤ p7 ^ e7 := le_trans hp7_lo2 (Nat.le_self_pow (by omega) p7)
      dsimp only [u0]; gcongr
    have hbig : B21 < 10451025 * 14142 ^ 2 * 14144 * 14146 := by dsimp [B21]; norm_num
    omega
  have he6_1 : e6 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ e6 := by omega
    have hmul : 10451025 * 14142 * 14144 ^ 2 * 14146 ≤ u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      have h1 : 14142 ≤ p5 ^ e5 := le_trans hp5_lo_14142 (Nat.le_self_pow (by omega) p5)
      have h2 : 14144 ^ 2 ≤ p6 ^ e6 :=
        le_trans (Nat.pow_le_pow_left hp6_lo2 2) (Nat.pow_le_pow_right hp6.pos hge2)
      have h3 : 14146 ≤ p7 ^ e7 := le_trans hp7_lo2 (Nat.le_self_pow (by omega) p7)
      dsimp only [u0]; gcongr
    have hbig : B21 < 10451025 * 14142 * 14144 ^ 2 * 14146 := by dsimp [B21]; norm_num
    omega
  have he7_1 : e7 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ e7 := by omega
    have hmul : 10451025 * 14142 * 14144 * 14146 ^ 2 ≤ u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      have h1 : 14142 ≤ p5 ^ e5 := le_trans hp5_lo_14142 (Nat.le_self_pow (by omega) p5)
      have h2 : 14144 ≤ p6 ^ e6 := le_trans hp6_lo2 (Nat.le_self_pow (by omega) p6)
      have h3 : 14146 ^ 2 ≤ p7 ^ e7 :=
        le_trans (Nat.pow_le_pow_left hp7_lo2 2) (Nat.pow_le_pow_right hp7.pos hge2)
      dsimp only [u0]; gcongr
    have hbig : B21 < 10451025 * 14142 * 14144 * 14146 ^ 2 := by dsimp [B21]; norm_num
    omega
  subst he5_1 he6_1 he7_1
  simp only [pow_one, sigmaPE_one] at hn_lt hsigma_eq hdef
  have hmul_lhs : 2 * H0 * (p5 + 1) * (p6 + 1) * (p7 + 1) =
      2 * (H0 * (p5 + 1) * (p6 + 1) * (p7 + 1)) := by ring
  rw [hmul_lhs] at hsigma_eq
  have heq_main : H0 * (p5 + 1) * (p6 + 1) * (p7 + 1) = u0 * p5 * p6 * p7 + 1 := by omega
  exact delta2_e4_one_lin hp397 hp5 hp6 hp7 hp5_lo_14142 hp6_lo hp7_lo hn_lt heq_main hdef

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1.H1 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨_, _⟩ n hn_lt hn_weird hdef
  obtain ⟨e4, he4, rfl⟩ := unpack_xs hxs
  obtain ⟨p5, e5, p6, e6, p7, e7, rfl, hp5_lo, hp5, he5, hp6_lo, hp6, he6, hp7_lo, hp7, he7⟩ :=
    unpack_ys hys_fold hys_len
  have hp397 : Nat.Prime 397 := by norm_num
  have hp6_lo' : 401 ≤ p6 := by omega
  have hp7_lo' : 403 ≤ p7 := by omega
  set Q : ℕ := 397 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7
  have hQ_pos : 0 < Q := by positivity
  have hn_eq : n = 26325 * Q := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    dsimp only [Q]
    norm_num
    ring
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  obtain ⟨hAb_n, hNP_n⟩ := hn_weird
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hAb_n
  let l : List (ℕ × ℕ) :=
    [(3, 4), (5, 2), (13, 1), (397, e4), (p5, e5), (p6, e6), (p7, e7)]
  have hl_prod : (l.map fun (p, e) => p ^ e).prod = n := by
    rw [hn_eq]
    simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    dsimp only [Q]
    norm_num
    ring
  have hl_primes : ∀ x ∈ l, x.1.Prime := by
    intro x hx
    simp only [l, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact hp397
    · exact hp5
    · exact hp6
    · exact hp7
  have hl_pw : l.Pairwise (fun x y => x.1 < y.1) := by
    simp only [l, List.pairwise_cons, List.mem_cons, List.mem_nil_iff,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil]
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega⟩,
      by omega, fun _ h => False.elim h, trivial⟩
  set SQ : ℕ := sigmaPE 397 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7
  have hSQ_pos : 0 < SQ := by
    have := sigmaPE_pos 397 e4
    have := sigmaPE_pos p5 e5
    have := sigmaPE_pos p6 e6
    have := sigmaPE_pos p7 e7
    positivity
  have hsigma_n : ∑ d ∈ n.divisors, d = 52514 * SQ := by
    rw [← hl_prod, sum_divisors_eq_prod_sigmaPE l hl_primes hl_pw]
    simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hbase_sig : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 = 52514 := by decide
    calc sigmaPE 3 4 * (sigmaPE 5 2 * (sigmaPE 13 1 *
          (sigmaPE 397 e4 * (sigmaPE p5 e5 * (sigmaPE p6 e6 * sigmaPE p7 e7)))))
        = (sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1) * SQ := by dsimp [SQ]; ring
      _ = 52514 * SQ := by rw [hbase_sig]
  set Delta : ℕ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_even : 2 ∣ Delta := by
    refine ⟨26257 * SQ - n, ?_⟩
    dsimp only [Delta]
    rw [hsigma_n]
    omega
  by_cases hDelta4 : 4 ≤ Delta
  · have hp5_cap : p5 ≤ 46607 := by
      have h397_lt : sigmaPE 397 e4 * 396 < 397 ^ e4 * 397 := by
        rw [show (396 : ℕ) = 397 - 1 by rfl]
        exact sigmaPE_mul_sub_lt (p := 397) (by decide) e4
      have hp5_lt : sigmaPE p5 e5 * (p5 - 1) < p5 ^ e5 * p5 :=
        sigmaPE_mul_sub_lt (p := p5) hp5.two_le e5
      have hp6_lt : sigmaPE p6 e6 * (p5 - 1) < p6 ^ e6 * p5 :=
        sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e6
      have hp7_lt : sigmaPE p7 e7 * (p5 - 1) < p7 ^ e7 * p5 :=
        sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e7
      have hprod_lt : SQ * (396 * (p5 - 1) ^ 3) < Q * (397 * p5 ^ 3) := by
        have h12 : (sigmaPE 397 e4 * 396) * (sigmaPE p5 e5 * (p5 - 1)) <
            (397 ^ e4 * 397) * (p5 ^ e5 * p5) :=
          Nat.mul_lt_mul'' h397_lt hp5_lt
        have h34 : (sigmaPE p6 e6 * (p5 - 1)) * (sigmaPE p7 e7 * (p5 - 1)) <
            (p6 ^ e6 * p5) * (p7 ^ e7 * p5) :=
          Nat.mul_lt_mul'' hp6_lt hp7_lt
        have h1234 := Nat.mul_lt_mul'' h12 h34
        calc SQ * (396 * (p5 - 1) ^ 3)
            = ((sigmaPE 397 e4 * 396) * (sigmaPE p5 e5 * (p5 - 1))) *
              ((sigmaPE p6 e6 * (p5 - 1)) * (sigmaPE p7 e7 * (p5 - 1))) := by
                dsimp [SQ]; ring
          _ < ((397 ^ e4 * 397) * (p5 ^ e5 * p5)) *
              ((p6 ^ e6 * p5) * (p7 ^ e7 * p5)) := h1234
          _ = Q * (397 * p5 ^ 3) := by dsimp [Q]; ring
      have hAb' : 2 * 26325 * Q < 52514 * SQ := by
        rw [hsigma_n, hn_eq] at hAb
        calc 2 * 26325 * Q = 2 * (26325 * Q) := by ring
          _ < 52514 * SQ := hAb
      have hp5_sub_pos : 0 < p5 - 1 := by omega
      have hmul : (2 * 26325 * Q) * (396 * (p5 - 1) ^ 3) <
          52514 * (Q * (397 * p5 ^ 3)) := by
        calc (2 * 26325 * Q) * (396 * (p5 - 1) ^ 3)
            < (52514 * SQ) * (396 * (p5 - 1) ^ 3) :=
              Nat.mul_lt_mul_of_pos_right hAb' (Nat.mul_pos (by decide) (pow_pos hp5_sub_pos 3))
          _ = 52514 * (SQ * (396 * (p5 - 1) ^ 3)) := by ring
          _ < 52514 * (Q * (397 * p5 ^ 3)) := Nat.mul_lt_mul_of_pos_left hprod_lt (by omega)
      have hcancel : (2 * 26325 * 396 * (p5 - 1) ^ 3) * Q < (52514 * 397 * p5 ^ 3) * Q := by
        calc (2 * 26325 * 396 * (p5 - 1) ^ 3) * Q
            = (2 * 26325 * Q) * (396 * (p5 - 1) ^ 3) := by ring
          _ < 52514 * (Q * (397 * p5 ^ 3)) := hmul
          _ = (52514 * 397 * p5 ^ 3) * Q := by ring
      have hineq := Nat.lt_of_mul_lt_mul_right hcancel
      by_contra hgt
      have hge : 46608 ≤ p5 := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
      have hsub : k + 46608 - 1 = k + 46607 := by omega
      rw [hsub] at hineq
      have hle := poly_p5_cap k
      omega
    have h397_le : 397 ≤ 397 ^ e4 := Nat.le_self_pow (by omega) 397
    have hp5_le : 399 ≤ p5 ^ e5 := le_trans hp5_lo (Nat.le_self_pow (by omega) p5)
    have hp6_le : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
    have hp7_le : p7 ≤ p7 ^ e7 := Nat.le_self_pow (by omega) p7
    have hp6_cap : p6 ≤ 489704 := by
      have hmul : 26325 * 397 * 399 * (p6 * p6) ≤ n := by
        have h1 : 397 * 399 * (p6 * p7) ≤ Q := by
          calc 397 * 399 * (p6 * p7)
              = 397 * 399 * p6 * p7 := by ring
            _ ≤ 397 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by gcongr
            _ = Q := rfl
        have h2 : p6 * p6 ≤ p6 * p7 := Nat.mul_le_mul_left p6 (by omega)
        calc 26325 * 397 * 399 * (p6 * p6)
            = 26325 * (397 * 399 * (p6 * p6)) := by ring
          _ ≤ 26325 * (397 * 399 * (p6 * p7)) :=
              Nat.mul_le_mul_left 26325 (Nat.mul_le_mul_left (397 * 399) h2)
          _ ≤ 26325 * Q := Nat.mul_le_mul_left 26325 h1
          _ = n := hn_eq.symm
      by_contra hgt
      have hge : 489705 ≤ p6 := by omega
      have hsq : 489705 * 489705 ≤ p6 * p6 := Nat.mul_le_mul hge hge
      have h1 : 26325 * 397 * 399 * (489705 * 489705) ≤ n :=
        le_trans (Nat.mul_le_mul_left _ hsq) hmul
      have h2 : 10 ^ 21 < 26325 * 397 * 399 * (489705 * 489705) := by norm_num
      omega
    have hp7_cap : p7 ≤ 598031203 := by
      have hmul : 26325 * 397 * 399 * 401 * p7 ≤ n := by
        have hp6_pow : 401 ≤ p6 ^ e6 := le_trans hp6_lo' hp6_le
        have h1 : 397 * 399 * 401 * p7 ≤ Q := by
          dsimp only [Q]
          gcongr
        calc 26325 * 397 * 399 * 401 * p7
            = 26325 * (397 * 399 * 401 * p7) := by ring
          _ ≤ 26325 * Q := Nat.mul_le_mul_left 26325 h1
          _ = n := hn_eq.symm
      omega
    have hDelta_lt : Delta < 400 * Q := by
      have h397_lt : sigmaPE 397 e4 * 396 < 397 ^ e4 * 397 := by
        rw [show (396 : ℕ) = 397 - 1 by rfl]
        exact sigmaPE_mul_sub_lt (p := 397) (by decide) e4
      have hp5_lt : sigmaPE p5 e5 * 398 < p5 ^ e5 * 399 :=
        sigmaPE_mul_sub_lt_of_le (b := 399) (by omega) hp5_lo e5
      have hp6_lt : sigmaPE p6 e6 * 400 < p6 ^ e6 * 401 :=
        sigmaPE_mul_sub_lt_of_le (b := 401) (by omega) hp6_lo' e6
      have hp7_lt : sigmaPE p7 e7 * 402 < p7 ^ e7 * 403 :=
        sigmaPE_mul_sub_lt_of_le (b := 403) (by omega) hp7_lo' e7
      have h12 : (sigmaPE 397 e4 * 396) * (sigmaPE p5 e5 * 398) <
          (397 ^ e4 * 397) * (p5 ^ e5 * 399) := Nat.mul_lt_mul'' h397_lt hp5_lt
      have h34 : (sigmaPE p6 e6 * 400) * (sigmaPE p7 e7 * 402) <
          (p6 ^ e6 * 401) * (p7 ^ e7 * 403) := Nat.mul_lt_mul'' hp6_lt hp7_lt
      have h1234 := Nat.mul_lt_mul'' h12 h34
      have hSQ_lt : SQ * (396 * 398 * 400 * 402) < Q * (397 * 399 * 401 * 403) := by
        calc SQ * (396 * 398 * 400 * 402)
            = ((sigmaPE 397 e4 * 396) * (sigmaPE p5 e5 * 398)) *
              ((sigmaPE p6 e6 * 400) * (sigmaPE p7 e7 * 402)) := by dsimp [SQ]; ring
          _ < ((397 ^ e4 * 397) * (p5 ^ e5 * 399)) *
              ((p6 ^ e6 * 401) * (p7 ^ e7 * 403)) := h1234
          _ = Q * (397 * 399 * 401 * 403) := by dsimp [Q]; ring
      have hnum : 52514 * (397 * 399 * 401 * 403) <
          53050 * (396 * 398 * 400 * 402) := by norm_num
      have hmul1 : (52514 * SQ) * (396 * 398 * 400 * 402) <
          (52514 * Q) * (397 * 399 * 401 * 403) := by
        calc (52514 * SQ) * (396 * 398 * 400 * 402)
            = 52514 * (SQ * (396 * 398 * 400 * 402)) := by ring
          _ < 52514 * (Q * (397 * 399 * 401 * 403)) := Nat.mul_lt_mul_of_pos_left hSQ_lt (by omega)
          _ = (52514 * Q) * (397 * 399 * 401 * 403) := by ring
      have hmul2 : (52514 * Q) * (397 * 399 * 401 * 403) <
          (53050 * Q) * (396 * 398 * 400 * 402) := by
        calc (52514 * Q) * (397 * 399 * 401 * 403)
            = (52514 * (397 * 399 * 401 * 403)) * Q := by ring
          _ < (53050 * (396 * 398 * 400 * 402)) * Q := Nat.mul_lt_mul_of_pos_right hnum hQ_pos
          _ = (53050 * Q) * (396 * 398 * 400 * 402) := by ring
      have hsigma_lt : 52514 * SQ < 53050 * Q :=
        Nat.lt_of_mul_lt_mul_right (lt_trans hmul1 hmul2)
      dsimp only [Delta]
      rw [hsigma_n, hn_eq]
      omega
    obtain ⟨A0, hA0_el, hA0_sum, hA0_ndvd, hA0_cov⟩ := base_abstract
    have hA0_cov12 : ∀ t, 12 ≤ t → t ≤ (∑ d ∈ A0, d) - 12 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
      intro t ht1 ht2
      rw [hA0_sum] at ht2
      exact hA0_cov t (Or.inr (Or.inr ⟨ht1, ht2⟩))
    obtain ⟨B1, hB1_sub, hB1_el, hB1_sum, hB1_cov⟩ := cover_mul_prime_pow_sym (L := 12) (p := 397)
      (by decide) (by decide)
      (fun d hd => hA0_ndvd 397 hp397 (by decide) d hd)
      (by rw [hA0_sum]; decide) hA0_cov12 e4
    have hB1_cov12 : ∀ t, 12 ≤ t → t ≤ (∑ d ∈ B1, d) - 12 → ∃ T ⊆ B1, ∑ d ∈ T, d = t := by
      intro t ht1 ht2
      rw [hB1_sum] at ht2
      exact hB1_cov t ht1 ht2
    have hB1_sum_eq : ∑ d ∈ B1, d = 26189 * sigmaPE 397 e4 := by rw [hB1_sum, hA0_sum]
    have hB1_sum_ge : 26189 * 398 ≤ ∑ d ∈ B1, d := by
      rw [hB1_sum_eq]
      exact Nat.mul_le_mul_left 26189 (sigmaPE_ge_add_one he4)
    have hB1_ndvd_p5 : ∀ d ∈ B1, ¬ p5 ∣ d := by
      intro d hd hdvd
      obtain ⟨x, hx, j, _, rfl⟩ := hB1_el d hd
      rcases hp5.dvd_mul.mp hdvd with hpx | hp397j
      · exact hA0_ndvd p5 hp5 (by omega) x hx hpx
      · have := (Nat.dvd_prime hp397).mp (hp5.dvd_of_dvd_pow hp397j) |>.resolve_left hp5.ne_one
        omega
    have hB1_step : 2 * 12 + p5 * 12 ≤ (∑ d ∈ B1, d) + 1 := by omega
    obtain ⟨B2, hB2_sub, hB2_el, hB2_sum, hB2_cov⟩ := cover_mul_prime_pow_sym (L := 12) (p := p5)
      (by decide) hp5.two_le hB1_ndvd_p5
      hB1_step hB1_cov12 e5
    have hB2_cov12 : ∀ t, 12 ≤ t → t ≤ (∑ d ∈ B2, d) - 12 → ∃ T ⊆ B2, ∑ d ∈ T, d = t := by
      intro t ht1 ht2
      rw [hB2_sum] at ht2
      exact hB2_cov t ht1 ht2
    have hB2_sum_eq : ∑ d ∈ B2, d = 26189 * sigmaPE 397 e4 * sigmaPE p5 e5 := by
      rw [hB2_sum, hB1_sum_eq]
    have hB2_sum_ge : 26189 * 398 * 400 ≤ ∑ d ∈ B2, d := by
      rw [hB2_sum_eq]
      have h1 : 398 ≤ sigmaPE 397 e4 := sigmaPE_ge_add_one he4
      have h2 : 400 ≤ sigmaPE p5 e5 := le_trans (by omega) (sigmaPE_ge_add_one he5)
      nlinarith
    have hB2_ndvd_p6 : ∀ d ∈ B2, ¬ p6 ∣ d := by
      intro d hd hdvd
      obtain ⟨y, hy, j, _, rfl⟩ := hB2_el d hd
      rcases hp6.dvd_mul.mp hdvd with hpy | hp5j
      · obtain ⟨x, hx, j1, _, rfl⟩ := hB1_el y hy
        rcases hp6.dvd_mul.mp hpy with hpx | hp397j
        · exact hA0_ndvd p6 hp6 (by omega) x hx hpx
        · have := (Nat.dvd_prime hp397).mp (hp6.dvd_of_dvd_pow hp397j) |>.resolve_left hp6.ne_one
          omega
      · have := (Nat.dvd_prime hp5).mp (hp6.dvd_of_dvd_pow hp5j) |>.resolve_left hp6.ne_one
        omega
    have hB2_step : 2 * 12 + p6 * 12 ≤ (∑ d ∈ B2, d) + 1 := by omega
    obtain ⟨B3, hB3_sub, hB3_el, hB3_sum, hB3_cov⟩ := cover_mul_prime_pow_sym (L := 12) (p := p6)
      (by decide) hp6.two_le hB2_ndvd_p6
      hB2_step hB2_cov12 e6
    have hB3_cov12 : ∀ t, 12 ≤ t → t ≤ (∑ d ∈ B3, d) - 12 → ∃ T ⊆ B3, ∑ d ∈ T, d = t := by
      intro t ht1 ht2
      rw [hB3_sum] at ht2
      exact hB3_cov t ht1 ht2
    have hB3_sum_eq : ∑ d ∈ B3, d = 26189 * sigmaPE 397 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 := by
      rw [hB3_sum, hB2_sum_eq]
    have hB3_sum_ge : 26189 * 398 * 400 * 402 ≤ ∑ d ∈ B3, d := by
      rw [hB3_sum_eq]
      have h1 : 398 ≤ sigmaPE 397 e4 := sigmaPE_ge_add_one he4
      have h2 : 400 ≤ sigmaPE p5 e5 := le_trans (by omega) (sigmaPE_ge_add_one he5)
      have h3 : 402 ≤ sigmaPE p6 e6 := le_trans (by omega) (sigmaPE_ge_add_one he6)
      gcongr
    have hB3_ndvd_p7 : ∀ d ∈ B3, ¬ p7 ∣ d := by
      intro d hd hdvd
      obtain ⟨z, hz, j, _, rfl⟩ := hB3_el d hd
      rcases hp7.dvd_mul.mp hdvd with hpz | hp6j
      · obtain ⟨y, hy, j2, _, rfl⟩ := hB2_el z hz
        rcases hp7.dvd_mul.mp hpz with hpy | hp5j
        · obtain ⟨x, hx, j1, _, rfl⟩ := hB1_el y hy
          rcases hp7.dvd_mul.mp hpy with hpx | hp397j
          · exact hA0_ndvd p7 hp7 (by omega) x hx hpx
          · have := (Nat.dvd_prime hp397).mp (hp7.dvd_of_dvd_pow hp397j) |>.resolve_left hp7.ne_one
            omega
        · have := (Nat.dvd_prime hp5).mp (hp7.dvd_of_dvd_pow hp5j) |>.resolve_left hp7.ne_one
          omega
      · have := (Nat.dvd_prime hp6).mp (hp7.dvd_of_dvd_pow hp6j) |>.resolve_left hp7.ne_one
        omega
    have hB3_step : 2 * 12 + p7 * 12 ≤ (∑ d ∈ B3, d) + 1 := by omega
    obtain ⟨B4, hB4_sub, hB4_el, hB4_sum, hB4_cov⟩ := cover_mul_prime_pow_sym (L := 12) (p := p7)
      (by decide) hp7.two_le hB3_ndvd_p7
      hB3_step hB3_cov12 e7
    have hB4_sum_eq : ∑ d ∈ B4, d = 26189 * SQ := by
      rw [hB4_sum, hB3_sum_eq]; dsimp [SQ]; ring
    have hB4_prop : B4 ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨w, hw, j4, hj4, rfl⟩ := hB4_el d hd
      obtain ⟨z, hz, j3, hj3, rfl⟩ := hB3_el w hw
      obtain ⟨y, hy, j2, hj2, rfl⟩ := hB2_el z hz
      obtain ⟨x, hx, j1, hj1, rfl⟩ := hB1_el y hy
      obtain ⟨hxdvd, hxlt⟩ := hA0_el x hx
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [hn_eq]
        have h1 : 397 ^ j1 ∣ 397 ^ e4 := Nat.pow_dvd_pow 397 hj1
        have h2 : p5 ^ j2 ∣ p5 ^ e5 := Nat.pow_dvd_pow p5 hj2
        have h3 : p6 ^ j3 ∣ p6 ^ e6 := Nat.pow_dvd_pow p6 hj3
        have h4 : p7 ^ j4 ∣ p7 ^ e7 := Nat.pow_dvd_pow p7 hj4
        have hmul : x * 397 ^ j1 * p5 ^ j2 * p6 ^ j3 * p7 ^ j4 ∣ 26325 * (397 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by
          simp only [mul_assoc]
          exact mul_dvd_mul hxdvd (mul_dvd_mul h1 (mul_dvd_mul h2 (mul_dvd_mul h3 h4)))
        exact hmul
      · rw [hn_eq]
        have hpow_le : 397 ^ j1 * p5 ^ j2 * p6 ^ j3 * p7 ^ j4 ≤ Q := by
          dsimp [Q]
          have h1 : 397 ^ j1 ≤ 397 ^ e4 := Nat.pow_le_pow_right (by decide) hj1
          have h2 : p5 ^ j2 ≤ p5 ^ e5 := Nat.pow_le_pow_right hp5.pos hj2
          have h3 : p6 ^ j3 ≤ p6 ^ e6 := Nat.pow_le_pow_right hp6.pos hj3
          have h4 : p7 ^ j4 ≤ p7 ^ e7 := Nat.pow_le_pow_right hp7.pos hj4
          gcongr
        have hmul_pos : 0 < 397 ^ j1 * p5 ^ j2 * p6 ^ j3 * p7 ^ j4 := by positivity
        calc x * 397 ^ j1 * p5 ^ j2 * p6 ^ j3 * p7 ^ j4
            = x * (397 ^ j1 * p5 ^ j2 * p6 ^ j3 * p7 ^ j4) := by ring
          _ ≤ x * Q := Nat.mul_le_mul_left x hpow_le
          _ < 26325 * Q := Nat.mul_lt_mul_of_pos_right hxlt hQ_pos
    have hA0_sub_B4 : A0 ⊆ B4 :=
      Finset.Subset.trans hB1_sub (Finset.Subset.trans hB2_sub (Finset.Subset.trans hB3_sub hB4_sub))
    have hex_T : ∃ T ⊆ B4, ∑ d ∈ T, d = Delta := by
      by_cases hle10 : Delta ≤ 10
      · have hcase : (3 ≤ Delta ∧ Delta ≤ 6) ∨ (8 ≤ Delta ∧ Delta ≤ 10) := by omega
        obtain ⟨T, hTA0, hTs⟩ := hA0_cov Delta (Or.imp id (Or.inl) hcase)
        exact ⟨T, Finset.Subset.trans hTA0 hA0_sub_B4, hTs⟩
      · have hDelta12 : 12 ≤ Delta := by omega
        have hQ_le_SQ : Q ≤ SQ := by
          dsimp only [Q, SQ]
          have h1 := sigmaPE_ge_self 397 e4
          have h2 := sigmaPE_ge_self p5 e5
          have h3 := sigmaPE_ge_self p6 e6
          have h4 := sigmaPE_ge_self p7 e7
          gcongr
        have hDelta_hi : Delta ≤ (∑ d ∈ B4, d) - 12 := by
          rw [hB4_sum_eq]
          have : 400 * Q ≤ 26189 * SQ - 12 := by
            have h1 : 1 ≤ SQ := hSQ_pos
            omega
          omega
        rw [hB4_sum] at hDelta_hi
        exact hB4_cov Delta hDelta12 hDelta_hi
    obtain ⟨T, hTB4, hTsum⟩ := hex_T
    exact hNP_n (pseudoperfect_of_complement hn_pos hAb (Finset.Subset.trans hTB4 hB4_prop) hTsum)
  · have hDelta_pos : 0 < Delta := by dsimp [Delta]; omega
    have hDelta2 : Delta = 2 := by omega
    have he4_lt4 : e4 < 4 := by
      by_contra hge4
      have hge4' : 4 ≤ e4 := by omega
      have hmul : 26325 * 397 ^ 4 * 399 * 401 * 403 ≤ n := by
        rw [hn_eq]
        dsimp only [Q]
        have h1 : 397 ^ 4 ≤ 397 ^ e4 := Nat.pow_le_pow_right (by decide) hge4'
        have h2 : 399 ≤ p5 ^ e5 := le_trans hp5_lo (Nat.le_self_pow (by omega) p5)
        have h3 : 401 ≤ p6 ^ e6 := le_trans hp6_lo' (Nat.le_self_pow (by omega) p6)
        have h4 : 403 ≤ p7 ^ e7 := le_trans hp7_lo' (Nat.le_self_pow (by omega) p7)
        calc 26325 * 397 ^ 4 * 399 * 401 * 403
            = 26325 * (397 ^ 4 * 399 * 401 * 403) := by ring
          _ ≤ 26325 * (397 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) := by gcongr
      have hbig : 10 ^ 21 < 26325 * 397 ^ 4 * 399 * 401 * 403 := by norm_num
      omega
    have he4_ne2 : e4 ≠ 2 := by
      intro heq2
      subst heq2
      have hsig2 : sigmaPE 397 2 = 3 * 52669 := by decide
      have h3sig : 3 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsigma_n]
        refine ⟨52514 * (52669 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7), ?_⟩
        dsimp [SQ]; rw [hsig2]; ring
      have h3n : 3 ∣ 2 * n := by
        rw [hn_eq]
        exact ⟨2 * 8775 * Q, by ring⟩
      have h3d : 3 ∣ Delta := Nat.dvd_sub h3sig h3n
      rw [hDelta2] at h3d
      omega
    have he4_ne3 : e4 ≠ 3 := by
      intro heq3
      subst heq3
      have hsig3 : sigmaPE 397 3 = 5 * 12545756 := by decide
      have h5sig : 5 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsigma_n]
        refine ⟨52514 * (12545756 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7), ?_⟩
        dsimp [SQ]; rw [hsig3]; ring
      have h5n : 5 ∣ 2 * n := by
        rw [hn_eq]
        exact ⟨2 * 5265 * Q, by ring⟩
      have h5d : 5 ∣ Delta := Nat.dvd_sub h5sig h5n
      rw [hDelta2] at h5d
      omega
    have he4_1 : e4 = 1 := by omega
    have hsig1 : sigmaPE 397 1 = 398 := by decide
    have hn_eq1 : n = u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by
      rw [hn_eq]; dsimp only [Q, u0]; rw [he4_1, pow_one]; ring
    have hsigma_n1 : ∑ d ∈ n.divisors, d = 2 * H0 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 := by
      rw [hsigma_n]; dsimp only [SQ, H0]; rw [he4_1, hsig1]; ring
    have hsigma_eq1 : 2 * H0 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7 =
        2 * (u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7) + 2 := by
      dsimp only [Delta] at hDelta2
      rw [← hsigma_n1, ← hn_eq1]
      omega
    have hn_lt1 : u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 < B21 := by
      rw [← hn_eq1]; exact hn_lt
    have hdef1 : ∀ d ∈ (u0 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7).properDivisors, d.Deficient := by
      rw [← hn_eq1]; exact hdef
    exact delta2_e4_one hp397 hp5 hp6 hp7 hp5_lo hp6_lo hp7_lo he5 he6 he7 hn_lt1 hsigma_eq1 hdef1
