import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1

/-! Erdos 470 odd weird 10^21 subcase H1. -/


namespace Erdos470Boxes

private def Closes (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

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

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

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

/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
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
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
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
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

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




namespace BoxCur

private lemma tail_ratio_bound {q1 e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hq1 : 2 ≤ q1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1180 * (q1 - 1) * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * 1181 ^ e * q1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1181 * q1 * b2 * b3) := by
  have hA : sigmaPE 1181 e * 1180 < 1181 ^ e * 1181 :=
    sigmaPE_mul_sub_lt_of_le (b := 1181) (by decide) le_rfl e
  have hB : sigmaPE q1 a1 * (q1 - 1) < q1 ^ a1 * q1 :=
    sigmaPE_mul_sub_lt_of_le hq1 le_rfl a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1180 * (q1 - 1) * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE 1181 e * 1180) * (sigmaPE q1 a1 * (q1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1181 ^ e * 1181) * (q1 ^ a1 * q1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * 1181 ^ e * q1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1181 * q1 * b2 * b3) := by ring

private lemma p2_lt_B2 {q1 e a1 p2 a2 p3 a3 : ℕ}
    (hq1_ge : 1307 ≤ q1)
    (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1181 ^ e * q1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 2025 := by
  by_contra hge
  have hlt := tail_ratio_bound (q1 := q1) (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := 2025) (b3 := 2027) (by omega) (by decide) (by decide) (by omega) (by omega)
  have hconst : 2304 * 1181 * q1 * 2025 * 2027 ≤
      2 * (1180 * (q1 - 1) * (2025 - 1) * (2027 - 1)) * 1155 := by omega
  set n := 1155 * 1181 ^ e * q1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1180 * (q1 - 1) * (2025 - 1) * (2027 - 1)) * 1155) <
      (2 * n) * ((1180 * (q1 - 1) * (2025 - 1) * (2027 - 1)) * 1155) := by
    calc s * ((1180 * (q1 - 1) * (2025 - 1) * (2027 - 1)) * 1155)
        = s * (1180 * (q1 - 1) * (2025 - 1) * (2027 - 1)) * 1155 := by ring
      _ < n * (2304 * 1181 * q1 * 2025 * 2027) := hlt
      _ ≤ n * (2 * (1180 * (q1 - 1) * (2025 - 1) * (2027 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1180 * (q1 - 1) * (2025 - 1) * (2027 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p3_lt_B3 {q1 e a1 p2 a2 p3 a3 : ℕ}
    (hq1_ge : 1307 ≤ q1)
    (hq1_b3 : 2304 * 1181 * q1 * (q1 + 2) * 4465 ≤
      2 * (1180 * (q1 - 1) * (q1 + 1) * (4465 - 1)) * 1155)
    (hp2 : q1 + 2 ≤ p2)
    (hAb : 2 * (1155 * 1181 ^ e * q1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p3 < 4465 := by
  by_contra hge
  have hlt := tail_ratio_bound (q1 := q1) (e := e) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b2 := q1 + 2) (b3 := 4465) (by omega) (by omega) (by decide) hp2 (by omega)
  have hsub : q1 + 2 - 1 = q1 + 1 := by omega
  rw [hsub] at hlt
  set n := 1155 * 1181 ^ e * q1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1180 * (q1 - 1) * (q1 + 1) * (4465 - 1)) * 1155) <
      (2 * n) * ((1180 * (q1 - 1) * (q1 + 1) * (4465 - 1)) * 1155) := by
    calc s * ((1180 * (q1 - 1) * (q1 + 1) * (4465 - 1)) * 1155)
        = s * (1180 * (q1 - 1) * (q1 + 1) * (4465 - 1)) * 1155 := by ring
      _ < n * (2304 * 1181 * q1 * (q1 + 2) * 4465) := hlt
      _ ≤ n * (2 * (1180 * (q1 - 1) * (q1 + 1) * (4465 - 1)) * 1155) := Nat.mul_le_mul_left _ hq1_b3
      _ = (2 * n) * ((1180 * (q1 - 1) * (q1 + 1) * (4465 - 1)) * 1155) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma sigma_tail_lt_two {q1 p2 a2 p3 a3 : ℕ}
    (hq1_sq : (q1 + 2) * (q1 + 2) ≤ 2 * ((q1 + 1) * (q1 + 1)))
    (hp2 : q1 + 2 ≤ p2) (hp3 : q1 + 2 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * (q1 + 1) < p2 ^ a2 * (q1 + 2) := by
    simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := q1 + 2) (by omega) hp2 a2
  have hq3 : sigmaPE p3 a3 * (q1 + 1) < p3 ^ a3 * (q1 + 2) := by
    simpa [Nat.add_sub_cancel] using sigmaPE_mul_sub_lt_of_le (b := q1 + 2) (by omega) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * ((q1 + 1) * (q1 + 1)) <
      (p2 ^ a2 * p3 ^ a3) * ((q1 + 2) * (q1 + 2)) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * ((q1 + 1) * (q1 + 1))
        = (sigmaPE p2 a2 * (q1 + 1)) * (sigmaPE p3 a3 * (q1 + 1)) := by ring
      _ < (p2 ^ a2 * (q1 + 2)) * (p3 ^ a3 * (q1 + 2)) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * ((q1 + 2) * (q1 + 2)) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * ((q1 + 2) * (q1 + 2)) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * ((q1 + 1) * (q1 + 1)) := by
    calc (p2 ^ a2 * p3 ^ a3) * ((q1 + 2) * (q1 + 2))
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * ((q1 + 1) * (q1 + 1))) := Nat.mul_le_mul_left _ hq1_sq
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * ((q1 + 1) * (q1 + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private def baseOf (b11 b21 b12 : List ℕ) : ℕ → ℕ → List ℕ
  | 2, _ => b21
  | _, 2 => b12
  | _, _ => b11

private def checkPair (q1 : ℕ) (b11 b21 b12 : List ℕ) (e a : ℕ) : Bool :=
  let L := baseOf b11 b21 b12 e a
  let S := L.sum
  let d1 := 1155 * 1181 ^ e * q1 ^ a
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 2304 * sigmaPE 1181 e * sigmaPE q1 a) &&
  decide (1158 ≤ d1) &&
  decide (10000000 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 1158) && decide (S - 1158 ≤ iv.2)) &&
  (List.range 96).all (fun k =>
    let t := 6 + 12 * k
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma box_q1 (q1 : ℕ) (hq1_ge : 1307 ≤ q1) (hq1_odd : Odd q1)
    (hq1_b3 : 2304 * 1181 * q1 * (q1 + 2) * 4465 ≤
      2 * (1180 * (q1 - 1) * (q1 + 1) * (4465 - 1)) * 1155)
    (hq1_sq : (q1 + 2) * (q1 + 2) ≤ 2 * ((q1 + 1) * (q1 + 1)))
    (b11 b21 b12 : List ℕ)
    (hok11 : checkPair q1 b11 b21 b12 1 1 = true)
    (hok21 : checkPair q1 b11 b21 b12 2 1 = true)
    (hok12 : checkPair q1 b11 b21 b12 1 2 = true) :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(q1,1,false)] (q1 + 2) 2 (10^21) := by
  have hall_ok : [(1, 1), (2, 1), (1, 2)].all (fun p => checkPair q1 b11 b21 b12 p.1 p.2) = true := by
    simp only [List.all_cons, List.all_nil, hok11, hok21, hok12, Bool.and_self]
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', a1⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  rcases hA with ⟨_, rfl, he_lo, _⟩
  rcases hB with ⟨_, rfl, ha1_lo, _⟩
  change 1 ≤ e at he_lo
  change 1 ≤ a1 at ha1_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_lo, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 1155 * 1181 ^ e * q1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE 1181 e * (sigmaPE q1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 1181) e
    have h2 := pow_pos (by omega : 0 < q1) a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_lo : q1 + 4 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * 1181 ^ e * q1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1181 e * sigmaPE q1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp2_lt : p2 < 2025 := p2_lt_B2 hq1_ge hp23 hAb_raw
  have hp3_lt : p3 < 4465 := p3_lt_B3 hq1_ge hq1_b3 hp2_lo hAb_raw
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hq1_sq hp2_lo (by omega)
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hA_le_pow : 1181 ≤ 1181 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1181) he_lo
  have hB_le_pow : q1 ≤ q1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < q1) ha1_lo
  have he_le2 : e ≤ 2 := by
    by_contra hgt
    have hq3 : 1181 ^ 3 ≤ 1181 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1155 * 1181 ^ 3 * q1 * (q1 + 2) * (q1 + 4) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hq3)
        hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have hm : 1155 * 1181 ^ 3 * 1307 * 1309 * 1311 ≤ 1155 * 1181 ^ 3 * q1 * (q1 + 2) * (q1 + 4) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_ge) (by omega)) (by omega)
    have h2 : LIMIT ≤ 1155 * 1181 ^ 3 * 1307 * 1309 * 1311 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have ha1_le2 : a1 ≤ 2 := by
    by_contra hgt
    have hq3 : q1 ^ 3 ≤ q1 ^ a1 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 1155 * 1181 * q1 ^ 3 * (q1 + 2) * (q1 + 4) ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 hA_le_pow)
        hq3) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have hq3_lo : 1307 ^ 3 ≤ q1 ^ 3 := Nat.pow_le_pow_left hq1_ge 3
    have hm : 1155 * 1181 * 1307 ^ 3 * 1309 * 1311 ≤ 1155 * 1181 * q1 ^ 3 * (q1 + 2) * (q1 + 4) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq3_lo) (by omega)) (by omega)
    have h2 : LIMIT ≤ 1155 * 1181 * 1307 ^ 3 * 1309 * 1311 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hnot_both2 : ¬ (e = 2 ∧ a1 = 2) := by
    rintro ⟨he2, ha12⟩
    have h1 : 1155 * 1181 ^ 2 * q1 ^ 2 * (q1 + 2) * (q1 + 4) ≤ n := by
      rw [hn_eq, he2, ha12]
      exact Nat.mul_le_mul (Nat.mul_le_mul (le_refl (1155 * 1181 ^ 2 * q1 ^ 2))
        (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have hq2_lo : 1307 ^ 2 ≤ q1 ^ 2 := Nat.pow_le_pow_left hq1_ge 2
    have hm : 1155 * 1181 ^ 2 * 1307 ^ 2 * 1309 * 1311 ≤ 1155 * 1181 ^ 2 * q1 ^ 2 * (q1 + 2) * (q1 + 4) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq2_lo) (by omega)) (by omega)
    have h2 : LIMIT ≤ 1155 * 1181 ^ 2 * 1307 ^ 2 * 1309 * 1311 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1181))).mul
        (Odd.pow hq1_odd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have hck := List.all_eq_true.mp hall_ok (e, a1) hpair
  dsimp only [checkPair] at hck
  set L0 := baseOf b11 b21 b12 e a1
  set S0 := L0.sum
  set d1 := 1155 * 1181 ^ e * q1 ^ a1 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE 1181 e * sigmaPE q1 a1 := of_decide_eq_true hsig_b
  have hd1_ge : 1158 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 10000000 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 1158 ≤ t → t ≤ (∑ d ∈ A0, d) - 1158 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 1158 := of_decide_eq_true hcond.1
    have hhi : S0 - 1158 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → q1 + 2 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_lo
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 1158 ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 1158 + p2 * 1158 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hq1_ge hp2_lo; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 10000000 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 1158 + p3 * 1158 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hq1_ge hp3_lo; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p3 a3 = S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 1158 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · set k := (Δ - 6) / 12
      have hk_mem : k ∈ List.range 96 := List.mem_range.mpr (by clear * - hDel_big hDel_mod12; omega)
      have hDel_k : 6 + 12 * k = Δ := by dsimp only [k]; clear * - hDel_big hDel_mod12; omega
      have hck_k := List.all_eq_true.mp hsmall_all k hk_mem
      rw [hDel_k] at hck_k
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hck_k
      rw [Bool.and_eq_true] at hcond
      obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
      exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

private def b11_1307 : List ℕ :=
  [
   594273295, 356563977, 254688555, 162074535, 118854659, 84896185, 54024845, 50937711,
   32414907, 23153505, 16979237, 10804969, 7717835, 4630701, 1543567, 1509585,
   1364055, 503195, 454685, 301917, 272811, 215655, 194865, 137235,
   124005, 100639, 90937, 71885, 64955, 45745, 43131, 41335,
   38973, 27447, 24801, 19605, 17715, 14377, 12991, 9149,
   8267, 6535, 5905, 3921, 3543, 1307, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def b21_1307 : List ℕ :=
  [
   701836761395, 421102056837, 300787183455, 191410025835, 140367352279, 100262394485, 63803341945, 60157436691,
   38282005167, 27344289405, 20052478897, 12760668389, 9114763135, 5468857881, 1822952627, 1782819885,
   1610948955, 594273295, 536982985, 356563977, 322189791, 254688555, 230135565, 162074535,
   146449905, 118854659, 107396597, 84896185, 76711855, 54024845, 50937711, 48816635,
   46027113, 32414907, 29289981, 23153505, 20921415, 16979237, 15342371, 10804969,
   9763327, 7717835, 6973805, 4630701, 4184283, 1543567, 1509585, 1394761,
   1364055, 503195, 454685, 301917, 272811, 215655, 194865, 137235,
   124005, 100639, 90937, 71885, 64955, 45745, 43131, 41335,
   38973, 27447, 24801, 19605, 17715, 14377, 12991, 9149,
   8267, 6535, 5905, 3921, 3543, 1307, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def b12_1307 : List ℕ :=
  [
   776715196565, 466029117939, 332877941385, 211831417245, 155343039313, 110959313795, 70610472415, 66575588277,
   42366283449, 30261631035, 22191862759, 14122094483, 10087210345, 6052326207, 2017442069, 1973027595,
   1782819885, 657675865, 594273295, 394605519, 356563977, 281861085, 254688555, 179366145,
   162074535, 131535173, 118854659, 93953695, 84896185, 59788715, 56372217, 54024845,
   50937711, 35873229, 32414907, 25623735, 23153505, 18790739, 16979237, 11957743,
   10804969, 8541245, 7717835, 5124747, 4630701, 1708249, 1543567, 1509585,
   1364055, 503195, 454685, 301917, 272811, 215655, 194865, 137235,
   124005, 100639, 90937, 71885, 64955, 45745, 43131, 41335,
   38973, 27447, 24801, 19605, 17715, 14377, 12991, 9149,
   8267, 6535, 5905, 3921, 3543, 1307, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private lemma ok11_1307 : checkPair 1307 b11_1307 b21_1307 b12_1307 1 1 = true := by decide +kernel
private lemma ok21_1307 : checkPair 1307 b11_1307 b21_1307 b12_1307 2 1 = true := by decide +kernel
private lemma ok12_1307 : checkPair 1307 b11_1307 b21_1307 b12_1307 1 2 = true := by decide +kernel

private lemma box_1307 :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(1307,1,false)] 1309 2 (10^21) :=
  box_q1 1307 (by decide) (by decide) (by norm_num) (by norm_num)
    b11_1307 b21_1307 b12_1307 ok11_1307 ok21_1307 ok12_1307

private def b11_1319 : List ℕ :=
  [
   599729515, 359837709, 257026935, 163562595, 119945903, 85675645, 54520865, 51405387,
   32712519, 23366085, 17135129, 10904173, 7788695, 4673217, 1557739, 1523445,
   1364055, 507815, 454685, 304689, 272811, 217635, 194865, 138495,
   124005, 101563, 90937, 72545, 64955, 46165, 43527, 41335,
   38973, 27699, 24801, 19785, 17715, 14509, 12991, 9233,
   8267, 6595, 5905, 3957, 3543, 1319, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def b21_1319 : List ℕ :=
  [
   708280557215, 424968334329, 303548810235, 193167424695, 141656111443, 101182936745, 64389141565, 60709762047,
   38633484939, 27595346385, 20236587349, 12877828313, 9198448795, 5519069277, 1839689759, 1799188545,
   1610948955, 599729515, 536982985, 359837709, 322189791, 257026935, 230135565, 163562595,
   146449905, 119945903, 107396597, 85675645, 76711855, 54520865, 51405387, 48816635,
   46027113, 32712519, 29289981, 23366085, 20921415, 17135129, 15342371, 10904173,
   9763327, 7788695, 6973805, 4673217, 4184283, 1557739, 1523445, 1394761,
   1364055, 507815, 454685, 304689, 272811, 217635, 194865, 138495,
   124005, 101563, 90937, 72545, 64955, 46165, 43527, 41335,
   38973, 27699, 24801, 19785, 17715, 14509, 12991, 9233,
   8267, 6595, 5905, 3957, 3543, 1319, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def b12_1319 : List ℕ :=
  [
   791043230285, 474625938171, 339018527265, 215739062805, 158208646057, 113006175755, 71913020935, 67803705453,
   43147812561, 30819866115, 22601235151, 14382604187, 10273288705, 6163973223, 2054657741, 2009423955,
   1799188545, 669807985, 599729515, 401884791, 359837709, 287060565, 257026935, 182674905,
   163562595, 133961597, 119945903, 95686855, 85675645, 60891635, 57412113, 54520865,
   51405387, 36534981, 32712519, 26096415, 23366085, 19137371, 17135129, 12178327,
   10904173, 8698805, 7788695, 5219283, 4673217, 1739761, 1557739, 1523445,
   1364055, 507815, 454685, 304689, 272811, 217635, 194865, 138495,
   124005, 101563, 90937, 72545, 64955, 46165, 43527, 41335,
   38973, 27699, 24801, 19785, 17715, 14509, 12991, 9233,
   8267, 6595, 5905, 3957, 3543, 1319, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private lemma ok11_1319 : checkPair 1319 b11_1319 b21_1319 b12_1319 1 1 = true := by decide +kernel
private lemma ok21_1319 : checkPair 1319 b11_1319 b21_1319 b12_1319 2 1 = true := by decide +kernel
private lemma ok12_1319 : checkPair 1319 b11_1319 b21_1319 b12_1319 1 2 = true := by decide +kernel

private lemma box_1319 :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(1319,1,false)] 1321 2 (10^21) :=
  box_q1 1319 (by decide) (by decide) (by norm_num) (by norm_num)
    b11_1319 b21_1319 b12_1319 ok11_1319 ok21_1319 ok12_1319

private def b11_1321 : List ℕ :=
  [
   600638885, 360383331, 257416665, 163810605, 120127777, 85805555, 54603535, 51483333,
   32762121, 23401515, 17161111, 10920707, 7800505, 4680303, 1560101, 1525755,
   1364055, 508585, 454685, 305151, 272811, 217965, 194865, 138705,
   124005, 101717, 90937, 72655, 64955, 46235, 43593, 41335,
   38973, 27741, 24801, 19815, 17715, 14531, 12991, 9247,
   8267, 6605, 5905, 3963, 3543, 1321, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def b21_1321 : List ℕ :=
  [
   709354523185, 425612713911, 304009081365, 193460324505, 141870904637, 101336360455, 64486774835, 60801816273,
   38692064901, 27637189215, 20267272091, 12897354967, 9212396405, 5527437843, 1842479281, 1801916655,
   1610948955, 600638885, 536982985, 360383331, 322189791, 257416665, 230135565, 163810605,
   146449905, 120127777, 107396597, 85805555, 76711855, 54603535, 51483333, 48816635,
   46027113, 32762121, 29289981, 23401515, 20921415, 17161111, 15342371, 10920707,
   9763327, 7800505, 6973805, 4680303, 4184283, 1560101, 1525755, 1394761,
   1364055, 508585, 454685, 305151, 272811, 217965, 194865, 138705,
   124005, 101717, 90937, 72655, 64955, 46235, 43593, 41335,
   38973, 27741, 24801, 19815, 17715, 14531, 12991, 9247,
   8267, 6605, 5905, 3963, 3543, 1321, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def b12_1321 : List ℕ :=
  [
   793443967085, 476066380251, 340047414465, 216393809205, 158688793417, 113349138155, 72131269735, 68009482893,
   43278761841, 30913401315, 22669827631, 14426253947, 10304467105, 6182680263, 2060893421, 2015522355,
   1801916655, 671840785, 600638885, 403104471, 360383331, 287931765, 257416665, 183229305,
   163810605, 134368157, 120127777, 95977255, 85805555, 61076435, 57586353, 54603535,
   51483333, 36645861, 32762121, 26175615, 23401515, 19195451, 17161111, 12215287,
   10920707, 8725205, 7800505, 5235123, 4680303, 1745041, 1560101, 1525755,
   1364055, 508585, 454685, 305151, 272811, 217965, 194865, 138705,
   124005, 101717, 90937, 72655, 64955, 46235, 43593, 41335,
   38973, 27741, 24801, 19815, 17715, 14531, 12991, 9247,
   8267, 6605, 5905, 3963, 3543, 1321, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private lemma ok11_1321 : checkPair 1321 b11_1321 b21_1321 b12_1321 1 1 = true := by decide +kernel
private lemma ok21_1321 : checkPair 1321 b11_1321 b21_1321 b12_1321 2 1 = true := by decide +kernel
private lemma ok12_1321 : checkPair 1321 b11_1321 b21_1321 b12_1321 1 2 = true := by decide +kernel

private lemma box_1321 :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(1321,1,false)] 1323 2 (10^21) :=
  box_q1 1321 (by decide) (by decide) (by norm_num) (by norm_num)
    b11_1321 b21_1321 b12_1321 ok11_1321 ok21_1321 ok12_1321

private def b11_1327 : List ℕ :=
  [
   603366995, 362020197, 258585855, 164554635, 120673399, 86195285, 54851545, 51717171,
   32910927, 23507805, 17239057, 10970309, 7835935, 4701561, 1567187, 1532685,
   1364055, 510895, 454685, 306537, 272811, 218955, 194865, 139335,
   124005, 102179, 90937, 72985, 64955, 46445, 43791, 41335,
   38973, 27867, 24801, 19905, 17715, 14597, 12991, 9289,
   8267, 6635, 5905, 3981, 3543, 1327, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def b21_1327 : List ℕ :=
  [
   712576421095, 427545852657, 305389894755, 194339023935, 142515284219, 101796631585, 64779674645, 61077978951,
   38867804787, 27762717705, 20359326317, 12955934929, 9254239235, 5552543541, 1850847847, 1810100985,
   1610948955, 603366995, 536982985, 362020197, 322189791, 258585855, 230135565, 164554635,
   146449905, 120673399, 107396597, 86195285, 76711855, 54851545, 51717171, 48816635,
   46027113, 32910927, 29289981, 23507805, 20921415, 17239057, 15342371, 10970309,
   9763327, 7835935, 6973805, 4701561, 4184283, 1567187, 1532685, 1394761,
   1364055, 510895, 454685, 306537, 272811, 218955, 194865, 139335,
   124005, 102179, 90937, 72985, 64955, 46445, 43791, 41335,
   38973, 27867, 24801, 19905, 17715, 14597, 12991, 9289,
   8267, 6635, 5905, 3981, 3543, 1327, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private def b12_1327 : List ℕ :=
  [
   800668002365, 480400801419, 343143429585, 218364000645, 160133600473, 114381143195, 72788000215, 68628685917,
   43672800129, 31194857235, 22876228639, 14557600043, 10398285745, 6238971447, 2079657149, 2033872995,
   1810100985, 677957665, 603366995, 406774599, 362020197, 290553285, 258585855, 184897545,
   164554635, 135591533, 120673399, 96851095, 86195285, 61632515, 58110657, 54851545,
   51717171, 36979509, 32910927, 26413935, 23507805, 19370219, 17239057, 12326503,
   10970309, 8804645, 7835935, 5282787, 4701561, 1760929, 1567187, 1532685,
   1364055, 510895, 454685, 306537, 272811, 218955, 194865, 139335,
   124005, 102179, 90937, 72985, 64955, 46445, 43791, 41335,
   38973, 27867, 24801, 19905, 17715, 14597, 12991, 9289,
   8267, 6635, 5905, 3981, 3543, 1327, 1181, 1155,
   385, 231, 165, 105, 77, 55, 35, 33,
   21, 15, 11, 7, 5, 3, 1]

private lemma ok11_1327 : checkPair 1327 b11_1327 b21_1327 b12_1327 1 1 = true := by decide +kernel
private lemma ok21_1327 : checkPair 1327 b11_1327 b21_1327 b12_1327 2 1 = true := by decide +kernel
private lemma ok12_1327 : checkPair 1327 b11_1327 b21_1327 b12_1327 1 2 = true := by decide +kernel

private lemma box_1327 :
    Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(1327,1,false)] 1329 2 (10^21) :=
  box_q1 1327 (by decide) (by decide) (by norm_num) (by norm_num)
    b11_1327 b21_1327 b12_1327 ok11_1327 ok21_1327 ok12_1327

private lemma forall₂_append_iff {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      l₁.length = r₁.length →
      (List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) ↔ List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂)
  | [], l₂, [], r₂, _ => by simp
  | [], l₂, _ :: _, _, hlen => by simp at hlen
  | _ :: _, _, [], _, hlen => by simp at hlen
  | a :: l₁, l₂, b :: r₁, r₂, hlen => by
    simp only [List.cons_append, List.forall₂_cons]
    have ih := forall₂_append_iff (R := R) (l₁ := l₁) (l₂ := l₂) (r₁ := r₁) (r₂ := r₂) (by simpa using hlen)
    tauto

private lemma step_dispatch {q1 : ℕ}
    (hcls : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false),(q1,1,false)] (q1 + 2) 2 (10^21))
    {xs ys' : List (ℕ × ℕ)} {p1 a1 : ℕ}
    (hp1_eq : p1 = q1)
    (hxs : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false)] xs)
    (hp1_p : p1.Prime) (ha1_pos : 0 < a1)
    (hys' : ys'.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) (p1 + 2))
    (hlen' : ys'.length = 2)
    (hprimes : ∀ x ∈ xs ++ (p1, a1) :: ys', x.1.Prime)
    (hpw : (xs ++ (p1, a1) :: ys').Pairwise (fun x y => x.1 < y.1))
    (hn_lt : ((xs ++ (p1, a1) :: ys').map fun (x : ℕ × ℕ) => match x with | (p, e) => p ^ e).prod < 10^21)
    (hweird : ((xs ++ (p1, a1) :: ys').map fun (x : ℕ × ℕ) => match x with | (p, e) => p ^ e).prod.Weird)
    (hprim : ∀ d ∈ ((xs ++ (p1, a1) :: ys').map fun (x : ℕ × ℕ) => match x with | (p, e) => p ^ e).prod.properDivisors, d.Deficient) :
    False := by
  subst hp1_eq
  have hlen_xs : ([(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false)] : List (ℕ × ℕ × Bool)).length = xs.length :=
    hxs.length_eq
  have hxs' : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      ([(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1181,1,false)] ++ [(p1, 1, false)])
      (xs ++ [(p1, a1)]) :=
    (forall₂_append_iff hlen_xs).mpr
      ⟨hxs, List.Forall₂.cons ⟨hp1_p, rfl, ha1_pos, fun h => by cases h⟩ List.Forall₂.nil⟩
  have happ : (xs ++ [(p1, a1)]) ++ ys' = xs ++ (p1, a1) :: ys' := by simp
  apply hcls (xs ++ [(p1, a1)]) ys' ⟨hxs', hys', hlen'⟩
  · rw [happ]; exact ⟨hprimes, hpw⟩
  · simpa [happ] using hn_lt
  · simpa [happ] using hweird
  · simpa [happ] using hprim

private lemma odd_prime_1299_1361 {p : ℕ} (hlo : 1299 ≤ p) (hhi : p < 1363) (hodd : Odd p) (hp : p.Prime) :
    p ∈ [1301, 1303, 1307, 1319, 1321, 1327, 1361] := by
  have hchk : ∀ k ∈ List.range 32,
      (1299 + 2 * k) ∈ [1301, 1303, 1307, 1319, 1321, 1327, 1361] ∨
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].any (fun d => decide ((1299 + 2 * k) % d = 0)) = true := by
    decide +kernel
  set k := (p - 1299) / 2
  have hk_lt : k < 32 := by omega
  have hp_eq : 1299 + 2 * k = p := by
    rcases hodd with ⟨m, rfl⟩
    omega
  rcases hchk k (List.mem_range.mpr hk_lt) with hmem | hdiv
  · rwa [hp_eq] at hmem
  · rw [hp_eq] at hdiv
    obtain ⟨d, hd_mem, hd_mod⟩ := List.any_eq_true.mp hdiv
    have hd_dvd : d ∣ p := Nat.dvd_of_mod_eq_zero (of_decide_eq_true hd_mod)
    have hd_bounds : 1 < d ∧ d < p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact False.elim (by
      rcases hp.eq_one_or_self_of_dvd d hd_dvd with rfl | rfl <;> omega)

end BoxCur

end Erdos470Boxes

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R2_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
  rintro ⟨h1301, h1303, h1361, h1363⟩ xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hprim
  rcases ys with _ | ⟨⟨p1, a1⟩, ys'⟩
  · simp at hlen
  by_cases hp1_1363 : 1363 ≤ p1
  · exact h1363 xs ((p1, a1) :: ys') ⟨hxs, ⟨hp1_1363, hys.2⟩, hlen⟩ ⟨hprimes, hpw⟩ hn_lt hweird hprim
  · simp only [List.foldr] at hys
    rcases hys with ⟨hp1_lo, _, hp1_p, hp1_odd, ha1_pos, hys'⟩
    have hlen' : ys'.length = 2 := by simpa using hlen
    have hp1_mem := Erdos470Boxes.BoxCur.odd_prime_1299_1361 hp1_lo (by omega) hp1_odd hp1_p
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1_mem
    rcases hp1_mem with hp1 | hp1 | hp1 | hp1 | hp1 | hp1 | hp1
    · exact Erdos470Boxes.BoxCur.step_dispatch h1301 hp1 hxs hp1_p ha1_pos hys' hlen' hprimes hpw hn_lt hweird hprim
    · exact Erdos470Boxes.BoxCur.step_dispatch h1303 hp1 hxs hp1_p ha1_pos hys' hlen' hprimes hpw hn_lt hweird hprim
    · exact Erdos470Boxes.BoxCur.step_dispatch Erdos470Boxes.BoxCur.box_1307 hp1 hxs hp1_p ha1_pos hys' hlen' hprimes hpw hn_lt hweird hprim
    · exact Erdos470Boxes.BoxCur.step_dispatch Erdos470Boxes.BoxCur.box_1319 hp1 hxs hp1_p ha1_pos hys' hlen' hprimes hpw hn_lt hweird hprim
    · exact Erdos470Boxes.BoxCur.step_dispatch Erdos470Boxes.BoxCur.box_1321 hp1 hxs hp1_p ha1_pos hys' hlen' hprimes hpw hn_lt hweird hprim
    · exact Erdos470Boxes.BoxCur.step_dispatch Erdos470Boxes.BoxCur.box_1327 hp1 hxs hp1_p ha1_pos hys' hlen' hprimes hpw hn_lt hweird hprim
    · exact Erdos470Boxes.BoxCur.step_dispatch h1361 hp1 hxs hp1_p ha1_pos hys' hlen' hprimes hpw hn_lt hweird hprim
