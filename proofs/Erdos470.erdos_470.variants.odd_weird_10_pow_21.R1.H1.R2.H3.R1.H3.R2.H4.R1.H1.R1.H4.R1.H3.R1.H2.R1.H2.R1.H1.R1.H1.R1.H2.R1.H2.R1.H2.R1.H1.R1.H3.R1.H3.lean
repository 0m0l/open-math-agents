import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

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



namespace BoxFlex3

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1038 ≤ p2) (hp3 : 1038 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1037 < p2 ^ a2 * 1038 :=
    sigmaPE_mul_sub_lt_of_le (b := 1038) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1037 < p3 ^ a3 * 1038 :=
    sigmaPE_mul_sub_lt_of_le (b := 1038) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1037 * 1037) <
      (p2 ^ a2 * p3 ^ a3) * (1038 * 1038) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1037 * 1037)
        = (sigmaPE p2 a2 * 1037) * (sigmaPE p3 a3 * 1037) := by ring
      _ < (p2 ^ a2 * 1038) * (p3 ^ a3 * 1038) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1038 * 1038) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1038 * 1038) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1037 * 1037) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1038 * 1038)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1037 * 1037)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1037 * 1037) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private lemma small_p2_abundant {p2 : ℕ} (hp2 : p2.Prime) (hgt : 359 < p2) (hle : p2 ≤ 1037) :
    ¬ (13300266105 * p2).Deficient := by
  have cop (q : ℕ) (hq : q.Prime) (hlt : q < p2) : q.Coprime p2 :=
    (Nat.coprime_primes hq hp2).mpr (by omega)
  have hcop : Nat.Coprime 13300266105 p2 := by
    have h1 : Nat.Coprime (3 ^ 2) p2 := (cop 3 (by decide) (by omega)).pow_left 2
    have h2 : Nat.Coprime 5 p2 := cop 5 (by decide) (by omega)
    have h3 : Nat.Coprime 7 p2 := cop 7 (by decide) (by omega)
    have h4 : Nat.Coprime 337 p2 := cop 337 (by norm_num) (by omega)
    have h5 : Nat.Coprime 349 p2 := cop 349 (by norm_num) (by omega)
    have h6 : Nat.Coprime 359 p2 := cop 359 (by norm_num) (by omega)
    change Nat.Coprime (3 ^ 2 * 5 * 7 * 337 * 349 * 359) p2
    exact ((((h1.mul_left h2).mul_left h3).mul_left h4).mul_left h5).mul_left h6
  have hsum := sum_divisors_mul_coprime hcop
  have hfixed : ∑ d ∈ (13300266105 : ℕ).divisors, d = 26574912000 := by
    have hfac : 13300266105 = ([(3, 2), (5, 1), (7, 1), (337, 1), (349, 1), (359, 1)].map fun (p, e) => p ^ e).prod := by decide
    rw [hfac, sum_divisors_eq_prod_sigmaPE _ (by simp; norm_num) (by decide)]
    decide
  have hprime : ∑ d ∈ p2.divisors, d = p2 + 1 := by
    rw [Nat.Prime.divisors hp2]; simp [Ne.symm hp2.ne_one, Nat.add_comm]
  rw [hfixed, hprime, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  unfold Nat.Deficient
  omega

private def base111 : List ℕ := [
   4433422035, 2660053221, 1900038015, 1477807345, 886684407, 633346005, 380007603, 295561469,
   211115335, 126669201, 42223067, 39466665, 38109645, 37048095, 13155555, 12703215,
   12349365, 7893333, 7621929, 7409619, 5638095, 5444235, 5292585, 4385185,
   4234405, 4116455, 2631111, 2540643, 2469873, 1879365, 1814745, 1764195,
   1127619, 1088847, 1058517, 877037, 846881, 823291, 626455, 604915,
   588065, 375873, 362949, 352839, 125291, 120983, 117613, 113085,
   109935, 106155, 37695, 36645, 35385, 22617, 21987, 21231,
   16155, 15705, 15165, 12565, 12215, 11795, 7539, 7329,
   7077, 5385, 5235, 5055, 3231, 3141, 3033, 2513,
   2443, 2359, 1795, 1745, 1685, 1077, 1047, 1011,
   359, 349, 337, 315, 105, 63, 45, 35,
   21, 15, 9, 7, 5, 3, 1]
private def base211 : List ℕ := [
   1494063225795, 896437935477, 640312811055, 498021075265, 298812645159, 213437603685, 128062562211, 99604215053,
   71145867895, 42687520737, 14229173579, 13300266105, 12842950365, 12485208015, 4433422035, 4280983455,
   4161736005, 2660053221, 2568590073, 2497041603, 1900038015, 1834707195, 1783601145, 1477807345,
   1426994485, 1387245335, 886684407, 856196691, 832347201, 633346005, 611569065, 594533715,
   380007603, 366941439, 356720229, 295561469, 285398897, 277449067, 211115335, 203856355,
   198177905, 126669201, 122313813, 118906743, 42223067, 40771271, 39635581, 39466665,
   38109645, 37048095, 35774235, 13155555, 12703215, 12349365, 11924745, 7893333,
   7621929, 7409619, 7154847, 5638095, 5444235, 5292585, 5110605, 4385185,
   4234405, 4116455, 3974915, 2631111, 2540643, 2469873, 2384949, 1879365,
   1814745, 1764195, 1703535, 1127619, 1088847, 1058517, 1022121, 877037,
   846881, 823291, 794983, 626455, 604915, 588065, 567845, 375873,
   362949, 352839, 340707, 125291, 120983, 117613, 113569, 113085,
   109935, 106155, 37695, 36645, 35385, 22617, 21987, 21231,
   16155, 15705, 15165, 12565, 12215, 11795, 7539, 7329,
   7077, 5385, 5235, 5055, 3231, 3141, 3033, 2513,
   2443, 2359, 1795, 1745, 1685, 1077, 1047, 1011,
   359, 349, 337, 315, 105, 63, 45, 35,
   21, 15, 9, 7, 5, 3, 1]
private def base121 : List ℕ := [
   1547264290215, 928358574129, 663113267235, 515754763405, 309452858043, 221037755745, 132622653447, 103150952681,
   73679251915, 44207551149, 14735850383, 13773866085, 13300266105, 12929785155, 4591288695, 4433422035,
   4309928385, 2754773217, 2660053221, 2585957031, 1967695155, 1900038015, 1847112165, 1530429565,
   1477807345, 1436642795, 918257739, 886684407, 861985677, 655898385, 633346005, 615704055,
   393539031, 380007603, 369422433, 306085913, 295561469, 287328559, 218632795, 211115335,
   205234685, 131179677, 126669201, 123140811, 43726559, 42223067, 41046937, 39466665,
   38367315, 38109645, 37048095, 13155555, 12789105, 12703215, 12349365, 7893333,
   7673463, 7621929, 7409619, 5638095, 5481045, 5444235, 5292585, 4385185,
   4263035, 4234405, 4116455, 2631111, 2557821, 2540643, 2469873, 1879365,
   1827015, 1814745, 1764195, 1127619, 1096209, 1088847, 1058517, 877037,
   852607, 846881, 823291, 626455, 609005, 604915, 588065, 375873,
   365403, 362949, 352839, 125291, 121801, 120983, 117613, 113085,
   109935, 106155, 37695, 36645, 35385, 22617, 21987, 21231,
   16155, 15705, 15165, 12565, 12215, 11795, 7539, 7329,
   7077, 5385, 5235, 5055, 3231, 3141, 3033, 2513,
   2443, 2359, 1795, 1745, 1685, 1077, 1047, 1011,
   359, 349, 337, 315, 105, 63, 45, 35,
   21, 15, 9, 7, 5, 3, 1]
private def base112 : List ℕ := [
   1591598510565, 954959106339, 682113647385, 530532836855, 318319702113, 227371215795, 136422729477, 106106567371,
   75790405265, 45474243159, 15158081053, 14168532735, 13681362555, 13300266105, 4722844245, 4560454185,
   4433422035, 2833706547, 2736272511, 2660053221, 2024076105, 1954480365, 1900038015, 1574281415,
   1520151395, 1477807345, 944568849, 912090837, 886684407, 674692035, 651493455, 633346005,
   404815221, 390896073, 380007603, 314856283, 304030279, 295561469, 224897345, 217164485,
   211115335, 134938407, 130298691, 126669201, 44979469, 43432897, 42223067, 40597515,
   39466665, 38109645, 37048095, 13532505, 13155555, 12703215, 12349365, 8119503,
   7893333, 7621929, 7409619, 5799645, 5638095, 5444235, 5292585, 4510835,
   4385185, 4234405, 4116455, 2706501, 2631111, 2540643, 2469873, 1933215,
   1879365, 1814745, 1764195, 1159929, 1127619, 1088847, 1058517, 902167,
   877037, 846881, 823291, 644405, 626455, 604915, 588065, 386643,
   375873, 362949, 352839, 128881, 125291, 120983, 117613, 113085,
   109935, 106155, 37695, 36645, 35385, 22617, 21987, 21231,
   16155, 15705, 15165, 12565, 12215, 11795, 7539, 7329,
   7077, 5385, 5235, 5055, 3231, 3141, 3033, 2513,
   2443, 2359, 1795, 1745, 1685, 1077, 1047, 1011,
   359, 349, 337, 315, 105, 63, 45, 35,
   21, 15, 9, 7, 5, 3, 1]

private def baseOf : ℕ → ℕ → ℕ → List ℕ
  | 2, _, _ => base211
  | _, 2, _ => base121
  | _, _, 2 => base112
  | _, _, _ => base111

private def checkTriple (e0 e1 e2 : ℕ) : Bool :=
  let L := baseOf e0 e1 e2
  let S := L.sum
  let d1 := 315 * 337 ^ e0 * 349 ^ e1 * 359 ^ e2
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = 624 * sigmaPE 337 e0 * sigmaPE 349 e1 * sigmaPE 359 e2) &&
  decide (318 ≤ d1) &&
  decide (13274645895 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 318) && decide (S - 318 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 6) && decide (306 ≤ iv.2))

private lemma ok111 : checkTriple 1 1 1 = true := by decide +kernel
private lemma ok211 : checkTriple 2 1 1 = true := by decide +kernel
private lemma ok121 : checkTriple 1 2 1 = true := by decide +kernel
private lemma ok112 : checkTriple 1 1 2 = true := by decide +kernel

private lemma all_ok : [(1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2)].all (fun q => checkTriple q.1 q.2.1 q.2.2) = true := by
  simp only [List.all_cons, List.all_nil, ok111, ok211, ok121, ok112, Bool.and_self]

lemma box : Closes [(3,2,true),(5,1,true),(7,1,true),(337,1,false),(349,1,false),(359,1,false)] 361 2 (10^21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p0', e0⟩, xs4, h0, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨pA', e1⟩, xs5, hA, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨pB', e2⟩, xs6, hB, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h0 with ⟨_, rfl, he0_lo, _⟩
  rcases hA with ⟨_, rfl, he1_lo, _⟩
  rcases hB with ⟨_, rfl, he2_lo, _⟩
  change 1 ≤ e0 at he0_lo
  change 1 ≤ e1 at he1_lo
  change 1 ≤ e2 at he2_lo
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst he3; subst he5; subst he7
  rcases ys with _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp2_raw, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hn_eq : n = 315 * 337 ^ e0 * 349 ^ e1 * 359 ^ e2 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      624 * sigmaPE 337 e0 * sigmaPE 349 e1 * sigmaPE 359 e2 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1 = 624 := by decide
    calc sigmaPE 3 2 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 337 e0 *
          (sigmaPE 349 e1 * (sigmaPE 359 e2 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 2 * sigmaPE 5 1 * sigmaPE 7 1) *
          sigmaPE 337 e0 * sigmaPE 349 e1 * sigmaPE 359 e2 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 624 * sigmaPE 337 e0 * sigmaPE 349 e1 * sigmaPE 359 e2 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hp2_lo : 1038 ≤ p2 := by
    by_contra hlt
    have hle : p2 ≤ 1037 := by omega
    apply small_p2_abundant hp2_p (by omega) hle
    apply hPrim (13300266105 * p2)
    rw [Nat.mem_properDivisors]
    obtain ⟨i0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e0 ≠ 0)
    obtain ⟨i1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e1 ≠ 0)
    obtain ⟨i2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e2 ≠ 0)
    obtain ⟨j2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a2 ≠ 0)
    have hprod : n = (13300266105 * p2) * (337 ^ i0 * 349 ^ i1 * 359 ^ i2 * p2 ^ j2 * p3 ^ a3) := by
      rw [hn_eq, pow_succ, pow_succ, pow_succ, pow_succ]; ring
    rw [hprod]
    refine ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hp2_p.pos) ?_⟩
    have h3 : 1 < p3 ^ a3 := Nat.one_lt_pow ha3_pos.ne' hp3_p.one_lt
    have hpos : 0 < 337 ^ i0 * 349 ^ i1 * 359 ^ i2 * p2 ^ j2 := by
      have := pow_pos (by decide : 0 < 337) i0
      have := pow_pos (by decide : 0 < 349) i1
      have := pow_pos (by decide : 0 < 359) i2
      have := pow_pos hp2_p.pos j2
      positivity
    exact lt_of_lt_of_le h3 (Nat.le_mul_of_pos_left _ hpos)
  have hp3_lo : 1040 ≤ p3 := by omega
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have := pow_pos (by decide : 0 < 337) e0
    have := pow_pos (by decide : 0 < 349) e1
    have := pow_pos (by decide : 0 < 359) e2
    have := pow_pos hp2_p.pos a2
    have := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have h0_le_pow : 337 ≤ 337 ^ e0 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 337) he0_lo
  have hA_le_pow : 349 ≤ 349 ^ e1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 349) he1_lo
  have hB_le_pow : 359 ≤ 359 ^ e2 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 359) he2_lo
  have hp2_lt : p2 < 274202 := by
    by_contra hge
    have h1 : 315 * 337 * 349 * 359 * 274202 * 274202 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h0_le_pow)
        hA_le_pow) hB_le_pow) (le_trans (by omega) hp2_le_pow)) (le_trans (by omega : 274202 ≤ p3) hp3_le_pow)
    have h2 : LIMIT ≤ 315 * 337 * 349 * 359 * 274202 * 274202 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hp3_lt : p3 < 72433975 := by
    by_contra hge
    have h1 : 315 * 337 * 349 * 359 * 1038 * 72433975 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h0_le_pow)
        hA_le_pow) hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans (by omega : 72433975 ≤ p3) hp3_le_pow)
    have h2 : LIMIT ≤ 315 * 337 * 349 * 359 * 1038 * 72433975 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two hp2_lo (by omega)
  have he0_le2 : e0 ≤ 2 := by
    by_contra hgt
    have hq3 : 337 ^ 3 ≤ 337 ^ e0 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 315 * 337 ^ 3 * 349 * 359 * 1038 * 1040 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 hq3)
        hA_le_pow) hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 315 * 337 ^ 3 * 349 * 359 * 1038 * 1040 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have he1_le2 : e1 ≤ 2 := by
    by_contra hgt
    have hq3 : 349 ^ 3 ≤ 349 ^ e1 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 315 * 337 * 349 ^ 3 * 359 * 1038 * 1040 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h0_le_pow)
        hq3) hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 315 * 337 * 349 ^ 3 * 359 * 1038 * 1040 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have he2_le2 : e2 ≤ 2 := by
    by_contra hgt
    have hq3 : 359 ^ 3 ≤ 359 ^ e2 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 315 * 337 * 349 * 359 ^ 3 * 1038 * 1040 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315 h0_le_pow)
        hA_le_pow) hq3) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have h2 : LIMIT ≤ 315 * 337 * 349 * 359 ^ 3 * 1038 * 1040 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have hnb01 : ¬ (e0 = 2 ∧ e1 = 2) := by
    rintro ⟨h0, h1⟩
    have ha : 315 * 337 ^ 2 * 349 ^ 2 * 359 * 1038 * 1040 ≤ n := by
      rw [hn_eq, h0, h1]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (315 * 337 ^ 2 * 349 ^ 2))
        hB_le_pow) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have hb : LIMIT ≤ 315 * 337 ^ 2 * 349 ^ 2 * 359 * 1038 * 1040 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have hnb02 : ¬ (e0 = 2 ∧ e2 = 2) := by
    rintro ⟨h0, h2⟩
    have ha : 315 * 337 ^ 2 * 349 * 359 ^ 2 * 1038 * 1040 ≤ n := by
      rw [hn_eq, h0, h2]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (315 * 337 ^ 2)
        hA_le_pow) (le_refl (359 ^ 2))) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have hb : LIMIT ≤ 315 * 337 ^ 2 * 349 * 359 ^ 2 * 1038 * 1040 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have hnb12 : ¬ (e1 = 2 ∧ e2 = 2) := by
    rintro ⟨h1, h2⟩
    have ha : 315 * 337 * 349 ^ 2 * 359 ^ 2 * 1038 * 1040 ≤ n := by
      rw [hn_eq, h1, h2]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 315
        h0_le_pow) (le_refl (349 ^ 2))) (le_refl (359 ^ 2))) (le_trans hp2_lo hp2_le_pow)) (le_trans hp3_lo hp3_le_pow)
    have hb : LIMIT ≤ 315 * 337 * 349 ^ 2 * 359 ^ 2 * 1038 * 1040 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have htriple : (e0, e1, e2) ∈ [(1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2)] := by
    have : (e0 = 1 ∧ e1 = 1 ∧ e2 = 1) ∨ (e0 = 2 ∧ e1 = 1 ∧ e2 = 1) ∨
        (e0 = 1 ∧ e1 = 2 ∧ e2 = 1) ∨ (e0 = 1 ∧ e1 = 1 ∧ e2 = 2) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact (((((by decide : Odd 315).mul (Odd.pow (by decide : Odd 337))).mul
        (Odd.pow (by decide : Odd 349))).mul (Odd.pow (by decide : Odd 359))).mul
        (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 315) _) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 12 ∣ 624) _) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  have hck := List.all_eq_true.mp all_ok (e0, e1, e2) htriple
  dsimp only [checkTriple] at hck
  set L0 := baseOf e0 e1 e2
  set S0 := L0.sum
  set d1 := 315 * 337 ^ e0 * 349 ^ e1 * 359 ^ e2 with hd1_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hd1_b⟩, hS0_b⟩, hmain_iv⟩, hsmall_iv⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    simp only [A0, List.sum_toFinset _ hnd, List.map_id', S0]
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have h1 := List.all_eq_true.mp hall_div d hmem
    rw [Bool.and_eq_true] at h1
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true h1.1), of_decide_eq_true h1.2⟩
  have hS0_sig : S0 + d1 = 624 * sigmaPE 337 e0 * sigmaPE 349 e1 * sigmaPE 359 e2 :=
    of_decide_eq_true hsig_b
  have hd1_ge : 318 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 13274645895 ≤ S0 := of_decide_eq_true hS0_b
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_cov_main : ∀ t, 318 ≤ t → t ≤ (∑ d ∈ A0, d) - 318 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 318 := of_decide_eq_true hcond.1
    have hhi : S0 - 318 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq, hd1_def]; ring
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
    have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → 1038 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h2 | hA
      · rcases hp.dvd_mul.mp h2 with h315 | h0
        · have hfac : p ∣ 3 * 3 * 5 * 7 := h315
          rcases hp.dvd_mul.mp hfac with hfac | h7
          · rcases hp.dvd_mul.mp hfac with hfac | h5
            · rcases hp.dvd_mul.mp hfac with h3 | h3 <;> (have := Nat.le_of_dvd (by decide) h3; omega)
            · have := Nat.le_of_dvd (by decide) h5; omega
          · have := Nat.le_of_dvd (by decide) h7; omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h0); omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_lo
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 318 ≤ Δ
    · have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 318 + p2 * 318 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_lo; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hsig2_ge : 1039 ≤ sigmaPE p2 a2 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by clear * - ha2_pos; omega : a2 ≠ 0)
        rw [sigmaPE_succ_eq]
        have hsp : 1 ≤ sigmaPE p2 k := sigmaPE_pos p2 k
        have hmul : p2 ≤ p2 * sigmaPE p2 k := Nat.le_mul_of_pos_right p2 hsp
        clear * - hp2_lo hmul; omega
      have hS1_ge : 13274645895 * 1039 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact Nat.mul_le_mul hS0_ge hsig2_ge
      have hstep3 : 2 * 318 + p3 * 318 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A1_p3 hstep3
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
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 :=
            lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j))
              (Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj))
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk))
      have hDel_le : Δ ≤ (∑ d ∈ A2, d) - 318 := by
        have htot : ∑ d ∈ n.divisors, d = (∑ d ∈ A2, d) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
          rw [hA2_sum, hA1_sum, hA0_sum, hsig_eq, ← hS0_sig]; ring
        have hq_le : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + 318 ≤ 2 * n := by
          have hstep : sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) := by
            clear * - hsq; omega
          have hm := Nat.mul_le_mul_left d1 hstep
          have h1 : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * n := by
            rw [hn_d1]; clear * - hm; linarith
          clear * - h1 hd1_ge; omega
        dsimp only [Δ]; clear * - htot hq_le; omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big (by rw [← hA2_sum]; exact hDel_le)
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · have hc : 6 ≤ Δ ∧ Δ ≤ 306 := by clear * - hDel_big hDel_mod12; omega
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hsmall_iv
      rw [Bool.and_eq_true] at hcond
      have hlo : iv.1 ≤ 6 := of_decide_eq_true hcond.1
      have hhi : 306 ≤ iv.2 := of_decide_eq_true hcond.2
      obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (le_trans hlo hc.1) (le_trans hc.2 hhi)
      exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
  obtain ⟨T, hT, hs⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

end BoxFlex3

end Erdos470Boxes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 :=
  Erdos470Boxes.BoxFlex3.box
