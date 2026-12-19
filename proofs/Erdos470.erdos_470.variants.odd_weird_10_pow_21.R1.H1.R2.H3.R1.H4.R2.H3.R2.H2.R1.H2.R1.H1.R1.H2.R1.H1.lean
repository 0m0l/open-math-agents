import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1

namespace Erdos470Sym1321

private def WCloses (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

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

/- ### Part 2: Verified interval certifier for the constant 16-element divisor set of 1155 -/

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

/- ### Part 3: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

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

/- ### Part 4: Ratio, filter, primality, and equation-route lemmas -/

private def smallF (m : ℕ) : Bool :=
  (List.range 64).any (fun d => decide (2 ≤ d) && decide (d < m) && decide (m % d = 0))

private lemma smallF_spec {m : ℕ} (hp : m.Prime) (h : smallF m = true) : False := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨hd2, hdq⟩, hdm⟩ := hd
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdm) with h | h <;> omega

private def smallG (m : ℕ) : Bool :=
  Nat.blt 1 (Nat.gcd m 117288381359406970983270) &&
    (Nat.blt (Nat.gcd m 117288381359406970983270) m || smallF m)

private lemma smallG_spec {m : ℕ} (hp : m.Prime) (h : smallG m = true) : False := by
  simp only [smallG, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2 | h2⟩ := h
  · rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left m 117288381359406970983270) with h3 | h3 <;> omega
  · exact smallF_spec hp h2

private lemma ratio5 {p1 p2 p3 p4 p5 e1 e2 e3 e4 e5 b1 b2 b3 b4 b5 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hb4 : 2 ≤ b4) (hb5 : 2 ≤ b5)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) (hp5 : b5 ≤ p5)
    (hconst : 2304 * b1 * b2 * b3 * b4 * b5 ≤
      2 * ((b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) * 1155) :
    2304 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 ≤
      2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le hb1 hp1 e1
  have h2 := sigmaPE_mul_sub_lt_of_le hb2 hp2 e2
  have h3 := sigmaPE_mul_sub_lt_of_le hb3 hp3 e3
  have h4 := sigmaPE_mul_sub_lt_of_le hb4 hp4 e4
  have h5 := sigmaPE_mul_sub_lt_of_le hb5 hp5 e5
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) h5
  set s := sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5 with hs
  set N := p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 with hN
  set M := (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) with hM
  have hm' : s * M < N * (b1 * b2 * b3 * b4 * b5) := by
    calc s * M = sigmaPE p1 e1 * (b1 - 1) * (sigmaPE p2 e2 * (b2 - 1)) * (sigmaPE p3 e3 * (b3 - 1)) *
          (sigmaPE p4 e4 * (b4 - 1)) * (sigmaPE p5 e5 * (b5 - 1)) := by rw [hs, hM]; ring
      _ < p1 ^ e1 * b1 * (p2 ^ e2 * b2) * (p3 ^ e3 * b3) * (p4 ^ e4 * b4) * (p5 ^ e5 * b5) := hm
      _ = N * (b1 * b2 * b3 * b4 * b5) := by rw [hN]; ring
  have hMpos : 0 < M := by
    rw [hM]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (by omega)) (by omega)
  have hkey : 2304 * s * M ≤ 2 * 1155 * N * M := by
    calc 2304 * s * M = 2304 * (s * M) := by ring
      _ ≤ 2304 * (N * (b1 * b2 * b3 * b4 * b5)) := Nat.mul_le_mul_left _ hm'.le
      _ = N * (2304 * b1 * b2 * b3 * b4 * b5) := by ring
      _ ≤ N * (2 * M * 1155) := Nat.mul_le_mul_left _ hconst
      _ = 2 * 1155 * N * M := by ring
  have hfin := Nat.le_of_mul_le_mul_right hkey hMpos
  calc 2304 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 * sigmaPE p5 e5
        = 2304 * s := by rw [hs]; ring
    _ ≤ 2 * 1155 * N := hfin
    _ = 2 * (1155 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by rw [hN]; ring

private lemma sigma_tail3 {C p2 a2 p3 a3 p4 a4 : ℕ} (hC : 2 ≤ C)
    (hCC : C * C * C ≤ 2 * ((C - 1) * (C - 1) * (C - 1)))
    (hp2 : C ≤ p2) (hp3 : C ≤ p3) (hp4 : C ≤ p4) :
    sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hq2 := sigmaPE_mul_sub_lt_of_le hC hp2 a2
  have hq3 := sigmaPE_mul_sub_lt_of_le hC hp3 a3
  have hq4 := sigmaPE_mul_sub_lt_of_le hC hp4 a4
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hq2 hq3) hq4
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((C - 1) * (C - 1) * (C - 1)) <
      (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((C - 1) * (C - 1) * (C - 1))
        = (sigmaPE p2 a2 * (C - 1)) * (sigmaPE p3 a3 * (C - 1)) * (sigmaPE p4 a4 * (C - 1)) := by ring
      _ < (p2 ^ a2 * C) * (p3 ^ a3 * C) * (p4 ^ a4 * C) := hm
      _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C) ≤
      (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((C - 1) * (C - 1) * (C - 1)) := by
    calc (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (C * C * C)
        ≤ (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * ((C - 1) * (C - 1) * (C - 1))) :=
          Nat.mul_le_mul_left _ hCC
      _ = (2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((C - 1) * (C - 1) * (C - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

private def filt (A B t : ℕ) : Bool :=
  (decide (t % 9 = 0) && decide (A % 3 ≠ 0) && decide (B % 3 ≠ 0)) ||
  (decide (sigmaPE A 1 * sigmaPE B 1 % 5 = 0) && decide (t % 5 ≠ 0)) ||
  (decide (sigmaPE A 1 * sigmaPE B 1 % 7 = 0) && decide (t % 7 ≠ 0)) ||
  (decide (sigmaPE A 1 * sigmaPE B 1 % 11 = 0) && decide (t % 11 ≠ 0))

private lemma filt_spec {A B P Y D : ℕ} (hP3 : ¬ 3 ∣ P)
    (hD : D + 2 * (1155 * (A * B * P)) = 2304 * ((sigmaPE A 1 * sigmaPE B 1) * Y))
    (hf : filt A B D = true) : False := by
  simp only [filt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with ((⟨⟨h9, hA3⟩, hB3⟩ | ⟨h5, h5'⟩) | ⟨h7, h7'⟩) | ⟨h11, h11'⟩
  · have hX : ¬ 3 ∣ A * B * P := by
      intro h
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with hAB | hP
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hAB with hA | hB
        · omega
        · omega
      · exact hP3 hP
    generalize A * B * P = X at hD hX
    generalize sigmaPE A 1 * sigmaPE B 1 * Y = Z at hD
    omega
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h5
    rw [hc, mul_assoc 5 c Y] at hD
    generalize A * B * P = X at hD
    generalize c * Y = Z at hD
    omega
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h7
    rw [hc, mul_assoc 7 c Y] at hD
    generalize A * B * P = X at hD
    generalize c * Y = Z at hD
    omega
  · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h11
    rw [hc, mul_assoc 11 c Y] at hD
    generalize A * B * P = X at hD
    generalize c * Y = Z at hD
    omega

private def eqY (a b t y : ℕ) : Bool :=
  Nat.ble a b || Nat.ble 1 ((b - t) % (a - b)) || Nat.ble ((b - t) / (a - b)) y

private lemma eqY_spec {P Q t y z : ℕ} (ht : t < P) (heq : P * (y + 1) * (z + 1) = Q * y * z + t)
    (hyz : y < z) (h : eqY (Q * y) (P * (y + 1)) t y = true) : False := by
  have htb : t < P * (y + 1) := lt_of_lt_of_le ht (Nat.le_mul_of_pos_right P (by omega))
  simp only [eqY, Bool.or_eq_true, Nat.ble_eq] at h
  generalize hb : P * (y + 1) = b at heq h htb
  generalize ha : Q * y = a at heq h
  have e1 : b * (z + 1) = b * z + b := by ring
  rcases Nat.lt_or_ge b a with hab | hab
  · obtain ⟨u, rfl⟩ : ∃ u, a = b + u := ⟨a - b, by omega⟩
    have e2 : (b + u) * z = b * z + u * z := by ring
    have hu : 0 < u := by omega
    have hw : b - t = u * z := by omega
    simp only [Nat.add_sub_cancel_left, hw, Nat.mul_mod_right, Nat.mul_div_cancel_left z hu] at h
    omega
  · have e2 : a * z ≤ b * z := Nat.mul_le_mul_right z hab
    omega

private lemma eqBig {P Q t y z : ℕ} (hPQ : P < Q)
    (heq : P * (y + 1) * (z + 1) = Q * y * z + t) (hyz : y < z) (hy : (P + Q) / (Q - P) + 1 ≤ y) :
    False := by
  have hR : 0 < Q - P := by omega
  have h1 := Nat.lt_mul_div_succ (P + Q) hR
  have h2 : (Q - P) * ((P + Q) / (Q - P) + 1) ≤ (Q - P) * y := Nat.mul_le_mul_left _ hy
  have h3 : P + Q < (Q - P) * y := lt_of_lt_of_le h1 h2
  clear h1 h2 hy
  obtain ⟨R, rfl⟩ : ∃ R, Q = P + R := ⟨Q - P, by omega⟩
  rw [Nat.add_sub_cancel_left] at h3
  have h4 : (P + (P + R)) * z < R * y * z := Nat.mul_lt_mul_of_pos_right h3 (by omega)
  have e1 : P * (y + 1) * (z + 1) = P * y * z + P * y + P * z + P := by ring
  have e2 : (P + R) * y * z = P * y * z + R * y * z := by ring
  have e3 : (P + (P + R)) * z = P * z + P * z + R * z := by ring
  have e4 : P * (y + 1) ≤ P * z := Nat.mul_le_mul_left P (by omega)
  have e5 : P * (y + 1) = P * y + P := by ring
  omega

private def eqXPQ (P Q cap3 t x : ℕ) : Bool :=
  Nat.blt P Q && Nat.blt t P &&
  (List.range ((min cap3 ((P + Q) / (Q - P) + 1) - x) / 2)).all (fun k =>
    eqY (Q * (x + 2 + 2 * k)) (P * (x + 2 + 2 * k + 1)) t (x + 2 + 2 * k))

private lemma eqX_spec {P Q cap3 t x y z : ℕ} (h : eqXPQ P Q cap3 t x = true)
    (hx : Odd x) (hy : Odd y) (hxy : x + 2 ≤ y) (hyc : y < cap3) (hyz : y < z)
    (heq : P * (y + 1) * (z + 1) = Q * y * z + t) : False := by
  simp only [eqXPQ, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hPQ, htP⟩, hall⟩ := h
  by_cases hbig : (P + Q) / (Q - P) + 1 ≤ y
  · exact eqBig hPQ heq hyz hbig
  · generalize (P + Q) / (Q - P) + 1 = M at hbig hall
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hk : j - i - 1 ∈ List.range ((min cap3 M - (2 * i + 1)) / 2) :=
      List.mem_range.mpr (by omega)
    have hj := List.all_eq_true.mp hall _ hk
    have hy' : 2 * i + 1 + 2 + 2 * (j - i - 1) = 2 * j + 1 := by omega
    rw [hy'] at hj
    exact eqY_spec htP heq hyz hj

private lemma four_le {c X2 X3 X4 : ℕ} (h2 : c ≤ X2) (h3 : c ≤ X3) (h4 : c ≤ X4)
    (hsq : c * c ≤ X2 ∨ c * c ≤ X3 ∨ c * c ≤ X4) : c * c * c * c ≤ X2 * X3 * X4 := by
  rcases hsq with h | h | h
  · exact Nat.mul_le_mul (Nat.mul_le_mul h h3) h4
  · calc c * c * c * c = c * (c * c) * c := by ring
      _ ≤ X2 * X3 * X4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h) h4
  · calc c * c * c * c = c * c * (c * c) := by ring
      _ ≤ X2 * X3 * X4 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h

/- ### Part 5: Exact symbolic subset-sum coverage of properDivisors(1155 * A * B) -/

private def divs1155 : List ℕ :=
  [1155, 385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1]

private def divs1155p : List ℕ :=
  [385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1]

private def D0 : Finset ℕ := divs1155.toFinset
private def D0' : Finset ℕ := divs1155p.toFinset

private def Cov0 (x : ℕ) : Prop :=
  x ≤ 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1148 ≤ x ∧ x ≤ 1149) ∨
  (1155 ≤ x ∧ x ≤ 1156) ∨ (1158 ≤ x ∧ x ≤ 2301) ∨ (2303 ≤ x ∧ x ≤ 2304)

private def Cov0' (x : ℕ) : Prop :=
  x ≤ 1 ∨ (3 ≤ x ∧ x ≤ 1146) ∨ (1148 ≤ x ∧ x ≤ 1149)

private def cov0_ivs : List (ℕ × ℕ) :=
  [(0, 1), (3, 1146), (1148, 1149), (1155, 1156), (1158, 2301), (2303, 2304)]

private def cov0'_ivs : List (ℕ × ℕ) :=
  [(0, 1), (3, 1146), (1148, 1149)]

private def cov0_chk : PLift (cov0_ivs.all (fun iv =>
    (subsetSumIvs divs1155).any (fun j => decide (j.1 ≤ iv.1) && decide (iv.2 ≤ j.2))) = true) :=
  ⟨by decide +kernel⟩

private def cov0'_chk : PLift (cov0'_ivs.all (fun iv =>
    (subsetSumIvs divs1155p).any (fun j => decide (j.1 ≤ iv.1) && decide (iv.2 ≤ j.2))) = true) :=
  ⟨by decide +kernel⟩

private lemma cov0_D0 {x : ℕ} (hx : Cov0 x) : ∃ T ⊆ D0, ∑ d ∈ T, d = x := by
  have hv := validIvs_subsetSumIvs divs1155 (nodup_of_nodupBool (by decide))
  have hmem : ∀ iv ∈ cov0_ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ D0, ∑ d ∈ T, d = t := by
    intro iv hiv t ht1 ht2
    have hany := List.all_eq_true.mp cov0_chk.down iv hiv
    obtain ⟨j, hj, hc⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hv j hj t (le_trans hc.1 ht1) (le_trans ht2 hc.2)
  rcases hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hmem (0, 1) (by decide) x (Nat.zero_le x) h
  · exact hmem (3, 1146) (by decide) x h1 h2
  · exact hmem (1148, 1149) (by decide) x h1 h2
  · exact hmem (1155, 1156) (by decide) x h1 h2
  · exact hmem (1158, 2301) (by decide) x h1 h2
  · exact hmem (2303, 2304) (by decide) x h1 h2

private lemma cov0'_D0' {x : ℕ} (hx : Cov0' x) : ∃ T ⊆ D0', ∑ d ∈ T, d = x := by
  have hv := validIvs_subsetSumIvs divs1155p (nodup_of_nodupBool (by decide))
  have hmem : ∀ iv ∈ cov0'_ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ D0', ∑ d ∈ T, d = t := by
    intro iv hiv t ht1 ht2
    have hany := List.all_eq_true.mp cov0'_chk.down iv hiv
    obtain ⟨j, hj, hc⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hv j hj t (le_trans hc.1 ht1) (le_trans ht2 hc.2)
  rcases hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hmem (0, 1) (by decide) x (Nat.zero_le x) h
  · exact hmem (3, 1146) (by decide) x h1 h2
  · exact hmem (1148, 1149) (by decide) x h1 h2

private lemma D0_div : ∀ d ∈ D0, d ∣ 1155 ∧ 0 < d ∧ d ≤ 1155 := by
  intro d hd
  have hm : d ∈ divs1155 := List.mem_toFinset.mp hd
  have hall : divs1155.all (fun x => decide (1155 % x = 0) && decide (0 < x) && decide (x ≤ 1155)) = true := by decide
  have hx := List.all_eq_true.mp hall d hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ⟨Nat.dvd_of_mod_eq_zero hx.1.1, hx.1.2, hx.2⟩

private lemma D0'_div : ∀ d ∈ D0', d ∣ 1155 ∧ 0 < d ∧ d < 1155 := by
  intro d hd
  have hm : d ∈ divs1155p := List.mem_toFinset.mp hd
  have hall : divs1155p.all (fun x => decide (1155 % x = 0) && decide (0 < x) && decide (x < 1155)) = true := by decide
  have hx := List.all_eq_true.mp hall d hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  exact ⟨Nat.dvd_of_mod_eq_zero hx.1.1, hx.1.2, hx.2⟩

private lemma D0_sum : ∑ d ∈ D0, d = 2304 := by
  have hnd : divs1155.Nodup := nodup_of_nodupBool (by decide)
  have h1 : ∑ d ∈ D0, d = divs1155.sum := by dsimp only [D0]; rw [List.sum_toFinset _ hnd]; simp
  rw [h1]; decide

private lemma D0'_sum : ∑ d ∈ D0', d = 1149 := by
  have hnd : divs1155p.Nodup := nodup_of_nodupBool (by decide)
  have h1 : ∑ d ∈ D0', d = divs1155p.sum := by dsimp only [D0']; rw [List.sum_toFinset _ hnd]; simp
  rw [h1]; decide

private def A0 (A B : ℕ) : Finset ℕ :=
  D0 ∪ D0.image (· * A) ∪ D0.image (· * B) ∪ D0'.image (· * (A * B))

private lemma A0_disj {A B : ℕ} (hAp : A.Prime) (hBp : B.Prime) (hA : 1155 < A) (hAB : A < B) :
    Disjoint D0 (D0.image (· * A)) ∧
    Disjoint (D0 ∪ D0.image (· * A)) (D0.image (· * B)) ∧
    Disjoint (D0 ∪ D0.image (· * A) ∪ D0.image (· * B)) (D0'.image (· * (A * B))) := by
  have hndA : ∀ d ∈ D0, ¬ A ∣ d := fun d hd h => by
    have := Nat.le_of_dvd (D0_div d hd).2.1 h
    have := (D0_div d hd).2.2; omega
  have hndB : ∀ d ∈ D0, ¬ B ∣ d := fun d hd h => by
    have := Nat.le_of_dvd (D0_div d hd).2.1 h
    have := (D0_div d hd).2.2; omega
  have hBA : ¬ B ∣ A := fun h => by have := Nat.le_of_dvd hAp.pos h; omega
  have hAB' : ¬ A ∣ B := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hAp hBp).mp h; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx2
    exact hndA (d * A) hx1 (dvd_mul_left A d)
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx2
    have hBx : B ∣ d * B := dvd_mul_left B d
    rcases Finset.mem_union.mp hx1 with h0 | h1
    · exact hndB (d * B) h0 hBx
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h1
      rw [← heq] at hBx
      rcases hBp.dvd_mul.mp hBx with hBe | hBA'
      · exact hndB e he hBe
      · exact hBA hBA'
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx2
    have hAx : A ∣ d * (A * B) := dvd_mul_of_dvd_right (dvd_mul_right A B) d
    have hBx : B ∣ d * (A * B) := dvd_mul_of_dvd_right (dvd_mul_left B A) d
    rcases Finset.mem_union.mp hx1 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact hndA _ h0 hAx
      · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h1
        rw [← heq] at hBx
        rcases hBp.dvd_mul.mp hBx with hBe | hBA'
        · exact hndB e he hBe
        · exact hBA hBA'
    · obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h2
      rw [← heq] at hAx
      rcases hAp.dvd_mul.mp hAx with hAe | hAB''
      · exact hndA e he hAe
      · exact hAB' hAB''

private lemma A0_sum {A B : ℕ} (hAp : A.Prime) (hBp : B.Prime) (hA : 1155 < A) (hAB : A < B) :
    ∑ d ∈ A0 A B, d = 2304 * (1 + A + B) + 1149 * (A * B) := by
  obtain ⟨hd1, hd2, hd3⟩ := A0_disj hAp hBp hA hAB
  have hinjA : ∀ x ∈ D0, ∀ y ∈ D0, x * A = y * A → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right hAp.pos h
  have hinjB : ∀ x ∈ D0, ∀ y ∈ D0, x * B = y * B → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right hBp.pos h
  have hinjAB : ∀ x ∈ D0', ∀ y ∈ D0', x * (A * B) = y * (A * B) → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hAp.pos hBp.pos) h
  dsimp only [A0]
  rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
  rw [Finset.sum_image hinjA, Finset.sum_image hinjB, Finset.sum_image hinjAB]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, D0_sum, D0'_sum]
  ring

private lemma A0_div {A B : ℕ} (hA : 1155 < A) (hAB : A < B) :
    ∀ d ∈ A0 A B, d ∣ 1155 * A * B ∧ d < 1155 * A * B := by
  intro d hd
  dsimp only [A0] at hd
  have h1155_lt : 1155 < 1155 * A * B := by nlinarith
  rcases Finset.mem_union.mp hd with h012 | h3
  · rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · obtain ⟨hdvd, _, hle⟩ := D0_div d h0
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd A) B, by omega⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨hdvd, _, hle⟩ := D0_div e he
        refine ⟨dvd_mul_of_dvd_left (Nat.mul_dvd_mul hdvd dvd_rfl) B, ?_⟩
        nlinarith
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨hdvd, _, hle⟩ := D0_div e he
      refine ⟨?_, ?_⟩
      · rw [show 1155 * A * B = (1155 * B) * A by ring]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hdvd dvd_rfl) A
      · nlinarith
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h3
    obtain ⟨hdvd, _, hlt⟩ := D0'_div e he
    refine ⟨?_, ?_⟩
    · rw [mul_assoc 1155 A B]
      exact Nat.mul_dvd_mul hdvd dvd_rfl
    · rw [mul_assoc 1155 A B]
      exact Nat.mul_lt_mul_of_pos_right hlt (by nlinarith)

private lemma sum_A0_of_4 {A B x y z w : ℕ} (hAp : A.Prime) (hBp : B.Prime)
    (hA : 1155 < A) (hAB : A < B)
    (hx : Cov0 x) (hy : Cov0 y) (hz : Cov0 z) (hw : Cov0' w) :
    ∃ T ⊆ A0 A B, ∑ d ∈ T, d = x + y * A + z * B + w * (A * B) := by
  obtain ⟨hd1, hd2, hd3⟩ := A0_disj hAp hBp hA hAB
  obtain ⟨T0, hT0, hs0⟩ := cov0_D0 hx
  obtain ⟨T1, hT1, hs1⟩ := cov0_D0 hy
  obtain ⟨T2, hT2, hs2⟩ := cov0_D0 hz
  obtain ⟨T3, hT3, hs3⟩ := cov0'_D0' hw
  let I1 := T1.image (· * A)
  let I2 := T2.image (· * B)
  let I3 := T3.image (· * (A * B))
  have hI1 : I1 ⊆ D0.image (· * A) := Finset.image_subset_image hT1
  have hI2 : I2 ⊆ D0.image (· * B) := Finset.image_subset_image hT2
  have hI3 : I3 ⊆ D0'.image (· * (A * B)) := Finset.image_subset_image hT3
  have hsub1 : T0 ∪ I1 ⊆ D0 ∪ D0.image (· * A) := Finset.union_subset_union hT0 hI1
  have hsub2 : T0 ∪ I1 ∪ I2 ⊆ D0 ∪ D0.image (· * A) ∪ D0.image (· * B) :=
    Finset.union_subset_union hsub1 hI2
  have hsub3 : T0 ∪ I1 ∪ I2 ∪ I3 ⊆ A0 A B := Finset.union_subset_union hsub2 hI3
  have hd1' : Disjoint T0 I1 := Disjoint.mono hT0 hI1 hd1
  have hd2' : Disjoint (T0 ∪ I1) I2 := Disjoint.mono hsub1 hI2 hd2
  have hd3' : Disjoint (T0 ∪ I1 ∪ I2) I3 := Disjoint.mono hsub2 hI3 hd3
  refine ⟨T0 ∪ I1 ∪ I2 ∪ I3, hsub3, ?_⟩
  rw [Finset.sum_union hd3', Finset.sum_union hd2', Finset.sum_union hd1']
  have hsum1 : ∑ d ∈ I1, d = y * A := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hAp.pos h),
      ← Finset.sum_mul, hs1]
  have hsum2 : ∑ d ∈ I2, d = z * B := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hBp.pos h),
      ← Finset.sum_mul, hs2]
  have hsum3 : ∑ d ∈ I3, d = w * (A * B) := by
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hAp.pos hBp.pos) h),
      ← Finset.sum_mul, hs3]
  rw [hs0, hsum1, hsum2, hsum3]

private lemma cov0_sym {x : ℕ} (hx : Cov0 x) : Cov0 (2304 - x) ∧ x ≤ 2304 := by
  dsimp only [Cov0] at hx ⊢; omega

private lemma cov0'_sym {w : ℕ} (hw : Cov0' w) : Cov0' (1149 - w) ∧ w ≤ 1149 := by
  dsimp only [Cov0'] at hw ⊢; omega

private lemma rep_U_half {A B t : ℕ} (hAlo : 1321 ≤ A) (hAhi : A ≤ 1709)
    (hAB : A < B) (hBhi : B ≤ 2298) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1)
    (htlo : 10 * A ≤ t) (hthi : t ≤ 1152 * (1 + A + B)) :
    ∃ x y z, Cov0 x ∧ Cov0 y ∧ Cov0 z ∧ x + y * A + z * B = t := by
  have hz0 : ∃ z0, (z0 = 0 ∨ (3 ≤ z0 ∧ z0 ≤ 1137) ∨ z0 = 1160) ∧
      z0 * B + 10 * A ≤ t ∧ t ≤ z0 * B + 1146 * A := by
    by_cases h1 : t ≤ 1146 * A
    · exact ⟨0, Or.inl rfl, by omega, by omega⟩
    · by_cases h2 : t ≤ 1146 * A + 1136 * B
      · set z0 := max 3 ((t - 1146 * A) / B + 1)
        have hz_lo : 3 ≤ z0 := le_max_left _ _
        have hdiv_le : (t - 1146 * A) / B ≤ 1136 :=
          Nat.div_le_of_le_mul (by omega)
        have hz_hi : z0 ≤ 1137 := by dsimp only [z0]; omega
        have hz_lt : t - 1146 * A < B * ((t - 1146 * A) / B + 1) :=
          Nat.lt_mul_div_succ (t - 1146 * A) (by omega)
        have hz_ge : (t - 1146 * A) / B + 1 ≤ z0 := le_max_right _ _
        have hzB_hi : t ≤ z0 * B + 1146 * A := by
          have hmul : B * ((t - 1146 * A) / B + 1) ≤ z0 * B := by
            rw [mul_comm z0 B]; exact Nat.mul_le_mul_left B hz_ge
          omega
        have hzB_lo : z0 * B + 10 * A ≤ t := by
          by_cases h3 : (t - 1146 * A) / B + 1 ≤ 3
          · have : z0 = 3 := by dsimp only [z0]; omega
            rw [this]; nlinarith
          · have : z0 = (t - 1146 * A) / B + 1 := by dsimp only [z0]; omega
            have hmd := Nat.mul_div_le (t - 1146 * A) B
            have hcomm : ((t - 1146 * A) / B + 1) * B = B * ((t - 1146 * A) / B) + B := by ring
            rw [this, hcomm]; omega
        exact ⟨z0, Or.inr (Or.inl ⟨hz_lo, hz_hi⟩), hzB_lo, hzB_hi⟩
      · exact ⟨1160, Or.inr (Or.inr rfl), by nlinarith, by nlinarith⟩
  obtain ⟨z0, hz0_ok, htp_lo, htp_hi⟩ := hz0
  set tp := t - z0 * B
  have htp_add : tp + z0 * B = t := Nat.sub_add_cancel (by omega)
  have htp_ge : 10 * A ≤ tp := by omega
  have htp_le : tp ≤ 1146 * A := by omega
  set q := tp / A
  set r := tp % A
  have hqr : A * q + r = tp := Nat.div_add_mod tp A
  have hr_lt : r < A := Nat.mod_lt tp (by omega)
  have hq_lo : 10 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hq_hi : q ≤ 1146 := Nat.div_le_of_le_mul (by nlinarith)
  by_cases hr2 : r ≤ 2
  · refine ⟨r + A, q - 1, z0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega,
      by dsimp only [Cov0]; omega, ?_⟩
    have hq1 : q - 1 + 1 = q := by omega
    calc (r + A) + (q - 1) * A + z0 * B
        = r + ((q - 1) + 1) * A + z0 * B := by ring
      _ = r + q * A + z0 * B := by rw [hq1]
      _ = tp + z0 * B := by rw [← hqr]; ring
      _ = t := htp_add
  · by_cases hr_ok : r ≤ 1146 ∨ 1158 ≤ r
    · refine ⟨r, q, z0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega,
        by dsimp only [Cov0]; omega, ?_⟩
      calc r + q * A + z0 * B = tp + z0 * B := by rw [← hqr]; ring
        _ = t := htp_add
    · have hr_gap : 1147 ≤ r ∧ r ≤ 1157 := by omega
      have hB : A + (B - A) = B := by omega
      by_cases hd12 : 12 ≤ B - A
      · refine ⟨r - (B - A), q - 1, z0 + 1, by dsimp only [Cov0]; omega,
          by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, ?_⟩
        have hq1 : q - 1 + 1 = q := by omega
        have hr1 : r - (B - A) + (B - A) = r := by omega
        calc (r - (B - A)) + (q - 1) * A + (z0 + 1) * B
            = (r - (B - A)) + (q - 1) * A + z0 * B + (A + (B - A)) := by rw [hB]; ring
          _ = ((r - (B - A)) + (B - A)) + ((q - 1) + 1) * A + z0 * B := by ring
          _ = r + q * A + z0 * B := by rw [hr1, hq1]
          _ = tp + z0 * B := by rw [← hqr]; ring
          _ = t := htp_add
      · have hd_lo : 2 ≤ B - A := by omega
        refine ⟨r - 7 * (B - A), q - 7, z0 + 7, by dsimp only [Cov0]; omega,
          by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, ?_⟩
        have hq7 : q - 7 + 7 = q := by omega
        have hr7 : r - 7 * (B - A) + 7 * (B - A) = r := by omega
        calc (r - 7 * (B - A)) + (q - 7) * A + (z0 + 7) * B
            = (r - 7 * (B - A)) + (q - 7) * A + z0 * B + 7 * (A + (B - A)) := by rw [hB]; ring
          _ = ((r - 7 * (B - A)) + 7 * (B - A)) + ((q - 7) + 7) * A + z0 * B := by ring
          _ = r + q * A + z0 * B := by rw [hr7, hq7]
          _ = tp + z0 * B := by rw [← hqr]; ring
          _ = t := htp_add

private lemma rep_U {A B t : ℕ} (hAlo : 1321 ≤ A) (hAhi : A ≤ 1709)
    (hAB : A < B) (hBhi : B ≤ 2298) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1)
    (htlo : 10 * A ≤ t) (hthi : t ≤ 2304 * (1 + A + B) - 10 * A) :
    ∃ x y z, Cov0 x ∧ Cov0 y ∧ Cov0 z ∧ x + y * A + z * B = t := by
  by_cases hhalf : t ≤ 1152 * (1 + A + B)
  · exact rep_U_half hAlo hAhi hAB hBhi hAodd hBodd htlo hhalf
  · obtain ⟨x, y, z, hx, hy, hz, hsum⟩ :=
      rep_U_half (t := 2304 * (1 + A + B) - t) hAlo hAhi hAB hBhi hAodd hBodd (by omega) (by omega)
    obtain ⟨hx', hx2⟩ := cov0_sym hx
    obtain ⟨hy', hy2⟩ := cov0_sym hy
    obtain ⟨hz', hz2⟩ := cov0_sym hz
    refine ⟨2304 - x, 2304 - y, 2304 - z, hx', hy', hz', ?_⟩
    have h1 : x + (2304 - x) = 2304 := by omega
    have h2 : y + (2304 - y) = 2304 := by omega
    have h3 : z + (2304 - z) = 2304 := by omega
    have htot : (x + y * A + z * B) + ((2304 - x) + (2304 - y) * A + (2304 - z) * B) =
        2304 * (1 + A + B) := by
      calc _ = (x + (2304 - x)) + (y + (2304 - y)) * A + (z + (2304 - z)) * B := by ring
        _ = 2304 + 2304 * A + 2304 * B := by rw [h1, h2, h3]
        _ = 2304 * (1 + A + B) := by ring
    rw [hsum] at htot
    omega

private lemma rep_A0_half {A B t : ℕ} (hAlo : 1321 ≤ A) (hAhi : A ≤ 1709)
    (hAB : A < B) (hBhi : B ≤ 2298) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1)
    (htlo : 10 * A ≤ t) (hthalf : 2 * t ≤ 2304 * (1 + A + B) + 1149 * (A * B)) :
    ∃ x y z w, Cov0 x ∧ Cov0 y ∧ Cov0 z ∧ Cov0' w ∧ x + y * A + z * B + w * (A * B) = t := by
  set SU := 2304 * (1 + A + B)
  by_cases hU : t ≤ SU - 10 * A
  · obtain ⟨x, y, z, hx, hy, hz, hsum⟩ := rep_U hAlo hAhi hAB hBhi hAodd hBodd htlo hU
    exact ⟨x, y, z, 0, hx, hy, hz, Or.inl (by omega), by simp [hsum]⟩
  · have hAB1 : A * B ≤ 1709 * B := Nat.mul_le_mul_right B hAhi
    have hAB2 : A * B ≤ A * 2298 := Nat.mul_le_mul_left A hBhi
    have h2AB : 2 * (A * B) + 20 * A ≤ SU := by dsimp only [SU]; nlinarith
    have hAB_pos : 0 < A * B := by nlinarith
    have hAB_lo : 1321 * 1322 ≤ A * B := by nlinarith
    set w0 := (t - 10 * A) / (A * B)
    set rem := (t - 10 * A) % (A * B)
    have hqr : (A * B) * w0 + rem = t - 10 * A := Nat.div_add_mod (t - 10 * A) (A * B)
    have hrem_lt : rem < A * B := Nat.mod_lt (t - 10 * A) hAB_pos
    have hw0_hi : w0 ≤ 1146 := by
      have hSU_le : 2304 * (1 + A + B) ≤ 6 * (A * B) := by omega
      have hsub : t - 10 * A ≤ t := Nat.sub_le t _
      exact Nat.div_le_of_le_mul (by omega)
    by_cases hw2 : w0 = 2
    · set u := rem + A * B + 10 * A
      have hu_lo : 10 * A ≤ u := by omega
      have hu_hi : u ≤ SU - 10 * A := by omega
      obtain ⟨x, y, z, hx, hy, hz, hsum⟩ := rep_U hAlo hAhi hAB hBhi hAodd hBodd hu_lo hu_hi
      refine ⟨x, y, z, 1, hx, hy, hz, Or.inl (by omega), ?_⟩
      rw [hsum]; dsimp only [u]; rw [hw2] at hqr; omega
    · set u := rem + 10 * A
      have hu_lo : 10 * A ≤ u := by omega
      have hu_hi : u ≤ SU - 10 * A := by omega
      obtain ⟨x, y, z, hx, hy, hz, hsum⟩ := rep_U hAlo hAhi hAB hBhi hAodd hBodd hu_lo hu_hi
      refine ⟨x, y, z, w0, hx, hy, hz, by dsimp only [Cov0']; omega, ?_⟩
      rw [hsum]; dsimp only [u]
      have : w0 * (A * B) = (A * B) * w0 := Nat.mul_comm _ _
      omega

private lemma rep_A0 {A B t : ℕ} (hAlo : 1321 ≤ A) (hAhi : A ≤ 1709)
    (hAB : A < B) (hBhi : B ≤ 2298) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1)
    (htlo : 10 * A ≤ t) (hthi : t ≤ 2304 * (1 + A + B) + 1149 * (A * B) - 10 * A) :
    ∃ x y z w, Cov0 x ∧ Cov0 y ∧ Cov0 z ∧ Cov0' w ∧ x + y * A + z * B + w * (A * B) = t := by
  set S0 := 2304 * (1 + A + B) + 1149 * (A * B)
  by_cases hhalf : 2 * t ≤ S0
  · exact rep_A0_half hAlo hAhi hAB hBhi hAodd hBodd htlo hhalf
  · obtain ⟨x, y, z, w, hx, hy, hz, hw, hsum⟩ :=
      rep_A0_half (t := S0 - t) hAlo hAhi hAB hBhi hAodd hBodd (by omega) (by omega)
    obtain ⟨hx', hx2⟩ := cov0_sym hx
    obtain ⟨hy', hy2⟩ := cov0_sym hy
    obtain ⟨hz', hz2⟩ := cov0_sym hz
    obtain ⟨hw', hw2⟩ := cov0'_sym hw
    refine ⟨2304 - x, 2304 - y, 2304 - z, 1149 - w, hx', hy', hz', hw', ?_⟩
    have h1 : x + (2304 - x) = 2304 := by omega
    have h2 : y + (2304 - y) = 2304 := by omega
    have h3 : z + (2304 - z) = 2304 := by omega
    have h4 : w + (1149 - w) = 1149 := by omega
    have htot : (x + y * A + z * B + w * (A * B)) +
        ((2304 - x) + (2304 - y) * A + (2304 - z) * B + (1149 - w) * (A * B)) = S0 := by
      calc _ = (x + (2304 - x)) + (y + (2304 - y)) * A + (z + (2304 - z)) * B +
              (w + (1149 - w)) * (A * B) := by ring
        _ = 2304 + 2304 * A + 2304 * B + 1149 * (A * B) := by rw [h1, h2, h3, h4]
        _ = S0 := by dsimp only [S0]; ring
    rw [hsum] at htot
    omega

private lemma rep_small {A B t : ℕ} (hAlo : 1321 ≤ A) (hAhi : A ≤ 1709)
    (hAB : A < B) (hBhi : B ≤ 2298) (hAodd : A % 2 = 1) (hBodd : B % 2 = 1)
    (htlt : t < 10 * A) (htmod : t % 12 = 6) :
    (∃ x y z, Cov0 x ∧ Cov0 y ∧ Cov0 z ∧ x + y * A + z * B = t) ∨
    (B + 1147 ≤ t ∧ t ≤ A + 1157) ∨
    (A + B + 1147 ≤ t ∧ t ≤ A + B + 1157 ∧ B + 1144 < 2 * A) := by
  by_cases h1 : t ≤ 2301
  · exact Or.inl ⟨t, 0, 0, by dsimp only [Cov0]; omega, Or.inl (by omega), Or.inl (by omega), by ring⟩
  by_cases h2 : t ≤ A + 2301
  · by_cases h2g : t < A + 1147 ∨ A + 1158 ≤ t
    · exact Or.inl ⟨t - A, 1, 0, by dsimp only [Cov0]; omega, Or.inl (by omega), Or.inl (by omega), by omega⟩
    · by_cases h2b : t < B + 1147
      · exact Or.inl ⟨t - B, 0, 1, by dsimp only [Cov0]; omega, Or.inl (by omega), Or.inl (by omega), by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  by_cases h3 : t ≤ B + 2301
  · exact Or.inl ⟨t - B, 0, 1, by dsimp only [Cov0]; omega, Or.inl (by omega), Or.inl (by omega), by omega⟩
  by_cases h4 : t ≤ A + B + 2301
  · by_cases h4g : t < A + B + 1147 ∨ A + B + 1158 ≤ t
    · exact Or.inl ⟨t - A - B, 1, 1, by dsimp only [Cov0]; omega, Or.inl (by omega), Or.inl (by omega), by omega⟩
    · by_cases h4b : 2 * A ≤ B + 1144
      · exact Or.inl ⟨t - 3 * A, 3, 0, by dsimp only [Cov0]; omega,
          by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
      · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  left
  set q := t / A
  set r := t % A
  have hqr : A * q + r = t := Nat.div_add_mod t A
  have hr_lt : r < A := Nat.mod_lt t (by omega)
  have hq_lo : 3 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hq_hi : q ≤ 9 :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr htlt)
  have hq_cases : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by omega
  rcases hq_cases with hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hqr
  · by_cases hr_ok : (3 ≤ r ∧ r ≤ 1146) ∨ 1158 ≤ r
    · exact ⟨r, 3, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
    · exact ⟨r, 3, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
  · by_cases hr2 : r ≤ 2
    · exact ⟨r + A, 3, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
    · by_cases hr_ok : r ≤ 1146 ∨ 1158 ≤ r
      · exact ⟨r, 4, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
      · by_cases hd12 : 12 ≤ B - A
        · exact ⟨r - (B - A), 3, 1, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
        · by_cases hd4 : 4 ≤ B - A
          · exact ⟨r - 3 * (B - A), 1, 3, by dsimp only [Cov0]; omega, Or.inl (by omega), by dsimp only [Cov0]; omega, by omega⟩
          · by_cases hr_in : r = 1148 ∨ r = 1156
            · exact ⟨r, 4, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
            · exact ⟨r - 6, 1, 3, by dsimp only [Cov0]; omega, Or.inl (by omega), by dsimp only [Cov0]; omega, by omega⟩
  · by_cases hr2 : r ≤ 2
    · exact ⟨r + A, 4, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
    · by_cases hr_ok : r ≤ 1146 ∨ 1158 ≤ r
      · exact ⟨r, 5, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
      · by_cases hd12 : 12 ≤ B - A
        · exact ⟨r - (B - A), 4, 1, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
        · by_cases hsp : r = 1157 ∧ B - A = 2
          · exact ⟨1149, 1, 4, by dsimp only [Cov0]; omega, Or.inl (by omega), by dsimp only [Cov0]; omega, by omega⟩
          · exact ⟨r - 5 * (B - A), 0, 5, by dsimp only [Cov0]; omega, Or.inl (by omega), by dsimp only [Cov0]; omega, by omega⟩
  · by_cases hr2 : r ≤ 2
    · exact ⟨r + A, 5, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
    · by_cases hr_ok : r ≤ 1146 ∨ 1158 ≤ r
      · exact ⟨r, 6, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
      · by_cases hd12 : 12 ≤ B - A
        · exact ⟨r - (B - A), 5, 1, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
        · by_cases hd4 : 4 ≤ B - A
          · exact ⟨r - 3 * (B - A), 3, 3, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by omega⟩
          · by_cases hr_in : r = 1148 ∨ r = 1156
            · exact ⟨r, 6, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
            · exact ⟨r - 6, 3, 3, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by omega⟩
  · by_cases hr2 : r ≤ 2
    · exact ⟨r + A, 6, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
    · by_cases hr_ok : r ≤ 1146 ∨ 1158 ≤ r
      · exact ⟨r, 7, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
      · by_cases hd12 : 12 ≤ B - A
        · exact ⟨r - (B - A), 6, 1, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
        · by_cases hd4 : 4 ≤ B - A
          · exact ⟨r - 3 * (B - A), 4, 3, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by omega⟩
          · exact ⟨r - 14, 0, 7, by dsimp only [Cov0]; omega, Or.inl (by omega), by dsimp only [Cov0]; omega, by omega⟩
  · by_cases hr2 : r ≤ 2
    · exact ⟨r + A, 7, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
    · by_cases hr_ok : r ≤ 1146 ∨ 1158 ≤ r
      · exact ⟨r, 8, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
      · by_cases hd12 : 12 ≤ B - A
        · exact ⟨r - (B - A), 7, 1, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
        · by_cases hd4 : 4 ≤ B - A
          · exact ⟨r - 3 * (B - A), 5, 3, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by omega⟩
          · by_cases hr_in : r = 1148 ∨ r = 1156
            · exact ⟨r, 8, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
            · exact ⟨r - 6, 5, 3, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, by omega⟩
  · by_cases hr2 : r ≤ 2
    · exact ⟨r + A, 8, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩
    · exact ⟨r, 9, 0, by dsimp only [Cov0]; omega, by dsimp only [Cov0]; omega, Or.inl (by omega), by omega⟩

/- ### Part 6: Fast finite checker for the low-B exceptions and 3 equation-route cases -/

private def inCov0B (x : ℕ) : Bool :=
  Nat.ble x 1 || (Nat.ble 3 x && Nat.ble x 1146) || (Nat.ble 1148 x && Nat.ble x 1149) ||
  (Nat.ble 1155 x && Nat.ble x 1156) || (Nat.ble 1158 x && Nat.ble x 2301) || (Nat.ble 2303 x && Nat.ble x 2304)

private lemma inCov0B_spec {x : ℕ} (h : inCov0B x = true) : Cov0 x := by
  simp only [inCov0B, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  dsimp only [Cov0]; omega

private def inCovABB (A B x : ℕ) : Bool :=
  inCov0B x || (Nat.ble A x && inCov0B (x - A)) ||
  (Nat.ble B x && inCov0B (x - B)) || (Nat.ble (A + B) x && inCov0B (x - (A + B)))

private lemma inCovABB_spec {A B x : ℕ} (hAp : A.Prime) (hBp : B.Prime)
    (hA : 1155 < A) (hAB : A < B) (h : inCovABB A B x = true) :
    ∃ T ⊆ A0 A B, ∑ d ∈ T, d = x := by
  simp only [inCovABB, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ((h0 | ⟨hAx, h1⟩) | ⟨hBx, h2⟩) | ⟨hABx, h3⟩
  · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (y := 0) (z := 0) (w := 0) hAp hBp hA hAB (inCov0B_spec h0)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    exact ⟨T, hT, by omega⟩
  · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (y := 1) (z := 0) (w := 0) hAp hBp hA hAB (inCov0B_spec h1)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    refine ⟨T, hT, ?_⟩
    have : x - A + 1 * A + 0 * B + 0 * (A * B) = x := by omega
    rw [hs]; exact this
  · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (y := 0) (z := 1) (w := 0) hAp hBp hA hAB (inCov0B_spec h2)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    refine ⟨T, hT, ?_⟩
    have : x - B + 0 * A + 1 * B + 0 * (A * B) = x := by omega
    rw [hs]; exact this
  · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (y := 1) (z := 1) (w := 0) hAp hBp hA hAB (inCov0B_spec h3)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    refine ⟨T, hT, ?_⟩
    have : x - (A + B) + 1 * A + 1 * B + 0 * (A * B) = x := by omega
    rw [hs]; exact this

private def ratio5B (A B c : ℕ) : Bool :=
  Nat.ble (2304 * A * B * c * (c + 2) * (c + 4))
    (2 * ((A - 1) * (B - 1) * (c - 1) * (c + 1) * (c + 3)) * 1155)

private def eq1_0 : List ℕ := [2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557]
private def eq1_1 : List ℕ := [2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647]
private def eq1_2 : List ℕ := [2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689]
private def eq1_3 : List ℕ := [2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731]
private def eq1_4 : List ℕ := [2741, 2749]
private def eq1_all : List ℕ := eq1_0 ++ eq1_1 ++ eq1_2 ++ eq1_3 ++ eq1_4

private def eq3_0 : List ℕ := [2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579]
private def eq3_1 : List ℕ := [2591, 2593, 2609, 2617, 2621, 2633]
private def eq3_all : List ℕ := eq3_0 ++ eq3_1

private def eq1_0C : PLift (eq1_0.all (fun x => eqXPQ (2304 * 1322 * 1328 * (x + 1)) (2 * (1155 * 1321 * 1327) * x) 19278 2478 x) = true) := ⟨by decide +kernel⟩
private def eq1_1C : PLift (eq1_1.all (fun x => eqXPQ (2304 * 1322 * 1328 * (x + 1)) (2 * (1155 * 1321 * 1327) * x) 19278 2478 x) = true) := ⟨by decide +kernel⟩
private def eq1_2C : PLift (eq1_2.all (fun x => eqXPQ (2304 * 1322 * 1328 * (x + 1)) (2 * (1155 * 1321 * 1327) * x) 19278 2478 x) = true) := ⟨by decide +kernel⟩
private def eq1_3C : PLift (eq1_3.all (fun x => eqXPQ (2304 * 1322 * 1328 * (x + 1)) (2 * (1155 * 1321 * 1327) * x) 19278 2478 x) = true) := ⟨by decide +kernel⟩
private def eq1_4C : PLift (eq1_4.all (fun x => eqXPQ (2304 * 1322 * 1328 * (x + 1)) (2 * (1155 * 1321 * 1327) * x) 19278 2478 x) = true) := ⟨by decide +kernel⟩
private def eq2_0C : PLift (eqXPQ (2304 * 1322 * 1374 * (2689 + 1)) (2 * (1155 * 1321 * 1373) * 2689) 18633 3846 2689 = true) := ⟨by decide +kernel⟩
private def eq3_0C : PLift (eq3_0.all (fun x => eqXPQ (2304 * 1362 * 1368 * (x + 1)) (2 * (1155 * 1361 * 1367) * x) 18438 2514 x) = true) := ⟨by decide +kernel⟩
private def eq3_1C : PLift (eq3_1.all (fun x => eqXPQ (2304 * 1362 * 1368 * (x + 1)) (2 * (1155 * 1361 * 1367) * x) 18438 2514 x) = true) := ⟨by decide +kernel⟩

private lemma eq1_mem {x : ℕ} (hx : x ∈ eq1_all) :
    eqXPQ (2304 * 1322 * 1328 * (x + 1)) (2 * (1155 * 1321 * 1327) * x) 19278 2478 x = true := by
  dsimp only [eq1_all] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((h | h) | h) | h) | h
  · exact List.all_eq_true.mp eq1_0C.down x h
  · exact List.all_eq_true.mp eq1_1C.down x h
  · exact List.all_eq_true.mp eq1_2C.down x h
  · exact List.all_eq_true.mp eq1_3C.down x h
  · exact List.all_eq_true.mp eq1_4C.down x h

private lemma eq3_mem {x : ℕ} (hx : x ∈ eq3_all) :
    eqXPQ (2304 * 1362 * 1368 * (x + 1)) (2 * (1155 * 1361 * 1367) * x) 18438 2514 x = true := by
  dsimp only [eq3_all] at hx
  simp only [List.mem_append] at hx
  rcases hx with h | h
  · exact List.all_eq_true.mp eq3_0C.down x h
  · exact List.all_eq_true.mp eq3_1C.down x h

private def isEqCase (A B t p2 : ℕ) : Bool :=
  (decide (A = 1321) && decide (B = 1327) && decide (t = 2478) && eq1_all.contains p2) ||
  (decide (A = 1321) && decide (B = 1373) && decide (t = 3846) && decide (p2 = 2689)) ||
  (decide (A = 1361) && decide (B = 1367) && decide (t = 2514) && eq3_all.contains p2)

private def p2OK (A B t p2 : ℕ) : Bool :=
  ratio5B A B p2 || smallG p2 || (Nat.ble p2 t && inCovABB A B (t - p2)) || isEqCase A B t p2

private def next6 (m : ℕ) : ℕ := m + (18 - m % 12) % 12

private def t1OK (A B : ℕ) : Bool :=
  let t := next6 (B + 1147)
  Nat.blt (A + 1157) t || filt A B t ||
  ((List.range 5).all (fun i => p2OK A B t (B + 2 + 2 * i)) &&
   (List.range ((2758 - (t - 1)) / 2 + 1)).all (fun i => p2OK A B t (t - 1 + 2 * i)))

private def t2OK (A B : ℕ) : Bool :=
  let t := next6 (A + B + 1147)
  Nat.blt (A + B + 1157) t || filt A B t ||
  ((List.range 5).all (fun i => p2OK A B t (B + 2 + 2 * i)) &&
   (List.range 10).all (fun i => p2OK A B t (A + B - 9 + 2 * i)))

private def checkA (A : ℕ) : Bool :=
  smallG A ||
  let Bhi := min 2169 (2 * A - 1144)
  (List.range ((Bhi - (A + 2)) / 2 + 1)).all (fun k =>
    let B := A + 2 + 2 * k
    Nat.ble Bhi B || smallG B || (t1OK A B && t2OK A B))

private def chk0 : PLift ((List.range 22).all (fun i => checkA (1321 + 2 * i)) = true) := ⟨by decide +kernel⟩
private def chk1 : PLift ((List.range 22).all (fun i => checkA (1365 + 2 * i)) = true) := ⟨by decide +kernel⟩
private def chk2 : PLift ((List.range 22).all (fun i => checkA (1409 + 2 * i)) = true) := ⟨by decide +kernel⟩
private def chk3 : PLift ((List.range 20).all (fun i => checkA (1453 + 2 * i)) = true) := ⟨by decide +kernel⟩

private lemma checkA_all {A : ℕ} (hlo : 1321 ≤ A) (hhi : A < 1493) (hodd : A % 2 = 1) :
    checkA A = true := by
  by_cases h1 : A < 1365
  · have hm : (A - 1321) / 2 ∈ List.range 22 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp chk0.down _ hm
    rwa [show 1321 + 2 * ((A - 1321) / 2) = A by omega] at h
  by_cases h2 : A < 1409
  · have hm : (A - 1365) / 2 ∈ List.range 22 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp chk1.down _ hm
    rwa [show 1365 + 2 * ((A - 1365) / 2) = A by omega] at h
  by_cases h3 : A < 1453
  · have hm : (A - 1409) / 2 ∈ List.range 22 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp chk2.down _ hm
    rwa [show 1409 + 2 * ((A - 1409) / 2) = A by omega] at h
  · have hm : (A - 1453) / 2 ∈ List.range 20 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp chk3.down _ hm
    rwa [show 1453 + 2 * ((A - 1453) / 2) = A by omega] at h

/- ### Part 7: Main theorem closing the entire band [1321, 1493) -/

set_option maxHeartbeats 1600000 in
private lemma band_main :
    WCloses [(3,1,true),(5,1,true),(7,1,true),(11,1,true)] 1321 1493 5 (10^21) := by
  intro xs ys hup ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt0 hweird _hPrim
  have hn_lt : n < 1000000000000000000000 := hn_lt0
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨A, e⟩, _ | ⟨⟨B, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩⟩ <;>
    simp at hlen
  have hA_hi : A < 1493 := by
    rcases hup with h0 | h
    · omega
    · exact h (A, e) (by simp)
  simp only [List.foldr] at hys
  rcases hys with ⟨hA_lo, _, hAp, hAodd_p, he_pos, hAB2, _, hBp, hBodd_p, ha1_pos,
    hp2_C, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos,
    hp34, _, hp4_p, hp4_odd, ha4_pos, _⟩
  have hAodd : A % 2 = 1 := Nat.odd_iff.mp hAodd_p
  have hBodd : B % 2 = 1 := Nat.odd_iff.mp hBodd_p
  have hp2_mod : p2 % 2 = 1 := Nat.odd_iff.mp hp2_odd
  have hn_eq0 : n = 1155 * A ^ e * B ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq0 : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE A e * (sigmaPE B a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * 1))))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by ring
      _ = 2304 * sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
        rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq0]
    have h1 := pow_pos hAp.pos e
    have h2 := pow_pos hBp.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    have h5 := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (1155 * A ^ e * B ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      2304 * sigmaPE A e * sigmaPE B a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq0, ← hsig_eq0]; exact hAb_div
  have hB_lt : B < 2169 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio5 (b1 := 1321) (b2 := 2169) (b3 := 2171) (b4 := 2173)
      (b5 := 2175) (by decide) (by decide) (by decide) (by decide) (by decide)
      hA_lo (by omega) (by omega) (by omega) (by omega) (by decide)))
  have hA_le_pow : A ≤ A ^ e := by simpa using Nat.pow_le_pow_right hAp.pos he_pos
  have hB_le_pow : B ≤ B ^ a1 := by simpa using Nat.pow_le_pow_right hBp.pos ha1_pos
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos
  have he1 : e = 1 := by
    by_contra hne
    have hq2 : A ^ 2 ≤ A ^ e := Nat.pow_le_pow_right hAp.pos (by omega)
    have h1 : 1155 * 1321 ^ 2 * 1323 * 1325 * 1327 * 1329 ≤ n := by
      rw [hn_eq0]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 (le_trans (Nat.pow_le_pow_left hA_lo 2) hq2))
        (le_trans (by omega) hB_le_pow)) (le_trans (by omega) hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    have hbig : 1000000000000000000000 ≤ 1155 * 1321 ^ 2 * 1323 * 1325 * 1327 * 1329 := by decide
    omega
  have ha11 : a1 = 1 := by
    by_contra hne
    have hq2 : B ^ 2 ≤ B ^ a1 := Nat.pow_le_pow_right hBp.pos (by omega)
    have h1 : 1155 * 1321 * 1323 ^ 2 * 1325 * 1327 * 1329 ≤ n := by
      rw [hn_eq0]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 (le_trans hA_lo hA_le_pow))
        (le_trans (Nat.pow_le_pow_left (by omega) 2) hq2)) (le_trans (by omega) hp2_le_pow))
        (le_trans (by omega) hp3_le_pow)) (le_trans (by omega) hp4_le_pow)
    have hbig : 1000000000000000000000 ≤ 1155 * 1321 * 1323 ^ 2 * 1325 * 1327 * 1329 := by decide
    omega
  subst he1; subst ha11
  have hn_eq : n = 1155 * A * B * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [hn_eq0]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE A 1 * sigmaPE B 1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := hsig_eq0
  have hp2_lt : p2 < 2758 := by
    by_contra hge
    exact absurd hAb_raw (not_lt.mpr (ratio5 (b1 := 1321) (b2 := 1323) (b3 := 2758) (b4 := 2760)
      (b5 := 2762) (by decide) (by decide) (by decide) (by decide) (by decide)
      hA_lo (by omega) (by omega) (by omega) (by omega) (by decide)))
  have hbase : 1155 * A * B * p2 * p3 * p4 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp2_le_pow) hp3_le_pow) hp4_le_pow
  have hp3_lt : p3 < 19400 := by
    by_contra hge
    have h1 : 1155 * 1321 * 1323 * 1325 * 19400 * 19400 ≤ 1155 * A * B * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hA_lo) (by omega)) (by omega)) (by omega)) (by omega)
    have hbig : 1000000000000000000000 ≤ 1155 * 1321 * 1323 * 1325 * 19400 * 19400 := by decide
    omega
  have hp4_lt : p4 < 285000 := by
    by_contra hge
    have h1 : 1155 * 1321 * 1323 * 1325 * 1327 * 285000 ≤ 1155 * A * B * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 1155 hA_lo) (by omega)) (by omega)) (by omega)) (by omega)
    have hbig : 1000000000000000000000 ≤ 1155 * 1321 * 1323 * 1325 * 1327 * 285000 := by decide
    omega
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    sigma_tail3 (C := 1325) (by decide) (by decide) (by omega) (by omega) (by omega)
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul hAodd_p).mul hBodd_p).mul
        (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd) |>.mul (Odd.pow hp4_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  set d1 := 1155 * A * B with hd1_def
  set P := p2 ^ a2 * p3 ^ a3 * p4 ^ a4 with hP_def
  have hn_d1 : n = d1 * P := by rw [hn_eq]; ring
  have hA0_sum : ∑ d ∈ A0 A B, d = 2304 * (1 + A + B) + 1149 * (A * B) :=
    A0_sum hAp hBp (by omega) (by omega)
  have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by
    show sigmaPE p 0 + p ^ (0 + 1) = p + 1; simp [sigmaPE, add_comm]
  have hsig_d1 : (∑ d ∈ A0 A B, d) + d1 = 2304 * sigmaPE A 1 * sigmaPE B 1 := by
    rw [hA0_sum, hd1_def, hs1, hs1]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d =
      ((∑ d ∈ A0 A B, d) + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by
    rw [hsig_eq, hsig_d1]; ring
  have hA0_div : ∀ d ∈ A0 A B, d ∣ d1 ∧ d < d1 := A0_div (by omega) (by omega)
  have hq_pos : 0 < P :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)) (pow_pos hp4_p.pos a4)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 A B ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  have hndvd_d1 : ∀ p, p.Prime → B + 2 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have h1 := Nat.le_of_dvd (by decide) h1155
        have h2 : p ≠ 1155 := fun h => by rw [h] at hp; exact absurd hp (by norm_num)
        omega
      · have := Nat.le_of_dvd hAp.pos hA; omega
    · have := Nat.le_of_dvd hBp.pos hB; omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p hp2_C
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  have hndvd_d1_p4 : ¬ p4 ∣ d1 := hndvd_d1 p4 hp4_p (by omega)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 10 * A ≤ Δ
    · set LL := 10 * A
      have hLLpos : 0 < LL := by omega
      have hA0_cov_main : ∀ t, LL ≤ t → t ≤ (∑ d ∈ A0 A B, d) - LL → ∃ T ⊆ A0 A B, ∑ d ∈ T, d = t := by
        intro t ht1 ht2
        rw [hA0_sum] at ht2
        obtain ⟨x, y, z, w, hx, hy, hz, hw, hsum⟩ :=
          rep_A0 hA_lo (by omega) (by omega) (by omega) hAodd hBodd ht1 ht2
        obtain ⟨T, hT, hs⟩ := sum_A0_of_4 hAp hBp (by omega) (by omega) hx hy hz hw
        exact ⟨T, hT, by rw [hs, hsum]⟩
      have hS0_ge : 2000000000 ≤ ∑ d ∈ A0 A B, d := by
        rw [hA0_sum]
        have h1 : 1321 * 1323 ≤ A * B := Nat.mul_le_mul hA_lo (by omega)
        clear * - h1; omega
      have hndvd_A0_p2 : ∀ d ∈ A0 A B, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * LL + p2 * LL ≤ (∑ d ∈ A0 A B, d) + 1 := by
        have h1 : p2 * LL ≤ 2758 * (10 * 1493) := Nat.mul_le_mul hp2_lt.le (by dsimp only [LL]; omega)
        dsimp only [LL] at h1 ⊢; clear * - h1 hS0_ge hA_hi; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym hLLpos (by omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hA1_div : ∀ d ∈ A1, d ∣ d1 * p2 ^ a2 ∧ d < d1 * p2 ^ a2 := by
        intro d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el d hd
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        refine ⟨Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj), ?_⟩
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j))
          (Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj))
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 2000000000 * 1325 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum]
        exact Nat.mul_le_mul hS0_ge (le_trans (by omega) (le_trans hp2_le_pow (sigmaPE_ge_pow p2 a2)))
      have hstep3 : 2 * LL + p3 * LL ≤ (∑ d ∈ A1, d) + 1 := by
        have h1 : p3 * LL ≤ 19400 * (10 * 1493) := Nat.mul_le_mul hp3_lt.le (by dsimp only [LL]; omega)
        dsimp only [LL] at h1 ⊢; clear * - h1 hS1_ge hA_hi; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym hLLpos (by omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_div : ∀ d ∈ A2, d ∣ d1 * p2 ^ a2 * p3 ^ a3 ∧ d < d1 * p2 ^ a2 * p3 ^ a3 := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨hy_dvd, hy_lt⟩ := hA1_div y hy
        refine ⟨Nat.mul_dvd_mul hy_dvd (Nat.pow_dvd_pow p3 hk), ?_⟩
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hy_lt (pow_pos hp3_p.pos k))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk))
      have hndvd_A2_p4 : ∀ d ∈ A2, ¬ p4 ∣ d := by
        intro d hd hdiv
        obtain ⟨y, hy, k, _, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el y hy
        rcases hp4_p.dvd_mul.mp hdiv with hxd | hp3d
        · rcases hp4_p.dvd_mul.mp hxd with hxd' | hp2d
          · exact hndvd_d1_p4 (dvd_trans hxd' (hA0_div x hx).1)
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
      have hS2_ge : 2000000000 * 1325 * 1327 ≤ ∑ d ∈ A2, d := by
        rw [hA2_sum]
        exact Nat.mul_le_mul hS1_ge (le_trans (by omega) (le_trans hp3_le_pow (sigmaPE_ge_pow p3 a3)))
      have hstep4 : 2 * LL + p4 * LL ≤ (∑ d ∈ A2, d) + 1 := by
        have h1 : p4 * LL ≤ 285000 * (10 * 1493) := Nat.mul_le_mul hp4_lt.le (by dsimp only [LL]; omega)
        dsimp only [LL] at h1 ⊢; clear * - h1 hS2_ge hA_hi; omega
      obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
        cover_mul_prime_pow_sym hLLpos (by omega) hndvd_A2_p4 hstep4
          (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) a4
      have hA3_sub_n : A3 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨z, hz, l, hl, rfl⟩ := hA3_el d hd
        obtain ⟨hz_dvd, hz_lt⟩ := hA2_div z hz
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']; exact Nat.mul_dvd_mul hz_dvd (Nat.pow_dvd_pow p4 hl)
        · rw [hn_d1']
          exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hz_lt (pow_pos hp4_p.pos l))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hl))
      have hS3_eq : (∑ d ∈ A2, d) * sigmaPE p4 a4 =
          (∑ d ∈ A0 A B, d) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by
        rw [hA2_sum, hA1_sum]; ring
      have hd1_ge : LL ≤ d1 := by
        have h1 : LL ≤ 1155 * A := by dsimp only [LL]; omega
        rw [hd1_def]; exact le_trans h1 (Nat.le_mul_of_pos_right _ hBp.pos)
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) + d1 ≤ 2 * (d1 * P) := by
        have h := Nat.mul_le_mul_left d1
          (show sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 + 1 ≤ 2 * P from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 + 1) := by ring
          _ ≤ d1 * (2 * P) := h
          _ = 2 * (d1 * P) := by ring
      have hsplitS : ((∑ d ∈ A0 A B, d) + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) =
          (∑ d ∈ A0 A B, d) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) +
            d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A2, d) * sigmaPE p4 a4 - LL := by
        rw [hS3_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS, hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA3_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA3_sub_n, hs⟩
    · have hsmall := rep_small hA_lo (by omega) (by omega) (by omega) hAodd hBodd (by omega) hDel_mod12
      have hins : ∀ x, (∃ T ⊆ A0 A B, ∑ d ∈ T, d = x) → x + p2 = Δ →
          ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
        intro x ⟨T, hT, hs⟩ hx
        have hp2_notMem : p2 ∉ T := fun hmem => hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_dvd : p2 ∣ P :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self p2 (by omega)) _) _
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hle : p2 ≤ P := Nat.le_of_dvd hq_pos hp2_dvd
          have hd1_2 : 2 ≤ d1 := by
            rw [hd1_def, mul_assoc]
            exact le_trans (by decide : 2 ≤ 1155) (Nat.le_mul_of_pos_right 1155 (Nat.mul_pos hAp.pos hBp.pos))
          have h2 : 2 * P ≤ d1 * P := Nat.mul_le_mul_right P hd1_2
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          rw [hn_d1]; clear * - hle h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]; omega
      have hP3 : ¬ 3 ∣ P := by
        rw [hP_def]
        intro h
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h12 | h4
        · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h12 with h2 | h3
          · rcases hp2_p.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h2) with h | h
            · exact absurd h (by decide)
            · omega
          · rcases hp3_p.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h3) with h | h
            · exact absurd h (by decide)
            · omega
        · rcases hp4_p.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h4) with h | h
          · exact absurd h (by decide)
          · omega
      have hD_filt : Δ + 2 * (1155 * (A * B * P)) =
          2304 * ((sigmaPE A 1 * sigmaPE B 1) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) := by
        have h2 : n = 1155 * (A * B * P) := by rw [hn_d1, hd1_def]; ring
        have h3 : ∑ d ∈ n.divisors, d =
            2304 * ((sigmaPE A 1 * sigmaPE B 1) * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)) := by
          rw [hsig_eq]; ring
        have h1 := hAb_div
        dsimp only [Δ]; clear * - h1 h2 h3; omega
      have huse_p2OK : p2OK A B Δ p2 = true → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
        intro hok
        simp only [p2OK, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hok
        rcases hok with ((hr5 | hsm) | ⟨hpt, hcv⟩) | heqc
        · simp only [ratio5B, Nat.ble_eq] at hr5
          exfalso
          have hr5' : 2304 * A * B * p2 * (p2 + 2) * (p2 + 4) ≤
              2 * ((A - 1) * (B - 1) * (p2 - 1) * (p2 + 2 - 1) * (p2 + 4 - 1)) * 1155 := by
            have e1 : p2 + 2 - 1 = p2 + 1 := by omega
            have e2 : p2 + 4 - 1 = p2 + 3 := by omega
            rw [e1, e2]; exact hr5
          exact absurd hAb_raw (not_lt.mpr (ratio5 (b1 := A) (b2 := B) (b3 := p2) (b4 := p2 + 2)
            (b5 := p2 + 4) (by omega) (by omega) (by omega) (by omega) (by omega)
            le_rfl le_rfl le_rfl (by omega) (by omega) hr5'))
        · exact (smallG_spec hp2_p hsm).elim
        · exact hins (Δ - p2) (inCovABB_spec hAp hBp (by omega) (by omega) hcv) (by omega)
        · exfalso
          have hsqp : ∀ {p a : ℕ}, p.Prime → B + 2 ≤ p → 2 ≤ a → (B + 2) * (B + 2) ≤ p ^ a :=
            fun hp hc ha => le_trans (Nat.mul_le_mul hc hc)
              (by rw [← sq]; exact Nat.pow_le_pow_right hp.pos ha)
          have hrunEq : ∀ t cap3, Δ = t →
              1000000000000000000000 ≤ d1 * (B + 2) * (B + 2) * (B + 2) * (B + 2) →
              1000000000000000000000 ≤ d1 * (B + 2) * cap3 * cap3 →
              eqXPQ (2304 * (A + 1) * (B + 1) * (p2 + 1)) (2 * (1155 * A * B) * p2) cap3 t p2 = true →
              False := by
            intro t cap3 hDt hbig21 hcap3 heqx
            have hp3_c : p3 < cap3 := by
              by_contra hge
              rw [hd1_def] at hcap3
              have h1 : 1155 * A * B * (B + 2) * cap3 * cap3 ≤ 1155 * A * B * p2 * p3 * p4 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hp2_C) (by omega)) (by omega)
              exact absurd (lt_of_le_of_lt (le_trans hcap3 (le_trans h1 hbase)) hn_lt) (lt_irrefl _)
            have hexp : a2 = 1 ∧ a3 = 1 ∧ a4 = 1 := by
              by_contra hne
              have hsq2 : (B + 2) * (B + 2) ≤ p2 ^ a2 ∨ (B + 2) * (B + 2) ≤ p3 ^ a3 ∨
                  (B + 2) * (B + 2) ≤ p4 ^ a4 := by
                by_cases h2 : 2 ≤ a2
                · exact Or.inl (hsqp hp2_p hp2_C h2)
                by_cases h3 : 2 ≤ a3
                · exact Or.inr (Or.inl (hsqp hp3_p (by omega) h3))
                by_cases h4 : 2 ≤ a4
                · exact Or.inr (Or.inr (hsqp hp4_p (by omega) h4))
                exact absurd ⟨by omega, by omega, by omega⟩ hne
              have h4 := four_le (le_trans hp2_C hp2_le_pow) (le_trans (by omega) hp3_le_pow)
                (le_trans (by omega) hp4_le_pow) hsq2
              have h5 : d1 * ((B + 2) * (B + 2) * (B + 2) * (B + 2)) ≤ n := by
                rw [hn_d1, hP_def]; exact Nat.mul_le_mul_left d1 h4
              have h6 : d1 * (B + 2) * (B + 2) * (B + 2) * (B + 2) =
                  d1 * ((B + 2) * (B + 2) * (B + 2) * (B + 2)) := by ring
              clear * - h5 h6 hn_lt hbig21; omega
            obtain ⟨rfl, rfl, rfl⟩ := hexp
            have e1 : ∑ d ∈ n.divisors, d = 2304 * (A + 1) * (B + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
              rw [hsig_eq, hs1, hs1, hs1, hs1, hs1]
            have e2 : 2 * n = 2 * (1155 * A * B) * p2 * p3 * p4 := by rw [hn_eq]; ring
            have h1 := hAb_div
            have heq : 2304 * (A + 1) * (B + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
                2 * (1155 * A * B) * p2 * p3 * p4 + t := by
              have : Δ = (∑ d ∈ n.divisors, d) - 2 * n := rfl
              clear * - e1 e2 h1 hDt this; omega
            exact eqX_spec heqx hp2_odd hp3_odd (by omega) hp3_c (by omega) heq
          simp only [isEqCase, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at heqc
          rcases heqc with (⟨⟨⟨hAe, hBe⟩, hDe⟩, hmem⟩ | ⟨⟨⟨hAe, hBe⟩, hDe⟩, hp2e⟩) | ⟨⟨⟨hAe, hBe⟩, hDe⟩, hmem⟩
          · subst hAe hBe
            have hmem' : p2 ∈ eq1_all := List.contains_iff_mem.mp hmem
            exact hrunEq 2478 19278 hDe (by dsimp only [d1]; decide) (by dsimp only [d1]; decide) (eq1_mem hmem')
          · subst hAe hBe hp2e
            exact hrunEq 3846 18633 hDe (by dsimp only [d1]; decide) (by dsimp only [d1]; decide) eq2_0C.down
          · subst hAe hBe
            have hmem' : p2 ∈ eq3_all := List.contains_iff_mem.mp hmem
            exact hrunEq 2514 18438 hDe (by dsimp only [d1]; decide) (by dsimp only [d1]; decide) (eq3_mem hmem')
      rcases hsmall with ⟨x, y, z, hx, hy, hz, hsum⟩ | hT1 | hT2
      · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (w := 0) hAp hBp (by omega) (by omega) hx hy hz (Or.inl (by omega))
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, by omega⟩
      · have hB_low : B < min 2169 (2 * A - 1144) := by omega
        have hckA := checkA_all hA_lo hA_hi hAodd
        simp only [checkA, Bool.or_eq_true] at hckA
        rcases hckA with hsmA | hallB
        · exact (smallG_spec hAp hsmA).elim
        · have hkB : (B - (A + 2)) / 2 ∈ List.range ((min 2169 (2 * A - 1144) - (A + 2)) / 2 + 1) :=
            List.mem_range.mpr (by omega)
          have hckB := List.all_eq_true.mp hallB _ hkB
          rw [show A + 2 + 2 * ((B - (A + 2)) / 2) = B by omega] at hckB
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hckB
          rcases hckB with (hgeB | hsmB) | ⟨ht1, _⟩
          · omega
          · exact (smallG_spec hBp hsmB).elim
          · by_cases hp2_mid : B + 11 ≤ p2 ∧ p2 + 3 ≤ Δ
            · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (y := 0) (z := 0) (w := 0) hAp hBp (by omega) (by omega)
                (show Cov0 (Δ - p2) by dsimp only [Cov0]; omega)
                (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
              exact hins (Δ - p2) ⟨T, hT, by omega⟩ (by omega)
            · have hΔ_eq : next6 (B + 1147) = Δ := by dsimp only [next6]; omega
              simp only [t1OK, hΔ_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at ht1
              rcases ht1 with (hgt | hfl) | ⟨hw1, hw2⟩
              · omega
              · exact (filt_spec hP3 hD_filt hfl).elim
              · by_cases hsmallp2 : p2 ≤ B + 10
                · have hi : (p2 - (B + 2)) / 2 ∈ List.range 5 := List.mem_range.mpr (by omega)
                  have hp := List.all_eq_true.mp hw1 _ hi
                  rw [show B + 2 + 2 * ((p2 - (B + 2)) / 2) = p2 by omega] at hp
                  exact huse_p2OK hp
                · have hi : (p2 - (Δ - 1)) / 2 ∈ List.range ((2758 - (Δ - 1)) / 2 + 1) :=
                    List.mem_range.mpr (by omega)
                  have hp := List.all_eq_true.mp hw2 _ hi
                  rw [show Δ - 1 + 2 * ((p2 - (Δ - 1)) / 2) = p2 by omega] at hp
                  exact huse_p2OK hp
      · by_cases hp2_m1 : B + 11 ≤ p2 ∧ p2 ≤ B + 1144
        · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (y := 1) (z := 0) (w := 0) hAp hBp (by omega) (by omega)
            (show Cov0 (Δ - p2 - A) by dsimp only [Cov0]; omega)
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          refine hins (Δ - p2) ⟨T, hT, ?_⟩ (by omega)
          have : Δ - p2 - A + 1 * A + 0 * B + 0 * (A * B) = Δ - p2 := by omega
          rw [hs]; exact this
        by_cases hp2_m2 : B + 1145 ≤ p2 ∧ p2 + 11 ≤ A + B
        · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (y := 0) (z := 0) (w := 0) hAp hBp (by omega) (by omega)
            (show Cov0 (Δ - p2) by dsimp only [Cov0]; omega)
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          exact hins (Δ - p2) ⟨T, hT, by omega⟩ (by omega)
        by_cases hp2_m3 : A + B + 11 ≤ p2
        · obtain ⟨T, hT, hs⟩ := sum_A0_of_4 (y := 0) (z := 0) (w := 0) hAp hBp (by omega) (by omega)
            (show Cov0 (Δ - p2) by dsimp only [Cov0]; omega)
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
          exact hins (Δ - p2) ⟨T, hT, by omega⟩ (by omega)
        have hB_low : B < min 2169 (2 * A - 1144) := by omega
        have hckA := checkA_all hA_lo hA_hi hAodd
        simp only [checkA, Bool.or_eq_true] at hckA
        rcases hckA with hsmA | hallB
        · exact (smallG_spec hAp hsmA).elim
        · have hkB : (B - (A + 2)) / 2 ∈ List.range ((min 2169 (2 * A - 1144) - (A + 2)) / 2 + 1) :=
            List.mem_range.mpr (by omega)
          have hckB := List.all_eq_true.mp hallB _ hkB
          rw [show A + 2 + 2 * ((B - (A + 2)) / 2) = B by omega] at hckB
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hckB
          rcases hckB with (hgeB | hsmB) | ⟨_, ht2⟩
          · omega
          · exact (smallG_spec hBp hsmB).elim
          · have hΔ_eq : next6 (A + B + 1147) = Δ := by dsimp only [next6]; omega
            simp only [t2OK, hΔ_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at ht2
            rcases ht2 with (hgt | hfl) | ⟨hw1, hw2⟩
            · omega
            · exact (filt_spec hP3 hD_filt hfl).elim
            · have hp2_ok : p2OK A B Δ p2 = true := by
                by_cases hsmallp2 : p2 ≤ B + 10
                · have hi : (p2 - (B + 2)) / 2 ∈ List.range 5 := List.mem_range.mpr (by omega)
                  have hp := List.all_eq_true.mp hw1 _ hi
                  rwa [show B + 2 + 2 * ((p2 - (B + 2)) / 2) = p2 by omega] at hp
                · have hi : (p2 - (A + B - 9)) / 2 ∈ List.range 10 := List.mem_range.mpr (by omega)
                  have hp := List.all_eq_true.mp hw2 _ hi
                  rwa [show A + B - 9 + 2 * ((p2 - (A + B - 9)) / 2) = p2 by omega] at hp
              exact huse_p2OK hp2_ok
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Sym1321

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  Erdos470Sym1321.band_main
