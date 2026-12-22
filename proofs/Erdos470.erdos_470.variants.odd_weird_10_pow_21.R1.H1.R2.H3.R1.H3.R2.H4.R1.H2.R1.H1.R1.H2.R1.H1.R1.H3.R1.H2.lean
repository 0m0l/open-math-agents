import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 2, true), (7, 1, false), (11, 1, false), (17, 4, false)] 33 4 (10 ^ 21)

-- The initial block 3^2 * 7 * 11 * 17 covers [7,10676]. Small disjoint
-- lists of divisors maintain a central interval when those valuations grow.
-- Lift through the last four primes and use the complement of the excess.
-- For the gaps 2,5,6, certify inverse residues after the first two primes.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddNineTimesSeventeenFourth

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

private def Cover (m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, 779*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 7 ≤ t → t ≤ (∑ d ∈ A, d) - 7 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def initial : List ℕ :=
  [3927,1683,1309,1071,693,561,357,231,187,153,119,99,77,63,51,33,21,17,11,9,7,3,1]

private lemma initial_cover : Cover 11781 := by
  have hn := nodup_of_nodupBool (by decide +kernel : nodupBool initial = true)
  have hsum : (∑ d ∈ initial.toFinset, d) = 10683 := by
    rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun']; decide +kernel
  have hsub : initial.toFinset ⊆ (11781 : ℕ).properDivisors := by
    have ck : initial.all (fun d => decide (11781 % d = 0 ∧ d < 11781)) = true := by decide +kernel
    intro d hd
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck d (List.mem_toFinset.mp hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hmid : (7,10676) ∈ subsetSumIvs initial := by decide +kernel
  refine ⟨_, hsub, by omega, ?_⟩
  rw [hsum]
  exact fun t ht ht' => validIvs_subsetSumIvs initial hn _ hmid t ht ht'

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 13 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 7 ≤ t → t ≤ ys.sum - 7 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 7 ≤ t → t ≤ (ds ++ ys).sum - 7 →
      ∃ T ⊆ (ds ++ ys).toFinset, ∑ d ∈ T, d = t := by
  induction ds generalizing ys with
  | nil => simpa using hy
  | cons d ds ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hmove : (d :: ds ++ ys).Perm (ds ++ d :: ys) := by
      rw [List.cons_append]
      exact (List.perm_middle).symm
    have hnd' := hmove.nodup_iff.mp hnd
    have hdn : d ∉ ys.toFinset := by
      have hh := (List.nodup_append.mp hnd').2.1
      simpa using (List.nodup_cons.mp hh).1
    have hnext : grow ds (d :: ys).sum = true := by
      rw [List.sum_cons, add_comm]; exact hg.2
    have hsets : (d :: ds ++ ys).toFinset = (ds ++ d :: ys).toFinset := by
      ext x
      rw [List.mem_toFinset, List.mem_toFinset]
      exact hmove.mem_iff
    rw [hmove.sum_eq, hsets]
    apply ih _ hnd' hnext
    intro t ht ht'
    rw [List.sum_cons] at ht'
    rw [List.toFinset_cons]
    by_cases hle : t ≤ ys.sum - 7
    · obtain ⟨T,hT,hs⟩ := hy t ht hle
      exact ⟨T,hT.trans (Finset.subset_insert _ _),hs⟩
    · obtain ⟨T,hT,hs⟩ := hy (t-d) (by omega) (by omega)
      refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
      rw [Finset.sum_insert (fun h => hdn (hT h)),hs]; omega

private lemma grow_scaled {w : ℕ} (hw : 0 < w) (ds : List ℕ) {S T : ℕ}
    (hg : grow ds S = true) (h : w*S ≤ T) : grow (ds.map (w * ·)) T = true := by
  induction ds generalizing S T with
  | nil => rfl
  | cons d ds ih =>
    simp only [grow, List.map_cons, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
    have hc := (Nat.mul_le_mul_left w hg.1).trans h
    rw [mul_add] at hc
    refine ⟨by omega, ih hg.2 ?_⟩
    rw [mul_add]; omega

private def Layer (p : ℕ) (ds : List ℕ) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, 11781 % d ≠ 0 ∧ (11781*p) % d = 0 ∧ d < 11781*p) ∧
  grow ds 9177 = true ∧ 779*(11781*p) ≤ 1000*(ds.sum+9177)

private lemma extend {m p : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : 11781 ∣ m)
    (hc : Cover m) (hl : Layer p ds) : Cover (m*p) := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := by omega
  obtain ⟨hp,hnd,htests,hg,hs⟩ := hl
  obtain ⟨A,hA,hsize,hiv⟩ := hc
  let extra := ds.map (w * ·)
  have hs0 : w * 9177 ≤ A.toList.sum := by
    rw [Finset.sum_toList]; simpa using (show w * 9177 ≤ ∑ d ∈ A, d by omega)
  have hnew : ∀ d ∈ extra, ¬d ∣ m ∧ d ∈ (m*p).properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxm,hxd,hlt⟩ := htests x hx
    rw [hw, mul_comm 11781 w, mul_assoc]
    refine ⟨fun hv => hxm (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left hw' hv)), ?_⟩
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (Nat.dvd_of_mod_eq_zero hxd),
      Nat.mul_lt_mul_of_pos_left hlt hw'⟩
  have hnodup : (extra ++ A.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hw' h), Finset.nodup_toList _, ?_⟩
    intro d hd x hx hdx
    subst x
    exact (hnew d hd).1 (Nat.mem_properDivisors.mp (hA (Finset.mem_toList.mp hx))).1
  have hsub : (extra ++ A.toList).toFinset ⊆ (m*p).properDivisors := by
    intro d hd
    rcases List.mem_append.mp (List.mem_toFinset.mp hd) with h|h
    · exact (hnew d h).2
    · obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp (hA (Finset.mem_toList.mp h))
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdv _, hlt.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  have hsum : (∑ d ∈ (extra ++ A.toList).toFinset, d) = (extra ++ A.toList).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  refine ⟨_, hsub, ?_, ?_⟩
  · rw [hsum, List.sum_append]
    have hmul : extra.sum = w * ds.sum := by
      unfold extra
      simpa using (List.sum_map_mul_left ds id w)
    rw [hmul, hw]
    have h1 := Nat.mul_le_mul_left w hs
    rw [mul_left_comm w 1000, mul_add, mul_left_comm w 779, ← mul_assoc w 11781, mul_comm w 11781] at h1
    omega
  · rw [hsum]
    apply grow_valid _ _ hnodup (grow_scaled hw' ds hg hs0)
    simpa using hiv

private lemma iterate_layer {m p : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : 11781 ∣ m)
    (hc : Cover m) (hl : Layer p ds) (e : ℕ) : Cover (m*p^e) := by
  induction e with
  | zero => simpa using hc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend (Nat.mul_pos h0 (pow_pos hl.1 _)) (dvd_mul_of_dvd_left hd _) ih hl

private lemma core_cover {a b c e : ℕ} (ha : a = 2) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 1 ≤ e) :
    Cover (3^a*7^b*11^c*17^e) := by
  have l7 : Layer 7 [49,147,441,539,833,1617,2499,4851,7497,9163,27489] := by
    unfold Layer; decide +kernel
  have l11 : Layer 11 [121,363,847,1089,2057,2541,6171,7623,14399,18513,43197] := by
    unfold Layer; decide +kernel
  have l17 : Layer 17 [289,867,2023,2601,3179,6069,9537,18207,22253,28611,66759] := by
    unfold Layer; decide +kernel
  subst a
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le he
  have c7 := iterate_layer (by decide) dvd_rfl initial_cover l7 b
  have c11 := iterate_layer (by positivity) (by simp) c7 l11 c
  have c17 := iterate_layer (by positivity) (by simp [mul_assoc]) c11 l17 e
  convert c17 using 1
  ring

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (14 + p * 7) ≤ 779*m) : Cover (m * p^a) := by
  obtain ⟨A,hsub,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym (by decide) hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, ?_, ?_⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [hS, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV


private def smallPrimes := 200560490130
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (33 ≤ p ∧ p.gcd smallPrimes = 1)

private def below (m S t : ℕ) : Bool :=
  decide (2*m*(t-1)^3 ≥ S*t^3 ∨ 10^21 ≤ m*t^3)

private def lastPair (q x y : ℕ) : Bool :=
  decide (x < q^2 ∨ y ≤ x ∨ y*(q-1)^2 > x*q^2 ∨ x.gcd smallPrimes ≠ 1) ||
  (List.range ((2*y/(y-x)+1)/2+1)).all fun u =>
    let r := 2*u+1
    decide (x % r ≠ 0 ∨ r ≤ q ∨ (x % (r^2) ≠ 0 ∧ y % (r+1) ≠ 0))

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def checkTwo (q m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*q^2 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  let t := (w*d) % S
  decide (0 < g ∧ (2*m*w+g) % S = 0) &&
    (decide (g*10^21 ≤ m*t) || (List.range (g*10^21/(m*S)+1)).all fun k =>
      let x := (t+k*S)/g
      decide (10^21 ≤ m*x) || lastPair q x ((2*m*x+d)/S))

private def exps := (List.range 5).map (· + 1)

private def checkOne (p m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*p^3 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S)) ||
  (below m S 300 && (candidates 300).all fun q =>
    decide (q ≤ p ∨ 2*m*q ≤ S*(q+1)) || below m S q ||
      exps.all fun j => checkTwo q (m*q^j) (S*sigmaPE q j) d)

private def checkGap (m S d : ℕ) : Bool :=
  decide (d % Nat.gcd (2*m) S ≠ 0) ||
  (decide (2*m*299^4 ≥ S*300^4 ∨ 10^21 ≤ m*300^4) &&
    (candidates 300).all fun p =>
      decide (2*m*(p-1)^4 ≥ S*p^4 ∨ 10^21 ≤ m*p^4 ∨ 2*m*p ≤ S*(p+1)) ||
      exps.all fun i => checkOne p (m*p^i) (S*sigmaPE p i) d)

private def checkCore (a b c e : ℕ) : Bool :=
  let m := 3^a * 7^b * 11^c * 17^e
  let S := sigmaPE 3 a * sigmaPE 7 b * sigmaPE 11 c * sigmaPE 17 e
  decide (10^21 ≤ m*33^4 ∨ 2*m ≤ S) || [2,5,6].all (checkGap m S)

set_option maxHeartbeats 5000000 in
private lemma core_ok : ((List.range 1).map (· + 2)).all (fun a =>
    ((List.range 9).map (· + 1)).all fun b =>
      ((List.range 7).map (· + 1)).all fun c =>
        ((List.range 6).map (· + 4)).all (checkCore a b c)) = true := by
  decide +kernel

private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 33 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 31) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19*23*29*31)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 33 ≤ p) :
    p ∈ candidates u := List.mem_filter.mpr ⟨List.mem_range.mpr hh, decide_eq_true ⟨hl,coprime_small hp hl⟩⟩

private lemma gcd_eq {m S x y d : ℕ} (he : 2*m*x+d = S*y) : d % Nat.gcd (2*m) S = 0 := by
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma inverse {m S x y d w g : ℕ} (he : 2*m*x+d = S*y) (hmod : (2*m*w+g) % S = 0) :
    g*x % S = w*d % S := by
  have hh : (2*m*w+g)*x + w*d = S*(w*y) + g*x := by linear_combination w * he
  have h := congrArg (· % S) hh
  rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
    Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at h
  exact h.symm

private lemma ratio {m S x y t k d : ℕ} (hd : 0 < d)
    (he : 2*m*x+d = S*y) (h : y*(t-1)^k ≤ x*t^k) (ht : 2 ≤ t) :
    2*m*(t-1)^k < S*t^k := by
  apply Nat.lt_of_mul_lt_mul_right (a := x)
  calc
    2*m*(t-1)^k*x = 2*m*x*(t-1)^k := by ring
    _ < S*y*(t-1)^k := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ ≤ S*t^k*x := by rw [mul_assoc, mul_assoc, mul_comm (t^k)]; exact Nat.mul_le_mul_left _ h

private lemma ratio2 {t r s : ℕ} (ht : 2 ≤ t) (htr : t ≤ r) (hrs : r ≤ s) (k l : ℕ) :
    sigmaPE r k * sigmaPE s l * (t-1)^2 ≤ r^k*s^l*t^2 := by
  have h := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le ht htr k).le
    (sigmaPE_mul_sub_lt_of_le ht (htr.trans hrs) l).le
  convert h using 1 <;> ring

private lemma ratio3 {t q r s : ℕ} (ht : 2 ≤ t) (htq : t ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (j k l : ℕ) : sigmaPE q j * sigmaPE r k * sigmaPE s l * (t-1)^3 ≤ q^j*r^k*s^l*t^3 := by
  have h := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le ht htq j).le
    (ratio2 ht (htq.trans hqr) hrs k l)
  convert h using 1 <;> ring

private lemma ratio4 {t p q r s : ℕ} (ht : 2 ≤ t) (htp : t ≤ p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hrs : r ≤ s) (i j k l : ℕ) :
    sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l * (t-1)^4 ≤ p^i*q^j*r^k*s^l*t^4 := by
  have h := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le ht htp i).le
    (ratio3 ht (htp.trans hpq) hqr hrs j k l)
  convert h using 1 <;> ring

private lemma last_pair_false {r s q k l : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ho : Odd r) (hq : 33 ≤ q) (hqr : q < r) (hrs : r < s) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hck : lastPair q (r^k*s^l) (sigmaPE r k * sigmaPE s l) = true) : False := by
  let x := r^k*s^l
  let y := sigmaPE r k * sigmaPE s l
  have h1 : q^2 ≤ x := by
    rw [sq]
    exact Nat.mul_le_mul (hqr.le.trans (Nat.le_self_pow (by omega) _))
      ((hqr.trans hrs).le.trans (Nat.le_self_pow (by omega) _))
  have h2 : x < y := by
    have hh : r^k < sigmaPE r k := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      change r^(k+1) < sigmaPE r k + r^(k+1)
      have := sigmaPE_pos r k; omega
    exact Nat.mul_lt_mul_of_lt_of_le hh (sigmaPE_ge_pow s l) (sigmaPE_pos s l)
  have h3 : y * (q-1)^2 ≤ x * q^2 := ratio2 (by omega) hqr.le hrs.le k l
  have h4 : x.gcd smallPrimes = 1 :=
    ((coprime_small hr (by omega)).pow_left k).mul_left ((coprime_small hs (by omega)).pow_left l)
  simp only [lastPair, Bool.or_eq_true, decide_eq_true_eq] at hck
  rcases hck with (h|h|h|h)|h
  · exact h1.not_gt h
  · exact h2.not_ge h
  · exact h3.not_gt h
  · exact h h4
  have hrb : r ≤ 2*y/(y-x) := by
    have h := ratio2 hr.two_le le_rfl hrs.le k l
    have h5 : y * (r-1)^2 ≤ x * r^2 := h
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have heq : (r-1)^2 + 2*r = r^2+1 := by have := hr.pos; nlinarith [Nat.sub_add_cancel this]
    have heq' := congrArg (y * ·) heq
    ring_nf at h5 heq' ⊢
    omega
  obtain ⟨u,hu⟩ := ho
  have hu' : u < (2*y/(y-x)+1)/2+1 := by omega
  have hx := List.all_eq_true.mp h u (List.mem_range.mpr hu')
  simp only [← hu, decide_eq_true_eq] at hx
  have hdr : r ∣ r^k*s^l := dvd_mul_of_dvd_left (dvd_pow_self r (by omega)) _
  rcases hx with hc|hc|⟨hc,hd⟩
  · exact hc (Nat.mod_eq_zero_of_dvd hdr)
  · omega
  by_cases hk1 : k = 1
  · subst k
    apply hd
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by simp [sigmaPE, add_comm]) _)
  · exact hc (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by omega)) _))

private lemma two_false {q r s k l m S d : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ho : Odd r) (hq : 33 ≤ q) (hqr : q < r) (hrs : r < s) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hS : 0 < S) (hdef : S < 2*m)
    (hsize : m*(r^k*s^l) < 10^21)
    (he : 2*m*(r^k*s^l)+d = S*(sigmaPE r k * sigmaPE s l))
    (hck : checkTwo q m S d = true) : False := by
  let x := r^k*s^l
  let y := sigmaPE r k * sigmaPE s l
  let g := Nat.gcd (2*m) S
  let w := euclid S 128 S (2*m) 0 (S-1)
  let t := (w*d)%S
  have hx : q^2 ≤ x := by
    rw [sq]
    exact Nat.mul_le_mul (hqr.le.trans (Nat.le_self_pow (by omega) _))
      ((hqr.trans hrs).le.trans (Nat.le_self_pow (by omega) _))
  have hsmall := (Nat.mul_le_mul_left m hx).trans_lt hsize
  simp only [checkTwo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with (h|h|h)|⟨⟨hg,hmod⟩,hh⟩
  · exact hsmall.not_ge h
  · exact hdef.not_ge h
  · exact h (gcd_eq he)
  have hr0 : g*x % S = t := inverse he hmod
  have hlt : m*(g*x) < g*10^21 := by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hsize hg
  rcases hh with h|h
  · have h0 : t ≤ g*x := hr0 ▸ Nat.mod_le (g*x) S
    exact hlt.not_ge (h.trans (Nat.mul_le_mul_left m h0))
  let u := g*x / S
  have ht : t + u*S = g*x := by rw [← hr0, mul_comm u]; exact Nat.mod_add_div _ _
  have hu : u < g*10^21/(m*S)+1 := by
    apply Nat.lt_succ_of_le
    have hm : 0 < m := by omega
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hm hS)).mpr
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left m (show u*S ≤ g*x by omega)).trans hlt.le
  have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  change (decide (10^21 ≤ m*((t+u*S)/g)) || lastPair q ((t+u*S)/g) ((2*m*((t+u*S)/g)+d)/S)) = true at h1
  rw [ht, Nat.mul_div_cancel_left _ hg, he, Nat.mul_div_cancel_left _ hS] at h1
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  exact last_pair_false hr hs ho hq hqr hrs hk hl (h1.resolve_left hsize.not_ge)

private lemma exp_mem {i : ℕ} (hi : 1 ≤ i) (hi' : i < 6) : i ∈ exps := by
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩

private lemma one_false {p q r s j k l m S d : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ho : Odd r) (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hj : 1 ≤ j) (hj' : j < 6) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hS : 0 < S) (hdef : S < 2*m) (hdef1 : S*(q+1) < 2*m*q)
    (hdef2 : S*sigmaPE q j < 2*(m*q^j)) (hd : 0 < d)
    (hsize : m*(q^j*r^k*s^l) < 10^21)
    (he : 2*m*(q^j*r^k*s^l)+d = S*(sigmaPE q j * sigmaPE r k * sigmaPE s l))
    (hck : checkOne p m S d = true) : False := by
  let x := q^j*r^k*s^l
  let g := Nat.gcd (2*m) S
  let w := euclid S 128 S (2*m) 0 (S-1)
  have hbound {t : ℕ} (ht : 2 ≤ t) (htq : t ≤ q) : below m S t = false := by
    have h1 := ratio hd he (ratio3 ht htq hqr.le hrs.le j k l) ht
    have h2 : t^3 ≤ x := by
      rw [show t^3 = t*t*t by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (htq.trans (Nat.le_self_pow (by omega) _))
        ((by omega : t ≤ r).trans (Nat.le_self_pow (by omega) _)))
        ((by omega : t ≤ s).trans (Nat.le_self_pow (by omega) _))
    have h3 := (Nat.mul_le_mul_left m h2).trans_lt hsize
    simp [below,h1.not_ge]; exact h3
  have hx : p^3 ≤ x := by
    rw [show p^3 = p*p*p by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hpq.le.trans (Nat.le_self_pow (by omega) _))
      ((by omega : p ≤ r).trans (Nat.le_self_pow (by omega) _)))
      ((by omega : p ≤ s).trans (Nat.le_self_pow (by omega) _))
  have hsmall := (Nat.mul_le_mul_left m hx).trans_lt hsize
  simp only [checkOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hck
  rcases hck with (h|h|h)|⟨hg,hmod,hbad⟩|⟨hmax,hsieve⟩
  · exact hsmall.not_ge h
  · exact hdef.not_ge h
  · exact h (gcd_eq he)
  · have hr0 : g*x % S = w*d % S := inverse he hmod
    have hlt : m*(g*x) < g*10^21 := by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left hsize hg
    have h0 : w*d % S ≤ g*x := hr0 ▸ Nat.mod_le (g*x) S
    exact hlt.not_ge (hbad.trans (Nat.mul_le_mul_left m h0))
  have hq' : q < 300 := by
    by_contra! hh
    rw [hbound (by decide) hh] at hmax
    contradiction
  have hckq := List.all_eq_true.mp hsieve q (candidate_mem hq' hq (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, hbound hq.two_le le_rfl] at hckq
  rcases hckq with ((h|h)|h)|h
  · omega
  · exact hdef1.not_ge h
  · exact Bool.false_ne_true h
  refine two_false hr hs ho (by omega) hqr hrs hk hl (Nat.mul_pos hS (sigmaPE_pos q j)) hdef2
    ?_ ?_ (List.all_eq_true.mp h j (exp_mem hj hj'))
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

private lemma gap_false {a b c e p q r s i j k l m S d : ℕ}
    (ha : a = 2) (hb : 1 ≤ b) (hb' : b < 10)
    (hc : 1 ≤ c) (hc' : c < 8) (he0 : 4 ≤ e) (he' : e < 10)
    (hm : m = 3^a*7^b*11^c*17^e) (hS0 : S = sigmaPE 3 a*sigmaPE 7 b*sigmaPE 11 c*sigmaPE 17 e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ho : Odd r) (hp0 : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hi' : i < 6) (hj : 1 ≤ j) (hj' : j < 6) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hS : 0 < S) (hdef : S < 2*m) (hdef1 : S*(p+1) < 2*m*p)
    (hdef2 : S*sigmaPE p i < 2*(m*p^i))
    (hdef3 : S*sigmaPE p i*(q+1) < 2*(m*p^i)*q)
    (hdef4 : S*sigmaPE p i*sigmaPE q j < 2*(m*p^i*q^j))
    (hd : 0 < d) (hd' : d ∈ ([2,5,6] : List ℕ))
    (hsize : m*(p^i*q^j*r^k*s^l) < 10^21)
    (he : 2*m*(p^i*q^j*r^k*s^l)+d = S*(sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)) : False := by
  have ca := List.all_eq_true.mp core_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  have cb := List.all_eq_true.mp ca b (List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by omega),by omega⟩)
  have cc := List.all_eq_true.mp cb c (List.mem_map.mpr ⟨c-1,List.mem_range.mpr (by omega),by omega⟩)
  have ce := List.all_eq_true.mp cc e (List.mem_map.mpr ⟨e-4,List.mem_range.mpr (by omega),by omega⟩)
  have hbound {t : ℕ} (ht : 2 ≤ t) (htp : t ≤ p) :
      2*m*(t-1)^4 < S*t^4 ∧ m*t^4 < 10^21 := by
    have hx : t^4 ≤ p^i*q^j*r^k*s^l := by
      rw [show t^4 = t*t*t*t by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (htp.trans (Nat.le_self_pow (by omega) _))
        ((by omega : t ≤ q).trans (Nat.le_self_pow (by omega) _)))
        ((by omega : t ≤ r).trans (Nat.le_self_pow (by omega) _)))
        ((by omega : t ≤ s).trans (Nat.le_self_pow (by omega) _))
    exact ⟨ratio hd he (ratio4 ht htp hpq.le hqr.le hrs.le i j k l) ht,
      (Nat.mul_le_mul_left m hx).trans_lt hsize⟩
  simp only [checkCore, ← hm, ← hS0, Bool.or_eq_true, decide_eq_true_eq] at ce
  rcases ce with (h|h)|h
  · exact (hbound (by decide) hp0).2.not_ge h
  · exact hdef.not_ge h
  have hf := List.all_eq_true.mp h d hd'
  simp only [checkGap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hf
  rcases hf with h|⟨hu,hcheck⟩
  · exact h (gcd_eq he)
  have hp' : p < 300 := by
    by_contra! hab
    obtain ⟨h1,h2⟩ := hbound (by decide) hab
    exact hu.elim h1.not_ge h2.not_ge
  have hc1 := List.all_eq_true.mp hcheck p (candidate_mem hp' hp hp0)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc1
  rcases hc1 with (h|h|h)|h
  · exact (hbound hp.two_le le_rfl).1.not_ge h
  · exact (hbound hp.two_le le_rfl).2.not_ge h
  · exact hdef1.not_ge h
  refine one_false hq hr hs ho hp0 hpq hqr hrs hj hj' hk hl (Nat.mul_pos hS (sigmaPE_pos p i))
    hdef2 hdef3 hdef4 hd ?_ ?_ (List.all_eq_true.mp h i (exp_mem hi hi'))
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma deficiency_bound {m : ℕ} (h0 : 0 < m) (hd : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [← Nat.insert_self_properDivisors h0.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  have h : ∑ d ∈ m.properDivisors, d < m := hd
  omega


private def DivisorSum (m S : ℕ) : Prop := (∑ d ∈ m.divisors, d) = S

private lemma core_sum (a b c e : ℕ) : DivisorSum (3^a*7^b*11^c*17^e)
    (sigmaPE 3 a * sigmaPE 7 b * sigmaPE 11 c * sigmaPE 17 e) := by
  let L : List (ℕ × ℕ) := [(3,a),(7,b),(11,c),(17,e)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L])
  simpa only [DivisorSum, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc] using hsig

private lemma DivisorSum.extend {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) (e : ℕ) : DivisorSum (m*p^e) (S*sigmaPE p e) := by
  unfold DivisorSum at *
  rw [sum_divisors_mul_coprime ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e),
    sum_divisors_prime_pow_eq_sigmaPE hp, h]

private lemma DivisorSum.one {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) : DivisorSum (m*p) (S*(p+1)) := by
  simpa [sigmaPE,add_comm] using h.extend hp hc 1

private lemma core_coprime {p : ℕ} (hp : p.Prime) (hp0 : 17 < p) (a b c e : ℕ) :
    ¬p ∣ 3^a*7^b*11^c*17^e := by
  apply not_dvd_extend e hp _ (by decide) hp0
  apply not_dvd_extend c hp _ (by decide) (by omega)
  apply not_dvd_extend b hp _ (by decide) (by omega)
  exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))

private lemma core_dvd {a b c e : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 4 ≤ e) :
    57880053 ∣ 3^a*7^b*11^c*17^e := by
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 ha)
    (Nat.pow_dvd_pow 7 hb)) (Nat.pow_dvd_pow 11 hc)) (Nat.pow_dvd_pow 17 he)

private lemma divisors_deficient {n P t : ℕ} (hn : n = P*t) (hP : 0 < P) (ht : 1 < t)
    (h : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ ⦃M A : ℕ⦄, M ∣ P → DivisorSum M A → A < 2*M := by
  intro M A hd hs
  rw [← show (∑ d ∈ M.divisors, d) = A from hs]
  apply deficiency_bound (Nat.pos_of_dvd_of_pos hd hP)
  apply h
  rw [hn]
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,
    (Nat.le_of_dvd hP hd).trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left ht hP)⟩

private lemma aux_bounds {a b c e p q r s i j k l : ℕ}
    (ha : a = 2) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 4 ≤ e)
    (hp : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l < 10^21) :
    b < 10 ∧ c < 8 ∧ e < 10 ∧ i < 6 ∧ j < 6 ∧ p < 2039 ∧ q < 8060 ∧ r < 125957 ∧ s < 480761034 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    suffices 3^2*7^10*11^1*17^4*33^1*33^1*33^1*33^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^8*17^4*33^1*33^1*33^1*33^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*17^10*33^1*33^1*33^1*33^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*17^4*33^6*33^1*33^1*33^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*17^4*33^1*33^6*33^1*33^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*17^4*2039^1*2039^1*2039^1*2039^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*17^4*33^1*8060^1*8060^1*8060^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*17^4*33^1*33^1*125957^1*125957^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! h
    suffices 3^2*7^1*11^1*17^4*33^1*33^1*33^1*480761034^1 ≤
        3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
private lemma tiny {n d : ℕ} (hn : 11781 ≤ n) (h3 : 3 ∣ n) (hd : 0 < d) (hd' : d < 7)
    (hrep : d ∉ ([2,5,6] : List ℕ)) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have h1 := Nat.mem_properDivisors.mpr ⟨one_dvd n,by omega⟩
  have h3' := Nat.mem_properDivisors.mpr ⟨h3,by omega⟩
  simp only [List.mem_cons,List.not_mem_nil] at hrep
  rcases (show d = 1 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl
  · exact ⟨{1},by simpa using h1,by simp⟩
  · exact ⟨{3},by simpa using h3',by simp⟩
  · exact ⟨{1,3},Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h3'⟩,by simp⟩

private lemma cover_finish {n P S s l : ℕ} (hc : Cover P) (hs : s.Prime) (hcop : ¬s ∣ P)
    (hP : 11781 ≤ P) (hbig : 1000*(14+s*7) ≤ 779*P)
    (hd : S < 2*P) (hs0 : 33 ≤ s)
    (hn : n = P*s^l) (hσ : DivisorSum n (S*sigmaPE s l))
    (hw : n.Weird) (hlo : 7 ≤ S*sigmaPE s l - 2*n) : False := by
  subst n
  obtain ⟨A,hA,hB,hiv⟩ := lift_cover l hc hs hcop hbig
  have hs1 := sigmaPE_mul_sub_lt_of_le (by decide) hs0 l
  have hsig : S*sigmaPE s l*32 ≤ 66*(P*s^l) := by
    have h := Nat.mul_le_mul hd.le hs1.le
    convert h using 1 <;> ring
  have hnp : 11781 ≤ P*s^l := hP.trans (Nat.le_mul_of_pos_right _ (pow_pos hs.pos _))
  obtain ⟨T,hT,ht⟩ := hiv _ hlo (by omega)
  unfold DivisorSum at hσ
  exact hw.2 (pseudoperfect_of_complement (by omega) (by rw [hσ]; omega)
    (hT.trans hA) (by rw [hσ]; exact ht))

set_option maxHeartbeats 1800000 in
private lemma main_step {n a b c e p q r s i j k l : ℕ}
    (ha : a = 2) (hb : 1 ≤ b) (hc : 1 ≤ c) (he : 4 ≤ e)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (hro : Odd r)
    (hp0 : 33 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l)
    (hsize : n < 10^21) (hw : n.Weird) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  let m := 3^a*7^b*11^c*17^e
  let S := sigmaPE 3 a*sigmaPE 7 b*sigmaPE 11 c*sigmaPE 17 e
  let P := m*p^i*q^j*r^k
  let T := S*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hsize' : m*p^i*q^j*r^k*s^l < 10^21 := hn ▸ hsize
  obtain ⟨hb',hc',he',hi',hj',hp',hq',hr',hs'⟩ := aux_bounds ha hb hc he hp0 hpq hqr hrs hi hj hk hl hsize'
  have hd0 : 57880053 ∣ m := core_dvd (by omega) hb hc he
  have hm : 57880053 ≤ m := Nat.le_of_dvd (by dsimp only [m]; positivity) hd0
  have hS : 0 < S := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (sigmaPE_pos _ _) (sigmaPE_pos _ _))
    (sigmaPE_pos _ _)) (sigmaPE_pos _ _)
  have hPi := Nat.le_self_pow (by omega : i ≠ 0) p
  have hQj := Nat.le_self_pow (by omega : j ≠ 0) q
  have hRk := Nat.le_self_pow (by omega : k ≠ 0) r
  have hSl := Nat.le_self_pow (by omega : l ≠ 0) s
  have hm1 : 1910041749 ≤ m*p^i := Nat.mul_le_mul hm (hp0.trans hPi)
  have hm2 : 63031377717 ≤ m*p^i*q^j := Nat.mul_le_mul hm1 ((by omega : 33 ≤ q).trans hQj)
  have hP : 57880053 ≤ P := hm.trans ((Nat.le_mul_of_pos_right m (show 0 < p^i by omega)).trans
    ((Nat.le_mul_of_pos_right _ (show 0 < q^j by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))))
  have cp {u : ℕ} (hu : u.Prime) (hu0 : 17 < u) : ¬u ∣ m := core_coprime hu hu0 a b c e
  have cq {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ m*p^i :=
    not_dvd_extend i hu (cp hu (by omega)) hp.pos hu0
  have cr {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ m*p^i*q^j :=
    not_dvd_extend j hu (cq hu (by omega)) hq.pos hu0
  have cs : ¬s ∣ P := not_dvd_extend k hs (cr hs (by omega)) hr.pos hrs
  have h0 : DivisorSum m S := core_sum a b c e
  have h1 := h0.extend hp (cp hp (by omega)) i
  have h2 := h1.extend hq (cq hq hpq) j
  have h3 : DivisorSum P T := h2.extend hr (cr hr hqr) k
  have h4 : DivisorSum n (T*sigmaPE s l) := by rw [hn]; exact h3.extend hs cs l
  have hn' : n = P*s^l := hn
  have hnp : 0 < n := by rw [hn']; exact Nat.mul_pos (by omega) (pow_pos hs.pos _)
  have hab : 2*n < T*sigmaPE s l := by
    unfold DivisorSum at h4
    rw [← Nat.insert_self_properDivisors hnp.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at h4
    have h : n < ∑ d ∈ n.properDivisors, d := hw.1
    omega
  have hpre := divisors_deficient hn' (by omega) (by omega) hdef
  have dd2 : m*p^i*q^j ∣ P := dvd_mul_right _ _
  have dd1 : m*p^i ∣ P := (dvd_mul_right _ _).trans dd2
  have dd0 : m ∣ P := (dvd_mul_right _ _).trans dd1
  have d0 := hpre dd0 h0
  have d1 := hpre dd1 h1
  have d2 := hpre dd2 h2
  have d3 := hpre dvd_rfl h3
  have hsize4 : m*(p^i*q^j*r^k*s^l) < 10^21 := by simpa only [mul_assoc] using hsize'
  have hadd : 7 ≤ T*sigmaPE s l - 2*n := by
    let d := T*sigmaPE s l - 2*n
    by_contra! h
    change d < 7 at h
    have hpos : 0 < d := Nat.sub_pos_of_lt hab
    by_cases hd : d ∈ ([2,5,6] : List ℕ)
    · have dp := hpre ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self p (by omega : i ≠ 0))).trans dd1)
        (h0.one hp (cp hp (by omega)))
      have dq := hpre ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self q (by omega : j ≠ 0))).trans dd2)
        (h1.one hq (cq hq hpq))
      rw [← mul_assoc] at dp dq
      refine gap_false ha hb hb' hc hc' he he' rfl rfl hp hq hr hs hro hp0 hpq hqr hrs
        hi hi' hj hj' hk hl hS d0 dp d1 dq d2 hpos hd hsize4 ?_
      have hh : 2*n + d = T*sigmaPE s l := Nat.add_sub_of_le hab.le
      rw [hn'] at hh
      simpa only [P,T,m,S,mul_assoc] using hh
    · have hn3 : 3 ∣ n := by
        rw [hn']
        exact dvd_mul_of_dvd_left (((by decide : 3 ∣ 57880053).trans hd0).trans dd0) _
      have hn0 : 11781 ≤ n := by rw [hn']; exact (by omega : 11781 ≤ P).trans (Nat.le_mul_of_pos_right _ (pow_pos hs.pos l))
      obtain ⟨D,hD,hD'⟩ := tiny hn0 hn3 hpos h hd
      unfold DivisorSum at h4
      exact hw.2 (pseudoperfect_of_complement hnp (by rw [h4]; exact hab) hD (by rw [h4]; exact hD'))
  have c1 : Cover (m*p^i) := lift_cover i (core_cover ha (by omega) hc (by omega : 1 ≤ e)) hp
    (cp hp (by omega)) (by omega)
  have c2 := lift_cover j c1 hq (cq hq hpq) (by omega)
  have c3 : Cover P := lift_cover k c2 hr (cr hr hqr) (by omega)
  have hlarge : 2080035464661 ≤ P := Nat.mul_le_mul hm2 ((by omega : 33 ≤ r).trans hRk)
  exact cover_finish c3 hs cs (by omega) (by omega) d3 (by omega) hn' h4 hw hadd

end OddNineTimesSeventeenFourth

open OddNineTimesSeventeenFourth

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨u,a⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨v,b⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨w,c⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨z,e⟩, xs4, h17, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨h3, rfl, _, ha⟩
  rcases h7 with ⟨h7, rfl, hb, _⟩
  rcases h11 with ⟨h11, rfl, hc, _⟩
  rcases h17 with ⟨h17, rfl, he, _⟩
  have ha2 : a = 2 := (ha rfl).symm
  change 1 ≤ b at hb
  change 1 ≤ c at hc
  change 4 ≤ e at he
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp0,hp2,hp,hpo,hi,hrest⟩
  obtain ⟨hpq,_,hq,_,hj,hqr,_,hr,hro,hk,hrs,_,hs,_,hl,_⟩ := hrest
  change 33 ≤ p at hp0
  change p+2 ≤ q at hpq
  change q+2 ≤ r at hqr
  change r+2 ≤ s at hrs
  have hn : n = 3^a*7^b*11^c*17^e*p^i*q^j*r^k*s^l := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  exact main_step ha2 hb hc he hp hq hr hs hro hp0 (by omega) (by omega) (by omega)
    hi hj hk hl hn hnmax hw hdef

