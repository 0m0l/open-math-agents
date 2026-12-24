import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H3.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 1, true), (5, 3, false), (7, 1, true), (29, 1, false)] 31 5 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true)] 39 6 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (37, 1, false), (53, 1, false)] 55 4 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (37, 1, false)] 69 5 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (37, 1, false), (67, 1, false)] 183 4 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (37, 1, false), (61, 1, false)] 225 4 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (31, 1, false)] 61 5 (10 ^ 21) ∧     closes [(3, 1, true), (5, 3, false), (7, 1, true), (23, 1, false)] 225 5 (10 ^ 21)) →   ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →     3 ∣ n → n.primeFactors.card = 9 → n.factorization 3 = 1 →     5 ∣ n → 7 ∣ n → ¬ 11 ∣ n → 3 ≤ n.factorization 5 → n.factorization 7 = 1 → n.Pseudoperfect

-- Use the cutoff premises to isolate w = 23,31,37. Deficiency of 2625·w·z
-- forces z at least 41, enough for all lifts after the core 2625. Gaps 2
-- and 14 are sieved by modular inverses at three consecutive prefixes.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddFiveCubedSeven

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

private def Cover (m : ℕ) (mass : ℕ := 810) : Prop :=
  ∃ A ⊆ m.properDivisors, mass*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 18 ≤ t → t ≤ (∑ d ∈ A, d) - 18 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 35 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 18 ≤ t → t ≤ ys.sum - 18 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 18 ≤ t → t ≤ (ds ++ ys).sum - 18 →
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
    by_cases hle : t ≤ ys.sum - 18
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

private def Layer (Z p : ℕ) (ds : List ℕ) (mass : ℕ := 810) : Prop :=
  1 ≤ p ∧ ds.Nodup ∧
  (∀ d ∈ ds, (Z % d ≠ 0 ∨ d = Z) ∧ (Z*p) % d = 0 ∧ d < Z*p) ∧
  grow ds (mass*Z/1000) = true ∧ mass*(Z*p) ≤ 1000*(ds.sum+(mass*Z/1000))

private lemma extend {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) : Cover (m*p) mass := by
  obtain ⟨w,hw⟩ := hd
  have hw' : 0 < w := Nat.pos_of_ne_zero fun h => by simp [h] at hw; omega
  obtain ⟨hp,hnd,htests,hg,hs⟩ := hl
  obtain ⟨A,hA,hsize,hiv⟩ := hc
  let extra := ds.map (w * ·)
  have hs0 : w * (mass*Z/1000) ≤ A.toList.sum := by
    rw [Finset.sum_toList]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
    rw [hw] at hsize
    have h := Nat.mul_le_mul_left w (Nat.div_mul_le_self (mass*Z) 1000)
    rw [← mul_assoc] at h
    rw [mul_comm 1000]
    exact h.trans (show w*(mass*Z) ≤ 1000*(∑ d ∈ A, d) by rwa [mul_left_comm,mul_comm w Z])
  have hnew : ∀ d ∈ extra, d ∉ m.properDivisors ∧ d ∈ (m*p).properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hxm,hxd,hlt⟩ := htests x hx
    rw [hw, mul_comm Z w, mul_assoc]
    refine ⟨?_, ?_⟩
    · intro hv
      obtain ⟨hdv,hlt'⟩ := Nat.mem_properDivisors.mp hv
      rcases hxm with hne|rfl
      · exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left hw' hdv))
      · exact lt_irrefl _ hlt'
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd_rfl (Nat.dvd_of_mod_eq_zero hxd),
      Nat.mul_lt_mul_of_pos_left hlt hw'⟩
  have hnodup : (extra ++ A.toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left hw' h), Finset.nodup_toList _, ?_⟩
    intro d hd x hx hdx
    subst x
    exact (hnew d hd).1 (hA (Finset.mem_toList.mp hx))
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
    rw [mul_left_comm w 1000, mul_add, mul_left_comm w mass, ← mul_assoc w Z, mul_comm w Z] at h1
    omega
  · rw [hsum]
    apply grow_valid _ _ hnodup (grow_scaled hw' ds hg hs0)
    simpa using hiv

private lemma iterate_layer {Z m p mass : ℕ} {ds : List ℕ} (h0 : 0 < m) (hd : Z ∣ m)
    (hc : Cover m mass) (hl : Layer Z p ds mass) (e : ℕ) : Cover (m*p^e) mass := by
  induction e with
  | zero => simpa using hc
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend (Nat.mul_pos h0 (pow_pos hl.1 _)) (dvd_mul_of_dvd_left hd _) ih hl

private def seed : List ℕ := [875, 525, 375, 175, 125, 105, 75, 35, 25, 21, 15, 7, 5, 3, 1]
private def ds5 : List ℕ := [625,1875,2625,4375]

private lemma core_cover {a : ℕ} (ha : 3 ≤ a) : Cover (3*5^a*7^1) := by
  have hn : seed.Nodup := by decide +kernel
  have hc : ∀ d ∈ seed, 2625 % d = 0 ∧ d < 2625 := by decide +kernel
  have hm : 810*2625 ≤ 1000*seed.sum := by decide +kernel
  have hi : ∃ L ∈ subsetSumIvs seed, L.1 ≤ 18 ∧ seed.sum-18 ≤ L.2 := by decide +kernel
  obtain ⟨L,hL,h1,h2⟩ := hi
  have l5 : Layer 2625 5 ds5 810 := by unfold Layer; decide +kernel
  have init : Cover 2625 810 := by
    refine ⟨seed.toFinset,?_,?_,?_⟩
    · intro d hd
      obtain ⟨hdv,hlt⟩ := hc d (List.mem_toFinset.mp hd)
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
    · rw [List.sum_toFinset _ hn]; simpa using hm
    · rw [List.sum_toFinset _ hn]; simp only [List.map_id_fun',id_eq]
      exact fun t ht ht' => validIvs_subsetSumIvs seed hn _ hL t (by omega) (by omega)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  have c5 := iterate_layer (by decide) dvd_rfl init l5 a
  convert c5 using 1
  ring

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (36 + p * 18) ≤ 810*m) : Cover (m * p^a) := by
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
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (37 ≤ p ∧ p.gcd smallPrimes = 1)

private def below (m S t : ℕ) : Bool :=
  decide (2*m*(t-1)^3 ≥ S*t^3 ∨ 10^21 ≤ m*t^3)

private def exps := (List.range 7).map (· + 1)

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def checkTwo (q m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*q^2 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S))

private def checkOne (p m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*p^3 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S)) ||
  (below m S 6000 && (candidates 6000).all fun q =>
    decide (q ≤ p ∨ 2*m*q ≤ S*(q+1)) || below m S q ||
      exps.all fun j => checkTwo q (m*q^j) (S*sigmaPE q j) d)

private def checkGap (p m S d : ℕ) : Bool :=
  exps.all fun i => checkOne p (m*p^i) (S*sigmaPE p i) d

private def pLimit (w z : ℕ) : ℕ :=
  if w=37 ∧ z=61 then 225 else if w=37 ∧ z=67 then 183 else 950

private def checkAfterZ (w z m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (10^21 ≤ m*z^4 ∨ 2*m ≤ S ∨ d % g ≠ 0) ||
  let u := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*u+g) % S = 0 ∧ g*10^21 ≤ m*((u*d)%S)) ||
  (decide (10^21 ≤ m*950^4 ∨ (w=37 ∧ (z=61 ∨ z=67))) &&
    (candidates (pLimit w z)).all fun p =>
      decide (p ≤ z ∨ 10^21 ≤ m*p^4 ∨ 2*m*p ≤ S*(p+1)) || checkGap p m S d)

private def zLimit (w : ℕ) := if w=23 then 700 else if w=31 then 61 else 69

private def checkAfterW (w m S d : ℕ) : Bool :=
  decide (10^21 ≤ m*41^5 ∨ d % Nat.gcd (2*m) S ≠ 0) ||
    (decide (10^21 ≤ m*700^5 ∨ w≠23) && (candidates (zLimit w)).all fun z =>
      decide (z < 41 ∨ 10^21 ≤ m*z^5) ||
        exps.all fun e => checkAfterZ w z (m*z^e) (S*sigmaPE z e) d)

private def checkFirst (a d : ℕ) : Bool :=
  let m := 3*5^a*7^1
  let S := 4*sigmaPE 5 a*sigmaPE 7 1
  decide (d % Nat.gcd (2*m) S ≠ 0) ||
    [23,31,37].all fun w => exps.all fun c => checkAfterW w (m*w^c) (S*sigmaPE w c) d

set_option maxHeartbeats 8000000 in
private lemma core_ok : ((List.range 14).map (· + 3)).all (fun a =>
    [2,14].all (checkFirst a)) = true := by
  decide +kernel


private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 37 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 31) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19*23*29*31)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 37 ≤ p) :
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

private lemma exp_mem {i : ℕ} (hi : 1 ≤ i) (hi' : i < 8) : i ∈ exps := by
  exact List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),by omega⟩

private lemma two_false {q r s k l m S d : ℕ}
    (hqr : q < r) (hrs : r < s) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdef : S < 2*m) (hsize : m*(r^k*s^l) < 10^21)
    (he : 2*m*(r^k*s^l)+d = S*(sigmaPE r k*sigmaPE s l))
    (hck : checkTwo q m S d = true) : False := by
  have hq2 : q^2 ≤ r^k*s^l := by
    rw [sq]
    exact Nat.mul_le_mul (hqr.le.trans (Nat.le_self_pow (by omega) _))
      ((by omega : q ≤ s).trans (Nat.le_self_pow (by omega) _))
  have hg := gcd_eq he
  simp only [checkTwo, Bool.or_eq_true, decide_eq_true_eq] at hck
  rcases hck with h|⟨hg0,hmod,h⟩
  · have := (Nat.mul_le_mul_left m hq2).trans_lt hsize
    omega
  rw [← inverse he hmod] at h
  have hlt := Nat.mul_lt_mul_of_pos_left hsize hg0
  rw [mul_left_comm] at hlt
  exact hlt.not_ge (h.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

private lemma one_false {p q r s j k l m S d : ℕ} (hq : q.Prime)
    (hp : 37 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hj : 1 ≤ j) (hj' : j < 8) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hdef : S < 2*m) (hdef1 : S*(q+1) < 2*m*q)
    (hdef2 : S*sigmaPE q j < 2*(m*q^j))
    (hd : 0 < d)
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
  have hq' : q < 6000 := by
    by_contra! hh
    rw [hbound (by decide : 2 ≤ 6000) hh] at hmax
    contradiction
  have hckq := List.all_eq_true.mp hsieve q (candidate_mem hq' hq (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, hbound hq.two_le le_rfl] at hckq
  rcases hckq with ((h|h)|h)|h
  · omega
  · exact hdef1.not_ge h
  · exact Bool.false_ne_true h
  refine two_false hqr hrs hk hl hdef2
    ?_ ?_ (List.all_eq_true.mp h j (exp_mem hj hj'))
  · simpa only [mul_assoc] using hsize
  · simpa only [mul_assoc] using he

private def Shape (w z p : ℕ) : Prop :=
  (w = 23 ∨ (w = 31 ∧ z < 61) ∨ (w = 37 ∧ z < 69)) ∧
  (w=37 → z=61 → p < 225) ∧ (w=37 → z=67 → p < 183)

private lemma cut {m x y k t : ℕ} (h : m*x < 10^21) (hx : y^k ≤ x) (hc : 10^21 ≤ m*t^k) : y < t := by
  by_contra! hn
  exact h.not_ge (hc.trans (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hn k).trans hx)))

private lemma no_gap {a w z p q r s c e i j k l d : ℕ}
    (ha : 3 ≤ a) (ha1 : a < 17) (hshape : Shape w z p)
    (hz : z.Prime) (hp : p.Prime) (hq : q.Prime)
    (hz0 : 41 ≤ z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hc1 : c < 8) (he1 : e < 8) (hi1 : i < 8) (hj1 : j < 8)
    (hdZ : 4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e < 2*(3*5^a*7^1*w^c*z^e))
    (hdP : 4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*(p+1) < 2*(3*5^a*7^1*w^c*z^e)*p)
    (hd1 : 4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i < 2*(3*5^a*7^1*w^c*z^e*p^i))
    (hdQ : 4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i*(q+1) < 2*(3*5^a*7^1*w^c*z^e*p^i)*q)
    (hd2 : 4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j < 2*(3*5^a*7^1*w^c*z^e*p^i*q^j))
    (hd : d ∈ ([2,14] : List ℕ)) (hsize : 3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l < 10^21)
    (heq : 2*(3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l)+d =
      4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) : False := by
  let m := 3*5^a*7^1
  let S := 4*sigmaPE 5 a*sigmaPE 7 1
  let M := m*w^c
  let A := S*sigmaPE w c
  let P := M*z^e
  let T := A*sigmaPE z e
  have hb0 : m*(w^c*z^e*p^i*q^j*r^k*s^l) < 10^21 := by simpa only [m,mul_assoc] using hsize
  have hb2 : M*(z^e*p^i*q^j*r^k*s^l) < 10^21 := by simpa only [M,m,mul_assoc] using hsize
  have hb3 : P*(p^i*q^j*r^k*s^l) < 10^21 := by simpa only [P,M,m,mul_assoc] using hsize
  have hb4 : P*p^i*(q^j*r^k*s^l) < 10^21 := by simpa only [P,M,m,mul_assoc] using hsize
  have eq0 : 2*m*(w^c*z^e*p^i*q^j*r^k*s^l)+d =
      S*(sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [S,m,mul_assoc] using heq
  have eq2 : 2*M*(z^e*p^i*q^j*r^k*s^l)+d =
      A*(sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [A,M,S,m,mul_assoc] using heq
  have eq3 : 2*P*(p^i*q^j*r^k*s^l)+d = T*(sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [P,M,m,T,A,S,mul_assoc] using heq
  have eq4 : 2*(P*p^i)*(q^j*r^k*s^l)+d = T*sigmaPE p i*(sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
    simpa only [P,M,m,T,A,S,mul_assoc] using heq
  have hz5 : z^5 ≤ z^e*p^i*q^j*r^k*s^l := by
    rw [show z^5 = z^1*z^1*z^1*z^1*z^1 by ring]
    gcongr <;> omega
  have hp4 : p^4 ≤ p^i*q^j*r^k*s^l := by
    rw [show p^4 = p^1*p^1*p^1*p^1 by ring]
    gcongr <;> omega
  have ca := List.all_eq_true.mp core_ok a (List.mem_map.mpr ⟨a-3,List.mem_range.mpr (by omega),by omega⟩)
  have c0 := List.all_eq_true.mp ca d hd
  simp only [checkFirst, Bool.or_eq_true, decide_eq_true_eq] at c0
  obtain ⟨hwv,h61,h67⟩ := hshape
  have hmem : w ∈ ([23,31,37] : List ℕ) := by simp; omega
  have cw := List.all_eq_true.mp (c0.resolve_left (not_not_intro (gcd_eq eq0))) w hmem
  have c2 := List.all_eq_true.mp cw c (exp_mem hc hc1)
  simp only [checkAfterW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c2
  have c3 := c2.resolve_left (not_or.mpr ⟨((Nat.mul_le_mul_left M ((Nat.pow_le_pow_left hz0 5).trans hz5)).trans_lt hb2).not_ge,
    not_not_intro (gcd_eq eq2)⟩)
  have zlim : z < zLimit w := by
    unfold zLimit
    split_ifs with h h'
    · exact cut hb2 hz5 (c3.1.resolve_right (not_not_intro h))
    · omega
    · omega
  have cz := List.all_eq_true.mp c3.2 z (candidate_mem zlim hz (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cz
  have c4 := List.all_eq_true.mp (cz.resolve_left (not_or.mpr ⟨hz0.not_gt,
    ((Nat.mul_le_mul_left M hz5).trans_lt hb2).not_ge⟩)) e (exp_mem he he1)
  simp only [checkAfterZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c4
  let g := Nat.gcd (2*P) T
  let u := euclid T 128 T (2*P) 0 (T-1)
  have hf : ¬(0 < g ∧ (2*P*u+g) % T = 0 ∧ g*10^21 ≤ P*((u*d)%T)) := by
    rintro ⟨hg,hmod,hb'⟩
    rw [← inverse eq3 hmod] at hb'
    have hu := hb'.trans (Nat.mul_le_mul_left P (Nat.mod_le _ _))
    rw [mul_left_comm P] at hu
    exact (Nat.mul_lt_mul_of_pos_left hb3 hg).not_ge hu
  have c5 := (c4.resolve_left (not_or.mpr ⟨((Nat.mul_le_mul_left P
    ((Nat.pow_le_pow_left hzp.le 4).trans hp4)).trans_lt hb3).not_ge,
    not_or.mpr ⟨hdZ.not_ge,not_not_intro (gcd_eq eq3)⟩⟩)).resolve_left hf
  have plim : p < pLimit w z := by
    unfold pLimit
    split_ifs with h h'
    · exact h61 h.1 h.2
    · exact h67 h'.1 h'.2
    exact cut hb3 hp4 (c5.1.resolve_right (by omega))
  have cp := List.all_eq_true.mp c5.2 p (candidate_mem plim hp (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at cp
  have c6 := cp.resolve_left (not_or.mpr ⟨hzp.not_ge,
    not_or.mpr ⟨((Nat.mul_le_mul_left P hp4).trans_lt hb3).not_ge,hdP.not_ge⟩⟩)
  exact one_false hq (by omega) hpq hqr hrs hj hj1 hk hl hd1 hdQ hd2
    (by simp at hd; omega) hb4 eq4 (List.all_eq_true.mp c6 i (exp_mem hi hi1))

-- Sorted product and strict ordering adapted from the following proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H1.lean#L290-L293 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos470.erdos_470.parts.i.R3.H2.R1.lean#L247-L271 (via LTS Wiki)
private def Good (p e : ℕ) : Prop := p.Prime ∧ Odd p ∧ 0 < e

set_option maxHeartbeats 2000000 in
private lemma decompose {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 9)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : ¬11 ∣ n) (h3e : n.factorization 3 = 1)
    (ha : 3 ≤ n.factorization 5) (hb : n.factorization 7 = 1) :
    ∃ a b t c z e p q r s i j k l : ℕ,
      3 ≤ a ∧ b = 1 ∧ Good t c ∧ Good z e ∧ Good p i ∧ Good q j ∧ Good r k ∧ Good s l ∧
      7 < t ∧ t < z ∧ z < p ∧ p < q ∧ q < r ∧ r < s ∧
      n = 3*5^a*7^b*t^c*z^e*p^i*q^j*r^k*s^l := by
  have hn : n ≠ 0 := by rintro rfl; exact h11 (dvd_zero _)
  let L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 9 := (Finset.length_sort _).trans hc
  have hord : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup _ _
    exact (List.pairwise_and_iff.mpr ⟨hle,hnd⟩).imp fun {_ _} ⟨h₁,h₂⟩ => lt_of_le_of_ne h₁ h₂
  have hprod : (L.map fun x => x^n.factorization x).prod = n := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hmem (u : ℕ) (h : u ∈ L) : Good u (n.factorization u) ∧ u ≠ 11 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort _).mp h)
    exact ⟨⟨hp,ho.of_dvd_nat hd,hp.factorization_pos_of_dvd hn hd⟩,fun he => h11 (he ▸ hd)⟩
  have h3m : 3 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h3,hn⟩)
  have h5m : 5 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h5,hn⟩)
  have h7m : 7 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h7,hn⟩)
  rcases hL : L with _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨t,_ | ⟨z,_ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,_ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hL] at hlen
  rw [hL] at hord hprod h3m h5m h7m hmem
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true] at hord
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h3m h5m h7m
  have hu := (hmem u (by simp)).1
  have hv := (hmem v (by simp)).1
  have hw := (hmem w (by simp)).1
  have ht := (hmem t (by simp)).1
  have hu3 : u = 3 := by
    have := hu.1.two_le
    obtain ⟨i,hi⟩ := hu.2.1
    omega
  subst u
  have hv5 : v = 5 := by
    obtain ⟨i,hi⟩ := hv.2.1
    omega
  subst v
  have hw7 : w = 7 := by
    obtain ⟨i,hi⟩ := hw.2.1
    omega
  subst w
  have hz := (hmem z (by simp)).1
  have hp := (hmem p (by simp)).1
  have hq := (hmem q (by simp)).1
  have hr := (hmem r (by simp)).1
  have hs := (hmem s (by simp)).1
  refine ⟨_,_,t,_,z,_,p,q,r,s,_,_,_,_,ha,hb,ht,hz,hp,hq,hr,hs,by omega,by omega,
    by omega,by omega,by omega,by omega,?_⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,h3e,pow_one] at hprod
  exact hprod.symm.trans (by ring)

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

private lemma core_sum (a b : ℕ) : DivisorSum (3*5^a*7^b) (4*sigmaPE 5 a*sigmaPE 7 b) := by
  let L : List (ℕ × ℕ) := [(3,1),(5,a),(7,b)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl <;> dsimp only <;> decide
  have hsig := sum_divisors_eq_prod_sigmaPE L hpr (by simp [L])
  simpa only [DivisorSum, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, mul_assoc, pow_one, show sigmaPE 3 1 = 4 by decide] using hsig

private lemma DivisorSum.extend {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) (e : ℕ) : DivisorSum (m*p^e) (S*sigmaPE p e) := by
  unfold DivisorSum at *
  rw [sum_divisors_mul_coprime ((hp.coprime_iff_not_dvd.mpr hc).symm.pow_right e),
    sum_divisors_prime_pow_eq_sigmaPE hp, h]

private lemma DivisorSum.one {p m S : ℕ} (h : DivisorSum m S) (hp : p.Prime)
    (hc : ¬p ∣ m) : DivisorSum (m*p) (S*(p+1)) := by
  simpa [sigmaPE,add_comm] using h.extend hp hc 1

private lemma core_coprime {p : ℕ} (hp : p.Prime) (hp0 : 7 < p) (a b : ℕ) :
    ¬p ∣ 3*5^a*7^b := by
  apply not_dvd_extend b hp _ (by decide) hp0
  apply not_dvd_extend a hp _ (by decide) (by omega)
  exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) h)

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

private lemma fourth_bound {a w z p q r c e i j k : ℕ} (ha : 3 ≤ a)
    (hw : w.Prime) (hw0 : 7 < w) (hc : 1 ≤ c) (hz : z.Prime) (hwz : w < z) (he : 1 ≤ e)
    (hd : ∀ ⦃M A : ℕ⦄, M ∣ 3*5^a*7^1*w^c*z^e*p^i*q^j*r^k → DivisorSum M A → A < 2*M) :
    23 ≤ w ∧ 41 ≤ z := by
  have hv : 3*5^3*7^1*w*z ∣ 3*5^a*7^1*w^c*z^e*p^i*q^j*r^k := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl
      (Nat.pow_dvd_pow 5 ha)) dvd_rfl) (dvd_pow_self w (by omega))) (dvd_pow_self z (by omega))
  have hdw := (core_sum 3 1).one hw (core_coprime hw hw0 3 1)
  have hw1 := hd ((dvd_mul_right _ _).trans hv) hdw
  change 4992*(w+1) < 2*(2625*w) at hw1
  have hw20 : 20 ≤ w := by omega
  have hw23 : 23 ≤ w := by
    by_contra! h
    interval_cases w <;> revert hw <;> decide
  have hvz : ¬z ∣ 3*5^3*7^1*w := by
    simpa only [pow_one] using not_dvd_extend 1 hz (core_coprime hz (by omega) 3 1) hw.pos hwz
  have hz1 := hd hv (hdw.one hz hvz)
  change 4992*(w+1)*(z+1) < 2*(2625*w*z) at hz1
  refine ⟨hw23,?_⟩
  by_contra! h
  have hw37 : w ≤ 37 := by
    by_contra! hh
    have hw39 : w ≤ 39 := by omega
    interval_cases w <;> revert hw <;> decide
  have h1 := Nat.mul_le_mul (show w*38 ≤ (w+1)*37 by omega) (show z*41 ≤ (z+1)*40 by omega)
  ring_nf at h1 hz1
  omega

set_option maxHeartbeats 1500000 in
private lemma aux_bounds {a w z p q r s c e i j k l : ℕ}
    (ha : 3 ≤ a) (hw0 : 23 ≤ w) (hz0 : 41 ≤ z)
    (hwz : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l < 10^21) :
    a < 17 ∧ c < 8 ∧ e < 8 ∧ i < 8 ∧ j < 8 ∧ w < 852 ∧ z < 1800 ∧ p < 4500 ∧ q < 22000 ∧
    r < 500000 ∧ s < 6000000000 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! hh
    suffices 3*5^17*7^1*23^1*41^1*41^1*41^1*41^1*41^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^8*41^1*41^1*41^1*41^1*41^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^1*41^8*41^1*41^1*41^1*41^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^1*41^1*41^8*41^1*41^1*41^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^1*41^1*41^1*41^8*41^1*41^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*852^1*852^1*852^1*852^1*852^1*852^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^1*1800^1*1800^1*1800^1*1800^1*1800^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^1*41^1*4500^1*4500^1*4500^1*4500^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^1*41^1*41^1*22000^1*22000^1*22000^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^1*41^1*41^1*41^1*500000^1*500000^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega
  · by_contra! hh
    suffices 3*5^3*7^1*23^1*41^1*41^1*41^1*41^1*6000000000^1 ≤
        3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l by omega
    gcongr <;> omega

set_option maxHeartbeats 1200000 in
private lemma full_cover {a w z p q r s c e i j k l : ℕ}
    (ha : 3 ≤ a) (hw0 : 23 ≤ w) (hz0 : 41 ≤ z) (hw37 : w ≤ 37)
    (hwz : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hc : 1 ≤ c) (he : 1 ≤ e) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsize : 3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l < 10^21)
    (hw : w.Prime) (hz : z.Prime) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) :
    Cover (3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l) ∧
    DivisorSum (3*5^a*7^1*w^c*z^e) (4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e) ∧
    DivisorSum (3*5^a*7^1*w^c*z^e*p^i) (4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i) ∧
    DivisorSum (3*5^a*7^1*w^c*z^e*p^i*q^j) (4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j) ∧
    DivisorSum (3*5^a*7^1*w^c*z^e*p^i*q^j*r^k)
      (4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k) ∧
    DivisorSum (3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l)
      (4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by
  obtain ⟨_,_,_,_,_,hw1,hz1,hp1,hq1,hr1,hs1⟩ := aux_bounds ha hw0 hz0 hwz hzp hpq hqr hrs hc he hi hj hk hl hsize
  have cw {v : ℕ} (hv : v.Prime) (hv0 : 7 < v) := core_coprime hv hv0 a 1
  have cz {v : ℕ} (hv : v.Prime) (hv0 : w < v) := not_dvd_extend c hv (cw hv (by omega)) hw.pos hv0
  have cp {v : ℕ} (hv : v.Prime) (hv0 : z < v) := not_dvd_extend e hv (cz hv (by omega)) hz.pos hv0
  have cq {v : ℕ} (hv : v.Prime) (hv0 : p < v) := not_dvd_extend i hv (cp hv (by omega)) hp.pos hv0
  have cr {v : ℕ} (hv : v.Prime) (hv0 : q < v) := not_dvd_extend j hv (cq hv (by omega)) hq.pos hv0
  have cs := not_dvd_extend k hs (cr hs (by omega)) hr.pos hrs
  have hm0 : 2625 ≤ 3*5^a*7^1 := by
    change 3*5^3*7^1 ≤ _
    gcongr; decide
  have c0 := core_cover ha
  have s0 := core_sum a 1
  have c1 := lift_cover c c0 hw (cw hw (by omega)) (by omega)
  have s1 := s0.extend hw (cw hw (by omega)) c
  have hm1 := Nat.mul_le_mul hm0 ((by omega : 23 ≤ w).trans (Nat.le_self_pow (by omega : c ≠ 0) w))
  have c2 := lift_cover e c1 hz (cz hz (by omega)) (by omega)
  have s2 := s1.extend hz (cz hz (by omega)) e
  have hm2 := Nat.mul_le_mul hm1 ((by omega : 41 ≤ z).trans (Nat.le_self_pow (by omega : e ≠ 0) z))
  have c3 := lift_cover i c2 hp (cp hp (by omega)) (by omega)
  have s3 := s2.extend hp (cp hp (by omega)) i
  have hm3 := Nat.mul_le_mul hm2 ((by omega : 41 ≤ p).trans (Nat.le_self_pow (by omega : i ≠ 0) p))
  have c4 := lift_cover j c3 hq (cq hq (by omega)) (by omega)
  have s4 := s3.extend hq (cq hq (by omega)) j
  have hm4 := Nat.mul_le_mul hm3 ((by omega : 41 ≤ q).trans (Nat.le_self_pow (by omega : j ≠ 0) q))
  have c5 := lift_cover k c4 hr (cr hr (by omega)) (by omega)
  have s5 := s4.extend hr (cr hr (by omega)) k
  have hm5 := Nat.mul_le_mul hm4 ((by omega : 41 ≤ r).trans (Nat.le_self_pow (by omega : k ≠ 0) r))
  have c6 := lift_cover l c5 hs cs (by omega)
  have s6 := s5.extend hs cs l
  exact ⟨c6,s2,s3,s4,s5,s6⟩

private def tinySeed105 : List ℕ := [7,5,3,1]


private lemma tinyMany {n d : ℕ} (hcore : 105 ∣ n) (hn : 105 ≤ n) (hd : 0 < d) (hd' : d < 18)
    (hmod : d % 4 = 2) (hrep : d ∉ ([2,14] : List ℕ)) : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
  have hsub : tinySeed105.toFinset ⊆ n.properDivisors := by
    have ck : tinySeed105.all (fun x => decide (105 % x = 0 ∧ x < 105)) = true := by decide +kernel
    intro x hx
    obtain ⟨hxv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp ck x (List.mem_toFinset.mp hx))
    exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxv).trans hcore,hlt.trans_le hn⟩
  have hiv := validIvs_subsetSumIvs tinySeed105 (nodup_of_nodupBool (by decide +kernel : nodupBool tinySeed105 = true))
  simp only [List.mem_cons,List.not_mem_nil] at hrep
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ tinySeed105.toFinset, ∑ x ∈ T, x = d := by
    have : d=6 ∨ d=10 := by omega
    exact hiv (3,13) (by decide +kernel) _ (by omega) (by omega)
  exact ⟨T,hT.trans hsub,ht⟩

set_option maxHeartbeats 1800000 in
private lemma main_step {n a w z p q r s c e i j k l : ℕ}
    (ha : 3 ≤ a) (hw : Good w c) (hz : Good z e) (hp : Good p i)
    (hq : Good q j) (hr : Good r k) (hs : Good s l)
    (hw7 : 7 < w) (hwz : w < z) (hzp : z < p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hn : n = 3*5^a*7^1*w^c*z^e*p^i*q^j*r^k*s^l) (hsize : n < 10^21)
    (ho : Odd n) (hab : n.Abundant) (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (shape : 23 ≤ w → 41 ≤ z → Shape w z p) : n.Pseudoperfect := by
  obtain ⟨hw,_,hc⟩ := hw
  obtain ⟨hz,_,he⟩ := hz
  obtain ⟨hp,_,hi⟩ := hp
  obtain ⟨hq,_,hj⟩ := hq
  obtain ⟨hr,_,hk⟩ := hr
  obtain ⟨hs,_,hl⟩ := hs
  let P := 3*5^a*7^1*w^c*z^e*p^i*q^j*r^k
  let S := 4*sigmaPE 5 a*sigmaPE 7 1*sigmaPE w c*sigmaPE z e*sigmaPE p i*sigmaPE q j*sigmaPE r k
  have hn' : n = P*s^l := hn
  have hwpos := hw.pos
  have hzpos := hz.pos
  have hppos := hp.pos
  have hqpos := hq.pos
  have hrpos := hr.pos
  have hspos := hs.pos
  have hnpos : 0 < n := by rw [hn]; positivity
  have hP : 0 < P := by dsimp only [P]; positivity
  have hd' := divisors_deficient hn' hP (hs.one_lt.trans_le (Nat.le_self_pow (by omega : l ≠ 0) s)) hd
  obtain ⟨hw0,hz0⟩ := fourth_bound ha hw hw7 hc hz hwz he hd'
  rw [hn] at hsize
  obtain ⟨⟨A,hA,hB,hiv⟩,s2,s3,s4,hS,h4⟩ := full_cover ha hw0 hz0 (by have := (shape hw0 hz0).1; omega) hwz hzp hpq hqr hrs hc he hi hj hk hl hsize hw hz hp hq hr hs
  have hdef : S < 2*P := hd' dvd_rfl hS
  change DivisorSum _ (S*sigmaPE s l) at h4
  rw [← hn] at hA hB h4
  have hs1 := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 23) (by omega : 23 ≤ s) l
  have hu : S*sigmaPE s l*22 ≤ 46*n := by
    rw [hn']
    have h := Nat.mul_le_mul hdef.le hs1.le
    convert h using 1 <;> ring
  have h105 : 105 ∣ n := by
    rw [hn]
    iterate 6 apply dvd_mul_of_dvd_left
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (Nat.pow_dvd_pow 5 (by omega : 1 ≤ a)))
      (Nat.pow_dvd_pow 7 le_rfl)
  have hn0 := Nat.le_of_dvd hnpos h105
  have hab' : 2*n < S*sigmaPE s l := by
    unfold DivisorSum at h4
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors] at h4
    have ha' : n < ∑ d ∈ n.properDivisors, d := hab
    omega
  let d := S*sigmaPE s l - 2*n
  have hpos : 0 < d := Nat.sub_pos_of_lt hab'
  have hmod : d % 4 = 2 := by
    have hd4 : 4 ∣ S*sigmaPE s l := by simp only [S,mul_assoc]; exact dvd_mul_right _ _
    obtain ⟨t,ht⟩ := hd4
    obtain ⟨u,hu'⟩ := ho
    unfold d
    omega
  obtain ⟨T,hT,ht⟩ : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = d := by
    by_cases h : 18 ≤ d
    · obtain ⟨T,hT,ht⟩ := hiv d h (by unfold d; omega)
      exact ⟨T,hT.trans hA,ht⟩
    by_cases hrep : d ∈ ([2,14] : List ℕ)
    · obtain ⟨ha1,hc1,he1,hi1,hj1,_⟩ := aux_bounds ha hw0 hz0 hwz hzp hpq hqr hrs hc he hi hj hk hl hsize
      have heq : 2*n+d = S*sigmaPE s l := Nat.add_sub_of_le hab'.le
      rw [hn] at heq
      let U := 3*5^a*7^1*w^c*z^e
      have hv4 : U*p^i*q^j ∣ P := dvd_mul_right _ _
      have hv3 : U*p^i ∣ P := (dvd_mul_right _ _).trans hv4
      have hv2 : U ∣ P := (dvd_mul_right _ _).trans hv3
      have hcp : ¬p ∣ U := not_dvd_extend e hp (not_dvd_extend c hp (core_coprime hp (by omega) a 1) hw.pos (by omega)) hz.pos hzp
      have hcq : ¬q ∣ U*p^i := not_dvd_extend i hq (not_dvd_extend e hq (not_dvd_extend c hq
        (core_coprime hq (by omega) a 1) hw.pos (by omega)) hz.pos (by omega)) hp.pos hpq
      have dp := hd' ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self p (by omega : i ≠ 0))).trans hv3) (s2.one hp hcp)
      have dq := hd' ((Nat.mul_dvd_mul dvd_rfl (dvd_pow_self q (by omega : j ≠ 0))).trans hv4) (s3.one hq hcq)
      rw [← mul_assoc 2 U p] at dp
      rw [← mul_assoc 2 (U*p^i) q] at dq
      exact False.elim (no_gap ha ha1 (shape hw0 hz0) hz hp hq hz0 hzp hpq hqr hrs hc he hi hj hk hl
        hc1 he1 hi1 hj1 (hd' hv2 s2) dp (hd' hv3 s3) dq (hd' hv4 s4) hrep hsize heq)
    exact tinyMany h105 hn0 hpos (by omega) hmod hrep
  unfold DivisorSum at h4
  exact pseudoperfect_of_complement hnpos (by rw [h4]; exact hab') hT (by rw [h4]; exact ht)

private lemma jump {u v : ℕ} (hu : Odd u) (hv : Odd v) (hlt : u < v) : u+2 ≤ v := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  omega

end OddFiveCubedSeven

open OddFiveCubedSeven

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H3_R1.H1 := by
  intro ⟨c29,c39,_,c69,c183,c225,c61,_⟩ n hsize ho hab hdef h3 hncard h3e h5 h7 h11 ha hb
  obtain ⟨a,b,w,c,z,e,p,q,r,s,i,j,k,l,ha,hb,hw,hz0,hp0,hq0,hr0,hs0,hw7,hwz,hzp,hpq,hqr,hrs,hn⟩ :=
    decompose ho h3 hncard h5 h7 h11 h3e ha hb
  subst b
  by_contra hnot
  have hwe : n.Weird := ⟨hab,hnot⟩
  apply hnot
  refine main_step ha hw hz0 hp0 hq0 hr0 hs0 hw7 hwz hzp hpq hqr hrs hn hsize ho hab hdef ?_
  intro hw23 hz41
  obtain ⟨hwpr,hwo,hc⟩ := hw
  obtain ⟨hz,hzo,he⟩ := hz0
  obtain ⟨hp,hpo,hi⟩ := hp0
  obtain ⟨hq,hqo,hj⟩ := hq0
  obtain ⟨hr,hro,hk⟩ := hr0
  obtain ⟨hs,hso,hl⟩ := hs0
  have hwz2 := jump hwo hzo hwz
  have hzp2 := jump hzo hpo hzp
  have hpq2 := jump hpo hqo hpq
  have hqr2 := jump hqo hro hqr
  have hrs2 := jump hro hso hrs
  let L := [(3,1),(5,a),(7,1),(w,c),(z,e),(p,i),(q,j),(r,k),(s,l)]
  have hpr : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> first | assumption | decide
  have hpw : L.Pairwise (fun x y => x.1 < y.1) := by
    simp [L]; omega
  have hprod : (L.map fun (p,e) => p^e).prod = n := by
    simp only [L,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [hn]; ring
  have hgood := And.intro hpr hpw
  have hsize' := hprod.trans_lt hsize
  let m : ℕ := (L.map fun x => x.1^x.2).prod
  have hm : m = n := by simpa only [L,List.map_cons,List.map_nil,m] using hprod
  have hweird : m.Weird := by rw [hm]; exact hwe
  have hdef' : ∀ d ∈ m.properDivisors, d.Deficient := by rw [hm]; exact hdef
  have hw39 : w < 39 := by
    by_contra! h
    refine c39 [(3,1),(5,a),(7,1)] [(w,c),(z,e),(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize' hweird hdef'
    exact ⟨(.cons ⟨by dsimp; decide,rfl,by decide,by simp⟩ (.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,le_rfl,by simp⟩ .nil))),
      ⟨by dsimp; omega,by dsimp; omega,hwpr,hwo,hc,hwz2,by dsimp; omega,
      hz,hzo,he,hzp2,by dsimp; omega,
      hp,hpo,hi,hpq2,by dsimp; omega,
      hq,hqo,hj,hqr2,by dsimp; omega,
      hr,hro,hk,hrs2,by dsimp; omega,
      hs,hso,hl,trivial⟩,rfl⟩
  have h29 : w ≠ 29 := by
    rintro rfl
    refine c29 [(3,1),(5,a),(7,1),(29,c)] [(z,e),(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize' hweird hdef'
    exact ⟨(.cons ⟨by dsimp; decide,rfl,by decide,by simp⟩ (.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,le_rfl,by simp⟩ (.cons ⟨hwpr,rfl,hc,by simp⟩ .nil)))),
      ⟨by dsimp; omega,by dsimp; omega,hz,hzo,he,hzp2,by dsimp; omega,
      hp,hpo,hi,hpq2,by dsimp; omega,
      hq,hqo,hj,hqr2,by dsimp; omega,
      hr,hro,hk,hrs2,by dsimp; omega,
      hs,hso,hl,trivial⟩,rfl⟩
  have hwset : w=23 ∨ w=31 ∨ w=37 := by
    interval_cases w <;> revert hwpr h29 <;> decide
  have h31 : w=31 → z < 61 := by
    rintro rfl
    by_contra! h
    refine c61 [(3,1),(5,a),(7,1),(31,c)] [(z,e),(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize' hweird hdef'
    exact ⟨(.cons ⟨by dsimp; decide,rfl,by decide,by simp⟩ (.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,le_rfl,by simp⟩ (.cons ⟨hwpr,rfl,hc,by simp⟩ .nil)))),
      ⟨by dsimp; omega,by dsimp; omega,hz,hzo,he,hzp2,by dsimp; omega,
      hp,hpo,hi,hpq2,by dsimp; omega,
      hq,hqo,hj,hqr2,by dsimp; omega,
      hr,hro,hk,hrs2,by dsimp; omega,
      hs,hso,hl,trivial⟩,rfl⟩
  have h37 : w=37 → z < 69 := by
    rintro rfl
    by_contra! h
    refine c69 [(3,1),(5,a),(7,1),(37,c)] [(z,e),(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize' hweird hdef'
    exact ⟨(.cons ⟨by dsimp; decide,rfl,by decide,by simp⟩ (.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,le_rfl,by simp⟩ (.cons ⟨hwpr,rfl,hc,by simp⟩ .nil)))),
      ⟨by dsimp; omega,by dsimp; omega,hz,hzo,he,hzp2,by dsimp; omega,
      hp,hpo,hi,hpq2,by dsimp; omega,
      hq,hqo,hj,hqr2,by dsimp; omega,
      hr,hro,hk,hrs2,by dsimp; omega,
      hs,hso,hl,trivial⟩,rfl⟩
  refine ⟨by omega,?_,?_⟩
  · rintro rfl rfl
    by_contra! h
    refine c225 [(3,1),(5,a),(7,1),(37,c),(61,e)] [(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize' hweird hdef'
    exact ⟨(.cons ⟨by dsimp; decide,rfl,by decide,by simp⟩ (.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,le_rfl,by simp⟩ (.cons ⟨hwpr,rfl,hc,by simp⟩ (.cons ⟨hz,rfl,he,by simp⟩ .nil))))),
      ⟨by dsimp; omega,by dsimp; omega,hp,hpo,hi,hpq2,by dsimp; omega,
      hq,hqo,hj,hqr2,by dsimp; omega,
      hr,hro,hk,hrs2,by dsimp; omega,
      hs,hso,hl,trivial⟩,rfl⟩
  · rintro rfl rfl
    by_contra! h
    refine c183 [(3,1),(5,a),(7,1),(37,c),(67,e)] [(p,i),(q,j),(r,k),(s,l)] ?_ hgood hsize' hweird hdef'
    exact ⟨(.cons ⟨by dsimp; decide,rfl,by decide,by simp⟩ (.cons ⟨by dsimp; decide,rfl,ha,by simp⟩ (.cons ⟨by dsimp; decide,rfl,le_rfl,by simp⟩ (.cons ⟨hwpr,rfl,hc,by simp⟩ (.cons ⟨hz,rfl,he,by simp⟩ .nil))))),
      ⟨by dsimp; omega,by dsimp; omega,hp,hpo,hi,hpq2,by dsimp; omega,
      hq,hqo,hj,hqr2,by dsimp; omega,
      hr,hro,hk,hrs2,by dsimp; omega,
      hs,hso,hl,trivial⟩,rfl⟩

