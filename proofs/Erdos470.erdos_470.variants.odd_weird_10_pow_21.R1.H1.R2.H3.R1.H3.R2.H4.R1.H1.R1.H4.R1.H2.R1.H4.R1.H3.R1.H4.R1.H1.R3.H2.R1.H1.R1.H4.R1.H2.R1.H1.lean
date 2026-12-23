import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H4.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, false), (1663, 1, false)] 1665 3 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (1723, 1, false)] 1725 3 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (1747, 1, false)] 1749 3 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (1753, 1, false)] 1755 3 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (1777, 1, false)] 1779 3 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (1783, 1, false)] 1785 3 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (2017, 1, false)] 2019 3 (10 ^ 21) ∧     closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true)] 2019 4 (10 ^ 21)) →   closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, false)] 1659 4 (10 ^ 21)

-- Subset sums of proper divisors of 3^2 * 5^2 * 11^a
-- cover the interval from 23 to the reflected endpoint. Lift this interval
-- through each later prime power. A modular sieve rules out the three gaps.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddSixteenFiftyNine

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

private def gaps : List ℕ := [2,7,22]

private def base (a : ℕ) : List ℕ :=
  (([1,3,5,9,15,25,45,75,225].flatMap fun i =>
    (List.range (a + 1)).map fun j => i * 11 ^ j).insertionSort (· ≥ ·)).tail

private def checkBase (a : ℕ) : Bool :=
  let L := base a
  let m := 225 * 11 ^ a
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (m ≤ 2 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 23 ∧ L.sum - 23 ≤ j.2)) &&
    (List.range 23).all (fun t => decide (t ∈ gaps) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 3000000 in
private lemma base_ok : ((List.range 3).map (· + 2)).all checkBase = true := by
  decide +kernel

private def survives (m S lo d : ℕ) : Bool :=
  decide (m*lo < 10^21 ∧ d % Nat.gcd (2*m) S = 0)

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

-- After adjoining the two smallest new primes to the prefix, write
-- 2*m*x + d = S*y. Compute a Euclidean coefficient w and verify that
-- w*d ≡ gcd(2*m,S)*x modulo S. Its least residue lies outside the
-- allowed interval, and the next representative is always too large.
private def reject (m S p d : ℕ) : Bool :=
  !survives m S (p^2) d ||
    let g := Nat.gcd (2*m) S
    let w := euclid S 128 S (2*m) 0 (S-1)
    let t := (w*d) % S
    decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*(t+S) ∧
      (g*10^21 ≤ m*t ∨ t < g*p^2))


private def candidates (n d : ℕ) : List ℕ :=
  (List.range n).filter fun p =>
    decide (1659 ≤ p ∧ Nat.gcd p 7420738134810 = 1) &&
      survives 1824075 (3644732 * (1+p)) 1 d

private def checkGap (d : ℕ) : Bool :=
  (candidates 2019 d).all fun p => (candidates 7000 d).all fun q =>
    decide (q ≤ p) || reject (1824075*p*q) (3644732*(1+p)*(1+q)) q d

set_option maxHeartbeats 5000000 in
private lemma gaps_ok : gaps.all checkGap = true := by
  decide +kernel


private def Cover (m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, m ≤ 2 * (∑ d ∈ A, d) ∧
    ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A, d) - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private lemma base_cover {a : ℕ} (ha : 2 ≤ a) (ha' : a < 5) :
    Cover (225 * 11 ^ a) ∧
    ∀ t < 23, t ∉ gaps → ∃ T ⊆ (225 * 11 ^ a).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn,hd⟩,hs⟩,hi⟩,hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (base a).toFinset, d) = (base a).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (base a).toFinset ⊆ (225 * 11 ^ a).properDivisors := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hv := validIvs_subsetSumIvs (base a) hnodup
  constructor
  · refine ⟨_, hsub, hsum ▸ hs, ?_⟩
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hi
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    intro t ht ht'
    rw [hsum] at ht'
    exact hv j hj t (h1.trans ht) (ht'.trans h2)
  · intro t ht hgap
    have hx := List.all_eq_true.mp hl t (List.mem_range.mpr ht)
    simp only [hgap, decide_false, Bool.false_or] at hx
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hx
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    obtain ⟨T,hT,hv⟩ := hv j hj t h1 h2
    exact ⟨T,hT.trans hsub,hv⟩

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 2 * (46 + p * 23) ≤ m) : Cover (m * p^a) := by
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
  · rw [hS, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)
  · rw [hS]; exact hV

private lemma tail_upper (p q r s i j k l a b : ℕ)
    (hp : 1303 ≤ p) (hq : 1303 ≤ q) (hr : 1303 ≤ r) (hs : 1303 ≤ s) :
    3 * (403 * sigmaPE 11 a * sigmaPE 67 b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)) ≤
    7 * (225 * 11^a * 67^b * (p^i*q^j*r^k*s^l)) := by
  have h1 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 11) (le_refl 11) a).le
  have h2 := (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 67) (le_refl 67) b).le
  have h3 := (sigmaPE_mul_sub_lt_of_le (by decide) hp i).le
  have h4 := (sigmaPE_mul_sub_lt_of_le (by decide) hq j).le
  have h5 := (sigmaPE_mul_sub_lt_of_le (by decide) hr k).le
  have h6 := (sigmaPE_mul_sub_lt_of_le (by decide) hs l).le
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5) h6)
  norm_num at h8
  linarith only [h8, Nat.zero_le (11^a*67^b*(p^i*q^j*r^k*s^l))]
private lemma necessary {m S d x y lo : ℕ} (hx : lo ≤ x)
    (hsize : m*x < 10^21) (he : 2*m*x + d = S*y) : survives m S lo d = true := by
  apply decide_eq_true
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left m hx) hsize, ?_⟩
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma reject_sound {m S p d x y : ℕ} (hx : p^2 ≤ x)
    (hsize : m*x < 10^21) (he : 2*m*x + d = S*y)
    (hck : reject m S p d = true) : False := by
  have hsur := necessary hx hsize he
  simp only [reject, hsur, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hck
  let g := Nat.gcd (2*m) S
  let w := euclid S 128 S (2*m) 0 (S-1)
  let t := (w*d) % S
  obtain ⟨hg,hmod,hbound,hbad⟩ := hck
  have hr : g*x % S = t := by
    have hh : (2*m*w+g)*x + w*d = S*(w*y) + g*x := by
      linear_combination w * he
    have h := congrArg (· % S) hh
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at h
    exact h.symm
  have hlt : m*(g*x) < g*10^21 := by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hsize hg
  have heq : t = g*x := by
    by_cases h : g*x < S
    · exact hr.symm.trans (Nat.mod_eq_of_lt h)
    by_cases hS : S = 0
    · rw [hS, Nat.mod_zero] at hr
      exact hr.symm
    exfalso
    apply hlt.not_ge
    apply hbound.trans
    apply Nat.mul_le_mul_left
    change t + S ≤ _
    rw [← hr]
    have hh := Nat.mod_add_div (g*x) S
    have hS0 : 0 < S := Nat.pos_of_ne_zero hS
    have hd : 1 ≤ g*x / S := (Nat.le_div_iff_mul_le hS0).mpr (by omega)
    have h1 := Nat.le_mul_of_pos_right S hd
    omega
  change g*10^21 ≤ m*t ∨ t < g*p^2 at hbad
  rw [heq] at hbad
  exact hbad.elim hlt.not_ge (Nat.mul_le_mul_left _ hx).not_gt


private lemma mem_candidates {p n d x y : ℕ} (hp : p.Prime) (hl : 1659 ≤ p)
    (hu : p < n) (hx : 0 < x) (hsize : 1824075*x < 10^21)
    (he : 2*1824075*x+d=3644732*(1+p)*y) : p ∈ candidates n d := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 37) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  have htest : p.gcd 7420738134810 = 1 := by
    change p.Coprime (2*3*5*7*11*13*17*19*23*29*31*37)
    repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hu, by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hl,htest⟩, necessary hx hsize he⟩⟩

private lemma no_gap {b p q x y d : ℕ} (hb : 1 ≤ b) (hb' : b < 3)
    (hp : p.Prime) (hq : q.Prime) (hl : 1659 ≤ p) (hu : p < 2019)
    (hpq : p < q) (hq1 : q < 7000) (hx : q^2 ≤ x)
    (hsize : 225 * 11^2 * 67^b * (p*q*x) < 10^21)
    (he : 2 * (225 * 11^2 * 67^b) * (p*q*x) + d =
      403 * sigmaPE 11 2 * sigmaPE 67 b * ((1+p)*(1+q)*y))
    (hd : d ∈ gaps) : False := by
  have hxpos : 0 < p*q*x := by
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hpos : 0 < x := lt_of_lt_of_le (by positivity) hx
    positivity
  rcases (by omega : b = 1 ∨ b = 2) with rfl|rfl
  · change 1824075 * (p*q*x) < 10^21 at hsize
    change 2*1824075*(p*q*x)+d = 3644732*((1+p)*(1+q)*y) at he
    have hp' := mem_candidates hp hl hu hxpos hsize (y := (1+q)*y)
      (by simpa only [mul_assoc] using he)
    have hq' := mem_candidates hq (by omega) hq1 hxpos hsize (y := (1+p)*y)
      (by rw [mul_comm (1+p) (1+q)] at he; simpa only [mul_assoc] using he)
    have h1 := List.all_eq_true.mp gaps_ok d hd
    have h2 := List.all_eq_true.mp h1 p hp'
    have h := List.all_eq_true.mp h2 q hq'
    simp only [hpq.not_ge, decide_false, Bool.false_or] at h
    refine reject_sound hx ?_ (y := y) ?_ h
    · simpa only [mul_assoc] using hsize
    · simpa only [mul_assoc] using he
  · have h := necessary hxpos hsize he
    have hbad : gaps.all (fun t => !survives (225 * 11^2 * 67^2)
      (403 * sigmaPE 11 2 * sigmaPE 67 2) 1 t) = true := by decide
    have hfalse := List.all_eq_true.mp hbad d hd
    simp only [h, Bool.not_true, Bool.false_eq_true] at hfalse

private lemma end_bounds {a b p q r s i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hp : 1659 ≤ p) (hq0 : 1661 ≤ q) (hr : q < r) (hs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : 225 * 11^a * 67^b * (p^i*q^j*r^k*s^l) < 10^21) :
    a < 5 ∧ b < 3 ∧ i = 1 ∧ j = 1 ∧ q < 7000 ∧ r ≤ 15000 ∧ s ≤ 121000 := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s^l := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h'
    suffices 225 * 11^5 * 67^1 * (1659*1661*1661*1661) ≤
        225 * 11^a * 67^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 225 * 11^2 * 67^3 * (1659*1661*1661*1661) ≤
        225 * 11^a * 67^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 225 * 11^2 * 67^1 * (1659^2*1661^1*1661^1*1661^1) ≤
        225 * 11^a * 67^b * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 225 * 11^2 * 67^1 * (1659^1*1661^2*1661^1*1661^1) ≤
        225 * 11^a * 67^b * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 225 * 11^2 * 67^1 * (1659*7000*7000*7000) ≤
        225 * 11^a * 67^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 225 * 11^2 * 67^1 * (1659*1661*15000*15000) ≤
        225 * 11^a * 67^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h'
    suffices 225 * 11^2 * 67^1 * (1659*1661*1661*121000) ≤
        225 * 11^a * 67^b * (p*q*r*s) by omega
    gcongr <;> omega

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma cover_end {a b p q r s : ℕ} (i j k l : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hp0 : 1659 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hpmax : p ≤ 5000) (hrmax : r ≤ 15000) (hsmax : s ≤ 121000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hc : Cover (225 * 11^a)) :
    Cover (225 * 11^a * 67^b * (p^i*q^j*r^k*s^l)) := by
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : 67 ≤ u) : ¬u ∣ 225 * 11^a := by
    apply not_dvd_extend a hu _ (by decide) (by omega)
    change ¬u ∣ 9*5^2
    apply not_dvd_extend 2 hu _ (by decide) (by omega)
    exact fun h => (show 9 < u by omega).not_ge (Nat.le_of_dvd (by decide) h)
  have hm0 : 27225 ≤ 225 * 11^a := Nat.mul_le_mul_left 225
    (Nat.pow_le_pow_right (by decide : 0 < 11) ha)
  have c1 := lift_cover b hc (by decide : Nat.Prime 67) (cop1 (by decide) le_rfl) (by omega)
  have hm1 : 1824075 ≤ 225 * 11^a * 67^b :=
    Nat.mul_le_mul hm0 (Nat.le_self_pow (by omega : b ≠ 0) 67)
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : 67 < u) : ¬u ∣ 225 * 11^a * 67^b :=
    not_dvd_extend b hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover i c1 hp (cop2 hp (by omega)) (by omega)
  have hm2 : 3026140425 ≤ 225 * 11^a * 67^b * p^i :=
    Nat.mul_le_mul hm1 ((by omega : 1659 ≤ p).trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 225 * 11^a * 67^b * p^i :=
    not_dvd_extend i hu (cop2 hu (by omega)) (by omega) hu0
  have c3 := lift_cover j c2 hq (cop3 hq (by omega)) (by omega)
  have hm3 : 5020366965075 ≤ 225 * 11^a * 67^b * p^i * q^j :=
    Nat.mul_le_mul hm2 ((by omega : 1659 ≤ q).trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ 225 * 11^a * 67^b * p^i * q^j :=
    not_dvd_extend j hu (cop3 hu (by omega)) (by omega) hu0
  have c4 := lift_cover k c3 hr (cop4 hr (by omega)) (by omega)
  have hm4 : 8328788795059425 ≤ 225 * 11^a * 67^b * p^i * q^j * r^k :=
    Nat.mul_le_mul hm3 ((by omega : 1659 ≤ r).trans (Nat.le_self_pow (by omega) _))
  have cop5 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬u ∣ 225 * 11^a * 67^b * p^i * q^j * r^k :=
    not_dvd_extend k hu (cop4 hu (by omega)) (by omega) hu0
  have c5 := lift_cover l c4 hs (cop5 hs (by omega)) (by omega)
  simpa only [mul_assoc] using c5


private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

set_option maxHeartbeats 1000000 in
private lemma excludes_1659 {n a b p q r s i j k l : ℕ}
    (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (haeq : a = 2) (hp0 : 1659 ≤ p) (hpq : p+2 ≤ q) (hp1 : p < 2019) (hqr : q < r) (hrs : r < s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 225 * 11^a * 67^b * (p^i*q^j*r^k*s^l))
    (hsig : ∑ d ∈ n.divisors, d = 403 * sigmaPE 11 a * sigmaPE 67 b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l))
    (hnmax : n < 10^21) (hw : n.Weird) : False := by
  have hq0 : 1661 ≤ q := by omega
  have hnmin : 27225 ≤ n := by
    rw [hn]
    change 225 * 11^2 * 67^0 * (1*1*1*1) ≤ _
    gcongr <;> first | omega | exact Nat.one_le_pow _ _ (by omega)
  have hnpos : 0 < n := by omega
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  apply hw.2
  suffices ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d by
    obtain ⟨T,hT,hS⟩ := this
    exact pseudoperfect_of_complement hnpos hAb hT hS
  have hbound := hnmax
  rw [hn] at hbound
  obtain ⟨ha',hb',hi1,hj1,hq1,hrmax,hsmax⟩ :=
    end_bounds ha hb hp0 hq0 hqr hrs hi hj hk hl hbound
  obtain ⟨hc,hsmall⟩ := base_cover ha ha'
  by_cases hlow : d < 23
  · have hdm : 225 * 11^a ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    suffices d ∉ gaps by
      obtain ⟨T,hT,hS⟩ := hsmall d hlow this
      exact ⟨T, hT.trans (proper_mono hdm hnpos), hS⟩
    intro hgap
    rw [hsig, hn, ← mul_assoc 2] at hd
    have hx2 : q^2 ≤ r^k*s^l := by
      rw [pow_two]
      exact Nat.mul_le_mul (hqr.le.trans (Nat.le_self_pow (by omega) _))
        ((by omega : q ≤ s).trans (Nat.le_self_pow (by omega) _))
    subst a i j
    refine no_gap hb hb' hp hq hp0 hp1 (by omega) hq1 hx2 ?_
      (y := sigmaPE r k * sigmaPE s l) ?_ hgap
    · simpa only [pow_one,mul_assoc] using hbound
    · simpa only [show ∀ u, sigmaPE u 1 = 1+u from fun u => by simp [sigmaPE], pow_one, mul_assoc] using hd
  · have hcov := cover_end i j k l ha hb hp hq hr hs hp0 (by omega) hqr hrs (by omega) hrmax hsmax hi hj hk hc
    rw [← hn] at hcov
    obtain ⟨A,hA,hsize,hinterval⟩ := hcov
    have hub : 3 * (∑ z ∈ n.divisors, z) ≤ 7*n := by
      rw [hsig, hn]
      exact tail_upper p q r s i j k l a b (by omega) (by omega) (by omega) (by omega)
    obtain ⟨T,hT,hS⟩ := hinterval d (by omega) (by omega)
    exact ⟨T,hT.trans hA,hS⟩

end OddSixteenFiftyNine

open OddSixteenFiftyNine
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro h xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hdef
  rcases h with ⟨_,_,_,_,_,_,_,h2019⟩
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', a⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p67', b⟩, xs4, h67, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h11 with ⟨_, rfl, ha, haeq⟩
  rcases h67 with ⟨_, rfl, hb, _⟩
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he5 : e5 = 2 := (he5_eq rfl).symm
  subst e3 e5
  have ha2 : a = 2 := (haeq rfl).symm
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp0,hp2,hp,hpo,hi,hpq,hq2,hq,hqo,hj,hqr,hr2,hr,hro,hk,hrs,hs2,hs,hso,hl,_⟩
  have hn : n = 225 * 11^a * 67^b * (p^i*q^j*r^k*s^l) := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hsig : ∑ d ∈ n.divisors, d = 403 * sigmaPE 11 a * sigmaPE 67 b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
    have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
    dsimp only [n]
    rw [hs']
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, show sigmaPE 3 2 = 13 by decide,
      show sigmaPE 5 2 = 31 by decide]
    ring
  by_cases hp1 : p < 2019
  · exact excludes_1659 ha hb hp hq hr hs ha2 hp0 hpq hp1 (by omega) (by omega)
      hi hj hk hl hn hsig hnmax hw
  have hb1 : b = 1 := by
    by_contra h
    change 1 ≤ b at hb
    have hsize := hnmax
    rw [hn] at hsize
    suffices 225 * 11^2 * 67^2 * (2019^1*2019^1*2019^1*2019^1) ≤
        225 * 11^a * 67^b * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  refine h2019 [(3,2),(5,2),(11,a),(67,b)] [(p,i),(q,j),(r,k),(s,l)]
    ⟨?_, ?_, rfl⟩ hgood hnmax hw hdef
  · subst a b
    decide
  · exact ⟨by omega,hp2,hp,hpo,hi,hpq,hq2,hq,hqo,hj,hqr,hr2,hr,hro,hk,hrs,hs2,hs,hso,hl,trivial⟩


