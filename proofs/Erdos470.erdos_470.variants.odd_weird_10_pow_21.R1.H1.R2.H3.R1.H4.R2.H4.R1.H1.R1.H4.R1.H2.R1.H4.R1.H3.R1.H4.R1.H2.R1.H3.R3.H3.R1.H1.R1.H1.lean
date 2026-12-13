import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3,4,true),(5,2,false),(29,1,false)] 31 6 (10^21) ∧     closes [(3,4,true),(5,2,false),(37,1,false)] 39 6 (10^21) ∧     closes [(3,4,true),(5,2,false)] 43 7 (10^21) ∧     closes [(3,4,true),(5,2,false),(41,1,false)] 45 6 (10^21) ∧     closes [(3,4,true),(5,2,false),(41,1,false),(43,1,false)] 55 5 (10^21) ∧     closes [(3,4,true),(5,2,false),(31,1,false)] 39 6 (10^21) ∧     closes [(3,4,true),(5,3,false),(31,1,false),(37,1,false)] 159 5 (10^21)) →   closes [(3,4,true),(5,1,false)] 25 7 (10^21)

-- Use cutoff 43 for v₅ ≥ 2, leaving first prime 29 to 41. For v₅ = 1, lift all multiples of three from 405. Otherwise use
-- the proper divisors of 3⁴·5ᵃ to cover an interval starting at 23.
-- Exclude four exceptional sums by checking the abundancy ratio and
-- the inverse congruence for prefixes of the seven remaining primes.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddNineFourCutoffTwentyFive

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

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {c S L p : ℕ}
    (hsum : ∑ d ∈ A, d = c * S)
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ S + 1)
    (hcov : ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ A, ∑ d ∈ T, d = c * t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = c * (S * sigmaPE p a) ∧
      ∀ t, L ≤ t → t ≤ S * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = c * t := by
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, hsum]
    · simpa [sigmaPE] using hcov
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
    have himg_sum : ∑ d ∈ img, d = c * (p * Sk) := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum, hsum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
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
          have hT2'_sum : ∑ d ∈ T2', d = c * (p * q) := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum, ← mul_add, Nat.sub_add_cancel (by omega : p * q ≤ t)]
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum, ← mul_add, Nat.sub_add_cancel (by omega : p * Sk ≤ t)]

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

private def gaps : List ℕ := [2,7,11,22]

private def base (a : ℕ) : List ℕ :=
  (((List.range 5).flatMap fun i =>
    (List.range (a + 1)).map fun j => 3 ^ i * 5 ^ j).insertionSort (· ≥ ·)).tail

private def checkBase (a : ℕ) : Bool :=
  let L := base a
  let m := 81 * 5 ^ a
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (3*m ≤ 4 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 23 ∧ L.sum - 23 ≤ j.2)) &&
    (List.range 23).all (fun t => decide (t ∈ gaps) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 3000000 in
private lemma base_ok : ((List.range 11).map (· + 2)).all checkBase = true := by
  decide +kernel

private def smallPrimes := 223092870
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (29 ≤ p ∧ p.gcd smallPrimes = 1)

private def exps := (List.range 6).map (· + 1)

private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def impossible (m S d : ℕ) : Bool :=
  let g := Nat.gcd (2*m) S
  decide (d % g ≠ 0) ||
  let w := euclid S 128 S (2*m) 0 (S-1)
  decide (0 < g ∧ (2*m*w+g) % S = 0 ∧ g*10^21 ≤ m*((w*d)%S))

private def below (k p m S : ℕ) : Bool :=
  decide (10^21 ≤ m*p^k ∨ 2*m*(p-1)^k ≥ S*p^k)

private def descend (k cap : ℕ) (next : ℕ → ℕ → ℕ → ℕ → Bool) (lo m S d : ℕ) : Bool :=
  below k lo m S || decide (2*m+d < S) || impossible m S d ||
    ((decide (k = 7 ∧ cap = 43) || below k cap m S) && (candidates cap).all fun p =>
      decide (p ≤ lo) || below k p m S ||
        exps.all fun i => decide (10^21 ≤ m*p^(i+k-1)) || next p (m*p^i) (S*sigmaPE p i) d)

private def terminal (lo m S d : ℕ) : Bool :=
  below 2 lo m S || decide (2*m+d < S) || impossible m S d

private def checkTail := descend 7 43 (descend 6 490 (descend 5 795
    (descend 4 1505 (descend 3 3750 terminal))))

set_option maxHeartbeats 24000000 in
private lemma core_ok : ((List.range 11).map (· + 2)).all (fun a =>
    gaps.all (fun d => checkTail 28 (81*5^a) (121*sigmaPE 5 a) d)) = true := by
  decide +kernel


-- Cover all multiples c*t with L ≤ t ≤ S-L. The bound 3m ≤ w*S
-- determines how large a new prime can be introduced at the next step.
private def Cover (c w L m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, ∃ S, (∑ d ∈ A, d) = c * S ∧ 3*m ≤ w * S ∧
    ∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ A, ∑ d ∈ T, d = c * t

private lemma scaled_base : Cover 3 12 1 405 := by
  have hn : (base 1).Nodup := nodup_of_nodupBool (by decide +kernel)
  have hsum : (∑ d ∈ (base 1).toFinset, d) = 3*107 := by
    rw [List.sum_toFinset _ hn]; decide +kernel
  have hd : (base 1).all (fun d => decide (405 % d = 0 ∧ d < 405)) = true := by decide +kernel
  refine ⟨_, ?_, 107, hsum, by decide, ?_⟩
  · intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  · have hv : (List.range 107).all (fun t => (subsetSumIvs (base 1)).any
        fun j => decide (j.1 ≤ 3*t ∧ 3*t ≤ j.2)) = true := by decide +kernel
    intro t _ ht
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp hv t (List.mem_range.mpr (by omega)))
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    exact validIvs_subsetSumIvs (base 1) hn j hj _ h1 h2

private lemma base_cover {a : ℕ} (ha : 2 ≤ a) (ha' : a < 13) :
    Cover 1 4 23 (81 * 5 ^ a) ∧
    ∀ t < 23, t ∉ gaps → ∃ T ⊆ (81 * 5 ^ a).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn,hd⟩,hs⟩,hi⟩,hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (base a).toFinset, d) = (base a).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (base a).toFinset ⊆ (81 * 5 ^ a).properDivisors := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hv := validIvs_subsetSumIvs (base a) hnodup
  constructor
  · refine ⟨_, hsub, (base a).sum, by simpa only [one_mul] using hsum, hs, ?_⟩
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hi
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    intro t ht ht'
    rw [one_mul]
    exact hv j hj t (h1.trans ht) (ht'.trans h2)
  · intro t ht hgap
    have hx := List.all_eq_true.mp hl t (List.mem_range.mpr ht)
    simp only [hgap, decide_false, Bool.false_or] at hx
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hx
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    obtain ⟨T,hT,hv⟩ := hv j hj t h1 h2
    exact ⟨T,hT.trans hsub,hv⟩

private lemma lift_cover {m p c w L : ℕ} (a : ℕ) (hc : Cover c w L m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : w * (2*L + p*L) ≤ 3*m) (hw : 0 < w := by decide)
    (hL : 0 < L := by decide) : Cover c w L (m * p^a) := by
  obtain ⟨A,hsub,S,hsum,hs,hiv⟩ := hc
  have hd : ∀ d ∈ A, ¬p ∣ d := fun d h hpd =>
    hcop (hpd.trans (Nat.mem_properDivisors.mp (hsub h)).1)
  have hstep := Nat.le_of_mul_le_mul_left (hsize.trans hs) hw
  obtain ⟨B,hB,hS,hV⟩ := cover_mul_prime_pow_sym hsum hL hp.two_le hd
    (by omega) hiv a
  refine ⟨B, ?_, _, hS, ?_, hV⟩
  · intro d h
    obtain ⟨x,hx,j,hj,rfl⟩ := hB d h
    obtain ⟨hx1,hx2⟩ := Nat.mem_properDivisors.mp (hsub hx)
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hx1 (Nat.pow_dvd_pow p hj),
      (Nat.mul_lt_mul_of_pos_right hx2 (pow_pos hp.pos j)).trans_le
        (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos hj))⟩
  · rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul hs (sigmaPE_ge_pow p a)


private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 29 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 23) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11*13*17*19*23)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 29 ≤ p) :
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

private lemma imp_false {m S d x y : ℕ} (hb : m*x < 10^21) (he : 2*m*x+d = S*y)
    (h : impossible m S d = true) : False := by
  simp only [impossible, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg,hmod,hb'⟩ := h.resolve_left (not_not_intro (gcd_eq he))
  rw [← inverse he hmod] at hb'
  have hu := hb'.trans (Nat.mul_le_mul_left m (Nat.mod_le _ _))
  rw [mul_left_comm m] at hu
  exact (Nat.mul_lt_mul_of_pos_left hb hg).not_ge hu

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

-- The first prime is below 65 for v₅ = 1 by abundance, and below
-- 43 otherwise by the cutoff-43 premise.
private def firstBound (a : ℕ) := if 2 ≤ a then 43 else 65

private inductive Tail (limit : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (lo : ℕ) : Tail limit 0 lo 1 1
  | cons {k lo p e x y : ℕ} (hp : p.Prime) (hle : 29 ≤ p) (hlt : lo < p) (he : 1 ≤ e)
      (hcap : k = 6 → p < limit) (hs : Tail limit k p x y) : Tail limit (k+1) lo (p^e*x) (sigmaPE p e*y)

private lemma Tail.bounds {limit k lo x y : ℕ} (h : Tail limit k lo x y) :
    x ≤ y ∧ 29^k ≤ x ∧
      ∀ t, 2 ≤ t → t ≤ lo+1 → t^k ≤ x ∧ y*(t-1)^k ≤ x*t^k := by
  induction h with
  | nil => simp
  | @cons k lo p e x y hp hle hlt he hcap hs ih =>
    obtain ⟨hxy,hsz,hq⟩ := ih
    have he' : p ≤ p^e := Nat.le_self_pow (by omega) _
    refine ⟨Nat.mul_le_mul (sigmaPE_ge_pow _ _) hxy, ?_, ?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul (hle.trans he') hsz
    · intro t ht ht'
      have htp : t ≤ p := by omega
      obtain ⟨h1,h2⟩ := hq t ht (by omega)
      rw [pow_succ', pow_succ']
      refine ⟨Nat.mul_le_mul (htp.trans he') h1, ?_⟩
      convert Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le ht htp e).le h2 using 1 <;> ring

private lemma Tail.lift {limit k lo x y : ℕ} (h : Tail limit k lo x y) {m w c L : ℕ}
    (hu : limit ≤ 65) (hk : k ≤ 7) (hlo : 28 ≤ lo) (hw : 0 < w) (hL : 0 < L)
    (M B : ℕ) (hcse : M = 405 ∧ B = 100 ∨ M = 2025 ∧ B = 66)
    (hcov : Cover c w L m) (hm : M*29^(7-k) ≤ m) (hW : w*L*B*29^(7-k) ≤ 3*m)
    (hcop : ∀ p : ℕ, p.Prime → lo < p → ¬p ∣ m) (hb : m*x < 10^21) :
    Cover c w L (m*x) := by
  induction h generalizing m with
  | nil => simpa only [mul_one] using hcov
  | @cons k lo p e x y hp hle hlt he hcap hs ih =>
    have hp' : p ≤ p^e := Nat.le_self_pow (by omega) _
    have size : p + 2 ≤ B*29^(7-(k+1)) := by
      by_cases hfirst : k = 6
      · have := hcap hfirst
        rw [hfirst,show 29^(7-(6+1)) = 1 by decide]
        omega
      have hnum : 10^21 ≤ M*29^(7-(k+1)) * (B*29^(7-(k+1))-2)^(k+1) := by
        have hk' : k ≤ 5 := by omega
        rcases hcse with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases k <;> decide
      by_contra! hbad
      have hl : (B*29^(7-(k+1))-2)^(k+1) ≤ p^(k+1) := Nat.pow_le_pow_left (by omega) _
      rw [pow_succ' p] at hl
      exact hb.not_ge (hnum.trans (Nat.mul_le_mul hm (hl.trans
        (Nat.mul_le_mul hp' (hs.bounds.2.2 p hp.two_le (by omega)).1))))
    have hstep : w * (2*L+p*L) ≤ 3*m := by
      calc
        _ = w*L*(p+2) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ size).trans (by rwa [← mul_assoc])
    rw [← mul_assoc] at hb ⊢
    refine ih (by omega) (by omega) (lift_cover e hcov hp (hcop p hp hlt) hstep hw hL) ?_ ?_ ?_ hb
    · rw [show 7-k = 7-(k+1)+1 by omega, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul hm (hle.trans hp')
    · rw [show 7-k = 7-(k+1)+1 by omega, pow_succ, ← mul_assoc]
      rw [← mul_assoc]
      exact Nat.mul_le_mul hW (hle.trans hp')
    · intro q hq hpq
      exact not_dvd_extend e hq (hcop q hq (by omega)) hp.pos hpq

private def Sound (k : ℕ) (check : ℕ → ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ {lo m S d x y}, Tail 43 k lo x y → 28 ≤ lo → 2025*29^(7-k) ≤ m →
    0 < d → m*x < 10^21 → 2*m*x+d = S*y → check lo m S d = true → False

private lemma feasible {k t m S d x y : ℕ} (ht : 2 ≤ t) (hx : t^k ≤ x)
    (hy : y*(t-1)^k ≤ x*t^k) (hd : 0 < d) (hb : m*x < 10^21) (he : 2*m*x+d = S*y) :
    below k t m S ≠ true := by
  have ht' := (Nat.mul_le_mul_left m hx).trans_lt hb
  have hs := ratio hd he hy ht
  simp only [below, ne_eq, decide_eq_true_eq]
  omega

private lemma sig_le {m S d x y : ℕ} (hx : x ≤ y) (hy : 0 < x) (he : 2*m*x+d = S*y) :
    S ≤ 2*m+d := by
  apply Nat.le_of_mul_le_mul_right _ hy
  rw [add_mul]
  have h := Nat.mul_le_mul_left S hx
  have := Nat.mul_le_mul_left d hy
  omega

private lemma terminal_sound : Sound 2 terminal := by
  intro lo m S d x y hx hlo hm hd hb he h
  obtain ⟨hxy,hsz,hq⟩ := hx.bounds
  obtain ⟨hx',hy'⟩ := hq lo (by omega) (by omega)
  have hs := sig_le hxy (by omega) he
  simp only [terminal, Bool.or_eq_true, decide_eq_true_eq] at h
  exact (h.resolve_right (imp_false hb he)).elim (feasible (by omega) hx' hy' hd hb he) hs.not_gt

private lemma descend_sound {k cap : ℕ} {next : ℕ → ℕ → ℕ → ℕ → Bool}
    (hk : k ≤ 6) (hc : 2 ≤ cap) (hn : Sound k next) : Sound (k+1) (descend (k+1) cap next) := by
  intro lo m S d x y hx hlo hm hd hb he h
  cases hx with
  | @cons _ _ p e u v hp hle hlt hi hcut hs =>
    have hfull := Tail.cons hp hle (show p-1 < p by omega) hi hcut hs
    obtain ⟨hxy,hsz,hq⟩ := hfull.bounds
    have hub := sig_le hxy (lt_of_lt_of_le (by positivity) hsz) he
    have hf (t : ℕ) (ht : 2 ≤ t) (ht' : t ≤ p) : below (k+1) t m S ≠ true := by
      obtain ⟨ha,hb'⟩ := hq t ht (by omega)
      exact feasible ht ha hb' hd hb he
    simp only [descend, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hcap,ha⟩ := h.resolve_left
      (fun hh => (hh.resolve_right (imp_false hb he)).elim (hf lo (by omega) hlt.le) hub.not_gt)
    have hpc : p < cap := by
      rcases hcap with h|h
      · have := hcut (by omega)
        omega
      · exact lt_of_not_ge (fun h' => hf cap hc h' h)
    have hsmall : e < 7 := by
      by_contra! hbad
      have hnum : 10^21 ≤ 2025*29^(7-(k+1)) * (29^7 * 29^k) := by
        interval_cases k <;> decide
      exact hb.not_ge (hnum.trans (Nat.mul_le_mul hm (Nat.mul_le_mul
        ((Nat.pow_le_pow_left hle 7).trans (Nat.pow_le_pow_right hp.pos hbad)) hs.bounds.2.1)))
    have hgi := List.all_eq_true.mp ha p (candidate_mem hpc hp hle)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hgi
    have hgi' := hgi.resolve_left (fun h' => hf p hp.two_le le_rfl (h'.resolve_left hlt.not_ge))
    have hm' : 2025*29^(7-k) ≤ m*p^e := by
      rw [show 7-k = 7-(k+1)+1 by omega, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul hm (hle.trans (Nat.le_self_pow (by omega) _))
    have hnext := List.all_eq_true.mp hgi' e
      (show e ∈ exps from List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩)
    have ht1 : m*p^(e+(k+1)-1) < 10^21 := by
      rw [show e+(k+1)-1 = e+k by omega, pow_add]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (hs.bounds.2.2 p hp.two_le (by omega)).1)).trans_lt hb
    rw [Bool.or_eq_true, decide_eq_true_eq] at hnext
    refine hn hs (by omega) hm' hd (by rwa [mul_assoc]) ?_ (hnext.resolve_left ht1.not_ge)
    simpa only [mul_assoc] using he

private lemma no_gap {a d x y : ℕ} (ha : 2 ≤ a) (ha' : a < 13) (hd : 0 < d)
    (ht : Tail 43 7 28 x y) (hb : 81*5^a*x < 10^21)
    (he : 2*(81*5^a)*x+d = 121*sigmaPE 5 a*y) : d ∉ gaps := by
  have h : Sound 7 checkTail := descend_sound (by decide) (by decide)
    (descend_sound (by decide) (by decide) (descend_sound (by decide) (by decide)
      (descend_sound (by decide) (by decide)
        (descend_sound (by decide) (by decide) terminal_sound))))
  have hm : 2025 * 29^(7-7) ≤ 81*5^a := Nat.mul_le_mul_left 81
    (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
  exact fun hmem => h ht (by decide) hm hd hb he (List.all_eq_true.mp
    (List.all_eq_true.mp core_ok a (List.mem_map.mpr
      ⟨a-2,List.mem_range.mpr (by omega),by omega⟩)) d hmem)

private lemma deficiency_bound {m : ℕ} (h0 : 0 < m) (hd : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [← Nat.insert_self_properDivisors h0.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  have h : ∑ d ∈ m.properDivisors, d < m := hd
  omega


-- Remove the largest prime power. The remaining proper divisor is
-- deficient, giving a uniform upper bound on the excess.
private lemma upper {n P s l : ℕ} (hn : n = P*s^l) (hP : 0 < P) (hs : s.Prime)
    (hs0 : 11 ≤ s) (hl : 0 < l) (hc : ¬s ∣ P) (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    5*(∑ d ∈ n.divisors, d) ≤ 12*n := by
  have hd : P ∈ n.properDivisors := by
    rw [hn]
    have hs1 : 1 < s^l := lt_of_lt_of_le hs.one_lt (Nat.le_self_pow hl.ne' s)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hs1 hP⟩
  have h := Nat.mul_le_mul (deficiency_bound hP (hdef _ hd)).le
    (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 6) (show 6 ≤ s by omega) l).le
  rw [hn, sum_divisors_mul_coprime ((hs.coprime_iff_not_dvd.mpr hc).symm.pow_right l),
    sum_divisors_prime_pow_eq_sigmaPE hs]
  convert h using 1 <;> norm_num <;> ring

private lemma first_lt {n w b x y limit : ℕ} (hn : n = 81*5^1*(w^b*x))
    (hs : ∑ z ∈ n.divisors, z = 121*sigmaPE 5 1*(sigmaPE w b*y))
    (hw : n.Weird) (ht : Tail limit 6 w x y) : w < 65 := by
  by_contra! h65
  have hx : 0 < x := lt_of_lt_of_le (by decide) ht.bounds.2.1
  have hp : 0 < w := by omega
  have hnpos : 0 < n := by rw [hn]; positivity
  have hab : 2*n < ∑ z ∈ n.divisors, z := by
    have h : n < ∑ z ∈ n.properDivisors, z := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have h := Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 65) h65 b).le
    (ht.bounds.2.2 65 (by decide) (by omega)).2
  have h' : sigmaPE w b*y*64^7 ≤ w^b*x*65^7 := by
    norm_num at h ⊢
    convert h using 1 <;> ring
  rw [hs,hn,show sigmaPE 5 1 = 6 by decide] at hab
  omega


private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

private lemma exclude_tail {n a x y : ℕ} (ha : 1 ≤ a) (ht : Tail (firstBound a) 7 28 x y)
    (hn : n = 81*5^a*x) (hsig : ∑ d ∈ n.divisors, d = 121*sigmaPE 5 a*y)
    (hnmax : n < 10^21) (hw : n.Weird) (hub : 5*(∑ d ∈ n.divisors, d) ≤ 12*n) : False := by
  have hxmin := ht.bounds.2.1
  have hmin : 405*29^7 ≤ n := by
    rw [hn]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)) hxmin
  have hnpos : 0 < n := by omega
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  have hbound := hnmax
  rw [hn] at hbound
  have hcop (p : ℕ) (hp : p.Prime) (hlo : 28 < p) : ¬p ∣ 81*5^a := by
    apply not_dvd_extend a hp _ (by decide) (by omega)
    change ¬p ∣ 3^4
    exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))
  apply hw.2
  suffices ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d by
    obtain ⟨T,hT,hS⟩ := this
    exact pseudoperfect_of_complement hnpos hAb hT hS
  by_cases ha2 : 2 ≤ a
  · rw [show firstBound a = 43 by simp [firstBound,ha2]] at ht
    have ha' : a < 13 := by
      by_contra! hc
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 81
        (Nat.pow_le_pow_right (by decide : 0 < 5) hc)) hxmin
      exact hbound.not_ge (le_trans (by decide) h)
    obtain ⟨hc,hsmall⟩ := base_cover ha2 ha'
    by_cases hlow : d < 23
    · have hdm : 81 * 5^a ∣ n := by rw [hn]; exact dvd_mul_right _ _
      have he := hd
      rw [hsig,hn,← mul_assoc] at he
      obtain ⟨T,hT,hS⟩ := hsmall d hlow (no_gap ha2 ha' (by omega) ht hbound he)
      exact ⟨T,hT.trans (proper_mono hdm hnpos),hS⟩
    have hm : 2025 ≤ 81*5^a := Nat.mul_le_mul_left 81
      (Nat.pow_le_pow_right (by decide : 0 < 5) ha2)
    have hcov := ht.lift (by decide) (by decide) (by decide) (by decide) (by decide) 2025 66 (by decide) hc
      (le_trans (by decide) hm) (by norm_num; omega) hcop hbound
    rw [← hn] at hcov
    obtain ⟨A,hA,S,_,hm',hinterval⟩ := hcov
    obtain ⟨T,hT,hS⟩ := hinterval d (by omega) (by omega)
    exact ⟨T,hT.trans hA,by simpa only [one_mul] using hS⟩
  · have ha1 : a = 1 := by omega
    subst a
    have hcov := ht.lift (by decide) (by decide) (by decide) (by decide) (by decide) 405 100 (by decide) scaled_base
      (by decide) (by decide) hcop hbound
    change n = 405*x at hn
    rw [← hn] at hcov
    obtain ⟨A,hA,S,_,hm',hinterval⟩ := hcov
    have hd3 : 3 ∣ d := by
      have he := hd
      rw [hsig,hn,show sigmaPE 5 1 = 6 by decide] at he
      omega
    obtain ⟨u,hu⟩ := hd3
    rw [hu] at hd ⊢
    obtain ⟨T,hT,hS⟩ := hinterval u (by omega) (by omega)
    exact ⟨T,hT.trans hA,hS⟩

end OddNineFourCutoffTwentyFive

open OddNineFourCutoffTwentyFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1.H1 := by
  intro ⟨_,_,h43,_⟩ xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs2 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, ha, _⟩
  have he3 : e3 = 4 := (he3_eq rfl).symm
  subst e3
  change 1 ≤ a at ha
  rcases ys with _ | ⟨⟨u,e⟩,rest⟩
  · simp at hlen
  rcases hys with ⟨hu0,hu2,hu,huo,he,hrest⟩
  have hu29 : 29 ≤ u := by
    by_contra! hc
    change 25 ≤ u at hu0
    change Nat.Prime u at hu
    interval_cases u <;> revert hu <;> decide
  rcases rest with _ | ⟨⟨z,b⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨⟨t,h⟩, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr] at hrest
  rcases hrest with ⟨huz,_,hz,hzo,hb,hzp,_,hp,hpo,hi,hpq,_,hq,hqo,hj,hqr,_,hr,hro,hk,hrs,_,hs,hso,hl,hst,_,ht,hto,hh,_⟩
  have htail6 := Tail.cons (limit := firstBound a) (k := 5) hz (by omega) (show u < z by omega) hb (by omega)
    (Tail.cons (k := 4) hp (by omega) (by omega) hi (by omega)
    (Tail.cons (k := 3) hq (by omega) (by omega) hj (by omega)
    (Tail.cons (k := 2) hr (by omega) (by omega) hk (by omega)
    (Tail.cons (k := 1) hs (by omega) (by omega) hl (by omega)
    (Tail.cons (k := 0) ht (by omega) (by omega) hh (by omega) (.nil t))))))
  have hn : n = 81*5^a*u^e*z^b*p^i*q^j*r^k*s^l*t^h := by
    dsimp only [n]
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil]
    ring
  have hsum := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
  change (∑ d ∈ n.divisors, d) = _ at hsum
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,show sigmaPE 3 4 = 121 by decide] at hsum
  have hu' : u < firstBound a := by
    unfold firstBound
    split
    next ha2 =>
      by_contra! hu43
      refine h43 [(3,4),(5,a)] [(u,e),(z,b),(p,i),(q,j),(r,k),(s,l),(t,h)] ?_ hgood hnmax hw hdef
      exact ⟨.cons ⟨by dsimp; decide,rfl,by decide,by simp⟩
        (.cons ⟨by dsimp; decide,rfl,ha2,by simp⟩ .nil),
        ⟨hu43,hu2,hu,huo,he,huz,by dsimp; omega,hz,hzo,hb,
        hzp,by dsimp; omega,hp,hpo,hi,hpq,by dsimp; omega,hq,hqo,hj,
        hqr,by dsimp; omega,hr,hro,hk,hrs,by dsimp; omega,hs,hso,hl,
        hst,by dsimp; omega,ht,hto,hh,trivial⟩,rfl⟩
    next ha2 =>
      have ha' : a = 1 := by omega
      subst a
      refine first_lt (n := n) (b := e) ?_ ?_ hw htail6
      · simpa only [mul_one,mul_assoc] using hn
      · simpa only [mul_one,mul_assoc] using hsum
  have htail := Tail.cons hu hu29 (show 28 < u by omega) he (fun _ => hu') htail6
  refine exclude_tail (a := a) ha htail ?_ ?_ hnmax hw ?_
  · simpa only [mul_one,mul_assoc] using hn
  · simpa only [mul_one,mul_assoc] using hsum
  · have hu0 := hu.pos
    have hz0 := hz.pos
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hr0 := hr.pos
    have hs0 := hs.pos
    refine upper hn (by positivity) ht (by omega) hh ?_ hdef
    apply not_dvd_extend l ht _ hs0 (by omega)
    apply not_dvd_extend k ht _ hr0 (by omega)
    apply not_dvd_extend j ht _ hq0 (by omega)
    apply not_dvd_extend i ht _ hp0 (by omega)
    apply not_dvd_extend b ht _ hz0 (by omega)
    apply not_dvd_extend e ht _ hu0 (by omega)
    apply not_dvd_extend a ht _ (by decide) (by omega)
    change ¬t ∣ 3^4
    exact fun h => (show 3 < t by omega).not_ge (Nat.le_of_dvd (by decide) (ht.dvd_of_dvd_pow h))

