import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1
-- Credit: @para1lel
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 5, true), (5, 2, false), (43, 1, false)] 45 5 (10 ^ 21)

-- Subset sums of proper divisors of 3^8 * 5^a
-- cover the interval from 23 to the reflected endpoint. Lift this interval
-- through each later prime power. A modular sieve rules out the four gaps.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddTailFortyThree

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

private def gaps : List ℕ := [2,7,11,22]

private def base (a : ℕ) : List ℕ :=
  (((List.range 6).flatMap fun i =>
    (List.range (a + 1)).map fun j => 3 ^ i * 5 ^ j).insertionSort (· ≥ ·)).tail

private def checkBase (a : ℕ) : Bool :=
  let L := base a
  let m := 243 * 5 ^ a
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (m ≤ 2 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 23 ∧ L.sum - 23 ≤ j.2)) &&
    (List.range 23).all (fun t => decide (t ∈ gaps) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 3000000 in
private lemma base_ok : ((List.range 12).map (· + 2)).all checkBase = true := by
  decide +kernel

-- If the excess d is a gap, write 2*m*x+d=S*y, where
-- m = 3^5*5^a*43^e*z^b*p^i and x = q^j*r^k*s^l.
-- Filter by size and gcd before enumerating possible residues of x.
private def survives (m S lo d : ℕ) : Bool :=
  decide (m*lo < 10^21 ∧ d % Nat.gcd (2*m) S = 0)

private def candidates : List ℕ :=
  (List.range 2820).filter fun p => decide (39 ≤ p ∧ p.gcd 7420738134810 = 1)

-- A bounded Euclidean algorithm produces a proposed inverse of -m
-- modulo t. The certificate checks the inverse before using it.
private def euclid (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, b, u, v =>
    if b = 0 then u else euclid t fuel b (a % b) v ((u + t - (a/b*v) % t) % t)

private def admissible (x y r : ℕ) : Bool :=
  x % r == 0 && (x % (r*r) == 0 || y % (r+1) == 0)

private def checkResidues (m S w d : ℕ) (valid : ℕ → ℕ → Bool) : Bool :=
  let x₀ := (w * d) % S
  let K := (10^21 / m) / S
  decide (0 < S ∧ (m*w+1) % S = 0) &&
    (List.range (K+1)).all fun k =>
      let x := x₀ + S*k
      !(valid x ((m*x+d)/S))

-- If u bounds the three remaining primes from below, y/x ≤ (u/(u−1))³.
-- Test each possible least prime up to 247. On surviving residues, every
-- small prime divisor must also satisfy the prime-power condition.
private def smallPrimes : List ℕ :=
  (List.range 248).filter fun t => decide (39 ≤ t ∧ t.gcd 7420738134810 = 1)

private def tailPossible (q m x y : ℕ) : Bool :=
  decide (m*x < 10^21 ∧ q^3 ≤ x ∧ x ≤ y ∧ y*(q-1)^3 ≤ x*q^3 ∧ x.gcd 7420738134810 = 1) &&
    (decide (y*247^3 ≤ x*248^3) || smallPrimes.any (fun r => admissible x y r &&
      decide (q < r ∧ r^3 ≤ x ∧ y*(r-1)^3 ≤ x*r^3))) &&
    smallPrimes.all (fun r => !(x % r == 0) || admissible x y r)

private def exps := (List.range 6).map (· + 1)

private def checkLast (m S q d : ℕ) : Bool :=
  !survives m S (q^3) d ||
    (decide (S = 2 * (S/2)) &&
      checkResidues m (S/2) (euclid (S/2) 128 (S/2) m 0 (S/2 - 1)) (d/2) (tailPossible q m))

private def firstPrimes : List ℕ :=
  (List.range 119).filter fun z => decide (45 ≤ z ∧ z.gcd 7420738134810 = 1)

private def checkGap (e a d z b : ℕ) : Bool :=
  let m := 243 * 5^a * 43^e * z^b
  let S := 364 * sigmaPE 5 a * sigmaPE 43 e * sigmaPE z b
  !survives m S (z^4) d ||
    (decide (10^21 ≤ m*2820^4) && candidates.all fun p => decide (p ≤ z ∨ 10^21 ≤ m*p^4) ||
      exps.all fun i => checkLast (m*p^i) (S*sigmaPE p i) p d)

set_option maxHeartbeats 12000000 in
private lemma gaps_ok : exps.all (fun e => ((List.range 12).map (· + 2)).all (fun a =>
    gaps.all fun d => firstPrimes.all fun z => exps.all (checkGap e a d z))) = true := by
  decide +kernel


private def Cover (m : ℕ) : Prop :=
  ∃ A ⊆ m.properDivisors, m ≤ 2 * (∑ d ∈ A, d) ∧
    ∀ t, 23 ≤ t → t ≤ (∑ d ∈ A, d) - 23 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private lemma base_cover {a : ℕ} (ha : 2 ≤ a) (ha' : a < 14) :
    Cover (243 * 5 ^ a) ∧
    ∀ t < 23, t ∉ gaps → ∃ T ⊆ (243 * 5 ^ a).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn,hd⟩,hs⟩,hi⟩,hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (base a).toFinset, d) = (base a).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (base a).toFinset ⊆ (243 * 5 ^ a).properDivisors := by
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

private lemma is_admissible {x y p e : ℕ} (he : 0 < e)
    (hx : p^e ∣ x) (hy : sigmaPE p e ∣ y) : admissible x y p = true := by
  have h1 := Nat.dvd_trans (dvd_pow_self p he.ne') hx
  simp only [admissible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨Nat.mod_eq_zero_of_dvd h1, ?_⟩
  rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | h
  · right
    apply Nat.mod_eq_zero_of_dvd
    simpa [sigmaPE, add_comm] using hy
  · left
    rw [← pow_two]
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p h).trans hx)

private lemma residue_obstruction {x y m S d w : ℕ} {valid : ℕ → ℕ → Bool} (hm : 0 < m) (hb : m*x < 10^21)
    (heq : m*x + d = S*y) (hpair : valid x y = true)
    (ok : checkResidues m S w d valid = true) : False := by
  simp only [checkResidues, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hS,hmod⟩,hall⟩ := ok
  have hr : x % S = (w*d) % S := by
    have he : (m*w+1)*x + w*d = S*(w*y) + x := by
      linear_combination w * heq
    have he' := congrArg (· % S) he
    rw [Nat.add_mod, Nat.mul_mod, hmod, zero_mul, Nat.zero_mod, zero_add,
      Nat.mod_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at he'
    exact he'.symm
  let k := x / S
  have hk : k ≤ 10^21 / m / S := Nat.div_le_div_right
    ((Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hb.le))
  have hj := List.all_eq_true.mp hall k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hx : (w*d) % S + S*k = x := by rw [← hr]; exact Nat.mod_add_div x S
  have hy : (m*x+d)/S = y := by rw [heq, Nat.mul_div_cancel_left _ hS]
  simp only [hx, hy, hpair, Bool.not_true, Bool.false_eq_true] at hj
private lemma necessary {m S d x y lo : ℕ} (hx : lo ≤ x)
    (hsize : m*x < 10^21) (he : 2*m*x + d = S*y) : survives m S lo d = true := by
  apply decide_eq_true
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_left m hx) hsize, ?_⟩
  have hmod := congrArg (· % Nat.gcd (2*m) S) he
  rw [Nat.mul_mod _ y, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _), zero_mul,
    Nat.zero_mod, Nat.add_mod, Nat.mul_mod _ x, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod] at hmod
  exact hmod

private lemma cop_small {p : ℕ} (hp : p.Prime) (hl : 39 ≤ p) : p.gcd 7420738134810 = 1 := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 37) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  have htest : p.gcd 7420738134810 = 1 := by
    change p.Coprime (2*3*5*7*11*13*17*19*23*29*31*37)
    repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)
  exact htest


private def TailTest (r x y : ℕ) : Prop :=
  39 ≤ r ∧ r.Prime ∧ x.gcd 7420738134810 = 1 ∧
    (∀ u, 2 ≤ u → u ≤ r → y*(u-1)^3 ≤ x*u^3) ∧
    ∀ t : ℕ, t.Prime → t ∣ x → admissible x y t = true

private lemma valid_tail {q r s j k l : ℕ} (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hq0 : 39 ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    TailTest q (q^j*r^k*s^l) (sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
  refine ⟨hq0,hq,?_,?_,?_⟩
  · have hc1 : q.Coprime 7420738134810 := cop_small hq hq0
    have hc2 : r.Coprime 7420738134810 := cop_small hr (by omega)
    have hc3 : s.Coprime 7420738134810 := cop_small hs (by omega)
    exact ((hc1.pow_left j).mul_left (hc2.pow_left k)).mul_left (hc3.pow_left l)
  · intro u hu huq
    have hg := Nat.mul_le_mul (Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le hu huq j).le
      (sigmaPE_mul_sub_lt_of_le hu (huq.trans hqr) k).le)
      (sigmaPE_mul_sub_lt_of_le hu ((huq.trans hqr).trans hrs) l).le
    convert hg using 1 <;> ring
  · intro t ht hd
    rcases ht.dvd_mul.mp hd with hqr'|hs'
    · rcases ht.dvd_mul.mp hqr' with hq'|hr'
      · have heq := (Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow hq')
        subst t
        exact is_admissible hj (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      · have heq := (Nat.prime_dvd_prime_iff_eq ht hr).mp (ht.dvd_of_dvd_pow hr')
        subst t
        exact is_admissible hk (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · have heq := (Nat.prime_dvd_prime_iff_eq ht hs).mp (ht.dvd_of_dvd_pow hs')
      subst t
      exact is_admissible hl (dvd_mul_left _ _) (dvd_mul_left _ _)

private lemma small_primes : smallPrimes.all (fun t => decide t.Prime) = true := by
  decide +kernel

private lemma no_last {m S q r d x y : ℕ} (hm : 0 < m)
    (hqr : q < r) (hr : r^3 ≤ x) (hsize : m*x < 10^21)
    (he : 2*m*x + d = S*y) (hadm : admissible x y r = true)
    (hq0 : 2 ≤ q) (htest : TailTest r x y) (hxy : x ≤ y) (hck : checkLast m S q d = true) : False := by
  have hx := (Nat.pow_le_pow_left hqr.le 3).trans hr
  have hsur := necessary hx hsize he
  simp only [checkLast, hsur, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hck
  obtain ⟨heven,hcheck⟩ := hck
  have hpossible : tailPossible q m x y = true := by
    simp only [tailPossible, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨hr0,hrp,hcop,hu,hall⟩ := htest
    refine ⟨⟨⟨hsize,hx,hxy,hu q hq0 hqr.le,hcop⟩,?_⟩,?_⟩
    · simp only [Bool.or_eq_true]
      by_cases hr1 : r < 248
      · have hmem : r ∈ smallPrimes := List.mem_filter.mpr
          ⟨List.mem_range.mpr hr1, decide_eq_true ⟨hr0,cop_small hrp hr0⟩⟩
        have hbound := hu r (by omega) le_rfl
        exact .inr (List.any_eq_true.mpr
          ⟨r,hmem,by simp [hadm,hqr,hr,hbound]⟩)
      · exact .inl (decide_eq_true (hu 248 (by decide) (by omega)))
    · refine List.all_eq_true.mpr ?_
      intro t ht
      have hpr := of_decide_eq_true (List.all_eq_true.mp small_primes t ht)
      by_cases hd : x % t = 0
      · simp [hall t hpr (Nat.dvd_of_mod_eq_zero hd)]
      · simp [hd]
  have hhalf : m*x + d/2 = S/2*y := by
    rw [heven, mul_assoc 2, mul_assoc 2] at he
    omega
  exact residue_obstruction hm hsize hhalf hpossible hcheck

private lemma no_gap {z a e b p q i d x y : ℕ}
    (hz : z.Prime) (hz0 : 45 ≤ z) (hz1 : z < 119) (hzp : z < p)
    (ha : 2 ≤ a) (ha' : a < 14) (hb : 1 ≤ b) (hb' : b < 7)
    (hp : p.Prime) (hp0 : 39 ≤ p) (hpq : p < q) (he43 : 1 ≤ e) (he43' : e < 7)
    (hi : 1 ≤ i) (hi' : i < 7) (hq : q^3 ≤ x) (hadm : admissible x y q = true)
    (htest : TailTest q x y) (hxy : x ≤ y)
    (hsize : 243 * 5^a * 43^e * z^b * (p^i*x) < 10^21)
    (he : 2 * (243 * 5^a * 43^e * z^b * (p^i*x)) + d =
      364 * sigmaPE 5 a * sigmaPE 43 e * sigmaPE z b * (sigmaPE p i * y))
    (hd : d ∈ gaps) : False := by
  have hxp : p^4 ≤ p^i*x := by
    rw [show p^4 = p^1*p^3 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hi) ((Nat.pow_le_pow_left hpq.le 3).trans hq)
  have hlow := (Nat.pow_le_pow_left hzp.le 4).trans hxp
  have hc := List.all_eq_true.mp (List.all_eq_true.mp gaps_ok e
    (List.mem_map.mpr ⟨e-1, List.mem_range.mpr (by omega), by omega⟩)) a
    (List.mem_map.mpr ⟨a-2, List.mem_range.mpr (by omega), by omega⟩)
  have hc' := List.all_eq_true.mp hc d hd
  have hzmem : z ∈ firstPrimes := List.mem_filter.mpr
    ⟨List.mem_range.mpr hz1, decide_eq_true ⟨hz0, cop_small hz (by omega)⟩⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc' z hzmem) b
    (List.mem_map.mpr ⟨b-1, List.mem_range.mpr (by omega), by omega⟩)
  rw [← mul_assoc 2] at he
  have hs := necessary hlow hsize he
  simp only [checkGap, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hmax,h⟩ := h
  have hl := lt_of_le_of_lt (Nat.mul_le_mul_left _ hxp) hsize
  have hp1 : p < 2820 := by
    by_contra! hc
    exact hl.not_ge (hmax.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 4)))
  have hcand : p ∈ candidates := List.mem_filter.mpr
    ⟨List.mem_range.mpr hp1, decide_eq_true ⟨hp0, cop_small hp hp0⟩⟩
  have h' := List.all_eq_true.mp h p hcand
  simp only [hzp.not_ge,hl.not_ge,false_or, decide_false, Bool.false_or] at h'
  have hp' := List.all_eq_true.mp h' i
    (List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), by omega⟩)
  rw [← mul_assoc _ (p^i)] at hsize
  rw [← mul_assoc _ (p^i),mul_assoc 2 _ (p^i),← mul_assoc _ (sigmaPE p i)] at he
  exact no_last (by have := hp.pos; positivity) hpq hq hsize he hadm (by omega) htest hxy hp'

private lemma ratio_bound (z p q r s i j k l a e b : ℕ) {u v C D : ℕ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hz : u ≤ z) (hp : v ≤ p)
    (hq : v ≤ q) (hr : v ≤ r) (hs : v ≤ s)
    (hcoeff : C*364*(5*43*u*v^4) ≤ D*243*(4*42*(u-1)*(v-1)^4)) :
    C * (364 * sigmaPE 5 a * sigmaPE 43 e * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l)) ≤
    D * (243 * 5^a * 43^e * z^b * (p^i*q^j*r^k*s^l)) := by
  let x := 5^a*43^e*z^b*(p^i*q^j*r^k*s^l)
  let y := sigmaPE 5 a*sigmaPE 43 e*sigmaPE z b*(sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l)
  have h0 := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 5) (le_refl 5) a).le
      (sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 43) (le_refl 43) e).le)
      (sigmaPE_mul_sub_lt_of_le hu hz b).le)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (sigmaPE_mul_sub_lt_of_le hv hp i).le (sigmaPE_mul_sub_lt_of_le hv hq j).le)
      (sigmaPE_mul_sub_lt_of_le hv hr k).le) (sigmaPE_mul_sub_lt_of_le hv hs l).le)
  have h1 : 4*42*(u-1)*(v-1)^4*y ≤ 5*43*u*v^4*x := by
    dsimp only [x,y]
    convert h0 using 1 <;> ring
  have h2 := Nat.mul_le_mul_left (C*364) h1
  rw [← mul_assoc _ (5*43*u*v^4)] at h2
  have h4 := h2.trans (Nat.mul_le_mul_right x hcoeff)
  have h3 : 0 < 4*42*(u-1)*(v-1)^4 := by
    have hu' : 0 < u-1 := by omega
    have hv' : 0 < v-1 := by omega
    positivity
  refine Nat.le_of_mul_le_mul_left ?_ h3
  dsimp only [x,y] at h4
  convert h4 using 1 <;> first | rfl | ring

private lemma end_bounds {z a e b p q r s i j k l : ℕ}
    (ha : 2 ≤ a) (he43 : 1 ≤ e) (hb : 1 ≤ b) (hz0 : 45 ≤ z)
    (hp : z+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : 243 * 5^a * 43^e * z^b * (p^i*q^j*r^k*s^l) < 10^21) :
    a < 14 ∧ e < 7 ∧ b < 7 ∧ i < 7 ∧ p ≤ 3680 ∧ q ≤ 18000 ∧ r ≤ 400000 ∧ s ≤ 4300000000 := by
  have h1 : p ≤ p^i := Nat.le_self_pow (by omega) _
  have h2 : q ≤ q^j := Nat.le_self_pow (by omega) _
  have h3 : r ≤ r^k := Nat.le_self_pow (by omega) _
  have h4 : s ≤ s^l := Nat.le_self_pow (by omega) _
  have hx := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left _ hx) hn
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    suffices 243 * 5^14 * 43^1 * 37^1 * (39*39*39*39) ≤
        243 * 5^a * 43^e * z^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5^2 * 43^7 * 37^1 * (39*39*39*39) ≤
        243 * 5^a * 43^e * z^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5^2 * 43^1 * 37^7 * (39*39*39*39) ≤
        243 * 5^a * 43^e * z^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5^2 * 43^1 * 37^1 * (39^7*39^1*39^1*39^1) ≤
        243 * 5^a * 43^e * z^b * (p^i*q^j*r^k*s^l) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5^2 * 43^1 * 37^1 * (3680*3680*3680*3680) ≤
        243 * 5^a * 43^e * z^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5^2 * 43^1 * 37^1 * (39*18000*18000*18000) ≤
        243 * 5^a * 43^e * z^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5^2 * 43^1 * 37^1 * (39*39*400000*400000) ≤
        243 * 5^a * 43^e * z^b * (p*q*r*s) by omega
    gcongr <;> omega
  · by_contra! h
    suffices 243 * 5^2 * 43^1 * 37^1 * (39*39*39*4300000000) ≤
        243 * 5^a * 43^e * z^b * (p*q*r*s) by omega
    gcongr <;> omega

private lemma not_dvd_extend {p m q : ℕ} (e : ℕ) (hp : p.Prime)
    (h : ¬p ∣ m) (hq : 0 < q) (hlt : q < p) : ¬p ∣ m*q^e := by
  intro hd
  exact (hp.dvd_mul.mp hd).elim h fun h' =>
    hlt.not_ge (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow h'))

private lemma cover_end {z a e b p q r s : ℕ} (i j k l : ℕ)
    (ha : 2 ≤ a) (he43 : 1 ≤ e) (hb : 1 ≤ b) (hz : z.Prime) (hz0 : 45 ≤ z) (hz1 : z < 119) (hzp : z+2 ≤ p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hpmax : p ≤ 3680) (hqmax : q ≤ 18000) (hrmax : r ≤ 400000) (hsmax : s ≤ 4300000000)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hc : Cover (243 * 5^a)) :
    Cover (243 * 5^a * 43^e * z^b * (p^i*q^j*r^k*s^l)) := by
  have hcop {u : ℕ} (hu : u.Prime) (hu0 : 43 ≤ u) : ¬u ∣ 243 * 5^a := by
    apply not_dvd_extend a hu _ (by decide) (by omega)
    change ¬u ∣ 3^5
    exact fun hd => show False from (show 3 < u by omega).not_ge
      (Nat.le_of_dvd (by decide) (hu.dvd_of_dvd_pow hd))
  have hm : 6075 ≤ 243 * 5^a := Nat.mul_le_mul_left 243 (Nat.pow_le_pow_right (by decide : 0 < 5) ha)
  have c0 := lift_cover e hc (by decide : Nat.Prime 43)
    (hcop (by decide) le_rfl) (by omega)
  have hm0 : 261225 ≤ 243 * 5^a * 43^e := Nat.mul_le_mul hm (Nat.pow_le_pow_right (by decide : 0 < 43) he43)
  have cop1 {u : ℕ} (hu : u.Prime) (hu0 : 43 < u) : ¬u ∣ 243 * 5^a * 43^e :=
    not_dvd_extend e hu (hcop hu (by omega)) (by omega) hu0
  have c1 := lift_cover b c0 hz (cop1 hz (by omega)) (by omega)
  have hm1 : 11755125 ≤ 243 * 5^a * 43^e * z^b :=
    Nat.mul_le_mul hm0 (hz0.trans (Nat.le_self_pow (by omega : b ≠ 0) z))
  have cop2 {u : ℕ} (hu : u.Prime) (hu0 : z < u) : ¬u ∣ 243 * 5^a * 43^e * z^b :=
    not_dvd_extend b hu (cop1 hu (by omega)) (by omega) hu0
  have c2 := lift_cover i c1 hp (cop2 hp (by omega)) (by omega)
  have hm2 : 458449875 ≤ 243 * 5^a * 43^e * z^b * p^i :=
    Nat.mul_le_mul hm1 ((by omega : 39 ≤ p).trans (Nat.le_self_pow (by omega) _))
  have cop3 {u : ℕ} (hu : u.Prime) (hu0 : p < u) : ¬u ∣ 243 * 5^a * 43^e * z^b * p^i :=
    not_dvd_extend i hu (cop2 hu (by omega)) (by omega) hu0
  have c3 := lift_cover j c2 hq (cop3 hq (by omega)) (by omega)
  have hm3 : 17879545125 ≤ 243 * 5^a * 43^e * z^b * p^i * q^j :=
    Nat.mul_le_mul hm2 ((by omega : 39 ≤ q).trans (Nat.le_self_pow (by omega) _))
  have cop4 {u : ℕ} (hu : u.Prime) (hu0 : q < u) : ¬u ∣ 243 * 5^a * 43^e * z^b * p^i * q^j :=
    not_dvd_extend j hu (cop3 hu (by omega)) (by omega) hu0
  have c4 := lift_cover k c3 hr (cop4 hr (by omega)) (by omega)
  have hm4 : 697302259875 ≤ 243 * 5^a * 43^e * z^b * p^i * q^j * r^k :=
    Nat.mul_le_mul hm3 ((by omega : 39 ≤ r).trans (Nat.le_self_pow (by omega) _))
  have cop5 {u : ℕ} (hu : u.Prime) (hu0 : r < u) : ¬u ∣ 243 * 5^a * 43^e * z^b * p^i * q^j * r^k :=
    not_dvd_extend k hu (cop4 hu (by omega)) (by omega) hu0
  have c5 := lift_cover l c4 hs (cop5 hs (by omega)) (by omega)
  simpa only [mul_assoc] using c5


private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

set_option maxHeartbeats 1000000 in
private lemma excludes_tail {n z a e b p q r s i j k l : ℕ}
    (ha : 2 ≤ a) (he43 : 1 ≤ e) (hb : 1 ≤ b) (hz : z.Prime) (hz0 : 45 ≤ z) (hzp : z+2 ≤ p)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : n = 243 * 5^a * 43^e * z^b * (p^i*q^j*r^k*s^l))
    (hsig : ∑ d ∈ n.divisors, d = 364 * sigmaPE 5 a * sigmaPE 43 e * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l))
    (hnmax : n < 10^21) (hw : n.Weird) : False := by
  have hnmin : 6075 ≤ n := by
    rw [hn]
    change 243 * 5^2 * 43^0 * z^0 * (1*1*1*1) ≤ _
    gcongr <;> first | omega | exact Nat.one_le_pow _ _ (by omega)
  have hnpos : 0 < n := by omega
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  have hab := hAb
  rw [hsig, hn] at hab
  have hz1 : z < 119 := by
    by_contra! h
    exact (ratio_bound (C := 1) (D := 2) (v := 119) z p q r s i j k l a e b (by decide)
      (by decide) h (by omega) (by omega) (by omega) (by omega) (by decide)).not_gt
      (by rw [one_mul]; exact hab)
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  apply hw.2
  suffices ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d by
    obtain ⟨T,hT,hS⟩ := this
    exact pseudoperfect_of_complement hnpos hAb hT hS
  have hbound := hnmax
  rw [hn] at hbound
  obtain ⟨ha',he43',hb',hi',hpmax,hqmax,hrmax,hsmax⟩ :=
    end_bounds ha he43 hb hz0 hzp hpq hqr hrs hi hj hk hl hbound
  obtain ⟨hc,hsmall⟩ := base_cover ha ha'
  by_cases hlow : d < 23
  · have hdm : 243 * 5^a ∣ n := by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    suffices d ∉ gaps by
      obtain ⟨T,hT,hS⟩ := hsmall d hlow this
      exact ⟨T, hT.trans (proper_mono hdm hnpos), hS⟩
    intro hgap
    let x := q^j*r^k*s^l
    let y := sigmaPE q j * sigmaPE r k * sigmaPE s l
    have hx : q^3 ≤ x := by
      dsimp only [x]
      rw [show q^3 = q^1*q^1*q^1 by ring]
      gcongr <;> omega
    have hxy : x ≤ y := Nat.mul_le_mul
      (Nat.mul_le_mul (sigmaPE_ge_pow _ _) (sigmaPE_ge_pow _ _)) (sigmaPE_ge_pow _ _)
    have hadm : admissible x y q = true := is_admissible hj
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    rw [hsig, hn] at hd
    rw [mul_assoc (p^i), mul_assoc (p^i)] at hbound hd
    rw [mul_assoc (sigmaPE p i), mul_assoc (sigmaPE p i)] at hd
    exact no_gap hz hz0 hz1 (by omega) ha ha' hb hb' hp (by omega) (by omega) he43 he43'
      hi hi' hx hadm (valid_tail hq hr hs (by omega) (by omega) (by omega) hj hk hl) hxy hbound hd hgap
  · have hcov := cover_end i j k l ha he43 hb hz hz0 hz1 hzp hp hq hr hs hpq hqr hrs
      hpmax hqmax hrmax hsmax hi hj hk hc
    rw [← hn] at hcov
    obtain ⟨A,hA,hsize,hinterval⟩ := hcov
    have hub : 3 * (∑ z ∈ n.divisors, z) ≤ 7*n := by
      rw [hsig, hn]
      exact ratio_bound (v := 45) z p q r s i j k l a e b (by decide) (by decide) hz0
        (by omega) (by omega) (by omega) (by omega) (by decide)
    obtain ⟨T,hT,hS⟩ := hinterval d (by omega) (by omega)
    exact ⟨T,hT.trans hA,hS⟩

end OddTailFortyThree

open OddTailFortyThree
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw _
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', a⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p43', e⟩, xs3, h43, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, ha, _⟩
  rcases h43 with ⟨_, rfl, he43, _⟩
  have he3 : e3 = 5 := (he3_eq rfl).symm
  subst e3
  rcases ys with _ | ⟨⟨z,b⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hz0,_,hz,_,hb,hzp,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,_⟩
  have hn : n = 243 * 5^a * 43^e * z^b * (p^i*q^j*r^k*s^l) := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hsig : ∑ d ∈ n.divisors, d = 364 * sigmaPE 5 a * sigmaPE 43 e * sigmaPE z b *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k * sigmaPE s l) := by
    have hs' := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
    dsimp only [n]
    rw [hs']
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, show sigmaPE 3 5 = 364 by decide]
    ring
  exact excludes_tail ha he43 hb hz hz0 hzp hp hq hr hs hpq hqr hrs hi hj hk hl hn hsig hnmax hw


