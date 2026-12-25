import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H3_R1_H1_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R3.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H1.R3.H3.R1.H1.R1.H2.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,6,true),(7,1,false),(11,1,false),(31,1,false)] 33 5 (10^21)

-- Lift the core interval from 27 through the powers of 7 and 11 and then
-- through the six primes starting at 31. After the fixed 31, three more
-- inverse-congruence steps suffice to exclude all four small gaps.
-- The sigmaPE, merged interval, lifting and complement lemmas are adapted
-- from @adammcarter and @bdolan02 (PRs 235310 and 235023).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

namespace OddNineSixThirtyOne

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

private def Cover (m : ℕ) (mass : ℕ := 650) : Prop :=
  ∃ A ⊆ m.properDivisors, mass*m ≤ 1000 * (∑ d ∈ A, d) ∧
    ∀ t, 27 ≤ t → t ≤ (∑ d ∈ A, d) - 27 → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def grow : List ℕ → ℕ → Bool
  | [], _ => true
  | d :: ds, S => decide (d + 53 ≤ S) && grow ds (S+d)


private lemma grow_valid (ds : List ℕ) (ys : List ℕ) (hnd : (ds ++ ys).Nodup)
    (hg : grow ds ys.sum = true)
    (hy : ∀ t, 27 ≤ t → t ≤ ys.sum - 27 → ∃ T ⊆ ys.toFinset, ∑ d ∈ T, d = t) :
    ∀ t, 27 ≤ t → t ≤ (ds ++ ys).sum - 27 →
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
    by_cases hle : t ≤ ys.sum - 27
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

private def Layer (Z p : ℕ) (ds : List ℕ) (mass : ℕ := 650) : Prop :=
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

private def first : List ℕ := [11]

private def seed (w : ℕ) : List ℕ :=
  (((List.range 7).flatMap fun i => [3^i,3^i*7,3^i*w,3^i*7*w]).insertionSort (· ≥ ·)).tail

private def ds7 (w : ℕ) : List ℕ :=
  ((5103*w :: (List.range 7).flatMap fun i => [3^i*49,3^i*49*w]).insertionSort (· ≥ ·)).tail.reverse
private def dsw (w : ℕ) : List ℕ :=
  (((List.range 7).flatMap fun i => [3^i*w^2,3^i*7*w^2]).insertionSort (· ≥ ·)).tail.reverse

private def gaps (_w : ℕ) : List ℕ := [2,5,6,26]

private def checkBase (w : ℕ) : Bool :=
  let L := seed w
  let m := 5103*w
  let I := subsetSumIvs L
  nodupBool L && L.all (fun d => decide (m % d = 0 ∧ d < m)) &&
    decide (650 * m ≤ 1000 * L.sum) &&
    I.any (fun j => decide (j.1 ≤ 27 ∧ L.sum - 27 ≤ j.2)) &&
    (List.range 27).all (fun t => decide (t ∈ gaps w) || I.any fun j => decide (j.1 ≤ t ∧ t ≤ j.2))

set_option maxHeartbeats 5000000 in
private lemma base_ok : first.all checkBase = true := by decide +kernel

set_option maxHeartbeats 5000000 in
private lemma layers {w : ℕ} (hw : w ∈ first) :
    Layer (5103*w) 7 (ds7 w) ∧ Layer (5103*w) w (dsw w) := by
  simp only [first,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl
  unfold Layer
  decide +kernel

private lemma base_cover {w : ℕ} (hw : w ∈ first) :
    Cover (5103*w) ∧
    ∀ t < 27, t ∉ gaps w → ∃ T ⊆ (5103*w).properDivisors, ∑ d ∈ T, d = t := by
  have ck := List.all_eq_true.mp base_ok w hw
  simp only [checkBase, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨hn,hd⟩,hs⟩,hi⟩,hl⟩ := ck
  have hnodup := nodup_of_nodupBool hn
  have hsum : (∑ d ∈ (seed w).toFinset, d) = (seed w).sum := by
    rw [List.sum_toFinset _ hnodup]; simp
  have hsub : (seed w).toFinset ⊆ (5103*w).properDivisors := by
    intro d hd'
    obtain ⟨hdv,hlt⟩ := of_decide_eq_true (List.all_eq_true.mp hd d (List.mem_toFinset.mp hd'))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdv,hlt⟩
  have hv := validIvs_subsetSumIvs (seed w) hnodup
  constructor
  · refine ⟨_, hsub, by rwa [hsum], ?_⟩
    rw [hsum]
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hi
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    intro t ht ht'
    exact hv j hj t (h1.trans ht) (ht'.trans h2)
  · intro t ht hgap
    have hx := List.all_eq_true.mp hl t (List.mem_range.mpr ht)
    simp only [hgap, decide_false, Bool.false_or] at hx
    obtain ⟨j,hj,hcond⟩ := List.any_eq_true.mp hx
    obtain ⟨h1,h2⟩ := of_decide_eq_true hcond
    obtain ⟨T,hT,hv⟩ := hv j hj t h1 h2
    exact ⟨T,hT.trans hsub,hv⟩

private lemma core_cover {a b w : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hw : w ∈ first)
    (hw0 : 0 < w) : Cover (729*7^a*w^b) := by
  obtain ⟨l7,lw⟩ := layers hw
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  have c7 := iterate_layer (by positivity) dvd_rfl (base_cover hw).1 l7 a
  have cw := iterate_layer (by positivity) (dvd_mul_right _ _) c7 lw b
  convert cw using 1
  ring

private lemma lift_cover {m p : ℕ} (a : ℕ) (hc : Cover m) (hp : p.Prime)
    (hcop : ¬p ∣ m) (hsize : 1000 * (54 + p * 27) ≤ 650*m) : Cover (m * p^a) := by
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

private def smallPrimes := 2310
private def candidates (u : ℕ) := (List.range u).filter fun p => decide (13 ≤ p ∧ p.gcd smallPrimes = 1)

private def exps := (List.range 9).map (· + 1)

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
    (below k cap m S && (candidates cap).all fun p =>
      decide (p ≤ lo) || below k p m S ||
        exps.all fun i => next p (m*p^i) (S*sigmaPE p i) d)

private def terminal (lo m S d : ℕ) : Bool :=
  below 2 lo m S || decide (2*m+d < S) || impossible m S d

private def checkTail := descend 5 325 (descend 4 650 (descend 3 2250 terminal))

private def checkA (a b c : ℕ) : Bool :=
  let m := 729*7^a*11^b*31^c
  let S := 1093*sigmaPE 7 a*sigmaPE 11 b*sigmaPE 31 c
  decide (10^21 ≤ m*31^5) || (gaps 11).all fun d => checkTail 31 m S d

set_option maxHeartbeats 8000000 in
private lemma core_ok : exps.all (fun a => exps.all (fun b => exps.all (checkA a b))) = true := by
  decide +kernel

private lemma coprime_small {p : ℕ} (hp : p.Prime) (hl : 13 ≤ p) : p.Coprime smallPrimes := by
  have hsmall (k : ℕ) (hk : 0 < k) (hk' : k ≤ 11) : p.Coprime k :=
    hp.coprime_iff_not_dvd.mpr (fun h => (show k < p by omega).not_ge (Nat.le_of_dvd hk h))
  change p.Coprime (2*3*5*7*11)
  repeat' first | apply Nat.Coprime.mul_right | exact hsmall _ (by decide) (by decide)

private lemma candidate_mem {p u : ℕ} (hh : p < u) (hp : p.Prime) (hl : 13 ≤ p) :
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

-- Record the two products of a strictly increasing tail in tandem.
private inductive Tail : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (lo : ℕ) : Tail 0 lo 1 1
  | cons {k lo p e x y : ℕ} (hp : p.Prime) (hle : 31 ≤ p) (hlt : lo < p) (he : 1 ≤ e)
      (hs : Tail k p x y) : Tail (k+1) lo (p^e*x) (sigmaPE p e*y)

private lemma Tail.bounds {k lo x y : ℕ} (h : Tail k lo x y) :
    x ≤ y ∧ 31^k ≤ x ∧
      ∀ t, 2 ≤ t → t ≤ lo+1 → t^k ≤ x ∧ y*(t-1)^k ≤ x*t^k := by
  induction h with
  | nil => simp
  | @cons k lo p e x y hp hle hlt he hs ih =>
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

private lemma Tail.lift {k lo x y : ℕ} (h : Tail k lo x y) {m : ℕ}
    (hk : k ≤ 6) (hlo : 10 ≤ lo) (hcov : Cover m) (hm : 56133*31^(6-k) ≤ m)
    (hcop : ∀ p : ℕ, p.Prime → lo < p → ¬p ∣ m) (hb : m*x < 10^21) :
    Cover (m*x) := by
  induction h generalizing m with
  | nil => simpa only [mul_one] using hcov
  | @cons k lo p e x y hp hle hlt he hs ih =>
    have hp' : p ≤ p^e := Nat.le_self_pow (by omega) _
    have size : p + 2 ≤ 1300*31^(6-(k+1)) := by
      have hnum : 10^21 ≤ 56133*31^(6-(k+1))*(1300*31^(6-(k+1))-2)^(k+1) := by
        have hk' : k ≤ 5 := by omega
        interval_cases k <;> decide
      by_contra! hbad
      have hl : (1300*31^(6-(k+1))-2)^(k+1) ≤ p^(k+1) := Nat.pow_le_pow_left (by omega) _
      rw [pow_succ' p] at hl
      exact hb.not_ge (hnum.trans (Nat.mul_le_mul hm (hl.trans
        (Nat.mul_le_mul hp' (hs.bounds.2.2 p hp.two_le (by omega)).1))))
    have hstep : 1000 * (54+p*27) ≤ 650*m := by omega
    rw [← mul_assoc] at hb ⊢
    refine ih (by omega) (by omega) (lift_cover e hcov hp (hcop p hp hlt) hstep) ?_ ?_ hb
    · rw [show 6-k = 6-(k+1)+1 by omega, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul hm (hle.trans hp')
    · intro q hq hpq
      exact not_dvd_extend e hq (hcop q hq (by omega)) hp.pos hpq

private def Sound (k : ℕ) (check : ℕ → ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ {lo m S d x y}, Tail k lo x y → 10 ≤ lo → 56133*31^(6-k) ≤ m →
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
    (hk : k ≤ 5) (hc : 2 ≤ cap) (hn : Sound k next) : Sound (k+1) (descend (k+1) cap next) := by
  intro lo m S d x y hx hlo hm hd hb he h
  cases hx with
  | @cons _ _ p e u v hp hle hlt hi hs =>
    have hfull := Tail.cons hp hle (show p-1 < p by omega) hi hs
    obtain ⟨hxy,hsz,hq⟩ := hfull.bounds
    have hub := sig_le hxy (lt_of_lt_of_le (by positivity) hsz) he
    have hf (t : ℕ) (ht : 2 ≤ t) (ht' : t ≤ p) : below (k+1) t m S ≠ true := by
      obtain ⟨ha,hb'⟩ := hq t ht (by omega)
      exact feasible ht ha hb' hd hb he
    simp only [descend, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hcap,ha⟩ := h.resolve_left
      (fun hh => (hh.resolve_right (imp_false hb he)).elim (hf lo (by omega) hlt.le) hub.not_gt)
    have hpc : p < cap := lt_of_not_ge (fun h' => hf _ hc h' hcap)
    have hsmall : e < 10 := by
      by_contra! hbad
      have hnum : 10^21 ≤ 56133*31^(6-(k+1)) * (31^10 * 31^k) := by
        interval_cases k <;> decide
      exact hb.not_ge (hnum.trans (Nat.mul_le_mul hm (Nat.mul_le_mul
        ((Nat.pow_le_pow_left hle 10).trans (Nat.pow_le_pow_right hp.pos hbad)) hs.bounds.2.1)))
    have hgi := List.all_eq_true.mp ha p (candidate_mem hpc hp (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hgi
    have hgi' := hgi.resolve_left (fun h' => hf p hp.two_le le_rfl (h'.resolve_left hlt.not_ge))
    have hm' : 56133*31^(6-k) ≤ m*p^e := by
      rw [show 6-k = 6-(k+1)+1 by omega, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul hm (hle.trans (Nat.le_self_pow (by omega) _))
    have hnext := List.all_eq_true.mp hgi' e
      (show e ∈ exps from List.mem_map.mpr ⟨e-1,List.mem_range.mpr (by omega),by omega⟩)
    refine hn hs (by omega) hm' hd (by rwa [mul_assoc]) ?_ hnext
    simpa only [mul_assoc] using he

private lemma no_gap {a b c d x y : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ht : Tail 5 31 x y) (hd : 0 < d) (hn : 729*7^a*11^b*31^c*x < 10^21)
    (he : 2*(729*7^a*11^b*31^c)*x+d = 1093*sigmaPE 7 a*sigmaPE 11 b*sigmaPE 31 c*y) :
    d ∉ gaps 11 := by
  have h : Sound 5 checkTail := descend_sound (by decide) (by decide)
    (descend_sound (by decide) (by decide) (descend_sound (by decide) (by decide) terminal_sound))
  have h7 : 7 ≤ 7^a := Nat.le_self_pow (by omega) _
  have h11 : 11 ≤ 11^b := Nat.le_self_pow (by omega) _
  have h31 : 31 ≤ 31^c := Nat.le_self_pow (by omega) _
  have hm : 56133*31 ≤ 729*7^a*11^b*31^c :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 729 h7) h11) h31
  have ha' : a < 10 := by
    by_contra! hbad
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 729
      (Nat.pow_le_pow_right (by decide : 0 < 7) hbad)) h11) h31) ht.bounds.2.1
    exact hn.not_ge (le_trans (by decide) h1)
  have hb' : b < 10 := by
    by_contra! hbad
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 729 h7)
      (Nat.pow_le_pow_right (by decide : 0 < 11) hbad)) h31) ht.bounds.2.1
    exact hn.not_ge (le_trans (by decide) h1)
  have hc' : c < 10 := by
    by_contra! hbad
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 729 h7) h11)
      (Nat.pow_le_pow_right (by decide : 0 < 31) hbad)) ht.bounds.2.1
    exact hn.not_ge (le_trans (by decide) h1)
  have ck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp core_ok a
    (List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩)) b
    (List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by omega),by omega⟩)) c
    (List.mem_map.mpr ⟨c-1,List.mem_range.mpr (by omega),by omega⟩)
  simp only [checkA, Bool.or_eq_true, decide_eq_true_eq] at ck
  have hbnd := (Nat.mul_le_mul_left (729*7^a*11^b*31^c) ht.bounds.2.1).trans_lt hn
  exact fun hmem => h ht (by decide) hm hd hn he (List.all_eq_true.mp (ck.resolve_left hbnd.not_ge) d hmem)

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

private lemma proper_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdm,hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdm.trans h, hdlt.trans_le (Nat.le_of_dvd hn h)⟩

private lemma exclude_tail {n a b c x y : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ht : Tail 5 31 x y)
    (hn : n = 729*7^a*11^b*31^c*x)
    (hsig : ∑ d ∈ n.divisors, d = 1093*sigmaPE 7 a*sigmaPE 11 b*sigmaPE 31 c*y)
    (hnmax : n < 10^21) (hw : n.Weird) (hub : 5*(∑ d ∈ n.divisors, d) ≤ 12*n) : False := by
  have hfull : Tail 6 11 (31^c*x) (sigmaPE 31 c*y) := Tail.cons (by decide) (by decide) (by decide) hc ht
  have hmem : 11 ∈ first := by decide
  have hm : 56133 ≤ 729*7^a*11^b :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 729 (Nat.le_self_pow (by omega : a ≠ 0) 7))
      (Nat.le_self_pow (by omega : b ≠ 0) 11)
  have hmin : 56133*31^6 ≤ n := by rw [hn,mul_assoc _ (31^c) x]; exact Nat.mul_le_mul hm hfull.bounds.2.1
  have hnpos : 0 < n := by omega
  have hAb : 2*n < ∑ d ∈ n.divisors, d := by
    have hAb' : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← Nat.insert_self_properDivisors hnpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    omega
  let d := (∑ z ∈ n.divisors, z) - 2*n
  have hd : 2*n + d = ∑ z ∈ n.divisors, z := Nat.add_sub_of_le hAb.le
  have hbound := hnmax
  rw [hn] at hbound
  have hcop (p : ℕ) (hp : p.Prime) (hlo : 11 < p) : ¬p ∣ 729*7^a*11^b := by
    apply not_dvd_extend b hp _ (by decide) hlo
    apply not_dvd_extend a hp _ (by decide) (by omega)
    change ¬p ∣ 3^6
    exact fun h => (show 3 < p by omega).not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h))
  apply hw.2
  suffices ∃ T ⊆ n.properDivisors, ∑ z ∈ T, z = d by
    obtain ⟨T,hT,hS⟩ := this
    exact pseudoperfect_of_complement hnpos hAb hT hS
  by_cases hsmall : d < 27
  · have hdm : 5103*11 ∣ n := by
      rw [hn]
      apply dvd_mul_of_dvd_left
      apply dvd_mul_of_dvd_left
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul dvd_rfl (dvd_pow_self 7 (by omega : a ≠ 0)))
        (dvd_pow_self 11 (by omega : b ≠ 0))
    have he := hd
    rw [hsig,hn,← mul_assoc] at he
    obtain ⟨T,hT,hS⟩ := (base_cover hmem).2 d hsmall (no_gap ha hb hc ht (by omega) hbound he)
    exact ⟨T,hT.trans (proper_mono hdm hnpos),hS⟩
  rw [mul_assoc _ (31^c) x] at hbound hn
  have hcov := hfull.lift (by decide) (by decide) (core_cover ha hb hmem (by decide)) hm hcop hbound
  rw [← hn] at hcov
  obtain ⟨A,hA,hS,hcov⟩ := hcov
  obtain ⟨T,hT,hT'⟩ := hcov d (by omega) (by omega)
  exact ⟨T,hT.trans hA,hT'⟩

end OddNineSixThirtyOne

open OddNineSixThirtyOne

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H3_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs,hys,hlen⟩ hgood n hnmax hw hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨u,m⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨v,a⟩, xs2, h7, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨w,b⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨t,c⟩, xs4, h31, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_,rfl,_,heq⟩
  rcases h7 with ⟨_,rfl,ha,_⟩
  rcases h11 with ⟨_,rfl,hb,_⟩
  rcases h31 with ⟨_,rfl,hc,_⟩
  have hm : 6 = m := heq rfl
  subst m
  rcases ys with _ | ⟨⟨z,e⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  obtain ⟨hz0,_,hz,_,he,hzp,_,hp,_,hi,hpq,_,hq,_,hj,hqr,_,hr,_,hk,hrs,_,hs,_,hl,_⟩ := hys
  change 33 ≤ z at hz0
  change z+2 ≤ p at hzp
  change p+2 ≤ q at hpq
  change q+2 ≤ r at hqr
  change r+2 ≤ s at hrs
  have hn : n = 729*7^a*11^b*31^c*z^e*p^i*q^j*r^k*s^l := by
    dsimp only [n]
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    ring
  have htail := Tail.cons (k := 4) hz (by omega) (show 31 < z by omega) he
    (Tail.cons (k := 3) hp (by omega) (by omega) hi
    (Tail.cons (k := 2) hq (by omega) (by omega) hj
    (Tail.cons (k := 1) hr (by omega) (by omega) hk
    (Tail.cons (k := 0) hs (by omega) (by omega) hl (.nil s)))))
  refine exclude_tail ha hb hc htail ?_ ?_ hnmax hw ?_
  · simpa only [mul_one,mul_assoc] using hn
  · have hsum := sum_divisors_eq_prod_sigmaPE _ hgood.1 hgood.2
    dsimp only [n]
    simpa only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,show sigmaPE 3 6 = 1093 by decide,mul_assoc] using hsum
  · have hzpos := hz.pos
    have hp0 := hp.pos
    have hq0 := hq.pos
    have hr0 := hr.pos
    refine upper hn (by positivity) hs (by omega) hl ?_ hdef
    apply not_dvd_extend k hs _ hr0 (by omega)
    apply not_dvd_extend j hs _ hq0 (by omega)
    apply not_dvd_extend i hs _ hp0 (by omega)
    apply not_dvd_extend e hs _ hzpos (by omega)
    apply not_dvd_extend c hs _ (by decide) (by omega)
    apply not_dvd_extend b hs _ (by decide) (by omega)
    apply not_dvd_extend a hs _ (by decide) (by omega)
    change ¬s ∣ 3^6
    exact fun h => (show 3 < s by omega).not_ge (Nat.le_of_dvd (by decide) (hs.dvd_of_dvd_pow h))

