import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3_H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2:
closes [(3, 1, true), (5, 3, false), (7, 1, true), (37, 1, false), (61, 1, false)] 183 3 (10 ^ 21).

Strategy:
1. Certify subset-sum coverage on the 15 proper divisors of 2625 = 3 * 5^3 * 7 (sum 2367),
   covering [0, 2367] \ {2, 14, 17, 2350, 2353, 2365}.
2. Lift inductively across 5^(b-3) via A' = A.image (· * 5) ∪ {1, 3, 7, 21}, preserving coverage
   of [18, S_b - 18] with S_b = 32 * sigmaPE 5 b - 3 * 5^b * 7 >= 2367.
3. Apply five symmetric prime-power lifts across 37^d, 61^f, p1^e1, p2^e2, p3^e3 (using p1 < 619,
   p2 < 940000, p3 < 4578708116 << S_p2 / 18) to cover every excess Delta >= 18.
4. Since 4 | sigma(3) | sigma(n) and n is odd, Delta = 2 (mod 4); Delta in {6, 10} are covered by
   {1, 5} and {3, 7}, leaving only Delta in {2, 14}.
5. Non-divisibility of sigma(n) by 3, 5, 37, 61 restricts (b, d, f) to 10 tuples below 10^21.
   Seven have zero congruence solutions M * X + Delta/2 = 0 (mod S/2) below 10^21 / M.
   The remaining three (b in {4, 6, 8}, d = f = 1) split on (p1, e1) with p1 < 513, e1 <= 3,
   leaving 145 survivors all below 193^5 (forcing e2 + e3 <= 4), eliminated by kernel-verified
   QR non-square tests (mod 16, 9, 5) and pure-Nat monotone bisection for (2, 1) and (3, 1).
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.lean (via repo)
-- Credit: @Chokyotager

namespace Erdos470P37P61H2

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

/- ### Part 1: Pure-Nat sigmaPE and multiplicative divisor sum -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = p + 1 := by
  change 1 + p ^ 1 = p + 1
  rw [pow_one, add_comm]

private lemma sigmaPE_two (p : ℕ) : sigmaPE p 2 = p ^ 2 + p + 1 := by
  change 1 + p ^ 1 + p ^ 2 = p ^ 2 + p + 1
  rw [pow_one]; ring

private lemma sigmaPE_three (p : ℕ) : sigmaPE p 3 = p ^ 3 + p ^ 2 + p + 1 := by
  change 1 + p ^ 1 + p ^ 2 + p ^ 3 = p ^ 3 + p ^ 2 + p + 1
  rw [pow_one]; ring

private lemma sigmaPE_gt_pow {p e : ℕ} (he : 0 < e) : p ^ e < sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    simp only [sigmaPE]
    have hp := sigmaPE_pos p k
    omega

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

private lemma sigmaPE_mono_le {p e1 e2 : ℕ} (h : e1 ≤ e2) : sigmaPE p e1 ≤ sigmaPE p e2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [sigmaPE]; omega

/- ### Part 2: Verified merged interval-list subset-sum certifier -/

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

/- ### Part 4: Base certificate on 2625 = 3 * 5^3 * 7 and inductive 5-lift -/

private def base2625 : List ℕ :=
  [875, 525, 375, 175, 125, 105, 75, 35, 25, 21, 15, 7, 5, 3, 1]

private def smallGood2625 : List ℕ :=
  [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16]

private def checkBase2625 (L : List ℕ) : Bool :=
  let S := L.sum
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (2625 % d = 0) && decide (d < 2625)) &&
  decide (S = 2367) &&
  ivs.any (fun iv => decide (iv.1 ≤ 18) && decide (2367 - 18 ≤ iv.2)) &&
  smallGood2625.all (fun t =>
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma base2625_ok : checkBase2625 base2625 = true := by decide +kernel

private def Cov2625 (A : Finset ℕ) : Prop :=
  ∀ t, t ≤ ∑ d ∈ A, d →
    t ≠ 2 → t ≠ 14 → t ≠ 17 →
    (∑ d ∈ A, d) - t ≠ 2 → (∑ d ∈ A, d) - t ≠ 14 → (∑ d ∈ A, d) - t ≠ 17 →
    ∃ T ⊆ A, ∑ d ∈ T, d = t

private lemma cov2625_of_half {A : Finset ℕ}
    (hhalf : ∀ t, 2 * t ≤ ∑ d ∈ A, d → t ≠ 2 → t ≠ 14 → t ≠ 17 → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    Cov2625 A := by
  intro t ht h2 h14 h17 hc2 hc14 hc17
  by_cases hle : 2 * t ≤ ∑ d ∈ A, d
  · exact hhalf t hle h2 h14 h17
  · set t' := (∑ d ∈ A, d) - t
    have ht'_half : 2 * t' ≤ ∑ d ∈ A, d := by omega
    obtain ⟨T, hT, hs⟩ := hhalf t' ht'_half hc2 hc14 hc17
    refine ⟨A \ T, Finset.sdiff_subset, ?_⟩
    have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma base2625_spec :
    ∃ A0 : Finset ℕ,
      (∀ x ∈ A0, x ∣ 2625 ∧ x < 2625) ∧
      ∑ x ∈ A0, x = 2367 ∧
      Cov2625 A0 := by
  have hck := base2625_ok
  dsimp only [checkBase2625] at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨hnd_b, hall_div⟩, hsum_b⟩, hmain_iv⟩, hsmall_all⟩
  have hnd : base2625.Nodup := nodup_of_nodupBool hnd_b
  have hsum : ∑ x ∈ base2625.toFinset, x = 2367 := by
    rw [List.sum_toFinset _ hnd]
    simpa using of_decide_eq_true hsum_b
  have hvalid : ValidIvs base2625.toFinset (subsetSumIvs base2625) :=
    validIvs_subsetSumIvs base2625 hnd
  refine ⟨base2625.toFinset, ?_, hsum, ?_⟩
  · intro x hx
    have hmem : x ∈ base2625 := List.mem_toFinset.mp hx
    have hp := List.all_eq_true.mp hall_div x hmem
    rw [Bool.and_eq_true] at hp
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hp.1), of_decide_eq_true hp.2⟩
  · apply cov2625_of_half
    intro t ht h2 h14 h17
    by_cases h18 : 18 ≤ t
    · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
      rw [Bool.and_eq_true] at hcond
      have hlo : iv.1 ≤ 18 := of_decide_eq_true hcond.1
      have hhi : 2367 - 18 ≤ iv.2 := of_decide_eq_true hcond.2
      exact hvalid iv hiv t (le_trans hlo h18) (by rw [hsum] at ht; omega)
    · have hmem : t ∈ smallGood2625 := by
        have ht_lt : t < 18 := by omega
        clear * - ht_lt h2 h14 h17
        interval_cases t <;> first | contradiction | decide
      have hck_t := List.all_eq_true.mp hsmall_all t hmem
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hck_t
      rw [Bool.and_eq_true] at hcond
      exact hvalid iv hiv t (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)

private def R21 : Finset ℕ := {1, 3, 7, 21}

private lemma R21_sum : ∑ d ∈ R21, d = 32 := by decide

private lemma R21_dvd : ∀ d ∈ R21, d ∣ 21 ∧ ¬ 5 ∣ d := by decide

private def rOf (t : ℕ) : ℕ :=
  match t with
  | 10 => 10
  | 11 => 11
  | 13 => 8
  | 70 => 10
  | 71 => 11
  | 73 => 8
  | 74 => 24
  | 77 => 22
  | 85 => 10
  | 86 => 11
  | 88 => 8
  | 89 => 24
  | 92 => 32
  | _ => match t % 5 with
    | 0 => 0
    | 1 => 1
    | 2 => 7
    | 3 => 3
    | _ => 4

private def R21Sums : List ℕ := [0, 1, 3, 4, 7, 8, 10, 11, 21, 22, 24, 25, 28, 29, 31, 32]

private lemma R21_covers (r : ℕ) (hr : r ∈ R21Sums) : ∃ T ⊆ R21, ∑ d ∈ T, d = r := by
  simp only [R21Sums, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, by decide, by decide⟩
  · exact ⟨{1}, by decide, by decide⟩
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{1, 7}, by decide, by decide⟩
  · exact ⟨{3, 7}, by decide, by decide⟩
  · exact ⟨{1, 3, 7}, by decide, by decide⟩
  · exact ⟨{21}, by decide, by decide⟩
  · exact ⟨{1, 21}, by decide, by decide⟩
  · exact ⟨{3, 21}, by decide, by decide⟩
  · exact ⟨{1, 3, 21}, by decide, by decide⟩
  · exact ⟨{7, 21}, by decide, by decide⟩
  · exact ⟨{1, 7, 21}, by decide, by decide⟩
  · exact ⟨{3, 7, 21}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 21}, by decide, by decide⟩

private def checkROf : Bool :=
  (List.range 97).all fun t =>
    if t == 2 || t == 14 || t == 17 then true
    else
      let r := rOf t
      let q := (t - r) / 5
      R21Sums.contains r && decide (r ≤ t) && decide ((t - r) % 5 = 0) &&
      decide (q ≠ 2) && decide (q ≠ 14) && decide (q ≠ 17)

private lemma checkROf_ok : checkROf = true := by decide

private lemma rOf_small_spec {t : ℕ} (ht : t < 97) (h2 : t ≠ 2) (h14 : t ≠ 14) (h17 : t ≠ 17) :
    rOf t ∈ R21Sums ∧ rOf t ≤ t ∧ (t - rOf t) % 5 = 0 ∧
    (t - rOf t) / 5 ≠ 2 ∧ (t - rOf t) / 5 ≠ 14 ∧ (t - rOf t) / 5 ≠ 17 := by
  have h := List.all_eq_true.mp checkROf_ok t (List.mem_range.mpr ht)
  have hne : (t == 2 || t == 14 || t == 17) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨h2, h14⟩, h17⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hr, hle⟩, hmod⟩, hq2⟩, hq14⟩, hq17⟩
  exact ⟨List.contains_iff_mem.mp hr, of_decide_eq_true hle, of_decide_eq_true hmod,
    of_decide_eq_true hq2, of_decide_eq_true hq14, of_decide_eq_true hq17⟩

private lemma lift5_step {A : Finset ℕ} {m : ℕ}
    (hm_ge : 2625 ≤ m) (hS_ge : 2367 ≤ ∑ d ∈ A, d)
    (hdiv : ∀ d ∈ A, d ∣ m ∧ d < m) (h21 : 21 ∣ m) (hcov : Cov2625 A) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ 5 * m ∧ d < 5 * m) ∧
      ∑ d ∈ A', d = 5 * (∑ d ∈ A, d) + 32 ∧
      Cov2625 A' := by
  set S := ∑ d ∈ A, d
  let img := A.image (· * 5)
  have hdisj : Disjoint img R21 := by
    rw [Finset.disjoint_left]
    intro d hdI hdR
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hdI
    exact (R21_dvd (x * 5) hdR).2 (dvd_mul_left 5 x)
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * 5 = y * 5 → x = y := fun x _ y _ h => by omega
  have himg_sum : ∑ d ∈ img, d = 5 * S := by
    rw [Finset.sum_image hinj, ← Finset.sum_mul]; ring
  have htot : ∑ d ∈ img ∪ R21, d = 5 * S + 32 := by
    rw [Finset.sum_union hdisj, himg_sum, R21_sum]
  refine ⟨img ∪ R21, ?_, htot, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdI | hdR
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hdI
      obtain ⟨hxd, hxl⟩ := hdiv x hx
      exact ⟨by rw [mul_comm]; exact Nat.mul_dvd_mul_left 5 hxd, by omega⟩
    · obtain ⟨hd21, _⟩ := R21_dvd d hdR
      have hd_le : d ≤ 21 := Nat.le_of_dvd (by decide) hd21
      exact ⟨dvd_trans hd21 (dvd_mul_of_dvd_right h21 5), by omega⟩
  · apply cov2625_of_half
    intro t ht h2 h14 h17
    rw [htot] at ht
    by_cases ht97 : 97 ≤ t
    · let r := match t % 5 with | 0 => 0 | 1 => 1 | 2 => 7 | 3 => 3 | _ => 4
      have hr_mem : r ∈ R21Sums := by
        dsimp only [r]
        have hmod : t % 5 < 5 := Nat.mod_lt t (by decide)
        interval_cases (t % 5) <;> decide
      have hr_le : r ≤ 7 := by
        dsimp only [r]
        have hmod : t % 5 < 5 := Nat.mod_lt t (by decide)
        interval_cases (t % 5) <;> decide
      have hr_mod : (t - r) % 5 = 0 := by
        have hrem : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
        rcases hrem with h0 | h1 | h2 | h3 | h4
        · simp only [r, h0]; omega
        · simp only [r, h1]; omega
        · simp only [r, h2]; omega
        · simp only [r, h3]; omega
        · simp only [r, h4]; omega
      set q := (t - r) / 5
      have hq_lo : 18 ≤ q := by omega
      have hq_hi : q ≤ S - 18 := by omega
      obtain ⟨T1, hT1, hs1⟩ := hcov q (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      obtain ⟨T2, hT2, hs2⟩ := R21_covers r hr_mem
      let T1' := T1.image (· * 5)
      have hT1'_sub : T1' ⊆ img := Finset.image_subset_image hT1
      have hdisjT : Disjoint T1' T2 := Disjoint.mono hT1'_sub hT2 hdisj
      have hT1'_sum : ∑ d ∈ T1', d = 5 * q := by
        rw [Finset.sum_image (fun x hx y hy h => hinj x (hT1 hx) y (hT1 hy) h),
          ← Finset.sum_mul, hs1]; ring
      refine ⟨T1' ∪ T2, Finset.union_subset_union hT1'_sub hT2, ?_⟩
      rw [Finset.sum_union hdisjT, hT1'_sum, hs2]; omega
    · obtain ⟨hr_mem, hr_le, hr_mod, hq2, hq14, hq17⟩ := rOf_small_spec (by omega) h2 h14 h17
      set r := rOf t
      set q := (t - r) / 5
      have hq_le : q ≤ 20 := by omega
      obtain ⟨T1, hT1, hs1⟩ := hcov q (by omega) hq2 hq14 hq17 (by omega) (by omega) (by omega)
      obtain ⟨T2, hT2, hs2⟩ := R21_covers r hr_mem
      let T1' := T1.image (· * 5)
      have hT1'_sub : T1' ⊆ img := Finset.image_subset_image hT1
      have hdisjT : Disjoint T1' T2 := Disjoint.mono hT1'_sub hT2 hdisj
      have hT1'_sum : ∑ d ∈ T1', d = 5 * q := by
        rw [Finset.sum_image (fun x hx y hy h => hinj x (hT1 hx) y (hT1 hy) h),
          ← Finset.sum_mul, hs1]; ring
      refine ⟨T1' ∪ T2, Finset.union_subset_union hT1'_sub hT2, ?_⟩
      rw [Finset.sum_union hdisjT, hT1'_sum, hs2]; omega

private lemma lift5_all (k : ℕ) :
    ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 3 * 5 ^ (3 + k) * 7 ∧ d < 3 * 5 ^ (3 + k) * 7) ∧
      ∑ d ∈ A, d + 3 * 5 ^ (3 + k) * 7 = 32 * sigmaPE 5 (3 + k) ∧
      2367 ≤ ∑ d ∈ A, d ∧
      Cov2625 A := by
  induction k with
  | zero =>
    obtain ⟨A0, hdiv, hsum, hcov⟩ := base2625_spec
    refine ⟨A0, ?_, ?_, ?_, hcov⟩
    · simpa using hdiv
    · rw [hsum]; decide
    · omega
  | succ k ih =>
    obtain ⟨A, hdiv, hsum_eq, hge, hcov⟩ := ih
    have hm_ge : 2625 ≤ 3 * 5 ^ (3 + k) * 7 := by
      have h5 : 5 ^ 3 ≤ 5 ^ (3 + k) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have h21 : 21 ∣ 3 * 5 ^ (3 + k) * 7 := ⟨5 ^ (3 + k), by ring⟩
    obtain ⟨A', hdiv', hsum', hcov'⟩ := lift5_step hm_ge hge hdiv h21 hcov
    have hm_next : 5 * (3 * 5 ^ (3 + k) * 7) = 3 * 5 ^ (3 + (k + 1)) * 7 := by
      rw [show 3 + (k + 1) = (3 + k) + 1 by omega, pow_succ]; ring
    refine ⟨A', ?_, ?_, ?_, hcov'⟩
    · simpa [hm_next] using hdiv'
    · rw [hsum', ← hm_next, show 3 + (k + 1) = (3 + k) + 1 by omega, sigmaPE_succ_eq]
      omega
    · omega

/- ### Part 5: Pure-Nat refutation of Delta in {2, 14} -/

private def notSqBool (n : ℕ) : Bool :=
  let r16 := n % 16
  let r9 := n % 9
  let r5 := n % 5
  (r16 != 0 && r16 != 1 && r16 != 4 && r16 != 9) ||
  (r9 != 0 && r9 != 1 && r9 != 4 && r9 != 7) ||
  (r5 != 0 && r5 != 1 && r5 != 4)

private lemma notSqBool_sound {n : ℕ} (h : notSqBool n = true) (r : ℕ) : r * r ≠ n := by
  intro heq
  subst heq
  dsimp only [notSqBool] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with (⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩) | ⟨⟨h1, h2⟩, h3⟩
  · have hm : (r * r) % 16 = ((r % 16) * (r % 16)) % 16 := by rw [Nat.mul_mod]
    rw [hm] at h1 h2 h3 h4
    have hr : r % 16 < 16 := Nat.mod_lt r (by decide)
    interval_cases (r % 16) <;> omega
  · have hm : (r * r) % 9 = ((r % 9) * (r % 9)) % 9 := by rw [Nat.mul_mod]
    rw [hm] at h1 h2 h3 h4
    have hr : r % 9 < 9 := Nat.mod_lt r (by decide)
    interval_cases (r % 9) <;> omega
  · have hm : (r * r) % 5 = ((r % 5) * (r % 5)) % 5 := by rw [Nat.mul_mod]
    rw [hm] at h1 h2 h3
    have hr : r % 5 < 5 := Nat.mod_lt r (by decide)
    interval_cases (r % 5) <;> omega

private def noRoot2 (X D : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else if lo == hi then
      decide (lo ^ 2 * (lo ^ 2 + lo + 1) + X * (lo + 1) ≠ lo ^ 2 * D)
    else if hi ^ 2 * D < hi ^ 2 * (lo ^ 2 + lo + 1) + X * (hi + 1) then true
    else if lo ^ 2 * (hi ^ 2 + hi + 1) + X * (lo + 1) < lo ^ 2 * D then true
    else
      let mid := (lo + hi) / 2
      noRoot2 X D fuel lo mid && noRoot2 X D fuel (mid + 1) hi

private lemma noRoot2_sound {X D : ℕ} :
    ∀ (fuel lo hi : ℕ), 0 < lo → noRoot2 X D fuel lo hi = true →
      ∀ p, lo ≤ p → p ≤ hi → p ^ 2 * (p ^ 2 + p + 1) + X * (p + 1) ≠ p ^ 2 * D
  | 0, _, _, _, h, _, _, _ => by cases h
  | fuel + 1, lo, hi, hlo_pos, h, p, hp1, hp2 => by
    dsimp only [noRoot2] at h
    split_ifs at h with hlt heq hpr1 hpr2
    · omega
    · have hlo_hi : lo = hi := eq_of_beq heq
      have hp_eq : p = lo := by omega
      subst hp_eq
      exact of_decide_eq_true h
    · intro hroot
      have hhi_pos : 0 < hi := by omega
      have hmonoB : p ^ 2 * (hi + 1) ≤ hi ^ 2 * (p + 1) := by
        have h1 : p ^ 2 * hi ≤ hi ^ 2 * p := by
          calc p ^ 2 * hi = (p * hi) * p := by ring
            _ ≤ (p * hi) * hi := Nat.mul_le_mul_left _ hp2
            _ = hi ^ 2 * p := by ring
        have h2 : p ^ 2 ≤ hi ^ 2 := Nat.pow_le_pow_left hp2 2
        linarith
      have hmonoA : lo ^ 2 + lo + 1 ≤ p ^ 2 + p + 1 := by
        have h2 : lo ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp1 2
        omega
      have hstep1 : hi ^ 2 * (p ^ 2 * (lo ^ 2 + lo + 1)) ≤ hi ^ 2 * (p ^ 2 * (p ^ 2 + p + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmonoA)
      have hstep2 : p ^ 2 * (X * (hi + 1)) ≤ hi ^ 2 * (X * (p + 1)) := by
        calc p ^ 2 * (X * (hi + 1)) = X * (p ^ 2 * (hi + 1)) := by ring
          _ ≤ X * (hi ^ 2 * (p + 1)) := Nat.mul_le_mul_left X hmonoB
          _ = hi ^ 2 * (X * (p + 1)) := by ring
      have hcomb : p ^ 2 * (hi ^ 2 * (lo ^ 2 + lo + 1) + X * (hi + 1)) ≤
          hi ^ 2 * (p ^ 2 * (p ^ 2 + p + 1) + X * (p + 1)) := by
        calc p ^ 2 * (hi ^ 2 * (lo ^ 2 + lo + 1) + X * (hi + 1))
            = hi ^ 2 * (p ^ 2 * (lo ^ 2 + lo + 1)) + p ^ 2 * (X * (hi + 1)) := by ring
          _ ≤ hi ^ 2 * (p ^ 2 * (p ^ 2 + p + 1)) + hi ^ 2 * (X * (p + 1)) := Nat.add_le_add hstep1 hstep2
          _ = hi ^ 2 * (p ^ 2 * (p ^ 2 + p + 1) + X * (p + 1)) := by ring
      have hstrict : p ^ 2 * (hi ^ 2 * D) <
          p ^ 2 * (hi ^ 2 * (lo ^ 2 + lo + 1) + X * (hi + 1)) :=
        Nat.mul_lt_mul_of_pos_left hpr1 (pow_pos (by omega) 2)
      rw [hroot] at hcomb
      have heq_mul : p ^ 2 * (hi ^ 2 * D) = hi ^ 2 * (p ^ 2 * D) := by ring
      omega
    · intro hroot
      have hmonoB : lo ^ 2 * (p + 1) ≤ p ^ 2 * (lo + 1) := by
        have h1 : lo ^ 2 * p ≤ p ^ 2 * lo := by
          calc lo ^ 2 * p = (lo * p) * lo := by ring
            _ ≤ (lo * p) * p := Nat.mul_le_mul_left _ hp1
            _ = p ^ 2 * lo := by ring
        have h2 : lo ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp1 2
        linarith
      have hmonoA : p ^ 2 + p + 1 ≤ hi ^ 2 + hi + 1 := by
        have h2 : p ^ 2 ≤ hi ^ 2 := Nat.pow_le_pow_left hp2 2
        omega
      have hstep1 : lo ^ 2 * (p ^ 2 * (p ^ 2 + p + 1)) ≤ lo ^ 2 * (p ^ 2 * (hi ^ 2 + hi + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmonoA)
      have hstep2 : lo ^ 2 * (X * (p + 1)) ≤ p ^ 2 * (X * (lo + 1)) := by
        calc lo ^ 2 * (X * (p + 1)) = X * (lo ^ 2 * (p + 1)) := by ring
          _ ≤ X * (p ^ 2 * (lo + 1)) := Nat.mul_le_mul_left X hmonoB
          _ = p ^ 2 * (X * (lo + 1)) := by ring
      have hcomb : lo ^ 2 * (p ^ 2 * (p ^ 2 + p + 1) + X * (p + 1)) ≤
          p ^ 2 * (lo ^ 2 * (hi ^ 2 + hi + 1) + X * (lo + 1)) := by
        calc lo ^ 2 * (p ^ 2 * (p ^ 2 + p + 1) + X * (p + 1))
            = lo ^ 2 * (p ^ 2 * (p ^ 2 + p + 1)) + lo ^ 2 * (X * (p + 1)) := by ring
          _ ≤ lo ^ 2 * (p ^ 2 * (hi ^ 2 + hi + 1)) + p ^ 2 * (X * (lo + 1)) := Nat.add_le_add hstep1 hstep2
          _ = p ^ 2 * (lo ^ 2 * (hi ^ 2 + hi + 1) + X * (lo + 1)) := by ring
      have hstrict : p ^ 2 * (lo ^ 2 * (hi ^ 2 + hi + 1) + X * (lo + 1)) <
          p ^ 2 * (lo ^ 2 * D) :=
        Nat.mul_lt_mul_of_pos_left hpr2 (pow_pos (by omega) 2)
      rw [hroot] at hcomb
      have heq_mul : p ^ 2 * (lo ^ 2 * D) = lo ^ 2 * (p ^ 2 * D) := by ring
      omega
    · rw [Bool.and_eq_true] at h
      set mid := (lo + hi) / 2
      by_cases hpm : p ≤ mid
      · exact noRoot2_sound fuel lo mid hlo_pos h.1 p hp1 hpm
      · exact noRoot2_sound fuel (mid + 1) hi (by omega) h.2 p (by omega) hp2

private def noRoot3 (X D : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else if lo == hi then
      decide (lo ^ 3 * (lo ^ 3 + lo ^ 2 + lo + 1) + X * (lo ^ 2 + lo + 1) ≠ lo ^ 3 * D)
    else if hi ^ 3 * D < hi ^ 3 * (lo ^ 3 + lo ^ 2 + lo + 1) + X * (hi ^ 2 + hi + 1) then true
    else if lo ^ 3 * (hi ^ 3 + hi ^ 2 + hi + 1) + X * (lo ^ 2 + lo + 1) < lo ^ 3 * D then true
    else
      let mid := (lo + hi) / 2
      noRoot3 X D fuel lo mid && noRoot3 X D fuel (mid + 1) hi

private lemma mono_cube_ratio {a b : ℕ} (h : a ≤ b) :
    a ^ 3 * (b ^ 2 + b + 1) ≤ b ^ 3 * (a ^ 2 + a + 1) := by
  have h1 : a ^ 3 * b ^ 2 ≤ b ^ 3 * a ^ 2 := by
    calc a ^ 3 * b ^ 2 = (a ^ 2 * b ^ 2) * a := by ring
      _ ≤ (a ^ 2 * b ^ 2) * b := Nat.mul_le_mul_left _ h
      _ = b ^ 3 * a ^ 2 := by ring
  have h2 : a ^ 3 * b ≤ b ^ 3 * a := by
    calc a ^ 3 * b = (a * b) * a ^ 2 := by ring
      _ ≤ (a * b) * b ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = b ^ 3 * a := by ring
  have h3 : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h 3
  linarith

private lemma noRoot3_sound {X D : ℕ} :
    ∀ (fuel lo hi : ℕ), 0 < lo → noRoot3 X D fuel lo hi = true →
      ∀ p, lo ≤ p → p ≤ hi → p ^ 3 * (p ^ 3 + p ^ 2 + p + 1) + X * (p ^ 2 + p + 1) ≠ p ^ 3 * D
  | 0, _, _, _, h, _, _, _ => by cases h
  | fuel + 1, lo, hi, hlo_pos, h, p, hp1, hp2 => by
    dsimp only [noRoot3] at h
    split_ifs at h with hlt heq hpr1 hpr2
    · omega
    · have hlo_hi : lo = hi := eq_of_beq heq
      have hp_eq : p = lo := by omega
      subst hp_eq
      exact of_decide_eq_true h
    · intro hroot
      have hmonoB : p ^ 3 * (hi ^ 2 + hi + 1) ≤ hi ^ 3 * (p ^ 2 + p + 1) := mono_cube_ratio hp2
      have hmonoA : lo ^ 3 + lo ^ 2 + lo + 1 ≤ p ^ 3 + p ^ 2 + p + 1 := by
        have h2 : lo ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp1 2
        have h3 : lo ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp1 3
        omega
      have hstep1 : hi ^ 3 * (p ^ 3 * (lo ^ 3 + lo ^ 2 + lo + 1)) ≤
          hi ^ 3 * (p ^ 3 * (p ^ 3 + p ^ 2 + p + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmonoA)
      have hstep2 : p ^ 3 * (X * (hi ^ 2 + hi + 1)) ≤ hi ^ 3 * (X * (p ^ 2 + p + 1)) := by
        calc p ^ 3 * (X * (hi ^ 2 + hi + 1)) = X * (p ^ 3 * (hi ^ 2 + hi + 1)) := by ring
          _ ≤ X * (hi ^ 3 * (p ^ 2 + p + 1)) := Nat.mul_le_mul_left X hmonoB
          _ = hi ^ 3 * (X * (p ^ 2 + p + 1)) := by ring
      have hcomb : p ^ 3 * (hi ^ 3 * (lo ^ 3 + lo ^ 2 + lo + 1) + X * (hi ^ 2 + hi + 1)) ≤
          hi ^ 3 * (p ^ 3 * (p ^ 3 + p ^ 2 + p + 1) + X * (p ^ 2 + p + 1)) := by
        calc p ^ 3 * (hi ^ 3 * (lo ^ 3 + lo ^ 2 + lo + 1) + X * (hi ^ 2 + hi + 1))
            = hi ^ 3 * (p ^ 3 * (lo ^ 3 + lo ^ 2 + lo + 1)) + p ^ 3 * (X * (hi ^ 2 + hi + 1)) := by ring
          _ ≤ hi ^ 3 * (p ^ 3 * (p ^ 3 + p ^ 2 + p + 1)) + hi ^ 3 * (X * (p ^ 2 + p + 1)) := Nat.add_le_add hstep1 hstep2
          _ = hi ^ 3 * (p ^ 3 * (p ^ 3 + p ^ 2 + p + 1) + X * (p ^ 2 + p + 1)) := by ring
      have hp3_pos : 0 < p ^ 3 := pow_pos (by omega) 3
      have hstrict : p ^ 3 * (hi ^ 3 * D) <
          p ^ 3 * (hi ^ 3 * (lo ^ 3 + lo ^ 2 + lo + 1) + X * (hi ^ 2 + hi + 1)) :=
        Nat.mul_lt_mul_of_pos_left hpr1 hp3_pos
      rw [hroot] at hcomb
      have heq_mul : p ^ 3 * (hi ^ 3 * D) = hi ^ 3 * (p ^ 3 * D) := by ring
      omega
    · intro hroot
      have hmonoB : lo ^ 3 * (p ^ 2 + p + 1) ≤ p ^ 3 * (lo ^ 2 + lo + 1) := mono_cube_ratio hp1
      have hmonoA : p ^ 3 + p ^ 2 + p + 1 ≤ hi ^ 3 + hi ^ 2 + hi + 1 := by
        have h2 : p ^ 2 ≤ hi ^ 2 := Nat.pow_le_pow_left hp2 2
        have h3 : p ^ 3 ≤ hi ^ 3 := Nat.pow_le_pow_left hp2 3
        omega
      have hstep1 : lo ^ 3 * (p ^ 3 * (p ^ 3 + p ^ 2 + p + 1)) ≤
          lo ^ 3 * (p ^ 3 * (hi ^ 3 + hi ^ 2 + hi + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmonoA)
      have hstep2 : lo ^ 3 * (X * (p ^ 2 + p + 1)) ≤ p ^ 3 * (X * (lo ^ 2 + lo + 1)) := by
        calc lo ^ 3 * (X * (p ^ 2 + p + 1)) = X * (lo ^ 3 * (p ^ 2 + p + 1)) := by ring
          _ ≤ X * (p ^ 3 * (lo ^ 2 + lo + 1)) := Nat.mul_le_mul_left X hmonoB
          _ = p ^ 3 * (X * (lo ^ 2 + lo + 1)) := by ring
      have hcomb : lo ^ 3 * (p ^ 3 * (p ^ 3 + p ^ 2 + p + 1) + X * (p ^ 2 + p + 1)) ≤
          p ^ 3 * (lo ^ 3 * (hi ^ 3 + hi ^ 2 + hi + 1) + X * (lo ^ 2 + lo + 1)) := by
        calc lo ^ 3 * (p ^ 3 * (p ^ 3 + p ^ 2 + p + 1) + X * (p ^ 2 + p + 1))
            = lo ^ 3 * (p ^ 3 * (p ^ 3 + p ^ 2 + p + 1)) + lo ^ 3 * (X * (p ^ 2 + p + 1)) := by ring
          _ ≤ lo ^ 3 * (p ^ 3 * (hi ^ 3 + hi ^ 2 + hi + 1)) + p ^ 3 * (X * (lo ^ 2 + lo + 1)) := Nat.add_le_add hstep1 hstep2
          _ = p ^ 3 * (lo ^ 3 * (hi ^ 3 + hi ^ 2 + hi + 1) + X * (lo ^ 2 + lo + 1)) := by ring
      have hp3_pos : 0 < p ^ 3 := pow_pos (by omega) 3
      have hstrict : p ^ 3 * (lo ^ 3 * (hi ^ 3 + hi ^ 2 + hi + 1) + X * (lo ^ 2 + lo + 1)) <
          p ^ 3 * (lo ^ 3 * D) :=
        Nat.mul_lt_mul_of_pos_left hpr2 hp3_pos
      rw [hroot] at hcomb
      have heq_mul : p ^ 3 * (lo ^ 3 * D) = lo ^ 3 * (p ^ 3 * D) := by ring
      omega
    · rw [Bool.and_eq_true] at h
      set mid := (lo + hi) / 2
      by_cases hpm : p ≤ mid
      · exact noRoot3_sound fuel lo mid hlo_pos h.1 p hp1 hpm
      · exact noRoot3_sound fuel (mid + 1) hi (by omega) h.2 p (by omega) hp2

private def extGcdLoop : ℕ → ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, _, _ => 0
  | fuel + 1, a, b, t0, t1 =>
    if b = 0 then t0
    else extGcdLoop fuel b (a % b) t1 (t0 - Int.ofNat (a / b) * t1)

private def invMod (a m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else
    let t := extGcdLoop 128 m (a % m) 0 1
    let r := t % Int.ofNat m
    if r < 0 then (r + Int.ofNat m).toNat else r.toNat

private lemma congruence_sol {M S h X Y inv : ℕ}
    (hS : 1 < S) (hinv : (inv * M) % S = 1) (heq : S * Y = M * X + h) :
    ∃ k, X = (S - (inv * h) % S) % S + k * S := by
  have hS_pos : 0 < S := by omega
  have hmul : (inv * (M * X + h)) % S = 0 := by
    rw [← heq, show inv * (S * Y) = S * (inv * Y) by ring, Nat.mul_mod_right]
  have hmod1 : (inv * (M * X + h)) % S = (X % S + (inv * h) % S) % S := by
    rw [mul_add, ← mul_assoc, Nat.add_mod, Nat.mul_mod (inv * M) X S, hinv, one_mul,
      Nat.mod_mod_of_dvd _ (dvd_refl S)]
  rw [hmod1] at hmul
  have hx_lt : X % S < S := Nat.mod_lt X hS_pos
  have hh_lt : (inv * h) % S < S := Nat.mod_lt (inv * h) hS_pos
  have hx_eq : X % S = (S - (inv * h) % S) % S := by
    by_cases hh0 : (inv * h) % S = 0
    · rw [hh0, add_zero, Nat.mod_eq_of_lt hx_lt] at hmul
      rw [hh0, Nat.sub_zero, Nat.mod_self, hmul]
    · have hsum_pos : 0 < X % S + (inv * h) % S := by omega
      have hsum_lt : X % S + (inv * h) % S < 2 * S := by omega
      have hsum_eq : X % S + (inv * h) % S = S := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmul
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq
        exact hq
      have hsub_lt : S - (inv * h) % S < S := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      omega
  refine ⟨X / S, ?_⟩
  have hdiv := Nat.mod_add_div X S
  rw [hx_eq] at hdiv
  linarith

private def checkCandLoop (step maxX : ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => decide (maxX < x)
  | fuel + 1, x =>
    if maxX < x then true
    else P x && checkCandLoop step maxX P fuel (x + step)

private lemma checkCandLoop_sound (step maxX : ℕ) (P : ℕ → Bool) :
    ∀ (fuel x : ℕ), checkCandLoop step maxX P fuel x = true →
      ∀ k, x + k * step ≤ maxX → P (x + k * step) = true := by
  intro fuel x h k hk
  induction k generalizing fuel x with
  | zero =>
    simp only [zero_mul, add_zero] at hk ⊢
    cases fuel with
    | zero =>
      dsimp only [checkCandLoop] at h
      have := of_decide_eq_true h
      omega
    | succ f =>
      dsimp only [checkCandLoop] at h
      split_ifs at h with hlt
      · omega
      · exact (Bool.and_eq_true _ _ |>.mp h).1
  | succ k ih =>
    cases fuel with
    | zero =>
      dsimp only [checkCandLoop] at h
      have := of_decide_eq_true h
      omega
    | succ f =>
      dsimp only [checkCandLoop] at h
      split_ifs at h with hlt
      · omega
      · have hrest := (Bool.and_eq_true _ _ |>.mp h).2
        have hk' : (x + step) + k * step ≤ maxX := by
          have : (x + step) + k * step = x + (k + 1) * step := by ring
          omega
        have hres := ih f (x + step) hrest hk'
        have : (x + step) + k * step = x + (k + 1) * step := by ring
        rwa [this] at hres

private def zeroTuples : List (ℕ × ℕ × ℕ) :=
  [(4, 1, 3), (4, 4, 1), (6, 1, 3), (6, 4, 1), (8, 1, 3), (10, 1, 1), (12, 1, 1)]

private def checkZeroTuple (t : ℕ × ℕ × ℕ) : Bool :=
  let (b, d, f) := t
  let M := 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f
  let S2 := 16 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f
  let g := Nat.gcd M S2
  let M' := M / g
  let S' := S2 / g
  let inv := invMod M' S'
  let maxX := (LIMIT - 1) / M
  decide (1 < S') &&
  decide ((inv * M') % S' = 1) &&
  [1, 7].all fun h =>
    if h % g != 0 then true
    else
      let h' := h / g
      let x0 := (S' - (inv * h') % S') % S'
      decide (maxX < x0)

private lemma zeroTuples_ok : zeroTuples.all checkZeroTuple = true := by decide +kernel

private lemma zeroTuples_sound {b d f X Y h : ℕ}
    (ht : (b, d, f) ∈ zeroTuples) (hh : h = 1 ∨ h = 7)
    (hX_lt : 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * X < LIMIT)
    (heq : 32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * Y =
      2 * (3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * X) + 2 * h) : False := by
  have hck := List.all_eq_true.mp zeroTuples_ok (b, d, f) ht
  dsimp only [checkZeroTuple] at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨hS'_b, hinv_b⟩, hh_all⟩
  set M := 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f
  set S2 := 16 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f
  set g := Nat.gcd M S2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hhalf : S2 * Y = M * X + h := by
    have h2eq : 2 * (S2 * Y) = 2 * (M * X + h) := by
      calc 2 * (S2 * Y) = 32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * Y := by dsimp only [S2]; ring
        _ = 2 * (M * X) + 2 * h := heq
        _ = 2 * (M * X + h) := by ring
    omega
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_left M S2
  have hg_dvd_S2 : g ∣ S2 := Nat.gcd_dvd_right M S2
  have hg_dvd_h : g ∣ h := by
    have h1 : g ∣ M * X + h := by rw [← hhalf]; exact dvd_mul_of_dvd_left hg_dvd_S2 Y
    have h2 : g ∣ M * X := dvd_mul_of_dvd_left hg_dvd_M X
    exact (Nat.dvd_add_right h2).mp h1
  have hh_mem : h ∈ [1, 7] := by rcases hh with rfl | rfl <;> decide
  have hck_h := List.all_eq_true.mp hh_all h hh_mem
  have hmod0 : (h % g != 0) = false := by
    simp only [bne_eq_false_iff_eq]
    exact Nat.mod_eq_zero_of_dvd hg_dvd_h
  simp only [hmod0, Bool.false_eq_true, ↓reduceIte] at hck_h
  have hred : (S2 / g) * Y = (M / g) * X + (h / g) := by
    have hmul : g * ((S2 / g) * Y) = g * ((M / g) * X + (h / g)) := by
      calc g * ((S2 / g) * Y) = (g * (S2 / g)) * Y := by ring
        _ = S2 * Y := by rw [Nat.mul_div_cancel' hg_dvd_S2]
        _ = M * X + h := hhalf
        _ = (g * (M / g)) * X + g * (h / g) := by
          rw [Nat.mul_div_cancel' hg_dvd_M, Nat.mul_div_cancel' hg_dvd_h]
        _ = g * ((M / g) * X + (h / g)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  obtain ⟨k, hk⟩ := congruence_sol (of_decide_eq_true hS'_b) (of_decide_eq_true hinv_b) hred
  have hmaxX : X ≤ (LIMIT - 1) / M := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : M * X ≤ LIMIT - 1 := by omega
    linarith
  have hlt : (LIMIT - 1) / M < (S2 / g - invMod (M / g) (S2 / g) * (h / g) % (S2 / g)) % (S2 / g) :=
    of_decide_eq_true hck_h
  omega

private def checkBdfFilter : Bool :=
  (List.range 11).all fun ib =>
    let b := ib + 3
    (List.range 5).all fun id =>
      let d := id + 1
      (List.range 5).all fun if_ =>
        let f := if_ + 1
        let M := 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f
        let sb := sigmaPE 5 b
        let sd := sigmaPE 37 d
        let sf := sigmaPE 61 f
        let okSize := decide (M * 7262011 < LIMIT)
        let okMod :=
          decide (sb % 3 ≠ 0) && decide (sb % 5 ≠ 0) && decide (sb % 37 ≠ 0) && decide (sb % 61 ≠ 0) &&
          decide (sd % 3 ≠ 0) && decide (sd % 5 ≠ 0) && decide (sd % 37 ≠ 0) && decide (sd % 61 ≠ 0) &&
          decide (sf % 3 ≠ 0) && decide (sf % 5 ≠ 0) && decide (sf % 37 ≠ 0) && decide (sf % 61 ≠ 0)
        if okSize && okMod then
          zeroTuples.contains (b, d, f) || (decide (d = 1) && decide (f = 1) && (decide (b = 4) || decide (b = 6) || decide (b = 8)))
        else true

private lemma bdfFilter_ok : checkBdfFilter = true := by decide +kernel

private lemma bdfFilter_sound {b d f : ℕ}
    (hb_lo : 3 ≤ b) (hb_hi : b ≤ 13) (hd_lo : 1 ≤ d) (hd_hi : d ≤ 5) (hf_lo : 1 ≤ f) (hf_hi : f ≤ 5)
    (hsize : 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * 7262011 < LIMIT)
    (hb3 : ¬ 3 ∣ sigmaPE 5 b) (hb5 : ¬ 5 ∣ sigmaPE 5 b) (hb37 : ¬ 37 ∣ sigmaPE 5 b) (hb61 : ¬ 61 ∣ sigmaPE 5 b)
    (hd3 : ¬ 3 ∣ sigmaPE 37 d) (hd5 : ¬ 5 ∣ sigmaPE 37 d) (hd37 : ¬ 37 ∣ sigmaPE 37 d) (hd61 : ¬ 61 ∣ sigmaPE 37 d)
    (hf3 : ¬ 3 ∣ sigmaPE 61 f) (hf5 : ¬ 5 ∣ sigmaPE 61 f) (hf37 : ¬ 37 ∣ sigmaPE 61 f) (hf61 : ¬ 61 ∣ sigmaPE 61 f) :
    (b, d, f) ∈ zeroTuples ∨ (d = 1 ∧ f = 1 ∧ (b = 4 ∨ b = 6 ∨ b = 8)) := by
  have h1 := List.all_eq_true.mp bdfFilter_ok (b - 3) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (f - 1) (List.mem_range.mpr (by omega))
  have hb_eq : b - 3 + 3 = b := by omega
  have hd_eq : d - 1 + 1 = d := by omega
  have hf_eq : f - 1 + 1 = f := by omega
  simp only [hb_eq, hd_eq, hf_eq] at h3
  have hcond :
      (decide (3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * 7262011 < LIMIT) &&
        (decide (sigmaPE 5 b % 3 ≠ 0) && decide (sigmaPE 5 b % 5 ≠ 0) &&
         decide (sigmaPE 5 b % 37 ≠ 0) && decide (sigmaPE 5 b % 61 ≠ 0) &&
         decide (sigmaPE 37 d % 3 ≠ 0) && decide (sigmaPE 37 d % 5 ≠ 0) &&
         decide (sigmaPE 37 d % 37 ≠ 0) && decide (sigmaPE 37 d % 61 ≠ 0) &&
         decide (sigmaPE 61 f % 3 ≠ 0) && decide (sigmaPE 61 f % 5 ≠ 0) &&
         decide (sigmaPE 61 f % 37 ≠ 0) && decide (sigmaPE 61 f % 61 ≠ 0))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsize, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      fun hm => hb3 (Nat.dvd_of_mod_eq_zero hm),
      fun hm => hb5 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hb37 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hb61 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hd3 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hd5 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hd37 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hd61 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hf3 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hf5 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hf37 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hf61 (Nat.dvd_of_mod_eq_zero hm)⟩⟩
  simp only [hcond, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
  rcases h3 with hz | ⟨⟨hd1, hf1⟩, (hb4 | hb6) | hb8⟩
  · exact Or.inl (List.contains_iff_mem.mp hz)
  · exact Or.inr ⟨hd1, hf1, Or.inl hb4⟩
  · exact Or.inr ⟨hd1, hf1, Or.inr (Or.inl hb6)⟩
  · exact Or.inr ⟨hd1, hf1, Or.inr (Or.inr hb8)⟩

private def smallPrimes513 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317,
   331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

private lemma smallPrimes513_gt_one : ∀ q ∈ smallPrimes513, 1 < q := by decide

private def notDivBySmall (p : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23].all fun q => decide (p % q ≠ 0)

private lemma notDivBySmall_of_prime {p : ℕ} (hp : p.Prime) (hlo : 191 ≤ p) :
    notDivBySmall p = true := by
  dsimp only [notDivBySmall]
  rw [List.all_eq_true]
  intro q hq
  rw [decide_eq_true_eq]
  have hq_ge : 1 < q ∧ q < 191 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

private lemma not_small_dvd_prod2 {q p1 p2 p3 e2 e3 : ℕ}
    (hq1 : 1 < q) (hq_le : q ≤ p1)
    (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 < p2) (h13 : p1 < p3)
    (hdvd : q ∣ p2 ^ e2 * p3 ^ e3) : False := by
  have hr_p : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hr_le : q.minFac ≤ q := Nat.minFac_le (by omega)
  have hr_dvd : q.minFac ∣ p2 ^ e2 * p3 ^ e3 := dvd_trans (Nat.minFac_dvd q) hdvd
  rcases hr_p.dvd_mul.mp hr_dvd with h2d | h3d
  · have := (Nat.prime_dvd_prime_iff_eq hr_p hp2).mp (hr_p.dvd_of_dvd_pow h2d); omega
  · have := (Nat.prime_dvd_prime_iff_eq hr_p hp3).mp (hr_p.dvd_of_dvd_pow h3d); omega

private def checkOneCand (p1 M1 S1 h X : ℕ) : Bool :=
  if X < (p1 + 2) * (p1 + 4) then true
  else
    let Y := (2 * M1 * X + 2 * h) / S1
    if !(decide (X < Y) && decide (Y * (p1 + 1) * (p1 + 3) ≤ X * (p1 + 2) * (p1 + 4))) then true
    else if Y % 3 == 0 || Y % 5 == 0 || Y % 37 == 0 || Y % 61 == 0 then true
    else if (h == 1 && Y % 7 == 0) || (h == 7 && (S1 * Y) % 7 != 0) then true
    else if smallPrimes513.any (fun q => decide (q ≤ p1) && decide (X % q = 0)) then true
    else if !(decide (X < 193 ^ 5)) then false
    else if Y % 2 == 1 then notSqBool X
    else
      let D := Y - X
      let ok2 := noRoot2 X D 18 (p1 + 2) 38000
      if Y % 4 == 0 then
        let s := Y - X - 1
        let ok11 := if s * s < 4 * X then true else notSqBool (s * s - 4 * X)
        let ok31 := noRoot3 X D 14 (p1 + 2) 1200
        ok2 && ok11 && ok31
      else ok2

private lemma checkOneCand_sound {p1 p2 p3 e2 e3 M1 S1 h : ℕ}
    (hp1_lo : 191 ≤ p1) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp2_odd : Odd p2) (hp3_odd : Odd p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (he2_pos : 0 < e2) (he3_pos : 0 < e3)
    (hh : h = 1 ∨ h = 7)
    (hS1_pos : 0 < S1)
    (hY_mod : ¬ 3 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
      ¬ 5 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
      ¬ 37 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
      ¬ 61 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3))
    (hY7 : (h = 1 → ¬ 7 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3)) ∧
      (h = 7 → 7 ∣ S1 * (sigmaPE p2 e2 * sigmaPE p3 e3)))
    (heq : S1 * (sigmaPE p2 e2 * sigmaPE p3 e3) = 2 * M1 * (p2 ^ e2 * p3 ^ e3) + 2 * h)
    (hck : checkOneCand p1 M1 S1 h (p2 ^ e2 * p3 ^ e3) = true) : False := by
  set X := p2 ^ e2 * p3 ^ e3
  set Y := sigmaPE p2 e2 * sigmaPE p3 e3
  have hY_eq : (2 * M1 * X + 2 * h) / S1 = Y := by
    rw [← heq, Nat.mul_div_cancel_left Y hS1_pos]
  have hp2_ge : p1 + 2 ≤ p2 ^ e2 :=
    le_trans hp12 (by simpa using Nat.pow_le_pow_right hp2_p.pos he2_pos)
  have hp3_ge : p1 + 4 ≤ p3 ^ e3 :=
    le_trans (b := p3) (by omega) (by simpa using Nat.pow_le_pow_right hp3_p.pos he3_pos)
  have hX_ge : (p1 + 2) * (p1 + 4) ≤ X := Nat.mul_le_mul hp2_ge hp3_ge
  have hX_lt_Y : X < Y :=
    Nat.mul_lt_mul_of_lt_of_lt (sigmaPE_gt_pow he2_pos) (sigmaPE_gt_pow he3_pos)
  have hrat : Y * (p1 + 1) * (p1 + 3) ≤ X * (p1 + 2) * (p1 + 4) := by
    have h2 : sigmaPE p2 e2 * (p1 + 1) < p2 ^ e2 * (p1 + 2) :=
      sigmaPE_mul_sub_lt_of_le (b := p1 + 2) (by omega) hp12 e2
    have h3 : sigmaPE p3 e3 * (p1 + 3) < p3 ^ e3 * (p1 + 4) :=
      sigmaPE_mul_sub_lt_of_le (b := p1 + 4) (by omega) (by omega) e3
    have hm := Nat.mul_lt_mul_of_lt_of_lt h2 h3
    have hL : Y * (p1 + 1) * (p1 + 3) = (sigmaPE p2 e2 * (p1 + 1)) * (sigmaPE p3 e3 * (p1 + 3)) := by ring
    have hR : X * (p1 + 2) * (p1 + 4) = (p2 ^ e2 * (p1 + 2)) * (p3 ^ e3 * (p1 + 4)) := by ring
    omega
  dsimp only [checkOneCand] at hck
  rw [hY_eq] at hck
  have hnot_lt : ¬ X < (p1 + 2) * (p1 + 4) := by omega
  have hok_rat : (!(decide (X < Y) && decide (Y * (p1 + 1) * (p1 + 3) ≤ X * (p1 + 2) * (p1 + 4)))) = false := by
    simp [hX_lt_Y, hrat]
  have hok_mod : (Y % 3 == 0 || Y % 5 == 0 || Y % 37 == 0 || Y % 61 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨fun hm => hY_mod.1 (Nat.dvd_of_mod_eq_zero hm),
      fun hm => hY_mod.2.1 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hY_mod.2.2.1 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hY_mod.2.2.2 (Nat.dvd_of_mod_eq_zero hm)⟩
  have hok_7 : ((h == 1 && Y % 7 == 0) || (h == 7 && (S1 * Y) % 7 != 0)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    rcases hh with rfl | rfl
    · exact ⟨Or.inr (fun hm => hY7.1 rfl (Nat.dvd_of_mod_eq_zero hm)), Or.inl (by decide)⟩
    · exact ⟨Or.inl (by decide), Or.inr (Nat.mod_eq_zero_of_dvd (hY7.2 rfl))⟩
  have hok_sp : smallPrimes513.any (fun q => decide (q ≤ p1) && decide (X % q = 0)) = false := by
    rw [List.any_eq_false]
    intro q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro hq_le hq_mod
    exact not_small_dvd_prod2 (smallPrimes513_gt_one q hq) hq_le hp2_p hp3_p
      (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hq_mod)
  simp only [hnot_lt, ↓reduceIte, hok_rat, hok_mod, hok_7, hok_sp, Bool.false_eq_true] at hck
  have hX_lt_193_5 : X < 193 ^ 5 := by
    by_contra hge
    have hfl : (!(decide (X < 193 ^ 5))) = true := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hge
    rw [hfl] at hck; simp at hck
  have hok_193 : (!(decide (X < 193 ^ 5))) = false := by
    simp only [Bool.not_eq_false', decide_eq_true_eq]; exact hX_lt_193_5
  simp only [hok_193, Bool.false_eq_true, ↓reduceIte] at hck
  -- Since p2 >= 193 and p3 >= 193 and p2^e2 * p3^e3 < 193^5, we must have e2 + e3 <= 4!
  have he_sum : e2 + e3 ≤ 4 := by
    by_contra hbig
    have h5 : 5 ≤ e2 + e3 := by omega
    have hpow : 193 ^ 5 ≤ X := by
      calc 193 ^ 5 ≤ 193 ^ (e2 + e3) := Nat.pow_le_pow_right (by decide) h5
        _ = 193 ^ e2 * 193 ^ e3 := pow_add 193 e2 e3
        _ ≤ p2 ^ e2 * p3 ^ e3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e2) (Nat.pow_le_pow_left (by omega) e3)
    omega
  -- Helper: sigmaPE p 1 and sigmaPE p 3 are even for odd p; sigmaPE p 2 is odd
  have hsig_odd1 : ∀ {p : ℕ}, Odd p → 2 ∣ sigmaPE p 1 := by
    intro p ⟨k, hk⟩; rw [sigmaPE_one, hk]; exact ⟨k + 1, by ring⟩
  have hsig_odd3 : ∀ {p : ℕ}, Odd p → 2 ∣ sigmaPE p 3 := by
    intro p ⟨k, hk⟩; rw [sigmaPE_three, hk]
    exact ⟨4 * k ^ 3 + 8 * k ^ 2 + 6 * k + 2, by ring⟩
  have hsig_even2 : ∀ {p : ℕ}, Odd p → sigmaPE p 2 % 2 = 1 := by
    intro p ⟨k, hk⟩; rw [sigmaPE_two, hk]
    have : (2 * k + 1) ^ 2 + (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
    omega
  -- Split by (e2, e3) with 1 <= e2, 1 <= e3, e2 + e3 <= 4:
  -- (2,2), (2,1), (1,2), (1,1), (3,1), (1,3)
  have hcases : (e2 = 2 ∧ e3 = 2) ∨ (e2 = 2 ∧ e3 = 1) ∨ (e2 = 1 ∧ e3 = 2) ∨
      (e2 = 1 ∧ e3 = 1) ∨ (e2 = 3 ∧ e3 = 1) ∨ (e2 = 1 ∧ e3 = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (2, 2): Y is odd, X = (p2 * p3)^2 is a square!
    have hY_odd : Y % 2 = 1 := by
      dsimp only [Y]
      rw [Nat.mul_mod, hsig_even2 hp2_odd, hsig_even2 hp3_odd]
    simp only [hY_odd, beq_self_eq_true, ↓reduceIte] at hck
    exact notSqBool_sound hck (p2 * p3) (by dsimp only [X]; ring)
  · -- (2, 1): Y is even; p2^2 * p3 = X, (p2^2+p2+1)*(p3+1) = Y
    have hY_even : Y % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (hsig_odd1 hp3_odd) _)
    have hne1 : (Y % 2 == 1) = false := by simp [hY_even]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hck
    have hnr2 : noRoot2 X (Y - X) 18 (p1 + 2) 38000 = true := by
      by_cases h4 : (Y % 4 == 0) = true
      · simp only [h4, ↓reduceIte, Bool.and_eq_true] at hck; exact hck.1.1
      · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hck; exact hck
    have hp2_le : p2 ≤ 38000 := by
      by_contra hbig
      have h1 : 38000 ^ 2 * 193 ≤ p2 ^ 2 * p3 ^ 1 := by
        rw [pow_one]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
      have h2 : 193 ^ 5 < 38000 ^ 2 * 193 := by norm_num
      omega
    have hroot : p2 ^ 2 * (p2 ^ 2 + p2 + 1) + X * (p2 + 1) = p2 ^ 2 * (Y - X) := by
      have hYX : Y = X + p2 ^ 2 + p2 + 1 + (p2 + 1) * p3 := by
        dsimp only [Y, X]; rw [sigmaPE_two, sigmaPE_one, pow_one]; ring
      have hD : Y - X = p2 ^ 2 + p2 + 1 + (p2 + 1) * p3 := by omega
      rw [hD]; dsimp only [X]; rw [pow_one]; ring
    exact noRoot2_sound 18 (p1 + 2) 38000 (by omega) hnr2 p2 hp12 hp2_le hroot
  · -- (1, 2): Y is even; p3^2 * p2 = X, (p3^2+p3+1)*(p2+1) = Y
    have hY_even : Y % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (hsig_odd1 hp2_odd) _)
    have hne1 : (Y % 2 == 1) = false := by simp [hY_even]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hck
    have hnr2 : noRoot2 X (Y - X) 18 (p1 + 2) 38000 = true := by
      by_cases h4 : (Y % 4 == 0) = true
      · simp only [h4, ↓reduceIte, Bool.and_eq_true] at hck; exact hck.1.1
      · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hck; exact hck
    have hp3_le : p3 ≤ 38000 := by
      by_contra hbig
      have h1 : 193 * 38000 ^ 2 ≤ p2 ^ 1 * p3 ^ 2 := by
        rw [pow_one]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      have h2 : 193 ^ 5 < 193 * 38000 ^ 2 := by norm_num
      omega
    have hroot : p3 ^ 2 * (p3 ^ 2 + p3 + 1) + X * (p3 + 1) = p3 ^ 2 * (Y - X) := by
      have hYX : Y = X + p3 ^ 2 + p3 + 1 + (p3 + 1) * p2 := by
        dsimp only [Y, X]; rw [sigmaPE_one, sigmaPE_two, pow_one]; ring
      have hD : Y - X = p3 ^ 2 + p3 + 1 + (p3 + 1) * p2 := by omega
      rw [hD]; dsimp only [X]; rw [pow_one]; ring
    exact noRoot2_sound 18 (p1 + 2) 38000 (by omega) hnr2 p3 (by omega) hp3_le hroot
  · -- (1, 1): 4 | Y, disc = (Y - X - 1)^2 - 4*X = (p3 - p2)^2
    have h4Y : 4 ∣ Y := by
      obtain ⟨a, ha⟩ := hsig_odd1 hp2_odd
      obtain ⟨b, hb⟩ := hsig_odd1 hp3_odd
      exact ⟨a * b, by dsimp only [Y]; rw [ha, hb]; ring⟩
    have hY2 : Y % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 4) h4Y)
    have hY4 : Y % 4 = 0 := Nat.mod_eq_zero_of_dvd h4Y
    have hne1 : (Y % 2 == 1) = false := by simp [hY2]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, hY4, beq_self_eq_true, Bool.and_eq_true] at hck
    have hok11 := hck.1.2
    have hs_eq : Y - X - 1 = p2 + p3 := by
      dsimp only [Y, X]; rw [sigmaPE_one, sigmaPE_one, pow_one, pow_one]
      have : (p2 + 1) * (p3 + 1) = p2 * p3 + (p2 + p3) + 1 := by ring
      omega
    have hdisc_ge : 4 * X ≤ (Y - X - 1) * (Y - X - 1) := by
      rw [hs_eq]; dsimp only [X]; rw [pow_one, pow_one]
      have : (p2 + p3) * (p2 + p3) = 4 * (p2 * p3) + (p3 - p2) * (p3 - p2) := by
        zify [show p2 ≤ p3 by omega]; ring
      omega
    have hnot_lt_disc : ¬ (Y - X - 1) * (Y - X - 1) < 4 * X := by omega
    simp only [hnot_lt_disc, ↓reduceIte] at hok11
    have hsq : (p3 - p2) * (p3 - p2) = (Y - X - 1) * (Y - X - 1) - 4 * X := by
      rw [hs_eq]; dsimp only [X]; rw [pow_one, pow_one]
      have hge4 : 4 * (p2 * p3) ≤ (p2 + p3) * (p2 + p3) := by nlinarith
      zify [show p2 ≤ p3 by omega, hge4]; ring
    exact notSqBool_sound hok11 (p3 - p2) hsq
  · -- (3, 1): 4 | Y; p2^3 * p3 = X, (p2^3+p2^2+p2+1)*(p3+1) = Y
    have h4Y : 4 ∣ Y := by
      obtain ⟨a, ha⟩ := hsig_odd3 hp2_odd
      obtain ⟨b, hb⟩ := hsig_odd1 hp3_odd
      exact ⟨a * b, by dsimp only [Y]; rw [ha, hb]; ring⟩
    have hY2 : Y % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 4) h4Y)
    have hY4 : Y % 4 = 0 := Nat.mod_eq_zero_of_dvd h4Y
    have hne1 : (Y % 2 == 1) = false := by simp [hY2]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, hY4, beq_self_eq_true, Bool.and_eq_true] at hck
    have hnr3 := hck.2
    have hp2_le : p2 ≤ 1200 := by
      by_contra hbig
      have h1 : 1200 ^ 3 * 193 ≤ p2 ^ 3 * p3 ^ 1 := by
        rw [pow_one]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by omega)
      have h2 : 193 ^ 5 < 1200 ^ 3 * 193 := by norm_num
      omega
    have hroot : p2 ^ 3 * (p2 ^ 3 + p2 ^ 2 + p2 + 1) + X * (p2 ^ 2 + p2 + 1) = p2 ^ 3 * (Y - X) := by
      have hYX : Y = X + (p2 ^ 3 + p2 ^ 2 + p2 + 1) + (p2 ^ 2 + p2 + 1) * p3 := by
        dsimp only [Y, X]; rw [sigmaPE_three, sigmaPE_one, pow_one]; ring
      have hD : Y - X = (p2 ^ 3 + p2 ^ 2 + p2 + 1) + (p2 ^ 2 + p2 + 1) * p3 := by omega
      rw [hD]; dsimp only [X]; rw [pow_one]; ring
    exact noRoot3_sound 14 (p1 + 2) 1200 (by omega) hnr3 p2 hp12 hp2_le hroot
  · -- (1, 3): 4 | Y; p3^3 * p2 = X, (p3^3+p3^2+p3+1)*(p2+1) = Y
    have h4Y : 4 ∣ Y := by
      obtain ⟨a, ha⟩ := hsig_odd1 hp2_odd
      obtain ⟨b, hb⟩ := hsig_odd3 hp3_odd
      exact ⟨a * b, by dsimp only [Y]; rw [ha, hb]; ring⟩
    have hY2 : Y % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 4) h4Y)
    have hY4 : Y % 4 = 0 := Nat.mod_eq_zero_of_dvd h4Y
    have hne1 : (Y % 2 == 1) = false := by simp [hY2]
    simp only [hne1, Bool.false_eq_true, ↓reduceIte, hY4, beq_self_eq_true, Bool.and_eq_true] at hck
    have hnr3 := hck.2
    have hp3_le : p3 ≤ 1200 := by
      by_contra hbig
      have h1 : 193 * 1200 ^ 3 ≤ p2 ^ 1 * p3 ^ 3 := by
        rw [pow_one]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      have h2 : 193 ^ 5 < 193 * 1200 ^ 3 := by norm_num
      omega
    have hroot : p3 ^ 3 * (p3 ^ 3 + p3 ^ 2 + p3 + 1) + X * (p3 ^ 2 + p3 + 1) = p3 ^ 3 * (Y - X) := by
      have hYX : Y = X + (p3 ^ 3 + p3 ^ 2 + p3 + 1) + (p3 ^ 2 + p3 + 1) * p2 := by
        dsimp only [Y, X]; rw [sigmaPE_one, sigmaPE_three, pow_one]; ring
      have hD : Y - X = (p3 ^ 3 + p3 ^ 2 + p3 + 1) + (p3 ^ 2 + p3 + 1) * p2 := by omega
      rw [hD]; dsimp only [X]; rw [pow_one]; ring
    exact noRoot3_sound 14 (p1 + 2) 1200 (by omega) hnr3 p3 (by omega) hp3_le hroot

private def checkSplitB (b : ℕ) : Bool :=
  let M := 3 * 5 ^ b * 7 * 37 * 61
  let S := 32 * sigmaPE 5 b * 38 * 62
  (List.range 161).all fun ip =>
    let p1 := 191 + 2 * ip
    if !(notDivBySmall p1) then true
    else
      [1, 2, 3].all fun e1 =>
        let M1 := M * p1 ^ e1
        if LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) then true
        else
          let s1 := sigmaPE p1 e1
          if s1 % 3 == 0 || s1 % 5 == 0 || s1 % 37 == 0 || s1 % 61 == 0 then true
          else
            let S1 := S * s1
            let S1_2 := S1 / 2
            let g := Nat.gcd M1 S1_2
            let M' := M1 / g
            let S' := S1_2 / g
            let inv := invMod M' S'
            let maxX := (LIMIT - 1) / M1
            decide (1 < S') &&
            decide ((inv * M') % S' = 1) &&
            [1, 7].all fun h =>
              if (h == 1 && S1 % 7 == 0) || (h % g != 0) then true
              else
                let h' := h / g
                let x0 := (S' - (inv * h') % S') % S'
                checkCandLoop S' maxX (checkOneCand p1 M1 S1 h) 200 x0

private lemma checkSplitB_4_ok : checkSplitB 4 = true := by decide +kernel
private lemma checkSplitB_6_ok : checkSplitB 6 = true := by decide +kernel
private lemma checkSplitB_8_ok : checkSplitB 8 = true := by decide +kernel

private lemma checkSplitB_sound {b p1 p2 p3 e1 e2 e3 h : ℕ}
    (hb_ck : checkSplitB b = true)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3)
    (hp1_lo : 191 ≤ p1) (hp1_hi : p1 < 513)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (he1_lo : 1 ≤ e1) (he1_hi : e1 ≤ 3) (he2_pos : 0 < e2) (he3_pos : 0 < e3)
    (hh : h = 1 ∨ h = 7)
    (hsize : 3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1 * (p2 ^ e2 * p3 ^ e3) < LIMIT)
    (hs1_mod : ¬ 3 ∣ sigmaPE p1 e1 ∧ ¬ 5 ∣ sigmaPE p1 e1 ∧ ¬ 37 ∣ sigmaPE p1 e1 ∧ ¬ 61 ∣ sigmaPE p1 e1)
    (hY_mod : ¬ 3 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
      ¬ 5 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
      ¬ 37 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
      ¬ 61 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3))
    (hS7 : (h = 1 → ¬ 7 ∣ (32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * (sigmaPE p2 e2 * sigmaPE p3 e3))) ∧
      (h = 7 → 7 ∣ (32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * (sigmaPE p2 e2 * sigmaPE p3 e3))))
    (heq : 32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * (sigmaPE p2 e2 * sigmaPE p3 e3) =
      2 * (3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1 * (p2 ^ e2 * p3 ^ e3)) + 2 * h) : False := by
  set M := 3 * 5 ^ b * 7 * 37 * 61
  set S := 32 * sigmaPE 5 b * 38 * 62
  set M1 := M * p1 ^ e1
  set S1 := S * sigmaPE p1 e1
  set X := p2 ^ e2 * p3 ^ e3
  set Y := sigmaPE p2 e2 * sigmaPE p3 e3
  obtain ⟨kp, hkp⟩ := hp1_odd
  set ip := (p1 - 191) / 2
  have hip_lt : ip < 161 := by omega
  have hp1_eq : 191 + 2 * ip = p1 := by omega
  have h1 := List.all_eq_true.mp hb_ck ip (List.mem_range.mpr hip_lt)
  dsimp only at h1
  rw [hp1_eq] at h1
  have hndiv : notDivBySmall p1 = true := notDivBySmall_of_prime hp1_p hp1_lo
  simp only [hndiv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
  have he1_mem : e1 ∈ [1, 2, 3] := by interval_cases e1 <;> decide
  have h2 := List.all_eq_true.mp h1 e1 he1_mem
  have hX_ge : (p1 + 2) * (p1 + 4) ≤ X :=
    Nat.mul_le_mul (le_trans hp12 (by simpa using Nat.pow_le_pow_right hp2_p.pos he2_pos))
      (le_trans (b := p3) (by omega) (by simpa using Nat.pow_le_pow_right hp3_p.pos he3_pos))
  have hnot_big : ¬ LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) := by
    have : M1 * ((p1 + 2) * (p1 + 4)) ≤ M1 * X := Nat.mul_le_mul_left M1 hX_ge
    have : M1 * (p1 + 2) * (p1 + 4) = M1 * ((p1 + 2) * (p1 + 4)) := by ring
    omega
  have hs1_ok : (sigmaPE p1 e1 % 3 == 0 || sigmaPE p1 e1 % 5 == 0 ||
      sigmaPE p1 e1 % 37 == 0 || sigmaPE p1 e1 % 61 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨fun hm => hs1_mod.1 (Nat.dvd_of_mod_eq_zero hm),
      fun hm => hs1_mod.2.1 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hs1_mod.2.2.1 (Nat.dvd_of_mod_eq_zero hm)⟩,
      fun hm => hs1_mod.2.2.2 (Nat.dvd_of_mod_eq_zero hm)⟩
  have hnot_big' : ¬ LIMIT ≤ 3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1 * (p1 + 2) * (p1 + 4) := hnot_big
  simp only [hnot_big', ↓reduceIte, hs1_ok, Bool.false_eq_true, Bool.and_eq_true] at h2
  rcases h2 with ⟨⟨hS'_b, hinv_b⟩, hh_all⟩
  have hS1_even : S1 = 2 * (S1 / 2) := by
    have h2S : 2 ∣ S1 := ⟨16 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1, by dsimp only [S1, S]; ring⟩
    exact (Nat.mul_div_cancel' h2S).symm
  set S1_2 := S1 / 2
  set g := Nat.gcd M1 S1_2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by
    dsimp only [M1, M]; exact Nat.mul_pos (by positivity) (pow_pos hp1_p.pos e1))
  have hhalf : S1_2 * Y = M1 * X + h := by
    have : 2 * (S1_2 * Y) = 2 * (M1 * X + h) := by
      calc 2 * (S1_2 * Y) = (2 * S1_2) * Y := by ring
        _ = S1 * Y := by rw [← hS1_even]
        _ = 2 * (M1 * X) + 2 * h := heq
        _ = 2 * (M1 * X + h) := by ring
    omega
  have hg_dvd_M1 : g ∣ M1 := Nat.gcd_dvd_left M1 S1_2
  have hg_dvd_S1_2 : g ∣ S1_2 := Nat.gcd_dvd_right M1 S1_2
  have hg_dvd_h : g ∣ h := by
    have h1d : g ∣ M1 * X + h := by rw [← hhalf]; exact dvd_mul_of_dvd_left hg_dvd_S1_2 Y
    have h2d : g ∣ M1 * X := dvd_mul_of_dvd_left hg_dvd_M1 X
    exact (Nat.dvd_add_right h2d).mp h1d
  have hh_mem : h ∈ [1, 7] := by rcases hh with rfl | rfl <;> decide
  have hck_h := List.all_eq_true.mp hh_all h hh_mem
  have hnot_skip : ((h == 1 && S1 % 7 == 0) || (h % g != 0)) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    refine ⟨?_, Nat.mod_eq_zero_of_dvd hg_dvd_h⟩
    rcases hh with rfl | rfl
    · exact Or.inr (fun hm => hS7.1 rfl (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hm) Y))
    · exact Or.inl (by decide)
  dsimp only [S1, S, g, M1, M, S1_2] at hnot_skip
  change (if ((h == 1 && (32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1) % 7 == 0) ||
      (h % Nat.gcd (3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1)
        ((32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1) / 2) != 0)) then true else _) = true at hck_h
  rw [hnot_skip] at hck_h
  simp only [Bool.false_eq_true, ↓reduceIte] at hck_h
  have hred : (S1_2 / g) * Y = (M1 / g) * X + (h / g) := by
    have hmul : g * ((S1_2 / g) * Y) = g * ((M1 / g) * X + (h / g)) := by
      calc g * ((S1_2 / g) * Y) = (g * (S1_2 / g)) * Y := by ring
        _ = S1_2 * Y := by rw [Nat.mul_div_cancel' hg_dvd_S1_2]
        _ = M1 * X + h := hhalf
        _ = (g * (M1 / g)) * X + g * (h / g) := by
          rw [Nat.mul_div_cancel' hg_dvd_M1, Nat.mul_div_cancel' hg_dvd_h]
        _ = g * ((M1 / g) * X + (h / g)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  obtain ⟨k, hk⟩ := congruence_sol (of_decide_eq_true hS'_b) (of_decide_eq_true hinv_b) hred
  have hM1_pos : 0 < M1 := by
    dsimp only [M1, M]; exact Nat.mul_pos (by positivity) (pow_pos hp1_p.pos e1)
  have hmaxX : X ≤ (LIMIT - 1) / M1 := by
    rw [Nat.le_div_iff_mul_le hM1_pos]
    have : M1 * X ≤ LIMIT - 1 := by omega
    linarith
  have hone := checkCandLoop_sound (S1_2 / g) ((LIMIT - 1) / M1) (checkOneCand p1 M1 S1 h)
    200 ((S1_2 / g - invMod (M1 / g) (S1_2 / g) * (h / g) % (S1_2 / g)) % (S1_2 / g))
    hck_h k (by
      dsimp only [M1, M] at hmaxX hk ⊢
      rw [← hk]
      exact hmaxX)
  rw [← hk] at hone
  have hS1_pos : 0 < S1 := by
    dsimp only [S1, S]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (sigmaPE_pos 5 b))
      (by decide)) (by decide)) (sigmaPE_pos p1 e1)
  have hY7 : (h = 1 → ¬ 7 ∣ Y) ∧ (h = 7 → 7 ∣ S1 * Y) :=
    ⟨fun h1' hd => hS7.1 h1' (dvd_mul_of_dvd_right hd S1), hS7.2⟩
  have heq' : S1 * Y = 2 * M1 * X + 2 * h := by
    have : 2 * M1 * X = 2 * (M1 * X) := by ring
    rw [this]; exact heq
  exact checkOneCand_sound hp1_lo hp2_p hp3_p hp2_odd hp3_odd hp12 hp23 he2_pos he3_pos
    hh hS1_pos hY_mod hY7 heq' hone

/- ### Part 6: Abundancy bounds, main proof core, and OMA.solution -/

private lemma p1_lt_619 {b d f p1 p2 p3 e1 e2 e3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) <
      32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) :
    p1 < 619 := by
  by_contra hge
  have hp1_619 : 619 ≤ p1 := by omega
  have hp2_619 : 619 ≤ p2 := by omega
  have hp3_619 : 619 ≤ p3 := by omega
  have h5 : sigmaPE 5 b * 4 < 5 ^ b * 5 := sigmaPE_mul_sub_lt_of_le (b := 5) (by decide) le_rfl b
  have h37 : sigmaPE 37 d * 36 < 37 ^ d * 37 := sigmaPE_mul_sub_lt_of_le (b := 37) (by decide) le_rfl d
  have h61 : sigmaPE 61 f * 60 < 61 ^ f * 61 := sigmaPE_mul_sub_lt_of_le (b := 61) (by decide) le_rfl f
  have h1 : sigmaPE p1 e1 * 618 < p1 ^ e1 * 619 := sigmaPE_mul_sub_lt_of_le (b := 619) (by decide) hp1_619 e1
  have h2 : sigmaPE p2 e2 * 618 < p2 ^ e2 * 619 := sigmaPE_mul_sub_lt_of_le (b := 619) (by decide) hp2_619 e2
  have h3 : sigmaPE p3 e3 * 618 < p3 ^ e3 * 619 := sigmaPE_mul_sub_lt_of_le (b := 619) (by decide) hp3_619 e3
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h5 h37) h61)
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3)
  set P := 5 ^ b * 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3
  set Q := sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3
  have hA : Q * (4 * 36 * 60 * 618 ^ 3) < P * (5 * 37 * 61 * 619 ^ 3) := by
    have hL : Q * (4 * 36 * 60 * 618 ^ 3) =
        (((sigmaPE 5 b * 4) * (sigmaPE 37 d * 36)) * (sigmaPE 61 f * 60)) *
        (((sigmaPE p1 e1 * 618) * (sigmaPE p2 e2 * 618)) * (sigmaPE p3 e3 * 618)) := by dsimp only [Q]; ring
    have hR : P * (5 * 37 * 61 * 619 ^ 3) =
        (((5 ^ b * 5) * (37 ^ d * 37)) * (61 ^ f * 61)) *
        (((p1 ^ e1 * 619) * (p2 ^ e2 * 619)) * (p3 ^ e3 * 619)) := by dsimp only [P]; ring
    rw [hL, hR]; exact hm
  have hC : 32 * (5 * 37 * 61 * 619 ^ 3) ≤ 42 * (4 * 36 * 60 * 618 ^ 3) := by norm_num
  have hB : 42 * P < 32 * Q := by
    have hL : 2 * (3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) = 42 * P := by
      dsimp only [P]; ring
    have hR : 32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 =
        32 * Q := by dsimp only [Q]; ring
    rw [hL, hR] at hAb; exact hAb
  have h1' : (42 * P) * (4 * 36 * 60 * 618 ^ 3) < (32 * Q) * (4 * 36 * 60 * 618 ^ 3) :=
    Nat.mul_lt_mul_of_pos_right hB (by decide)
  have h2' : (32 * Q) * (4 * 36 * 60 * 618 ^ 3) < 32 * (P * (5 * 37 * 61 * 619 ^ 3)) := by
    rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hA (by decide)
  have h3' : 32 * (P * (5 * 37 * 61 * 619 ^ 3)) ≤ (42 * P) * (4 * 36 * 60 * 618 ^ 3) := by
    calc 32 * (P * (5 * 37 * 61 * 619 ^ 3)) = P * (32 * (5 * 37 * 61 * 619 ^ 3)) := by ring
      _ ≤ P * (42 * (4 * 36 * 60 * 618 ^ 3)) := Nat.mul_le_mul_left P hC
      _ = (42 * P) * (4 * 36 * 60 * 618 ^ 3) := by ring
  omega

private lemma p1_lt_513_of_d1_f1 {b p1 p2 p3 e1 e2 e3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) <
      32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) :
    p1 < 513 := by
  by_contra hge
  have hp1_513 : 513 ≤ p1 := by omega
  have hp2_513 : 513 ≤ p2 := by omega
  have hp3_513 : 513 ≤ p3 := by omega
  have h5 : sigmaPE 5 b * 4 < 5 ^ b * 5 := sigmaPE_mul_sub_lt_of_le (b := 5) (by decide) le_rfl b
  have h1 : sigmaPE p1 e1 * 512 < p1 ^ e1 * 513 := sigmaPE_mul_sub_lt_of_le (b := 513) (by decide) hp1_513 e1
  have h2 : sigmaPE p2 e2 * 512 < p2 ^ e2 * 513 := sigmaPE_mul_sub_lt_of_le (b := 513) (by decide) hp2_513 e2
  have h3 : sigmaPE p3 e3 * 512 < p3 ^ e3 * 513 := sigmaPE_mul_sub_lt_of_le (b := 513) (by decide) hp3_513 e3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h5 h1) (Nat.mul_lt_mul_of_lt_of_lt h2 h3)
  set P := 5 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3
  set Q := sigmaPE 5 b * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3
  have hA : Q * (4 * 512 ^ 3) < P * (5 * 513 ^ 3) := by
    have hL : Q * (4 * 512 ^ 3) =
        ((sigmaPE 5 b * 4) * (sigmaPE p1 e1 * 512)) *
        ((sigmaPE p2 e2 * 512) * (sigmaPE p3 e3 * 512)) := by dsimp only [Q]; ring
    have hR : P * (5 * 513 ^ 3) =
        ((5 ^ b * 5) * (p1 ^ e1 * 513)) *
        ((p2 ^ e2 * 513) * (p3 ^ e3 * 513)) := by dsimp only [P]; ring
    rw [hL, hR]; exact hm
  have hC : (32 * 38 * 62) * (5 * 513 ^ 3) ≤ (42 * 37 * 61) * (4 * 512 ^ 3) := by norm_num
  have hB : (42 * 37 * 61) * P < (32 * 38 * 62) * Q := by
    have hL : 2 * (3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) = (42 * 37 * 61) * P := by
      dsimp only [P]; ring
    have hR : 32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 =
        (32 * 38 * 62) * Q := by dsimp only [Q]; ring
    rw [hL, hR] at hAb; exact hAb
  have h1' : ((42 * 37 * 61) * P) * (4 * 512 ^ 3) < ((32 * 38 * 62) * Q) * (4 * 512 ^ 3) :=
    Nat.mul_lt_mul_of_pos_right hB (by decide)
  have h2' : ((32 * 38 * 62) * Q) * (4 * 512 ^ 3) < (32 * 38 * 62) * (P * (5 * 513 ^ 3)) := by
    rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hA (by decide)
  have h3' : (32 * 38 * 62) * (P * (5 * 513 ^ 3)) ≤ ((42 * 37 * 61) * P) * (4 * 512 ^ 3) := by
    calc (32 * 38 * 62) * (P * (5 * 513 ^ 3)) = P * ((32 * 38 * 62) * (5 * 513 ^ 3)) := by ring
      _ ≤ P * ((42 * 37 * 61) * (4 * 512 ^ 3)) := Nat.mul_le_mul_left P hC
      _ = ((42 * 37 * 61) * P) * (4 * 512 ^ 3) := by ring
  omega

private lemma tail5_lt_two {d f p1 p2 p3 e1 e2 e3 : ℕ}
    (hp1_lo : 191 ≤ p1) (hp2_lo : 193 ≤ p2) (hp3_lo : 197 ≤ p3) :
    sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 <
      2 * (37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) := by
  have h37 : sigmaPE 37 d * 36 < 37 ^ d * 37 := sigmaPE_mul_sub_lt_of_le (b := 37) (by decide) le_rfl d
  have h61 : sigmaPE 61 f * 60 < 61 ^ f * 61 := sigmaPE_mul_sub_lt_of_le (b := 61) (by decide) le_rfl f
  have h1 : sigmaPE p1 e1 * 190 < p1 ^ e1 * 191 := sigmaPE_mul_sub_lt_of_le (b := 191) (by decide) hp1_lo e1
  have h2 : sigmaPE p2 e2 * 192 < p2 ^ e2 * 193 := sigmaPE_mul_sub_lt_of_le (b := 193) (by decide) hp2_lo e2
  have h3 : sigmaPE p3 e3 * 196 < p3 ^ e3 * 197 := sigmaPE_mul_sub_lt_of_le (b := 197) (by decide) hp3_lo e3
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt h37 h61)
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3)
  set Q := 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3
  set sQ := sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3
  exact Nat.lt_of_mul_lt_mul_right (a := 36 * 60 * 190 * 192 * 196) (by
    have hA : sQ * (36 * 60 * 190 * 192 * 196) < Q * (37 * 61 * 191 * 193 * 197) := by
      have hL : sQ * (36 * 60 * 190 * 192 * 196) =
          ((sigmaPE 37 d * 36) * (sigmaPE 61 f * 60)) *
          (((sigmaPE p1 e1 * 190) * (sigmaPE p2 e2 * 192)) * (sigmaPE p3 e3 * 196)) := by dsimp only [sQ]; ring
      have hR : Q * (37 * 61 * 191 * 193 * 197) =
          ((37 ^ d * 37) * (61 ^ f * 61)) *
          (((p1 ^ e1 * 191) * (p2 ^ e2 * 193)) * (p3 ^ e3 * 197)) := by dsimp only [Q]; ring
      rw [hL, hR]; exact hm
    have hB : Q * (37 * 61 * 191 * 193 * 197) ≤ (2 * Q) * (36 * 60 * 190 * 192 * 196) := by
      calc Q * (37 * 61 * 191 * 193 * 197)
          ≤ Q * (2 * (36 * 60 * 190 * 192 * 196)) := Nat.mul_le_mul_left Q (by norm_num)
        _ = (2 * Q) * (36 * 60 * 190 * 192 * 196) := by ring
    exact lt_of_lt_of_le hA hB)

private lemma box_core {b d f p1 p2 p3 e1 e2 e3 n : ℕ}
    (hb_lo : 3 ≤ b) (hd_lo : 1 ≤ d) (hf_lo : 1 ≤ f)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3)
    (hp1_lo : 191 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (he1_pos : 0 < e1) (he2_pos : 0 < e2) (he3_pos : 0 < e3)
    (hn_eq : n = 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
    (hsig_eq : ∑ x ∈ n.divisors, x =
      32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3)
    (hn_lt : n < LIMIT) (hweird : n.Weird) : False := by
  have hp2_lo : 193 ≤ p2 := by omega
  have hp3_lo : 197 ≤ p3 := by
    have h195 : p3 ≠ 195 := by
      intro h; subst h
      have h3 : 3 ∣ 195 := ⟨65, rfl⟩
      rcases hp3_p.eq_one_or_self_of_dvd 3 h3 with h1 | h2 <;> omega
    obtain ⟨k3, hk3⟩ := hp3_odd
    omega
  have h5_ge : 125 ≤ 5 ^ b := by
    have := Nat.pow_le_pow_right (by decide : 0 < 5) hb_lo
    norm_num at this; exact this
  have h37_ge : 37 ≤ 37 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) hd_lo
  have h61_ge : 61 ≤ 61 ^ f := by simpa using Nat.pow_le_pow_right (by decide : 0 < 61) hf_lo
  have hp1_pow : p1 ≤ p1 ^ e1 := by simpa using Nat.pow_le_pow_right hp1_p.pos he1_pos
  have hp2_pow : p2 ≤ p2 ^ e2 := by simpa using Nat.pow_le_pow_right hp2_p.pos he2_pos
  have hp3_pow : p3 ≤ p3 ^ e3 := by simpa using Nat.pow_le_pow_right hp3_p.pos he3_pos
  have hbase_ge : 5924625 ≤ 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f := by
    have : 3 * 125 * 7 * 37 * 61 ≤ 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f := by
      have h1 : 3 * 125 * 7 ≤ 3 * 5 ^ b * 7 := by omega
      have h2 := Nat.mul_le_mul h1 h37_ge
      exact Nat.mul_le_mul h2 h61_ge
    norm_num at this; exact this
  have hn_pos : 0 < n := by
    have hle : 5924625 * 191 * 193 * 197 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge (le_trans hp1_lo hp1_pow))
        (le_trans hp2_lo hp2_pow)) (le_trans hp3_lo hp3_pow)
    exact lt_of_lt_of_le (by norm_num) hle
  have hAb_div : 2 * n < ∑ x ∈ n.divisors, x := by
    have hsplit : ∑ x ∈ n.divisors, x = (∑ x ∈ n.properDivisors, x) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
      exact add_comm _ _
    have hAb : n < ∑ x ∈ n.properDivisors, x := hweird.1
    rw [hsplit, two_mul]
    omega
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hDel_pos : 0 < Δ := by omega
  have hp1_lt : p1 < 619 := p1_lt_619 hp12 hp23 (by rwa [← hn_eq, ← hsig_eq])
  have hp2_lt : p2 < 941000 := by
    by_contra hge
    have hle : 5924625 * 191 * 941000 * 941000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge (le_trans hp1_lo hp1_pow))
        (le_trans (b := p2) (by omega) hp2_pow)) (le_trans (b := p3) (by omega) hp3_pow)
    have hbig : LIMIT ≤ 5924625 * 191 * 941000 * 941000 := by norm_num [LIMIT]
    exact absurd (lt_of_le_of_lt (le_trans hbig hle) hn_lt) (lt_irrefl _)
  have hp3_lt : p3 < 4600000000 := by
    by_contra hge
    have hle : 5924625 * 191 * 193 * 4600000000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge (le_trans hp1_lo hp1_pow))
        (le_trans hp2_lo hp2_pow)) (le_trans (b := p3) (by omega) hp3_pow)
    have hbig : LIMIT ≤ 5924625 * 191 * 193 * 4600000000 := by norm_num [LIMIT]
    exact absurd (lt_of_le_of_lt (le_trans hbig hle) hn_lt) (lt_irrefl _)
  by_cases hDel_big : 18 ≤ Δ
  · -- Lift A_b across 37^d, 61^f, p1^e1, p2^e2, p3^e3
    obtain ⟨Ab, hAb_div_b, hAb_sum_eq, hAb_ge, hAb_cov⟩ := lift5_all (b - 3)
    have hb3_eq : 3 + (b - 3) = b := by omega
    rw [hb3_eq] at hAb_div_b hAb_sum_eq
    have h37_p : Nat.Prime 37 := by decide
    have h61_p : Nat.Prime 61 := by decide
    have hndvd_b : ∀ q : ℕ, q.Prime → 7 < q → ∀ x ∈ Ab, ¬ q ∣ x := by
      intro q hqp hq7 x hx hqd
      have hdiv := dvd_trans hqd (hAb_div_b x hx).1
      rcases hqp.dvd_mul.mp hdiv with h35 | h7d
      · rcases hqp.dvd_mul.mp h35 with h3d | h5d
        · have := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 3)).mp h3d; omega
        · have := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 5)).mp (hqp.dvd_of_dvd_pow h5d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 7)).mp h7d; omega
    have hAb_cov18 : ∀ t, 18 ≤ t → t ≤ (∑ x ∈ Ab, x) - 18 → ∃ T ⊆ Ab, ∑ x ∈ T, x = t :=
      fun t ht1 ht2 => hAb_cov t (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    -- Step 1: 37^d
    obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
      cover_mul_prime_pow_sym (L := 18) (p := 37) (by decide) (by decide)
        (hndvd_b 37 h37_p (by decide)) (by omega) hAb_cov18 d
    have hS1_ge : 2367 * 38 ≤ ∑ x ∈ A1, x := by
      rw [hA1_sum]
      exact Nat.mul_le_mul hAb_ge (by
        have := sigmaPE_mono_le (p := 37) hd_lo
        rwa [sigmaPE_one] at this)
    -- Step 2: 61^f
    have hndvd_A1_61 : ∀ x ∈ A1, ¬ 61 ∣ x := by
      intro x hx hdiv
      obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el x hx
      rcases h61_p.dvd_mul.mp hdiv with hyd | h37d
      · exact hndvd_b 61 h61_p (by decide) y hy hyd
      · have := (Nat.prime_dvd_prime_iff_eq h61_p h37_p).mp (h61_p.dvd_of_dvd_pow h37d); omega
    obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
      cover_mul_prime_pow_sym (L := 18) (p := 61) (by decide) (by decide)
        hndvd_A1_61 (by omega) (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) f
    have hS2_ge : 2367 * 38 * 62 ≤ ∑ x ∈ A2, x := by
      rw [hA2_sum]
      exact Nat.mul_le_mul hS1_ge (by
        have := sigmaPE_mono_le (p := 61) hf_lo
        rwa [sigmaPE_one] at this)
    -- Step 3: p1^e1
    have hndvd_A2_p1 : ∀ x ∈ A2, ¬ p1 ∣ x := by
      intro x hx hdiv
      obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el x hx
      rcases hp1_p.dvd_mul.mp hdiv with hzd | h61d
      · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
        rcases hp1_p.dvd_mul.mp hzd with hyd | h37d
        · exact hndvd_b p1 hp1_p (by omega) y hy hyd
        · have := (Nat.prime_dvd_prime_iff_eq hp1_p h37_p).mp (hp1_p.dvd_of_dvd_pow h37d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp1_p h61_p).mp (hp1_p.dvd_of_dvd_pow h61d); omega
    obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
      cover_mul_prime_pow_sym (L := 18) (p := p1) (by decide) (by omega)
        hndvd_A2_p1 (by omega) (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) e1
    have hS3_ge : 2367 * 38 * 62 * 192 ≤ ∑ x ∈ A3, x := by
      rw [hA3_sum]
      exact Nat.mul_le_mul hS2_ge (by
        have := sigmaPE_mono_le (p := p1) he1_pos
        rw [sigmaPE_one] at this; omega)
    -- Step 4: p2^e2
    have hndvd_A3_p2 : ∀ x ∈ A3, ¬ p2 ∣ x := by
      intro x hx hdiv
      obtain ⟨w, hw, j2, _, rfl⟩ := hA3_el x hx
      rcases hp2_p.dvd_mul.mp hdiv with hwd | hp1d
      · obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el w hw
        rcases hp2_p.dvd_mul.mp hwd with hzd | h61d
        · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
          rcases hp2_p.dvd_mul.mp hzd with hyd | h37d
          · exact hndvd_b p2 hp2_p (by omega) y hy hyd
          · have := (Nat.prime_dvd_prime_iff_eq hp2_p h37_p).mp (hp2_p.dvd_of_dvd_pow h37d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp2_p h61_p).mp (hp2_p.dvd_of_dvd_pow h61d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow hp1d); omega
    obtain ⟨A4, hA4_el, hA4_sum, hA4_cov⟩ :=
      cover_mul_prime_pow_sym (L := 18) (p := p2) (by decide) (by omega)
        hndvd_A3_p2 (by omega) (fun t ht1 ht2 => hA3_cov t ht1 (by rw [← hA3_sum]; exact ht2)) e2
    have hS4_ge : 2367 * 38 * 62 * 192 * 194 ≤ ∑ x ∈ A4, x := by
      rw [hA4_sum]
      exact Nat.mul_le_mul hS3_ge (by
        have := sigmaPE_mono_le (p := p2) he2_pos
        rw [sigmaPE_one] at this; omega)
    -- Step 5: p3^e3
    have hndvd_A4_p3 : ∀ x ∈ A4, ¬ p3 ∣ x := by
      intro x hx hdiv
      obtain ⟨u, hu, j3, _, rfl⟩ := hA4_el x hx
      rcases hp3_p.dvd_mul.mp hdiv with hud | hp2d
      · obtain ⟨w, hw, j2, _, rfl⟩ := hA3_el u hu
        rcases hp3_p.dvd_mul.mp hud with hwd | hp1d
        · obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el w hw
          rcases hp3_p.dvd_mul.mp hwd with hzd | h61d
          · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
            rcases hp3_p.dvd_mul.mp hzd with hyd | h37d
            · exact hndvd_b p3 hp3_p (by omega) y hy hyd
            · have := (Nat.prime_dvd_prime_iff_eq hp3_p h37_p).mp (hp3_p.dvd_of_dvd_pow h37d); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp3_p h61_p).mp (hp3_p.dvd_of_dvd_pow h61d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow hp1d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
    obtain ⟨A5, hA5_el, hA5_sum, hA5_cov⟩ :=
      cover_mul_prime_pow_sym (L := 18) (p := p3) (by decide) (by omega)
        hndvd_A4_p3 (by omega) (fun t ht1 ht2 => hA4_cov t ht1 (by rw [← hA4_sum]; exact ht2)) e3
    have hA5_sub_n : A5 ⊆ n.properDivisors := by
      intro x hx
      obtain ⟨v, hv, j4, hj4, rfl⟩ := hA5_el x hx
      obtain ⟨u, hu, j3, hj3, rfl⟩ := hA4_el v hv
      obtain ⟨w, hw, j2, hj2, rfl⟩ := hA3_el u hu
      obtain ⟨z, hz, j1, hj1, rfl⟩ := hA2_el w hw
      obtain ⟨y, hy, j0, hj0, rfl⟩ := hA1_el z hz
      obtain ⟨hy_dvd, hy_lt⟩ := hAb_div_b y hy
      rw [Nat.mem_properDivisors, hn_eq]
      refine ⟨?_, ?_⟩
      · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul hy_dvd (Nat.pow_dvd_pow 37 hj0)) (Nat.pow_dvd_pow 61 hj1))
          (Nat.pow_dvd_pow p1 hj2)) (Nat.pow_dvd_pow p2 hj3)) (Nat.pow_dvd_pow p3 hj4)
      · have h0 : y * 37 ^ j0 < 3 * 5 ^ b * 7 * 37 ^ d := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right hy_lt (pow_pos (by decide) j0))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj0))
        have h1 : y * 37 ^ j0 * 61 ^ j1 < 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h0 (pow_pos (by decide) j1))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj1))
        have h2 : y * 37 ^ j0 * 61 ^ j1 * p1 ^ j2 < 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * p1 ^ e1 :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp1_p.pos j2))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1_p.pos hj2))
        have h3 : y * 37 ^ j0 * 61 ^ j1 * p1 ^ j2 * p2 ^ j3 <
            3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp2_p.pos j3))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hj3))
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h3 (pow_pos hp3_p.pos j4))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hj4))
    set Q := 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3
    set sQ := sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3
    have hS5_eq : (∑ x ∈ A4, x) * sigmaPE p3 e3 = (∑ x ∈ Ab, x) * sQ := by
      rw [hA4_sum, hA3_sum, hA2_sum, hA1_sum]; dsimp only [sQ]; ring
    have hsq : sQ < 2 * Q := tail5_lt_two hp1_lo hp2_lo hp3_lo
    have hm_ge : 18 ≤ 3 * 5 ^ b * 7 := by omega
    have hkey : (3 * 5 ^ b * 7) * sQ + 18 ≤ 2 * ((3 * 5 ^ b * 7) * Q) := by
      have h1 : (3 * 5 ^ b * 7) * (sQ + 1) ≤ (3 * 5 ^ b * 7) * (2 * Q) :=
        Nat.mul_le_mul_left _ hsq
      nlinarith
    have hDel_hi : Δ ≤ (∑ x ∈ A4, x) * sigmaPE p3 e3 - 18 := by
      rw [hS5_eq]
      dsimp only [Δ]
      have hsig' : ∑ x ∈ n.divisors, x = (∑ x ∈ Ab, x) * sQ + (3 * 5 ^ b * 7) * sQ := by
        rw [hsig_eq, ← add_mul, hAb_sum_eq]; dsimp only [sQ]; ring
      have hn' : n = (3 * 5 ^ b * 7) * Q := by rw [hn_eq]; dsimp only [Q]; ring
      rw [hsig', hn']
      omega
    obtain ⟨T, hT, hs⟩ := hA5_cov Δ hDel_big hDel_hi
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hA5_sub_n) hs)
  · -- Delta < 18: 4 | sigma(n) and Odd n forces Delta % 4 = 2, so Delta in {2, 6, 10, 14}
    have hn_odd : Odd n := by
      rw [hn_eq]
      have ho3 : Odd 3 := ⟨1, rfl⟩
      have ho5 : Odd (5 ^ b) := Odd.pow ⟨2, rfl⟩
      have ho7 : Odd 7 := ⟨3, rfl⟩
      have ho37 : Odd (37 ^ d) := Odd.pow ⟨18, rfl⟩
      have ho61 : Odd (61 ^ f) := Odd.pow ⟨30, rfl⟩
      exact ((((((ho3.mul ho5).mul ho7).mul ho37).mul ho61).mul (hp1_odd.pow)).mul
        (hp2_odd.pow)).mul (hp3_odd.pow)
    have h4_sig : 4 ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_eq]
      exact ⟨8 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by ring⟩
    have hDel_mod4 : Δ % 4 = 2 := by
      obtain ⟨k, hk⟩ := h4_sig
      obtain ⟨m, hm⟩ := hn_odd
      omega
    have hDel_cases : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 := by omega
    have h5_dvd_n : 5 ∣ n := by
      rw [hn_eq]
      have h5b : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5b 3) 7) _) _) _) _) _
    have h3_dvd_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 3) _) _) _) _) _) _) _
    have h7_dvd_n : 7 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl 7) _) _) _) _) _) _
    have h37_dvd_n : 37 ∣ n := by
      rw [hn_eq]
      have h37d : 37 ∣ 37 ^ d := dvd_pow_self 37 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h37d _) _) _) _) _
    have h61_dvd_n : 61 ∣ n := by
      rw [hn_eq]
      have h61f : 61 ∣ 61 ^ f := dvd_pow_self 61 (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h61f _) _) _) _
    have hn_gt_10 : 10 < n := by
      have hle : 5924625 * 191 * 193 * 197 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase_ge (le_trans hp1_lo hp1_pow))
          (le_trans hp2_lo hp2_pow)) (le_trans hp3_lo hp3_pow)
      exact lt_of_lt_of_le (by norm_num) hle
    by_cases hD6 : Δ = 6
    · have hT : ({1, 5} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_properDivisors]
        rcases hx with rfl | rfl
        · exact ⟨one_dvd n, by clear * - hn_gt_10; omega⟩
        · exact ⟨h5_dvd_n, by clear * - hn_gt_10; omega⟩
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT
        (by change ∑ d ∈ ({1, 5} : Finset ℕ), d = Δ; rw [hD6]; decide))
    by_cases hD10 : Δ = 10
    · have hT : ({3, 7} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_properDivisors]
        rcases hx with rfl | rfl
        · exact ⟨h3_dvd_n, by clear * - hn_gt_10; omega⟩
        · exact ⟨h7_dvd_n, by clear * - hn_gt_10; omega⟩
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT
        (by change ∑ d ∈ ({3, 7} : Finset ℕ), d = Δ; rw [hD10]; decide))
    -- Now Δ = 2 ∨ Δ = 14!
    have hDel_2_14 : Δ = 2 ∨ Δ = 14 := by clear * - hDel_cases hD6 hD10; omega
    set h := Δ / 2
    have hh : h = 1 ∨ h = 7 := by clear * - hDel_2_14; rcases hDel_2_14 with h2 | h14 <;> omega
    have hDel_eq : Δ = 2 * h := by clear * - hDel_2_14; rcases hDel_2_14 with h2 | h14 <;> omega
    have hsig_eq_2h : ∑ x ∈ n.divisors, x = 2 * n + 2 * h := by
      clear * - hAb_div hDel_eq; dsimp only [Δ] at hDel_eq; omega
    -- Non-divisibility of sigma(n) by 3, 5, 37, 61
    have hndvd_sig : ∀ q ∈ ([3, 5, 37, 61] : List ℕ), ¬ q ∣ ∑ x ∈ n.divisors, x := by
      intro q hq hqd
      have hqn : q ∣ n := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact h3_dvd_n
        · exact h5_dvd_n
        · exact h37_dvd_n
        · exact h61_dvd_n
      have hq2h : q ∣ 2 * h := by
        rw [hsig_eq_2h] at hqd
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hqn 2)).mp hqd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rcases hh with hh1 | hh7
      · rw [hh1] at hq2h; revert hq2h; decide
      · rw [hh7] at hq2h; revert hq2h; decide
      · rw [hh1] at hq2h; revert hq2h; decide
      · rw [hh7] at hq2h; revert hq2h; decide
      · rw [hh1] at hq2h; revert hq2h; decide
      · rw [hh7] at hq2h; revert hq2h; decide
      · rw [hh1] at hq2h; revert hq2h; decide
      · rw [hh7] at hq2h; revert hq2h; decide
    have hsig_not3 := hndvd_sig 3 (by decide)
    have hsig_not5 := hndvd_sig 5 (by decide)
    have hsig_not37 := hndvd_sig 37 (by decide)
    have hsig_not61 := hndvd_sig 61 (by decide)
    rw [hsig_eq] at hsig_not3 hsig_not5 hsig_not37 hsig_not61
    have hrem_ge : 7262011 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
      have : 191 * 193 * 197 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans hp2_lo hp2_pow))
          (le_trans hp3_lo hp3_pow)
      norm_num at this; exact this
    have hsize_bdf : 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * 7262011 < LIMIT := by
      have hle : 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * 7262011 ≤ n := by
        rw [hn_eq]
        have : 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 =
            3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) := by ring
        rw [this]
        exact Nat.mul_le_mul_left _ hrem_ge
      exact lt_of_le_of_lt hle hn_lt
    have hb_hi : b ≤ 13 := by
      by_contra hbig
      have h5 : 5 ^ 14 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) (by clear * - hbig; omega)
      have hle : 3 * 5 ^ 14 * 7 * 37 * 61 * 7262011 ≤ 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * 7262011 := by
        have h1 : 3 * 5 ^ 14 * 7 ≤ 3 * 5 ^ b * 7 := Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h37_ge) h61_ge)
      have hbig' : LIMIT ≤ 3 * 5 ^ 14 * 7 * 37 * 61 * 7262011 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hbig' hle) hsize_bdf) (lt_irrefl _)
    have hd_hi : d ≤ 5 := by
      by_contra hbig
      have h37 : 37 ^ 6 ≤ 37 ^ d := Nat.pow_le_pow_right (by decide) (by clear * - hbig; omega)
      have hle : 3 * 125 * 7 * 37 ^ 6 * 61 * 7262011 ≤ 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * 7262011 := by
        have h1 : 3 * 125 * 7 ≤ 3 * 5 ^ b * 7 := Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5_ge)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h37) h61_ge)
      have hbig' : LIMIT ≤ 3 * 125 * 7 * 37 ^ 6 * 61 * 7262011 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hbig' hle) hsize_bdf) (lt_irrefl _)
    have hf_hi : f ≤ 5 := by
      by_contra hbig
      have h61 : 61 ^ 6 ≤ 61 ^ f := Nat.pow_le_pow_right (by decide) (by clear * - hbig; omega)
      have hle : 3 * 125 * 7 * 37 * 61 ^ 6 * 7262011 ≤ 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * 7262011 := by
        have h1 : 3 * 125 * 7 ≤ 3 * 5 ^ b * 7 := Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5_ge)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h37_ge) h61)
      have hbig' : LIMIT ≤ 3 * 125 * 7 * 37 * 61 ^ 6 * 7262011 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hbig' hle) hsize_bdf) (lt_irrefl _)
    have hndvd_b_fn : ∀ {q : ℕ}, ¬ q ∣ (32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) →
        ¬ q ∣ sigmaPE 5 b := fun hnot hq =>
      hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq 32) _) _) _) _) _)
    have hndvd_d_fn : ∀ {q : ℕ}, ¬ q ∣ (32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) →
        ¬ q ∣ sigmaPE 37 d := fun hnot hq =>
      hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _) _) _) _)
    have hndvd_f_fn : ∀ {q : ℕ}, ¬ q ∣ (32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) →
        ¬ q ∣ sigmaPE 61 f := fun hnot hq =>
      hnot (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hq _) _) _) _)
    have hb_filt := bdfFilter_sound hb_lo hb_hi hd_lo hd_hi hf_lo hf_hi hsize_bdf
      (hndvd_b_fn hsig_not3) (hndvd_b_fn hsig_not5) (hndvd_b_fn hsig_not37) (hndvd_b_fn hsig_not61)
      (hndvd_d_fn hsig_not3) (hndvd_d_fn hsig_not5) (hndvd_d_fn hsig_not37) (hndvd_d_fn hsig_not61)
      (hndvd_f_fn hsig_not3) (hndvd_f_fn hsig_not5) (hndvd_f_fn hsig_not37) (hndvd_f_fn hsig_not61)
    rcases hb_filt with hzero | ⟨rfl, rfl, hb468⟩
    · refine zeroTuples_sound (X := p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
        (Y := sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) hzero hh ?_ ?_
      · have : 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) = n := by
          rw [hn_eq]; ring
        rwa [this]
      · have hL : 32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f *
            (sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) = ∑ x ∈ n.divisors, x := by
          rw [hsig_eq]; ring
        have hR : 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3) = n := by
          rw [hn_eq]; ring
        rw [hL, hR]; exact hsig_eq_2h
    · -- d = 1, f = 1, b in {4, 6, 8}
      have hs37 : sigmaPE 37 1 = 38 := rfl
      have hs61 : sigmaPE 61 1 = 62 := rfl
      have hn_d1f1 : n = 3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 := by
        rw [hn_eq, pow_one, pow_one]
      have hsig_d1f1 : ∑ x ∈ n.divisors, x =
          32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 := by
        rw [hsig_eq, hs37, hs61]
      have hp1_513 : p1 < 513 := p1_lt_513_of_d1_f1 hp12 hp23 (by rwa [← hn_d1f1, ← hsig_d1f1])
      have hb_ge4 : 4 ≤ b := by rcases hb468 with rfl | rfl | rfl <;> decide
      have he1_le3 : e1 ≤ 3 := by
        by_contra hbig
        have h5_4 : 625 ≤ 5 ^ b := by
          have := Nat.pow_le_pow_right (by decide : 0 < 5) hb_ge4
          norm_num at this; exact this
        have hp1_4 : 191 ^ 4 ≤ p1 ^ e1 :=
          le_trans (Nat.pow_le_pow_left hp1_lo 4) (Nat.pow_le_pow_right hp1_p.pos (by clear * - hbig; omega))
        have hle : 3 * 625 * 7 * 37 * 61 * 191 ^ 4 * 193 * 197 ≤ n := by
          rw [hn_d1f1]
          have h1 : 3 * 625 * 7 * 37 * 61 ≤ 3 * 5 ^ b * 7 * 37 * 61 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5_4)))
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hp1_4)
            (le_trans hp2_lo hp2_pow)) (le_trans hp3_lo hp3_pow)
        have hbig' : LIMIT ≤ 3 * 625 * 7 * 37 * 61 * 191 ^ 4 * 193 * 197 := by norm_num [LIMIT]
        exact absurd (lt_of_le_of_lt (le_trans hbig' hle) hn_lt) (lt_irrefl _)
      have hs1_mod : ¬ 3 ∣ sigmaPE p1 e1 ∧ ¬ 5 ∣ sigmaPE p1 e1 ∧ ¬ 37 ∣ sigmaPE p1 e1 ∧ ¬ 61 ∣ sigmaPE p1 e1 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hd; exact hsig_not3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
        · intro hd; exact hsig_not5 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
        · intro hd; exact hsig_not37 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
        · intro hd; exact hsig_not61 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
      have hY_mod : ¬ 3 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
          ¬ 5 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
          ¬ 37 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) ∧
          ¬ 61 ∣ (sigmaPE p2 e2 * sigmaPE p3 e3) := by
        have hrew : 32 * sigmaPE 5 b * sigmaPE 37 1 * sigmaPE 61 1 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 =
            (32 * sigmaPE 5 b * sigmaPE 37 1 * sigmaPE 61 1 * sigmaPE p1 e1) * (sigmaPE p2 e2 * sigmaPE p3 e3) := by ring
        rw [hrew] at hsig_not3 hsig_not5 hsig_not37 hsig_not61
        exact ⟨fun hd => hsig_not3 (dvd_mul_of_dvd_right hd _),
          fun hd => hsig_not5 (dvd_mul_of_dvd_right hd _),
          fun hd => hsig_not37 (dvd_mul_of_dvd_right hd _),
          fun hd => hsig_not61 (dvd_mul_of_dvd_right hd _)⟩
      have hS7 : (h = 1 → ¬ 7 ∣ (32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * (sigmaPE p2 e2 * sigmaPE p3 e3))) ∧
          (h = 7 → 7 ∣ (32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * (sigmaPE p2 e2 * sigmaPE p3 e3))) := by
        have hrew : 32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * (sigmaPE p2 e2 * sigmaPE p3 e3) =
            ∑ x ∈ n.divisors, x := by rw [hsig_d1f1]; ring
        rw [hrew, hsig_eq_2h]
        refine ⟨fun h1 hd => ?_, fun h7 => ?_⟩
        · rw [h1] at hd
          have h2d := (Nat.dvd_add_right (dvd_mul_of_dvd_right h7_dvd_n 2)).mp hd
          revert h2d; decide
        · rw [h7]
          exact dvd_add (dvd_mul_of_dvd_right h7_dvd_n 2) ⟨2, by ring⟩
      have hb_ck : checkSplitB b = true := by
        rcases hb468 with rfl | rfl | rfl
        · exact checkSplitB_4_ok
        · exact checkSplitB_6_ok
        · exact checkSplitB_8_ok
      refine checkSplitB_sound hb_ck hp1_p hp2_p hp3_p hp1_odd hp2_odd hp3_odd
        hp1_lo hp1_513 hp12 hp23 he1_pos he1_le3 he2_pos he3_pos hh ?_ hs1_mod hY_mod hS7 ?_
      · have : 3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1 * (p2 ^ e2 * p3 ^ e3) = n := by rw [hn_d1f1]; ring
        rwa [this]
      · have hL : 32 * sigmaPE 5 b * 38 * 62 * sigmaPE p1 e1 * (sigmaPE p2 e2 * sigmaPE p3 e3) =
            ∑ x ∈ n.divisors, x := by rw [hsig_d1f1]; ring
        have hR : 3 * 5 ^ b * 7 * 37 * 61 * p1 ^ e1 * (p2 ^ e2 * p3 ^ e3) = n := by rw [hn_d1f1]; ring
        rw [hL, hR]; exact hsig_eq_2h

lemma box : Closes [(3, 1, true), (5, 3, false), (7, 1, true), (37, 1, false), (61, 1, false)] 183 3 (10 ^ 21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', b⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p37', d⟩, xs4, h37, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p61', f⟩, xs5, h61, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, hb_lo, _⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h37 with ⟨_, rfl, hd_lo, _⟩
  rcases h61 with ⟨_, rfl, hf_lo, _⟩
  change 3 ≤ b at hb_lo
  change 1 ≤ d at hd_lo
  change 1 ≤ f at hf_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst he3; subst he7
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3p⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_183, _, hp1_p, hp1_odd, he1_pos,
    hp12, _, hp2_p, hp2_odd, he2_pos,
    hp23, _, hp3_p, hp3_odd, he3p_pos, _⟩
  have hp1_lo : 191 ≤ p1 := by
    by_contra hlt
    have hcases : p1 = 183 ∨ p1 = 185 ∨ p1 = 187 ∨ p1 = 189 := by
      obtain ⟨k, hk⟩ := hp1_odd; omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rcases hp1_p.eq_one_or_self_of_dvd 3 ⟨61, rfl⟩ with h | h <;> omega
    · rcases hp1_p.eq_one_or_self_of_dvd 5 ⟨37, rfl⟩ with h | h <;> omega
    · rcases hp1_p.eq_one_or_self_of_dvd 11 ⟨17, rfl⟩ with h | h <;> omega
    · rcases hp1_p.eq_one_or_self_of_dvd 3 ⟨63, rfl⟩ with h | h <;> omega
  have hn_eq : n = 3 * 5 ^ b * 7 * 37 ^ d * 61 ^ f * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, pow_one]
    ring
  have hsig_eq : ∑ x ∈ n.divisors, x =
      32 * sigmaPE 5 b * sigmaPE 37 d * sigmaPE 61 f * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 1 = 4 := rfl
    have h7s : sigmaPE 7 1 = 8 := rfl
    rw [h3s, h7s]
    ring
  exact box_core hb_lo hd_lo hf_lo hp1_p hp2_p hp3_p hp1_odd hp2_odd hp3_odd
    hp1_lo hp12 hp23 he1_pos he2_pos he3p_pos hn_eq hsig_eq hn_lt hweird

end Erdos470P37P61H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 :=
  Erdos470P37P61H2.box
