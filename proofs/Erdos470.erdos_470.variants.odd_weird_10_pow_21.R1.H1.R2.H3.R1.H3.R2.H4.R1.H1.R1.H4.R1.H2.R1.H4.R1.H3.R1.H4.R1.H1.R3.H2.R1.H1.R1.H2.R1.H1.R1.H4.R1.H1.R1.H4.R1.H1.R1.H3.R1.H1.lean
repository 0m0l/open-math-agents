import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1

/-!
Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1.H4.R1.H1.R1.H3.R1.H1:
closes [(3, 2, true), (5, 3, false), (11, 2, false), (257, 1, false)] 259 4 (10 ^ 21).

We combine kernel-verified merged-interval subset-sum coverage on the 14 valid (b, c) pairs of
proper divisors of 3^2 * 5^b * 11^c (covering [23, S - 23] and all even targets in [4, 20]),
five-step symmetric prime-power lifting across 257^d, p1^e1, p2^e2, p3^e3, p4^e4, mod-3
elimination of Delta in {2, 22} for 16 of the 17 valid (b, c, d) triples, and a pure-algebraic
AM-GM primitivity contradiction for the sole remaining triple (b, c, d) = (4, 2, 2).
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R2.H3.R1.H4.R1.H4.R1.H4.R1.H3.lean (via repo)
-- Credit: @Chokyotager

namespace Erdos470P257H1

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

private lemma sigmaPE_ge_one_add (p : ℕ) {e : ℕ} (he : 1 ≤ e) :
    p + 1 ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simp [sigmaPE, add_comm]
    | succ m ih =>
      have h := ih (by omega)
      simp only [sigmaPE] at h ⊢
      omega

private lemma sigmaPE_mul_ge_succ (p : ℕ) {e : ℕ} (he : 1 ≤ e) :
    p ^ e * (p + 1) ≤ sigmaPE p e * p := by
  cases e with
  | zero => omega
  | succ k =>
    have hge : p ^ k + p ^ (k + 1) ≤ sigmaPE p (k + 1) := by
      simp only [sigmaPE]
      cases k with
      | zero => simp [sigmaPE]
      | succ m =>
        simp only [sigmaPE]
        omega
    have hpow : (p ^ k + p ^ (k + 1)) * p = p ^ (k + 1) * (p + 1) := by
      rw [pow_succ]; ring
    calc
      p ^ (k + 1) * (p + 1) = (p ^ k + p ^ (k + 1)) * p := hpow.symm
      _ ≤ sigmaPE p (k + 1) * p := Nat.mul_le_mul_right p hge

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

/- ### Part 4: Programmatic (b, c) base divisor certificates -/

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => powList p k ++ [p ^ (k + 1)]

private def mulLists (l1 l2 : List ℕ) : List ℕ :=
  l1.flatMap fun a => l2.map fun b => a * b

private def baseBC (b c : ℕ) : List ℕ :=
  let m := 9 * 5 ^ b * 11 ^ c
  sortDesc ((mulLists [1, 3, 9] (mulLists (powList 5 b) (powList 11 c))).filter (· < m))

private def checkBC (b c : ℕ) : Bool :=
  let L := baseBC b c
  let S := L.sum
  let m := 9 * 5 ^ b * 11 ^ c
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (m % d = 0) && decide (d < m)) &&
  decide (S + m = 13 * sigmaPE 5 b * sigmaPE 11 c) &&
  decide (23 ≤ m) &&
  decide (133599 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 23) && decide (S - 23 ≤ iv.2)) &&
  [4, 6, 8, 10, 12, 14, 16, 18, 20].all (fun t =>
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def validBC : List (ℕ × ℕ) :=
  [(3, 2), (3, 3), (3, 4), (3, 5),
   (4, 2), (4, 3), (4, 4),
   (5, 2), (5, 3), (5, 4),
   (6, 2), (6, 3),
   (7, 2), (8, 2)]

private lemma ok_3_2 : checkBC 3 2 = true := by decide +kernel
private lemma ok_3_3 : checkBC 3 3 = true := by decide +kernel
private lemma ok_3_4 : checkBC 3 4 = true := by decide +kernel
private lemma ok_3_5 : checkBC 3 5 = true := by decide +kernel
private lemma ok_4_2 : checkBC 4 2 = true := by decide +kernel
private lemma ok_4_3 : checkBC 4 3 = true := by decide +kernel
private lemma ok_4_4 : checkBC 4 4 = true := by decide +kernel
private lemma ok_5_2 : checkBC 5 2 = true := by decide +kernel
private lemma ok_5_3 : checkBC 5 3 = true := by decide +kernel
private lemma ok_5_4 : checkBC 5 4 = true := by decide +kernel
private lemma ok_6_2 : checkBC 6 2 = true := by decide +kernel
private lemma ok_6_3 : checkBC 6 3 = true := by decide +kernel
private lemma ok_7_2 : checkBC 7 2 = true := by decide +kernel
private lemma ok_8_2 : checkBC 8 2 = true := by decide +kernel

private lemma all_bc_ok : validBC.all (fun p => checkBC p.1 p.2) = true := by
  simp only [validBC, List.all_cons, List.all_nil,
    ok_3_2, ok_3_3, ok_3_4, ok_3_5,
    ok_4_2, ok_4_3, ok_4_4,
    ok_5_2, ok_5_3, ok_5_4,
    ok_6_2, ok_6_3, ok_7_2, ok_8_2, Bool.and_self]

/- ### Part 5: Pure-algebraic bounds and AM-GM primitivity elimination of (4, 2, 2) -/

private lemma sigma_tail5_lt_two {d p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hp1 : 259 ≤ p1) (hp2 : 261 ≤ p2) (hp3 : 263 ≤ p3) (hp4 : 265 ≤ p4) :
    sigmaPE 257 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 <
      2 * (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
  have h0 : sigmaPE 257 d * 256 < 257 ^ d * 257 :=
    sigmaPE_mul_sub_lt_of_le (b := 257) (by decide) le_rfl d
  have h1 : sigmaPE p1 e1 * 258 < p1 ^ e1 * 259 :=
    sigmaPE_mul_sub_lt_of_le (b := 259) (by decide) hp1 e1
  have h2 : sigmaPE p2 e2 * 260 < p2 ^ e2 * 261 :=
    sigmaPE_mul_sub_lt_of_le (b := 261) (by decide) hp2 e2
  have h3 : sigmaPE p3 e3 * 262 < p3 ^ e3 * 263 :=
    sigmaPE_mul_sub_lt_of_le (b := 263) (by decide) hp3 e3
  have h4 : sigmaPE p4 e4 * 264 < p4 ^ e4 * 265 :=
    sigmaPE_mul_sub_lt_of_le (b := 265) (by decide) hp4 e4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt h0 h1) h2) h3) h4
  have hL : (sigmaPE 257 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) *
      (256 * 258 * 260 * 262 * 264) <
      (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (257 * 259 * 261 * 263 * 265) := by
    calc (sigmaPE 257 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) *
          (256 * 258 * 260 * 262 * 264)
        = ((((sigmaPE 257 d * 256) * (sigmaPE p1 e1 * 258)) * (sigmaPE p2 e2 * 260)) *
            (sigmaPE p3 e3 * 262)) * (sigmaPE p4 e4 * 264) := by ring
      _ < ((((257 ^ d * 257) * (p1 ^ e1 * 259)) * (p2 ^ e2 * 261)) *
            (p3 ^ e3 * 263)) * (p4 ^ e4 * 265) := hm
      _ = (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) *
            (257 * 259 * 261 * 263 * 265) := by ring
  have hR : (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (257 * 259 * 261 * 263 * 265) ≤
      (2 * (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)) * (256 * 258 * 260 * 262 * 264) := by
    calc (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (257 * 259 * 261 * 263 * 265)
        ≤ (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) *
            (2 * (256 * 258 * 260 * 262 * 264)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)) *
            (256 * 258 * 260 * 262 * 264) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hL hR)

private lemma am_gm_cube (a b c : ℕ) : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  zify
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℤ) ≤ b := Nat.cast_nonneg b
  have hc : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have hid : 2 * (((a : ℤ) + b + c) ^ 3 - 27 * (a * b * c)) =
      ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) +
      6 * ((a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 + (c : ℤ) * ((a : ℤ) - b) ^ 2) := by
    ring
  have h1 : (0 : ℤ) ≤ ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) :=
    mul_nonneg (by omega) (by nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)])
  have h2 : (0 : ℤ) ≤ (a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 + (c : ℤ) * ((a : ℤ) - b) ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))) (mul_nonneg hc (sq_nonneg _))
  linarith

private lemma case_4_2_2_impossible {p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hp1_pos : 0 < p1) (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hn_lt : 9 * 5 ^ 4 * 11 ^ 2 * 257 ^ 2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < LIMIT)
    (hd7_def : 13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 *
      sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 <
      2 * (9 * 5 ^ 4 * 11 ^ 2 * 257 ^ 2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)) :
    False := by
  have hp2_pos : 0 < p2 := by omega
  have hp3_pos : 0 < p3 := by omega
  have hp4_pos : 0 < p4 := by omega
  have hm_val : 9 * 5 ^ 4 * 11 ^ 2 * 257 ^ 2 = 44954600625 := by norm_num
  have hsm_val : 13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 = 89537591143 := by decide
  rw [hm_val] at hn_lt hd7_def
  rw [hsm_val] at hd7_def
  set P := p1 * p2 * p3
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hp3_pos
  have hp1_le : p1 ≤ p1 ^ e1 := by simpa using Nat.pow_le_pow_right hp1_pos he1
  have hp2_le : p2 ≤ p2 ^ e2 := by simpa using Nat.pow_le_pow_right hp2_pos he2
  have hp3_le : p3 ≤ p3 ^ e3 := by simpa using Nat.pow_le_pow_right hp3_pos he3
  have hp4_le : p4 ≤ p4 ^ e4 := by simpa using Nat.pow_le_pow_right hp4_pos he4
  have hprod4_lt : P * p4 < 22244664308 := by
    have h1 : 44954600625 * (P * p4) ≤
        44954600625 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
      have hmul : p1 * p2 * p3 * p4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_le hp2_le) hp3_le) hp4_le
      calc 44954600625 * (P * p4) = 44954600625 * (p1 * p2 * p3 * p4) := by rfl
        _ ≤ 44954600625 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_left _ hmul
        _ = 44954600625 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by ring
    have h2 : LIMIT ≤ 44954600625 * 22244664308 := by norm_num [LIMIT]
    have h3 : 44954600625 * (P * p4) < 44954600625 * 22244664308 := lt_of_le_of_lt h1 (lt_of_lt_of_le hn_lt h2)
    exact Nat.lt_of_mul_lt_mul_left h3
  have hP_lt_p4_cube : P < p4 ^ 3 := by
    have h1 : p1 * p2 < p4 * p4 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have h2 : p1 * p2 * p3 < p4 * p4 * p4 := Nat.mul_lt_mul_of_lt_of_lt h1 hp34
    simpa [P, pow_succ, pow_zero, mul_assoc] using h2
  have hP_lt : P < 58000000 := by
    by_contra hge
    have hP_ge : 58000000 ≤ P := by omega
    have hP4_lt : P ^ 4 < (P * p4) ^ 3 := by
      have h1 : P ^ 3 * P < P ^ 3 * p4 ^ 3 := Nat.mul_lt_mul_of_pos_left hP_lt_p4_cube (pow_pos hP_pos 3)
      calc P ^ 4 = P ^ 3 * P := by ring
        _ < P ^ 3 * p4 ^ 3 := h1
        _ = (P * p4) ^ 3 := by ring
    have hP4_ge : 58000000 ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hP_ge 4
    have hB3_lt : (P * p4) ^ 3 < 22244664308 ^ 3 := Nat.pow_lt_pow_left hprod4_lt (by decide)
    have hconst : 22244664308 ^ 3 ≤ 58000000 ^ 4 := by norm_num
    omega
  set Q := p1 ^ e1 * p2 ^ e2 * p3 ^ e3
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos (pow_pos hp1_pos e1) (pow_pos hp2_pos e2)) (pow_pos hp3_pos e3)
  have hs1 := sigmaPE_mul_ge_succ p1 he1
  have hs2 := sigmaPE_mul_ge_succ p2 he2
  have hs3 := sigmaPE_mul_ge_succ p3 he3
  have hsig_ge : Q * ((p1 + 1) * (p2 + 1) * (p3 + 1)) ≤
      sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * P := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hs3
    calc Q * ((p1 + 1) * (p2 + 1) * (p3 + 1))
        = (p1 ^ e1 * (p1 + 1)) * (p2 ^ e2 * (p2 + 1)) * (p3 ^ e3 * (p3 + 1)) := by dsimp only [Q]; ring
      _ ≤ (sigmaPE p1 e1 * p1) * (sigmaPE p2 e2 * p2) * (sigmaPE p3 e3 * p3) := hm
      _ = sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * P := by dsimp only [P]; ring
  set S2 := p2 * p3 + p1 * p3 + p1 * p2
  have hexp : P + S2 ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    dsimp only [P, S2]
    have : (p1 + 1) * (p2 + 1) * (p3 + 1) =
        (p1 * p2 * p3 + (p2 * p3 + p1 * p3 + p1 * p2)) + (p1 + p2 + p3 + 1) := by ring
    omega
  have hlt_QP : 89537591143 * (P + S2) * Q < 2 * 44954600625 * P * Q := by
    calc 89537591143 * (P + S2) * Q
        = 89537591143 * (Q * (P + S2)) := by ring
      _ ≤ 89537591143 * (Q * ((p1 + 1) * (p2 + 1) * (p3 + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hexp)
      _ ≤ 89537591143 * (sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * P) :=
          Nat.mul_le_mul_left _ hsig_ge
      _ = (89537591143 * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3) * P := by ring
      _ < (2 * (44954600625 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)) * P :=
          Nat.mul_lt_mul_of_pos_right hd7_def hP_pos
      _ = 2 * 44954600625 * P * Q := by dsimp only [Q]; ring
  have hlt_P : 89537591143 * (P + S2) < 2 * 44954600625 * P :=
    Nat.lt_of_mul_lt_mul_right hlt_QP
  have hS2_lt : 89537591143 * S2 < 371610107 * P := by omega
  have ham : 27 * P ^ 2 ≤ S2 ^ 3 := by
    have h := am_gm_cube (p2 * p3) (p1 * p3) (p1 * p2)
    have hprod : (p2 * p3) * (p1 * p3) * (p1 * p2) = P ^ 2 := by dsimp only [P]; ring
    rw [hprod] at h
    exact h
  have hcube_lt : (89537591143 * S2) ^ 3 < (371610107 * P) ^ 3 :=
    Nat.pow_lt_pow_left hS2_lt (by decide)
  have hfinal : 27 * 89537591143 ^ 3 * P ^ 2 < 371610107 ^ 3 * P * P ^ 2 := by
    calc 27 * 89537591143 ^ 3 * P ^ 2
        = 89537591143 ^ 3 * (27 * P ^ 2) := by ring
      _ ≤ 89537591143 ^ 3 * S2 ^ 3 := Nat.mul_le_mul_left _ ham
      _ = (89537591143 * S2) ^ 3 := by ring
      _ < (371610107 * P) ^ 3 := hcube_lt
      _ = 371610107 ^ 3 * P * P ^ 2 := by ring
  have hcancel : 27 * 89537591143 ^ 3 < 371610107 ^ 3 * P :=
    Nat.lt_of_mul_lt_mul_right hfinal
  have hbound : 371610107 ^ 3 * P < 371610107 ^ 3 * 58000000 :=
    Nat.mul_lt_mul_of_pos_left hP_lt (by decide)
  have hcontra : 371610107 ^ 3 * 58000000 ≤ 27 * 89537591143 ^ 3 := by norm_num
  omega

/- ### Part 6: Main theorem for 257 H1 -/

lemma box : Closes [(3, 2, true), (5, 3, false), (11, 2, false), (257, 1, false)] 259 4 (10 ^ 21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', b⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', c⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p257', d⟩, xs4, h257, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, hb_lo, _⟩
  rcases h11 with ⟨_, rfl, hc_lo, _⟩
  rcases h257 with ⟨_, rfl, hd_lo, _⟩
  change 3 ≤ b at hb_lo
  change 2 ≤ c at hc_lo
  change 1 ≤ d at hd_lo
  have he3 : e3 = 2 := (he3_eq rfl).symm
  subst he3
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3p⟩, _ | ⟨⟨p4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_lo, _, hp1_p, hp1_odd, he1_pos,
    hp12, _, hp2_p, hp2_odd, he2_pos,
    hp23, _, hp3_p, hp3_odd, he3p_pos,
    hp34, _, hp4_p, hp4_odd, he4_pos, _⟩
  have hp2_lo : 261 ≤ p2 := by omega
  have hp3_lo : 263 ≤ p3 := by omega
  have hp4_lo : 265 ≤ p4 := by omega
  have hn_eq : n = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ x ∈ n.divisors, x =
      13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 257 d *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p * sigmaPE p4 e4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc3 : sigmaPE 3 2 = 13 := by decide
    calc sigmaPE 3 2 * (sigmaPE 5 b * (sigmaPE 11 c * (sigmaPE 257 d *
          (sigmaPE p1 e1 * (sigmaPE p2 e2 * (sigmaPE p3 e3p * (sigmaPE p4 e4 * 1)))))))
        = sigmaPE 3 2 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 257 d *
            sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p * sigmaPE p4 e4 := by ring
      _ = 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 257 d *
            sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p * sigmaPE p4 e4 := by rw [hc3]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h5p := pow_pos (by decide : 0 < 5) b
    have h11p := pow_pos (by decide : 0 < 11) c
    have h257p := pow_pos (by decide : 0 < 257) d
    have hp1p := pow_pos hp1_p.pos e1
    have hp2p := pow_pos hp2_p.pos e2
    have hp3p := pow_pos hp3_p.pos e3p
    have hp4p := pow_pos hp4_p.pos e4
    positivity
  have hAb_div : 2 * n < ∑ x ∈ n.divisors, x := by
    have hsplit : ∑ x ∈ n.divisors, x = (∑ x ∈ n.properDivisors, x) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ x ∈ n.properDivisors, x := hweird.1
    omega
  have hb_pow : 5 ^ 3 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hb_lo
  have hc_pow : 11 ^ 2 ≤ 11 ^ c := Nat.pow_le_pow_right (by decide) hc_lo
  have hd_pow : 257 ≤ 257 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 257) hd_lo
  have hp1_pow : p1 ≤ p1 ^ e1 := by simpa using Nat.pow_le_pow_right hp1_p.pos he1_pos
  have hp2_pow : p2 ≤ p2 ^ e2 := by simpa using Nat.pow_le_pow_right hp2_p.pos he2_pos
  have hp3_pow : p3 ≤ p3 ^ e3p := by simpa using Nat.pow_le_pow_right hp3_p.pos he3p_pos
  have hp4_pow : p4 ≤ p4 ^ e4 := by simpa using Nat.pow_le_pow_right hp4_p.pos he4_pos
  -- Lower bound on the 4-prime tail product
  have htail_ge : 259 * 261 * 263 * 265 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans hp2_lo hp2_pow))
      (le_trans hp3_lo hp3_pow)) (le_trans hp4_lo hp4_pow)
  have hM0_le : 9 * 5 ^ 3 * 11 ^ 2 * 257 ≤ 9 * 5 ^ b * 11 ^ c * 257 ^ d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hb_pow) hc_pow) hd_pow
  -- Product upper bounds on p1, p2, p3, p4
  have hp1_lt : p1 < 2313 := by
    by_contra hge
    have h1 : 2313 ≤ p1 := by omega
    have h2 : 2313 ≤ p2 := by omega
    have h3 : 2313 ≤ p3 := by omega
    have h4 : 2313 ≤ p4 := by omega
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * 2313 ^ 4 ≤ n := by
      rw [hn_eq]
      have ht : 2313 ^ 4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
        calc 2313 ^ 4 = 2313 * 2313 * 2313 * 2313 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans h1 hp1_pow) (le_trans h2 hp2_pow))
                (le_trans h3 hp3_pow)) (le_trans h4 hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * 2313 ^ 4
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * 2313 ^ 4 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hp2_lt : p2 < 4797 := by
    by_contra hge
    have h2 : 4797 ≤ p2 := by omega
    have h3 : 4797 ≤ p3 := by omega
    have h4 : 4797 ≤ p4 := by omega
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 4797 ^ 3) ≤ n := by
      rw [hn_eq]
      have ht : 259 * 4797 ^ 3 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
        calc 259 * 4797 ^ 3 = 259 * 4797 * 4797 * 4797 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans h2 hp2_pow))
                (le_trans h3 hp3_pow)) (le_trans h4 hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 4797 ^ 3)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 4797 ^ 3) := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hp3_lt : p3 < 20564 := by
    by_contra hge
    have h3 : 20564 ≤ p3 := by omega
    have h4 : 20564 ≤ p4 := by omega
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 20564 ^ 2) ≤ n := by
      rw [hn_eq]
      have ht : 259 * 261 * 20564 ^ 2 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
        calc 259 * 261 * 20564 ^ 2 = 259 * 261 * 20564 * 20564 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans hp2_lo hp2_pow))
                (le_trans h3 hp3_pow)) (le_trans h4 hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 20564 ^ 2)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 20564 ^ 2) := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  have hp4_lt : p4 < 1607810 := by
    by_contra hge
    have h4 : 1607810 ≤ p4 := by omega
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 263 * 1607810) ≤ n := by
      rw [hn_eq]
      have ht : 259 * 261 * 263 * 1607810 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hp1_lo hp1_pow) (le_trans hp2_lo hp2_pow))
          (le_trans hp3_lo hp3_pow)) (le_trans h4 hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 263 * 1607810)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 * 261 * 263 * 1607810) := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  -- Bound (b, c, d) from n < 10^21
  have hbcd_lt : 9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) < LIMIT := by
    have hle : 9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) ≤ n := by
      rw [hn_eq]
      calc 9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul_left _ htail_ge
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    exact lt_of_le_of_lt hle hn_lt
  have hb_le8 : b ≤ 8 := by
    by_contra hgt
    have h1 : 5 ^ 9 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 9 * 5 ^ 9 * 11 ^ 2 * 257 * (259 * 261 * 263 * 265) ≤
        9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h1) hc_pow) hd_pow)
    have h3 : LIMIT ≤ 9 * 5 ^ 9 * 11 ^ 2 * 257 * (259 * 261 * 263 * 265) := by norm_num [LIMIT]
    omega
  have hc_le5 : c ≤ 5 := by
    by_contra hgt
    have h1 : 11 ^ 6 ≤ 11 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 9 * 5 ^ 3 * 11 ^ 6 * 257 * (259 * 261 * 263 * 265) ≤
        9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hb_pow) h1) hd_pow)
    have h3 : LIMIT ≤ 9 * 5 ^ 3 * 11 ^ 6 * 257 * (259 * 261 * 263 * 265) := by norm_num [LIMIT]
    omega
  have hd_le2 : d ≤ 2 := by
    by_contra hgt
    have h1 : 257 ^ 3 ≤ 257 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 9 * 5 ^ 3 * 11 ^ 2 * 257 ^ 3 * (259 * 261 * 263 * 265) ≤
        9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 hb_pow) hc_pow) h1)
    have h3 : LIMIT ≤ 9 * 5 ^ 3 * 11 ^ 2 * 257 ^ 3 * (259 * 261 * 263 * 265) := by norm_num [LIMIT]
    omega
  have hbc_mem : (b, c) ∈ validBC := by
    have hbc_lt : 9 * 5 ^ b * 11 ^ c * 257 * (259 * 261 * 263 * 265) < LIMIT := by
      have h1 : 9 * 5 ^ b * 11 ^ c * 257 * (259 * 261 * 263 * 265) ≤
          9 * 5 ^ b * 11 ^ c * 257 ^ d * (259 * 261 * 263 * 265) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd_pow)
      exact lt_of_le_of_lt h1 hbcd_lt
    have hb_cases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
    have hc_cases : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc_cases with rfl | rfl | rfl | rfl <;>
      (first | decide | (exfalso; norm_num [LIMIT] at hbc_lt))
  -- Prove Δ = σ(n) - 2n is even (at least one of e1, e2 is 1)
  have he12_one : e1 = 1 ∨ e2 = 1 := by
    by_contra hne
    have he1_2 : 2 ≤ e1 := by omega
    have he2_2 : 2 ≤ e2 := by omega
    have hp1_sq : 259 ^ 2 ≤ p1 ^ e1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos he1_2)
    have hp2_sq : 261 ^ 2 ≤ p2 ^ e2 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos he2_2)
    have hprod : (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 ^ 2 * 261 ^ 2 * 263 * 265) ≤ n := by
      rw [hn_eq]
      have ht : 259 ^ 2 * 261 ^ 2 * 263 * 265 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_sq hp2_sq) (le_trans hp3_lo hp3_pow))
          (le_trans hp4_lo hp4_pow)
      calc (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 ^ 2 * 261 ^ 2 * 263 * 265)
          ≤ (9 * 5 ^ b * 11 ^ c * 257 ^ d) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4) :=
            Nat.mul_le_mul hM0_le ht
        _ = 9 * 5 ^ b * 11 ^ c * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by ring
    have hbig : LIMIT ≤ (9 * 5 ^ 3 * 11 ^ 2 * 257) * (259 ^ 2 * 261 ^ 2 * 263 * 265) := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt
    omega
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hDel_pos : 0 < Δ := by dsimp only [Δ]; omega
  have hDel_even : 2 ∣ Δ := by
    have h2_sig : 2 ∣ ∑ x ∈ n.divisors, x := by
      rw [hsig_eq]
      rcases he12_one with h1 | h2
      · have h2p : 2 ∣ sigmaPE p1 e1 := by
          rw [h1]
          change 2 ∣ 1 + p1 ^ 1
          rw [pow_one]
          rcases hp1_odd with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2p _) _) _) _
      · have h2p : 2 ∣ sigmaPE p2 e2 := by
          rw [h2]
          change 2 ∣ 1 + p2 ^ 1
          rw [pow_one]
          rcases hp2_odd with ⟨k, hk⟩
          exact ⟨k + 1, by omega⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2p _) _) _
    rcases h2_sig with ⟨k, hk⟩
    exact ⟨k - n, by dsimp only [Δ]; omega⟩
  -- Unpack kernel-verified (b, c) base certificate
  have hck := List.all_eq_true.mp all_bc_ok (b, c) hbc_mem
  dsimp only [checkBC] at hck
  set L0 := baseBC b c
  set S0 := L0.sum
  set m0 := 9 * 5 ^ b * 11 ^ c with hm0_def
  set ivs0 := subsetSumIvs L0
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨hnd_b, hall_div⟩, hsig_b⟩, hm0_b⟩, hS0_b⟩, hmain_iv⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_nodupBool hnd_b
  set A0 := L0.toFinset
  have hA0_sum : ∑ x ∈ A0, x = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hvalid0 : ValidIvs A0 ivs0 := validIvs_subsetSumIvs L0 hnd
  have hA0_div : ∀ x ∈ A0, x ∣ m0 ∧ x < m0 := by
    intro x hx
    have hmem : x ∈ L0 := List.mem_toFinset.mp hx
    have hpair' := List.all_eq_true.mp hall_div x hmem
    rw [Bool.and_eq_true] at hpair'
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  have hsig_m0 : S0 + m0 = 13 * sigmaPE 5 b * sigmaPE 11 c := of_decide_eq_true hsig_b
  have hm0_ge : 23 ≤ m0 := of_decide_eq_true hm0_b
  have hS0_ge : 133599 ≤ S0 := of_decide_eq_true hS0_b
  set Q := 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4
  set sQ := sigmaPE 257 d * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p * sigmaPE p4 e4
  have hn_m0 : n = m0 * Q := by rw [hn_eq]; dsimp only [m0, Q]; ring
  have hsig_m0' : ∑ x ∈ n.divisors, x = (S0 + m0) * sQ := by
    rw [hsig_eq, ← hsig_m0]; dsimp only [sQ]; ring
  have hQ_pos : 0 < Q := by
    dsimp only [Q]
    have h0 := pow_pos (by decide : 0 < 257) d
    have h1 := pow_pos hp1_p.pos e1
    have h2 := pow_pos hp2_p.pos e2
    have h3 := pow_pos hp3_p.pos e3p
    have h4 := pow_pos hp4_p.pos e4
    positivity
  have hm0_le_n : m0 ≤ n := by rw [hn_m0]; exact Nat.le_mul_of_pos_right m0 hQ_pos
  have hm0_dvd_n : m0 ∣ n := by rw [hn_m0]; exact dvd_mul_right m0 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hx_dvd hm0_dvd_n, lt_of_lt_of_le hx_lt hm0_le_n⟩
  have hA0_cov_main : ∀ t, 23 ≤ t → t ≤ (∑ x ∈ A0, x) - 23 → ∃ T ⊆ A0, ∑ x ∈ T, x = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain_iv
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 23 := of_decide_eq_true hcond.1
    have hhi : S0 - 23 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hvalid0 iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hndvd_m0 : ∀ p, p.Prime → 257 ≤ p → ¬ p ∣ m0 := by
    intro p hp hp_ge hd
    rw [hm0_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | h11d
    · rcases hp.dvd_mul.mp h1 with h9 | h5d
      · have := Nat.le_of_dvd (by decide) h9; omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5d); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h11d); omega
  have h257_prime : Nat.Prime 257 := by norm_num
  by_cases hDel_big : 23 ≤ Δ
  · -- Lift [23, S - 23] across 257^d, p1^e1, p2^e2, p3^e3p, p4^e4
    have hndvd_A0_257 : ∀ x ∈ A0, ¬ 257 ∣ x :=
      fun x hx h => hndvd_m0 257 h257_prime le_rfl (dvd_trans h (hA0_div x hx).1)
    have hstep0 : 2 * 23 + 257 * 23 ≤ (∑ x ∈ A0, x) + 1 := by
      rw [hA0_sum]; clear * - hS0_ge; omega
    obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by decide) hndvd_A0_257 hstep0 hA0_cov_main d
    have hS1_ge : 133599 * 258 ≤ ∑ x ∈ A1, x := by
      rw [hA1_sum, hA0_sum]
      exact Nat.mul_le_mul hS0_ge (sigmaPE_ge_one_add 257 hd_lo)
    have hndvd_A1_p1 : ∀ x ∈ A1, ¬ p1 ∣ x := by
      intro x hx hdiv
      obtain ⟨y, hy, j, _, rfl⟩ := hA1_el x hx
      rcases hp1_p.dvd_mul.mp hdiv with hyd | h257d
      · exact hndvd_m0 p1 hp1_p (by omega) (dvd_trans hyd (hA0_div y hy).1)
      · have := (Nat.prime_dvd_prime_iff_eq hp1_p h257_prime).mp (hp1_p.dvd_of_dvd_pow h257d); omega
    have hstep1 : 2 * 23 + p1 * 23 ≤ (∑ x ∈ A1, x) + 1 := by
      clear * - hp1_lt hS1_ge; omega
    obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp1_lo; omega) hndvd_A1_p1 hstep1
        (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) e1
    have hS2_ge : 133599 * 258 * 260 ≤ ∑ x ∈ A2, x := by
      rw [hA2_sum]
      have hs : 260 ≤ sigmaPE p1 e1 := le_trans (by omega) (sigmaPE_ge_one_add p1 he1_pos)
      exact Nat.mul_le_mul hS1_ge hs
    have hndvd_A2_p2 : ∀ x ∈ A2, ¬ p2 ∣ x := by
      intro x hx hdiv
      obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el x hx
      rcases hp2_p.dvd_mul.mp hdiv with hzd | hp1d
      · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
        rcases hp2_p.dvd_mul.mp hzd with hyd | h257d
        · exact hndvd_m0 p2 hp2_p (by omega) (dvd_trans hyd (hA0_div y hy).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp2_p h257_prime).mp (hp2_p.dvd_of_dvd_pow h257d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow hp1d); omega
    have hstep2 : 2 * 23 + p2 * 23 ≤ (∑ x ∈ A2, x) + 1 := by
      clear * - hp2_lt hS2_ge; omega
    obtain ⟨A3, hA3_el, hA3_sum, hA3_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp2_lo; omega) hndvd_A2_p2 hstep2
        (fun t ht1 ht2 => hA2_cov t ht1 (by rw [← hA2_sum]; exact ht2)) e2
    have hS3_ge : 133599 * 258 * 260 * 262 ≤ ∑ x ∈ A3, x := by
      rw [hA3_sum]
      have hs : 262 ≤ sigmaPE p2 e2 := le_trans (by omega) (sigmaPE_ge_one_add p2 he2_pos)
      exact Nat.mul_le_mul hS2_ge hs
    have hndvd_A3_p3 : ∀ x ∈ A3, ¬ p3 ∣ x := by
      intro x hx hdiv
      obtain ⟨w, hw, j2, _, rfl⟩ := hA3_el x hx
      rcases hp3_p.dvd_mul.mp hdiv with hwd | hp2d
      · obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el w hw
        rcases hp3_p.dvd_mul.mp hwd with hzd | hp1d
        · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
          rcases hp3_p.dvd_mul.mp hzd with hyd | h257d
          · exact hndvd_m0 p3 hp3_p (by omega) (dvd_trans hyd (hA0_div y hy).1)
          · have := (Nat.prime_dvd_prime_iff_eq hp3_p h257_prime).mp (hp3_p.dvd_of_dvd_pow h257d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow hp1d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
    have hstep3 : 2 * 23 + p3 * 23 ≤ (∑ x ∈ A3, x) + 1 := by
      clear * - hp3_lt hS3_ge; omega
    obtain ⟨A4, hA4_el, hA4_sum, hA4_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp3_lo; omega) hndvd_A3_p3 hstep3
        (fun t ht1 ht2 => hA3_cov t ht1 (by rw [← hA3_sum]; exact ht2)) e3p
    have hS4_ge : 133599 * 258 * 260 * 262 * 264 ≤ ∑ x ∈ A4, x := by
      rw [hA4_sum]
      have hs : 264 ≤ sigmaPE p3 e3p := le_trans (by omega) (sigmaPE_ge_one_add p3 he3p_pos)
      exact Nat.mul_le_mul hS3_ge hs
    have hndvd_A4_p4 : ∀ x ∈ A4, ¬ p4 ∣ x := by
      intro x hx hdiv
      obtain ⟨v, hv, j3, _, rfl⟩ := hA4_el x hx
      rcases hp4_p.dvd_mul.mp hdiv with hvd | hp3d
      · obtain ⟨w, hw, j2, _, rfl⟩ := hA3_el v hv
        rcases hp4_p.dvd_mul.mp hvd with hwd | hp2d
        · obtain ⟨z, hz, j1, _, rfl⟩ := hA2_el w hw
          rcases hp4_p.dvd_mul.mp hwd with hzd | hp1d
          · obtain ⟨y, hy, j0, _, rfl⟩ := hA1_el z hz
            rcases hp4_p.dvd_mul.mp hzd with hyd | h257d
            · exact hndvd_m0 p4 hp4_p (by omega) (dvd_trans hyd (hA0_div y hy).1)
            · have := (Nat.prime_dvd_prime_iff_eq hp4_p h257_prime).mp (hp4_p.dvd_of_dvd_pow h257d); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp (hp4_p.dvd_of_dvd_pow hp1d); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
    have hstep4 : 2 * 23 + p4 * 23 ≤ (∑ x ∈ A4, x) + 1 := by
      clear * - hp4_lt hS4_ge; omega
    obtain ⟨A5, hA5_el, hA5_sum, hA5_cov⟩ :=
      cover_mul_prime_pow_sym (by decide) (by clear * - hp4_lo; omega) hndvd_A4_p4 hstep4
        (fun t ht1 ht2 => hA4_cov t ht1 (by rw [← hA4_sum]; exact ht2)) e4
    have hA5_sub_n : A5 ⊆ n.properDivisors := by
      intro x hx
      obtain ⟨v, hv, j4, hj4, rfl⟩ := hA5_el x hx
      obtain ⟨w, hw, j3, hj3, rfl⟩ := hA4_el v hv
      obtain ⟨z, hz, j2, hj2, rfl⟩ := hA3_el w hw
      obtain ⟨u, hu, j1, hj1, rfl⟩ := hA2_el z hz
      obtain ⟨y, hy, j0, hj0, rfl⟩ := hA1_el u hu
      obtain ⟨hy_dvd, hy_lt⟩ := hA0_div y hy
      rw [Nat.mem_properDivisors]
      have hn_exp : n = m0 * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p * p4 ^ e4 := by
        rw [hn_m0]; dsimp only [Q]; ring
      refine ⟨?_, ?_⟩
      · rw [hn_exp]
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
          (Nat.mul_dvd_mul hy_dvd (Nat.pow_dvd_pow 257 hj0)) (Nat.pow_dvd_pow p1 hj1))
          (Nat.pow_dvd_pow p2 hj2)) (Nat.pow_dvd_pow p3 hj3)) (Nat.pow_dvd_pow p4 hj4)
      · rw [hn_exp]
        have h0 : y * 257 ^ j0 < m0 * 257 ^ d := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right hy_lt (pow_pos (by decide) j0))
          (Nat.mul_le_mul_left m0 (Nat.pow_le_pow_right (by decide) hj0))
        have h1 : y * 257 ^ j0 * p1 ^ j1 < m0 * 257 ^ d * p1 ^ e1 := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h0 (pow_pos hp1_p.pos j1))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp1_p.pos hj1))
        have h2 : y * 257 ^ j0 * p1 ^ j1 * p2 ^ j2 < m0 * 257 ^ d * p1 ^ e1 * p2 ^ e2 := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp2_p.pos j2))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hj2))
        have h3 : y * 257 ^ j0 * p1 ^ j1 * p2 ^ j2 * p3 ^ j3 <
            m0 * 257 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p := lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h2 (pow_pos hp3_p.pos j3))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hj3))
        exact lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right h3 (pow_pos hp4_p.pos j4))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp4_p.pos hj4))
    have hS5_eq : (∑ x ∈ A4, x) * sigmaPE p4 e4 = S0 * sQ := by
      rw [hA4_sum, hA3_sum, hA2_sum, hA1_sum, hA0_sum]; dsimp only [sQ]; ring
    have hsq : sQ < 2 * Q := sigma_tail5_lt_two hp1_lo hp2_lo hp3_lo hp4_lo
    have hkey : m0 * sQ + m0 ≤ 2 * (m0 * Q) := by
      have h := Nat.mul_le_mul_left m0 (show sQ + 1 ≤ 2 * Q from hsq)
      calc m0 * sQ + m0 = m0 * (sQ + 1) := by ring
        _ ≤ m0 * (2 * Q) := h
        _ = 2 * (m0 * Q) := by ring
    have hsplitS : (S0 + m0) * sQ = S0 * sQ + m0 * sQ := by ring
    have hDel_hi : Δ ≤ (∑ x ∈ A4, x) * sigmaPE p4 e4 - 23 := by
      rw [hS5_eq]
      dsimp only [Δ]
      rw [hsig_m0', hsplitS, hn_m0]
      clear * - hkey hm0_ge
      omega
    obtain ⟨T, hT, hs⟩ := hA5_cov Δ hDel_big hDel_hi
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hA5_sub_n) hs)
  · -- Δ < 23 and Δ is positive even: either Δ ∈ [4, 6, ..., 20] (covered by A0) or Δ ∈ {2, 22}
    by_cases hDel_2_22 : Δ = 2 ∨ Δ = 22
    · -- Eliminate Δ ∈ {2, 22}: since 3 ∣ n and ¬(3 ∣ Δ), we have ¬(3 ∣ σ(n))
      have h3_n : 3 ∣ n := by
        rw [hn_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _) _) _) _
      have hnot3_sig : ¬ (3 ∣ ∑ x ∈ n.divisors, x) := by
        intro h3s
        rcases h3_n with ⟨u, hu⟩
        rcases h3s with ⟨v, hv⟩
        have hEq : Δ + 2 * (3 * u) = 3 * v := by dsimp only [Δ]; omega
        rcases hDel_2_22 with h2 | h22 <;> omega
      have hnot3_5 : sigmaPE 5 b % 3 ≠ 0 := by
        intro h0
        apply hnot3_sig
        rw [hsig_eq]
        have h3_5 : 3 ∣ sigmaPE 5 b := Nat.dvd_of_mod_eq_zero h0
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right h3_5 _) _) _) _) _) _) _
      have hnot3_257 : sigmaPE 257 d % 3 ≠ 0 := by
        intro h0
        apply hnot3_sig
        rw [hsig_eq]
        have h3_257 : 3 ∣ sigmaPE 257 d := Nat.dvd_of_mod_eq_zero h0
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3_257 _) _) _) _) _
      -- Check all valid (b, c, d): only (4, 2, 2) survives mod 3
      have h422 : b = 4 ∧ c = 2 ∧ d = 2 := by
        have hb_cases : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
        have hc_cases : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
        have hd_cases : d = 1 ∨ d = 2 := by omega
        rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hc_cases with rfl | rfl | rfl | rfl <;>
          rcases hd_cases with rfl | rfl <;>
          first
          | exact ⟨rfl, rfl, rfl⟩
          | exact absurd (by decide : sigmaPE 5 _ % 3 = 0) hnot3_5
          | exact absurd (by decide : sigmaPE 257 _ % 3 = 0) hnot3_257
          | (exfalso; norm_num [LIMIT] at hbcd_lt)
      rcases h422 with ⟨rfl, rfl, rfl⟩
      -- Pure-algebraic AM-GM primitivity contradiction on d7 = n / p4^e4
      set l7 : List (ℕ × ℕ) := [(3, 2), (5, 4), (11, 2), (257, 2), (p1, e1), (p2, e2), (p3, e3p)]
      set d7 := (l7.map fun (p, e) => p ^ e).prod
      have hd7_eq : d7 = 9 * 5 ^ 4 * 11 ^ 2 * 257 ^ 2 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3p := by
        dsimp only [d7, l7]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        ring
      have hd7_pos : 0 < d7 := by
        rw [hd7_eq]
        have h1 := pow_pos hp1_p.pos e1
        have h2 := pow_pos hp2_p.pos e2
        have h3 := pow_pos hp3_p.pos e3p
        positivity
      have hd7_mem : d7 ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors]
        refine ⟨⟨p4 ^ e4, by rw [hn_eq, hd7_eq]⟩, ?_⟩
        rw [hn_eq, ← hd7_eq]
        have hp4_gt1 : 1 < p4 ^ e4 := lt_of_lt_of_le (by omega) hp4_pow
        exact lt_mul_of_one_lt_right hd7_pos hp4_gt1
      have hd7_def_prop : d7.Deficient := hPrim d7 hd7_mem
      have hd7_sig_lt : ∑ x ∈ d7.divisors, x < 2 * d7 := by
        have hsplit : ∑ x ∈ d7.divisors, x = (∑ x ∈ d7.properDivisors, x) + d7 := by
          rw [← Nat.insert_self_properDivisors hd7_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
          omega
        have hdef : ∑ x ∈ d7.properDivisors, x < d7 := hd7_def_prop
        omega
      have hl7_primes : ∀ x ∈ l7, x.1.Prime := by
        intro x hx
        exact hprimes x (by
          simp only [l7, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      have hl7_pw : l7.Pairwise (fun x y => x.1 < y.1) := by
        clear * - hp1_lo hp12 hp23
        simp only [l7, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
        repeat' (first | constructor | omega)
      have hd7_sig_eq : ∑ x ∈ d7.divisors, x =
          13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 *
            sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p := by
        have h := sum_divisors_eq_prod_sigmaPE l7 hl7_primes hl7_pw
        dsimp only [d7]
        rw [h]
        simp only [l7, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
        have hc3 : sigmaPE 3 2 = 13 := by decide
        calc sigmaPE 3 2 * (sigmaPE 5 4 * (sigmaPE 11 2 * (sigmaPE 257 2 *
              (sigmaPE p1 e1 * (sigmaPE p2 e2 * (sigmaPE p3 e3p * 1))))))
            = sigmaPE 3 2 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 *
                sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p := by ring
          _ = 13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 257 2 *
                sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3p := by rw [hc3]
      rw [hd7_sig_eq, hd7_eq] at hd7_sig_lt
      rw [hn_eq] at hn_lt
      exact case_4_2_2_impossible hp1_p.pos (by omega) (by omega) (by omega)
        he1_pos he2_pos he3p_pos he4_pos hn_lt hd7_sig_lt
    · -- Δ ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20]
      have hDel_mem : Δ ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20] := by
        rcases hDel_even with ⟨k, hk⟩
        have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
        rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hk]; decide)
      have hck_t := List.all_eq_true.mp hsmall_all Δ hDel_mem
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hck_t
      rw [Bool.and_eq_true] at hcond
      obtain ⟨T, hT, hs⟩ := hvalid0 iv hiv Δ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hA0_sub_n) hs)

end Erdos470P257H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 :=
  Erdos470P257H1.box
