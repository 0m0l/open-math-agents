import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.
Single bounded closes clause [(3, 2, true), (5, 2, false), (37, 1, false), (41, 1, false), (43, 1, false)] 45 3 (10^21).
Base M0 = 3^2 * 5^2 * 37 * 41 * 43 = 14676975 has 71 proper divisors covering [37, 13623260] (ratio > 0.92) and all < 37 except {2, 7, 11, 22, 36}.
Lifts [37, U] (preserving 100 * U >= 92 * M) across arbitrary e5 >= 2, e37 >= 1, e41 >= 1, e43 >= 1 via scaled divisor blocks D5p/D37p/D41p/D43p,
then across p1^a1, p2^a2 via covers1_mul_prime_pow. Closes Delta >= 37 directly via covers1_mul_prime_pow when 37*(p3+1) <= U2+1 (including all a3 >= 2),
and via a large-p3 closer (a3 = 1, D = 2*m2 - sigma(m2) >= 2, p3 < 0.75*m2, shifting by T1.image (* p3) with T1 subset A0) otherwise.
Eliminates odd Delta in {7, 11} by parity of sigma(n), Delta = 36 via 6 exponent patterns over primes < 169 (189 tuples),
and Delta in {2, 22} via mod 3/5/37/41/43 constraints, primitive abundance hPrim on m2 and m2*p3, and 8 kernel-verified certificates (239 m2 nodes).
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R1.H4.R1.H3.lean (via repo)
-/



namespace Erdos470Boxes37H2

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


namespace Box37H2

private def ascB : List ℕ → Bool
  | x :: y :: ys => decide (x < y) && ascB (y :: ys)
  | _ => true

private lemma ascB_lt : ∀ {x : ℕ} {l : List ℕ}, ascB (x :: l) = true → ∀ z ∈ l, x < z
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [ascB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans h.1 (ascB_lt h.2 z hz)

private lemma ascB_tail : ∀ {x : ℕ} {l : List ℕ}, ascB (x :: l) = true → ascB l = true
  | _, [], _ => rfl
  | _, _ :: _, h => (Bool.and_eq_true _ _ ▸ h).2

private lemma nodup_of_ascB : ∀ {l : List ℕ}, ascB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (ascB_lt h x hx), ?_⟩
    exact nodup_of_ascB (ascB_tail h)

-- One-sided coverage [37, U]
private def Covers1 (A : Finset ℕ) (U : ℕ) : Prop :=
  ∀ t, 37 ≤ t → t ≤ U → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def gapRun37 : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + 37 ≤ U + 1) && gapRun37 (U + x) V xs

private lemma covers1_gapRun37 : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ),
    Covers1 S0 U → l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun37 U V l = true →
    Covers1 (S0 ∪ l.toFinset) V
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun37, decide_eq_true_eq] at hg
    intro t h1 h2
    obtain ⟨Q, hQ, hs⟩ := h t h1 (le_trans h2 hg)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun37, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hx0 : x ∉ S0 := hdis x List.mem_cons_self
    have hstep : Covers1 (insert x S0) (U + x) := by
      intro t h1 h2
      by_cases htU : t ≤ U
      · obtain ⟨Q, hQ, hs⟩ := h t h1 htU
        exact ⟨Q, hQ.trans (Finset.subset_insert _ _), hs⟩
      · obtain ⟨Q, hQ, hs⟩ := h (t - x) (by omega) (by omega)
        have hxQ : x ∉ Q := fun hm => hx0 (hQ hm)
        refine ⟨insert x Q, Finset.insert_subset_insert _ hQ, ?_⟩
        rw [Finset.sum_insert hxQ, hs]; omega
    have hdis' : ∀ y ∈ xs, y ∉ insert x S0 := by
      intro y hy hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hx hy
      · exact hdis y (List.mem_cons_of_mem _ hy) hm
    have hv := covers1_gapRun37 xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2
    intro t h1 h2
    obtain ⟨Q, hQ, hs⟩ := hv t h1 h2
    refine ⟨Q, hQ.trans ?_, hs⟩
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hy ⊢
    tauto

private def gapRunScaled (c : ℕ) : ℕ → ℕ → List ℕ → Bool
  | u, v, [] => decide (v ≤ u)
  | u, v, x :: xs => decide (x + c ≤ u) && gapRunScaled c (u + x) v xs

private lemma gapRun37_of_scaled (c k : ℕ) (hck : 37 ≤ c * k) :
    ∀ (l : List ℕ) (u v : ℕ), gapRunScaled c u v l = true →
    gapRun37 (u * k) (v * k) (l.map (· * k)) = true
  | [], u, v, h => by
    simp only [gapRunScaled, decide_eq_true_eq] at h
    simp only [List.map_nil, gapRun37, decide_eq_true_eq]
    exact Nat.mul_le_mul_right k h
  | x :: xs, u, v, h => by
    simp only [gapRunScaled, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, gapRun37, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · have h1 : x * k + c * k ≤ u * k := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right k h.1
      omega
    · have h2 := gapRun37_of_scaled c k hck xs (u + x) v h.2
      rw [Nat.add_mul] at h2
      exact h2

private lemma covers1_mono {A : Finset ℕ} {U V : ℕ} (h : Covers1 A U) (hVU : V ≤ U) :
    Covers1 A V := fun t h1 h2 => h t h1 (le_trans h2 hVU)

private lemma covers1_mul_prime_pow {M U p : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ M.properDivisors) (_hM_pos : 0 < M)
    (hp : p.Prime) (hp_ndvd : ¬ p ∣ M)
    (hstep : 37 * (p + 1) ≤ U + 1) (hcov : Covers1 A U) :
    ∀ a : ℕ, 1 ≤ a → ∃ A' ⊆ (M * p ^ a).properDivisors, Covers1 A' (U * p ^ a) := by
  have hp_pos : 0 < p := hp.pos
  have hA_ndvd : ∀ x ∈ A, ¬ p ∣ x := fun x hx hpx =>
    hp_ndvd (dvd_trans hpx (Nat.mem_properDivisors.mp (hA_sub hx)).1)
  suffices hgen : ∀ k : ℕ, ∃ B ⊆ (M * p ^ k).properDivisors, Covers1 B (U * p ^ k) by
    intro a _; exact hgen a
  intro k
  induction k with
  | zero => exact ⟨A, by simpa using hA_sub, by simpa using hcov⟩
  | succ k ih =>
    obtain ⟨B, hB_sub, hB_cov⟩ := ih
    refine ⟨A ∪ B.image (· * p), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hA | hB
      · have h1 := Nat.mem_properDivisors.mp (hA_sub hA)
        rw [Nat.mem_properDivisors]
        refine ⟨dvd_mul_of_dvd_left h1.1 _, ?_⟩
        exact lt_of_lt_of_le h1.2 (Nat.le_mul_of_pos_right M (pow_pos hp_pos _))
      · rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
        have h1 := Nat.mem_properDivisors.mp (hB_sub hy)
        rw [Nat.mem_properDivisors, pow_succ, ← mul_assoc]
        exact ⟨Nat.mul_dvd_mul_right h1.1 p, Nat.mul_lt_mul_of_pos_right h1.2 hp_pos⟩
    · intro t ht1 ht2
      by_cases htU : t ≤ U
      · obtain ⟨T0, hT0, hs0⟩ := hcov t ht1 htU
        exact ⟨T0, hT0.trans Finset.subset_union_left, hs0⟩
      · set q := (t - 37) / p
        set r := 37 + (t - 37) % p
        have hr_lo : 37 ≤ r := by dsimp only [r]; omega
        have hr_hi : r ≤ U := by
          have hmod : (t - 37) % p < p := Nat.mod_lt _ hp_pos
          dsimp only [r]; omega
        have hq_lo : 37 ≤ q := by
          have : 37 * p ≤ t - 37 := by omega
          exact (Nat.le_div_iff_mul_le hp_pos).mpr this
        have hq_hi : q ≤ U * p ^ k := by
          have h1 : t - 37 < (U * p ^ k) * p := by
            rw [pow_succ, ← mul_assoc] at ht2; omega
          have h2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] : t - 37 < p * (U * p ^ k))
          omega
        obtain ⟨T0, hT0, hs0⟩ := hcov r hr_lo hr_hi
        obtain ⟨T1, hT1, hs1⟩ := hB_cov q hq_lo hq_hi
        have hdisj : Disjoint T0 (T1.image (· * p)) := by
          rw [Finset.disjoint_left]
          intro x hx0 hx1
          rcases Finset.mem_image.mp hx1 with ⟨y, _, rfl⟩
          exact hA_ndvd (y * p) (hT0 hx0) (dvd_mul_left p y)
        refine ⟨T0 ∪ T1.image (· * p),
          Finset.union_subset (hT0.trans Finset.subset_union_left)
            ((Finset.image_subset_image hT1).trans Finset.subset_union_right), ?_⟩
        rw [Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp_pos h),
          ← Finset.sum_mul, hs0, hs1]
        have hdm : ((t - 37) / p) * p + (t - 37) % p = t - 37 := by
          rw [mul_comm]; exact Nat.div_add_mod (t - 37) p
        dsimp only [r, q]; omega

-- Base M0 = 3^2 * 5^2 * 37 * 41 * 43 = 14676975
private def mergeAsc : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x ≤ y then x :: mergeAsc xs (y :: ys)
    else y :: mergeAsc (x :: xs) ys
termination_by xs ys => xs.length + ys.length

private def mulPowAsc (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | k + 1 => mergeAsc (mulPowAsc p L k) (L.map (fun d => d * p ^ (k + 1)))

private def divsM0 : List ℕ :=
  (mulPowAsc 43 (mulPowAsc 41 (mulPowAsc 37 (mulPowAsc 5 [1, 3, 9] 2) 1) 1) 1).filter (fun d => decide (d < 14676975))

private def checkBaseM0 : Bool :=
  let ds := divsM0
  let lo := ds.filter (fun d => decide (d ≤ 200))
  let hi := ds.filter (fun d => !decide (d ≤ 200))
  let ivs := subsetSumIvs lo.reverse
  let U := lo.sum - 37
  ascB ds &&
  ds.all (fun d => decide (14676975 % d = 0) && decide (d < 14676975)) &&
  decide (37 ≤ U) &&
  ivs.any (fun iv => decide (iv.1 ≤ 37) && decide (U ≤ iv.2)) &&
  gapRun37 U 13623260 hi &&
  (List.range 37).all (fun t =>
    decide (t = 2) || decide (t = 7) || decide (t = 11) || decide (t = 22) || decide (t = 36) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma baseM0_ok : checkBaseM0 = true := by decide +kernel

private def D5p  : List ℕ := [1, 3, 9, 37, 41, 43, 111, 123, 129, 333, 369, 387, 1517, 1591, 1763, 4551, 4773, 5289, 13653, 14319, 15867, 65231, 195693]
private def seq5  : List ℕ := D5p.map (5 * ·) ++ [587079]
private def D37p : List ℕ := [1, 3, 5, 9, 15, 25, 41, 43, 45, 75, 123, 129, 205, 215, 225, 369, 387, 615, 645, 1025, 1075, 1763, 1845, 1935, 3075, 3225, 5289, 8815, 9225, 9675, 15867, 26445, 44075, 79335, 132225]
private def seq37 : List ℕ := D37p.map (37 * ·) ++ [396675]
private def D41p : List ℕ := [1, 3, 5, 9, 15, 25, 37, 43, 45, 75, 111, 129, 185, 215, 225, 333, 387, 555, 645, 925, 1075, 1591, 1665, 1935, 2775, 3225, 4773, 7955, 8325, 9675, 14319, 23865, 39775, 71595, 119325]
private def seq41 : List ℕ := D41p.map (41 * ·) ++ [357975]
private def D43p : List ℕ := [1, 3, 5, 9, 15, 25, 37, 41, 45, 75, 111, 123, 185, 205, 225, 333, 369, 555, 615, 925, 1025, 1517, 1665, 1845, 2775, 3075, 4551, 7585, 8325, 9225, 13653, 22755, 37925, 68265, 113775]
private def seq43 : List ℕ := D43p.map (43 * ·) ++ [341325]

private lemma seq5_props :
    seq5.Nodup ∧ (∀ d ∈ D5p, d ∣ 587079 ∧ d < 587079) ∧
    gapRunScaled 2 540112 2756356 seq5 = true := by decide +kernel

private lemma seq37_props :
    seq37.Nodup ∧ (∀ d ∈ D37p, d ∣ 396675 ∧ d < 396675) ∧
    gapRunScaled 1 364941 13640169 seq37 = true := by decide +kernel

private lemma seq41_props :
    seq41.Nodup ∧ (∀ d ∈ D41p, d ∣ 357975 ∧ d < 357975) ∧
    gapRunScaled 1 329337 13636793 seq41 = true := by decide +kernel

private lemma seq43_props :
    seq43.Nodup ∧ (∀ d ∈ D43p, d ∣ 341325 ∧ d < 341325) ∧
    gapRunScaled 1 314019 13635453 seq43 = true := by decide +kernel

private lemma baseM0_covers :
    ∃ A0 ⊆ (14676975 : ℕ).properDivisors,
      Covers1 A0 13623260 ∧
      (∀ t < 37, t ≠ 2 → t ≠ 7 → t ≠ 11 → t ≠ 22 → t ≠ 36 → ∃ T ⊆ A0, ∑ d ∈ T, d = t) := by
  have hck := baseM0_ok
  dsimp only [checkBaseM0] at hck
  set L0 := divsM0
  set lo := L0.filter (fun d => decide (d ≤ 200))
  set hi := L0.filter (fun d => !decide (d ≤ 200))
  set ivs0 := subsetSumIvs lo.reverse
  set U0 := lo.sum - 37
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨hasc, hall_div⟩, hU_b⟩, hlo_iv⟩, hgap⟩, hsmall_all⟩
  have hnd : L0.Nodup := nodup_of_ascB hasc
  set A0 := L0.toFinset
  have hnd_lo : lo.reverse.Nodup := List.nodup_reverse.mpr (hnd.filter _)
  have hnd_hi : hi.Nodup := hnd.filter _
  have hvalid_lo_rev : ValidIvs lo.reverse.toFinset ivs0 := validIvs_subsetSumIvs lo.reverse hnd_lo
  have hlo_toFinset : lo.reverse.toFinset = lo.toFinset := by ext x; simp
  have hvalid_lo : ValidIvs lo.toFinset ivs0 := hlo_toFinset ▸ hvalid_lo_rev
  have hlo_sub_A0 : lo.toFinset ⊆ A0 := fun d hd =>
    List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
  have hhi_sub_A0 : hi.toFinset ⊆ A0 := fun d hd =>
    List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
  have hdisj_hi : ∀ x ∈ hi, x ∉ lo.toFinset := by
    intro x hx hm
    have a1 := (List.mem_filter.mp hx).2
    have a2 := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at a1 a2
    exact a1 a2
  have hcov_lo : Covers1 lo.toFinset U0 := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hlo_iv
    rw [Bool.and_eq_true] at hcond
    intro t ht1 ht2
    exact hvalid_lo iv hiv t (le_trans (of_decide_eq_true hcond.1) ht1) (le_trans ht2 (of_decide_eq_true hcond.2))
  have hcov_full := covers1_gapRun37 hi lo.toFinset U0 13623260 hcov_lo hnd_hi hdisj_hi hgap
  refine ⟨A0, ?_, ?_, ?_⟩
  · intro d hd
    have hpair' := List.all_eq_true.mp hall_div d (List.mem_toFinset.mp hd)
    rw [Bool.and_eq_true] at hpair'
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  · intro t ht1 ht2
    obtain ⟨T, hT, hs⟩ := hcov_full t ht1 ht2
    exact ⟨T, hT.trans (Finset.union_subset hlo_sub_A0 hhi_sub_A0), hs⟩
  · intro t ht h2 h7 h11 h22 h36
    have hck_t := List.all_eq_true.mp hsmall_all t (List.mem_range.mpr ht)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hck_t
    rcases hck_t with ((((rfl | rfl) | rfl) | rfl) | rfl) | hcov
    · exact absurd rfl h2
    · exact absurd rfl h7
    · exact absurd rfl h11
    · exact absurd rfl h22
    · exact absurd rfl h36
    · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
      rw [Bool.and_eq_true] at hcond
      obtain ⟨T, hT, hs⟩ := hvalid_lo iv hiv t (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
      exact ⟨T, hT.trans hlo_sub_A0, hs⟩

private lemma lift_e5 (e5 : ℕ) (he5 : 2 ≤ e5) :
    ∃ A ⊆ (9 * 5 ^ e5 * 37 * 41 * 43).properDivisors, ∃ U,
      92 * (9 * 5 ^ e5 * 37 * 41 * 43) ≤ 100 * U ∧ Covers1 A U := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he5
  induction k with
  | zero =>
    obtain ⟨A0, hsub, hcov, _⟩ := baseM0_covers
    exact ⟨A0, hsub, 13623260, by norm_num, hcov⟩
  | succ k ih =>
    obtain ⟨A, hA_sub, U, hU_rat, hA_cov⟩ := ih (by omega)
    set e := 2 + k
    set M := 9 * 5 ^ e * 37 * 41 * 43
    have hM_eq : M = 587079 * 5 ^ e := by dsimp only [M]; ring
    have h5e_ge : 25 ≤ 5 ^ e := by
      have : 5 ^ 2 ≤ 5 ^ e := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
      omega
    have hU_lo : 540112 * 5 ^ e ≤ U := by rw [hM_eq] at hU_rat; omega
    have hcov_lo : Covers1 A (540112 * 5 ^ e) := covers1_mono hA_cov hU_lo
    set L := seq5.map (· * 5 ^ e)
    have hL_nd : L.Nodup := seq5_props.1.map (fun a b h => Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) e) h)
    have hL_disj : ∀ x ∈ L, x ∉ A := by
      intro x hx hxA
      have hM_div := Nat.mem_properDivisors.mp (hA_sub hxA)
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      simp only [seq5, List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨d, _, rfl⟩ | rfl
      · have h5pow : 5 ^ (e + 1) ∣ 5 * d * 5 ^ e := by rw [pow_succ']; exact ⟨d, by ring⟩
        have hdvdM : 5 ^ (e + 1) ∣ 587079 * 5 ^ e := by rw [← hM_eq]; exact dvd_trans h5pow hM_div.1
        rw [pow_succ'] at hdvdM
        have h5_d := (Nat.mul_dvd_mul_iff_right (pow_pos (by decide : 0 < 5) e)).mp hdvdM
        exact absurd h5_d (by decide)
      · rw [← hM_eq] at hM_div; exact lt_irrefl M hM_div.2
    have hgap := gapRun37_of_scaled 2 (5 ^ e) (by omega) seq5 540112 2756356 seq5_props.2.2
    have hcov_new := covers1_gapRun37 L A (540112 * 5 ^ e) (2756356 * 5 ^ e) hcov_lo hL_nd hL_disj hgap
    have hM5 : 9 * 5 ^ (2 + (k + 1)) * 37 * 41 * 43 = 5 * M := by
      dsimp only [M, e]; rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ]; ring
    refine ⟨A ∪ L.toFinset, ?_, 2756356 * 5 ^ e, ?_, hcov_new⟩
    · intro x hx
      rw [hM5, Nat.mem_properDivisors]
      rcases Finset.mem_union.mp hx with hxA | hxL
      · have hm := Nat.mem_properDivisors.mp (hA_sub hxA)
        exact ⟨dvd_mul_of_dvd_right hm.1 5, lt_of_lt_of_le hm.2 (Nat.le_mul_of_pos_left M (by decide))⟩
      · rcases List.mem_map.mp (List.mem_toFinset.mp hxL) with ⟨y, hy, rfl⟩
        simp only [seq5, List.mem_append, List.mem_map, List.mem_singleton] at hy
        rcases hy with ⟨d, hd, rfl⟩ | rfl
        · obtain ⟨hd_dvd, hd_lt⟩ := seq5_props.2.1 d hd
          refine ⟨?_, ?_⟩
          · rw [hM_eq]; calc 5 * d * 5 ^ e = 5 * (d * 5 ^ e) := by ring
              _ ∣ 5 * (587079 * 5 ^ e) := Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_right hd_dvd _)
          · rw [hM_eq]; calc 5 * d * 5 ^ e = 5 * (d * 5 ^ e) := by ring
              _ < 5 * (587079 * 5 ^ e) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hd_lt (pow_pos (by decide) e)) (by decide)
        · rw [hM_eq]
          exact ⟨dvd_mul_left _ 5, lt_mul_of_one_lt_left (Nat.mul_pos (by decide) (pow_pos (by decide) e)) (by decide)⟩
    · rw [hM5, hM_eq]; omega

private lemma lift_e37 (e5 e37 : ℕ) (he5 : 2 ≤ e5) (he37 : 1 ≤ e37) :
    ∃ A ⊆ (9 * 5 ^ e5 * 37 ^ e37 * 41 * 43).properDivisors, ∃ U,
      92 * (9 * 5 ^ e5 * 37 ^ e37 * 41 * 43) ≤ 100 * U ∧ Covers1 A U := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he37
  induction j with
  | zero => simpa using lift_e5 e5 he5
  | succ j ih =>
    obtain ⟨A, hA_sub, U, hU_rat, hA_cov⟩ := ih (by omega)
    set e := 1 + j
    set s := 5 ^ (e5 - 2)
    set M := 9 * 5 ^ e5 * 37 ^ e * 41 * 43
    have h5s : 25 * s = 5 ^ e5 := by
      dsimp only [s]; rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le he5]
    have hM_eq : M = 396675 * (s * 37 ^ e) := by dsimp only [M]; rw [← h5s]; ring
    have hs_pos : 0 < s := pow_pos (by decide) _
    have h37e_ge : 37 ≤ 37 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) (by omega : 1 ≤ e)
    set k := s * 37 ^ e
    have hk_ge : 37 ≤ k := le_trans h37e_ge (Nat.le_mul_of_pos_left _ hs_pos)
    have hU_lo : 364941 * k ≤ U := by rw [hM_eq] at hU_rat; omega
    have hcov_lo : Covers1 A (364941 * k) := covers1_mono hA_cov hU_lo
    set L := seq37.map (· * k)
    have hL_nd : L.Nodup := seq37_props.1.map (fun a b h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) h)
    have hL_disj : ∀ x ∈ L, x ∉ A := by
      intro x hx hxA
      have hM_div := Nat.mem_properDivisors.mp (hA_sub hxA)
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      simp only [seq37, List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨d, _, rfl⟩ | rfl
      · have hpow : 37 ^ (e + 1) ∣ 37 * d * k := by dsimp only [k]; rw [pow_succ']; exact ⟨d * s, by ring⟩
        have hdvdM : 37 ^ (e + 1) ∣ (9 * 5 ^ e5 * 41 * 43) * 37 ^ e := by
          have : M = (9 * 5 ^ e5 * 41 * 43) * 37 ^ e := by dsimp only [M]; ring
          rw [← this]; exact dvd_trans hpow hM_div.1
        rw [pow_succ'] at hdvdM
        have h37_div := (Nat.mul_dvd_mul_iff_right (pow_pos (by decide : 0 < 37) e)).mp hdvdM
        have h37p : Nat.Prime 37 := by decide
        rcases h37p.dvd_mul.mp h37_div with h1 | h43
        · rcases h37p.dvd_mul.mp h1 with h2 | h41
          · rcases h37p.dvd_mul.mp h2 with h9 | h5
            · exact absurd h9 (by decide)
            · exact absurd (h37p.dvd_of_dvd_pow h5) (by decide)
          · exact absurd h41 (by decide)
        · exact absurd h43 (by decide)
      · rw [← hM_eq] at hM_div; exact lt_irrefl M hM_div.2
    have hgap := gapRun37_of_scaled 1 k (by omega) seq37 364941 13640169 seq37_props.2.2
    have hcov_new := covers1_gapRun37 L A (364941 * k) (13640169 * k) hcov_lo hL_nd hL_disj hgap
    have hM37 : 9 * 5 ^ e5 * 37 ^ (1 + (j + 1)) * 41 * 43 = 37 * M := by
      dsimp only [M, e]; rw [show 1 + (j + 1) = (1 + j) + 1 by omega, pow_succ]; ring
    refine ⟨A ∪ L.toFinset, ?_, 13640169 * k, ?_, hcov_new⟩
    · intro x hx
      rw [hM37, Nat.mem_properDivisors]
      rcases Finset.mem_union.mp hx with hxA | hxL
      · have hm := Nat.mem_properDivisors.mp (hA_sub hxA)
        exact ⟨dvd_mul_of_dvd_right hm.1 37, lt_of_lt_of_le hm.2 (Nat.le_mul_of_pos_left M (by decide))⟩
      · rcases List.mem_map.mp (List.mem_toFinset.mp hxL) with ⟨y, hy, rfl⟩
        simp only [seq37, List.mem_append, List.mem_map, List.mem_singleton] at hy
        rcases hy with ⟨d, hd, rfl⟩ | rfl
        · obtain ⟨hd_dvd, hd_lt⟩ := seq37_props.2.1 d hd
          refine ⟨?_, ?_⟩
          · rw [hM_eq]; calc 37 * d * k = 37 * (d * k) := by ring
              _ ∣ 37 * (396675 * k) := Nat.mul_dvd_mul_left 37 (Nat.mul_dvd_mul_right hd_dvd _)
          · rw [hM_eq]; calc 37 * d * k = 37 * (d * k) := by ring
              _ < 37 * (396675 * k) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hd_lt (by omega)) (by decide)
        · rw [hM_eq]
          exact ⟨dvd_mul_left _ 37, lt_mul_of_one_lt_left (Nat.mul_pos (by decide) (by omega)) (by decide)⟩
    · rw [hM37, hM_eq]; omega

private lemma lift_e41 (e5 e37 e41 : ℕ) (he5 : 2 ≤ e5) (he37 : 1 ≤ e37) (he41 : 1 ≤ e41) :
    ∃ A ⊆ (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43).properDivisors, ∃ U,
      92 * (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43) ≤ 100 * U ∧ Covers1 A U := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he41
  induction j with
  | zero => simpa using lift_e37 e5 e37 he5 he37
  | succ j ih =>
    obtain ⟨A, hA_sub, U, hU_rat, hA_cov⟩ := ih (by omega)
    set e := 1 + j
    set s := 5 ^ (e5 - 2) * 37 ^ (e37 - 1)
    set M := 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e * 43
    have h5s : 25 * 5 ^ (e5 - 2) = 5 ^ e5 := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le he5]
    have h37s : 37 * 37 ^ (e37 - 1) = 37 ^ e37 := by
      rw [← pow_succ', Nat.sub_add_cancel he37]
    have hM_eq : M = 357975 * (s * 41 ^ e) := by
      dsimp only [M, s]
      calc 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e * 43
          = 9 * (25 * 5 ^ (e5 - 2)) * (37 * 37 ^ (e37 - 1)) * 41 ^ e * 43 := by rw [h5s, h37s]
        _ = 357975 * (5 ^ (e5 - 2) * 37 ^ (e37 - 1) * 41 ^ e) := by ring
    have hs_pos : 0 < s := Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
    have h41e_ge : 41 ≤ 41 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 41) (by omega : 1 ≤ e)
    set k := s * 41 ^ e
    have hk_ge : 41 ≤ k := le_trans h41e_ge (Nat.le_mul_of_pos_left _ hs_pos)
    have hU_lo : 329337 * k ≤ U := by rw [hM_eq] at hU_rat; omega
    have hcov_lo : Covers1 A (329337 * k) := covers1_mono hA_cov hU_lo
    set L := seq41.map (· * k)
    have hL_nd : L.Nodup := seq41_props.1.map (fun a b h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) h)
    have hL_disj : ∀ x ∈ L, x ∉ A := by
      intro x hx hxA
      have hM_div := Nat.mem_properDivisors.mp (hA_sub hxA)
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      simp only [seq41, List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨d, _, rfl⟩ | rfl
      · have hpow : 41 ^ (e + 1) ∣ 41 * d * k := by dsimp only [k]; rw [pow_succ']; exact ⟨d * s, by ring⟩
        have hdvdM : 41 ^ (e + 1) ∣ (9 * 5 ^ e5 * 37 ^ e37 * 43) * 41 ^ e := by
          have : M = (9 * 5 ^ e5 * 37 ^ e37 * 43) * 41 ^ e := by dsimp only [M]; ring
          rw [← this]; exact dvd_trans hpow hM_div.1
        rw [pow_succ'] at hdvdM
        have h41_div := (Nat.mul_dvd_mul_iff_right (pow_pos (by decide : 0 < 41) e)).mp hdvdM
        have h41p : Nat.Prime 41 := by decide
        rcases h41p.dvd_mul.mp h41_div with h1 | h43
        · rcases h41p.dvd_mul.mp h1 with h2 | h37
          · rcases h41p.dvd_mul.mp h2 with h9 | h5
            · exact absurd h9 (by decide)
            · exact absurd (h41p.dvd_of_dvd_pow h5) (by decide)
          · exact absurd (h41p.dvd_of_dvd_pow h37) (by decide)
        · exact absurd h43 (by decide)
      · rw [← hM_eq] at hM_div; exact lt_irrefl M hM_div.2
    have hgap := gapRun37_of_scaled 1 k (by omega) seq41 329337 13636793 seq41_props.2.2
    have hcov_new := covers1_gapRun37 L A (329337 * k) (13636793 * k) hcov_lo hL_nd hL_disj hgap
    have hM41 : 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ (1 + (j + 1)) * 43 = 41 * M := by
      dsimp only [M, e]; rw [show 1 + (j + 1) = (1 + j) + 1 by omega, pow_succ]; ring
    refine ⟨A ∪ L.toFinset, ?_, 13636793 * k, ?_, hcov_new⟩
    · intro x hx
      rw [hM41, Nat.mem_properDivisors]
      rcases Finset.mem_union.mp hx with hxA | hxL
      · have hm := Nat.mem_properDivisors.mp (hA_sub hxA)
        exact ⟨dvd_mul_of_dvd_right hm.1 41, lt_of_lt_of_le hm.2 (Nat.le_mul_of_pos_left M (by decide))⟩
      · rcases List.mem_map.mp (List.mem_toFinset.mp hxL) with ⟨y, hy, rfl⟩
        simp only [seq41, List.mem_append, List.mem_map, List.mem_singleton] at hy
        rcases hy with ⟨d, hd, rfl⟩ | rfl
        · obtain ⟨hd_dvd, hd_lt⟩ := seq41_props.2.1 d hd
          refine ⟨?_, ?_⟩
          · rw [hM_eq]; calc 41 * d * k = 41 * (d * k) := by ring
              _ ∣ 41 * (357975 * k) := Nat.mul_dvd_mul_left 41 (Nat.mul_dvd_mul_right hd_dvd _)
          · rw [hM_eq]; calc 41 * d * k = 41 * (d * k) := by ring
              _ < 41 * (357975 * k) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hd_lt (by omega)) (by decide)
        · rw [hM_eq]
          exact ⟨dvd_mul_left _ 41, lt_mul_of_one_lt_left (Nat.mul_pos (by decide) (by omega)) (by decide)⟩
    · rw [hM41, hM_eq]; omega

private lemma lift_e43 (e5 e37 e41 e43 : ℕ) (he5 : 2 ≤ e5) (he37 : 1 ≤ e37) (he41 : 1 ≤ e41) (he43 : 1 ≤ e43) :
    ∃ A ⊆ (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43).properDivisors, ∃ U,
      92 * (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43) ≤ 100 * U ∧ Covers1 A U := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he43
  induction j with
  | zero => simpa using lift_e41 e5 e37 e41 he5 he37 he41
  | succ j ih =>
    obtain ⟨A, hA_sub, U, hU_rat, hA_cov⟩ := ih (by omega)
    set e := 1 + j
    set s := 5 ^ (e5 - 2) * 37 ^ (e37 - 1) * 41 ^ (e41 - 1)
    set M := 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e
    have h5s : 25 * 5 ^ (e5 - 2) = 5 ^ e5 := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_add, Nat.add_sub_of_le he5]
    have h37s : 37 * 37 ^ (e37 - 1) = 37 ^ e37 := by
      rw [← pow_succ', Nat.sub_add_cancel he37]
    have h41s : 41 * 41 ^ (e41 - 1) = 41 ^ e41 := by
      rw [← pow_succ', Nat.sub_add_cancel he41]
    have hM_eq : M = 341325 * (s * 43 ^ e) := by
      dsimp only [M, s]
      calc 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e
          = 9 * (25 * 5 ^ (e5 - 2)) * (37 * 37 ^ (e37 - 1)) * (41 * 41 ^ (e41 - 1)) * 43 ^ e := by rw [h5s, h37s, h41s]
        _ = 341325 * (5 ^ (e5 - 2) * 37 ^ (e37 - 1) * 41 ^ (e41 - 1) * 43 ^ e) := by ring
    have hs_pos : 0 < s := Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _)
    have h43e_ge : 43 ≤ 43 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) (by omega : 1 ≤ e)
    set k := s * 43 ^ e
    have hk_ge : 43 ≤ k := le_trans h43e_ge (Nat.le_mul_of_pos_left _ hs_pos)
    have hU_lo : 314019 * k ≤ U := by rw [hM_eq] at hU_rat; omega
    have hcov_lo : Covers1 A (314019 * k) := covers1_mono hA_cov hU_lo
    set L := seq43.map (· * k)
    have hL_nd : L.Nodup := seq43_props.1.map (fun a b h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) h)
    have hL_disj : ∀ x ∈ L, x ∉ A := by
      intro x hx hxA
      have hM_div := Nat.mem_properDivisors.mp (hA_sub hxA)
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      simp only [seq43, List.mem_append, List.mem_map, List.mem_singleton] at hy
      rcases hy with ⟨d, _, rfl⟩ | rfl
      · have hpow : 43 ^ (e + 1) ∣ 43 * d * k := by dsimp only [k]; rw [pow_succ']; exact ⟨d * s, by ring⟩
        have hdvdM : 43 ^ (e + 1) ∣ (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41) * 43 ^ e := dvd_trans hpow hM_div.1
        rw [pow_succ'] at hdvdM
        have h43_div := (Nat.mul_dvd_mul_iff_right (pow_pos (by decide : 0 < 43) e)).mp hdvdM
        have h43p : Nat.Prime 43 := by decide
        rcases h43p.dvd_mul.mp h43_div with h1 | h41
        · rcases h43p.dvd_mul.mp h1 with h2 | h37
          · rcases h43p.dvd_mul.mp h2 with h9 | h5
            · exact absurd h9 (by decide)
            · exact absurd (h43p.dvd_of_dvd_pow h5) (by decide)
          · exact absurd (h43p.dvd_of_dvd_pow h37) (by decide)
        · exact absurd (h43p.dvd_of_dvd_pow h41) (by decide)
      · rw [← hM_eq] at hM_div; exact lt_irrefl M hM_div.2
    have hgap := gapRun37_of_scaled 1 k (by omega) seq43 314019 13635453 seq43_props.2.2
    have hcov_new := covers1_gapRun37 L A (314019 * k) (13635453 * k) hcov_lo hL_nd hL_disj hgap
    have hM43 : 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ (1 + (j + 1)) = 43 * M := by
      dsimp only [M, e]; rw [show 1 + (j + 1) = (1 + j) + 1 by omega, pow_succ]; ring
    refine ⟨A ∪ L.toFinset, ?_, 13635453 * k, ?_, hcov_new⟩
    · intro x hx
      rw [hM43, Nat.mem_properDivisors]
      rcases Finset.mem_union.mp hx with hxA | hxL
      · have hm := Nat.mem_properDivisors.mp (hA_sub hxA)
        exact ⟨dvd_mul_of_dvd_right hm.1 43, lt_of_lt_of_le hm.2 (Nat.le_mul_of_pos_left M (by decide))⟩
      · rcases List.mem_map.mp (List.mem_toFinset.mp hxL) with ⟨y, hy, rfl⟩
        simp only [seq43, List.mem_append, List.mem_map, List.mem_singleton] at hy
        rcases hy with ⟨d, hd, rfl⟩ | rfl
        · obtain ⟨hd_dvd, hd_lt⟩ := seq43_props.2.1 d hd
          refine ⟨?_, ?_⟩
          · rw [hM_eq]; calc 43 * d * k = 43 * (d * k) := by ring
              _ ∣ 43 * (341325 * k) := Nat.mul_dvd_mul_left 43 (Nat.mul_dvd_mul_right hd_dvd _)
          · rw [hM_eq]; calc 43 * d * k = 43 * (d * k) := by ring
              _ < 43 * (341325 * k) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hd_lt (by omega)) (by decide)
        · rw [hM_eq]
          exact ⟨dvd_mul_left _ 43, lt_mul_of_one_lt_left (Nat.mul_pos (by decide) (by omega)) (by decide)⟩
    · rw [hM43, hM_eq]; omega

-- Trial division prime helpers
private def hasDivIn (ps : List ℕ) (k : ℕ) : Bool :=
  ps.any (fun d => decide (d < k) && k % d == 0)

private lemma hasDivIn_false {ps : List ℕ} (hps : ∀ d ∈ ps, 2 ≤ d) {k : ℕ} (hk : k.Prime) :
    hasDivIn ps k = false := by
  unfold hasDivIn
  rw [List.any_eq_false]
  intro d hd hc
  have hd2 := hps d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hk.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hc.2) with h1 | h1 <;> omega

private def ps13 : List ℕ := [2, 3, 5, 7, 11, 13]
private def ps23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
private lemma ps13_ge2 : ∀ d ∈ ps13, 2 ≤ d := by decide
private lemma ps23_ge2 : ∀ d ∈ ps23, 2 ≤ d := by decide

private def primes169 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]
private def primes478 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467]

private lemma mem_primes169 {p : ℕ} (hp : p.Prime) (h1 : 47 ≤ p) (h2 : p < 169) : p ∈ primes169 := by
  have hall : (List.range' 47 122).all (fun k => hasDivIn ps13 k || primes169.contains k) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall p (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  rw [hasDivIn_false ps13_ge2 hp, Bool.false_or] at h
  exact List.contains_iff_mem.mp h

private lemma mem_primes478 {p : ℕ} (hp : p.Prime) (h1 : 47 ≤ p) (h2 : p < 478) : p ∈ primes478 := by
  have hall : (List.range' 47 431).all (fun k => hasDivIn ps23 k || primes478.contains k) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall p (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  rw [hasDivIn_false ps23_ge2 hp, Bool.false_or] at h
  exact List.contains_iff_mem.mp h

private lemma primes169_asc : ascB primes169 = true := by decide +kernel
private lemma primes478_asc : ascB primes478 = true := by decide +kernel
private lemma primes478_ge2 : ∀ x ∈ primes478, 2 ≤ x := by decide +kernel

-- Abundancy upper bounds
private lemma tail_ratio_bound {e5 e37 e41 e43 p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (4 * 36 * 40 * 42 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 9 <
    (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (13 * 5 * 37 * 41 * 43 * b1 * b2 * b3) := by
  have h5  := sigmaPE_mul_sub_lt_of_le (p := 5)  (b := 5)  (by decide) le_rfl e5
  have h37 := sigmaPE_mul_sub_lt_of_le (p := 37) (b := 37) (by decide) le_rfl e37
  have h41 := sigmaPE_mul_sub_lt_of_le (p := 41) (b := 41) (by decide) le_rfl e41
  have h43 := sigmaPE_mul_sub_lt_of_le (p := 43) (b := 43) (by decide) le_rfl e43
  have h1  := sigmaPE_mul_sub_lt_of_le (p := p1) (b := b1) hb1 hp1 a1
  have h2  := sigmaPE_mul_sub_lt_of_le (p := p2) (b := b2) hb2 hp2 a2
  have h3  := sigmaPE_mul_sub_lt_of_le (p := p3) (b := b3) hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h5 h37) h41) h43) h1) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 13 * 9)
  calc (13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (4 * 36 * 40 * 42 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 9
      = (13 * 9) * (((((((sigmaPE 5 e5 * 4) * (sigmaPE 37 e37 * 36)) * (sigmaPE 41 e41 * 40)) *
          (sigmaPE 43 e43 * 42)) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (13 * 9) * (((((((5 ^ e5 * 5) * (37 ^ e37 * 37)) * (41 ^ e41 * 41)) *
          (43 ^ e43 * 43)) * (p1 ^ a1 * b1)) * (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (13 * 5 * 37 * 41 * 43 * b1 * b2 * b3) := by ring

private lemma sigma_lt_210_100 {e5 e37 e41 e43 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 47 ≤ p1) (hp2 : 53 ≤ p2) (hp3 : 59 ≤ p3) :
    100 * (13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) <
    210 * (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
  have hlt := tail_ratio_bound (e5 := e5) (e37 := e37) (e41 := e41) (e43 := e43)
    (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 47) (b2 := 53) (b3 := 59) (by decide) (by decide) (by decide) hp1 hp2 hp3
  have hconst : 100 * (13 * 5 * 37 * 41 * 43 * 47 * 53 * 59) ≤
      210 * (4 * 36 * 40 * 42 * (47 - 1) * (53 - 1) * (59 - 1)) * 9 := by norm_num
  set n := 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : (100 * s) * ((4 * 36 * 40 * 42 * (47 - 1) * (53 - 1) * (59 - 1)) * 9) <
      (210 * n) * ((4 * 36 * 40 * 42 * (47 - 1) * (53 - 1) * (59 - 1)) * 9) := by
    calc (100 * s) * ((4 * 36 * 40 * 42 * (47 - 1) * (53 - 1) * (59 - 1)) * 9)
        = 100 * (s * (4 * 36 * 40 * 42 * (47 - 1) * (53 - 1) * (59 - 1)) * 9) := by ring
      _ < 100 * (n * (13 * 5 * 37 * 41 * 43 * 47 * 53 * 59)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
      _ = n * (100 * (13 * 5 * 37 * 41 * 43 * 47 * 53 * 59)) := by ring
      _ ≤ n * (210 * (4 * 36 * 40 * 42 * (47 - 1) * (53 - 1) * (59 - 1)) * 9) := Nat.mul_le_mul_left n hconst
      _ = (210 * n) * ((4 * 36 * 40 * 42 * (47 - 1) * (53 - 1) * (59 - 1)) * 9) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma p1_lt_112 {e5 e37 e41 e43 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 112 := by
  by_contra hge
  have hlt := tail_ratio_bound (e5 := e5) (e37 := e37) (e41 := e41) (e43 := e43)
    (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 112) (b2 := 114) (b3 := 116) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  have hconst : 13 * 5 * 37 * 41 * 43 * 112 * 114 * 116 ≤
      2 * (4 * 36 * 40 * 42 * (112 - 1) * (114 - 1) * (116 - 1)) * 9 := by norm_num
  set n := 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((4 * 36 * 40 * 42 * (112 - 1) * (114 - 1) * (116 - 1)) * 9) <
      (2 * n) * ((4 * 36 * 40 * 42 * (112 - 1) * (114 - 1) * (116 - 1)) * 9) := by
    calc s * ((4 * 36 * 40 * 42 * (112 - 1) * (114 - 1) * (116 - 1)) * 9)
        = s * (4 * 36 * 40 * 42 * (112 - 1) * (114 - 1) * (116 - 1)) * 9 := by ring
      _ < n * (13 * 5 * 37 * 41 * 43 * 112 * 114 * 116) := hlt
      _ ≤ n * (2 * (4 * 36 * 40 * 42 * (112 - 1) * (114 - 1) * (116 - 1)) * 9) := Nat.mul_le_mul_left n hconst
      _ = (2 * n) * ((4 * 36 * 40 * 42 * (112 - 1) * (114 - 1) * (116 - 1)) * 9) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

private lemma p2_lt_478 {e5 e37 e41 e43 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1 : 47 ≤ p1) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p2 < 478 := by
  by_contra hge
  have hlt := tail_ratio_bound (e5 := e5) (e37 := e37) (e41 := e41) (e43 := e43)
    (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
    (b1 := 47) (b2 := 478) (b3 := 480) (by decide) (by decide) (by decide) hp1 (by omega) (by omega)
  have hconst : 13 * 5 * 37 * 41 * 43 * 47 * 478 * 480 ≤
      2 * (4 * 36 * 40 * 42 * (47 - 1) * (478 - 1) * (480 - 1)) * 9 := by norm_num
  set n := 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((4 * 36 * 40 * 42 * (47 - 1) * (478 - 1) * (480 - 1)) * 9) <
      (2 * n) * ((4 * 36 * 40 * 42 * (47 - 1) * (478 - 1) * (480 - 1)) * 9) := by
    calc s * ((4 * 36 * 40 * 42 * (47 - 1) * (478 - 1) * (480 - 1)) * 9)
        = s * (4 * 36 * 40 * 42 * (47 - 1) * (478 - 1) * (480 - 1)) * 9 := by ring
      _ < n * (13 * 5 * 37 * 41 * 43 * 47 * 478 * 480) := hlt
      _ ≤ n * (2 * (4 * 36 * 40 * 42 * (47 - 1) * (478 - 1) * (480 - 1)) * 9) := Nat.mul_le_mul_left n hconst
      _ = (2 * n) * ((4 * 36 * 40 * 42 * (47 - 1) * (478 - 1) * (480 - 1)) * 9) := by ring
  have := Nat.lt_of_mul_lt_mul_right hfin
  omega

-- Parity & modular helpers
private lemma sigmaPE_mod_two {p : ℕ} (hp : Odd p) (e : ℕ) :
    sigmaPE p e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    have hp_odd : Odd (p ^ (k + 1)) := Odd.pow hp
    rcases hp_odd with ⟨u, hu⟩
    rw [sigmaPE, Nat.add_mod, ih, hu]
    omega

private lemma dvd_sigma_mod_ne {k sig n Δ : ℕ} (hk_n : k ∣ n) (hΔ_mod : Δ % k ≠ 0)
    (heq : sig = 2 * n + Δ) : ¬ (k ∣ sig) := by
  intro hk_sig
  rcases hk_n with ⟨a, ha⟩
  rcases hk_sig with ⟨b, hb⟩
  have h1 : Δ = k * b - k * (2 * a) := by
    have : k * b = k * (2 * a) + Δ := by linarith
    omega
  have hkΔ : k ∣ Δ := by
    rw [h1, ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right k _
  exact hΔ_mod (Nat.mod_eq_zero_of_dvd hkΔ)

private lemma sigmaPE_step (p e : ℕ) : sigmaPE p (e + 1) = sigmaPE p e * p + 1 := by
  induction e with
  | zero => simp [sigmaPE]; ring
  | succ k ih =>
    calc sigmaPE p (k + 2) = sigmaPE p (k + 1) + p ^ (k + 2) := rfl
      _ = (sigmaPE p k * p + 1) + p ^ (k + 1) * p := by rw [ih, pow_succ]
      _ = (sigmaPE p k + p ^ (k + 1)) * p + 1 := by ring
      _ = sigmaPE p (k + 1) * p + 1 := rfl

private lemma sigmaPE_mod3_odd {p : ℕ} (hp : p % 3 = 2) {e : ℕ} (he : e % 2 = 1) :
    3 ∣ sigmaPE p e := by
  have hmod : ∀ k, sigmaPE p (2 * k + 1) % 3 = 0 := by
    intro k
    induction k with
    | zero => simp [sigmaPE]; omega
    | succ k ih =>
      have h1 : sigmaPE p (2 * (k + 1) + 1) = (sigmaPE p (2 * k + 1) * p + 1) * p + 1 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, sigmaPE_step, sigmaPE_step]
      rcases Nat.dvd_of_mod_eq_zero ih with ⟨u, hu⟩
      have hq : p = 3 * (p / 3) + 2 := by omega
      have h2 : sigmaPE p (2 * (k + 1) + 1) = 3 * (u * p * p + (p / 3) + 1) := by
        rw [h1, hu]; nlinarith
      rw [h2, Nat.mul_mod_right]
  obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
  exact Nat.dvd_of_mod_eq_zero (hmod k)

-- Delta = 36 checker (6 exponent patterns over primes169, 189 tuples)
private def check36_3 (m2 s2 a3 : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
    let m3 := m2 * p3 ^ a3
    if decide (LIMIT ≤ m3) then true
    else decide (s2 * sigmaPE p3 a3 ≠ 2 * m3 + 36) && check36_3 m2 s2 a3 rest

private def check36_2 (m1 s1 a2 a3 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if decide (LIMIT ≤ m1 * p2 ^ a2 * (p2 + 2) ^ a3) then true
    else check36_3 (m1 * p2 ^ a2) (s1 * sigmaPE p2 a2) a3 rest && check36_2 m1 s1 a2 a3 rest

private def check36_1 (m0 s0 a1 a2 a3 : ℕ) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if decide (LIMIT ≤ m0 * p1 ^ a1 * (p1 + 2) ^ a2 * (p1 + 4) ^ a3) then true
    else check36_2 (m0 * p1 ^ a1) (s0 * sigmaPE p1 a1) a2 a3 rest && check36_1 m0 s0 a1 a2 a3 rest

private def check36All : Bool :=
  let m122 := 9 * 25 * 37 * 41 ^ 2 * 43 ^ 2
  let s122 := 13 * 31 * 38 * 1723 * 1893
  let m212 := 9 * 25 * 37 ^ 2 * 41 * 43 ^ 2
  let s212 := 13 * 31 * 1407 * 42 * 1893
  let m221 := 9 * 25 * 37 ^ 2 * 41 ^ 2 * 43
  let s221 := 13 * 31 * 1407 * 1723 * 44
  let m222 := 9 * 25 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2
  let s222 := 13 * 31 * 1407 * 1723 * 1893
  check36_1 m122 s122 2 2 2 primes169 &&
  check36_1 m212 s212 2 2 2 primes169 &&
  check36_1 m221 s221 2 2 2 primes169 &&
  check36_1 m222 s222 1 2 2 primes169 &&
  check36_1 m222 s222 2 1 2 primes169 &&
  check36_1 m222 s222 2 2 1 primes169

private lemma check36All_ok : check36All = true := by decide +kernel

private lemma check36_3_sound {m2 s2 a3 : ℕ} :
    ∀ (L : List ℕ), ascB L = true → check36_3 m2 s2 a3 L = true →
    ∀ {p3 : ℕ}, p3 ∈ L → m2 * p3 ^ a3 < LIMIT → s2 * sigmaPE p3 a3 = 2 * (m2 * p3 ^ a3) + 36 → False
  | [], _, _, _, hp3, _, _ => by simp at hp3
  | c :: rest, hasc, hchk, p3, hp3, hn, heq => by
    have hc_le : c ≤ p3 := by
      rcases List.mem_cons.mp hp3 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p3 hr)
    unfold check36_3 at hchk
    by_cases hstop : decide (LIMIT ≤ m2 * c ^ a3) = true
    · have hsz : LIMIT ≤ m2 * c ^ a3 := of_decide_eq_true hstop
      have hle : m2 * c ^ a3 ≤ m2 * p3 ^ a3 := Nat.mul_le_mul_left m2 (Nat.pow_le_pow_left hc_le a3)
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hp3 with rfl | hr
      · exact (of_decide_eq_true hchk.1) heq
      · exact check36_3_sound rest (ascB_tail hasc) hchk.2 hr hn heq

private lemma check36_2_sound {m1 s1 a2 a3 : ℕ} :
    ∀ (L : List ℕ), ascB L = true → check36_2 m1 s1 a2 a3 L = true →
    ∀ {p2 p3 : ℕ}, p2 ∈ L → p3 ∈ L → p2 + 2 ≤ p3 →
    m1 * p2 ^ a2 * p3 ^ a3 < LIMIT → s1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m1 * p2 ^ a2 * p3 ^ a3) + 36 → False
  | [], _, _, _, _, hp2, _, _, _, _ => by simp at hp2
  | c :: rest, hasc, hchk, p2, p3, hp2, hp3, hp23, hn, heq => by
    have hc_le : c ≤ p2 := by
      rcases List.mem_cons.mp hp2 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p2 hr)
    unfold check36_2 at hchk
    by_cases hstop : decide (LIMIT ≤ m1 * c ^ a2 * (c + 2) ^ a3) = true
    · have hsz : LIMIT ≤ m1 * c ^ a2 * (c + 2) ^ a3 := of_decide_eq_true hstop
      have hle : m1 * c ^ a2 * (c + 2) ^ a3 ≤ m1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m1 (Nat.pow_le_pow_left hc_le a2)) (Nat.pow_le_pow_left (by omega) a3)
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      have hp3' : p3 ∈ rest := by
        rcases List.mem_cons.mp hp3 with rfl | hr
        · omega
        · exact hr
      rcases List.mem_cons.mp hp2 with rfl | hr
      · exact check36_3_sound rest (ascB_tail hasc) hchk.1 hp3' hn heq
      · exact check36_2_sound rest (ascB_tail hasc) hchk.2 hr hp3' hp23 hn heq

private lemma check36_1_sound {m0 s0 a1 a2 a3 : ℕ} :
    ∀ (L : List ℕ), ascB L = true → check36_1 m0 s0 a1 a2 a3 L = true →
    ∀ {p1 p2 p3 : ℕ}, p1 ∈ L → p2 ∈ L → p3 ∈ L → p1 + 2 ≤ p2 → p2 + 2 ≤ p3 →
    m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + 36 → False
  | [], _, _, _, _, _, hp1, _, _, _, _, _, _ => by simp at hp1
  | c :: rest, hasc, hchk, p1, p2, p3, hp1, hp2, hp3, hp12, hp23, hn, heq => by
    have hc_le : c ≤ p1 := by
      rcases List.mem_cons.mp hp1 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p1 hr)
    unfold check36_1 at hchk
    by_cases hstop : decide (LIMIT ≤ m0 * c ^ a1 * (c + 2) ^ a2 * (c + 4) ^ a3) = true
    · have hsz : LIMIT ≤ m0 * c ^ a1 * (c + 2) ^ a2 * (c + 4) ^ a3 := of_decide_eq_true hstop
      have hle : m0 * c ^ a1 * (c + 2) ^ a2 * (c + 4) ^ a3 ≤ m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m0 (Nat.pow_le_pow_left hc_le a1))
          (Nat.pow_le_pow_left (by omega) a2)) (Nat.pow_le_pow_left (by omega) a3)
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      have hp2' : p2 ∈ rest := by
        rcases List.mem_cons.mp hp2 with rfl | hr
        · omega
        · exact hr
      have hp3' : p3 ∈ rest := by
        rcases List.mem_cons.mp hp3 with rfl | hr
        · omega
        · exact hr
      rcases List.mem_cons.mp hp1 with rfl | hr
      · exact check36_2_sound rest (ascB_tail hasc) hchk.1 hp2' hp3' hp23 hn heq
      · exact check36_1_sound rest (ascB_tail hasc) hchk.2 hr hp2' hp3' hp12 hp23 hn heq

-- Delta in (2, 22) checker (8 exponent tuples over primes478, 239 m2 nodes total)
private def checkA3Ge2Loop (m2 s2 p3 pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if decide (LIMIT ≤ m2 * pa) then true
    else
      decide (s2 * sa ≠ 2 * (m2 * pa) + 2) &&
      decide (s2 * sa ≠ 2 * (m2 * pa) + 22) &&
      checkA3Ge2Loop m2 s2 p3 (pa * p3) (sa * p3 + 1) fuel

private def checkA3Ge2 (m2 s2 p2 : ℕ) : Bool :=
  let D := 2 * m2 - s2
  let p3 := s2 / D + 1
  if decide (p3 < p2 + 2) || decide (p3 % 2 = 0) || decide (LIMIT ≤ m2 * p3 * p3) then true
  else checkA3Ge2Loop m2 s2 p3 (p3 * p3) (1 + p3 + p3 * p3) 10

private def checkA3_1 (m2 s2 p2 delta : ℕ) : Bool :=
  let D := 2 * m2 - s2
  if (s2 - delta) % D != 0 then true
  else
    let q := (s2 - delta) / D
    decide (q < p2 + 2) || decide (LIMIT ≤ m2 * q) ||
    decide (q % 2 = 0) || decide (q % 3 = 2) || decide (q % 5 = 4)

private def checkM2 (m2 s2 p2 : ℕ) : Bool :=
  if decide (2 * m2 ≤ s2) then true
  else checkA3_1 m2 s2 p2 2 && checkA3_1 m2 s2 p2 22 && checkA3Ge2 m2 s2 p2

private def badSig (sa : ℕ) : Bool :=
  decide (sa % 3 = 0) || decide (sa % 5 = 0) || decide (sa % 37 = 0) || decide (sa % 41 = 0) || decide (sa % 43 = 0)

private def checkPow2 (m1 s1 p2 pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m2 := m1 * pa
    if decide (LIMIT ≤ m2 * (p2 + 2)) then true
    else
      (if badSig sa then true
       else
         let s2 := s1 * sa
         if decide (s2 * (p2 + 2) ≤ 2 * m2 * (p2 + 1)) then true
         else checkM2 m2 s2 p2) &&
      checkPow2 m1 s1 p2 (pa * p2) (sa * p2 + 1) fuel

private def checkP2 (m1 s1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if decide (LIMIT ≤ m1 * p2 * (p2 + 2)) || decide (s1 * p2 * (p2 + 2) ≤ 2 * m1 * (p2 - 1) * (p2 + 1)) then true
    else checkPow2 m1 s1 p2 p2 (1 + p2) 8 && checkP2 m1 s1 rest

private def checkPow1 (m0 s0 p1 : ℕ) (rest : List ℕ) (pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m1 := m0 * pa
    if decide (LIMIT ≤ m1 * (p1 + 2) * (p1 + 4)) then true
    else
      (if badSig sa then true
       else
         let s1 := s0 * sa
         if decide (s1 * (p1 + 2) * (p1 + 4) ≤ 2 * m1 * (p1 + 1) * (p1 + 3)) then true
         else checkP2 m1 s1 rest) &&
      checkPow1 m0 s0 p1 rest (pa * p1) (sa * p1 + 1) fuel

private def checkP1 (m0 s0 : ℕ) : List ℕ → Bool
  | [] => false
  | p1 :: rest =>
    if decide (112 ≤ p1) then true
    else checkPow1 m0 s0 p1 rest p1 (1 + p1) 8 && checkP1 m0 s0 rest

private def cert_2_1  : PLift (checkP1 (9 * 5 ^ 2  * 37 * 41 ^ 2 * 43)     (13 * sigmaPE 5 2  * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1) primes478 = true) := ⟨by decide +kernel⟩
private def cert_2_4  : PLift (checkP1 (9 * 5 ^ 2  * 37 * 41 ^ 2 * 43 ^ 4) (13 * sigmaPE 5 2  * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 4) primes478 = true) := ⟨by decide +kernel⟩
private def cert_4_1  : PLift (checkP1 (9 * 5 ^ 4  * 37 * 41 ^ 2 * 43)     (13 * sigmaPE 5 4  * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1) primes478 = true) := ⟨by decide +kernel⟩
private def cert_4_4  : PLift (checkP1 (9 * 5 ^ 4  * 37 * 41 ^ 2 * 43 ^ 4) (13 * sigmaPE 5 4  * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 4) primes478 = true) := ⟨by decide +kernel⟩
private def cert_6_1  : PLift (checkP1 (9 * 5 ^ 6  * 37 * 41 ^ 2 * 43)     (13 * sigmaPE 5 6  * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1) primes478 = true) := ⟨by decide +kernel⟩
private def cert_8_1  : PLift (checkP1 (9 * 5 ^ 8  * 37 * 41 ^ 2 * 43)     (13 * sigmaPE 5 8  * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1) primes478 = true) := ⟨by decide +kernel⟩
private def cert_10_1 : PLift (checkP1 (9 * 5 ^ 10 * 37 * 41 ^ 2 * 43)     (13 * sigmaPE 5 10 * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1) primes478 = true) := ⟨by decide +kernel⟩
private def cert_12_1 : PLift (checkP1 (9 * 5 ^ 12 * 37 * 41 ^ 2 * 43)     (13 * sigmaPE 5 12 * sigmaPE 37 1 * sigmaPE 41 2 * sigmaPE 43 1) primes478 = true) := ⟨by decide +kernel⟩

private lemma ab_pow_1 {m2 s2 p3 a3 b : ℕ} (hs2 : 0 < s2) (hb : 2 ≤ b) (hp3 : b ≤ p3)
    (h : s2 * b ≤ 2 * m2 * (b - 1)) :
    s2 * sigmaPE p3 a3 < 2 * (m2 * p3 ^ a3) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := b) hb hp3 a3
  have hmul : (s2 * sigmaPE p3 a3) * (b - 1) < (2 * (m2 * p3 ^ a3)) * (b - 1) := by
    calc (s2 * sigmaPE p3 a3) * (b - 1) = s2 * (sigmaPE p3 a3 * (b - 1)) := by ring
      _ < s2 * (p3 ^ a3 * b) := Nat.mul_lt_mul_of_pos_left h1 hs2
      _ = (s2 * b) * p3 ^ a3 := by ring
      _ ≤ (2 * m2 * (b - 1)) * p3 ^ a3 := Nat.mul_le_mul_right _ h
      _ = (2 * (m2 * p3 ^ a3)) * (b - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma ab_pow_2 {m1 s1 p2 a2 p3 a3 b : ℕ} (hs1 : 0 < s1) (hb : 2 ≤ b) (hp2 : b ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (h : s1 * b * (b + 2) ≤ 2 * m1 * (b - 1) * (b + 1)) :
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (m1 * p2 ^ a2 * p3 ^ a3) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := b) hb hp2 a2
  have h2 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := b + 2) (by omega) (by omega) a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hmul : (s1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((b - 1) * (b + 1)) <
      (2 * (m1 * p2 ^ a2 * p3 ^ a3)) * ((b - 1) * (b + 1)) := by
    calc (s1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((b - 1) * (b + 1))
        = s1 * ((sigmaPE p2 a2 * (b - 1)) * (sigmaPE p3 a3 * (b + 2 - 1))) := by
          have : b + 2 - 1 = b + 1 := by omega
          rw [this]; ring
      _ < s1 * ((p2 ^ a2 * b) * (p3 ^ a3 * (b + 2))) := Nat.mul_lt_mul_of_pos_left hm hs1
      _ = (s1 * b * (b + 2)) * (p2 ^ a2 * p3 ^ a3) := by ring
      _ ≤ (2 * m1 * (b - 1) * (b + 1)) * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_right _ h
      _ = (2 * (m1 * p2 ^ a2 * p3 ^ a3)) * ((b - 1) * (b + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma checkA3Ge2Loop_sound {m2 s2 p3 : ℕ} :
    ∀ (fuel k pa sa : ℕ), pa = p3 ^ k → sa = sigmaPE p3 k →
    checkA3Ge2Loop m2 s2 p3 pa sa fuel = true →
    ∀ {a3 Δ : ℕ}, k ≤ a3 → (Δ = 2 ∨ Δ = 22) →
    m2 * p3 ^ a3 < LIMIT → s2 * sigmaPE p3 a3 = 2 * (m2 * p3 ^ a3) + Δ → 0 < p3 → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _ => by simp [checkA3Ge2Loop] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a3, Δ, hka, hΔ, hn, heq, hp3_pos => by
    unfold checkA3Ge2Loop at hchk
    by_cases hstop : decide (LIMIT ≤ m2 * pa) = true
    · have hsz : LIMIT ≤ m2 * p3 ^ k := hpa ▸ of_decide_eq_true hstop
      have hle : m2 * p3 ^ k ≤ m2 * p3 ^ a3 := Nat.mul_le_mul_left m2 (Nat.pow_le_pow_right hp3_pos hka)
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true, Bool.and_eq_true] at hchk
      by_cases hka_eq : a3 = k
      · subst hka_eq; rw [hpa, hsa] at hchk
        rcases hΔ with rfl | rfl
        · exact (of_decide_eq_true hchk.1.1) heq
        · exact (of_decide_eq_true hchk.1.2) heq
      · exact checkA3Ge2Loop_sound fuel (k + 1) (pa * p3) (sa * p3 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hΔ hn heq hp3_pos

private lemma checkA3_1_sound {m2 s2 p2 p3 delta : ℕ}
    (hchk : checkA3_1 m2 s2 p2 delta = true)
    (hdef : s2 < 2 * m2) (heq : s2 * (p3 + 1) = 2 * m2 * p3 + delta)
    (hp23 : p2 + 2 ≤ p3) (hn : m2 * p3 < LIMIT)
    (hodd : p3 % 2 = 1) (hm3 : p3 % 3 ≠ 2) (hm5 : p3 % 5 ≠ 4) : False := by
  unfold checkA3_1 at hchk
  set D := 2 * m2 - s2
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hDp3 : D * p3 = s2 - delta := by
    have h1 : D * p3 + s2 * p3 = 2 * m2 * p3 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h2 : s2 * p3 + s2 = 2 * m2 * p3 + delta := by linarith
    omega
  have hmod0 : (s2 - delta) % D = 0 := by rw [← hDp3, Nat.mul_mod_right]
  have hdiv : (s2 - delta) / D = p3 := by rw [← hDp3, Nat.mul_div_right _ hD_pos]
  have hchk' : (if ((s2 - delta) % D != 0) = true then true
      else
        let q := (s2 - delta) / D
        decide (q < p2 + 2) || decide (LIMIT ≤ m2 * q) ||
        decide (q % 2 = 0) || decide (q % 3 = 2) || decide (q % 5 = 4)) = true := hchk
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv, Bool.or_eq_true,
    decide_eq_true_eq] at hchk'
  rcases hchk' with ((((h1 | h2) | h3) | h4) | h5)
  · omega
  · omega
  · omega
  · exact hm3 h4
  · exact hm5 h5

private lemma checkM2_sound {m2 s2 p2 p3 a3 Δ : ℕ}
    (hchk : checkM2 m2 s2 p2 = true)
    (hdef : s2 < 2 * m2) (hdef_p3 : 2 ≤ a3 → s2 * (p3 + 1) < 2 * m2 * p3)
    (hp23 : p2 + 2 ≤ p3) (hp3_2 : 2 ≤ p3) (hodd : p3 % 2 = 1) (ha3 : 0 < a3)
    (hn : m2 * p3 ^ a3 < LIMIT) (hab : 2 * (m2 * p3 ^ a3) < s2 * sigmaPE p3 a3)
    (hΔ : Δ = 2 ∨ Δ = 22) (heq : s2 * sigmaPE p3 a3 = 2 * (m2 * p3 ^ a3) + Δ)
    (hm3_a1 : a3 = 1 → p3 % 3 ≠ 2 ∧ p3 % 5 ≠ 4) : False := by
  unfold checkM2 at hchk
  rw [show decide (2 * m2 ≤ s2) = false by simp; omega] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  by_cases ha3_1 : a3 = 1
  · subst ha3_1
    have hsp1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    rw [hsp1, pow_one] at heq
    have hm := hm3_a1 rfl
    rcases hΔ with rfl | rfl
    · exact checkA3_1_sound hchk.1.1 hdef (by linarith) hp23 (by simpa using hn) hodd hm.1 hm.2
    · exact checkA3_1_sound hchk.1.2 hdef (by linarith) hp23 (by simpa using hn) hodd hm.1 hm.2
  · have ha3_ge2 : 2 ≤ a3 := by omega
    have hlt_low : s2 * (p3 + 1) < 2 * m2 * p3 := hdef_p3 ha3_ge2
    have hsp_lt : sigmaPE p3 a3 * (p3 - 1) < p3 ^ a3 * p3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := p3) hp3_2 le_rfl a3
    have hs2_pos : 0 < s2 := by
      by_cases h0 : s2 = 0
      · subst h0; simp at hab
      · omega
    have hmul_ab : (2 * m2 * (p3 - 1)) * p3 ^ a3 < (s2 * p3) * p3 ^ a3 := by
      calc (2 * m2 * (p3 - 1)) * p3 ^ a3 = 2 * (m2 * p3 ^ a3) * (p3 - 1) := by ring
        _ < (s2 * sigmaPE p3 a3) * (p3 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = s2 * (sigmaPE p3 a3 * (p3 - 1)) := by ring
        _ < s2 * (p3 ^ a3 * p3) := Nat.mul_lt_mul_of_pos_left hsp_lt hs2_pos
        _ = (s2 * p3) * p3 ^ a3 := by ring
    have hlt_hi : 2 * m2 * (p3 - 1) < s2 * p3 := Nat.lt_of_mul_lt_mul_right hmul_ab
    set D := 2 * m2 - s2
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hD_lo : s2 < D * p3 := by
      have : D * p3 + s2 * p3 = 2 * m2 * p3 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      linarith
    have hD_hi : D * p3 < s2 + D := by
      have : D * p3 + s2 * p3 = 2 * m2 * p3 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have : 2 * m2 * (p3 - 1) + 2 * m2 = 2 * m2 * p3 := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hp3_eq : p3 = s2 / D + 1 := by
      have hdm : D * (s2 / D) + s2 % D = s2 := Nat.div_add_mod s2 D
      have hrm : s2 % D < D := Nat.mod_lt s2 hD_pos
      have h1 : D * (s2 / D) < D * p3 := by omega
      have h2 : D * p3 < D * (s2 / D + 2) := by rw [Nat.mul_add]; omega
      have h1' := Nat.lt_of_mul_lt_mul_left h1
      have h2' := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hge2 := hchk.2
    unfold checkA3Ge2 at hge2
    dsimp only [D] at hp3_eq
    have hchk2' : (if decide (p3 < p2 + 2) || decide (p3 % 2 = 0) || decide (LIMIT ≤ m2 * p3 * p3) then true
        else checkA3Ge2Loop m2 s2 p3 (p3 * p3) (1 + p3 + p3 * p3) 10) = true := by
      simpa only [← hp3_eq] using hge2
    have hsq_lt : m2 * p3 * p3 < LIMIT := by
      have : p3 * p3 ≤ p3 ^ a3 := by
        calc p3 * p3 = p3 ^ 2 := by ring
          _ ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_ge2
      have : m2 * p3 * p3 ≤ m2 * p3 ^ a3 := by rw [mul_assoc]; exact Nat.mul_le_mul_left m2 this
      omega
    have hcond_f : (decide (p3 < p2 + 2) || decide (p3 % 2 = 0) || decide (LIMIT ≤ m2 * p3 * p3)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hcond_f] at hchk2'
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk2'
    exact checkA3Ge2Loop_sound 10 2 (p3 * p3) (1 + p3 + p3 * p3)
      (by ring) (by simp [sigmaPE]; ring) hchk2' ha3_ge2 hΔ hn heq (by omega)

private lemma checkPow2_sound {m1 s1 p2 : ℕ} (hs1 : 0 < s1) (hp2_2 : 2 ≤ p2) :
    ∀ (fuel k pa sa : ℕ), pa = p2 ^ k → sa = sigmaPE p2 k →
    checkPow2 m1 s1 p2 pa sa fuel = true →
    ∀ {a2 p3 a3 Δ : ℕ}, k ≤ a2 → badSig (sigmaPE p2 a2) = false →
    s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) →
    (2 ≤ a3 → s1 * sigmaPE p2 a2 * (p3 + 1) < 2 * (m1 * p2 ^ a2) * p3) →
    p2 + 2 ≤ p3 → 2 ≤ p3 → p3 % 2 = 1 → 0 < a3 →
    m1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
    2 * (m1 * p2 ^ a2 * p3 ^ a3) < s1 * sigmaPE p2 a2 * sigmaPE p3 a3 →
    (Δ = 2 ∨ Δ = 22) →
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m1 * p2 ^ a2 * p3 ^ a3) + Δ →
    (a3 = 1 → p3 % 3 ≠ 2 ∧ p3 % 5 ≠ 4) → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkPow2] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a2, p3, a3, Δ, hka, hmod, hdef, hdef3, hp23, hp3_2, hodd, ha3, hn, hab, hΔ, heq, hm3 => by
    unfold checkPow2 at hchk
    by_cases hstop : decide (LIMIT ≤ m1 * pa * (p2 + 2)) = true
    · have hsz : LIMIT ≤ m1 * p2 ^ k * (p2 + 2) := hpa ▸ of_decide_eq_true hstop
      have hle : m1 * p2 ^ k * (p2 + 2) ≤ m1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m1 (Nat.pow_le_pow_right (by omega) hka))
          (le_trans hp23 (by simpa using Nat.pow_le_pow_right (by omega) ha3))
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hka_eq : a2 = k
      · subst hka_eq
        have h1 := hchk.1
        rw [hpa, hsa, hmod] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        by_cases hrat : decide (s1 * sigmaPE p2 a2 * (p2 + 2) ≤ 2 * (m1 * p2 ^ a2) * (p2 + 1)) = true
        · have hlt := ab_pow_1 (m2 := m1 * p2 ^ a2) (s2 := s1 * sigmaPE p2 a2) (p3 := p3) (a3 := a3)
            (b := p2 + 2) (Nat.mul_pos hs1 (sigmaPE_pos p2 a2)) (by omega) hp23
            (by have := of_decide_eq_true hrat; simpa [Nat.add_sub_cancel] using this)
          omega
        · rw [if_neg hrat] at h1
          exact checkM2_sound h1 hdef hdef3 hp23 hp3_2 hodd ha3 hn hab hΔ heq hm3
      · exact checkPow2_sound hs1 hp2_2 fuel (k + 1) (pa * p2) (sa * p2 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hmod hdef hdef3 hp23 hp3_2 hodd ha3 hn hab hΔ heq hm3

private lemma checkP2_sound {m1 s1 : ℕ} (hs1 : 0 < s1) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, 2 ≤ x) →
    checkP2 m1 s1 L = true →
    ∀ {p2 a2 p3 a3 Δ : ℕ}, p2 ∈ L → 0 < a2 → badSig (sigmaPE p2 a2) = false →
    s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) →
    (2 ≤ a3 → s1 * sigmaPE p2 a2 * (p3 + 1) < 2 * (m1 * p2 ^ a2) * p3) →
    p2 + 2 ≤ p3 → 2 ≤ p3 → p3 % 2 = 1 → 0 < a3 →
    m1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
    2 * (m1 * p2 ^ a2 * p3 ^ a3) < s1 * sigmaPE p2 a2 * sigmaPE p3 a3 →
    (Δ = 2 ∨ Δ = 22) →
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m1 * p2 ^ a2 * p3 ^ a3) + Δ →
    (a3 = 1 → p3 % 3 ≠ 2 ∧ p3 % 5 ≠ 4) → False
  | [], _, _, _, _, _, _, _, _, hp2, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hp2
  | c :: rest, hasc, hge2, hchk, p2, a2, p3, a3, Δ, hp2, ha2, hmod, hdef, hdef3, hp23, hp3_2, hodd, ha3, hn, hab, hΔ, heq, hm3 => by
    have hc_le : c ≤ p2 := by
      rcases List.mem_cons.mp hp2 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p2 hr)
    have hc2 : 2 ≤ c := hge2 c List.mem_cons_self
    unfold checkP2 at hchk
    by_cases hstop : (decide (LIMIT ≤ m1 * c * (c + 2)) ||
        decide (s1 * c * (c + 2) ≤ 2 * m1 * (c - 1) * (c + 1))) = true
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hsize | hr
      · have hle : m1 * c * (c + 2) ≤ m1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left m1 (le_trans hc_le (by simpa using Nat.pow_le_pow_right (by omega) ha2)))
            (le_trans (by omega : c + 2 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega) ha3))
        exact absurd (lt_of_le_of_lt (le_trans hsize hle) hn) (lt_irrefl _)
      · have hlt := ab_pow_2 (a2 := a2) (a3 := a3) hs1 hc2 hc_le hp23 hr
        omega
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hp2 with rfl | hr
      · exact checkPow2_sound hs1 hc2 8 1 p2 (1 + p2) (pow_one p2).symm (by simp [sigmaPE])
          hchk.1 ha2 hmod hdef hdef3 hp23 hp3_2 hodd ha3 hn hab hΔ heq hm3
      · exact checkP2_sound hs1 rest (ascB_tail hasc)
          (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
          hchk.2 hr ha2 hmod hdef hdef3 hp23 hp3_2 hodd ha3 hn hab hΔ heq hm3

private lemma checkPow1_sound {m0 s0 p1 : ℕ} {rest : List ℕ} (hs0 : 0 < s0) (hp1_2 : 2 ≤ p1)
    (hasc : ascB rest = true) (hge2 : ∀ x ∈ rest, 2 ≤ x) :
    ∀ (fuel k pa sa : ℕ), pa = p1 ^ k → sa = sigmaPE p1 k →
    checkPow1 m0 s0 p1 rest pa sa fuel = true →
    ∀ {a1 p2 a2 p3 a3 Δ : ℕ}, k ≤ a1 → p2 ∈ rest → 0 < a2 →
    badSig (sigmaPE p1 a1) = false → badSig (sigmaPE p2 a2) = false →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (m0 * p1 ^ a1 * p2 ^ a2) →
    (2 ≤ a3 → s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) < 2 * (m0 * p1 ^ a1 * p2 ^ a2) * p3) →
    p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → 2 ≤ p3 → p3 % 2 = 1 → 0 < a3 →
    m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
    2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 →
    (Δ = 2 ∨ Δ = 22) →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ →
    (a3 = 1 → p3 % 3 ≠ 2 ∧ p3 % 5 ≠ 4) → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkPow1] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a1, p2, a2, p3, a3, Δ, hka, hp2, ha2, hmod1, hmod2, hdef, hdef3, hp12, hp23, hp3_2, hodd, ha3, hn, hab, hΔ, heq, hm3 => by
    unfold checkPow1 at hchk
    by_cases hstop : decide (LIMIT ≤ m0 * pa * (p1 + 2) * (p1 + 4)) = true
    · have hsz : LIMIT ≤ m0 * p1 ^ k * (p1 + 2) * (p1 + 4) := hpa ▸ of_decide_eq_true hstop
      have hle : m0 * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m0 (Nat.pow_le_pow_right (by omega) hka))
          (le_trans hp12 (by simpa using Nat.pow_le_pow_right (by omega) ha2)))
          (le_trans (by omega : p1 + 4 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega) ha3))
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hka_eq : a1 = k
      · subst hka_eq
        have h1 := hchk.1
        rw [hpa, hsa, hmod1] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hs1_pos : 0 < s0 * sigmaPE p1 a1 := Nat.mul_pos hs0 (sigmaPE_pos p1 a1)
        by_cases hrat : decide (s0 * sigmaPE p1 a1 * (p1 + 2) * (p1 + 4) ≤ 2 * (m0 * p1 ^ a1) * (p1 + 1) * (p1 + 3)) = true
        · have hlt := ab_pow_2 (a2 := a2) (a3 := a3) hs1_pos (b := p1 + 2) (by omega) hp12 hp23
            (by have := of_decide_eq_true hrat; simpa [Nat.add_sub_cancel] using this)
          omega
        · rw [if_neg hrat] at h1
          exact checkP2_sound hs1_pos rest hasc hge2 h1 hp2 ha2 hmod2 hdef hdef3 hp23 hp3_2 hodd ha3 hn hab hΔ heq hm3
      · exact checkPow1_sound hs0 hp1_2 hasc hge2 fuel (k + 1) (pa * p1) (sa * p1 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hp2 ha2 hmod1 hmod2 hdef hdef3 hp12 hp23 hp3_2 hodd ha3 hn hab hΔ heq hm3

private lemma checkP1_sound {m0 s0 : ℕ} (hs0 : 0 < s0) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, 2 ≤ x) →
    checkP1 m0 s0 L = true →
    ∀ {p1 a1 p2 a2 p3 a3 Δ : ℕ}, p1 ∈ L → p1 < 112 → p2 ∈ L → 0 < a1 → 0 < a2 →
    badSig (sigmaPE p1 a1) = false → badSig (sigmaPE p2 a2) = false →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (m0 * p1 ^ a1 * p2 ^ a2) →
    (2 ≤ a3 → s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) < 2 * (m0 * p1 ^ a1 * p2 ^ a2) * p3) →
    p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → 2 ≤ p3 → p3 % 2 = 1 → 0 < a3 →
    m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
    2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 →
    (Δ = 2 ∨ Δ = 22) →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 = 2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) + Δ →
    (a3 = 1 → p3 % 3 ≠ 2 ∧ p3 % 5 ≠ 4) → False
  | [], _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkP1] at hchk
  | c :: rest, hasc, hge2, hchk, p1, a1, p2, a2, p3, a3, Δ, hp1, hp1_lt, hp2, ha1, ha2, hmod1, hmod2, hdef, hdef3, hp12, hp23, hp3_2, hodd, ha3, hn, hab, hΔ, heq, hm3 => by
    have hc_le : c ≤ p1 := by
      rcases List.mem_cons.mp hp1 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p1 hr)
    have hc2 : 2 ≤ c := hge2 c List.mem_cons_self
    unfold checkP1 at hchk
    by_cases h112 : decide (112 ≤ c) = true
    · have := of_decide_eq_true h112; omega
    · rw [if_neg h112, Bool.and_eq_true] at hchk
      have hp2' : p2 ∈ rest := by
        rcases List.mem_cons.mp hp2 with rfl | hr
        · omega
        · exact hr
      rcases List.mem_cons.mp hp1 with rfl | hr
      · exact checkPow1_sound hs0 hc2 (ascB_tail hasc)
          (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
          8 1 p1 (1 + p1) (pow_one p1).symm (by simp [sigmaPE])
          hchk.1 ha1 hp2' ha2 hmod1 hmod2 hdef hdef3 hp12 hp23 hp3_2 hodd ha3 hn hab hΔ heq hm3
      · exact checkP1_sound hs0 rest (ascB_tail hasc)
          (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
          hchk.2 hr hp1_lt hp2' ha1 ha2 hmod1 hmod2 hdef hdef3 hp12 hp23 hp3_2 hodd ha3 hn hab hΔ heq hm3

-- Primitive abundance deficiency helpers for m2 and m2 * p3
private lemma m2_and_m2p3_deficient {e5 e37 e41 e43 p1 a1 p2 a2 p3 a3 n : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_ge : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha3 : 0 < a3)
    (hn_eq : n = 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hPrim : ∀ d ∈ n.properDivisors, d.Deficient) :
    (13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)) ∧
    (2 ≤ a3 →
      13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) <
      2 * (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) * p3) := by
  refine ⟨?_, ?_⟩
  · let ml : List (ℕ × ℕ) := [(3, 2), (5, e5), (37, e37), (41, e41), (43, e43), (p1, a1), (p2, a2)]
    let m := (ml.map fun ((p, k) : ℕ × ℕ) => p ^ k).prod
    have hm_eq : m = 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 := by
      dsimp only [m, ml]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm_pos : 0 < m := by
      rw [hm_eq]; have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 37) e37
      have h3 := pow_pos (by decide : 0 < 41) e41; have h4 := pow_pos (by decide : 0 < 43) e43
      have h5 := pow_pos hp1_p.pos a1; have h6 := pow_pos hp2_p.pos a2; positivity
    have hm_mem : m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq, ← hm_eq]
      exact ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm_pos (one_lt_pow₀ hp3_p.one_lt (by omega))⟩
    have hm_def : ∑ d ∈ m.properDivisors, d < m := hPrim m hm_mem
    have hm_div : ∑ d ∈ m.divisors, d < 2 * m := by
      have hs : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
        rw [← Nat.insert_self_properDivisors hm_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      omega
    have hm_pr : ∀ x ∈ ml, x.1.Prime := by
      intro x hx; simp only [ml, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp; decide
      · simp; decide
      · simp; decide
      · simp; decide
      · simp; decide
      · exact hp1_p
      · exact hp2_p
    have hm_pw : ml.Pairwise (fun x y => x.1 < y.1) := by
      simp only [ml, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega⟩,
              ⟨by omega, by omega⟩,
              by omega,
              ⟨fun _ h => False.elim h, List.Pairwise.nil⟩⟩
    have hm_sig : ∑ d ∈ m.divisors, d =
        13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
      have h := sum_divisors_eq_prod_sigmaPE ml hm_pr hm_pw
      dsimp only [m]; rw [h]; dsimp only [ml]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3 : sigmaPE 3 2 = 13 := by decide
      rw [h3]; ring
    rw [hm_sig, hm_eq] at hm_div; exact hm_div
  · intro ha3_ge2
    let ml : List (ℕ × ℕ) := [(3, 2), (5, e5), (37, e37), (41, e41), (43, e43), (p1, a1), (p2, a2), (p3, 1)]
    let m := (ml.map fun ((p, k) : ℕ × ℕ) => p ^ k).prod
    have hm_eq : m = (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) * p3 := by
      dsimp only [m, ml]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm_pos : 0 < m := by
      rw [hm_eq]; have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 37) e37
      have h3 := pow_pos (by decide : 0 < 41) e41; have h4 := pow_pos (by decide : 0 < 43) e43
      have h5 := pow_pos hp1_p.pos a1; have h6 := pow_pos hp2_p.pos a2; have h7 := hp3_p.pos; positivity
    have hm_mem : m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq, hm_eq]
      refine ⟨Nat.mul_dvd_mul_left _ (by simpa using Nat.pow_dvd_pow p3 ha3), ?_⟩
      have hp3_lt : p3 < p3 ^ a3 := by
        calc p3 < p3 * p3 := by nlinarith [hp3_p.two_le]
          _ = p3 ^ 2 := by ring
          _ ≤ p3 ^ a3 := Nat.pow_le_pow_right hp3_p.pos ha3_ge2
      exact Nat.mul_lt_mul_of_pos_left hp3_lt (by
        have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 37) e37
        have h3 := pow_pos (by decide : 0 < 41) e41; have h4 := pow_pos (by decide : 0 < 43) e43
        have h5 := pow_pos hp1_p.pos a1; have h6 := pow_pos hp2_p.pos a2; positivity)
    have hm_def : ∑ d ∈ m.properDivisors, d < m := hPrim m hm_mem
    have hm_div : ∑ d ∈ m.divisors, d < 2 * m := by
      have hs : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
        rw [← Nat.insert_self_properDivisors hm_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      omega
    have hm_pr : ∀ x ∈ ml, x.1.Prime := by
      intro x hx; simp only [ml, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp; decide
      · simp; decide
      · simp; decide
      · simp; decide
      · simp; decide
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
    have hm_pw : ml.Pairwise (fun x y => x.1 < y.1) := by
      simp only [ml, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega, by omega⟩,
              ⟨by omega, by omega, by omega⟩,
              ⟨by omega, by omega⟩,
              by omega,
              ⟨fun _ h => False.elim h, List.Pairwise.nil⟩⟩
    have hm_sig : ∑ d ∈ m.divisors, d =
        13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * (p3 + 1) := by
      have h := sum_divisors_eq_prod_sigmaPE ml hm_pr hm_pw
      dsimp only [m]; rw [h]; dsimp only [ml]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3 : sigmaPE 3 2 = 13 := by decide
      have h4 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
      rw [h3, h4]; ring
    rw [hm_sig, hm_eq] at hm_div; linarith

private lemma refute_delta_36
    {e5 e37 e41 e43 p1 a1 p2 a2 p3 a3 n : ℕ}
    (he5_lo : 2 ≤ e5) (he37_lo : 1 ≤ e37) (he41_lo : 1 ≤ e41) (he43_lo : 1 ≤ e43)
    (hp1_lo : 47 ≤ p1) (hp2_lo : 53 ≤ p2) (hp3_lo : 59 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hn_eq : n = 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT)
    (hn_odd : Odd n)
    (hsig_add : ∑ d ∈ n.divisors, d = 2 * n + 36) : False := by
  have hn4 : ¬ (4 ∣ ∑ d ∈ n.divisors, d) := by
    intro h4; rcases hn_odd with ⟨u, hu⟩; rcases h4 with ⟨w, hw⟩; omega
  have hnot_two_odd : ∀ {x y : ℕ}, x * y ∣ ∑ d ∈ n.divisors, d → 2 ∣ x → ¬ (2 ∣ y) := by
    intro x y hxy hx hy; exact hn4 (dvd_trans (Nat.mul_dvd_mul hx hy) hxy)
  have hodd_even : ∀ {p e : ℕ}, Odd p → e % 2 = 1 → 2 ∣ sigmaPE p e := by
    intro p e hp he; have := sigmaPE_mod_two hp e; exact Nat.dvd_of_mod_eq_zero (by omega)
  have h5_odd  : Odd 5  := by decide
  have h37_odd : Odd 37 := by decide
  have h41_odd : Odd 41 := by decide
  have h43_odd : Odd 43 := by decide
  have he5_even : e5 % 2 = 0 := by
    by_contra ho
    have h2_5 : 2 ∣ sigmaPE 5 e5 := hodd_even h5_odd (by omega)
    have h0 : e37 % 2 = 0 := by
      by_contra h; exact hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) h2_5 (hodd_even h37_odd (by omega))
    have h1 : e41 % 2 = 0 := by
      by_contra h; exact hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) h2_5 (hodd_even h41_odd (by omega))
    have h2 : e43 % 2 = 0 := by
      by_contra h; exact hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) h2_5 (hodd_even h43_odd (by omega))
    have h3 : a1 % 2 = 0 := by
      by_contra h; exact hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) h2_5 (hodd_even hp1_odd (by omega))
    have h4 : a2 % 2 = 0 := by
      by_contra h; exact hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p3 a3, by ring⟩) h2_5 (hodd_even hp2_odd (by omega))
    have h5 : a3 % 2 = 0 := by
      by_contra h; exact hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩) h2_5 (hodd_even hp3_odd (by omega))
    have hle : 9 * 5 ^ 3 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) (by omega)))
        (le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega))))
        (le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega))))
        (le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega)))
    have hcap : LIMIT ≤ 9 * 5 ^ 3 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 := by norm_num [LIMIT]
    exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
  have hexactly_one_odd :
      (e37 % 2 = 1 ∧ e41 % 2 = 0 ∧ e43 % 2 = 0 ∧ a1 % 2 = 0 ∧ a2 % 2 = 0 ∧ a3 % 2 = 0) ∨
      (e37 % 2 = 0 ∧ e41 % 2 = 1 ∧ e43 % 2 = 0 ∧ a1 % 2 = 0 ∧ a2 % 2 = 0 ∧ a3 % 2 = 0) ∨
      (e37 % 2 = 0 ∧ e41 % 2 = 0 ∧ e43 % 2 = 1 ∧ a1 % 2 = 0 ∧ a2 % 2 = 0 ∧ a3 % 2 = 0) ∨
      (e37 % 2 = 0 ∧ e41 % 2 = 0 ∧ e43 % 2 = 0 ∧ a1 % 2 = 1 ∧ a2 % 2 = 0 ∧ a3 % 2 = 0) ∨
      (e37 % 2 = 0 ∧ e41 % 2 = 0 ∧ e43 % 2 = 0 ∧ a1 % 2 = 0 ∧ a2 % 2 = 1 ∧ a3 % 2 = 0) ∨
      (e37 % 2 = 0 ∧ e41 % 2 = 0 ∧ e43 % 2 = 0 ∧ a1 % 2 = 0 ∧ a2 % 2 = 0 ∧ a3 % 2 = 1) := by
    have h_not_all_ev : ¬ (e37 % 2 = 0 ∧ e41 % 2 = 0 ∧ e43 % 2 = 0 ∧ a1 % 2 = 0 ∧ a2 % 2 = 0 ∧ a3 % 2 = 0) := by
      rintro ⟨h0, h1, h2, h3, h4, h5⟩
      have ho_ev : ∀ {p e : ℕ}, Odd p → e % 2 = 0 → Odd (sigmaPE p e) := fun {p e} hp he =>
        Nat.odd_iff.mpr (by have := sigmaPE_mod_two hp e; omega)
      have hso : Odd (∑ d ∈ n.divisors, d) := by
        rw [hsig_eq]
        exact (((((((by decide : Odd 13).mul (ho_ev h5_odd he5_even)).mul (ho_ev h37_odd h0)).mul
          (ho_ev h41_odd h1)).mul (ho_ev h43_odd h2)).mul (ho_ev hp1_odd h3)).mul
          (ho_ev hp2_odd h4)).mul (ho_ev hp3_odd h5)
      rcases hso with ⟨k, hk⟩; omega
    have h01 : ¬ (e37 % 2 = 1 ∧ e41 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) (hodd_even h37_odd h) (hodd_even h41_odd h')
    have h02 : ¬ (e37 % 2 = 1 ∧ e43 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) (hodd_even h37_odd h) (hodd_even h43_odd h')
    have h03 : ¬ (e37 % 2 = 1 ∧ a1 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) (hodd_even h37_odd h) (hodd_even hp1_odd h')
    have h04 : ¬ (e37 % 2 = 1 ∧ a2 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p3 a3, by ring⟩) (hodd_even h37_odd h) (hodd_even hp2_odd h')
    have h05 : ¬ (e37 % 2 = 1 ∧ a3 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩) (hodd_even h37_odd h) (hodd_even hp3_odd h')
    have h12 : ¬ (e41 % 2 = 1 ∧ e43 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) (hodd_even h41_odd h) (hodd_even h43_odd h')
    have h13 : ¬ (e41 % 2 = 1 ∧ a1 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) (hodd_even h41_odd h) (hodd_even hp1_odd h')
    have h14 : ¬ (e41 % 2 = 1 ∧ a2 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p3 a3, by ring⟩) (hodd_even h41_odd h) (hodd_even hp2_odd h')
    have h15 : ¬ (e41 % 2 = 1 ∧ a3 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩) (hodd_even h41_odd h) (hodd_even hp3_odd h')
    have h23 : ¬ (e43 % 2 = 1 ∧ a1 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) (hodd_even h43_odd h) (hodd_even hp1_odd h')
    have h24 : ¬ (e43 % 2 = 1 ∧ a2 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE p1 a1 * sigmaPE p3 a3, by ring⟩) (hodd_even h43_odd h) (hodd_even hp2_odd h')
    have h25 : ¬ (e43 % 2 = 1 ∧ a3 % 2 = 1)  := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩) (hodd_even h43_odd h) (hodd_even hp3_odd h')
    have h34 : ¬ (a1 % 2 = 1 ∧ a2 % 2 = 1)   := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p3 a3, by ring⟩) (hodd_even hp1_odd h) (hodd_even hp2_odd h')
    have h35 : ¬ (a1 % 2 = 1 ∧ a3 % 2 = 1)   := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p2 a2, by ring⟩) (hodd_even hp1_odd h) (hodd_even hp3_odd h')
    have h45 : ¬ (a2 % 2 = 1 ∧ a3 % 2 = 1)   := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1, by ring⟩) (hodd_even hp2_odd h) (hodd_even hp3_odd h')
    rcases Nat.mod_two_eq_zero_or_one e37 with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one e41 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one e43 with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one a1  with h3 | h3 <;>
    rcases Nat.mod_two_eq_zero_or_one a2  with h4 | h4 <;>
    rcases Nat.mod_two_eq_zero_or_one a3  with h5 | h5 <;>
    first
    | exact Or.inl ⟨h0, h1, h2, h3, h4, h5⟩
    | exact Or.inr (Or.inl ⟨h0, h1, h2, h3, h4, h5⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4, h5⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4, h5⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3, h4, h5⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, h4, h5⟩))))
    | exact False.elim (h_not_all_ev ⟨h0, h1, h2, h3, h4, h5⟩)
    | exact False.elim (h01 ⟨h0, h1⟩)
    | exact False.elim (h02 ⟨h0, h2⟩)
    | exact False.elim (h03 ⟨h0, h3⟩)
    | exact False.elim (h04 ⟨h0, h4⟩)
    | exact False.elim (h05 ⟨h0, h5⟩)
    | exact False.elim (h12 ⟨h1, h2⟩)
    | exact False.elim (h13 ⟨h1, h3⟩)
    | exact False.elim (h14 ⟨h1, h4⟩)
    | exact False.elim (h15 ⟨h1, h5⟩)
    | exact False.elim (h23 ⟨h2, h3⟩)
    | exact False.elim (h24 ⟨h2, h4⟩)
    | exact False.elim (h25 ⟨h2, h5⟩)
    | exact False.elim (h34 ⟨h3, h4⟩)
    | exact False.elim (h35 ⟨h3, h5⟩)
    | exact False.elim (h45 ⟨h4, h5⟩)
  have hprod6_ge_gen : ∀ (e0 e1 e2 e3 e4 e5' : ℕ), 1 ≤ e0 → 1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 → 1 ≤ e5' →
      ((e0 % 2 = 1 ∧ e1 % 2 = 0 ∧ e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5' % 2 = 0) ∨
       (e0 % 2 = 0 ∧ e1 % 2 = 1 ∧ e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5' % 2 = 0) ∨
       (e0 % 2 = 0 ∧ e1 % 2 = 0 ∧ e2 % 2 = 1 ∧ e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5' % 2 = 0) ∨
       (e0 % 2 = 0 ∧ e1 % 2 = 0 ∧ e2 % 2 = 0 ∧ e3 % 2 = 1 ∧ e4 % 2 = 0 ∧ e5' % 2 = 0) ∨
       (e0 % 2 = 0 ∧ e1 % 2 = 0 ∧ e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e4 % 2 = 1 ∧ e5' % 2 = 0) ∨
       (e0 % 2 = 0 ∧ e1 % 2 = 0 ∧ e2 % 2 = 0 ∧ e3 % 2 = 0 ∧ e4 % 2 = 0 ∧ e5' % 2 = 1)) →
      37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ≤
        37 ^ e0 * 41 ^ e1 * 43 ^ e2 * p1 ^ e3 * p2 ^ e4 * p3 ^ e5' := by
    intro e0 e1 e2 e3 e4 e5' he0 he1 he2 he3 he4 he5' hpar
    have l0 : 37 ≤ 37 ^ e0 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he0
    have l1 : 41 ≤ 41 ^ e1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 41) he1
    have l2 : 43 ≤ 43 ^ e2 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he2
    have l3 : 47 ≤ p1 ^ e3 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos he3)
    have l4 : 53 ≤ p2 ^ e4 := le_trans hp2_lo (by simpa using Nat.pow_le_pow_right hp2_p.pos he4)
    have l5 : 59 ≤ p3 ^ e5' := le_trans hp3_lo (by simpa using Nat.pow_le_pow_right hp3_p.pos he5')
    rcases hpar with ⟨_, h1, h2, h3, h4, h5⟩ | ⟨h0, _, h2, h3, h4, h5⟩ | ⟨h0, h1, _, h3, h4, h5⟩ |
                     ⟨h0, h1, h2, _, h4, h5⟩ | ⟨h0, h1, h2, h3, _, h5⟩ | ⟨h0, h1, h2, h3, h4, _⟩
    · have q1 := Nat.pow_le_pow_right (by decide : 0 < 41) (by omega : 2 ≤ e1)
      have q2 := Nat.pow_le_pow_right (by decide : 0 < 43) (by omega : 2 ≤ e2)
      have q3 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ e3))
      have q4 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ e4))
      have q5 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ e5'))
      calc 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ≤ 37 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 := by norm_num
        _ ≤ 37 ^ e0 * 41 ^ e1 * 43 ^ e2 * p1 ^ e3 * p2 ^ e4 * p3 ^ e5' :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul l0 q1) q2) q3) q4) q5
    · have q0 := Nat.pow_le_pow_right (by decide : 0 < 37) (by omega : 2 ≤ e0)
      have q2 := Nat.pow_le_pow_right (by decide : 0 < 43) (by omega : 2 ≤ e2)
      have q3 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ e3))
      have q4 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ e4))
      have q5 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ e5'))
      calc 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ≤ 37 ^ 2 * 41 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 := by norm_num
        _ ≤ 37 ^ e0 * 41 ^ e1 * 43 ^ e2 * p1 ^ e3 * p2 ^ e4 * p3 ^ e5' :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q0 l1) q2) q3) q4) q5
    · have q0 := Nat.pow_le_pow_right (by decide : 0 < 37) (by omega : 2 ≤ e0)
      have q1 := Nat.pow_le_pow_right (by decide : 0 < 41) (by omega : 2 ≤ e1)
      have q3 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ e3))
      have q4 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ e4))
      have q5 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ e5'))
      calc 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ≤ 37 ^ 2 * 41 ^ 2 * 43 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 := by norm_num
        _ ≤ 37 ^ e0 * 41 ^ e1 * 43 ^ e2 * p1 ^ e3 * p2 ^ e4 * p3 ^ e5' :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q0 q1) l2) q3) q4) q5
    · have q0 := Nat.pow_le_pow_right (by decide : 0 < 37) (by omega : 2 ≤ e0)
      have q1 := Nat.pow_le_pow_right (by decide : 0 < 41) (by omega : 2 ≤ e1)
      have q2 := Nat.pow_le_pow_right (by decide : 0 < 43) (by omega : 2 ≤ e2)
      have q4 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ e4))
      have q5 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ e5'))
      calc 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ≤ 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 * 53 ^ 2 * 59 ^ 2 := by norm_num
        _ ≤ 37 ^ e0 * 41 ^ e1 * 43 ^ e2 * p1 ^ e3 * p2 ^ e4 * p3 ^ e5' :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q0 q1) q2) l3) q4) q5
    · have q0 := Nat.pow_le_pow_right (by decide : 0 < 37) (by omega : 2 ≤ e0)
      have q1 := Nat.pow_le_pow_right (by decide : 0 < 41) (by omega : 2 ≤ e1)
      have q2 := Nat.pow_le_pow_right (by decide : 0 < 43) (by omega : 2 ≤ e2)
      have q3 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ e3))
      have q5 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ e5'))
      calc 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ≤ 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 * 59 ^ 2 := by norm_num
        _ ≤ 37 ^ e0 * 41 ^ e1 * 43 ^ e2 * p1 ^ e3 * p2 ^ e4 * p3 ^ e5' :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q0 q1) q2) q3) l4) q5
    · have q0 := Nat.pow_le_pow_right (by decide : 0 < 37) (by omega : 2 ≤ e0)
      have q1 := Nat.pow_le_pow_right (by decide : 0 < 41) (by omega : 2 ≤ e1)
      have q2 := Nat.pow_le_pow_right (by decide : 0 < 43) (by omega : 2 ≤ e2)
      have q3 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ e3))
      have q4 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ e4))
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q0 q1) q2) q3) q4) l5
  have hprod6_ge := hprod6_ge_gen e37 e41 e43 a1 a2 a3 he37_lo he41_lo he43_lo ha1 ha2 ha3 hexactly_one_odd
  have he5_eq2 : e5 = 2 := by
    by_contra hne
    have h4 : 5 ^ 4 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 9 * 5 ^ 4 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) ≤ n := by
      have : n = (9 * 5 ^ e5) * (37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 9 h4) hprod6_ge
    have hcap : LIMIT ≤ 9 * 5 ^ 4 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) := by norm_num [LIMIT]
    exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
  subst he5_eq2
  have hall_le2 : e37 ≤ 2 ∧ e41 ≤ 2 ∧ e43 ≤ 2 ∧ a1 ≤ 2 ∧ a2 ≤ 2 ∧ a3 ≤ 2 := by
    have hkill : 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) ≤
        37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 → False := by
      intro hm
      have hcap : LIMIT ≤ 9 * 25 * (37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59)) := by norm_num [LIMIT]
      have hnm : n = 9 * 25 * (37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
      have hle : 9 * 25 * (37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59)) ≤ n := by
        rw [hnm]; exact Nat.mul_le_mul_left _ hm
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    have hmod_sub2 : ∀ {x : ℕ}, 3 ≤ x → (x - 2) % 2 = x % 2 := fun {x} _ => by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra h; have h3 : 3 ≤ e37 := by omega
      have hbase := hprod6_ge_gen (e37 - 2) e41 e43 a1 a2 a3 (by omega) he41_lo he43_lo ha1 ha2 ha3 (by rwa [hmod_sub2 h3])
      have hpow : 37 ^ e37 = 37 ^ 2 * 37 ^ (e37 - 2) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hbig : 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) ≤ 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        calc 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59)
            ≤ 37 ^ 2 * (37 ^ (e37 - 2) * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left _ hbase
          _ = 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hpow]; ring
      exact hkill hbig
    · by_contra h; have h3 : 3 ≤ e41 := by omega
      have hbase := hprod6_ge_gen e37 (e41 - 2) e43 a1 a2 a3 he37_lo (by omega) he43_lo ha1 ha2 ha3 (by rwa [hmod_sub2 h3])
      have hpow : 41 ^ e41 = 41 ^ 2 * 41 ^ (e41 - 2) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hbig : 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) ≤ 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        calc 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59)
            ≤ 41 ^ 2 * (37 ^ e37 * 41 ^ (e41 - 2) * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul (by decide) hbase
          _ = 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hpow]; ring
      exact hkill hbig
    · by_contra h; have h3 : 3 ≤ e43 := by omega
      have hbase := hprod6_ge_gen e37 e41 (e43 - 2) a1 a2 a3 he37_lo he41_lo (by omega) ha1 ha2 ha3 (by rwa [hmod_sub2 h3])
      have hpow : 43 ^ e43 = 43 ^ 2 * 43 ^ (e43 - 2) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hbig : 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) ≤ 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        calc 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59)
            ≤ 43 ^ 2 * (37 ^ e37 * 41 ^ e41 * 43 ^ (e43 - 2) * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul (by decide) hbase
          _ = 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hpow]; ring
      exact hkill hbig
    · by_contra h; have h3 : 3 ≤ a1 := by omega
      have hbase := hprod6_ge_gen e37 e41 e43 (a1 - 2) a2 a3 he37_lo he41_lo he43_lo (by omega) ha2 ha3 (by rwa [hmod_sub2 h3])
      have hpow : p1 ^ a1 = p1 ^ 2 * p1 ^ (a1 - 2) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hbig : 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) ≤ 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        calc 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59)
            ≤ p1 ^ 2 * (37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ (a1 - 2) * p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hbase
          _ = 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hpow]; ring
      exact hkill hbig
    · by_contra h; have h3 : 3 ≤ a2 := by omega
      have hbase := hprod6_ge_gen e37 e41 e43 a1 (a2 - 2) a3 he37_lo he41_lo he43_lo ha1 (by omega) ha3 (by rwa [hmod_sub2 h3])
      have hpow : p2 ^ a2 = p2 ^ 2 * p2 ^ (a2 - 2) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hbig : 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) ≤ 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        calc 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59)
            ≤ p2 ^ 2 * (37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ (a2 - 2) * p3 ^ a3) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hbase
          _ = 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hpow]; ring
      exact hkill hbig
    · by_contra h; have h3 : 3 ≤ a3 := by omega
      have hbase := hprod6_ge_gen e37 e41 e43 a1 a2 (a3 - 2) he37_lo he41_lo he43_lo ha1 ha2 (by omega) (by rwa [hmod_sub2 h3])
      have hpow : p3 ^ a3 = p3 ^ 2 * p3 ^ (a3 - 2) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hbig : 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59) ≤ 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        calc 37 ^ 2 * (37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59)
            ≤ p3 ^ 2 * (37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ (a3 - 2)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hbase
          _ = 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [hpow]; ring
      exact hkill hbig
  have hck := check36All_ok
  dsimp only [check36All] at hck
  simp only [Bool.and_eq_true] at hck
  have hs52   : sigmaPE 5 2  = 31   := by decide
  have hs37_1 : sigmaPE 37 1 = 38   := by decide
  have hs37_2 : sigmaPE 37 2 = 1407 := by decide
  have hs41_1 : sigmaPE 41 1 = 42   := by decide
  have hs41_2 : sigmaPE 41 2 = 1723 := by decide
  have hs43_1 : sigmaPE 43 1 = 44   := by decide
  have hs43_2 : sigmaPE 43 2 = 1893 := by decide
  have hp3_lt169 : p3 < 169 := by
    by_contra hge
    have h3 : 169 ≤ p3 := by omega
    rcases hexactly_one_odd with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
                                 ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩
    · have : e37 = 1 ∧ e41 = 2 ∧ e43 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 2 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hle : 9 * 5 ^ 2 * 37 ^ 1 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 169 ^ 2 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_lo 2)) (Nat.pow_le_pow_left hp2_lo 2)) (Nat.pow_le_pow_left h3 2)
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 1 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 169 ^ 2 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    · have : e37 = 2 ∧ e41 = 1 ∧ e43 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 2 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hle : 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 1 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 169 ^ 2 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_lo 2)) (Nat.pow_le_pow_left hp2_lo 2)) (Nat.pow_le_pow_left h3 2)
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 1 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 169 ^ 2 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    · have : e37 = 2 ∧ e41 = 2 ∧ e43 = 1 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 2 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hle : 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 1 * 47 ^ 2 * 53 ^ 2 * 169 ^ 2 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_lo 2)) (Nat.pow_le_pow_left hp2_lo 2)) (Nat.pow_le_pow_left h3 2)
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 1 * 47 ^ 2 * 53 ^ 2 * 169 ^ 2 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    · have : e37 = 2 ∧ e41 = 2 ∧ e43 = 2 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 2 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hle : 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 1 * 53 ^ 2 * 169 ^ 2 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_lo 1)) (Nat.pow_le_pow_left hp2_lo 2)) (Nat.pow_le_pow_left h3 2)
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 1 * 53 ^ 2 * 169 ^ 2 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    · have : e37 = 2 ∧ e41 = 2 ∧ e43 = 2 ∧ a1 = 2 ∧ a2 = 1 ∧ a3 = 2 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hle : 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 1 * 169 ^ 2 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_lo 2)) (Nat.pow_le_pow_left hp2_lo 1)) (Nat.pow_le_pow_left h3 2)
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 1 * 169 ^ 2 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    · have : e37 = 2 ∧ e41 = 2 ∧ e43 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 1 := by omega
      rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hle : 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 169 ^ 1 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp1_lo 2)) (Nat.pow_le_pow_left hp2_lo 2)) (Nat.pow_le_pow_left h3 1)
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 169 ^ 1 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
  have hm1 := mem_primes169 hp1_p hp1_lo (by omega)
  have hm2 := mem_primes169 hp2_p (by omega) (by omega)
  have hm3 := mem_primes169 hp3_p (by omega) hp3_lt169
  rw [hsig_eq, hn_eq, hs52] at hsig_add
  rw [hn_eq] at hn_lt
  rcases hexactly_one_odd with ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
                               ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩
  · have : e37 = 1 ∧ e41 = 2 ∧ e43 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hs37_1, hs41_2, hs43_2] at hsig_add
    exact check36_1_sound primes169 primes169_asc hck.1.1.1.1.1 hm1 hm2 hm3 hp12 hp23
      (by convert hn_lt using 1; ring) (by convert hsig_add using 1; ring)
  · have : e37 = 2 ∧ e41 = 1 ∧ e43 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hs37_2, hs41_1, hs43_2] at hsig_add
    exact check36_1_sound primes169 primes169_asc hck.1.1.1.1.2 hm1 hm2 hm3 hp12 hp23
      (by convert hn_lt using 1; ring) (by convert hsig_add using 1; ring)
  · have : e37 = 2 ∧ e41 = 2 ∧ e43 = 1 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hs37_2, hs41_2, hs43_1] at hsig_add
    exact check36_1_sound primes169 primes169_asc hck.1.1.1.2 hm1 hm2 hm3 hp12 hp23
      (by convert hn_lt using 1; ring) (by convert hsig_add using 1; ring)
  · have : e37 = 2 ∧ e41 = 2 ∧ e43 = 2 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hs37_2, hs41_2, hs43_2] at hsig_add
    exact check36_1_sound primes169 primes169_asc hck.1.1.2 hm1 hm2 hm3 hp12 hp23
      (by convert hn_lt using 1; ring) (by convert hsig_add using 1; ring)
  · have : e37 = 2 ∧ e41 = 2 ∧ e43 = 2 ∧ a1 = 2 ∧ a2 = 1 ∧ a3 = 2 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hs37_2, hs41_2, hs43_2] at hsig_add
    exact check36_1_sound primes169 primes169_asc hck.1.2 hm1 hm2 hm3 hp12 hp23
      (by convert hn_lt using 1; ring) (by convert hsig_add using 1; ring)
  · have : e37 = 2 ∧ e41 = 2 ∧ e43 = 2 ∧ a1 = 2 ∧ a2 = 2 ∧ a3 = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hs37_2, hs41_2, hs43_2] at hsig_add
    exact check36_1_sound primes169 primes169_asc hck.2 hm1 hm2 hm3 hp12 hp23
      (by convert hn_lt using 1; ring) (by convert hsig_add using 1; ring)

private lemma refute_delta_2_22
    {e5 e37 e41 e43 p1 a1 p2 a2 p3 a3 n Δ : ℕ}
    (he5_lo : 2 ≤ e5) (he37_lo : 1 ≤ e37) (he41_lo : 1 ≤ e41) (he43_lo : 1 ≤ e43)
    (hp1_lo : 47 ≤ p1) (hp2_lo : 53 ≤ p2) (hp3_lo : 59 ≤ p3)
    (hp1_lt : p1 < 112) (hp2_lt : p2 < 478)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp3_odd : Odd p3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hn_eq : n = 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < LIMIT)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hsig_add : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hΔ : Δ = 2 ∨ Δ = 22)
    (hPrim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have h3_n : 3 ∣ n := by rw [hn_eq]; exact ⟨3 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
  have h5_n : 5 ∣ n := by
    rcases dvd_pow_self 5 (by omega : e5 ≠ 0) with ⟨q, hq⟩
    rw [hn_eq]; exact ⟨9 * q * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hq]; ring⟩
  have h37_n : 37 ∣ n := by
    rcases dvd_pow_self 37 (by omega : e37 ≠ 0) with ⟨q, hq⟩
    rw [hn_eq]; exact ⟨9 * 5 ^ e5 * q * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hq]; ring⟩
  have h41_n : 41 ∣ n := by
    rcases dvd_pow_self 41 (by omega : e41 ≠ 0) with ⟨q, hq⟩
    rw [hn_eq]; exact ⟨9 * 5 ^ e5 * 37 ^ e37 * q * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hq]; ring⟩
  have h43_n : 43 ∣ n := by
    rcases dvd_pow_self 43 (by omega : e43 ≠ 0) with ⟨q, hq⟩
    rw [hn_eq]; exact ⟨9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * q * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hq]; ring⟩
  have hn3  : ¬ (3  ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h3_n  (by omega) hsig_add
  have hn5  : ¬ (5  ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h5_n  (by omega) hsig_add
  have hn37 : ¬ (37 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h37_n (by omega) hsig_add
  have hn41 : ¬ (41 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h41_n (by omega) hsig_add
  have hn43 : ¬ (43 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h43_n (by omega) hsig_add
  have hbad_false : ∀ {x : ℕ}, x ∣ ∑ d ∈ n.divisors, d → badSig x = false := by
    intro x hx
    unfold badSig
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨fun h => hn3  (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx),
              fun h => hn5  (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx)⟩,
              fun h => hn37 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx)⟩,
              fun h => hn41 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx)⟩,
              fun h => hn43 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx)⟩
  have hd_5  : sigmaPE 5  e5  ∣ ∑ d ∈ n.divisors, d := by rw [hsig_eq]; exact ⟨13 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hd_37 : sigmaPE 37 e37 ∣ ∑ d ∈ n.divisors, d := by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hd_41 : sigmaPE 41 e41 ∣ ∑ d ∈ n.divisors, d := by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hd_43 : sigmaPE 43 e43 ∣ ∑ d ∈ n.divisors, d := by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hd_1  : sigmaPE p1 a1  ∣ ∑ d ∈ n.divisors, d := by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hd_2  : sigmaPE p2 a2  ∣ ∑ d ∈ n.divisors, d := by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p3 a3, by ring⟩
  have hd_3  : sigmaPE p3 a3  ∣ ∑ d ∈ n.divisors, d := by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
  have he5_ev  : e5 % 2 = 0  := by by_contra ho; exact hn3 (dvd_trans (sigmaPE_mod3_odd (by decide : 5 % 3 = 2) (by omega)) hd_5)
  have he41_ev : e41 % 2 = 0 := by by_contra ho; exact hn3 (dvd_trans (sigmaPE_mod3_odd (by decide : 41 % 3 = 2) (by omega)) hd_41)
  have h1_pow : 47 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have h2_pow : 53 ≤ p2 ^ a2 := le_trans hp2_lo (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have h3_pow : 59 ≤ p3 ^ a3 := le_trans hp3_lo (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
  have h37_1 : 37 ≤ 37 ^ e37 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he37_lo
  have h43_1 : 43 ≤ 43 ^ e43 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo
  have he41_eq2 : e41 = 2 := by
    have hlt8 : e41 < 8 := by
      by_contra hge
      have hle : 9 * 5 ^ 2 * 37 * 41 ^ 8 * 43 * 47 * 53 * 59 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) he5_lo))
          h37_1) (Nat.pow_le_pow_right (by decide) (by omega))) h43_1) h1_pow) h2_pow) h3_pow
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 * 41 ^ 8 * 43 * 47 * 53 * 59 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    have hne4 : e41 ≠ 4 := fun h => by subst h; exact hn5 (dvd_trans (by decide : 5 ∣ sigmaPE 41 4) hd_41)
    have hne6 : e41 ≠ 6 := fun h => by subst h; exact hn43 (dvd_trans (by decide : 43 ∣ sigmaPE 41 6) hd_41)
    omega
  subst he41_eq2
  have he37_eq1 : e37 = 1 := by
    have hlt6 : e37 < 6 := by
      by_contra hge
      have hle : 9 * 5 ^ 2 * 37 ^ 6 * 41 ^ 2 * 43 * 47 * 53 * 59 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) he5_lo))
          (Nat.pow_le_pow_right (by decide) (by omega))) le_rfl) h43_1) h1_pow) h2_pow) h3_pow
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 6 * 41 ^ 2 * 43 * 47 * 53 * 59 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    have hne2 : e37 ≠ 2 := fun h => by subst h; exact hn3  (dvd_trans (by decide : 3  ∣ sigmaPE 37 2) hd_37)
    have hne3 : e37 ≠ 3 := fun h => by subst h; exact hn5  (dvd_trans (by decide : 5  ∣ sigmaPE 37 3) hd_37)
    have hne4 : e37 ≠ 4 := fun h => by subst h; exact hn41 (dvd_trans (by decide : 41 ∣ sigmaPE 37 4) hd_37)
    have hne5 : e37 ≠ 5 := fun h => by subst h; exact hn3  (dvd_trans (by decide : 3  ∣ sigmaPE 37 5) hd_37)
    omega
  subst he37_eq1
  have he43_cases : e43 = 1 ∨ e43 = 4 := by
    have hlt6 : e43 < 6 := by
      by_contra hge
      have hle : 9 * 5 ^ 2 * 37 * 41 ^ 2 * 43 ^ 6 * 47 * 53 * 59 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) he5_lo))
          le_rfl) le_rfl) (Nat.pow_le_pow_right (by decide) (by omega))) h1_pow) h2_pow) h3_pow
      have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 * 41 ^ 2 * 43 ^ 6 * 47 * 53 * 59 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    have hne2 : e43 ≠ 2 := fun h => by subst h; exact hn3 (dvd_trans (by decide : 3 ∣ sigmaPE 43 2) hd_43)
    have hne3 : e43 ≠ 3 := fun h => by subst h; exact hn5 (dvd_trans (by decide : 5 ∣ sigmaPE 43 3) hd_43)
    have hne5 : e43 ≠ 5 := fun h => by subst h; exact hn3 (dvd_trans (by decide : 3 ∣ sigmaPE 43 5) hd_43)
    omega
  have he5_lt14 : e5 < 14 := by
    by_contra hge
    have hle : 9 * 5 ^ 14 * 37 * 41 ^ 2 * 43 * 47 * 53 * 59 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega)))
        le_rfl) le_rfl) h43_1) h1_pow) h2_pow) h3_pow
    have hcap : LIMIT ≤ 9 * 5 ^ 14 * 37 * 41 ^ 2 * 43 * 47 * 53 * 59 := by norm_num [LIMIT]
    exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
  have hdef_pair := m2_and_m2p3_deficient hp1_p hp2_p hp3_p hp1_lo hp12 hp23 ha3 hn_eq hPrim
  have hm1 := mem_primes478 hp1_p hp1_lo (by omega)
  have hm2 := mem_primes478 hp2_p (by omega) hp2_lt
  have hmod1 := hbad_false hd_1
  have hmod2 := hbad_false hd_2
  have hm3_a1 : a3 = 1 → p3 % 3 ≠ 2 ∧ p3 % 5 ≠ 4 := by
    intro ha3_1
    have hm := hbad_false (ha3_1 ▸ hd_3)
    unfold badSig at hm
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hm
    have hsp : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    rw [hsp] at hm; omega
  have hodd3 : p3 % 2 = 1 := Nat.odd_iff.mp hp3_odd
  rcases he43_cases with rfl | rfl
  · have he5_c : e5 = 2 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 8 ∨ e5 = 10 ∨ e5 = 12 := by omega
    rcases he5_c with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkP1_sound (by decide) primes478 primes478_asc primes478_ge2 cert_2_1.down
        hm1 hp1_lt hm2 ha1 ha2 hmod1 hmod2 hdef_pair.1 hdef_pair.2 hp12 hp23 hp3_p.two_le hodd3 ha3
        (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
        hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm3_a1
    · exact checkP1_sound (by decide) primes478 primes478_asc primes478_ge2 cert_4_1.down
        hm1 hp1_lt hm2 ha1 ha2 hmod1 hmod2 hdef_pair.1 hdef_pair.2 hp12 hp23 hp3_p.two_le hodd3 ha3
        (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
        hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm3_a1
    · exact checkP1_sound (by decide) primes478 primes478_asc primes478_ge2 cert_6_1.down
        hm1 hp1_lt hm2 ha1 ha2 hmod1 hmod2 hdef_pair.1 hdef_pair.2 hp12 hp23 hp3_p.two_le hodd3 ha3
        (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
        hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm3_a1
    · exact checkP1_sound (by decide) primes478 primes478_asc primes478_ge2 cert_8_1.down
        hm1 hp1_lt hm2 ha1 ha2 hmod1 hmod2 hdef_pair.1 hdef_pair.2 hp12 hp23 hp3_p.two_le hodd3 ha3
        (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
        hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm3_a1
    · exact checkP1_sound (by decide) primes478 primes478_asc primes478_ge2 cert_10_1.down
        hm1 hp1_lt hm2 ha1 ha2 hmod1 hmod2 hdef_pair.1 hdef_pair.2 hp12 hp23 hp3_p.two_le hodd3 ha3
        (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
        hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm3_a1
    · exact checkP1_sound (by decide) primes478 primes478_asc primes478_ge2 cert_12_1.down
        hm1 hp1_lt hm2 ha1 ha2 hmod1 hmod2 hdef_pair.1 hdef_pair.2 hp12 hp23 hp3_p.two_le hodd3 ha3
        (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
        hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm3_a1
  · have he5_lt6 : e5 < 6 := by
      by_contra hge
      have hle : 9 * 5 ^ 6 * 37 * 41 ^ 2 * 43 ^ 4 * 47 * 53 * 59 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega)))
          le_rfl) le_rfl) le_rfl) h1_pow) h2_pow) h3_pow
      have hcap : LIMIT ≤ 9 * 5 ^ 6 * 37 * 41 ^ 2 * 43 ^ 4 * 47 * 53 * 59 := by norm_num [LIMIT]
      exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
    have he5_c : e5 = 2 ∨ e5 = 4 := by omega
    rcases he5_c with rfl | rfl
    · exact checkP1_sound (by decide) primes478 primes478_asc primes478_ge2 cert_2_4.down
        hm1 hp1_lt hm2 ha1 ha2 hmod1 hmod2 hdef_pair.1 hdef_pair.2 hp12 hp23 hp3_p.two_le hodd3 ha3
        (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
        hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm3_a1
    · exact checkP1_sound (by decide) primes478 primes478_asc primes478_ge2 cert_4_4.down
        hm1 hp1_lt hm2 ha1 ha2 hmod1 hmod2 hdef_pair.1 hdef_pair.2 hp12 hp23 hp3_p.two_le hodd3 ha3
        (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
        hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm3_a1

lemma box : Closes [(3, 2, true), (5, 2, false), (37, 1, false), (41, 1, false), (43, 1, false)] 45 3 (10 ^ 21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p37', e37⟩, xs3, h37, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p41', e41⟩, xs4, h41, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p43', e43⟩, xs5, h43, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases h3  with ⟨_, rfl, _, he3_eq⟩
  rcases h5  with ⟨_, rfl, he5_lo, _⟩
  rcases h37 with ⟨_, rfl, he37_lo, _⟩
  rcases h41 with ⟨_, rfl, he41_lo, _⟩
  rcases h43 with ⟨_, rfl, he43_lo, _⟩
  change 2 ≤ e5  at he5_lo
  change 1 ≤ e37 at he37_lo
  change 1 ≤ e41 at he41_lo
  change 1 ≤ e43 at he43_lo
  have he3 : e3 = 2 := (he3_eq rfl).symm
  subst he3
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_45, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hp1_lo : 47 ≤ p1 := by
    by_contra hlt
    have : p1 = 45 ∨ p1 = 46 := by omega
    rcases this with rfl | rfl <;> norm_num at hp1_p
  have hp2_lo : 53 ≤ p2 := by
    by_contra hlt
    have : p2 = 49 ∨ p2 = 50 ∨ p2 = 51 ∨ p2 = 52 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp2_p
  have hp3_lo : 59 ≤ p3 := by
    by_contra hlt
    have : p3 = 55 ∨ p3 = 56 ∨ p3 = 57 ∨ p3 = 58 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp3_p
  have hn_eq : n = 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3 : sigmaPE 3 2 = 13 := by decide
    rw [h3]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 37) e37
    have h3 := pow_pos (by decide : 0 < 41) e41; have h4 := pow_pos (by decide : 0 < 43) e43
    have h5 := pow_pos hp1_p.pos a1; have h6 := pow_pos hp2_p.pos a2; have h7 := pow_pos hp3_p.pos a3; positivity
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact (((((((by decide : Odd 9).mul (Odd.pow (by decide : Odd 5))).mul
      (Odd.pow (by decide : Odd 37))).mul (Odd.pow (by decide : Odd 41))).mul
      (Odd.pow (by decide : Odd 43))).mul (Odd.pow hp1_odd)).mul
      (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 112 := p1_lt_112 hp12 hp23 hAb_raw
  have hp2_lt : p2 < 478 := p2_lt_478 hp1_lo hp23 hAb_raw
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n with hΔ_def
  have hsig_add : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 37 ≤ Δ
    · set d0 := 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 with hd0_def
      obtain ⟨A0, hA0_sub, U0, hU0_rat, hA0_cov⟩ := lift_e43 e5 e37 e41 e43 he5_lo he37_lo he41_lo he43_lo
      have hd0_pos : 0 < d0 := by
        rw [hd0_def]; have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 37) e37
        have h3 := pow_pos (by decide : 0 < 41) e41; have h4 := pow_pos (by decide : 0 < 43) e43; positivity
      have hd0_ge : 14676975 ≤ d0 := by
        rw [hd0_def]
        have h5  : 5 ^ 2  ≤ 5 ^ e5   := Nat.pow_le_pow_right (by decide : 0 < 5)  he5_lo
        have h37 : 37 ^ 1 ≤ 37 ^ e37 := Nat.pow_le_pow_right (by decide : 0 < 37) he37_lo
        have h41 : 41 ^ 1 ≤ 41 ^ e41 := Nat.pow_le_pow_right (by decide : 0 < 41) he41_lo
        have h43 : 43 ^ 1 ≤ 43 ^ e43 := Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo
        calc 14676975 = 9 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 ^ 1 := by decide
          _ ≤ 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5) h37) h41) h43
      have hndvd_d0 : ∀ p, p.Prime → 47 ≤ p → ¬ p ∣ d0 := by
        intro p hp hpg hd
        rw [hd0_def] at hd
        rcases hp.dvd_mul.mp hd with h1 | h43
        · rcases hp.dvd_mul.mp h1 with h2 | h41
          · rcases hp.dvd_mul.mp h2 with h3 | h37
            · rcases hp.dvd_mul.mp h3 with h9 | h5
              · have := Nat.le_of_dvd (by decide) h9; omega
              · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5); omega
            · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h37); omega
          · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h41); omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h43); omega
      have h1_pow : 47 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
      have h2_pow : 53 ≤ p2 ^ a2 := le_trans hp2_lo (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
      have hU0_ge : 13502817 ≤ U0 := by omega
      obtain ⟨A1, hA1_sub, hA1_cov⟩ := covers1_mul_prime_pow hA0_sub hd0_pos hp1_p (hndvd_d0 p1 hp1_p hp1_lo)
        (by omega) hA0_cov a1 ha1_pos
      have hnd2 : ¬ p2 ∣ d0 * p1 ^ a1 := by
        intro h; rcases hp2_p.dvd_mul.mp h with h0 | h1
        · exact hndvd_d0 p2 hp2_p (by omega) h0
        · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow h1); omega
      obtain ⟨A2, hA2_sub, hA2_cov⟩ := covers1_mul_prime_pow hA1_sub (Nat.mul_pos hd0_pos (pow_pos hp1_p.pos a1))
        hp2_p hnd2 (by have : 13502817 * 47 ≤ U0 * p1 ^ a1 := Nat.mul_le_mul hU0_ge h1_pow; omega) hA1_cov a2 ha2_pos
      set m2 := d0 * p1 ^ a1 * p2 ^ a2 with hm2_def
      set U2 := U0 * p1 ^ a1 * p2 ^ a2 with hU2_def
      have hm2_pos : 0 < m2 := Nat.mul_pos (Nat.mul_pos hd0_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos a2)
      have hm2_ge : 36560344725 ≤ m2 := by
        calc 36560344725 = 14676975 * 47 * 53 := by decide
          _ ≤ d0 * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul (Nat.mul_le_mul hd0_ge h1_pow) h2_pow
      have hU2_rat : 92 * m2 ≤ 100 * U2 := by
        calc 92 * (d0 * p1 ^ a1 * p2 ^ a2) = (92 * d0) * (p1 ^ a1 * p2 ^ a2) := by ring
          _ ≤ (100 * U0) * (p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ hU0_rat
          _ = 100 * (U0 * p1 ^ a1 * p2 ^ a2) := by ring
      have hnd3 : ¬ p3 ∣ m2 := by
        intro h; rcases hp3_p.dvd_mul.mp h with h01 | h2
        · rcases hp3_p.dvd_mul.mp h01 with h0 | h1
          · exact hndvd_d0 p3 hp3_p (by omega) h0
          · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow h1); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow h2); omega
      have hn_m2 : n = m2 * p3 ^ a3 := by rw [hn_eq, hm2_def, hd0_def]
      by_cases hst3 : 37 * (p3 + 1) ≤ U2 + 1
      · obtain ⟨A3, hA3_sub, hA3_cov⟩ := covers1_mul_prime_pow hA2_sub hm2_pos hp3_p hnd3 hst3 hA2_cov a3 ha3_pos
        have hU3_rat : 92 * n ≤ 100 * (U2 * p3 ^ a3) := by
          rw [hn_m2]
          calc 92 * (m2 * p3 ^ a3) = (92 * m2) * p3 ^ a3 := by ring
            _ ≤ (100 * U2) * p3 ^ a3 := Nat.mul_le_mul_right _ hU2_rat
            _ = 100 * (U2 * p3 ^ a3) := by ring
        have hsig_210 : 100 * (∑ d ∈ n.divisors, d) < 210 * n := by
          rw [hsig_eq, hn_eq]; exact sigma_lt_210_100 hp1_lo hp2_lo hp3_lo
        have hDel_le : Δ ≤ U2 * p3 ^ a3 := by omega
        obtain ⟨T, hT, hs⟩ := hA3_cov Δ hDel_big hDel_le
        exact ⟨T, hT.trans (by rwa [← hn_m2] at hA3_sub), hs⟩
      · -- Large p3: 37 * (p3 + 1) > U2 + 1 => p3 > 900,000,000 => a3 = 1, m2 not square (D >= 2), 100*p3 < 75*m2
        have hp3_big : 900000000 ≤ p3 := by omega
        have ha3_eq1 : a3 = 1 := by
          by_contra hne
          have h2 : 2 ≤ a3 := by omega
          have hle : 36560344725 * 900000000 ^ 2 ≤ n := by
            rw [hn_m2]
            exact Nat.mul_le_mul hm2_ge (le_trans (Nat.pow_le_pow_left hp3_big 2) (Nat.pow_le_pow_right hp3_p.pos h2))
          have hcap : LIMIT ≤ 36560344725 * 900000000 ^ 2 := by norm_num [LIMIT]
          exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
        have hn_m2p3 : n = m2 * p3 := by rw [hn_m2, ha3_eq1, pow_one]
        have hA2_n : A2 ⊆ n.properDivisors := fun d hd => by
          have hm := Nat.mem_properDivisors.mp (hA2_sub hd)
          rw [Nat.mem_properDivisors, hn_m2p3]
          exact ⟨dvd_mul_of_dvd_left hm.1 p3, lt_of_lt_of_le hm.2 (Nat.le_mul_of_pos_right m2 hp3_p.pos)⟩
        by_cases hleU2 : Δ ≤ U2
        · obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hleU2
          exact ⟨T, hT.trans hA2_n, hs⟩
        · -- Need s2 < 2*m2 (hPrim) and D = 2*m2 - s2 >= 2 (else m2 square >= 5.94e18 => m2*p3 > 10^21)
          have hdef_m2 := (m2_and_m2p3_deficient hp1_p hp2_p hp3_p hp1_lo hp12 hp23 ha3_pos hn_eq hPrim).1
          set s2 := 13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 with hs2_def
          have hdef_s2 : s2 < 2 * m2 := by
            have : m2 = 9 * 5 ^ e5 * 37 ^ e37 * 41 ^ e41 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 := by rw [hm2_def, hd0_def]
            rwa [this]
          have hsig_m2p3 : ∑ d ∈ n.divisors, d = s2 * (p3 + 1) := by
            rw [hsig_eq, ha3_eq1, show sigmaPE p3 1 = p3 + 1 by simp [sigmaPE]; ring, hs2_def]
          have hs2_even : s2 % 2 = 0 := by
            by_contra hodd_s2
            have hev : ∀ p e, Odd p → sigmaPE p e ∣ s2 → 2 ∣ e := by
              intro p e hp hdvd
              have hne : sigmaPE p e % 2 ≠ 0 := fun h0 => by
                have : 2 ∣ s2 := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd; omega
              have := sigmaPE_mod_two hp e; omega
            have he37_2 : 2 ≤ e37 := by have := hev 37 e37 (by decide) (by rw [hs2_def]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩); omega
            have he41_2 : 2 ≤ e41 := by have := hev 41 e41 (by decide) (by rw [hs2_def]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩); omega
            have he43_2 : 2 ≤ e43 := by have := hev 43 e43 (by decide) (by rw [hs2_def]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩); omega
            have ha1_2  : 2 ≤ a1  := by have := hev p1 a1  hp1_odd     (by rw [hs2_def]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p2 a2, by ring⟩); omega
            have ha2_2  : 2 ≤ a2  := by have := hev p2 a2  hp2_odd     (by rw [hs2_def]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1, by ring⟩); omega
            have hle : 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 900000000 ≤ n := by
              rw [hn_m2p3, hm2_def, hd0_def]
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) he5_lo))
                (Nat.pow_le_pow_right (by decide) he37_2))
                (Nat.pow_le_pow_right (by decide) he41_2))
                (Nat.pow_le_pow_right (by decide) he43_2))
                (le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos ha1_2)))
                (le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos ha2_2)))
                hp3_big
            have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 900000000 := by norm_num [LIMIT]
            exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
          have hDel_lt : Δ + 2 * p3 < 2 * m2 := by
            have h1 : s2 + 2 ≤ 2 * m2 := by omega
            have h2 : s2 * p3 + s2 = 2 * m2 * p3 + Δ := by
              calc s2 * p3 + s2 = s2 * (p3 + 1) := by ring
                _ = ∑ d ∈ n.divisors, d := hsig_m2p3.symm
                _ = 2 * n + Δ := hsig_add
                _ = 2 * m2 * p3 + Δ := by rw [hn_m2p3]; ring
            have h3 : s2 * p3 + 2 * p3 ≤ 2 * m2 * p3 := by
              rw [← Nat.add_mul]; exact Nat.mul_le_mul_right p3 h1
            omega
          have hp3_lt_75 : 100 * p3 < 75 * m2 := by
            have h1 : 100 * (m2 * p3) < 100 * LIMIT := Nat.mul_lt_mul_of_pos_left (hn_m2p3 ▸ hn_lt) (by decide)
            have h2 : 100 * LIMIT ≤ 75 * 36560344725 * 36560344725 := by norm_num [LIMIT]
            have h3 : 75 * 36560344725 * 36560344725 ≤ 75 * m2 * m2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 75 hm2_ge) hm2_ge
            have h4 : (100 * p3) * m2 < (75 * m2) * m2 := by
              calc (100 * p3) * m2 = 100 * (m2 * p3) := by ring
                _ < 100 * LIMIT := h1
                _ ≤ 75 * 36560344725 * 36560344725 := h2
                _ ≤ 75 * m2 * m2 := h3
                _ = (75 * m2) * m2 := by ring
            exact Nat.lt_of_mul_lt_mul_right h4
          -- Helper: combine T0 subset A2 and T1 subset B0 (from baseM0_covers) into T0 union T1.image (* p3)
          obtain ⟨B0, hB0_sub, hB0_cov, hB0_small⟩ := baseM0_covers
          have hM0_dvd_m2 : 14676975 ∣ m2 := by
            rw [hm2_def, hd0_def]
            have h5  : 5 ^ 2  ∣ 5 ^ e5   := Nat.pow_dvd_pow 5  he5_lo
            have h37 : 37 ^ 1 ∣ 37 ^ e37 := Nat.pow_dvd_pow 37 he37_lo
            have h41 : 41 ^ 1 ∣ 41 ^ e41 := Nat.pow_dvd_pow 41 he41_lo
            have h43 : 43 ^ 1 ∣ 43 ^ e43 := Nat.pow_dvd_pow 43 he43_lo
            have hm : 14676975 = 9 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 ^ 1 := by decide
            rw [hm]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9 h5) h37) h41) h43) _) _
          have hB0_m2 : B0 ⊆ m2.properDivisors := fun d hd => by
            have hm := Nat.mem_properDivisors.mp (hB0_sub hd)
            rw [Nat.mem_properDivisors]
            exact ⟨dvd_trans hm.1 hM0_dvd_m2, lt_of_lt_of_le hm.2 (Nat.le_of_dvd hm2_pos hM0_dvd_m2)⟩
          have hcombine : ∀ (q r : ℕ), (∃ T1 ⊆ B0, ∑ d ∈ T1, d = q) → (∃ T0 ⊆ A2, ∑ d ∈ T0, d = r) →
              r + q * p3 = Δ → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
            intro q r ⟨T1, hT1, hs1⟩ ⟨T0, hT0, hs0⟩ hqr
            have hdisj : Disjoint T0 (T1.image (· * p3)) := by
              rw [Finset.disjoint_left]
              intro x hx0 hx1
              rcases Finset.mem_image.mp hx1 with ⟨y, _, rfl⟩
              exact hnd3 (dvd_trans (dvd_mul_left p3 y) (Nat.mem_properDivisors.mp (hA2_sub (hT0 hx0))).1)
            have hT1_n : T1.image (· * p3) ⊆ n.properDivisors := fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              have hm := Nat.mem_properDivisors.mp (hB0_m2 (hT1 hy))
              rw [Nat.mem_properDivisors, hn_m2p3]
              exact ⟨Nat.mul_dvd_mul_right hm.1 p3, Nat.mul_lt_mul_of_pos_right hm.2 hp3_p.pos⟩
            refine ⟨T0 ∪ T1.image (· * p3), Finset.union_subset (hT0.trans hA2_n) hT1_n, ?_⟩
            rw [Finset.sum_union hdisj,
              Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp3_p.pos h),
              ← Finset.sum_mul, hs0, hs1, hqr]
          by_cases hp3_mid : 37 * m2 ≤ 100 * p3
          · -- Subcase C2: 0.37*m2 <= p3 < 0.75*m2 => use q = 1, r = Delta - p3
            have hq1 : ∃ T1 ⊆ B0, ∑ d ∈ T1, d = 1 := hB0_small 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have hr0 : ∃ T0 ⊆ A2, ∑ d ∈ T0, d = Δ - p3 := hA2_cov (Δ - p3) (by omega) (by omega)
            exact hcombine 1 (Δ - p3) hq1 hr0 (by omega)
          · -- Subcase C3: U2/37 <= p3 < 0.37*m2 => divide (Delta - 37) by p3, shift by -1 if q in (2, 7, 11, 22, 36)
            set q := (Δ - 37) / p3
            set r := 37 + (Δ - 37) % p3
            have hdm : q * p3 + (Δ - 37) % p3 = Δ - 37 := by
              dsimp only [q]; rw [mul_comm]; exact Nat.div_add_mod (Δ - 37) p3
            have hrm : (Δ - 37) % p3 < p3 := Nat.mod_lt _ hp3_p.pos
            have hq_le : q ≤ 82 := by
              have h1 : Δ - 37 < 83 * p3 := by omega
              have h2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] : Δ - 37 < p3 * 83)
              dsimp only [q]; omega
            by_cases hbad_q : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 22 ∨ q = 36
            · have hq' : ∃ T1 ⊆ B0, ∑ d ∈ T1, d = q - 1 := hB0_small (q - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              have hr' : ∃ T0 ⊆ A2, ∑ d ∈ T0, d = r + p3 := hA2_cov (r + p3) (by dsimp only [r]; omega) (by dsimp only [r]; omega)
              have hsum : (r + p3) + (q - 1) * p3 = Δ := by
                have : (q - 1) * p3 + p3 = q * p3 := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
                dsimp only [r]; omega
              exact hcombine (q - 1) (r + p3) hq' hr' hsum
            · have hq_cov : ∃ T1 ⊆ B0, ∑ d ∈ T1, d = q := by
                by_cases hq37 : q < 37
                · exact hB0_small q hq37 (by omega) (by omega) (by omega) (by omega) (by omega)
                · exact hB0_cov q (by omega) (by omega)
              have hr_cov : ∃ T0 ⊆ A2, ∑ d ∈ T0, d = r := hA2_cov r (by dsimp only [r]; omega) (by dsimp only [r]; omega)
              exact hcombine q r hq_cov hr_cov (by dsimp only [r]; omega)
    · -- Small Delta < 37
      have hΔ_even : Δ % 2 = 0 := by
        have hsig_even : (∑ d ∈ n.divisors, d) % 2 = 0 := by
          by_contra hodd_s
          have hev : ∀ p e, Odd p → sigmaPE p e ∣ ∑ d ∈ n.divisors, d → 2 ∣ e := by
            intro p e hp hdvd
            have hne : sigmaPE p e % 2 ≠ 0 := fun h0 => by
              have : 2 ∣ ∑ d ∈ n.divisors, d := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd; omega
            have := sigmaPE_mod_two hp e; omega
          have he37_2 : 2 ≤ e37 := by have := hev 37 e37 (by decide) (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩); omega
          have he41_2 : 2 ≤ e41 := by have := hev 41 e41 (by decide) (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩); omega
          have he43_2 : 2 ≤ e43 := by have := hev 43 e43 (by decide) (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩); omega
          have ha1_2  : 2 ≤ a1  := by have := hev p1 a1  hp1_odd     (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩); omega
          have ha2_2  : 2 ≤ a2  := by have := hev p2 a2  hp2_odd     (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p3 a3, by ring⟩); omega
          have ha3_2  : 2 ≤ a3  := by have := hev p3 a3  hp3_odd     (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * sigmaPE 37 e37 * sigmaPE 41 e41 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩); omega
          have hle : 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 ≤ n := by
            rw [hn_eq]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) he5_lo))
              (Nat.pow_le_pow_right (by decide) he37_2))
              (Nat.pow_le_pow_right (by decide) he41_2))
              (Nat.pow_le_pow_right (by decide) he43_2))
              (le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos ha1_2)))
              (le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos ha2_2)))
              (le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos ha3_2))
          have hcap : LIMIT ≤ 9 * 5 ^ 2 * 37 ^ 2 * 41 ^ 2 * 43 ^ 2 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 := by norm_num [LIMIT]
          have : n < LIMIT := hn_lt
          exact absurd (lt_of_le_of_lt (le_trans hcap hle) this) (lt_irrefl _)
        omega
      by_cases h36 : Δ = 36
      · exact False.elim (refute_delta_36 he5_lo he37_lo he41_lo he43_lo hp1_lo hp2_lo hp3_lo hp12 hp23
          hp1_p hp2_p hp3_p hp1_odd hp2_odd hp3_odd ha1_pos ha2_pos ha3_pos hn_eq hsig_eq hn_lt hn_odd (h36 ▸ hsig_add))
      by_cases h2_22 : Δ = 2 ∨ Δ = 22
      · exact False.elim (refute_delta_2_22 he5_lo he37_lo he41_lo he43_lo hp1_lo hp2_lo hp3_lo hp1_lt hp2_lt
          hp12 hp23 hp1_p hp2_p hp3_p hp3_odd ha1_pos ha2_pos ha3_pos hn_eq hsig_eq hn_lt hAb_div hsig_add h2_22 hPrim)
      obtain ⟨A0, hA0_sub, _, hA0_small⟩ := baseM0_covers
      obtain ⟨T, hT, hs⟩ := hA0_small Δ (by omega) (by omega) (by omega) (by omega) (by omega) h36
      have hM0_dvd : 14676975 ∣ n := by
        rw [hn_eq]
        have h5  : 5 ^ 2  ∣ 5 ^ e5   := Nat.pow_dvd_pow 5  he5_lo
        have h37 : 37 ^ 1 ∣ 37 ^ e37 := Nat.pow_dvd_pow 37 he37_lo
        have h41 : 41 ^ 1 ∣ 41 ^ e41 := Nat.pow_dvd_pow 41 he41_lo
        have h43 : 43 ^ 1 ∣ 43 ^ e43 := Nat.pow_dvd_pow 43 he43_lo
        have hm : 14676975 = 9 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 ^ 1 := by decide
        rw [hm]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 9 h5) h37) h41) h43) _) _) _
      have hM0_le : 14676975 ≤ n := Nat.le_of_dvd hn_pos hM0_dvd
      have hA0_n : A0 ⊆ n.properDivisors := fun d hd => by
        have hm := Nat.mem_properDivisors.mp (hA0_sub hd)
        rw [Nat.mem_properDivisors]
        exact ⟨dvd_trans hm.1 hM0_dvd, lt_of_lt_of_le hm.2 hM0_le⟩
      exact ⟨T, hT.trans hA0_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Box37H2

end Erdos470Boxes37H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 :=
  Erdos470Boxes37H2.Box37H2.box
