import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @survexman

/-!
Join `closed(…,81,6) → closed(…,73,6)`: the first new prime `q₁ ≥ 81` is the hypothesis; otherwise
`q₁ ∈ {73, 79}` and `n = D·q₁^a·q₂^a₂⋯q₆^a₆ < 10²¹` with `D = 3·5·13·19·23·31`.
* `box_delta_q₁`: the subset sums of the proper divisors of `D` cover `[31, s(D) - 31]` (kernel
  certificate); the cover lifts over `q₁^a`, then over the other five prime powers (size bound),
  so a deficient proper divisor `R = q₁^a·∏qᵢ^aᵢ` gives `σ(n) = 2n + 30`.
* squarefree: `172032·(q₁+1)·∏(qᵢ+1) = 176111·q₁·∏qᵢ + 1` has no solution (kernel branch and bound,
  `walk_ok`, ~23k / ~12k nodes, one segment per `q₂`).
* square factor: size bounds `q₅`, and the abundancy of `q₁^a·∏qᵢ^aᵢ` is then too large.
Infrastructure (subset-sum certifier, lifting lemmas) from bdolan02's box proofs as reused in
@survexman's reduction `…R1.H1.R1` and its leaf PRs #314403/#314448/#314655.
-/

namespace E470K4

private def sigmaPE_u2 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE_u2 p e + p ^ (e + 1)
private lemma sigmaPE_pos_u2 (p e : ℕ) : 0 < sigmaPE_u2 p e := by
  induction e with
  | zero => simp [sigmaPE_u2]
  | succ e ih => simp only [sigmaPE_u2]; exact Nat.add_pos_left ih _
private lemma sigmaPE_ge_pow_u2 (p e : ℕ) : p ^ e ≤ sigmaPE_u2 p e := by
  cases e with
  | zero => simp [sigmaPE_u2]
  | succ e => simp only [sigmaPE_u2]; exact Nat.le_add_left _ _
private lemma sigmaPE_eq_sum_u2 (p e : ℕ) :
    sigmaPE_u2 p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE_u2]
  | succ e ih => rw [sigmaPE_u2, Finset.sum_range_succ, ih]
private lemma sum_divisors_prime_pow_eq_sigmaPE_u2 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE_u2 p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum_u2]
private lemma sigmaPE_succ_eq_u2 (p e : ℕ) :
    sigmaPE_u2 p (e + 1) = 1 + p * sigmaPE_u2 p e := by
  induction e with
  | zero => simp [sigmaPE_u2]
  | succ e ih =>
    change sigmaPE_u2 p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE_u2 p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring
private lemma sigmaPE_mul_sub_add_one_u2 {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE_u2 p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE_u2]; omega
  | succ e ih =>
    simp only [sigmaPE_u2]
    have h1 : (sigmaPE_u2 p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE_u2 p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]
private lemma sigmaPE_mul_sub_lt_u2 {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE_u2 p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one_u2 hp e
  rw [pow_succ'] at h
  omega
private lemma sigmaPE_mul_sub_lt_of_le_u2 {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE_u2 p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE_u2 p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt_u2 hp1 e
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
  have h3 : (sigmaPE_u2 p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE_u2 p e * (b - 1)) * p
        = sigmaPE_u2 p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE_u2 p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE_u2 p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3
private lemma sum_divisors_mul_coprime_u2 {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1
private lemma coprime_prod_prime_pow_u2 {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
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
private lemma sum_divisors_eq_prod_sigmaPE_u2 : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE_u2 p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow_u2 hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime_u2 hcop, sum_divisors_prime_pow_eq_sigmaPE_u2 hp e,
      sum_divisors_eq_prod_sigmaPE_u2 tl htl_primes hpw'.2]
/- ### Part 3: Verified merged interval-list subset-sum certifier -/
private def ValidIvs_u2 (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t
private def pushIv_u2 (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest
private lemma validIvs_pushIv_u2 {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs_u2 S acc) :
    ValidIvs_u2 S (pushIv_u2 iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv_u2, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv_u2]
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
private def mergeIvsRev_u2 : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev_u2 fuel xs [] (pushIv_u2 x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev_u2 fuel [] ys (pushIv_u2 y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev_u2 fuel xs (y :: ys) (pushIv_u2 x acc)
    else mergeIvsRev_u2 fuel (x :: xs) ys (pushIv_u2 y acc)
private lemma validIvs_mergeIvsRev_u2 {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs_u2 S xs → ValidIvs_u2 S ys → ValidIvs_u2 S acc →
      ValidIvs_u2 S (mergeIvsRev_u2 fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev_u2, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev_u2 fuel xs [] (pushIv_u2 x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv_u2 (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev_u2 fuel [] ys (pushIv_u2 y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv_u2 (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev_u2]
    split_ifs
    · exact validIvs_mergeIvsRev_u2 fuel xs (y :: ys) (pushIv_u2 x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv_u2 (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev_u2 fuel (x :: xs) ys (pushIv_u2 y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv_u2 (hys y (List.mem_cons_self ..)) hacc)
private def mergeIvs_u2 (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev_u2 (xs.length + ys.length + 1) xs ys []).reverse
private lemma validIvs_mergeIvs_u2 {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs_u2 S xs) (hys : ValidIvs_u2 S ys) :
    ValidIvs_u2 S (mergeIvs_u2 xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev_u2 _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2
private def stepIvs_u2 (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs_u2 ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))
private lemma validIvs_stepIvs_u2 {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs_u2 S ivs) :
    ValidIvs_u2 (insert x S) (stepIvs_u2 ivs x) := by
  apply validIvs_mergeIvs_u2
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega
private def subsetSumIvs_u2 : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs_u2 (subsetSumIvs_u2 xs) x
private lemma validIvs_subsetSumIvs_u2 : ∀ (l : List ℕ), l.Nodup → ValidIvs_u2 l.toFinset (subsetSumIvs_u2 l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs_u2, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs_u2 xs hnd'
    have hstep := validIvs_stepIvs_u2 hnot ih
    simpa [subsetSumIvs_u2, List.toFinset_cons] using hstep
private def nodupBool_u2 : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool_u2 xs
private lemma nodup_of_nodupBool_u2 : ∀ {l : List ℕ}, nodupBool_u2 l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool_u2, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool_u2 h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this
/- ### Part 4: Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/
private lemma cover_mul_prime_pow_sym_u2 {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE_u2 p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE_u2 p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE_u2, S]
    · simpa [sigmaPE_u2, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE_u2 p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos_u2 p k)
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
      rw [sigmaPE_succ_eq_u2]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE_u2 p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq_u2]; dsimp only [Sk]; ring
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
private lemma pseudoperfect_of_complement_u2 {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega
/- ### Part 5: factor lists, generic lifting over a list of new prime powers -/
private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun (p, e) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun (p, e) => sigmaPE_u2 p e).prod
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE_u2 p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]
private lemma not_dvd_pp {q : ℕ} (hq : q.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1.Prime ∧ x.1 ≠ q) → ¬ q ∣ pp l
  | [], _, h => by
    have h1 : q ∣ 1 := by simpa [pp] using h
    have := Nat.dvd_one.mp h1
    have := hq.one_lt
    omega
  | (p, e) :: t, hl, h => by
    rw [pp_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · have hp := hl (p, e) (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hq hp.1).mp (hq.dvd_of_dvd_pow h1)
      exact hp.2 this.symm
    · exact not_dvd_pp hq t (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h1
private lemma pp_odd : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1 % 2 = 1) → pp l % 2 = 1
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons, Nat.mul_mod, Nat.pow_mod, h _ (List.mem_cons_self ..),
      pp_odd t (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp
private lemma pp_ge : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 79 ≤ x.1 ∧ 0 < x.2) → 79 ^ l.length ≤ pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 := h (p, e) (List.mem_cons_self ..)
    have h2 : 79 ≤ p ^ e := le_trans h1.1 (Nat.le_self_pow (by simp at h1; omega) p)
    exact Nat.mul_le_mul h2 (pp_ge t (fun x hx => h x (List.mem_cons_of_mem _ hx)))
private lemma pp_ge_mem : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 79 ≤ x.1 ∧ 0 < x.2) →
    ∀ y ∈ l, y.1 * 79 ^ (l.length - 1) ≤ pp l
  | [], _, y, hy => by simp at hy
  | (p, e) :: t, h, y, hy => by
    rw [pp_cons, List.length_cons, Nat.add_sub_cancel]
    have h1 := h (p, e) (List.mem_cons_self ..)
    have hpe : p ≤ p ^ e := Nat.le_self_pow (by simp at h1; omega) p
    have h79 : 79 ≤ p ^ e := le_trans h1.1 hpe
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Nat.mul_le_mul hpe (pp_ge t (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    · have ih := pp_ge_mem t (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy'
      have hlen : 0 < t.length := List.length_pos_of_mem hy'
      have h3 : y.1 * 79 ^ t.length = 79 * (y.1 * 79 ^ (t.length - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, t.length = k + 1 := ⟨t.length - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]; ring
      rw [h3]; exact Nat.mul_le_mul h79 ih
private lemma foldr_facts : ∀ (ys : List (ℕ × ℕ)) (c : ℕ),
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2 ∧ y.1 % 2 = 1
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons] at h
    obtain ⟨hc, _, _, hodd, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha, Nat.odd_iff.mp hodd⟩
    · have h2 := foldr_facts t (q + 2) hr y hy
      exact ⟨by omega, h2.2.1, h2.2.2⟩
private lemma lift_list {L : ℕ} (hL : 0 < L) : ∀ (zs : List (ℕ × ℕ)) (A : Finset ℕ) (M : ℕ),
    (∀ x ∈ A, x ∣ M ∧ x < M) →
    (∀ z ∈ zs, z.1.Prime ∧ ¬ z.1 ∣ M) → zs.Pairwise (fun x y => x.1 < y.1) →
    (∀ z ∈ zs, 2 * L + z.1 * L ≤ (∑ d ∈ A, d) + 1) →
    (∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) →
    ∃ B : Finset ℕ, (∀ x ∈ B, x ∣ M * pp zs ∧ x < M * pp zs) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * ps zs ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * ps zs - L → ∃ T ⊆ B, ∑ d ∈ T, d = t)
  | [], A, M, hA, _, _, _, hcov => ⟨A, by simpa [pp] using hA, by simp [ps], by simpa [ps] using hcov⟩
  | (q, e) :: t, A, M, hA, hz, hpw, hst, hcov => by
    have hq := hz (q, e) (List.mem_cons_self ..)
    have hq2 : 2 ≤ q := hq.1.two_le
    have hndvd : ∀ d ∈ A, ¬ q ∣ d := fun d hd h => hq.2 (h.trans (hA d hd).1)
    have hstep : 2 * L + q * L ≤ (∑ d ∈ A, d) + 1 := hst (q, e) (List.mem_cons_self ..)
    obtain ⟨A1, hA1el, hA1sum, hA1cov⟩ := cover_mul_prime_pow_sym_u2 hL hq2 hndvd hstep hcov e
    have hpw' := List.pairwise_cons.mp hpw
    have hA1 : ∀ x ∈ A1, x ∣ M * q ^ e ∧ x < M * q ^ e := by
      intro x hx
      obtain ⟨y, hy, j, hj, rfl⟩ := hA1el x hx
      obtain ⟨hyd, hyl⟩ := hA y hy
      refine ⟨Nat.mul_dvd_mul hyd (Nat.pow_dvd_pow q hj), ?_⟩
      calc y * q ^ j < M * q ^ j := Nat.mul_lt_mul_of_pos_right hyl (pow_pos hq.1.pos j)
        _ ≤ M * q ^ e := Nat.mul_le_mul_left M (Nat.pow_le_pow_right hq.1.pos hj)
    have hz' : ∀ z ∈ t, z.1.Prime ∧ ¬ z.1 ∣ M * q ^ e := by
      intro z hzt
      have hzz := hz z (List.mem_cons_of_mem _ hzt)
      refine ⟨hzz.1, fun h => ?_⟩
      rcases (Nat.Prime.dvd_mul hzz.1).mp h with h1 | h1
      · exact hzz.2 h1
      · have h2 := (Nat.prime_dvd_prime_iff_eq hzz.1 hq.1).mp (hzz.1.dvd_of_dvd_pow h1)
        have h3 := hpw'.1 z hzt
        simp only at h3
        omega
    have hst' : ∀ z ∈ t, 2 * L + z.1 * L ≤ (∑ d ∈ A1, d) + 1 := by
      intro z hzt
      have h1 := hst z (List.mem_cons_of_mem _ hzt)
      have h2 : (∑ d ∈ A, d) ≤ ∑ d ∈ A1, d := by
        rw [hA1sum]; exact Nat.le_mul_of_pos_right _ (sigmaPE_pos_u2 q e)
      omega
    obtain ⟨B, hBel, hBsum, hBcov⟩ := lift_list hL t A1 (M * q ^ e) hA1 hz' hpw'.2 hst'
      (fun s hs1 hs2 => hA1cov s hs1 (by rw [← hA1sum]; exact hs2))
    have hps : (∑ d ∈ A, d) * ps ((q, e) :: t) = (∑ d ∈ A, d) * sigmaPE_u2 q e * ps t := by
      rw [ps_cons]; ring
    refine ⟨B, ?_, ?_, ?_⟩
    · intro x hx
      have := hBel x hx
      rwa [pp_cons, ← mul_assoc]
    · rw [hBsum, hA1sum, hps]
    · intro s hs1 hs2
      apply hBcov s hs1
      rw [hA1sum, ← hps]; exact hs2
private def descB : List ℕ → Bool
  | x :: y :: t => decide (y < x) && descB (y :: t)
  | _ => true
private lemma pw_of_descB : ∀ l : List ℕ, descB l = true → l.Pairwise (fun a b => b < a)
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton _ x
  | x :: y :: t, h => by
    simp only [descB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pw_of_descB (y :: t) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans ((List.pairwise_cons.mp ih).1 z hz) h.1
private lemma nodup_of_descB {l : List ℕ} (h : descB l = true) : l.Nodup :=
  (pw_of_descB l h).imp (fun h => (Nat.ne_of_lt h).symm)
/- ### Part 6: the certificate for `D = 3·5·13·19·23·31` and the box lemma -/
private def baseFs : List (ℕ × ℕ) := [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1)]
private def certL : List ℕ :=
  [880555, 528333, 203205, 176111, 139035, 114855, 85215, 67735, 46345, 40641, 38285, 28405,
   27807, 22971, 17043, 13547, 10695, 9269, 8835, 7657, 6555, 6045, 5681, 4485, 3705, 3565, 2945,
   2185, 2139, 2015, 1767, 1495, 1311, 1235, 1209, 897, 741, 713, 589, 465, 437, 403, 345, 299,
   285, 247, 195, 155, 115, 95, 93, 69, 65, 57, 39, 31, 23, 19, 15, 13, 5, 3, 1]
private def chk (l : List ℕ) : Bool :=
  descB l && l.all (fun x => decide (2641665 % x = 0) && decide (x < 2641665)) &&
  decide (l.sum + 2641665 = 5160960) &&
  (subsetSumIvs_u2 l).any (fun iv => decide (iv.1 ≤ 31) && decide (l.sum - 31 ≤ iv.2))
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem cD : chk certL = true := by decide +kernel
private lemma pp_base : pp baseFs = 2641665 := by decide
private lemma ps_base : ps baseFs = 5160960 := by decide
private lemma pp_eq_map (l : List (ℕ × ℕ)) :
    (l.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = pp l := rfl
/-! ### The box `D·79^a·q₂^a₂⋯q₆^a₆` -/
private lemma primes_79 (a : ℕ) (ys : List (ℕ × ℕ)) (hys : ∀ y ∈ ys, y.1.Prime ∧ 81 ≤ y.1) :
    ∀ x ∈ (79, a) :: ys, x.1.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · norm_num
  · exact (hys x hx).1
private lemma pw_79 (a : ℕ) (ys : List (ℕ × ℕ)) (hys : ∀ y ∈ ys, y.1.Prime ∧ 81 ≤ y.1)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1)) :
    ((79, a) :: ys).Pairwise (fun x y => x.1 < y.1) := by
  refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩
  have := (hys y hy).2
  simp only
  omega
private lemma sigma_79 (a : ℕ) (ys : List (ℕ × ℕ)) (hys : ∀ y ∈ ys, y.1.Prime ∧ 81 ≤ y.1)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1)) :
    ∑ i ∈ (2641665 * pp ((79, a) :: ys)).divisors, i = 5160960 * ps ((79, a) :: ys) := by
  have hFP : ∀ x ∈ baseFs ++ (79, a) :: ys, x.1.Prime := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [baseFs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact primes_79 a ys hys x hx
  have hFPw : (baseFs ++ (79, a) :: ys).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_append]
    refine ⟨?_, pw_79 a ys hys hpw, ?_⟩
    · simp only [baseFs, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil]
      norm_num
    · intro x hx y hy
      have hy' : 79 ≤ y.1 := by
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · have := (hys y hy).2; omega
      simp only [baseFs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  have h := sum_divisors_eq_prod_sigmaPE_u2 _ hFP hFPw
  have e1 : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (baseFs ++ (79, a) :: ys)).prod =
      2641665 * pp ((79, a) :: ys) := by
    rw [pp_eq_map, pp_append, pp_base]
  have e2 : (List.map (fun x : ℕ × ℕ => sigmaPE_u2 x.1 x.2) (baseFs ++ (79, a) :: ys)).prod =
      5160960 * ps ((79, a) :: ys) := by
    show ps (baseFs ++ (79, a) :: ys) = _
    rw [ps_append, ps_base]
  have h' : ∑ i ∈ (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (baseFs ++ (79, a) :: ys)).prod.divisors, i =
      (List.map (fun x : ℕ × ℕ => sigmaPE_u2 x.1 x.2) (baseFs ++ (79, a) :: ys)).prod := h
  rw [e1, e2] at h'
  exact h'
/-- Every weird `n = D·79^a·R` of the box with all proper divisors deficient has `σ(n) = 2n + 30`. -/
private theorem box_delta_79 (a : ℕ) (ha : 0 < a) (ys : List (ℕ × ℕ)) (hlen : ys.length = 5)
    (hys : ∀ y ∈ ys, y.1.Prime ∧ 81 ≤ y.1 ∧ 0 < y.2)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1))
    (n : ℕ) (hn : n = 2641665 * pp ((79, a) :: ys))
    (hlt : n < 10 ^ 21) (hW : n.Weird) (hD : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ i ∈ n.divisors, i = 2 * n + 30 := by
  have hchk := cD
  simp only [chk, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hnd, hdivs⟩, hsum⟩, hmain⟩ := hchk
  set l := certL with hl
  have hnd' : l.Nodup := nodup_of_descB hnd
  have hsum' : l.sum + 2641665 = 5160960 := of_decide_eq_true hsum
  set A0 := l.toFinset with hA0def
  have hA0sum : ∑ x ∈ A0, x = l.sum := by
    rw [hA0def, List.sum_toFinset _ hnd']; simp
  have hA0 : ∀ x ∈ A0, x ∣ 2641665 ∧ x < 2641665 := by
    intro x hx
    have hxl : x ∈ l := List.mem_toFinset.mp hx
    have hh := List.all_eq_true.mp hdivs x hxl
    rw [Bool.and_eq_true] at hh
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hh.1), of_decide_eq_true hh.2⟩
  have hv : ValidIvs_u2 A0 (subsetSumIvs_u2 l) := validIvs_subsetSumIvs_u2 l hnd'
  have hcov0 : ∀ t, 31 ≤ t → t ≤ (∑ x ∈ A0, x) - 31 → ∃ T ⊆ A0, ∑ x ∈ T, x = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 31 := of_decide_eq_true hcond.1
    have hhi : l.sum - 31 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0sum] at ht2
    exact hv iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hlsum : l.sum = 2519295 := by omega
  have epp1 : pp [(79, a)] = 79 ^ a := by simp [pp]
  have eps1 : ps [(79, a)] = sigmaPE_u2 79 a := by simp [ps]
  have hQa : 79 ≤ 79 ^ a := Nat.le_self_pow (by omega) 79
  have hS1 : 79 ^ a ≤ sigmaPE_u2 79 a := sigmaPE_ge_pow_u2 79 a
  have hz1 : ∀ z ∈ [(79, a)], z.1.Prime ∧ ¬ z.1 ∣ 2641665 := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨by norm_num, by norm_num⟩
  have hst1 : ∀ z ∈ [(79, a)], 2 * 31 + z.1 * 31 ≤ (∑ d ∈ A0, d) + 1 := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    rw [hA0sum, hlsum]
    norm_num
  obtain ⟨B1, hB1el, hB1sum, hB1cov⟩ := lift_list (by norm_num : 0 < 31) [(79, a)] A0 2641665
    hA0 hz1 (List.pairwise_singleton _ _) hst1 hcov0
  rw [epp1] at hB1el
  have hB1sum' : ∑ d ∈ B1, d = 2519295 * sigmaPE_u2 79 a := by
    rw [hB1sum, hA0sum, hlsum, eps1]
  have hB1cov' : ∀ t, 31 ≤ t → t ≤ (∑ d ∈ B1, d) - 31 → ∃ T ⊆ B1, ∑ d ∈ T, d = t := by
    intro t h1 h2
    apply hB1cov t h1
    rw [hA0sum, hlsum, eps1]
    rw [hB1sum'] at h2
    exact h2
  have hys79 : ∀ x ∈ ys, 79 ≤ x.1 ∧ 0 < x.2 := fun x hx =>
    ⟨le_trans (by norm_num) (hys x hx).2.1, (hys x hx).2.2⟩
  have hbound : ∀ y ∈ ys, y.1 ≤ 123023 := by
    intro y hy
    have h1 := pp_ge_mem ys hys79 y hy
    rw [hlen] at h1
    norm_num at h1
    rw [hn, pp_cons] at hlt
    have h2 : 2641665 * (79 * (y.1 * 38950081)) ≤ 2641665 * (79 ^ a * pp ys) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hQa h1)
    omega
  have hz2 : ∀ z ∈ ys, z.1.Prime ∧ ¬ z.1 ∣ 2641665 * 79 ^ a := by
    intro z hz
    obtain ⟨hzp, hzlo, _⟩ := hys z hz
    refine ⟨hzp, ?_⟩
    rw [← pp_base, ← epp1, ← pp_append]
    apply not_dvd_pp hzp
    intro x hx
    simp only [baseFs, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by omega⟩
  have hst2 : ∀ z ∈ ys, 2 * 31 + z.1 * 31 ≤ (∑ d ∈ B1, d) + 1 := by
    intro z hz
    have := hbound z hz
    rw [hB1sum']
    have : 2519295 * 79 ≤ 2519295 * sigmaPE_u2 79 a := Nat.mul_le_mul_left _ (hQa.trans hS1)
    omega
  obtain ⟨B, hBel, hBsum, hBcov⟩ := lift_list (by norm_num : 0 < 31) ys B1 (2641665 * 79 ^ a)
    hB1el hz2 hpw hst2 hB1cov'
  have hcmp : (∑ d ∈ B1, d) * ps ys = 2519295 * ps ((79, a) :: ys) := by
    rw [hB1sum', ps_cons]; ring
  have hysF : ∀ y ∈ ys, y.1.Prime ∧ 81 ≤ y.1 := fun y hy => ⟨(hys y hy).1, (hys y hy).2.1⟩
  have hσn : ∑ i ∈ n.divisors, i = 5160960 * ps ((79, a) :: ys) := by
    rw [hn]; exact sigma_79 a ys hysF hpw
  have hσR : ∑ i ∈ (pp ((79, a) :: ys)).divisors, i = ps ((79, a) :: ys) :=
    sum_divisors_eq_prod_sigmaPE_u2 _ (primes_79 a ys hysF) (pw_79 a ys hysF hpw)
  have hRpos : 0 < pp ((79, a) :: ys) := by
    have h1 := pp_ge ys hys79
    rw [pp_cons]
    exact Nat.mul_pos (by positivity) (lt_of_lt_of_le (by positivity) h1)
  have hBel' : ∀ x ∈ B, x ∈ n.properDivisors := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBel x hx
    have e : 2641665 * 79 ^ a * pp ys = n := by rw [hn, pp_cons]; ring
    rw [e] at h1 h2
    exact Nat.mem_properDivisors.mpr ⟨h1, h2⟩
  set R := pp ((79, a) :: ys) with hRdef
  have hnpos : 0 < n := by rw [hn]; exact Nat.mul_pos (by norm_num) hRpos
  have hAb : 2 * n < ∑ i ∈ n.divisors, i := by
    have h1 := hW.1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    unfold Nat.Abundant at h1
    omega
  have hRdef' : R.Deficient := by
    apply hD R
    rw [Nat.mem_properDivisors]
    refine ⟨by rw [hn]; exact dvd_mul_left R 2641665, ?_⟩
    rw [hn]
    omega
  have hσR' : ps ((79, a) :: ys) + 1 ≤ 2 * R := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := R)
    unfold Nat.Deficient at hRdef'
    rw [hσR] at h1
    omega
  by_cases hbigΔ : 31 ≤ (∑ i ∈ n.divisors, i) - 2 * n
  · have hle : (∑ i ∈ n.divisors, i) - 2 * n ≤ (∑ d ∈ B1, d) * ps ys - 31 := by
      rw [hcmp, hσn, hn]
      omega
    obtain ⟨T, hTB, hTs⟩ := hBcov _ hbigΔ hle
    exact (hW.2 (pseudoperfect_of_complement_u2 hnpos hAb (fun x hx => hBel' x (hTB hx)) hTs)).elim
  · rw [hσn] at hbigΔ hAb ⊢
    rw [hn] at hbigΔ hAb ⊢
    omega

/-! ### The box `D·73^a·q₂^a₂⋯q₆^a₆` -/
private lemma primes_73 (a : ℕ) (ys : List (ℕ × ℕ)) (hys : ∀ y ∈ ys, y.1.Prime ∧ 79 ≤ y.1) :
    ∀ x ∈ (73, a) :: ys, x.1.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · norm_num
  · exact (hys x hx).1
private lemma pw_73 (a : ℕ) (ys : List (ℕ × ℕ)) (hys : ∀ y ∈ ys, y.1.Prime ∧ 79 ≤ y.1)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1)) :
    ((73, a) :: ys).Pairwise (fun x y => x.1 < y.1) := by
  refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩
  have := (hys y hy).2
  simp only
  omega
private lemma sigma_73 (a : ℕ) (ys : List (ℕ × ℕ)) (hys : ∀ y ∈ ys, y.1.Prime ∧ 79 ≤ y.1)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1)) :
    ∑ i ∈ (2641665 * pp ((73, a) :: ys)).divisors, i = 5160960 * ps ((73, a) :: ys) := by
  have hFP : ∀ x ∈ baseFs ++ (73, a) :: ys, x.1.Prime := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [baseFs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact primes_73 a ys hys x hx
  have hFPw : (baseFs ++ (73, a) :: ys).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_append]
    refine ⟨?_, pw_73 a ys hys hpw, ?_⟩
    · simp only [baseFs, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil]
      norm_num
    · intro x hx y hy
      have hy' : 73 ≤ y.1 := by
        rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · have := (hys y hy).2; omega
      simp only [baseFs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  have h := sum_divisors_eq_prod_sigmaPE_u2 _ hFP hFPw
  have e1 : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (baseFs ++ (73, a) :: ys)).prod =
      2641665 * pp ((73, a) :: ys) := by
    rw [pp_eq_map, pp_append, pp_base]
  have e2 : (List.map (fun x : ℕ × ℕ => sigmaPE_u2 x.1 x.2) (baseFs ++ (73, a) :: ys)).prod =
      5160960 * ps ((73, a) :: ys) := by
    show ps (baseFs ++ (73, a) :: ys) = _
    rw [ps_append, ps_base]
  have h' : ∑ i ∈ (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (baseFs ++ (73, a) :: ys)).prod.divisors, i =
      (List.map (fun x : ℕ × ℕ => sigmaPE_u2 x.1 x.2) (baseFs ++ (73, a) :: ys)).prod := h
  rw [e1, e2] at h'
  exact h'
/-- Every weird `n = D·73^a·R` of the box with all proper divisors deficient has `σ(n) = 2n + 30`. -/
private theorem box_delta_73 (a : ℕ) (ha : 0 < a) (ys : List (ℕ × ℕ)) (hlen : ys.length = 5)
    (hys : ∀ y ∈ ys, y.1.Prime ∧ 79 ≤ y.1 ∧ 0 < y.2)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1))
    (n : ℕ) (hn : n = 2641665 * pp ((73, a) :: ys))
    (hlt : n < 10 ^ 21) (hW : n.Weird) (hD : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ i ∈ n.divisors, i = 2 * n + 30 := by
  have hchk := cD
  simp only [chk, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hnd, hdivs⟩, hsum⟩, hmain⟩ := hchk
  set l := certL with hl
  have hnd' : l.Nodup := nodup_of_descB hnd
  have hsum' : l.sum + 2641665 = 5160960 := of_decide_eq_true hsum
  set A0 := l.toFinset with hA0def
  have hA0sum : ∑ x ∈ A0, x = l.sum := by
    rw [hA0def, List.sum_toFinset _ hnd']; simp
  have hA0 : ∀ x ∈ A0, x ∣ 2641665 ∧ x < 2641665 := by
    intro x hx
    have hxl : x ∈ l := List.mem_toFinset.mp hx
    have hh := List.all_eq_true.mp hdivs x hxl
    rw [Bool.and_eq_true] at hh
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hh.1), of_decide_eq_true hh.2⟩
  have hv : ValidIvs_u2 A0 (subsetSumIvs_u2 l) := validIvs_subsetSumIvs_u2 l hnd'
  have hcov0 : ∀ t, 31 ≤ t → t ≤ (∑ x ∈ A0, x) - 31 → ∃ T ⊆ A0, ∑ x ∈ T, x = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 31 := of_decide_eq_true hcond.1
    have hhi : l.sum - 31 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0sum] at ht2
    exact hv iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  have hlsum : l.sum = 2519295 := by omega
  have epp1 : pp [(73, a)] = 73 ^ a := by simp [pp]
  have eps1 : ps [(73, a)] = sigmaPE_u2 73 a := by simp [ps]
  have hQa : 73 ≤ 73 ^ a := Nat.le_self_pow (by omega) 73
  have hS1 : 73 ^ a ≤ sigmaPE_u2 73 a := sigmaPE_ge_pow_u2 73 a
  have hz1 : ∀ z ∈ [(73, a)], z.1.Prime ∧ ¬ z.1 ∣ 2641665 := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨by norm_num, by norm_num⟩
  have hst1 : ∀ z ∈ [(73, a)], 2 * 31 + z.1 * 31 ≤ (∑ d ∈ A0, d) + 1 := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    rw [hA0sum, hlsum]
    norm_num
  obtain ⟨B1, hB1el, hB1sum, hB1cov⟩ := lift_list (by norm_num : 0 < 31) [(73, a)] A0 2641665
    hA0 hz1 (List.pairwise_singleton _ _) hst1 hcov0
  rw [epp1] at hB1el
  have hB1sum' : ∑ d ∈ B1, d = 2519295 * sigmaPE_u2 73 a := by
    rw [hB1sum, hA0sum, hlsum, eps1]
  have hB1cov' : ∀ t, 31 ≤ t → t ≤ (∑ d ∈ B1, d) - 31 → ∃ T ⊆ B1, ∑ d ∈ T, d = t := by
    intro t h1 h2
    apply hB1cov t h1
    rw [hA0sum, hlsum, eps1]
    rw [hB1sum'] at h2
    exact h2
  have hys79 : ∀ x ∈ ys, 79 ≤ x.1 ∧ 0 < x.2 := fun x hx =>
    ⟨le_trans (by norm_num) (hys x hx).2.1, (hys x hx).2.2⟩
  have hbound : ∀ y ∈ ys, y.1 ≤ 133134 := by
    intro y hy
    have h1 := pp_ge_mem ys hys79 y hy
    rw [hlen] at h1
    norm_num at h1
    rw [hn, pp_cons] at hlt
    have h2 : 2641665 * (73 * (y.1 * 38950081)) ≤ 2641665 * (73 ^ a * pp ys) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hQa h1)
    omega
  have hz2 : ∀ z ∈ ys, z.1.Prime ∧ ¬ z.1 ∣ 2641665 * 73 ^ a := by
    intro z hz
    obtain ⟨hzp, hzlo, _⟩ := hys z hz
    refine ⟨hzp, ?_⟩
    rw [← pp_base, ← epp1, ← pp_append]
    apply not_dvd_pp hzp
    intro x hx
    simp only [baseFs, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by omega⟩
  have hst2 : ∀ z ∈ ys, 2 * 31 + z.1 * 31 ≤ (∑ d ∈ B1, d) + 1 := by
    intro z hz
    have := hbound z hz
    rw [hB1sum']
    have : 2519295 * 73 ≤ 2519295 * sigmaPE_u2 73 a := Nat.mul_le_mul_left _ (hQa.trans hS1)
    omega
  obtain ⟨B, hBel, hBsum, hBcov⟩ := lift_list (by norm_num : 0 < 31) ys B1 (2641665 * 73 ^ a)
    hB1el hz2 hpw hst2 hB1cov'
  have hcmp : (∑ d ∈ B1, d) * ps ys = 2519295 * ps ((73, a) :: ys) := by
    rw [hB1sum', ps_cons]; ring
  have hysF : ∀ y ∈ ys, y.1.Prime ∧ 79 ≤ y.1 := fun y hy => ⟨(hys y hy).1, (hys y hy).2.1⟩
  have hσn : ∑ i ∈ n.divisors, i = 5160960 * ps ((73, a) :: ys) := by
    rw [hn]; exact sigma_73 a ys hysF hpw
  have hσR : ∑ i ∈ (pp ((73, a) :: ys)).divisors, i = ps ((73, a) :: ys) :=
    sum_divisors_eq_prod_sigmaPE_u2 _ (primes_73 a ys hysF) (pw_73 a ys hysF hpw)
  have hRpos : 0 < pp ((73, a) :: ys) := by
    have h1 := pp_ge ys hys79
    rw [pp_cons]
    exact Nat.mul_pos (by positivity) (lt_of_lt_of_le (by positivity) h1)
  have hBel' : ∀ x ∈ B, x ∈ n.properDivisors := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBel x hx
    have e : 2641665 * 73 ^ a * pp ys = n := by rw [hn, pp_cons]; ring
    rw [e] at h1 h2
    exact Nat.mem_properDivisors.mpr ⟨h1, h2⟩
  set R := pp ((73, a) :: ys) with hRdef
  have hnpos : 0 < n := by rw [hn]; exact Nat.mul_pos (by norm_num) hRpos
  have hAb : 2 * n < ∑ i ∈ n.divisors, i := by
    have h1 := hW.1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    unfold Nat.Abundant at h1
    omega
  have hRdef' : R.Deficient := by
    apply hD R
    rw [Nat.mem_properDivisors]
    refine ⟨by rw [hn]; exact dvd_mul_left R 2641665, ?_⟩
    rw [hn]
    omega
  have hσR' : ps ((73, a) :: ys) + 1 ≤ 2 * R := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := R)
    unfold Nat.Deficient at hRdef'
    rw [hσR] at h1
    omega
  by_cases hbigΔ : 31 ≤ (∑ i ∈ n.divisors, i) - 2 * n
  · have hle : (∑ i ∈ n.divisors, i) - 2 * n ≤ (∑ d ∈ B1, d) * ps ys - 31 := by
      rw [hcmp, hσn, hn]
      omega
    obtain ⟨T, hTB, hTs⟩ := hBcov _ hbigΔ hle
    exact (hW.2 (pseudoperfect_of_complement_u2 hnpos hAb (fun x hx => hBel' x (hTB hx)) hTs)).elim
  · rw [hσn] at hbigΔ hAb ⊢
    rw [hn] at hbigΔ hAb ⊢
    omega

/-! ### Kernel walker -/

def MASK : ℕ := 28182220701789888395583957103943461995072211371276093773394817721037389106417790289438866172148017890126699187951566217096374886743849126609848603256611393349762448412894354026274823266364850803975048664927981519480733916067958742502208862794925131816984549797804572040263242686667790088568255555936865746944

/-- `skip q = true` only for composite `q` below 1024 (prime bitmask). -/
def skip (q : ℕ) : Bool := Nat.blt q 1024 && Nat.beq ((MASK >>> q) % 2) 0

def stopQ (m A Q q : ℕ) : Bool :=
  Nat.ble (10^21) (2641665*Q*q^m) || Nat.ble (172032*A*(q+1)^m) (176111*Q*q^m)

def scanOddTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanOddTo stop accept fuel (i+2))

def start (A Q lo : ℕ) : ℕ :=
  let x := (172032*A) / (176111*Q - 172032*A)
  let s := cond (Nat.ble lo x) x lo
  s + 1 - s % 2

def ok (a d N q : ℕ) : Bool := Nat.blt 0 (N % (d*q - a))

def blockOK (a d N q : ℕ) : Bool :=
    ok a d N (q+0) && ok a d N (q+2) && ok a d N (q+4) && ok a d N (q+6) &&
    ok a d N (q+8) && ok a d N (q+10) && ok a d N (q+12) && ok a d N (q+14) &&
    ok a d N (q+16) && ok a d N (q+18) && ok a d N (q+20) && ok a d N (q+22) &&
    ok a d N (q+24) && ok a d N (q+26) && ok a d N (q+28)

def fin (a d N B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, q =>
      Nat.ble N ((d*q - a)*(d*q - a)) || Nat.ble (10^21) (B*q*q) ||
        (blockOK a d N q && fin a d N B fuel (q+30))

def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, _, _ => false
  | 2, A, Q, lo => Nat.blt (176111*Q) (172032*A) || Nat.beq (176111*Q - 172032*A) 0 ||
      fin (172032*A) (176111*Q - 172032*A)
        ((176111*Q - 172032*A)*(172032*A-1) + (172032*A)*(172032*A)) (2641665*Q)
        10000 (start A Q lo)
  | m+3, A, Q, lo => Nat.blt (176111*Q) (172032*A) ||
      scanOddTo (stopQ (m+3) A Q)
        (fun q => skip q || walk (m+2) (A*(q+1)) (Q*q) (q+2)) 400 (start A Q lo)

/-! ### Bool helpers -/

lemma ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)

lemma ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

lemma blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)

lemma beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-! ### Products -/

def prodS (rs : List ℕ) : ℕ := (rs.map (· + 1)).prod

lemma prodS_cons (x : ℕ) (rs : List ℕ) : prodS (x :: rs) = (x+1) * prodS rs := by
  simp [prodS]

lemma prod_pos_of (rs : List ℕ) (h : ∀ r ∈ rs, 0 < r) : 0 < rs.prod := by
  induction rs with
  | nil => simp
  | cons x rs ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (by simp)) (ih fun r hr => h r (by simp [hr]))

lemma prod_le_prodS (rs : List ℕ) : rs.prod ≤ prodS rs := by
  induction rs with
  | nil => simp [prodS]
  | cons x rs ih =>
    rw [List.prod_cons, prodS_cons]
    exact Nat.mul_le_mul (Nat.le_succ x) ih

lemma prod_lt_prodS (rs : List ℕ) (hne : rs ≠ []) (h : ∀ r ∈ rs, 0 < r) :
    rs.prod < prodS rs := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons x rs =>
    rw [List.prod_cons, prodS_cons]
    have h1 := prod_le_prodS rs
    have h2 := prod_pos_of rs (fun r hr => h r (by simp [hr]))
    nlinarith

lemma pow_le_prod {t : ℕ} (rs : List ℕ) (h : ∀ r ∈ rs, t ≤ r) : t ^ rs.length ≤ rs.prod := by
  induction rs with
  | nil => simp
  | cons x rs ih =>
    rw [List.prod_cons, List.length_cons, pow_succ, mul_comm]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun r hr => h r (by simp [hr]))

lemma ratio_le {t : ℕ} (rs : List ℕ) (h : ∀ r ∈ rs, t ≤ r) :
    prodS rs * t ^ rs.length ≤ rs.prod * (t+1) ^ rs.length := by
  induction rs with
  | nil => simp [prodS]
  | cons x rs ih =>
    rw [prodS_cons, List.prod_cons, List.length_cons, pow_succ, pow_succ]
    have hx : t ≤ x := h x (by simp)
    have ih' := ih fun r hr => h r (by simp [hr])
    have h1 : (x+1) * t ≤ x * (t+1) := by nlinarith
    calc (x + 1) * prodS rs * (t ^ rs.length * t)
        = ((x+1) * t) * (prodS rs * t ^ rs.length) := by ring
      _ ≤ (x * (t+1)) * (rs.prod * (t+1) ^ rs.length) := Nat.mul_le_mul h1 ih'
      _ = x * rs.prod * ((t + 1) ^ rs.length * (t + 1)) := by ring

/-! ### Pruning facts -/

/-- (c): with at least one prime left, the prefix ratio cannot exceed the target. -/
lemma c_le {A Q : ℕ} (rs : List ℕ) (hne : rs ≠ []) (hpos : ∀ r ∈ rs, 0 < r)
    (heq : 172032*A*prodS rs = 176111*Q*rs.prod + 1) : 172032*A ≤ 176111*Q := by
  by_contra hc
  push Not at hc
  have h1 := prod_lt_prodS rs hne hpos
  have h2 := prod_pos_of rs hpos
  have h3 : (176111*Q + 1) * (rs.prod + 1) ≤ 172032*A*prodS rs :=
    Nat.mul_le_mul hc h1
  nlinarith

/-- (b): the remaining primes are at least `t`. -/
lemma b_lt {A Q t : ℕ} (rs : List ℕ) (ht0 : 0 < t) (hpos : ∀ r ∈ rs, 0 < r)
    (ht : ∀ r ∈ rs, t ≤ r)
    (heq : 172032*A*prodS rs = 176111*Q*rs.prod + 1) :
    176111*Q*t^rs.length < 172032*A*(t+1)^rs.length := by
  have hP := prod_pos_of rs hpos
  have hr := ratio_le rs ht
  have h1 : 176111*Q*rs.prod < 172032*A*prodS rs := by omega
  have htp : 0 < t^rs.length := pow_pos ht0 _
  have h2 : 176111*Q*rs.prod * t^rs.length < 172032*A*prodS rs * t^rs.length :=
    Nat.mul_lt_mul_of_pos_right h1 htp
  have h3 : 172032*A*prodS rs * t^rs.length ≤ 172032*A*(rs.prod * (t+1)^rs.length) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ hr
  have h4 : rs.prod * (176111*Q*t^rs.length) < rs.prod * (172032*A*(t+1)^rs.length) := by
    calc rs.prod * (176111*Q*t^rs.length) = 176111*Q*rs.prod * t^rs.length := by ring
      _ < _ := h2.trans_le h3
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left h4

/-- (a): size bound. -/
lemma a_lt {Q t : ℕ} (rs : List ℕ) (ht : ∀ r ∈ rs, t ≤ r)
    (hlt : 2641665*Q*rs.prod < 10^21) : 2641665*Q*t^rs.length < 10^21 :=
  (Nat.mul_le_mul_left _ (pow_le_prod rs ht)).trans_lt hlt

lemma stopQ_false {A Q t : ℕ} (rs : List ℕ) (ht0 : 0 < t) (hpos : ∀ r ∈ rs, 0 < r)
    (ht : ∀ r ∈ rs, t ≤ r) (hlt : 2641665*Q*rs.prod < 10^21)
    (heq : 172032*A*prodS rs = 176111*Q*rs.prod + 1) :
    stopQ rs.length A Q t = false := by
  have ha := a_lt rs ht hlt
  have hb := b_lt rs ht0 hpos ht heq
  simp only [stopQ, ble_false ha, ble_false hb, Bool.or_false]

/-! ### Scans -/

theorem scanOddTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanOddTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hlo : Odd lo) (hxo : Odd x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanOddTo] at ok
  | succ fuel ih =>
    simp only [scanOddTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · have hx2 : lo + 2 ≤ x := by
        rcases hlo with ⟨a, ha⟩
        rcases hxo with ⟨b, hb⟩
        omega
      have hlo2 : Odd (lo + 2) := by
        rcases hlo with ⟨a, ha⟩
        exact ⟨a + 1, by omega⟩
      exact ih ok.2 hx2 hlo2 (fun i hi => hn i (by omega))

theorem fin_hit {a d N B fuel q x : ℕ} (h : fin a d N B fuel q = true) (hqx : q ≤ x)
    (hq : Odd q) (hx : Odd x)
    (hstop : ∀ i, q ≤ i → i ≤ x →
      (Nat.ble N ((d*i - a)*(d*i - a)) || Nat.ble (10^21) (B*i*i)) = false) :
    ok a d N x = true := by
  induction fuel generalizing q with
  | zero => simp [fin] at h
  | succ fuel ih =>
    have hs := hstop q le_rfl hqx
    rw [Bool.or_eq_false_iff] at hs
    rw [fin, hs.1, hs.2, Bool.false_or, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨hb, hf⟩ := h
    by_cases hlt : x < q + 30
    · have hx' : x = q + 0 ∨ x = q + 2 ∨ x = q + 4 ∨ x = q + 6 ∨ x = q + 8 ∨ x = q + 10 ∨
          x = q + 12 ∨ x = q + 14 ∨ x = q + 16 ∨ x = q + 18 ∨ x = q + 20 ∨ x = q + 22 ∨
          x = q + 24 ∨ x = q + 26 ∨ x = q + 28 := by
        rcases hq with ⟨u, hu⟩
        rcases hx with ⟨v, hv⟩
        omega
      simp only [blockOK, Bool.and_eq_true] at hb
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> simp_all
    · have hq30 : Odd (q + 30) := by
        rcases hq with ⟨u, hu⟩
        exact ⟨u + 15, by omega⟩
      exact ih hf (by omega) hq30 (fun i hi hix => hstop i (by omega) hix)

lemma start_ge (A Q lo : ℕ) : lo ≤ start A Q lo := by
  unfold start
  dsimp only
  generalize 172032*A / (176111*Q - 172032*A) = xx
  cases h : Nat.ble lo xx
  · simp only [cond_false]; omega
  · have := ble_true h
    simp only [cond_true]; omega

lemma start_odd (A Q lo : ℕ) : Odd (start A Q lo) := by
  unfold start
  dsimp only
  generalize cond _ _ _ = s
  rw [Nat.odd_iff]
  omega

lemma start_le {A Q lo x : ℕ} (hlo : lo ≤ x) (hx : Odd x)
    (hc : 172032*A*(x+1) ≤ 176111*Q*x) : start A Q lo ≤ x := by
  have hdiv : (172032*A) / (176111*Q - 172032*A) ≤ x := by
    apply Nat.div_le_of_le_mul
    have e1 : 172032*A*(x+1) = 172032*A*x + 172032*A := by ring
    have e2 : (176111*Q - 172032*A) * x = 176111*Q*x - 172032*A*x := Nat.sub_mul _ _ _
    rw [e2]
    omega
  rw [Nat.odd_iff] at hx
  unfold start
  dsimp only
  generalize 172032*A / (176111*Q - 172032*A) = xx at hdiv
  cases h : Nat.ble lo xx
  · simp only [cond_false]; omega
  · simp only [cond_true]; omega

lemma odd_of_prime99 {x : ℕ} (hx : x.Prime) (h : 79 ≤ x) : Odd x :=
  hx.odd_of_ne_two (by omega)

/-- Two primes left. -/
lemma two_ok {A Q lo x y : ℕ} (hx : x.Prime) (hlo : lo ≤ x) (h99 : 79 ≤ lo) (hxy : x < y)
    (hlt : 2641665*Q*(x*y) < 10^21) (hw : walk 2 A Q lo = true) :
    172032*A*((x+1)*(y+1)) ≠ 176111*Q*(x*y) + 1 := by
  intro heq
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · subst h; simp at heq
    · exact h
  -- (c) for the state and for the child
  have hc : 172032*A ≤ 176111*Q := by
    by_contra hc
    push Not at hc
    have h1 : (176111*Q + 1) * ((x+1)*(y+1)) ≤ 172032*A*((x+1)*(y+1)) :=
      Nat.mul_le_mul_right _ hc
    nlinarith
  have hc1 : 172032*A*(x+1) ≤ 176111*Q*x := by
    by_contra hc
    push Not at hc
    have h1 : (176111*Q*x + 1) * (y+1) ≤ 172032*A*(x+1)*(y+1) :=
      Nat.mul_le_mul_right _ hc
    nlinarith
  have hd0 : 176111*Q - 172032*A ≠ 0 := by
    intro h0
    have hab : 176111*Q = 172032*A := by omega
    rw [hab] at heq
    nlinarith
  rw [walk, blt_false hc, beq_false hd0, Bool.false_or, Bool.false_or] at hw
  have hs := start_le hlo (odd_of_prime99 hx (by omega)) hc1
  generalize hd : 176111*Q - 172032*A = d at hw hd0
  generalize ha : 172032*A = a at hw heq hc hc1 hd hs
  generalize hb : 176111*Q = b at heq hc hc1 hd hs
  generalize hN : d*(a-1) + a*a = N at hw
  have hdx : a ≤ d*x := by
    have e1 : d*x = b*x - a*x := by rw [← hd]; exact Nat.sub_mul _ _ _
    have e2 : a*(x+1) = a*x + a := by ring
    omega
  have hdy : d*x < d*y := Nat.mul_lt_mul_of_pos_left hxy (by omega)
  have ha1 : 1 ≤ a := by omega
  have hid : (d*x - a)*(d*y - a) = N := by
    have hdyz : a ≤ d*y := by omega
    rw [← hN]
    have hd' : (d:ℤ) = b - a := by rw [← hd]; push_cast [hc]; ring
    zify [hdx, hdyz, ha1] at heq ⊢
    rw [hd']
    linear_combination ((a:ℤ) - b) * heq
  have hX : 0 < d*x - a := by
    rcases Nat.eq_zero_or_pos (d*x - a) with h | h
    · rw [h, zero_mul] at hid
      have : 0 < a*a := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h
  have hXY : d*x - a < d*y - a := by omega
  have hok := fin_hit hw hs (start_odd A Q lo) (odd_of_prime99 hx (by omega)) (by
      intro i hi hix
      have hmono : d*i - a ≤ d*x - a := Nat.sub_le_sub_right (Nat.mul_le_mul_left d hix) a
      have h1 : (d*i - a)*(d*i - a) < N := by
        rw [← hid]
        calc (d*i - a)*(d*i - a) ≤ (d*x - a)*(d*x - a) := Nat.mul_le_mul hmono hmono
          _ < (d*x - a)*(d*y - a) := Nat.mul_lt_mul_of_pos_left hXY hX
      have h2 : 2641665*Q*i*i < 10^21 := by
        have : i*i ≤ x*y := Nat.mul_le_mul hix (by omega)
        calc 2641665*Q*i*i = 2641665*Q*(i*i) := by ring
          _ ≤ 2641665*Q*(x*y) := Nat.mul_le_mul_left _ this
          _ < _ := hlt
      rw [ble_false h1, ble_false h2]
      rfl)
  have h0 : N % (d*x - a) = 0 := Nat.mod_eq_zero_of_dvd ⟨d*y - a, hid.symm⟩
  simp [ok, h0] at hok

/-! ### Composite skip -/

def smallF (q : ℕ) : Bool :=
  Nat.beq (q % 2) 0 || Nat.beq (q % 3) 0 || Nat.beq (q % 5) 0 || Nat.beq (q % 7) 0 ||
    Nat.beq (q % 11) 0 || Nat.beq (q % 13) 0 || Nat.beq (q % 17) 0 || Nat.beq (q % 19) 0 ||
    Nat.beq (q % 23) 0 || Nat.beq (q % 29) 0 || Nat.beq (q % 31) 0

lemma mask_all : (List.range 1024).all
    (fun q => Nat.blt q 79 || Nat.beq ((MASK >>> q) % 2) 1 || smallF q) = true := by
  decide +kernel

lemma smallF_dvd {q : ℕ} (h : smallF q = true) : ∃ p, 2 ≤ p ∧ p ≤ 31 ∧ p ∣ q := by
  simp only [smallF, Bool.or_eq_true] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h <;>
    exact ⟨_, by norm_num, by norm_num, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)⟩

lemma skip_false {q : ℕ} (hq : q.Prime) (h99 : 79 ≤ q) : skip q = false := by
  unfold skip
  by_cases hlt : q < 1024
  · have hm : (MASK >>> q) % 2 ≠ 0 := by
      intro h0
      have hall := List.all_eq_true.mp mask_all q (List.mem_range.mpr hlt)
      rw [blt_false h99, beq_false (by omega), Bool.false_or, Bool.false_or] at hall
      obtain ⟨p, hp2, hp31, hpd⟩ := smallF_dvd hall
      rcases hq.eq_one_or_self_of_dvd p hpd with h | h <;> omega
    rw [beq_false hm, Bool.and_false]
  · rw [blt_false (by omega), Bool.false_and]

/-! ### Soundness of the walker -/

theorem walk_ok : ∀ (rs : List ℕ) (A Q lo : ℕ), (∀ r ∈ rs, r.Prime ∧ lo ≤ r) →
    rs.Pairwise (· < ·) → 79 ≤ lo → 2641665*Q*rs.prod < 10^21 →
    walk rs.length A Q lo = true → 172032*A*prodS rs ≠ 176111*Q*rs.prod + 1 := by
  intro rs
  induction rs with
  | nil => intro A Q lo _ _ _ _ hw; simp [walk] at hw
  | cons x rest ih =>
    intro A Q lo hpr hpw h99 hlt hw heq
    have hx := hpr x (by simp)
    have hpw' := List.pairwise_cons.mp hpw
    rcases rest with _ | ⟨y, rest'⟩
    · simp [walk] at hw
    rcases rest' with _ | ⟨z, r⟩
    · have hxy : x < y := hpw'.1 y (by simp)
      refine two_ok hx.1 hx.2 h99 hxy (by simpa [mul_assoc] using hlt) hw ?_
      simpa [prodS, mul_assoc] using heq
    · have hall : ∀ t ∈ x :: y :: z :: r, 0 < t := fun t ht => (hpr t ht).1.pos
      have hxmin : ∀ t ∈ x :: y :: z :: r, x ≤ t := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact le_rfl
        · exact (hpw'.1 t ht).le
      have hc := c_le (x :: y :: z :: r) (List.cons_ne_nil _ _) hall heq
      have heq' : 172032*(A*(x+1))*prodS (y :: z :: r) =
          176111*(Q*x)*(y :: z :: r).prod + 1 := by
        rw [prodS_cons, List.prod_cons] at heq
        calc 172032*(A*(x+1))*prodS (y :: z :: r) = 172032*A*((x+1)*prodS (y :: z :: r)) := by
              ring
          _ = 176111*Q*(x*(y :: z :: r).prod) + 1 := heq
          _ = _ := by ring
      have hc1' := c_le (y :: z :: r) (List.cons_ne_nil _ _)
        (fun t ht => hall t (List.mem_cons_of_mem _ ht)) heq'
      have hc1 : 172032*A*(x+1) ≤ 176111*Q*x := by
        calc 172032*A*(x+1) = 172032*(A*(x+1)) := by ring
          _ ≤ 176111*(Q*x) := hc1'
          _ = 176111*Q*x := by ring
      have hw' : walk (r.length + 3) A Q lo = true := hw
      rw [walk, blt_false hc, Bool.false_or] at hw'
      have hxo := odd_of_prime99 hx.1 (by omega)
      have hacc := scanOddTo_hit hw' (start_le hx.2 hxo hc1) (start_odd A Q lo) hxo
        (fun i hi hix => by
          have hi0 : 0 < i := by have := start_ge A Q lo; omega
          exact stopQ_false (x :: y :: z :: r) hi0 hall
            (fun t ht => hix.trans (hxmin t ht)) hlt heq)
      simp only [skip_false hx.1 (by omega), Bool.false_or] at hacc
      refine ih (A*(x+1)) (Q*x) (x+2) ?_ hpw'.2 (by omega) ?_ hacc heq'
      · intro t ht
        have htp := hpr t (List.mem_cons_of_mem _ ht)
        have hxt := hpw'.1 t ht
        have hto := odd_of_prime99 htp.1 (by omega)
        refine ⟨htp.1, ?_⟩
        rcases hxo with ⟨u, hu⟩
        rcases hto with ⟨v, hv⟩
        omega
      · rw [List.prod_cons] at hlt
        calc 2641665*(Q*x)*(y :: z :: r).prod = 2641665*Q*(x*(y :: z :: r).prod) := by ring
          _ < _ := hlt

/-! ### Splitting the top two levels -/

def Cert (m A Q lo : ℕ) : Prop :=
  ∀ rs : List ℕ, rs.length = m → (∀ r ∈ rs, r.Prime ∧ lo ≤ r) → rs.Pairwise (· < ·) →
    2641665*Q*rs.prod < 10^21 → 172032*A*prodS rs ≠ 176111*Q*rs.prod + 1

lemma cert_of_walk {m A Q lo : ℕ} (h99 : 79 ≤ lo) (hw : walk m A Q lo = true) :
    Cert m A Q lo := by
  intro rs hl hp hpw hlt
  subst hl
  exact walk_ok rs A Q lo hp hpw h99 hlt hw

lemma cert_step {m A Q lo E : ℕ} (h99 : 79 ≤ lo) (hE0 : 0 < E) (hE : stopQ (m+1) A Q E = true)
    (h : ∀ x, lo ≤ x → x < E → x.Prime → Cert m (A*(x+1)) (Q*x) (x+2)) :
    Cert (m+1) A Q lo := by
  intro rs hl hp hpw hlt heq
  rcases rs with _ | ⟨x, rest⟩
  · simp at hl
  have hx := hp x (by simp)
  have hpw' := List.pairwise_cons.mp hpw
  have hall : ∀ t ∈ x :: rest, 0 < t := fun t ht => (hp t ht).1.pos
  by_cases hxE : x < E
  · have hxo := odd_of_prime99 hx.1 (by omega)
    refine h x hx.2 hxE hx.1 rest (by simpa using hl) ?_ hpw'.2 ?_ ?_
    · intro t ht
      have htp := hp t (List.mem_cons_of_mem _ ht)
      have hxt := hpw'.1 t ht
      have hto := odd_of_prime99 htp.1 (by omega)
      refine ⟨htp.1, ?_⟩
      rcases hxo with ⟨u, hu⟩
      rcases hto with ⟨v, hv⟩
      omega
    · rw [List.prod_cons] at hlt
      calc 2641665*(Q*x)*rest.prod = 2641665*Q*(x*rest.prod) := by ring
        _ < _ := hlt
    · rw [prodS_cons, List.prod_cons] at heq
      calc 172032*(A*(x+1))*prodS rest = 172032*A*((x+1)*prodS rest) := by ring
        _ = 176111*Q*(x*rest.prod) + 1 := heq
        _ = _ := by ring
  · have hge : ∀ t ∈ x :: rest, E ≤ t := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      · exact (by have := hpw'.1 t ht; omega)
    have := stopQ_false (x :: rest) hE0 hall hge hlt heq
    rw [hl] at this
    rw [this] at hE
    exact absurd hE (by decide)

def segRun (accept : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, i, hi => Nat.ble hi i || (accept i && segRun accept f (i+2) hi)

lemma seg_hit {acc : ℕ → Bool} {f lo hi x : ℕ} (h : segRun acc f lo hi = true)
    (h1 : lo ≤ x) (h2 : x < hi) (hpar : x % 2 = lo % 2) : acc x = true := by
  induction f generalizing lo with
  | zero => simp [segRun] at h
  | succ f ih =>
    rw [segRun, ble_false (by omega), Bool.false_or, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

lemma cert_seg {m A Q lo hi f : ℕ} (h99 : 79 ≤ lo) (hlo : lo % 2 = 1)
    (h : segRun (fun x => skip x || walk m (A*(x+1)) (Q*x) (x+2)) f lo hi = true) :
    ∀ x, lo ≤ x → x < hi → x.Prime → Cert m (A*(x+1)) (Q*x) (x+2) := by
  intro x h1 h2 hp
  have hxo := Nat.odd_iff.mp (odd_of_prime99 hp (by omega))
  have := seg_hit h h1 h2 (by omega)
  simp only [skip_false hp (by omega), Bool.false_or] at this
  exact cert_of_walk (by omega) this

lemma range_union {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ x, a ≤ x → x < b → x.Prime → P x) (h2 : ∀ x, b ≤ x → x < c → x.Prime → P x) :
    ∀ x, a ≤ x → x < c → x.Prime → P x := by
  intro x ha hc hp
  by_cases hb : x < b
  · exact h1 x ha hb hp
  · exact h2 x (by omega) hc hp


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_83_0 : PLift (segRun (fun x => skip x || walk 3 (6720*(x+1)) (6557*x) (x+2)) 205 85 491 = true) := ⟨by decide +kernel⟩

theorem c4_79_83 : Cert 4 6720 6557 85 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 6720 6557 491 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_83_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_89_0 : PLift (segRun (fun x => skip x || walk 3 (7200*(x+1)) (7031*x) (x+2)) 198 91 483 = true) := ⟨by decide +kernel⟩

theorem c4_79_89 : Cert 4 7200 7031 91 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 7200 7031 483 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_89_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_97_0 : PLift (segRun (fun x => skip x || walk 3 (7840*(x+1)) (7663*x) (x+2)) 189 99 473 = true) := ⟨by decide +kernel⟩

theorem c4_79_97 : Cert 4 7840 7663 99 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 7840 7663 473 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_97_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_101_0 : PLift (segRun (fun x => skip x || walk 3 (8160*(x+1)) (7979*x) (x+2)) 184 103 467 = true) := ⟨by decide +kernel⟩

theorem c4_79_101 : Cert 4 8160 7979 103 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 8160 7979 467 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_101_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_103_0 : PLift (segRun (fun x => skip x || walk 3 (8320*(x+1)) (8137*x) (x+2)) 182 105 465 = true) := ⟨by decide +kernel⟩

theorem c4_79_103 : Cert 4 8320 8137 105 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 8320 8137 465 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_103_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_107_0 : PLift (segRun (fun x => skip x || walk 3 (8640*(x+1)) (8453*x) (x+2)) 178 109 461 = true) := ⟨by decide +kernel⟩

theorem c4_79_107 : Cert 4 8640 8453 109 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 8640 8453 461 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_107_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_109_0 : PLift (segRun (fun x => skip x || walk 3 (8800*(x+1)) (8611*x) (x+2)) 176 111 459 = true) := ⟨by decide +kernel⟩

theorem c4_79_109 : Cert 4 8800 8611 111 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 8800 8611 459 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_109_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_113_0 : PLift (segRun (fun x => skip x || walk 3 (9120*(x+1)) (8927*x) (x+2)) 172 115 455 = true) := ⟨by decide +kernel⟩

theorem c4_79_113 : Cert 4 9120 8927 115 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 9120 8927 455 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_113_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_127_0 : PLift (segRun (fun x => skip x || walk 3 (10240*(x+1)) (10033*x) (x+2)) 158 129 441 = true) := ⟨by decide +kernel⟩

theorem c4_79_127 : Cert 4 10240 10033 129 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 10240 10033 441 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_127_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_131_0 : PLift (segRun (fun x => skip x || walk 3 (10560*(x+1)) (10349*x) (x+2)) 155 133 439 = true) := ⟨by decide +kernel⟩

theorem c4_79_131 : Cert 4 10560 10349 133 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 10560 10349 439 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_131_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_137_0 : PLift (segRun (fun x => skip x || walk 3 (11040*(x+1)) (10823*x) (x+2)) 149 139 433 = true) := ⟨by decide +kernel⟩

theorem c4_79_137 : Cert 4 11040 10823 139 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 11040 10823 433 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_137_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_139_0 : PLift (segRun (fun x => skip x || walk 3 (11200*(x+1)) (10981*x) (x+2)) 147 141 431 = true) := ⟨by decide +kernel⟩

theorem c4_79_139 : Cert 4 11200 10981 141 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 11200 10981 431 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_139_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_149_0 : PLift (segRun (fun x => skip x || walk 3 (12000*(x+1)) (11771*x) (x+2)) 139 151 425 = true) := ⟨by decide +kernel⟩

theorem c4_79_149 : Cert 4 12000 11771 151 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 12000 11771 425 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_149_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_151_0 : PLift (segRun (fun x => skip x || walk 3 (12160*(x+1)) (11929*x) (x+2)) 137 153 423 = true) := ⟨by decide +kernel⟩

theorem c4_79_151 : Cert 4 12160 11929 153 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 12160 11929 423 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_151_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_157_0 : PLift (segRun (fun x => skip x || walk 3 (12640*(x+1)) (12403*x) (x+2)) 132 159 419 = true) := ⟨by decide +kernel⟩

theorem c4_79_157 : Cert 4 12640 12403 159 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 12640 12403 419 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_157_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_163_0 : PLift (segRun (fun x => skip x || walk 3 (13120*(x+1)) (12877*x) (x+2)) 127 165 415 = true) := ⟨by decide +kernel⟩

theorem c4_79_163 : Cert 4 13120 12877 165 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 13120 12877 415 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_163_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_167_0 : PLift (segRun (fun x => skip x || walk 3 (13440*(x+1)) (13193*x) (x+2)) 124 169 413 = true) := ⟨by decide +kernel⟩

theorem c4_79_167 : Cert 4 13440 13193 169 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 13440 13193 413 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_167_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_173_0 : PLift (segRun (fun x => skip x || walk 3 (13920*(x+1)) (13667*x) (x+2)) 119 175 409 = true) := ⟨by decide +kernel⟩

theorem c4_79_173 : Cert 4 13920 13667 175 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 13920 13667 409 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_173_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_179_0 : PLift (segRun (fun x => skip x || walk 3 (14400*(x+1)) (14141*x) (x+2)) 114 181 405 = true) := ⟨by decide +kernel⟩

theorem c4_79_179 : Cert 4 14400 14141 181 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 14400 14141 405 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_179_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_181_0 : PLift (segRun (fun x => skip x || walk 3 (14560*(x+1)) (14299*x) (x+2)) 113 183 405 = true) := ⟨by decide +kernel⟩

theorem c4_79_181 : Cert 4 14560 14299 183 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 14560 14299 405 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_181_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_191_0 : PLift (segRun (fun x => skip x || walk 3 (15360*(x+1)) (15089*x) (x+2)) 105 193 399 = true) := ⟨by decide +kernel⟩

theorem c4_79_191 : Cert 4 15360 15089 193 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 15360 15089 399 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_191_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_193_0 : PLift (segRun (fun x => skip x || walk 3 (15520*(x+1)) (15247*x) (x+2)) 103 195 397 = true) := ⟨by decide +kernel⟩

theorem c4_79_193 : Cert 4 15520 15247 195 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 15520 15247 397 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_193_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_197_0 : PLift (segRun (fun x => skip x || walk 3 (15840*(x+1)) (15563*x) (x+2)) 100 199 395 = true) := ⟨by decide +kernel⟩

theorem c4_79_197 : Cert 4 15840 15563 199 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 15840 15563 395 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_197_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_199_0 : PLift (segRun (fun x => skip x || walk 3 (16000*(x+1)) (15721*x) (x+2)) 99 201 395 = true) := ⟨by decide +kernel⟩

theorem c4_79_199 : Cert 4 16000 15721 201 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 16000 15721 395 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_199_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_211_0 : PLift (segRun (fun x => skip x || walk 3 (16960*(x+1)) (16669*x) (x+2)) 90 213 389 = true) := ⟨by decide +kernel⟩

theorem c4_79_211 : Cert 4 16960 16669 213 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 16960 16669 389 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_211_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_223_0 : PLift (segRun (fun x => skip x || walk 3 (17920*(x+1)) (17617*x) (x+2)) 81 225 383 = true) := ⟨by decide +kernel⟩

theorem c4_79_223 : Cert 4 17920 17617 225 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 17920 17617 383 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_223_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_227_0 : PLift (segRun (fun x => skip x || walk 3 (18240*(x+1)) (17933*x) (x+2)) 79 229 383 = true) := ⟨by decide +kernel⟩

theorem c4_79_227 : Cert 4 18240 17933 229 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 18240 17933 383 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_227_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_229_0 : PLift (segRun (fun x => skip x || walk 3 (18400*(x+1)) (18091*x) (x+2)) 77 231 381 = true) := ⟨by decide +kernel⟩

theorem c4_79_229 : Cert 4 18400 18091 231 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 18400 18091 381 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_229_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_233_0 : PLift (segRun (fun x => skip x || walk 3 (18720*(x+1)) (18407*x) (x+2)) 74 235 379 = true) := ⟨by decide +kernel⟩

theorem c4_79_233 : Cert 4 18720 18407 235 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 18720 18407 379 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_233_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_239_0 : PLift (segRun (fun x => skip x || walk 3 (19200*(x+1)) (18881*x) (x+2)) 70 241 377 = true) := ⟨by decide +kernel⟩

theorem c4_79_239 : Cert 4 19200 18881 241 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 19200 18881 377 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_239_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_241_0 : PLift (segRun (fun x => skip x || walk 3 (19360*(x+1)) (19039*x) (x+2)) 69 243 377 = true) := ⟨by decide +kernel⟩

theorem c4_79_241 : Cert 4 19360 19039 243 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 19360 19039 377 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_241_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_251_0 : PLift (segRun (fun x => skip x || walk 3 (20160*(x+1)) (19829*x) (x+2)) 62 253 373 = true) := ⟨by decide +kernel⟩

theorem c4_79_251 : Cert 4 20160 19829 253 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 20160 19829 373 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_251_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_257_0 : PLift (segRun (fun x => skip x || walk 3 (20640*(x+1)) (20303*x) (x+2)) 58 259 371 = true) := ⟨by decide +kernel⟩

theorem c4_79_257 : Cert 4 20640 20303 259 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 20640 20303 371 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_257_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_263_0 : PLift (segRun (fun x => skip x || walk 3 (21120*(x+1)) (20777*x) (x+2)) 54 265 369 = true) := ⟨by decide +kernel⟩

theorem c4_79_263 : Cert 4 21120 20777 265 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 21120 20777 369 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_263_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_269_0 : PLift (segRun (fun x => skip x || walk 3 (21600*(x+1)) (21251*x) (x+2)) 50 271 367 = true) := ⟨by decide +kernel⟩

theorem c4_79_269 : Cert 4 21600 21251 271 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 21600 21251 367 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_269_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_271_0 : PLift (segRun (fun x => skip x || walk 3 (21760*(x+1)) (21409*x) (x+2)) 48 273 365 = true) := ⟨by decide +kernel⟩

theorem c4_79_271 : Cert 4 21760 21409 273 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 21760 21409 365 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_271_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_277_0 : PLift (segRun (fun x => skip x || walk 3 (22240*(x+1)) (21883*x) (x+2)) 44 279 363 = true) := ⟨by decide +kernel⟩

theorem c4_79_277 : Cert 4 22240 21883 279 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 22240 21883 363 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_277_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_281_0 : PLift (segRun (fun x => skip x || walk 3 (22560*(x+1)) (22199*x) (x+2)) 42 283 363 = true) := ⟨by decide +kernel⟩

theorem c4_79_281 : Cert 4 22560 22199 283 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 22560 22199 363 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_281_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_283_0 : PLift (segRun (fun x => skip x || walk 3 (22720*(x+1)) (22357*x) (x+2)) 40 285 361 = true) := ⟨by decide +kernel⟩

theorem c4_79_283 : Cert 4 22720 22357 285 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 22720 22357 361 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_283_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_293_0 : PLift (segRun (fun x => skip x || walk 3 (23520*(x+1)) (23147*x) (x+2)) 34 295 359 = true) := ⟨by decide +kernel⟩

theorem c4_79_293 : Cert 4 23520 23147 295 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 23520 23147 359 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_293_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_307_0 : PLift (segRun (fun x => skip x || walk 3 (24640*(x+1)) (24253*x) (x+2)) 25 309 355 = true) := ⟨by decide +kernel⟩

theorem c4_79_307 : Cert 4 24640 24253 309 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 24640 24253 355 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_307_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_311_0 : PLift (segRun (fun x => skip x || walk 3 (24960*(x+1)) (24569*x) (x+2)) 22 313 353 = true) := ⟨by decide +kernel⟩

theorem c4_79_311 : Cert 4 24960 24569 313 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 24960 24569 353 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_311_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_313_0 : PLift (segRun (fun x => skip x || walk 3 (25120*(x+1)) (24727*x) (x+2)) 21 315 353 = true) := ⟨by decide +kernel⟩

theorem c4_79_313 : Cert 4 25120 24727 315 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 25120 24727 353 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_313_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_317_0 : PLift (segRun (fun x => skip x || walk 3 (25440*(x+1)) (25043*x) (x+2)) 18 319 351 = true) := ⟨by decide +kernel⟩

theorem c4_79_317 : Cert 4 25440 25043 319 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 25440 25043 351 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_317_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_331_0 : PLift (segRun (fun x => skip x || walk 3 (26560*(x+1)) (26149*x) (x+2)) 9 333 347 = true) := ⟨by decide +kernel⟩

theorem c4_79_331 : Cert 4 26560 26149 333 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 26560 26149 347 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_331_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg79_337_0 : PLift (segRun (fun x => skip x || walk 3 (27040*(x+1)) (26623*x) (x+2)) 6 339 347 = true) := ⟨by decide +kernel⟩

theorem c4_79_337 : Cert 4 27040 26623 339 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 27040 26623 347 = true)
    (cert_seg (by norm_num) (by norm_num) seg79_337_0.down)

theorem top4_79 : ∀ x, 81 ≤ x → x < 345 → x.Prime → Cert 4 (80*(x+1)) (79*x) (x+2) := by
  intro x h1 h2 hp
  interval_cases x
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_83
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_89
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_97
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_101
  · exact absurd hp (by norm_num)
  · exact c4_79_103
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_107
  · exact absurd hp (by norm_num)
  · exact c4_79_109
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_113
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_127
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_131
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_137
  · exact absurd hp (by norm_num)
  · exact c4_79_139
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_149
  · exact absurd hp (by norm_num)
  · exact c4_79_151
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_157
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_163
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_167
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_173
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_179
  · exact absurd hp (by norm_num)
  · exact c4_79_181
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_191
  · exact absurd hp (by norm_num)
  · exact c4_79_193
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_197
  · exact absurd hp (by norm_num)
  · exact c4_79_199
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_211
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_223
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_227
  · exact absurd hp (by norm_num)
  · exact c4_79_229
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_233
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_239
  · exact absurd hp (by norm_num)
  · exact c4_79_241
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_251
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_257
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_263
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_269
  · exact absurd hp (by norm_num)
  · exact c4_79_271
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_277
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_281
  · exact absurd hp (by norm_num)
  · exact c4_79_283
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_293
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_307
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_311
  · exact absurd hp (by norm_num)
  · exact c4_79_313
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_317
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_331
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_79_337
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem cert5_79 : Cert 5 80 79 81 :=
  cert_step (m := 4) (by norm_num) (by norm_num) (by decide +kernel : stopQ 5 80 79 345 = true) top4_79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_79_0 : PLift (segRun (fun x => skip x || walk 3 (5920*(x+1)) (5767*x) (x+2)) 215 81 507 = true) := ⟨by decide +kernel⟩

theorem c4_73_79 : Cert 4 5920 5767 81 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 5920 5767 507 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_79_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_83_0 : PLift (segRun (fun x => skip x || walk 3 (6216*(x+1)) (6059*x) (x+2)) 210 85 501 = true) := ⟨by decide +kernel⟩

theorem c4_73_83 : Cert 4 6216 6059 85 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 6216 6059 501 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_83_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_89_0 : PLift (segRun (fun x => skip x || walk 3 (6660*(x+1)) (6497*x) (x+2)) 203 91 493 = true) := ⟨by decide +kernel⟩

theorem c4_73_89 : Cert 4 6660 6497 91 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 6660 6497 493 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_89_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_97_0 : PLift (segRun (fun x => skip x || walk 3 (7252*(x+1)) (7081*x) (x+2)) 193 99 481 = true) := ⟨by decide +kernel⟩

theorem c4_73_97 : Cert 4 7252 7081 99 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 7252 7081 481 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_97_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_101_0 : PLift (segRun (fun x => skip x || walk 3 (7548*(x+1)) (7373*x) (x+2)) 189 103 477 = true) := ⟨by decide +kernel⟩

theorem c4_73_101 : Cert 4 7548 7373 103 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 7548 7373 477 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_101_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_103_0 : PLift (segRun (fun x => skip x || walk 3 (7696*(x+1)) (7519*x) (x+2)) 187 105 475 = true) := ⟨by decide +kernel⟩

theorem c4_73_103 : Cert 4 7696 7519 105 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 7696 7519 475 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_103_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_107_0 : PLift (segRun (fun x => skip x || walk 3 (7992*(x+1)) (7811*x) (x+2)) 183 109 471 = true) := ⟨by decide +kernel⟩

theorem c4_73_107 : Cert 4 7992 7811 109 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 7992 7811 471 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_107_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_109_0 : PLift (segRun (fun x => skip x || walk 3 (8140*(x+1)) (7957*x) (x+2)) 181 111 469 = true) := ⟨by decide +kernel⟩

theorem c4_73_109 : Cert 4 8140 7957 111 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 8140 7957 469 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_109_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_113_0 : PLift (segRun (fun x => skip x || walk 3 (8436*(x+1)) (8249*x) (x+2)) 176 115 463 = true) := ⟨by decide +kernel⟩

theorem c4_73_113 : Cert 4 8436 8249 115 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 8436 8249 463 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_113_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_127_0 : PLift (segRun (fun x => skip x || walk 3 (9472*(x+1)) (9271*x) (x+2)) 163 129 451 = true) := ⟨by decide +kernel⟩

theorem c4_73_127 : Cert 4 9472 9271 129 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 9472 9271 451 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_127_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_131_0 : PLift (segRun (fun x => skip x || walk 3 (9768*(x+1)) (9563*x) (x+2)) 159 133 447 = true) := ⟨by decide +kernel⟩

theorem c4_73_131 : Cert 4 9768 9563 133 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 9768 9563 447 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_131_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_137_0 : PLift (segRun (fun x => skip x || walk 3 (10212*(x+1)) (10001*x) (x+2)) 154 139 443 = true) := ⟨by decide +kernel⟩

theorem c4_73_137 : Cert 4 10212 10001 139 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 10212 10001 443 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_137_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_139_0 : PLift (segRun (fun x => skip x || walk 3 (10360*(x+1)) (10147*x) (x+2)) 152 141 441 = true) := ⟨by decide +kernel⟩

theorem c4_73_139 : Cert 4 10360 10147 141 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 10360 10147 441 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_139_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_149_0 : PLift (segRun (fun x => skip x || walk 3 (11100*(x+1)) (10877*x) (x+2)) 143 151 433 = true) := ⟨by decide +kernel⟩

theorem c4_73_149 : Cert 4 11100 10877 151 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 11100 10877 433 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_149_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_151_0 : PLift (segRun (fun x => skip x || walk 3 (11248*(x+1)) (11023*x) (x+2)) 141 153 431 = true) := ⟨by decide +kernel⟩

theorem c4_73_151 : Cert 4 11248 11023 153 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 11248 11023 431 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_151_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_157_0 : PLift (segRun (fun x => skip x || walk 3 (11692*(x+1)) (11461*x) (x+2)) 136 159 427 = true) := ⟨by decide +kernel⟩

theorem c4_73_157 : Cert 4 11692 11461 159 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 11692 11461 427 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_157_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_163_0 : PLift (segRun (fun x => skip x || walk 3 (12136*(x+1)) (11899*x) (x+2)) 131 165 423 = true) := ⟨by decide +kernel⟩

theorem c4_73_163 : Cert 4 12136 11899 165 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 12136 11899 423 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_163_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_167_0 : PLift (segRun (fun x => skip x || walk 3 (12432*(x+1)) (12191*x) (x+2)) 128 169 421 = true) := ⟨by decide +kernel⟩

theorem c4_73_167 : Cert 4 12432 12191 169 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 12432 12191 421 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_167_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_173_0 : PLift (segRun (fun x => skip x || walk 3 (12876*(x+1)) (12629*x) (x+2)) 123 175 417 = true) := ⟨by decide +kernel⟩

theorem c4_73_173 : Cert 4 12876 12629 175 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 12876 12629 417 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_173_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_179_0 : PLift (segRun (fun x => skip x || walk 3 (13320*(x+1)) (13067*x) (x+2)) 118 181 413 = true) := ⟨by decide +kernel⟩

theorem c4_73_179 : Cert 4 13320 13067 181 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 13320 13067 413 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_179_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_181_0 : PLift (segRun (fun x => skip x || walk 3 (13468*(x+1)) (13213*x) (x+2)) 117 183 413 = true) := ⟨by decide +kernel⟩

theorem c4_73_181 : Cert 4 13468 13213 183 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 13468 13213 413 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_181_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_191_0 : PLift (segRun (fun x => skip x || walk 3 (14208*(x+1)) (13943*x) (x+2)) 109 193 407 = true) := ⟨by decide +kernel⟩

theorem c4_73_191 : Cert 4 14208 13943 193 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 14208 13943 407 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_191_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_193_0 : PLift (segRun (fun x => skip x || walk 3 (14356*(x+1)) (14089*x) (x+2)) 107 195 405 = true) := ⟨by decide +kernel⟩

theorem c4_73_193 : Cert 4 14356 14089 195 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 14356 14089 405 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_193_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_197_0 : PLift (segRun (fun x => skip x || walk 3 (14652*(x+1)) (14381*x) (x+2)) 104 199 403 = true) := ⟨by decide +kernel⟩

theorem c4_73_197 : Cert 4 14652 14381 199 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 14652 14381 403 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_197_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_199_0 : PLift (segRun (fun x => skip x || walk 3 (14800*(x+1)) (14527*x) (x+2)) 103 201 403 = true) := ⟨by decide +kernel⟩

theorem c4_73_199 : Cert 4 14800 14527 201 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 14800 14527 403 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_199_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_211_0 : PLift (segRun (fun x => skip x || walk 3 (15688*(x+1)) (15403*x) (x+2)) 94 213 397 = true) := ⟨by decide +kernel⟩

theorem c4_73_211 : Cert 4 15688 15403 213 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 15688 15403 397 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_211_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_223_0 : PLift (segRun (fun x => skip x || walk 3 (16576*(x+1)) (16279*x) (x+2)) 85 225 391 = true) := ⟨by decide +kernel⟩

theorem c4_73_223 : Cert 4 16576 16279 225 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 16576 16279 391 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_223_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_227_0 : PLift (segRun (fun x => skip x || walk 3 (16872*(x+1)) (16571*x) (x+2)) 82 229 389 = true) := ⟨by decide +kernel⟩

theorem c4_73_227 : Cert 4 16872 16571 229 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 16872 16571 389 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_227_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_229_0 : PLift (segRun (fun x => skip x || walk 3 (17020*(x+1)) (16717*x) (x+2)) 81 231 389 = true) := ⟨by decide +kernel⟩

theorem c4_73_229 : Cert 4 17020 16717 231 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 17020 16717 389 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_229_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_233_0 : PLift (segRun (fun x => skip x || walk 3 (17316*(x+1)) (17009*x) (x+2)) 78 235 387 = true) := ⟨by decide +kernel⟩

theorem c4_73_233 : Cert 4 17316 17009 235 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 17316 17009 387 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_233_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_239_0 : PLift (segRun (fun x => skip x || walk 3 (17760*(x+1)) (17447*x) (x+2)) 74 241 385 = true) := ⟨by decide +kernel⟩

theorem c4_73_239 : Cert 4 17760 17447 241 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 17760 17447 385 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_239_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_241_0 : PLift (segRun (fun x => skip x || walk 3 (17908*(x+1)) (17593*x) (x+2)) 72 243 383 = true) := ⟨by decide +kernel⟩

theorem c4_73_241 : Cert 4 17908 17593 243 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 17908 17593 383 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_241_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_251_0 : PLift (segRun (fun x => skip x || walk 3 (18648*(x+1)) (18323*x) (x+2)) 66 253 381 = true) := ⟨by decide +kernel⟩

theorem c4_73_251 : Cert 4 18648 18323 253 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 18648 18323 381 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_251_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_257_0 : PLift (segRun (fun x => skip x || walk 3 (19092*(x+1)) (18761*x) (x+2)) 61 259 377 = true) := ⟨by decide +kernel⟩

theorem c4_73_257 : Cert 4 19092 18761 259 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 19092 18761 377 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_257_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_263_0 : PLift (segRun (fun x => skip x || walk 3 (19536*(x+1)) (19199*x) (x+2)) 57 265 375 = true) := ⟨by decide +kernel⟩

theorem c4_73_263 : Cert 4 19536 19199 265 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 19536 19199 375 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_263_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_269_0 : PLift (segRun (fun x => skip x || walk 3 (19980*(x+1)) (19637*x) (x+2)) 53 271 373 = true) := ⟨by decide +kernel⟩

theorem c4_73_269 : Cert 4 19980 19637 271 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 19980 19637 373 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_269_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_271_0 : PLift (segRun (fun x => skip x || walk 3 (20128*(x+1)) (19783*x) (x+2)) 52 273 373 = true) := ⟨by decide +kernel⟩

theorem c4_73_271 : Cert 4 20128 19783 273 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 20128 19783 373 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_271_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_277_0 : PLift (segRun (fun x => skip x || walk 3 (20572*(x+1)) (20221*x) (x+2)) 48 279 371 = true) := ⟨by decide +kernel⟩

theorem c4_73_277 : Cert 4 20572 20221 279 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 20572 20221 371 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_277_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_281_0 : PLift (segRun (fun x => skip x || walk 3 (20868*(x+1)) (20513*x) (x+2)) 45 283 369 = true) := ⟨by decide +kernel⟩

theorem c4_73_281 : Cert 4 20868 20513 283 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 20868 20513 369 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_281_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_283_0 : PLift (segRun (fun x => skip x || walk 3 (21016*(x+1)) (20659*x) (x+2)) 44 285 369 = true) := ⟨by decide +kernel⟩

theorem c4_73_283 : Cert 4 21016 20659 285 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 21016 20659 369 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_283_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_293_0 : PLift (segRun (fun x => skip x || walk 3 (21756*(x+1)) (21389*x) (x+2)) 37 295 365 = true) := ⟨by decide +kernel⟩

theorem c4_73_293 : Cert 4 21756 21389 295 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 21756 21389 365 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_293_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_307_0 : PLift (segRun (fun x => skip x || walk 3 (22792*(x+1)) (22411*x) (x+2)) 28 309 361 = true) := ⟨by decide +kernel⟩

theorem c4_73_307 : Cert 4 22792 22411 309 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 22792 22411 361 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_307_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_311_0 : PLift (segRun (fun x => skip x || walk 3 (23088*(x+1)) (22703*x) (x+2)) 26 313 361 = true) := ⟨by decide +kernel⟩

theorem c4_73_311 : Cert 4 23088 22703 313 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 23088 22703 361 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_311_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_313_0 : PLift (segRun (fun x => skip x || walk 3 (23236*(x+1)) (22849*x) (x+2)) 24 315 359 = true) := ⟨by decide +kernel⟩

theorem c4_73_313 : Cert 4 23236 22849 315 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 23236 22849 359 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_313_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_317_0 : PLift (segRun (fun x => skip x || walk 3 (23532*(x+1)) (23141*x) (x+2)) 22 319 359 = true) := ⟨by decide +kernel⟩

theorem c4_73_317 : Cert 4 23532 23141 319 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 23532 23141 359 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_317_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_331_0 : PLift (segRun (fun x => skip x || walk 3 (24568*(x+1)) (24163*x) (x+2)) 13 333 355 = true) := ⟨by decide +kernel⟩

theorem c4_73_331 : Cert 4 24568 24163 333 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 24568 24163 355 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_331_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_337_0 : PLift (segRun (fun x => skip x || walk 3 (25012*(x+1)) (24601*x) (x+2)) 9 339 353 = true) := ⟨by decide +kernel⟩

theorem c4_73_337 : Cert 4 25012 24601 339 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 25012 24601 353 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_337_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_347_0 : PLift (segRun (fun x => skip x || walk 3 (25752*(x+1)) (25331*x) (x+2)) 3 349 351 = true) := ⟨by decide +kernel⟩

theorem c4_73_347 : Cert 4 25752 25331 349 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 25752 25331 351 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_347_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg73_349_0 : PLift (segRun (fun x => skip x || walk 3 (25900*(x+1)) (25477*x) (x+2)) 2 351 351 = true) := ⟨by decide +kernel⟩

theorem c4_73_349 : Cert 4 25900 25477 351 :=
  cert_step (m := 3) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 4 25900 25477 351 = true)
    (cert_seg (by norm_num) (by norm_num) seg73_349_0.down)

theorem top4_73 : ∀ x, 79 ≤ x → x < 351 → x.Prime → Cert 4 (74*(x+1)) (73*x) (x+2) := by
  intro x h1 h2 hp
  interval_cases x
  · exact c4_73_79
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_83
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_89
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_97
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_101
  · exact absurd hp (by norm_num)
  · exact c4_73_103
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_107
  · exact absurd hp (by norm_num)
  · exact c4_73_109
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_113
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_127
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_131
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_137
  · exact absurd hp (by norm_num)
  · exact c4_73_139
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_149
  · exact absurd hp (by norm_num)
  · exact c4_73_151
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_157
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_163
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_167
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_173
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_179
  · exact absurd hp (by norm_num)
  · exact c4_73_181
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_191
  · exact absurd hp (by norm_num)
  · exact c4_73_193
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_197
  · exact absurd hp (by norm_num)
  · exact c4_73_199
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_211
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_223
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_227
  · exact absurd hp (by norm_num)
  · exact c4_73_229
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_233
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_239
  · exact absurd hp (by norm_num)
  · exact c4_73_241
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_251
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_257
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_263
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_269
  · exact absurd hp (by norm_num)
  · exact c4_73_271
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_277
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_281
  · exact absurd hp (by norm_num)
  · exact c4_73_283
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_293
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_307
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_311
  · exact absurd hp (by norm_num)
  · exact c4_73_313
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_317
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_331
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_337
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c4_73_347
  · exact absurd hp (by norm_num)
  · exact c4_73_349
  · exact absurd hp (by norm_num)

theorem cert5_73 : Cert 5 74 73 79 :=
  cert_step (m := 4) (by norm_num) (by norm_num) (by decide +kernel : stopQ 5 74 73 351 = true) top4_73

/-! ### Squarefree and square-factor cases of `σ(n) = 2n + 30` -/
lemma sigmaPE_one (p : ℕ) : sigmaPE_u2 p 1 = p + 1 := by
  simp [sigmaPE_u2, add_comm]

lemma sqfree_eval : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, y.2 = 1) →
    ps ys = prodS (ys.map Prod.fst) ∧ pp ys = (ys.map Prod.fst).prod
  | [], _ => by simp [ps, pp, prodS]
  | (p, e) :: t, h => by
    have he : e = 1 := h (p, e) (List.mem_cons_self ..)
    subst he
    obtain ⟨h1, h2⟩ := sqfree_eval t (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨?_, ?_⟩
    · rw [ps_cons, h1, List.map_cons, prodS_cons, sigmaPE_one]
    · rw [pp_cons, h2, List.map_cons, List.prod_cons, pow_one]

lemma sPE_mulQ (p e : ℕ) (he : 0 < e) : (p + 1) * p ^ e ≤ p * sigmaPE_u2 p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h := sigmaPE_ge_pow_u2 p k
  simp only [sigmaPE_u2]
  have : p * p ^ k = p ^ (k + 1) := by rw [pow_succ']
  nlinarith

lemma sPE_ratioT {p e T : ℕ} (hp : 0 < p) (hpT : p ≤ T) (he : 0 < e) :
    (T + 1) * p ^ e ≤ T * sigmaPE_u2 p e := by
  have h := sPE_mulQ p e he
  have h2 : p * ((T + 1) * p ^ e) ≤ p * (T * sigmaPE_u2 p e) := by
    calc p * ((T + 1) * p ^ e) = ((T + 1) * p) * p ^ e := by ring
      _ ≤ (T * (p + 1)) * p ^ e := Nat.mul_le_mul_right _ (by nlinarith)
      _ = T * ((p + 1) * p ^ e) := by ring
      _ ≤ T * (p * sigmaPE_u2 p e) := Nat.mul_le_mul_left _ h
      _ = p * (T * sigmaPE_u2 p e) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hp

lemma pow_ge_selfQ {p e : ℕ} (hp : 0 < p) (he : 0 < e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

lemma pow_ge_sqQ {Q p e : ℕ} (hQ : 0 < Q) (hp : Q ≤ p) (he : 2 ≤ e) : Q * p ≤ p ^ e := by
  calc Q * p ≤ p * p := Nat.mul_le_mul_right _ hp
    _ = p ^ 2 := (sq p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he

lemma prime_ge79 {p : ℕ} (hp : p.Prime) (h : 75 ≤ p) : 79 ≤ p := by
  by_contra hc
  have : p = 75 ∨ p = 76 ∨ p = 77 ∨ p = 78 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp


/-- Square-factor case for `q₁ = 79`: size forces `q₅ ≤ 337`, so
`σ(P)/P ≥ (80/79)(338/337)⁴`, too large for `5160960·σ(P) = 5283330·P + 30`. -/
theorem square_case_79 (a : ℕ) (ha : 0 < a) (ys : List (ℕ × ℕ)) (hlen : ys.length = 5)
    (hys : ∀ y ∈ ys, y.1.Prime ∧ 81 ≤ y.1 ∧ 0 < y.2)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1))
    (hsf : ¬ (a = 1 ∧ ∀ y ∈ ys, y.2 = 1))
    (hlt : 2641665 * pp ((79, a) :: ys) < 10 ^ 21)
    (hσ : 5160960 * ps ((79, a) :: ys) = 2 * (2641665 * pp ((79, a) :: ys)) + 30) : False := by
  match ys, hlen, hys, hpw, hsf, hlt, hσ with
  | [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)], _, hys, hpw, hsf, hlt, hσ =>
    simp only [pp, ps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hσ hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hys hsf
    obtain ⟨⟨_, h1, f1⟩, ⟨_, h2, f2⟩, ⟨_, h3, f3⟩, ⟨_, h4, f4⟩, ⟨_, h5, f5⟩⟩ := hys
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true] at hpw
    obtain ⟨⟨l12, l13, l14, l15⟩, ⟨l23, l24, l25⟩, ⟨l34, l35⟩, l45⟩ := hpw
    have hsq : 2 ≤ a ∨ 2 ≤ e1 ∨ 2 ≤ e2 ∨ 2 ≤ e3 ∨ 2 ≤ e4 ∨ 2 ≤ e5 := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact hsf ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have g0 := pow_ge_selfQ (p := 79) (by norm_num) ha
    have g1 := pow_ge_selfQ (p := p1) (by omega) f1
    have g2 := pow_ge_selfQ (p := p2) (by omega) f2
    have g3 := pow_ge_selfQ (p := p3) (by omega) f3
    have g4 := pow_ge_selfQ (p := p4) (by omega) f4
    have g5 := pow_ge_selfQ (p := p5) (by omega) f5
    have hM : 79 * (79 * (p1 * (p2 * (p3 * (p4 * p5))))) ≤
        79 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) := by
      rcases hsq with s | s | s | s | s | s
      · have := pow_ge_sqQ (Q := 79) (by norm_num) (le_refl 79) s
        calc 79 * (79 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              (79 * 79) * (p1 * (p2 * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 79) (by norm_num) (by omega : 79 ≤ p1) s
        calc 79 * (79 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              79 * ((79 * p1) * (p2 * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 79) (by norm_num) (by omega : 79 ≤ p2) s
        calc 79 * (79 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              79 * (p1 * ((79 * p2) * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 79) (by norm_num) (by omega : 79 ≤ p3) s
        calc 79 * (79 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              79 * (p1 * (p2 * ((79 * p3) * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 79) (by norm_num) (by omega : 79 ≤ p4) s
        calc 79 * (79 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              79 * (p1 * (p2 * (p3 * ((79 * p4) * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 79) (by norm_num) (by omega : 79 ≤ p5) s
        calc 79 * (79 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              79 * (p1 * (p2 * (p3 * (p4 * (79 * p5))))) := by ring
          _ ≤ _ := by gcongr
    have hp4 : p4 ≤ 337 := by
      by_contra hc
      push Not at hc
      have hlow : 81 * 81 * 81 * 338 * 338 ≤ p1 * (p2 * (p3 * (p4 * p5))) := by
        calc 81 * 81 * 81 * 338 * 338 = 81 * (81 * (81 * (338 * 338))) := by ring
          _ ≤ _ := by gcongr <;> omega
      have hY := (Nat.mul_le_mul_left 79 (Nat.mul_le_mul_left 79 hlow)).trans hM
      exact absurd ((Nat.mul_le_mul_left 2641665 hY).trans_lt hlt) (by norm_num)
    have r0 := sPE_ratioT (p := 79) (e := a) (T := 79) (by norm_num) le_rfl ha
    have r1 := sPE_ratioT (p := p1) (T := 337) (by omega) (by omega) f1
    have r2 := sPE_ratioT (p := p2) (T := 337) (by omega) (by omega) f2
    have r3 := sPE_ratioT (p := p3) (T := 337) (by omega) (by omega) f3
    have r4 := sPE_ratioT (p := p4) (T := 337) (by omega) hp4 f4
    have r5 := sigmaPE_ge_pow_u2 p5 e5
    have hR : (80 * 338 ^ 4) * (79 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5))))) ≤
        (79 * 337 ^ 4) * (sigmaPE_u2 79 a * (sigmaPE_u2 p1 e1 * (sigmaPE_u2 p2 e2 *
          (sigmaPE_u2 p3 e3 * (sigmaPE_u2 p4 e4 * sigmaPE_u2 p5 e5))))) := by
      calc (80 * 338 ^ 4) * (79 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))))
          = ((79 + 1) * 79 ^ a) * (((337 + 1) * p1 ^ e1) * (((337 + 1) * p2 ^ e2) *
              (((337 + 1) * p3 ^ e3) * (((337 + 1) * p4 ^ e4) * p5 ^ e5)))) := by ring
        _ ≤ (79 * sigmaPE_u2 79 a) * ((337 * sigmaPE_u2 p1 e1) * ((337 * sigmaPE_u2 p2 e2) *
              ((337 * sigmaPE_u2 p3 e3) * ((337 * sigmaPE_u2 p4 e4) * sigmaPE_u2 p5 e5)))) := by
            gcongr
        _ = _ := by ring
    have hY : 0 < 79 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) := by
      have : 0 < 79 * (79 * (p1 * (p2 * (p3 * (p4 * p5))))) := by positivity
      omega
    norm_num at hR
    clear * - hR hσ hY
    generalize 79 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) = Y at *
    generalize sigmaPE_u2 79 a * (sigmaPE_u2 p1 e1 * (sigmaPE_u2 p2 e2 *
          (sigmaPE_u2 p3 e3 * (sigmaPE_u2 p4 e4 * sigmaPE_u2 p5 e5)))) = X at *
    omega

set_option maxHeartbeats 4000000 in
/-- The case `q₁ = 79`. -/
theorem finish_79 (a : ℕ) (ha : 0 < a) (ys : List (ℕ × ℕ)) (hlen : ys.length = 5)
    (hys : ∀ y ∈ ys, y.1.Prime ∧ 81 ≤ y.1 ∧ 0 < y.2)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1))
    (n : ℕ) (hn : n = 2641665 * pp ((79, a) :: ys))
    (hlt : n < 10 ^ 21) (hW : n.Weird) (hD : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hσ := box_delta_79 a ha ys hlen hys hpw n hn hlt hW hD
  have hσ2 := sigma_79 a ys (fun y hy => ⟨(hys y hy).1, (hys y hy).2.1⟩) hpw
  rw [← hn] at hσ2
  rw [hσ2, hn] at hσ
  rw [hn] at hlt
  by_cases hsf : a = 1 ∧ ∀ y ∈ ys, y.2 = 1
  · obtain ⟨rfl, hall⟩ := hsf
    obtain ⟨hpsE, hppE⟩ := sqfree_eval ys hall
    rw [ps_cons, pp_cons, hpsE, hppE, sigmaPE_one, pow_one] at hσ
    rw [pp_cons, hppE, pow_one] at hlt
    clear hW hD hn
    have heq : 172032*80*prodS (ys.map Prod.fst) = 176111*79*(ys.map Prod.fst).prod + 1 := by
      generalize prodS (ys.map Prod.fst) = X at hσ ⊢
      generalize (ys.map Prod.fst).prod = Y at hσ ⊢
      omega
    have hlt' : 2641665*79*(ys.map Prod.fst).prod < 10^21 := by
      generalize (ys.map Prod.fst).prod = Y at hlt ⊢
      omega
    refine cert5_79 (ys.map Prod.fst) (by rw [List.length_map, hlen]) ?_
      (List.pairwise_map.2 hpw) hlt' heq
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact ⟨(hys y hy).1, (hys y hy).2.1⟩
  · exact square_case_79 a ha ys hlen hys hpw hsf hlt hσ


/-- Square-factor case for `q₁ = 73`: size forces `q₅ ≤ 379`, so
`σ(P)/P ≥ (74/73)(380/379)⁴`, too large for `5160960·σ(P) = 5283330·P + 30`. -/
theorem square_case_73 (a : ℕ) (ha : 0 < a) (ys : List (ℕ × ℕ)) (hlen : ys.length = 5)
    (hys : ∀ y ∈ ys, y.1.Prime ∧ 79 ≤ y.1 ∧ 0 < y.2)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1))
    (hsf : ¬ (a = 1 ∧ ∀ y ∈ ys, y.2 = 1))
    (hlt : 2641665 * pp ((73, a) :: ys) < 10 ^ 21)
    (hσ : 5160960 * ps ((73, a) :: ys) = 2 * (2641665 * pp ((73, a) :: ys)) + 30) : False := by
  match ys, hlen, hys, hpw, hsf, hlt, hσ with
  | [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)], _, hys, hpw, hsf, hlt, hσ =>
    simp only [pp, ps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hσ hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hys hsf
    obtain ⟨⟨_, h1, f1⟩, ⟨_, h2, f2⟩, ⟨_, h3, f3⟩, ⟨_, h4, f4⟩, ⟨_, h5, f5⟩⟩ := hys
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true] at hpw
    obtain ⟨⟨l12, l13, l14, l15⟩, ⟨l23, l24, l25⟩, ⟨l34, l35⟩, l45⟩ := hpw
    have hsq : 2 ≤ a ∨ 2 ≤ e1 ∨ 2 ≤ e2 ∨ 2 ≤ e3 ∨ 2 ≤ e4 ∨ 2 ≤ e5 := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact hsf ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have g0 := pow_ge_selfQ (p := 73) (by norm_num) ha
    have g1 := pow_ge_selfQ (p := p1) (by omega) f1
    have g2 := pow_ge_selfQ (p := p2) (by omega) f2
    have g3 := pow_ge_selfQ (p := p3) (by omega) f3
    have g4 := pow_ge_selfQ (p := p4) (by omega) f4
    have g5 := pow_ge_selfQ (p := p5) (by omega) f5
    have hM : 73 * (73 * (p1 * (p2 * (p3 * (p4 * p5))))) ≤
        73 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) := by
      rcases hsq with s | s | s | s | s | s
      · have := pow_ge_sqQ (Q := 73) (by norm_num) (le_refl 73) s
        calc 73 * (73 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              (73 * 73) * (p1 * (p2 * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 73) (by norm_num) (by omega : 73 ≤ p1) s
        calc 73 * (73 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              73 * ((73 * p1) * (p2 * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 73) (by norm_num) (by omega : 73 ≤ p2) s
        calc 73 * (73 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              73 * (p1 * ((73 * p2) * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 73) (by norm_num) (by omega : 73 ≤ p3) s
        calc 73 * (73 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              73 * (p1 * (p2 * ((73 * p3) * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 73) (by norm_num) (by omega : 73 ≤ p4) s
        calc 73 * (73 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              73 * (p1 * (p2 * (p3 * ((73 * p4) * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sqQ (Q := 73) (by norm_num) (by omega : 73 ≤ p5) s
        calc 73 * (73 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              73 * (p1 * (p2 * (p3 * (p4 * (73 * p5))))) := by ring
          _ ≤ _ := by gcongr
    have hp4 : p4 ≤ 379 := by
      by_contra hc
      push Not at hc
      have hlow : 79 * 79 * 79 * 380 * 380 ≤ p1 * (p2 * (p3 * (p4 * p5))) := by
        calc 79 * 79 * 79 * 380 * 380 = 79 * (79 * (79 * (380 * 380))) := by ring
          _ ≤ _ := by gcongr <;> omega
      have hY := (Nat.mul_le_mul_left 73 (Nat.mul_le_mul_left 73 hlow)).trans hM
      exact absurd ((Nat.mul_le_mul_left 2641665 hY).trans_lt hlt) (by norm_num)
    have r0 := sPE_ratioT (p := 73) (e := a) (T := 73) (by norm_num) le_rfl ha
    have r1 := sPE_ratioT (p := p1) (T := 379) (by omega) (by omega) f1
    have r2 := sPE_ratioT (p := p2) (T := 379) (by omega) (by omega) f2
    have r3 := sPE_ratioT (p := p3) (T := 379) (by omega) (by omega) f3
    have r4 := sPE_ratioT (p := p4) (T := 379) (by omega) hp4 f4
    have r5 := sigmaPE_ge_pow_u2 p5 e5
    have hR : (74 * 380 ^ 4) * (73 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5))))) ≤
        (73 * 379 ^ 4) * (sigmaPE_u2 73 a * (sigmaPE_u2 p1 e1 * (sigmaPE_u2 p2 e2 *
          (sigmaPE_u2 p3 e3 * (sigmaPE_u2 p4 e4 * sigmaPE_u2 p5 e5))))) := by
      calc (74 * 380 ^ 4) * (73 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))))
          = ((73 + 1) * 73 ^ a) * (((379 + 1) * p1 ^ e1) * (((379 + 1) * p2 ^ e2) *
              (((379 + 1) * p3 ^ e3) * (((379 + 1) * p4 ^ e4) * p5 ^ e5)))) := by ring
        _ ≤ (73 * sigmaPE_u2 73 a) * ((379 * sigmaPE_u2 p1 e1) * ((379 * sigmaPE_u2 p2 e2) *
              ((379 * sigmaPE_u2 p3 e3) * ((379 * sigmaPE_u2 p4 e4) * sigmaPE_u2 p5 e5)))) := by
            gcongr
        _ = _ := by ring
    have hY : 0 < 73 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) := by
      have : 0 < 73 * (73 * (p1 * (p2 * (p3 * (p4 * p5))))) := by positivity
      omega
    norm_num at hR
    clear * - hR hσ hY
    generalize 73 ^ a * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) = Y at *
    generalize sigmaPE_u2 73 a * (sigmaPE_u2 p1 e1 * (sigmaPE_u2 p2 e2 *
          (sigmaPE_u2 p3 e3 * (sigmaPE_u2 p4 e4 * sigmaPE_u2 p5 e5)))) = X at *
    omega

set_option maxHeartbeats 4000000 in
/-- The case `q₁ = 73`. -/
theorem finish_73 (a : ℕ) (ha : 0 < a) (ys : List (ℕ × ℕ)) (hlen : ys.length = 5)
    (hys : ∀ y ∈ ys, y.1.Prime ∧ 79 ≤ y.1 ∧ 0 < y.2)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1))
    (n : ℕ) (hn : n = 2641665 * pp ((73, a) :: ys))
    (hlt : n < 10 ^ 21) (hW : n.Weird) (hD : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hσ := box_delta_73 a ha ys hlen hys hpw n hn hlt hW hD
  have hσ2 := sigma_73 a ys (fun y hy => ⟨(hys y hy).1, (hys y hy).2.1⟩) hpw
  rw [← hn] at hσ2
  rw [hσ2, hn] at hσ
  rw [hn] at hlt
  by_cases hsf : a = 1 ∧ ∀ y ∈ ys, y.2 = 1
  · obtain ⟨rfl, hall⟩ := hsf
    obtain ⟨hpsE, hppE⟩ := sqfree_eval ys hall
    rw [ps_cons, pp_cons, hpsE, hppE, sigmaPE_one, pow_one] at hσ
    rw [pp_cons, hppE, pow_one] at hlt
    clear hW hD hn
    have heq : 172032*74*prodS (ys.map Prod.fst) = 176111*73*(ys.map Prod.fst).prod + 1 := by
      generalize prodS (ys.map Prod.fst) = X at hσ ⊢
      generalize (ys.map Prod.fst).prod = Y at hσ ⊢
      omega
    have hlt' : 2641665*73*(ys.map Prod.fst).prod < 10^21 := by
      generalize (ys.map Prod.fst).prod = Y at hlt ⊢
      omega
    refine cert5_73 (ys.map Prod.fst) (by rw [List.length_map, hlen]) ?_
      (List.pairwise_map.2 hpw) hlt' heq
    intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact ⟨(hys y hy).1, (hys y hy).2.1⟩
  · exact square_case_73 a ha ys hlen hys hpw hsf hlt hσ

/-! ### The step -/
theorem core : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h81 xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases ys with _ | ⟨⟨q, a⟩, ys'⟩
  · simp at hlen
  simp only [List.foldr_cons] at hys
  obtain ⟨hq73, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hq81 : 81 ≤ q
  · exact h81 xs ((q, a) :: ys') ⟨hxs0, ⟨hq81, hq2, hqp, hqodd, ha, hrest⟩, hlen⟩ ⟨hpr, hpw⟩
      hlt hW hD
  have hq : q = 73 ∨ q = 79 := by
    have : q = 73 ∨ q = 74 ∨ q = 75 ∨ q = 76 ∨ q = 77 ∨ q = 78 ∨ q = 79 ∨ q = 80 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hqp (by norm_num)
    · exact absurd hqp (by norm_num)
    · exact absurd hqp (by norm_num)
    · exact absurd hqp (by norm_num)
    · exact absurd hqp (by norm_num)
    · exact Or.inr rfl
    · exact absurd hqp (by norm_num)
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, e1⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, e2⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, e3⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, e4⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p5, e5⟩, xs6, hs5, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 1 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, _, he1⟩
  obtain rfl : e1 = 1 := (he1 rfl).symm
  rcases hs2 with ⟨_, rfl, _, he2⟩
  obtain rfl : e2 = 1 := (he2 rfl).symm
  rcases hs3 with ⟨_, rfl, _, he3⟩
  obtain rfl : e3 = 1 := (he3 rfl).symm
  rcases hs4 with ⟨_, rfl, _, he4⟩
  obtain rfl : e4 = 1 := (he4 rfl).symm
  rcases hs5 with ⟨_, rfl, _, he5⟩
  obtain rfl : e5 = 1 := (he5 rfl).symm
  have hfacts := foldr_facts ys' (q + 2) hrest
  have hpw' : ys'.Pairwise (fun x y => x.1 < y.1) :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).2
  have hlen' : ys'.length = 5 := by simpa using hlen
  have hprs : ∀ y ∈ ys', y.1.Prime := fun y hy =>
    hpr y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have hn : n = 2641665 * pp ((q, a) :: ys') := by
    rw [← pp_eq_map]
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]
    ring
  rcases hq with rfl | rfl
  · refine finish_73 a ha ys' hlen' (fun y hy => ⟨hprs y hy, ?_, (hfacts y hy).2.1⟩) hpw' n hn hlt hW hD
    exact prime_ge79 (hprs y hy) (hfacts y hy).1
  · exact finish_79 a ha ys' hlen' (fun y hy => ⟨hprs y hy, (hfacts y hy).1, (hfacts y hy).2.1⟩)
      hpw' n hn hlt hW hD

end E470K4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := E470K4.core
