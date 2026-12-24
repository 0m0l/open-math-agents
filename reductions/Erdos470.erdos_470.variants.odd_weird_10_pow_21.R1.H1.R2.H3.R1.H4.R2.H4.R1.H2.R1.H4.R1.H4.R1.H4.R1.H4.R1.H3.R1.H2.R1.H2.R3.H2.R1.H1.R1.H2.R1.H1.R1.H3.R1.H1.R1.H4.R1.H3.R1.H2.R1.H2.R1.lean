import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2
-- Credit: @survexman

/-!
Box `n = 3³·7^a·19^b·23^c·31^d·q₁^e₁q₂^e₂q₃^e₃q₄^e₄ < 10²¹` (`a ≥ 2`, `b, c, d ≥ 1`),
primes `103 ≤ q₁ < q₂ < q₃ < q₄` (step H2).

Proved here (`box_delta`): such an `n` that is weird with all proper divisors deficient has
`σ(n) - 2n ∈ {2, 6, 14, 18}`.
* Size: `7^a·19^b < 4.62·10⁸`, so `a ≤ 8`, `b ≤ 5`; `q₃ ≤ 72600`, `q₄ ≤ 6·10⁷`.
* One kernel certificate (`cAll`, all feasible `(a, b)`) lists the proper divisors of
  `M = 3³7^a19^b`; their subset sums cover `[46, s(M) - 46]` and 10, 22, 26, 30, 34, 38;
  also `s(M) ≥ 20463` and `8 ∣ σ(M)`.
* The cover is lifted (`lift_list`) over `23^c·31^d`, then over each `qᵢ^eᵢ` one at a time
  (the step condition uses the growing partial sum).
* `Z·R = 23^c31^d·∏qᵢ^eᵢ` is a deficient proper divisor, so `Δ = σ(n) - 2n ≤ s(M)σ(ZR) - M`;
  `Δ ≥ 46` gives a pseudoperfect witness. Below 46: `8 ∣ σ(n)` and `n` odd give `Δ ≡ 2 (mod 4)`;
  10, 22, 26, 30, 34, 38 are subset sums of divisors of `M`, and 42 = 19 + 23.

Left: the Diophantine equations `σ(n) = 2n + Δ` for `Δ ∈ {6, 18}` (H1, `3 ∣ Δ`) and
`Δ ∈ {2, 14}` (H2), which are genuine subset-sum holes of the divisors of `n`.

The sigmaPE lemmas, the interval-list subset-sum certifier, the prime-power lifting lemma and the
complement lemma are reused from bdolan02's box proofs (PRs 235310, 235023) as copied in
sibling closes-leaf proofs (PR #298130, #301210, #301432).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1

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

private lemma pp_ge : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 75 ≤ x.1 ∧ 0 < x.2) → 75 ^ l.length ≤ pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 := h (p, e) (List.mem_cons_self ..)
    have h2 : 75 ≤ p ^ e := le_trans h1.1 (Nat.le_self_pow (by simp at h1; omega) p)
    exact Nat.mul_le_mul h2 (pp_ge t (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private lemma pp_ge_mem : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 75 ≤ x.1 ∧ 0 < x.2) →
    ∀ y ∈ l, y.1 * 75 ^ (l.length - 1) ≤ pp l
  | [], _, y, hy => by simp at hy
  | (p, e) :: t, h, y, hy => by
    rw [pp_cons, List.length_cons, Nat.add_sub_cancel]
    have h1 := h (p, e) (List.mem_cons_self ..)
    have hpe : p ≤ p ^ e := Nat.le_self_pow (by simp at h1; omega) p
    have h75 : 75 ≤ p ^ e := le_trans h1.1 hpe
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Nat.mul_le_mul hpe (pp_ge t (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    · have ih := pp_ge_mem t (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy'
      have hlen : 0 < t.length := List.length_pos_of_mem hy'
      have h3 : y.1 * 75 ^ t.length = 75 * (y.1 * 75 ^ (t.length - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, t.length = k + 1 := ⟨t.length - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]; ring
      rw [h3]; exact Nat.mul_le_mul h75 ih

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

/- ### Part 6: the finite certificate over the exponents of 5, 37, 41, 47, 53 -/

private def divsL (fs : List (ℕ × ℕ)) : List ℕ :=
  fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def L0 (fs : List (ℕ × ℕ)) : List ℕ :=
  ((divsL fs).filter (fun x => decide (x < pp fs))).foldr insD []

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

/- ### Part 6: certificates for `M = 3³·7^a·19^b` and the box lemma -/

private def baseFs (a b : ℕ) : List (ℕ × ℕ) := [(3, 3), (7, a), (19, b)]

private def chk (a b : ℕ) : Bool :=
  descB (L0 (baseFs a b)) &&
  (L0 (baseFs a b)).all (fun x => decide (pp (baseFs a b) % x = 0) && decide (x < pp (baseFs a b))) &&
  decide ((L0 (baseFs a b)).sum + pp (baseFs a b) = ps (baseFs a b)) &&
  decide (20463 ≤ (L0 (baseFs a b)).sum) &&
  decide (ps (baseFs a b) % 8 = 0) &&
  (subsetSumIvs_u2 (L0 (baseFs a b))).any
    (fun iv => decide (iv.1 ≤ 46) && decide ((L0 (baseFs a b)).sum - 46 ≤ iv.2)) &&
  [10, 22, 26, 30, 34, 38].all
    (fun t => (subsetSumIvs_u2 (L0 (baseFs a b))).any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def chkAll : Bool :=
  (List.range 9).all fun a => (List.range 6).all fun b =>
    !(decide (2 ≤ a) && decide (1 ≤ b) && decide (7 ^ a * 19 ^ b < 462000000)) || chk a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem cAll : chkAll = true := by decide +kernel

private lemma chk_of (a b : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) (ha9 : a < 9) (hb6 : b < 6)
    (hs : 7 ^ a * 19 ^ b < 462000000) : chk a b = true := by
  have h := cAll
  unfold chkAll at h
  have h1 := List.all_eq_true.mp h a (List.mem_range.mpr ha9)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb6)
  simpa [ha, hb, hs] using h2

private lemma pp_one (q a : ℕ) : pp [(q, a)] = q ^ a := by simp [pp]
private lemma ps_one (q a : ℕ) : ps [(q, a)] = sigmaPE_u2 q a := by simp [ps]

private lemma not_dvd_pp_lt {q : ℕ} (hq : q.Prime) (l : List (ℕ × ℕ))
    (hl : ∀ x ∈ l, x.1.Prime ∧ x.1 < q) : ¬ q ∣ pp l :=
  not_dvd_pp hq l (fun x hx => ⟨(hl x hx).1, Nat.ne_of_lt (hl x hx).2⟩)

private lemma ps_ge_pp : ∀ l : List (ℕ × ℕ), pp l ≤ ps l
  | [] => le_rfl
  | (p, e) :: t => by
    rw [pp_cons, ps_cons]
    exact Nat.mul_le_mul (sigmaPE_ge_pow_u2 p e) (ps_ge_pp t)

private lemma fin_cases_delta {n S : ℕ} (h1 : 2 * n < S) (h2 : ¬ 46 ≤ S - 2 * n)
    (h3 : n % 2 = 1) (h4 : 8 ∣ S) (h5 : ¬ S - 2 * n = 42)
    (h6 : ¬ S - 2 * n ∈ [10, 22, 26, 30, 34, 38]) :
    S = 2 * n + 2 ∨ S = 2 * n + 6 ∨ S = 2 * n + 14 ∨ S = 2 * n + 18 := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at h6
  omega

/-- Every weird `n` of the box with all proper divisors deficient has
`σ(n) - 2n ∈ {2, 6, 14, 18}`. -/
private theorem box_delta (a b c d q1 e1 q2 e2 q3 e3 q4 e4 : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h1lo : 103 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3) (he4 : 0 < e4)
    (n : ℕ) (hn : n = 3 ^ 3 * 7 ^ a * 19 ^ b * (23 ^ c * 31 ^ d) *
      (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))))
    (hlt : n < 10 ^ 21) (hW : n.Weird) (hD : ∀ m ∈ n.properDivisors, m.Deficient) :
    ∑ i ∈ n.divisors, i = 2 * n + 2 ∨ ∑ i ∈ n.divisors, i = 2 * n + 6 ∨
      ∑ i ∈ n.divisors, i = 2 * n + 14 ∨ ∑ i ∈ n.divisors, i = 2 * n + 18 := by
  set M := pp (baseFs a b) with hMdef
  set K := 7 ^ a * 19 ^ b with hKdef
  have hMv : M = 27 * K := by simp [hMdef, hKdef, pp, baseFs]
  set zZ : List (ℕ × ℕ) := [(23, c), (31, d)] with hzZ
  set Z := pp zZ with hZdef
  have hZv : Z = 23 ^ c * 31 ^ d := by simp [hZdef, hzZ, pp]
  set rs : List (ℕ × ℕ) := [(q1, e1), (q2, e2), (q3, e3), (q4, e4)] with hrs
  set R := pp rs with hRdef
  have hRv : R = q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4)) := by simp [hRdef, hrs, pp]
  have hnR : n = M * Z * R := by rw [hn, hMv, hZv, hRv, hKdef]; ring
  -- lower bounds
  have hq1a : q1 ≤ q1 ^ e1 := Nat.le_self_pow he1.ne' q1
  have hq2a : q2 ≤ q2 ^ e2 := Nat.le_self_pow he2.ne' q2
  have hq3a : q3 ≤ q3 ^ e3 := Nat.le_self_pow he3.ne' q3
  have hq4a : q4 ≤ q4 ^ e4 := Nat.le_self_pow he4.ne' q4
  have hRge : q1 * (q2 * (q3 * q4)) ≤ R := by
    rw [hRv]; exact Nat.mul_le_mul hq1a (Nat.mul_le_mul hq2a (Nat.mul_le_mul hq3a hq4a))
  have h23c : 23 ≤ 23 ^ c := Nat.le_self_pow (by omega) 23
  have h31d : 31 ≤ 31 ^ d := Nat.le_self_pow (by omega) 31
  have hZge : 23 * 31 ≤ Z := by rw [hZv]; exact Nat.mul_le_mul h23c h31d
  have h7a : 7 ^ 2 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have h19b : 19 ≤ 19 ^ b := Nat.le_self_pow (by omega) 19
  have hKge : 7 ^ 2 * 19 ≤ K := Nat.mul_le_mul h7a h19b
  have hP : 103 * (103 * (103 * 103)) ≤ q1 * (q2 * (q3 * q4)) :=
    Nat.mul_le_mul h1lo (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have hn1 : 27 * K * (23 * 31) * (q1 * (q2 * (q3 * q4))) ≤ n := by
    rw [hnR, hMv]; exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl hZge) hRge
  have hn2 : 27 * K * (23 * 31) * (103 * (103 * (103 * 103))) ≤ n :=
    le_trans (Nat.mul_le_mul le_rfl hP) hn1
  have hKlt : K < 462000000 := by omega
  have ha9 : a < 9 := by
    by_contra h
    have : 7 ^ 9 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 7 ^ 9 * 19 ≤ K := Nat.mul_le_mul this h19b
    omega
  have hb6 : b < 6 := by
    by_contra h
    have : 19 ^ 6 ≤ 19 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 7 ^ 2 * 19 ^ 6 ≤ K := Nat.mul_le_mul h7a this
    omega
  -- bounds on the new primes
  have hMZ : 27 * (7 ^ 2 * 19) * (23 * 31) ≤ 27 * K * (23 * 31) :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl hKge) le_rfl
  have hQ : 17922681 * (q1 * (q2 * (q3 * q4))) ≤ n := le_trans (Nat.mul_le_mul hMZ le_rfl) hn1
  have hq3b : q3 ≤ 72600 := by
    by_contra h
    have : 103 * (103 * (72600 * 72600)) ≤ q1 * (q2 * (q3 * q4)) :=
      Nat.mul_le_mul h1lo (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    omega
  have hq4b : q4 ≤ 60000000 := by
    have : 103 * (103 * (103 * q4)) ≤ q1 * (q2 * (q3 * q4)) :=
      Nat.mul_le_mul h1lo (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) le_rfl))
    omega
  -- the certificate
  have hchk := chk_of a b ha hb ha9 hb6 hKlt
  simp only [chk, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hnd, hdivs⟩, hsum⟩, hbig⟩, h8⟩, hmain⟩, hsmall⟩ := hchk
  set l := L0 (baseFs a b) with hl
  have hnd' : l.Nodup := nodup_of_descB hnd
  have hsum' : l.sum + M = ps (baseFs a b) := of_decide_eq_true hsum
  have hbig' : 20463 ≤ l.sum := of_decide_eq_true hbig
  have h8' : ps (baseFs a b) % 8 = 0 := of_decide_eq_true h8
  set A0 := l.toFinset with hA0def
  have hA0sum : ∑ x ∈ A0, x = l.sum := by
    rw [hA0def, List.sum_toFinset _ hnd']; simp
  have hA0 : ∀ x ∈ A0, x ∣ M ∧ x < M := by
    intro x hx
    have hxl : x ∈ l := List.mem_toFinset.mp hx
    have hh := List.all_eq_true.mp hdivs x hxl
    rw [Bool.and_eq_true] at hh
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hh.1), of_decide_eq_true hh.2⟩
  have hv : ValidIvs_u2 A0 (subsetSumIvs_u2 l) := validIvs_subsetSumIvs_u2 l hnd'
  have hcov0 : ∀ t, 46 ≤ t → t ≤ (∑ x ∈ A0, x) - 46 → ∃ T ⊆ A0, ∑ x ∈ T, x = t := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hmain
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 46 := of_decide_eq_true hcond.1
    have hhi : l.sum - 46 ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    rw [hA0sum] at ht2
    exact hv iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
  -- the full factor list
  set FL : List (ℕ × ℕ) := baseFs a b ++ zZ ++ rs with hFL
  have hFP : ∀ x ∈ FL, x.1.Prime := by
    intro x hx
    simp only [hFL, baseFs, hzZ, hrs, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | assumption | norm_num
  have hFPw : FL.Pairwise (fun x y => x.1 < y.1) := by
    simp only [hFL, baseFs, hzZ, hrs, List.cons_append, List.nil_append, List.pairwise_cons,
      List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun _ h => h.elim, trivial⟩
  have hpre : ∀ (pre : List (ℕ × ℕ)) (q : ℕ), q.Prime →
      (∀ x ∈ pre, x.1.Prime ∧ x.1 < q) → ¬ q ∣ pp pre := fun pre q hq h => not_dvd_pp_lt hq pre h
  -- lift over 23^c 31^d
  obtain ⟨A1, hA1el, hA1sum, hA1cov⟩ := lift_list (by norm_num : 0 < 46) zZ A0 M hA0
    (by
      intro z hz
      simp only [hzZ, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl
      · refine ⟨by norm_num, hpre _ _ (by norm_num) ?_⟩
        intro x hx
        simp only [baseFs, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num
      · refine ⟨by norm_num, hpre _ _ (by norm_num) ?_⟩
        intro x hx
        simp only [baseFs, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num)
    (by simp [hzZ])
    (by
      intro z hz
      simp only [hzZ, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl <;> simp only <;> omega)
    hcov0
  have hpsZ : 23 * 31 ≤ ps zZ := by
    have := ps_ge_pp zZ
    omega
  have hA1sum' : 20463 * (23 * 31) ≤ ∑ d ∈ A1, d := by
    rw [hA1sum, hA0sum]; exact Nat.mul_le_mul hbig' hpsZ
  -- lift over q1
  obtain ⟨A2, hA2el, hA2sum, hA2cov⟩ := lift_list (by norm_num : 0 < 46) [(q1, e1)] A1
    (M * pp zZ) hA1el
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      refine ⟨hq1, ?_⟩
      rw [← pp_append]
      apply hpre _ _ hq1
      intro x hx
      simp only [baseFs, hzZ, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by simp only; omega⟩)
    (List.pairwise_singleton _ _)
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      simp only
      omega)
    (fun t h1 h2 => hA1cov t h1 (by rw [← hA1sum]; exact h2))
  have hps1 : q1 ≤ ps [(q1, e1)] := by
    rw [ps_one]; exact le_trans hq1a (sigmaPE_ge_pow_u2 q1 e1)
  have hA2sum' : 20463 * (23 * 31) * 103 ≤ ∑ d ∈ A2, d := by
    rw [hA2sum]; exact Nat.mul_le_mul hA1sum' (le_trans h1lo hps1)
  -- lift over q2
  obtain ⟨A3, hA3el, hA3sum, hA3cov⟩ := lift_list (by norm_num : 0 < 46) [(q2, e2)] A2
    (M * pp zZ * pp [(q1, e1)]) hA2el
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      refine ⟨hq2, ?_⟩
      rw [← pp_append, ← pp_append]
      apply hpre _ _ hq2
      intro x hx
      simp only [baseFs, hzZ, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨hq1, by simp only; omega⟩ | refine ⟨by norm_num, by simp only; omega⟩)
    (List.pairwise_singleton _ _)
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      simp only
      omega)
    (fun t h1 h2 => hA2cov t h1 (by rw [← hA2sum]; exact h2))
  have hps2 : q2 ≤ ps [(q2, e2)] := by
    rw [ps_one]; exact le_trans hq2a (sigmaPE_ge_pow_u2 q2 e2)
  have hA3sum' : 20463 * (23 * 31) * 103 * 103 ≤ ∑ d ∈ A3, d := by
    rw [hA3sum]; exact Nat.mul_le_mul hA2sum' (le_trans (by omega) hps2)
  -- lift over q3
  obtain ⟨A4, hA4el, hA4sum, hA4cov⟩ := lift_list (by norm_num : 0 < 46) [(q3, e3)] A3
    (M * pp zZ * pp [(q1, e1)] * pp [(q2, e2)]) hA3el
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      refine ⟨hq3, ?_⟩
      rw [← pp_append, ← pp_append, ← pp_append]
      apply hpre _ _ hq3
      intro x hx
      simp only [baseFs, hzZ, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨hq1, by simp only; omega⟩ | exact ⟨hq2, by simp only; omega⟩ |
          refine ⟨by norm_num, by simp only; omega⟩)
    (List.pairwise_singleton _ _)
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      simp only
      omega)
    (fun t h1 h2 => hA3cov t h1 (by rw [← hA3sum]; exact h2))
  have hps3 : q3 ≤ ps [(q3, e3)] := by
    rw [ps_one]; exact le_trans hq3a (sigmaPE_ge_pow_u2 q3 e3)
  have hA4sum' : 20463 * (23 * 31) * 103 * 103 * 103 ≤ ∑ d ∈ A4, d := by
    rw [hA4sum]; exact Nat.mul_le_mul hA3sum' (le_trans (by omega) hps3)
  -- lift over q4
  obtain ⟨B, hBel, hBsum, hBcov⟩ := lift_list (by norm_num : 0 < 46) [(q4, e4)] A4
    (M * pp zZ * pp [(q1, e1)] * pp [(q2, e2)] * pp [(q3, e3)]) hA4el
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      refine ⟨hq4, ?_⟩
      rw [← pp_append, ← pp_append, ← pp_append, ← pp_append]
      apply hpre _ _ hq4
      intro x hx
      simp only [baseFs, hzZ, List.cons_append, List.nil_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact ⟨hq1, by simp only; omega⟩ | exact ⟨hq2, by simp only; omega⟩ |
          exact ⟨hq3, by simp only; omega⟩ | refine ⟨by norm_num, by simp only; omega⟩)
    (List.pairwise_singleton _ _)
    (by
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      subst hz
      simp only
      omega)
    (fun t h1 h2 => hA4cov t h1 (by rw [← hA4sum]; exact h2))
  have hM : M * pp zZ * pp [(q1, e1)] * pp [(q2, e2)] * pp [(q3, e3)] * pp [(q4, e4)] = n := by
    rw [pp_one, pp_one, pp_one, pp_one, hnR, hRv]; ring
  -- σ(n) = σ(M)·σ(Z R)
  set W := zZ ++ rs with hW'
  have hσn : ∑ i ∈ n.divisors, i = ps (baseFs a b) * ps W := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 FL hFP hFPw
    have e1' : (FL.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod = n := by
      show pp FL = n
      rw [hFL, pp_append, pp_append, hnR]
    have e2' : (FL.map fun ((p, e) : ℕ × ℕ) => sigmaPE_u2 p e).prod =
        ps (baseFs a b) * ps W := by
      show ps FL = _
      rw [hFL, hW', List.append_assoc, ps_append]
    rw [e1', e2'] at h
    exact h
  have hWpp : pp W = Z * R := by rw [hW', pp_append]
  have hWP : ∀ x ∈ W, x.1.Prime := fun x hx => hFP x (by
    rw [hFL, List.append_assoc]; exact List.mem_append_right _ hx)
  have hWPw : W.Pairwise (fun x y => x.1 < y.1) := by
    have := hFPw
    rw [hFL, List.append_assoc] at this
    exact (List.pairwise_append.mp this).2.1
  have hσW : ∑ i ∈ (Z * R).divisors, i = ps W := by
    rw [← hWpp]; exact sum_divisors_eq_prod_sigmaPE_u2 W hWP hWPw
  have hRpos : 0 < q1 * (q2 * (q3 * q4)) := by omega
  have hZRpos : 0 < Z * R := Nat.mul_pos (by omega) (by omega)
  have hnpos : 0 < n := by omega
  have hAb : 2 * n < ∑ i ∈ n.divisors, i := by
    have h1 := hW.1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    unfold Nat.Abundant at h1
    omega
  have hMge : 2 ≤ M := by omega
  have hZRdef : (Z * R).Deficient := by
    apply hD (Z * R)
    rw [Nat.mem_properDivisors]
    refine ⟨by rw [hnR, mul_assoc]; exact dvd_mul_left _ M, ?_⟩
    rw [hnR, mul_assoc]
    have : 2 * (Z * R) ≤ M * (Z * R) := Nat.mul_le_mul_right _ hMge
    omega
  have hσW' : ps W + 1 ≤ 2 * (Z * R) := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := Z * R)
    unfold Nat.Deficient at hZRdef
    rw [hσW] at h1
    omega
  have hkey : M * ps W + M ≤ 2 * n := by
    have := Nat.mul_le_mul_left M hσW'
    have e1 : M * (ps W + 1) = M * ps W + M := by ring
    have e2 : M * (2 * (Z * R)) = 2 * n := by rw [hnR]; ring
    omega
  have hσsplit : ∑ i ∈ n.divisors, i = l.sum * ps W + M * ps W := by
    rw [hσn, ← hsum']; ring
  have hpsW : ps W = ps zZ * ps [(q1, e1)] * ps [(q2, e2)] * ps [(q3, e3)] * ps [(q4, e4)] := by
    simp only [hW', hzZ, hrs, ps, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hBsum' : ∑ d ∈ B, d = l.sum * ps W := by
    rw [hBsum, hA4sum, hA3sum, hA2sum, hA1sum, hA0sum, hpsW]; ring
  have hBel' : ∀ x ∈ B, x ∈ n.properDivisors := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBel x hx
    rw [hM] at h1 h2
    exact Nat.mem_properDivisors.mpr ⟨h1, h2⟩
  have hM46 : 46 ≤ M := by omega
  by_cases hbigΔ : 46 ≤ (∑ i ∈ n.divisors, i) - 2 * n
  · have hle : (∑ i ∈ n.divisors, i) - 2 * n ≤ l.sum * ps W - 46 := by
      rw [hσsplit]
      rw [hσsplit] at hbigΔ
      omega
    have hB0 : (∑ d ∈ A4, d) * ps [(q4, e4)] = l.sum * ps W := by rw [← hBsum, hBsum']
    obtain ⟨T, hTB, hTs⟩ := hBcov _ hbigΔ (by rw [hB0]; exact hle)
    exact (hW.2 (pseudoperfect_of_complement_u2 hnpos hAb (fun x hx => hBel' x (hTB hx)) hTs)).elim
  · -- Δ ≡ 2 (mod 4)
    have hodd : n % 2 = 1 := by
      have o3 : Odd (3 ^ 3 * 7 ^ a * 19 ^ b * (23 ^ c * 31 ^ d)) := by
        refine Odd.mul (Odd.mul (Odd.mul ?_ ?_) ?_) (Odd.mul ?_ ?_) <;>
          exact Odd.pow (by decide)
      have oR : Odd (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) := by
        refine Odd.mul (Odd.pow ?_) (Odd.mul (Odd.pow ?_) (Odd.mul (Odd.pow ?_) (Odd.pow ?_)))
        · exact hq1.odd_of_ne_two (by omega)
        · exact hq2.odd_of_ne_two (by omega)
        · exact hq3.odd_of_ne_two (by omega)
        · exact hq4.odd_of_ne_two (by omega)
      rw [hn]; exact Nat.odd_iff.mp (Odd.mul o3 oR)
    have h8σ : 8 ∣ ∑ i ∈ n.divisors, i := by
      rw [hσn]; exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h8') _
    by_cases h42 : (∑ i ∈ n.divisors, i) - 2 * n = 42
    · exfalso
      have h19 : 19 ∣ n := by
        rw [hn]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right
          (Dvd.dvd.mul_left (dvd_pow_self 19 (by omega)) _) _) _
      have h23' : 23 ∣ n := by
        rw [hn]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left
          (Dvd.dvd.mul_right (dvd_pow_self 23 (by omega)) _) _) _
      have hn19 : 23 < n := by omega
      have hTp : ({19, 23} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Nat.mem_properDivisors.mpr ⟨h19, by omega⟩
        · exact Nat.mem_properDivisors.mpr ⟨h23', hn19⟩
      exact hW.2 (pseudoperfect_of_complement_u2 hnpos hAb hTp (by rw [h42]; decide))
    by_cases hmem : (∑ i ∈ n.divisors, i) - 2 * n ∈ [10, 22, 26, 30, 34, 38]
    · exfalso
      have hh := List.all_eq_true.mp hsmall _ hmem
      obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hh
      rw [Bool.and_eq_true] at hcond
      obtain ⟨T, hTA, hTs⟩ := hv iv hiv _ (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
      have hTp : T ⊆ n.properDivisors := by
        intro x hx
        obtain ⟨h1, h2⟩ := hA0 x (hTA hx)
        rw [Nat.mem_properDivisors, hnR, mul_assoc]
        refine ⟨dvd_mul_of_dvd_left h1 _, ?_⟩
        have : M ≤ M * (Z * R) := Nat.le_mul_of_pos_right M hZRpos
        omega
      exact hW.2 (pseudoperfect_of_complement_u2 hnpos hAb hTp hTs)
    exact fin_cases_delta hAb hbigΔ hodd h8σ h42 hmem


/-- No weird `n = 3³·7^a·19^b·23^c·31^d·q₁^e₁q₂^e₂q₃^e₃q₄^e₄ < 10²¹` (`a ≥ 2`, `b, c, d ≥ 1`,
primes `103 ≤ q₁ < q₂ < q₃ < q₄`) with all proper divisors deficient has `σ(n) = 2n + 6`
or `σ(n) = 2n + 18` (the cases with `3 ∣ σ(n) - 2n`). -/
def H1 : Prop :=
  ∀ a b c d q1 e1 q2 e2 q3 e3 q4 e4 : ℕ, 2 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
    q1.Prime → q2.Prime → q3.Prime → q4.Prime → 103 ≤ q1 → q1 < q2 → q2 < q3 → q3 < q4 →
    0 < e1 → 0 < e2 → 0 < e3 → 0 < e4 →
    ∀ n : ℕ, n = 3 ^ 3 * 7 ^ a * 19 ^ b * (23 ^ c * 31 ^ d) *
      (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) →
    n < 10 ^ 21 → n.Weird → (∀ m ∈ n.properDivisors, m.Deficient) →
    ∑ i ∈ n.divisors, i ≠ 2 * n + 6 ∧ ∑ i ∈ n.divisors, i ≠ 2 * n + 18

/-- The same box has no such `n` with `σ(n) = 2n + 2` or `σ(n) = 2n + 14`
(the cases with `3 ∤ σ(n) - 2n`). -/
def H2 : Prop :=
  ∀ a b c d q1 e1 q2 e2 q3 e3 q4 e4 : ℕ, 2 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
    q1.Prime → q2.Prime → q3.Prime → q4.Prime → 103 ≤ q1 → q1 < q2 → q2 < q3 → q3 < q4 →
    0 < e1 → 0 < e2 → 0 < e3 → 0 < e4 →
    ∀ n : ℕ, n = 3 ^ 3 * 7 ^ a * 19 ^ b * (23 ^ c * 31 ^ d) *
      (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) →
    n < 10 ^ 21 → n.Weird → (∀ m ∈ n.properDivisors, m.Deficient) →
    ∑ i ∈ n.divisors, i ≠ 2 * n + 2 ∧ ∑ i ∈ n.divisors, i ≠ 2 * n + 14

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0, e0⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1, a⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2, b⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3, c⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4, d⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs5 with rfl
  rcases hs0 with ⟨_, rfl, _, he0⟩
  obtain rfl : e0 = 3 := (he0 rfl).symm
  rcases hs1 with ⟨_, rfl, ha, _⟩
  rcases hs2 with ⟨_, rfl, hb, _⟩
  rcases hs3 with ⟨_, rfl, hc, _⟩
  rcases hs4 with ⟨_, rfl, hd, _⟩
  simp only at ha hb hc hd
  rcases ys with _ | ⟨⟨q1, e1⟩, _ | ⟨⟨q2, e2⟩, _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q4, e4⟩, _ | ⟨y5, t⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr_cons, List.foldr_nil] at hys
  obtain ⟨h1lo, -, hq1, -, he1, h12, -, hq2, -, he2, h23, -, hq3, -, he3, h34, -, hq4, -, he4, -⟩ :=
    hys
  have hn : n = 3 ^ 3 * 7 ^ a * 19 ^ b * (23 ^ c * 31 ^ d) *
      (q1 ^ e1 * (q2 ^ e2 * (q3 ^ e3 * q4 ^ e4))) := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    ring
  have hbox := box_delta a b c d q1 e1 q2 e2 q3 e3 q4 e4 ha hb hc hd hq1 hq2 hq3 hq4 h1lo
    (by omega) (by omega) (by omega) he1 he2 he3 he4 n hn hlt hW hD
  have k1 := h1 a b c d q1 e1 q2 e2 q3 e3 q4 e4 ha hb hc hd hq1 hq2 hq3 hq4 h1lo
    (by omega) (by omega) (by omega) he1 he2 he3 he4 n hn hlt hW hD
  have k2 := h2 a b c d q1 e1 q2 e2 q3 e3 q4 e4 ha hb hc hd hq1 hq2 hq3 hq4 h1lo
    (by omega) (by omega) (by omega) he1 he2 he3 he4 n hn hlt hW hD
  omega


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
