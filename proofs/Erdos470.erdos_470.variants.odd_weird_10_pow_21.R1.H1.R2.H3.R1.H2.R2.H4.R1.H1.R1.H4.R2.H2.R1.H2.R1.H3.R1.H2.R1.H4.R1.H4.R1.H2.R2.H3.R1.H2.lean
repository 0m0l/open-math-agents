import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1

/-
Closure of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H1.R1.H4.R2.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H2.R2.H3.R1.H2`:
any `n = 26325 * 467^e4 * p5^e5 * p6^e6 * p7^e7 < 10^21` with `26325 = 3^4 * 5^2 * 13`,
`469 ≤ p5 < p6 < p7` odd primes, and `e4, e5, e6, e7 ≥ 1` cannot be weird.
Abundance caps `p5 ≤ 6775`, `n < 10^21` caps `p6 ≤ 416460` and `p7 ≤ 368234073`,
and symmetric prime-power interval lifting from `(26325).properDivisors` proves `n.Pseudoperfect`
whenever `Δ = σ(n) - 2n ≥ 4`, while `Δ = 2` is impossible by divisibility (`e4 = 1`) or AM-GM (`e4 ≥ 2`).
-/

namespace Erdos470Box26325x467

open Finset ArithmeticFunction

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

private lemma sigmaPE_mono (p : ℕ) {a b : ℕ} (h : a ≤ b) :
    sigmaPE p a ≤ sigmaPE p b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => simp only [sigmaPE]; exact le_trans ih (Nat.le_add_right _ _)

private lemma sigmaPE_ge_add_one {p e : ℕ} (he : 1 ≤ e) :
    p + 1 ≤ sigmaPE p e := by
  have h := sigmaPE_mono p he
  have h1 : sigmaPE p 1 = 1 + p := by simp [sigmaPE]
  omega

private lemma sigmaPE_one_mul_pow_le {p e : ℕ} (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * sigmaPE p e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  induction k with
  | zero => simp [sigmaPE]; ring_nf; exact le_rfl
  | succ k ih =>
    have ih' := ih (by omega)
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, sigmaPE_succ_eq]
    have hpow : p ^ ((k + 1) + 1) = p * p ^ (k + 1) := by rw [pow_succ']
    rw [hpow]
    calc (p + 1) * (p * p ^ (k + 1)) = p * ((p + 1) * p ^ (k + 1)) := by ring
      _ ≤ p * (p * sigmaPE p (k + 1)) := Nat.mul_le_mul_left p ih'
      _ ≤ p + p * (p * sigmaPE p (k + 1)) := Nat.le_add_left _ _
      _ = p * (1 + p * sigmaPE p (k + 1)) := by ring

private lemma sigmaPE_two_mul_pow_le {p e : ℕ} (he : 2 ≤ e) :
    (p ^ 2 + p + 1) * p ^ e ≤ p ^ 2 * sigmaPE p e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  induction k with
  | zero => simp [sigmaPE]; ring_nf; exact le_rfl
  | succ k ih =>
    have ih' := ih (by omega)
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, sigmaPE_succ_eq]
    have hpow : p ^ ((k + 2) + 1) = p * p ^ (k + 2) := by rw [pow_succ']
    rw [hpow]
    calc (p ^ 2 + p + 1) * (p * p ^ (k + 2))
        = p * ((p ^ 2 + p + 1) * p ^ (k + 2)) := by ring
      _ ≤ p * (p ^ 2 * sigmaPE p (k + 2)) := Nat.mul_le_mul_left p ih'
      _ ≤ p ^ 2 + p * (p ^ 2 * sigmaPE p (k + 2)) := Nat.le_add_left _ _
      _ = p ^ 2 * (1 + p * sigmaPE p (k + 2)) := by ring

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
      A ⊆ B ∧
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, Subset.rfl, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, _, hBk_el, hBk_sum, hBk_cov⟩ := ih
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
    refine ⟨A ∪ img, Finset.subset_union_left, ?_, ?_, ?_⟩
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

/-- Proper divisors of 26325 in decreasing order so `subsetSumIvs` merges from small elements up. -/
private def baseList : List ℕ :=
  [8775, 5265, 2925, 2025, 1755, 1053, 975, 675, 585, 405, 351, 325, 225, 195, 135,
   117, 81, 75, 65, 45, 39, 27, 25, 15, 13, 9, 5, 3, 1]

private def baseCheckBool : Bool :=
  let ivs := subsetSumIvs baseList
  nodupBool baseList &&
  decide (baseList.sum = 26189) &&
  baseList.all (fun d => decide (26325 % d = 0) && decide (d < 26325)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 3) && decide (6 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 8) && decide (10 ≤ iv.2)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 12) && decide (26177 ≤ iv.2))

private lemma baseCheck_ok : baseCheckBool = true := by decide +kernel

private lemma baseList_nodup : baseList.Nodup := by
  have h := baseCheck_ok
  simp only [baseCheckBool, Bool.and_eq_true] at h
  exact nodup_of_nodupBool h.1.1.1.1.1

private lemma baseList_sum_eq : ∑ d ∈ baseList.toFinset, d = 26189 := by
  have h := baseCheck_ok
  simp only [baseCheckBool, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [List.sum_toFinset _ baseList_nodup]
  exact h.1.1.1.1.2

private lemma baseList_dvd_lt : ∀ d ∈ baseList.toFinset, d ∣ 26325 ∧ d < 26325 := by
  have h := baseCheck_ok
  simp only [baseCheckBool, Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.1.1.1.2
  intro d hd
  rw [List.mem_toFinset] at hd
  have h1 := hall d hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma no_large_prime_dvd_26325 :
    ∀ p : ℕ, p.Prime → 13 < p → ¬ p ∣ 26325 := by
  intro p hp h13 hd
  have h26325 : 26325 = 3 ^ 4 * (5 ^ 2 * 13) := by norm_num
  rw [h26325] at hd
  rcases hp.dvd_mul.mp hd with h3 | h513
  · have : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h3) |>.resolve_left hp.ne_one
    omega
  · rcases hp.dvd_mul.mp h513 with h5 | h13d
    · have : p = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h5) |>.resolve_left hp.ne_one
      omega
    · have : p = 13 := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13d |>.resolve_left hp.ne_one
      omega

private lemma baseList_cov_small :
    ∀ t : ℕ, (3 ≤ t ∧ t ≤ 6) ∨ (8 ≤ t ∧ t ≤ 10) ∨ (12 ≤ t ∧ t ≤ 26177) →
      ∃ T ⊆ baseList.toFinset, ∑ d ∈ T, d = t := by
  have h := baseCheck_ok
  simp only [baseCheckBool, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  have hval := validIvs_subsetSumIvs baseList baseList_nodup
  intro t ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨iv, hiv, hlo, hhi⟩ := h.1.1.2
    exact hval iv hiv t (le_trans hlo h1) (le_trans h2 hhi)
  · obtain ⟨iv, hiv, hlo, hhi⟩ := h.1.2
    exact hval iv hiv t (le_trans hlo h1) (le_trans h2 hhi)
  · obtain ⟨iv, hiv, hlo, hhi⟩ := h.2
    exact hval iv hiv t (le_trans hlo h1) (le_trans h2 hhi)

private lemma base_abstract :
    ∃ A0 : Finset ℕ,
      (∀ d ∈ A0, d ∣ 26325 ∧ d < 26325) ∧
      ∑ d ∈ A0, d = 26189 ∧
      (∀ q : ℕ, q.Prime → 13 < q → ∀ d ∈ A0, ¬ q ∣ d) ∧
      (∀ t : ℕ, (3 ≤ t ∧ t ≤ 6) ∨ (8 ≤ t ∧ t ≤ 10) ∨ (12 ≤ t ∧ t ≤ 26177) →
        ∃ T ⊆ A0, ∑ d ∈ T, d = t) := by
  refine ⟨baseList.toFinset, baseList_dvd_lt, baseList_sum_eq, ?_, baseList_cov_small⟩
  intro q hq hq13 d hd hqd
  exact no_large_prime_dvd_26325 q hq hq13 (dvd_trans hqd (baseList_dvd_lt d hd).1)

private lemma am_gm_three_nat (x y z : ℕ) :
    27 * x * y * z ≤ (x + y + z) ^ 3 := by
  have hsq : ∀ a b c : ℕ, a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    zify
    nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]
  set s := x + y + z
  set q := x * y + y * z + z * x
  have hs2 : 3 * q ≤ s ^ 2 := by
    have h1 := hsq x y z
    dsimp only [s, q]
    nlinarith
  have hq2 : 3 * (x * y * z * s) ≤ q ^ 2 := by
    have h1 := hsq (x * y) (y * z) (z * x)
    dsimp only [s, q]
    nlinarith
  have hs4 : 27 * (x * y * z * s) ≤ s ^ 4 := by
    calc 27 * (x * y * z * s) = 9 * (3 * (x * y * z * s)) := by ring
      _ ≤ 9 * q ^ 2 := Nat.mul_le_mul_left 9 hq2
      _ = (3 * q) ^ 2 := by ring
      _ ≤ (s ^ 2) ^ 2 := Nat.pow_le_pow_left hs2 2
      _ = s ^ 4 := by ring
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · have hx0 : x = 0 := by omega
    simp [hx0]
  · have hmul : (27 * x * y * z) * s ≤ s ^ 3 * s := by
      calc (27 * x * y * z) * s = 27 * (x * y * z * s) := by ring
        _ ≤ s ^ 4 := hs4
        _ = s ^ 3 * s := by ring
    exact Nat.le_of_mul_le_mul_right hmul hspos

private lemma unpack_xs {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 4, true), (5, 2, true), (13, 1, true), (467, 1, false)] xs) :
    ∃ e4, 1 ≤ e4 ∧ xs = [(3, 4), (5, 2), (13, 1), (467, e4)] := by
  cases h with
  | cons h1 t1 => cases t1 with
    | cons h2 t2 => cases t2 with
      | cons h3 t3 => cases t3 with
        | cons h4 t4 => cases t4 with
          | nil =>
            dsimp only at h1 h2 h3 h4
            rcases h1 with ⟨_, hp1, _, he1⟩
            rcases h2 with ⟨_, hp2, _, he2⟩
            rcases h3 with ⟨_, hp3, _, he3⟩
            rcases h4 with ⟨_, hp4, he4, _⟩
            refine ⟨_, he4, ?_⟩
            have he1' : 4 = _ := he1 rfl
            have he2' : 2 = _ := he2 rfl
            have he3' : 1 = _ := he3 rfl
            refine congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_) rfl)))
            · exact Prod.ext hp1.symm he1'.symm
            · exact Prod.ext hp2.symm he2'.symm
            · exact Prod.ext hp3.symm he3'.symm
            · exact Prod.ext hp4.symm rfl

private lemma unpack_ys {ys : List (ℕ × ℕ)}
    (hfold : ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) 469)
    (hlen : ys.length = 3) :
    ∃ p5 e5 p6 e6 p7 e7,
      ys = [(p5, e5), (p6, e6), (p7, e7)] ∧
      469 ≤ p5 ∧ p5.Prime ∧ 1 ≤ e5 ∧
      p5 + 2 ≤ p6 ∧ p6.Prime ∧ 1 ≤ e6 ∧
      p6 + 2 ≤ p7 ∧ p7.Prime ∧ 1 ≤ e7 := by
  match ys with
  | [(p5, e5), (p6, e6), (p7, e7)] =>
    dsimp only [List.foldr] at hfold
    rcases hfold with ⟨hp5_lo, _, hp5, _, he5, hp6_lo, _, hp6, _, he6, hp7_lo, _, hp7, _, he7, _⟩
    exact ⟨p5, e5, p6, e6, p7, e7, rfl, hp5_lo, hp5, he5, hp6_lo, hp6, he6, hp7_lo, hp7, he7⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_nil, List.length_cons] at hlen
    omega

private lemma poly_p5_cap (k : ℕ) :
    52514 * 467 * (k + 6776) ^ 3 ≤ 2 * 26325 * 466 * (k + 6775) ^ 3 := by
  have h : 52514 * 467 * (k + 6776) ^ 3 +
      (10862 * k ^ 3 + 147198036 * k ^ 2 + 498742049436 * k + 324798013612) =
      2 * 26325 * 466 * (k + 6775) ^ 3 := by ring
  rw [← h]
  exact Nat.le_add_right _ _

theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨_, _⟩ n hn_lt hn_weird _
  obtain ⟨e4, he4, rfl⟩ := unpack_xs hxs
  obtain ⟨p5, e5, p6, e6, p7, e7, rfl, hp5_lo, hp5, he5, hp6_lo, hp6, he6, hp7_lo, hp7, he7⟩ :=
    unpack_ys hys_fold hys_len
  have hp467 : Nat.Prime 467 := by norm_num
  have hp6_lo' : 471 ≤ p6 := by omega
  have hp7_lo' : 473 ≤ p7 := by omega
  set Q : ℕ := 467 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7
  have hQ_pos : 0 < Q := by positivity
  have hn_eq : n = 26325 * Q := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    dsimp only [Q]
    norm_num
    ring
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  obtain ⟨hAb_n, hNP_n⟩ := hn_weird
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne',
        Finset.sum_insert Nat.self_notMem_properDivisors]
      omega
    have hlt : n < ∑ d ∈ n.properDivisors, d := hAb_n
    omega
  let l : List (ℕ × ℕ) :=
    [(3, 4), (5, 2), (13, 1), (467, e4), (p5, e5), (p6, e6), (p7, e7)]
  have hl_prod : (l.map fun (p, e) => p ^ e).prod = n := by
    rw [hn_eq]
    simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    dsimp only [Q]
    norm_num
    ring
  have hl_primes : ∀ x ∈ l, x.1.Prime := by
    intro x hx
    simp only [l, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact hp467
    · exact hp5
    · exact hp6
    · exact hp7
  have hl_pw : l.Pairwise (fun x y => x.1 < y.1) := by
    simp only [l, List.pairwise_cons, List.mem_cons, List.mem_nil_iff,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil]
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩,
      ⟨by omega, by omega⟩,
      by omega, fun _ h => False.elim h, trivial⟩
  set SQ : ℕ := sigmaPE 467 e4 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7
  have hSQ_pos : 0 < SQ := by
    have := sigmaPE_pos 467 e4
    have := sigmaPE_pos p5 e5
    have := sigmaPE_pos p6 e6
    have := sigmaPE_pos p7 e7
    positivity
  have hsigma_n : ∑ d ∈ n.divisors, d = 52514 * SQ := by
    rw [← hl_prod, sum_divisors_eq_prod_sigmaPE l hl_primes hl_pw]
    simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hbase_sig : sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1 = 52514 := by decide
    calc sigmaPE 3 4 * (sigmaPE 5 2 * (sigmaPE 13 1 *
          (sigmaPE 467 e4 * (sigmaPE p5 e5 * (sigmaPE p6 e6 * sigmaPE p7 e7)))))
        = (sigmaPE 3 4 * sigmaPE 5 2 * sigmaPE 13 1) * SQ := by dsimp [SQ]; ring
      _ = 52514 * SQ := by rw [hbase_sig]
  have hp5_cap : p5 ≤ 6775 := by
    have h467_lt : sigmaPE 467 e4 * 466 < 467 ^ e4 * 467 := by
      rw [show (466 : ℕ) = 467 - 1 by rfl, mul_comm (467 ^ e4) 467]
      exact sigmaPE_mul_sub_lt (p := 467) (by decide) e4
    have hp5_lt : sigmaPE p5 e5 * (p5 - 1) < p5 ^ e5 * p5 := by
      rw [mul_comm (p5 ^ e5) p5]
      exact sigmaPE_mul_sub_lt (p := p5) hp5.one_le e5
    have hp6_lt : sigmaPE p6 e6 * (p5 - 1) < p6 ^ e6 * p5 :=
      sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e6
    have hp7_lt : sigmaPE p7 e7 * (p5 - 1) < p7 ^ e7 * p5 :=
      sigmaPE_mul_sub_lt_of_le (by omega) (by omega) e7
    have hprod_lt : SQ * (466 * (p5 - 1) ^ 3) < Q * (467 * p5 ^ 3) := by
      have h12 : (sigmaPE 467 e4 * 466) * (sigmaPE p5 e5 * (p5 - 1)) <
          (467 ^ e4 * 467) * (p5 ^ e5 * p5) :=
        Nat.mul_lt_mul'' h467_lt hp5_lt
      have h34 : (sigmaPE p6 e6 * (p5 - 1)) * (sigmaPE p7 e7 * (p5 - 1)) <
          (p6 ^ e6 * p5) * (p7 ^ e7 * p5) :=
        Nat.mul_lt_mul'' hp6_lt hp7_lt
      have h1234 := Nat.mul_lt_mul'' h12 h34
      calc SQ * (466 * (p5 - 1) ^ 3)
          = ((sigmaPE 467 e4 * 466) * (sigmaPE p5 e5 * (p5 - 1))) *
            ((sigmaPE p6 e6 * (p5 - 1)) * (sigmaPE p7 e7 * (p5 - 1))) := by
              dsimp [SQ]; ring
        _ < ((467 ^ e4 * 467) * (p5 ^ e5 * p5)) *
            ((p6 ^ e6 * p5) * (p7 ^ e7 * p5)) := h1234
        _ = Q * (467 * p5 ^ 3) := by dsimp [Q]; ring
    have hAb' : 2 * 26325 * Q < 52514 * SQ := by
      rw [hsigma_n, hn_eq] at hAb
      calc 2 * 26325 * Q = 2 * (26325 * Q) := by ring
        _ < 52514 * SQ := hAb
    have hp5_sub_pos : 0 < p5 - 1 := by omega
    have hmul : (2 * 26325 * Q) * (466 * (p5 - 1) ^ 3) <
        52514 * (Q * (467 * p5 ^ 3)) := by
      calc (2 * 26325 * Q) * (466 * (p5 - 1) ^ 3)
          < (52514 * SQ) * (466 * (p5 - 1) ^ 3) :=
            Nat.mul_lt_mul_of_pos_right hAb' (Nat.mul_pos (by decide) (pow_pos hp5_sub_pos 3))
        _ = 52514 * (SQ * (466 * (p5 - 1) ^ 3)) := by ring
        _ < 52514 * (Q * (467 * p5 ^ 3)) := Nat.mul_lt_mul_of_pos_left hprod_lt (by omega)
    have hcancel : (2 * 26325 * 466 * (p5 - 1) ^ 3) * Q < (52514 * 467 * p5 ^ 3) * Q := by
      calc (2 * 26325 * 466 * (p5 - 1) ^ 3) * Q
          = (2 * 26325 * Q) * (466 * (p5 - 1) ^ 3) := by ring
        _ < 52514 * (Q * (467 * p5 ^ 3)) := hmul
        _ = (52514 * 467 * p5 ^ 3) * Q := by ring
    have hineq := Nat.lt_of_mul_lt_mul_right hcancel
    by_contra hgt
    have hge : 6776 ≤ p5 := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
    have hsub : k + 6776 - 1 = k + 6775 := by omega
    rw [hsub] at hineq
    have hle := poly_p5_cap k
    omega
  have h467_le : 467 ≤ 467 ^ e4 := Nat.le_self_pow (by omega) 467
  have hp5_le : 469 ≤ p5 ^ e5 := le_trans hp5_lo (Nat.le_self_pow (by omega) p5)
  have hp6_le : p6 ≤ p6 ^ e6 := Nat.le_self_pow (by omega) p6
  have hp7_le : p7 ≤ p7 ^ e7 := Nat.le_self_pow (by omega) p7
  have hp6_cap : p6 ≤ 416460 := by
    have hmul : 26325 * 467 * 469 * (p6 * p6) ≤ n := by
      have h1 : 467 * 469 * (p6 * p7) ≤ Q := by
        calc 467 * 469 * (p6 * p7)
            = 467 * 469 * p6 * p7 := by ring
          _ ≤ 467 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by gcongr
          _ = Q := rfl
      have h2 : p6 * p6 ≤ p6 * p7 := Nat.mul_le_mul_left p6 (by omega)
      calc 26325 * 467 * 469 * (p6 * p6)
          = 26325 * (467 * 469 * (p6 * p6)) := by ring
        _ ≤ 26325 * (467 * 469 * (p6 * p7)) :=
            Nat.mul_le_mul_left 26325 (Nat.mul_le_mul_left (467 * 469) h2)
        _ ≤ 26325 * Q := Nat.mul_le_mul_left 26325 h1
        _ = n := hn_eq.symm
    by_contra hgt
    have hge : 416461 ≤ p6 := by omega
    have hsq : 416461 * 416461 ≤ p6 * p6 := Nat.mul_le_mul hge hge
    have h1 : 26325 * 467 * 469 * (416461 * 416461) ≤ n :=
      le_trans (Nat.mul_le_mul_left _ hsq) hmul
    have h2 : 10 ^ 21 < 26325 * 467 * 469 * (416461 * 416461) := by norm_num
    omega
  have hp7_cap : p7 ≤ 368234073 := by
    have hmul : 26325 * 467 * 469 * 471 * p7 ≤ n := by
      have hp6_pow : 471 ≤ p6 ^ e6 := le_trans hp6_lo' hp6_le
      have h1 : 467 * 469 * 471 * p7 ≤ Q := by
        dsimp only [Q]
        gcongr
      calc 26325 * 467 * 469 * 471 * p7
          = 26325 * (467 * 469 * 471 * p7) := by ring
        _ ≤ 26325 * Q := Nat.mul_le_mul_left 26325 h1
        _ = n := hn_eq.symm
    omega
  have hDelta_lt : (∑ d ∈ n.divisors, d) - 2 * n < 400 * Q := by
    have h467_lt : sigmaPE 467 e4 * 466 < 467 ^ e4 * 467 := by
      rw [show (466 : ℕ) = 467 - 1 by rfl, mul_comm (467 ^ e4) 467]
      exact sigmaPE_mul_sub_lt (p := 467) (by decide) e4
    have hp5_lt : sigmaPE p5 e5 * 468 < p5 ^ e5 * 469 :=
      sigmaPE_mul_sub_lt_of_le (b := 469) (by omega) hp5_lo e5
    have hp6_lt : sigmaPE p6 e6 * 470 < p6 ^ e6 * 471 :=
      sigmaPE_mul_sub_lt_of_le (b := 471) (by omega) hp6_lo' e6
    have hp7_lt : sigmaPE p7 e7 * 472 < p7 ^ e7 * 473 :=
      sigmaPE_mul_sub_lt_of_le (b := 473) (by omega) hp7_lo' e7
    have h12 : (sigmaPE 467 e4 * 466) * (sigmaPE p5 e5 * 468) <
        (467 ^ e4 * 467) * (p5 ^ e5 * 469) := Nat.mul_lt_mul'' h467_lt hp5_lt
    have h34 : (sigmaPE p6 e6 * 470) * (sigmaPE p7 e7 * 472) <
        (p6 ^ e6 * 471) * (p7 ^ e7 * 473) := Nat.mul_lt_mul'' hp6_lt hp7_lt
    have h1234 := Nat.mul_lt_mul'' h12 h34
    have hSQ_lt : SQ * (466 * 468 * 470 * 472) < Q * (467 * 469 * 471 * 473) := by
      calc SQ * (466 * 468 * 470 * 472)
          = ((sigmaPE 467 e4 * 466) * (sigmaPE p5 e5 * 468)) *
            ((sigmaPE p6 e6 * 470) * (sigmaPE p7 e7 * 472)) := by dsimp [SQ]; ring
        _ < ((467 ^ e4 * 467) * (p5 ^ e5 * 469)) *
            ((p6 ^ e6 * 471) * (p7 ^ e7 * 473)) := h1234
        _ = Q * (467 * 469 * 471 * 473) := by dsimp [Q]; ring
    have hnum : 52514 * (467 * 469 * 471 * 473) <
        53050 * (466 * 468 * 470 * 472) := by norm_num
    have hsig_lt : (∑ d ∈ n.divisors, d) * (466 * 468 * 470 * 472) <
        (53050 * Q) * (466 * 468 * 470 * 472) := by
      calc (∑ d ∈ n.divisors, d) * (466 * 468 * 470 * 472)
          = 52514 * (SQ * (466 * 468 * 470 * 472)) := by rw [hsigma_n]; ring
        _ < 52514 * (Q * (467 * 469 * 471 * 473)) :=
          Nat.mul_lt_mul_of_pos_left hSQ_lt (by omega)
        _ = Q * (52514 * (467 * 469 * 471 * 473)) := by ring
        _ < Q * (53050 * (466 * 468 * 470 * 472)) :=
          Nat.mul_lt_mul_of_pos_left hnum hQ_pos
        _ = (53050 * Q) * (466 * 468 * 470 * 472) := by ring
    have hsig_lt' : ∑ d ∈ n.divisors, d < 53050 * Q :=
      Nat.lt_of_mul_lt_mul_right hsig_lt
    have h2n : 2 * n = 52650 * Q := by rw [hn_eq]; ring
    omega
  obtain ⟨A0, hA0_dvd, hA0_sum, hA0_ndvd, hA0_cov⟩ := base_abstract
  have hcov0 : ∀ t, 12 ≤ t → t ≤ (∑ d ∈ A0, d) - 12 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    rw [hA0_sum] at ht2
    exact hA0_cov t (Or.inr (Or.inr ⟨ht1, by omega⟩))
  obtain ⟨B1, hA1, hB1_el, hB1_sum, hB1_cov⟩ :=
    cover_mul_prime_pow_sym (A := A0) (L := 12) (p := 467)
      (by decide) (by omega) (hA0_ndvd 467 hp467 (by omega))
      (by rw [hA0_sum]; decide) hcov0 e4
  rw [← hB1_sum] at hB1_cov
  have hB1_ge : 12256452 ≤ ∑ d ∈ B1, d := by
    have hsig467 : 468 ≤ sigmaPE 467 e4 := sigmaPE_ge_add_one he4
    have hconst : 12256452 = 26189 * 468 := by decide
    rw [hB1_sum, hA0_sum, hconst]
    exact Nat.mul_le_mul_left 26189 hsig467
  have hndvd1 : ∀ d ∈ B1, ¬ p5 ∣ d := by
    intro d hd hpd
    obtain ⟨x, hx, j, _, rfl⟩ := hB1_el d hd
    rcases hp5.dvd_mul.mp hpd with hpx | hp467_j
    · exact hA0_ndvd p5 hp5 (by omega) x hx hpx
    · have : p5 = 467 := (Nat.dvd_prime hp467).mp (hp5.dvd_of_dvd_pow hp467_j) |>.resolve_left hp5.ne_one
      omega
  obtain ⟨B2, hB12, hB2_el, hB2_sum, hB2_cov⟩ :=
    cover_mul_prime_pow_sym (A := B1) (L := 12) (p := p5)
      (by decide) hp5.two_le hndvd1 (by omega) hB1_cov e5
  rw [← hB2_sum] at hB2_cov
  have hB2_ge : 5760532440 ≤ ∑ d ∈ B2, d := by
    have hsig5 : 470 ≤ sigmaPE p5 e5 := le_trans (by omega) (sigmaPE_ge_add_one he5)
    have hconst : 5760532440 = 12256452 * 470 := by decide
    rw [hB2_sum, hconst]
    exact Nat.mul_le_mul hB1_ge hsig5
  have hndvd2 : ∀ d ∈ B2, ¬ p6 ∣ d := by
    intro d hd hpd
    obtain ⟨y, hy, j, _, rfl⟩ := hB2_el d hd
    rcases hp6.dvd_mul.mp hpd with hpy | hp5_j
    · obtain ⟨x, hx, k, _, rfl⟩ := hB1_el y hy
      rcases hp6.dvd_mul.mp hpy with hpx | hp467_k
      · exact hA0_ndvd p6 hp6 (by omega) x hx hpx
      · have : p6 = 467 := (Nat.dvd_prime hp467).mp (hp6.dvd_of_dvd_pow hp467_k) |>.resolve_left hp6.ne_one
        omega
    · have : p6 = p5 := (Nat.dvd_prime hp5).mp (hp6.dvd_of_dvd_pow hp5_j) |>.resolve_left hp6.ne_one
      omega
  obtain ⟨B3, hB23, hB3_el, hB3_sum, hB3_cov⟩ :=
    cover_mul_prime_pow_sym (A := B2) (L := 12) (p := p6)
      (by decide) hp6.two_le hndvd2 (by omega) hB2_cov e6
  rw [← hB3_sum] at hB3_cov
  have hB3_ge : 2718971311680 ≤ ∑ d ∈ B3, d := by
    have hsig6 : 472 ≤ sigmaPE p6 e6 := le_trans (by omega) (sigmaPE_ge_add_one he6)
    have hconst : 2718971311680 = 5760532440 * 472 := by decide
    rw [hB3_sum, hconst]
    exact Nat.mul_le_mul hB2_ge hsig6
  have hndvd3 : ∀ d ∈ B3, ¬ p7 ∣ d := by
    intro d hd hpd
    obtain ⟨z, hz, j, _, rfl⟩ := hB3_el d hd
    rcases hp7.dvd_mul.mp hpd with hpz | hp6_j
    · obtain ⟨y, hy, k, _, rfl⟩ := hB2_el z hz
      rcases hp7.dvd_mul.mp hpz with hpy | hp5_k
      · obtain ⟨x, hx, m, _, rfl⟩ := hB1_el y hy
        rcases hp7.dvd_mul.mp hpy with hpx | hp467_m
        · exact hA0_ndvd p7 hp7 (by omega) x hx hpx
        · have : p7 = 467 := (Nat.dvd_prime hp467).mp (hp7.dvd_of_dvd_pow hp467_m) |>.resolve_left hp7.ne_one
          omega
      · have : p7 = p5 := (Nat.dvd_prime hp5).mp (hp7.dvd_of_dvd_pow hp5_k) |>.resolve_left hp7.ne_one
        omega
    · have : p7 = p6 := (Nat.dvd_prime hp6).mp (hp7.dvd_of_dvd_pow hp6_j) |>.resolve_left hp7.ne_one
      omega
  obtain ⟨B4, hB34, hB4_el, hB4_sum, hB4_cov⟩ :=
    cover_mul_prime_pow_sym (A := B3) (L := 12) (p := p7)
      (by decide) hp7.two_le hndvd3 (by omega) hB3_cov e7
  have hB4_sum_eq : ∑ d ∈ B4, d = 26189 * SQ := by
    rw [hB4_sum, hB3_sum, hB2_sum, hB1_sum, hA0_sum]
    dsimp [SQ]; ring
  rw [← hB4_sum] at hB4_cov
  have hB4_sub : B4 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨z, hz, j7, hj7, rfl⟩ := hB4_el d hd
    obtain ⟨y, hy, j6, hj6, rfl⟩ := hB3_el z hz
    obtain ⟨w, hw, j5, hj5, rfl⟩ := hB2_el y hy
    obtain ⟨x, hx, j4, hj4, rfl⟩ := hB1_el w hw
    obtain ⟨hx_dvd, hx_lt⟩ := hA0_dvd x hx
    have hdvd_Q : 467 ^ j4 * p5 ^ j5 * p6 ^ j6 * p7 ^ j7 ∣ Q := by
      dsimp [Q]
      refine mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_) ?_
      · exact Nat.pow_dvd_pow 467 hj4
      · exact Nat.pow_dvd_pow p5 hj5
      · exact Nat.pow_dvd_pow p6 hj6
      · exact Nat.pow_dvd_pow p7 hj7
    have hle_Q : 467 ^ j4 * p5 ^ j5 * p6 ^ j6 * p7 ^ j7 ≤ Q :=
      Nat.le_of_dvd hQ_pos hdvd_Q
    have hdvd_n : x * 467 ^ j4 * p5 ^ j5 * p6 ^ j6 * p7 ^ j7 ∣ n := by
      rw [hn_eq]
      calc x * 467 ^ j4 * p5 ^ j5 * p6 ^ j6 * p7 ^ j7
          = x * (467 ^ j4 * p5 ^ j5 * p6 ^ j6 * p7 ^ j7) := by ring
        _ ∣ 26325 * Q := mul_dvd_mul hx_dvd hdvd_Q
    have hlt_n : x * 467 ^ j4 * p5 ^ j5 * p6 ^ j6 * p7 ^ j7 < n := by
      rw [hn_eq]
      calc x * 467 ^ j4 * p5 ^ j5 * p6 ^ j6 * p7 ^ j7
          = x * (467 ^ j4 * p5 ^ j5 * p6 ^ j6 * p7 ^ j7) := by ring
        _ ≤ x * Q := Nat.mul_le_mul_left x hle_Q
        _ < 26325 * Q := Nat.mul_lt_mul_of_pos_right hx_lt hQ_pos
    exact Nat.mem_properDivisors.mpr ⟨hdvd_n, hlt_n⟩
  have hA0_sub : A0 ⊆ n.properDivisors :=
    Subset.trans hA1 (Subset.trans hB12 (Subset.trans hB23 (Subset.trans hB34 hB4_sub)))
  set Delta : ℕ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_pos : 0 < Delta := by dsimp [Delta]; omega
  have hDelta_even : 2 ∣ Delta := by
    have hdiv1 : 2 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsigma_n]
      exact ⟨26257 * SQ, by ring⟩
    have hdiv2 : 2 ∣ 2 * n := ⟨n, rfl⟩
    exact Nat.dvd_sub hdiv1 hdiv2
  have hQ_le_SQ : Q ≤ SQ := by
    have h4 : 467 ^ e4 ≤ sigmaPE 467 e4 := sigmaPE_ge_pow 467 e4
    have h5 : p5 ^ e5 ≤ sigmaPE p5 e5 := sigmaPE_ge_pow p5 e5
    have h6 : p6 ^ e6 ≤ sigmaPE p6 e6 := sigmaPE_ge_pow p6 e6
    have h7 : p7 ^ e7 ≤ sigmaPE p7 e7 := sigmaPE_ge_pow p7 e7
    dsimp [Q, SQ]
    gcongr
  have hDelta_hi : Delta ≤ (∑ d ∈ B4, d) - 12 := by
    rw [hB4_sum_eq]
    have h1 : Delta < 400 * Q := hDelta_lt
    have h2 : 400 * Q + 12 ≤ 26189 * SQ := by
      have h12 : 12 ≤ 12 * Q := by
        calc 12 = 12 * 1 := by ring
          _ ≤ 12 * Q := Nat.mul_le_mul_left 12 hQ_pos
      calc 400 * Q + 12 ≤ 400 * Q + 12 * Q := Nat.add_le_add_left h12 (400 * Q)
        _ = 412 * Q := by ring
        _ ≤ 26189 * Q := Nat.mul_le_mul_right Q (by decide)
        _ ≤ 26189 * SQ := Nat.mul_le_mul_left 26189 hQ_le_SQ
    omega
  by_cases hD12 : 12 ≤ Delta
  · obtain ⟨T, hT, hsum⟩ := hB4_cov Delta hD12 hDelta_hi
    exact hNP_n (pseudoperfect_of_complement hn_pos hAb (Subset.trans hT hB4_sub) hsum)
  · by_cases hD2 : Delta = 2
    · by_cases he4_1 : e4 = 1
      · have h13_sig : 13 ∣ ∑ d ∈ n.divisors, d := by
          rw [hsigma_n]
          have h468 : sigmaPE 467 1 = 13 * 36 := by decide
          refine ⟨52514 * (36 * sigmaPE p5 e5 * sigmaPE p6 e6 * sigmaPE p7 e7), ?_⟩
          dsimp [SQ]; rw [he4_1, h468]; ring
        have h13_2n : 13 ∣ 2 * n := by
          rw [hn_eq]
          exact ⟨2 * 2025 * Q, by ring⟩
        have h13_D : 13 ∣ Delta := Nat.dvd_sub h13_sig h13_2n
        rw [hD2] at h13_D
        have := Nat.le_of_dvd (by decide) h13_D
        omega
      · have he4_2 : 2 ≤ e4 := by omega
        have hv_lt : p5 * p6 * p7 < 5585 ^ 3 := by
          have h467_sq : 467 ^ 2 ≤ 467 ^ e4 := Nat.pow_le_pow_right (by omega) he4_2
          have hp5_1 : p5 ≤ p5 ^ e5 := Nat.le_self_pow (by omega) p5
          have hmul : 26325 * 467 ^ 2 * (p5 * p6 * p7) ≤ n := by
            have h1 : 467 ^ 2 * (p5 * p6 * p7) ≤ Q := by
              dsimp [Q]
              calc 467 ^ 2 * (p5 * p6 * p7)
                  = 467 ^ 2 * p5 * p6 * p7 := by ring
                _ ≤ 467 ^ e4 * p5 ^ e5 * p6 ^ e6 * p7 ^ e7 := by gcongr
            calc 26325 * 467 ^ 2 * (p5 * p6 * p7)
                = 26325 * (467 ^ 2 * (p5 * p6 * p7)) := by ring
              _ ≤ 26325 * Q := Nat.mul_le_mul_left 26325 h1
              _ = n := hn_eq.symm
          have hconst : 10 ^ 21 < 26325 * 467 ^ 2 * 5585 ^ 3 := by norm_num
          have hprod_lt : 26325 * 467 ^ 2 * (p5 * p6 * p7) < 26325 * 467 ^ 2 * 5585 ^ 3 := by omega
          exact Nat.lt_of_mul_lt_mul_left hprod_lt
        have hamgm : 3 * (p5 * p6 * p7) < 5585 * (p5 * p6 + p5 * p7 + p6 * p7) := by
          have h3 := am_gm_three_nat (p5 * p6) (p5 * p7) (p6 * p7)
          set v := p5 * p6 * p7
          set s := p5 * p6 + p5 * p7 + p6 * p7
          have hv_pos : 0 < v := by positivity
          have h3' : 27 * v ^ 2 ≤ s ^ 3 := by
            calc 27 * v ^ 2 = 27 * (p5 * p6) * (p5 * p7) * (p6 * p7) := by dsimp [v]; ring
              _ ≤ s ^ 3 := h3
          by_contra hle
          push Not at hle
          have hcub : (5585 * s) ^ 3 ≤ (3 * v) ^ 3 := Nat.pow_le_pow_left hle 3
          have h27 : 5585 ^ 3 * (27 * v ^ 2) ≤ 27 * v ^ 3 := by
            calc 5585 ^ 3 * (27 * v ^ 2) ≤ 5585 ^ 3 * s ^ 3 := Nat.mul_le_mul_left _ h3'
              _ = (5585 * s) ^ 3 := by ring
              _ ≤ (3 * v) ^ 3 := hcub
              _ = 27 * v ^ 3 := by ring
          have hcontra : 5585 ^ 3 * (27 * v ^ 2) ≤ v * (27 * v ^ 2) := by
            calc 5585 ^ 3 * (27 * v ^ 2) ≤ 27 * v ^ 3 := h27
              _ = v * (27 * v ^ 2) := by ring
          have hge : 5585 ^ 3 ≤ v := Nat.le_of_mul_le_mul_right hcontra (Nat.mul_pos (by decide) (pow_pos hv_pos 2))
          omega
        have hfac_lb : 5588 * (p5 * p6 * p7) ≤ 5585 * ((p5 + 1) * (p6 + 1) * (p7 + 1)) := by
          have hexp : p5 * p6 * p7 + (p5 * p6 + p5 * p7 + p6 * p7) ≤
              (p5 + 1) * (p6 + 1) * (p7 + 1) := by
            have hdiff : (p5 + 1) * (p6 + 1) * (p7 + 1) =
                p5 * p6 * p7 + (p5 * p6 + p5 * p7 + p6 * p7) + (p5 + p6 + p7 + 1) := by ring
            omega
          calc 5588 * (p5 * p6 * p7)
              = 5585 * (p5 * p6 * p7) + 3 * (p5 * p6 * p7) := by ring
            _ ≤ 5585 * (p5 * p6 * p7) + 5585 * (p5 * p6 + p5 * p7 + p6 * p7) :=
                Nat.add_le_add_left (le_of_lt hamgm) _
            _ = 5585 * (p5 * p6 * p7 + (p5 * p6 + p5 * p7 + p6 * p7)) := by ring
            _ ≤ 5585 * ((p5 + 1) * (p6 + 1) * (p7 + 1)) := Nat.mul_le_mul_left 5585 hexp
        have hs467 : 218557 * 467 ^ e4 ≤ 467 ^ 2 * sigmaPE 467 e4 := by
          rw [show (218557 : ℕ) = 467 ^ 2 + 467 + 1 by norm_num]
          exact sigmaPE_two_mul_pow_le he4_2
        have hs5 : (p5 + 1) * p5 ^ e5 ≤ p5 * sigmaPE p5 e5 := sigmaPE_one_mul_pow_le he5
        have hs6 : (p6 + 1) * p6 ^ e6 ≤ p6 * sigmaPE p6 e6 := sigmaPE_one_mul_pow_le he6
        have hs7 : (p7 + 1) * p7 ^ e7 ≤ p7 * sigmaPE p7 e7 := sigmaPE_one_mul_pow_le he7
        have hprod_lb :
            52514 * 218557 * ((p5 + 1) * (p6 + 1) * (p7 + 1)) * Q ≤
              (∑ d ∈ n.divisors, d) * (467 ^ 2 * (p5 * p6 * p7)) := by
          have h12 : (218557 * 467 ^ e4) * ((p5 + 1) * p5 ^ e5) ≤
              (467 ^ 2 * sigmaPE 467 e4) * (p5 * sigmaPE p5 e5) :=
            Nat.mul_le_mul hs467 hs5
          have h34 : ((p6 + 1) * p6 ^ e6) * ((p7 + 1) * p7 ^ e7) ≤
              (p6 * sigmaPE p6 e6) * (p7 * sigmaPE p7 e7) :=
            Nat.mul_le_mul hs6 hs7
          have h1234 := Nat.mul_le_mul h12 h34
          calc 52514 * 218557 * ((p5 + 1) * (p6 + 1) * (p7 + 1)) * Q
              = 52514 * (((218557 * 467 ^ e4) * ((p5 + 1) * p5 ^ e5)) *
                (((p6 + 1) * p6 ^ e6) * ((p7 + 1) * p7 ^ e7))) := by
                  dsimp [Q]; ring
            _ ≤ 52514 * (((467 ^ 2 * sigmaPE 467 e4) * (p5 * sigmaPE p5 e5)) *
                ((p6 * sigmaPE p6 e6) * (p7 * sigmaPE p7 e7))) :=
                  Nat.mul_le_mul_left 52514 h1234
            _ = (∑ d ∈ n.divisors, d) * (467 ^ 2 * (p5 * p6 * p7)) := by
              rw [hsigma_n]; dsimp [SQ]; ring
        have hQ_min : 467 ^ 2 * 469 * 471 * 473 ≤ Q := by
          have h467_sq : 467 ^ 2 ≤ 467 ^ e4 := Nat.pow_le_pow_right (by omega) he4_2
          have h5 : 469 ≤ p5 ^ e5 := hp5_le
          have h6 : 471 ≤ p6 ^ e6 := le_trans hp6_lo' hp6_le
          have h7 : 473 ≤ p7 ^ e7 := le_trans hp7_lo' hp7_le
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h467_sq h5) h6) h7
        have hnum_gap : 2 * 26325 * 467 ^ 2 * 5585 + 1 ≤ 52514 * 218557 * 5588 := by
          norm_num
        have hbig : (2 * n + 12) * (467 ^ 2 * 5585 * (p5 * p6 * p7)) <
            (∑ d ∈ n.divisors, d) * (467 ^ 2 * 5585 * (p5 * p6 * p7)) := by
          have h1 : (52514 * 218557 * 5588) * Q * (p5 * p6 * p7) ≤
              (∑ d ∈ n.divisors, d) * (467 ^ 2 * 5585 * (p5 * p6 * p7)) := by
            calc (52514 * 218557 * 5588) * Q * (p5 * p6 * p7)
                = 52514 * 218557 * (5588 * (p5 * p6 * p7)) * Q := by ring
              _ ≤ 52514 * 218557 * (5585 * ((p5 + 1) * (p6 + 1) * (p7 + 1))) * Q := by
                  have := Nat.mul_le_mul_left (52514 * 218557) hfac_lb
                  exact Nat.mul_le_mul_right Q this
              _ = 5585 * (52514 * 218557 * ((p5 + 1) * (p6 + 1) * (p7 + 1)) * Q) := by ring
              _ ≤ 5585 * ((∑ d ∈ n.divisors, d) * (467 ^ 2 * (p5 * p6 * p7))) :=
                  Nat.mul_le_mul_left 5585 hprod_lb
              _ = (∑ d ∈ n.divisors, d) * (467 ^ 2 * 5585 * (p5 * p6 * p7)) := by ring
          have h2 : (2 * n + 12) * (467 ^ 2 * 5585) <
              (52514 * 218557 * 5588) * Q := by
            have h12_bound : 12 * (467 ^ 2 * 5585) < Q := by
              have hconst : 12 * (467 ^ 2 * 5585) < 467 ^ 2 * 469 * 471 * 473 := by
                norm_num
              exact lt_of_lt_of_le hconst hQ_min
            calc (2 * n + 12) * (467 ^ 2 * 5585)
                = (2 * 26325 * 467 ^ 2 * 5585) * Q + 12 * (467 ^ 2 * 5585) := by
                  rw [hn_eq]; ring
              _ < (2 * 26325 * 467 ^ 2 * 5585) * Q + Q := Nat.add_lt_add_left h12_bound _
              _ = (2 * 26325 * 467 ^ 2 * 5585 + 1) * Q := by ring
              _ ≤ (52514 * 218557 * 5588) * Q := Nat.mul_le_mul_right Q hnum_gap
          calc (2 * n + 12) * (467 ^ 2 * 5585 * (p5 * p6 * p7))
              = ((2 * n + 12) * (467 ^ 2 * 5585)) * (p5 * p6 * p7) := by ring
            _ < ((52514 * 218557 * 5588) * Q) * (p5 * p6 * p7) :=
                Nat.mul_lt_mul_of_pos_right h2 (by positivity)
            _ = (52514 * 218557 * 5588) * Q * (p5 * p6 * p7) := by ring
            _ ≤ (∑ d ∈ n.divisors, d) * (467 ^ 2 * 5585 * (p5 * p6 * p7)) := h1
        have hlt_sig : 2 * n + 12 < ∑ d ∈ n.divisors, d :=
          Nat.lt_of_mul_lt_mul_right hbig
        omega
    · have hsmall : (3 ≤ Delta ∧ Delta ≤ 6) ∨ (8 ≤ Delta ∧ Delta ≤ 10) ∨
          (12 ≤ Delta ∧ Delta ≤ 26177) := by
        rcases hDelta_even with ⟨k, hk⟩
        omega
      obtain ⟨T, hT, hsum⟩ := hA0_cov Delta hsmall
      exact hNP_n (pseudoperfect_of_complement hn_pos hAb (Subset.trans hT hA0_sub) hsum)

end Erdos470Box26325x467

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H3_R1.H2 :=
  Erdos470Box26325x467.main_proof
