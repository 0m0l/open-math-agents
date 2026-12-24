import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib


-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @survexman

/-!
Box `n = 3·5·13·19·23·31·q₁^a₁⋯q₆^a₆ < 10²¹`, primes `99 ≤ q₁ < ⋯ < q₆` (step H1; its two box hypotheses are not needed).

Proved here (`box_delta`): such an `n` that is weird with all proper divisors deficient has
`σ(n) = 2n + 30`. A kernel certificate lists the 63 proper divisors of `D = 2641665`; their subset
sums cover `[31, s(D) - 31]`. Size gives `q ≤ 10²¹ / (D·99⁵) < 39900` for every new prime, so the
cover lifts over all six prime powers at once (`lift_list`, step condition `93 + 31q ≤ s(D) + 1`).
`R = ∏ qᵢ^aᵢ` is a deficient proper divisor, hence `Δ = σ(n) - 2n ≤ s(D)σ(R) - D`, so `Δ ≥ 31`
gives a pseudoperfect witness. Below 31: `30 ∣ σ(D) = 5160960` and `15 ∣ n`, so `30 ∣ Δ > 0`,
leaving only `Δ = 30` (a genuine subset-sum hole of `D`'s divisors).

Left: the Diophantine equation `σ(n) = 2n + 30`, i.e. `172032·σ(R) = 176111·R + 1`, split into
squarefree `R` (H1: `172032·∏(qᵢ+1) = 176111·∏qᵢ + 1`) and `R` with a square factor (H2).

The sigmaPE lemmas, the interval-list subset-sum certifier, the prime-power lifting lemma and the
complement lemma are reused from bdolan02's box proofs (PRs 235310, 235023) as copied in merged
sibling closes-leaf proofs (PR #298130, #301210); same scheme as sibling step H3 (PR #301432).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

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

private lemma pp_ge : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 99 ≤ x.1 ∧ 0 < x.2) → 99 ^ l.length ≤ pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 := h (p, e) (List.mem_cons_self ..)
    have h2 : 99 ≤ p ^ e := le_trans h1.1 (Nat.le_self_pow (by simp at h1; omega) p)
    exact Nat.mul_le_mul h2 (pp_ge t (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private lemma pp_ge_mem : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 99 ≤ x.1 ∧ 0 < x.2) →
    ∀ y ∈ l, y.1 * 99 ^ (l.length - 1) ≤ pp l
  | [], _, y, hy => by simp at hy
  | (p, e) :: t, h, y, hy => by
    rw [pp_cons, List.length_cons, Nat.add_sub_cancel]
    have h1 := h (p, e) (List.mem_cons_self ..)
    have hpe : p ≤ p ^ e := Nat.le_self_pow (by simp at h1; omega) p
    have h99 : 99 ≤ p ^ e := le_trans h1.1 hpe
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Nat.mul_le_mul hpe (pp_ge t (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    · have ih := pp_ge_mem t (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy'
      have hlen : 0 < t.length := List.length_pos_of_mem hy'
      have h3 : y.1 * 99 ^ t.length = 99 * (y.1 * 99 ^ (t.length - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, t.length = k + 1 := ⟨t.length - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]; ring
      rw [h3]; exact Nat.mul_le_mul h99 ih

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

/-- Every weird `n = D·R` of the box with all proper divisors deficient has `σ(n) = 2n + 30`. -/
private theorem box_delta (ys : List (ℕ × ℕ)) (hlen : ys.length = 6)
    (hys : ∀ y ∈ ys, y.1.Prime ∧ 99 ≤ y.1 ∧ 0 < y.2)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1))
    (n : ℕ) (hn : n = 2641665 * pp ys)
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
  -- size: every new prime is below 39900
  have hRge : 99 ^ 6 ≤ pp ys := by
    have := pp_ge ys (fun x hx => ⟨(hys x hx).2.1, (hys x hx).2.2⟩)
    rwa [hlen] at this
  have hbound : ∀ y ∈ ys, y.1 ≤ 39900 := by
    intro y hy
    have h1 := pp_ge_mem ys (fun x hx => ⟨(hys x hx).2.1, (hys x hx).2.2⟩) y hy
    rw [hlen] at h1
    norm_num at h1
    rw [hn] at hlt
    omega
  -- primes of the box do not divide `D`
  have hDprimes : ∀ q : ℕ, q.Prime → 31 < q → ∀ x ∈ baseFs, x.1.Prime ∧ x.1 ≠ q := by
    intro q _ hq x hx
    simp only [baseFs, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by norm_num, by omega⟩
  have hz : ∀ z ∈ ys, z.1.Prime ∧ ¬ z.1 ∣ 2641665 := by
    intro z hz
    obtain ⟨hzp, hz99, _⟩ := hys z hz
    refine ⟨hzp, ?_⟩
    rw [← pp_base]
    exact not_dvd_pp hzp _ (hDprimes z.1 hzp (by omega))
  have hst : ∀ z ∈ ys, 2 * 31 + z.1 * 31 ≤ (∑ d ∈ A0, d) + 1 := by
    intro z hz
    have := hbound z hz
    rw [hA0sum]
    omega
  obtain ⟨B, hBel, hBsum, hBcov⟩ := lift_list (by norm_num : 0 < 31) ys A0 2641665 hA0 hz hpw hst hcov0
  -- σ(n) = σ(D)·σ(R)
  have hysP : ∀ x ∈ ys, x.1.Prime := fun x hx => (hys x hx).1
  have hFP : ∀ x ∈ baseFs ++ ys, x.1.Prime := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hDprimes 37 (by norm_num) (by norm_num) x hx).1
    · exact hysP x hx
  have hFPw : (baseFs ++ ys).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_append]
    refine ⟨?_, hpw, ?_⟩
    · simp only [baseFs, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil]
      norm_num
    · intro x hx y hy
      have hy' := (hys y hy).2.1
      simp only [baseFs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  set R := pp ys with hRdef
  have hσR : ∑ i ∈ R.divisors, i = ps ys := sum_divisors_eq_prod_sigmaPE_u2 _ hysP hpw
  have hσn : ∑ i ∈ n.divisors, i = 5160960 * ps ys := by
    have h := sum_divisors_eq_prod_sigmaPE_u2 _ hFP hFPw
    have e1 : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (baseFs ++ ys)).prod = n := by
      rw [pp_eq_map, pp_append, pp_base, hn]
    have e2 : (List.map (fun x : ℕ × ℕ => sigmaPE_u2 x.1 x.2) (baseFs ++ ys)).prod =
        5160960 * ps ys := by
      show ps (baseFs ++ ys) = _
      rw [ps_append, ps_base]
    have h' : ∑ i ∈ (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (baseFs ++ ys)).prod.divisors, i =
        (List.map (fun x : ℕ × ℕ => sigmaPE_u2 x.1 x.2) (baseFs ++ ys)).prod := h
    rw [e1, e2] at h'
    exact h'
  have hRpos : 0 < R := by
    have : 0 < 99 ^ 6 := by norm_num
    omega
  have hnpos : 0 < n := by rw [hn]; positivity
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
  have hσR' : ps ys + 1 ≤ 2 * R := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := R)
    unfold Nat.Deficient at hRdef'
    rw [hσR] at h1
    omega
  have hlsum : l.sum = 2519295 := by omega
  have hBsum' : ∑ d ∈ B, d = 2519295 * ps ys := by rw [hBsum, hA0sum, hlsum]
  have hBel' : ∀ x ∈ B, x ∈ n.properDivisors := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBel x hx
    rw [← hn] at h1 h2
    exact Nat.mem_properDivisors.mpr ⟨h1, h2⟩
  by_cases hbigΔ : 31 ≤ (∑ i ∈ n.divisors, i) - 2 * n
  · have hle : (∑ i ∈ n.divisors, i) - 2 * n ≤ (∑ d ∈ A0, d) * ps ys - 31 := by
      rw [hσn, hA0sum, hlsum, hn]
      omega
    obtain ⟨T, hTB, hTs⟩ := hBcov _ hbigΔ hle
    exact (hW.2 (pseudoperfect_of_complement_u2 hnpos hAb (fun x hx => hBel' x (hTB hx)) hTs)).elim
  · rw [hσn] at hbigΔ hAb ⊢
    rw [hn] at hbigΔ hAb ⊢
    omega


/-- Squarefree case: no `n = 3·5·13·19·23·31·q₁⋯q₆ < 10²¹` with primes `99 ≤ q₁ < ⋯ < q₆`
has `σ(n) = 2n + 30` (equivalently `172032·∏(qᵢ+1) = 176111·∏qᵢ + 1`). -/
def H1 : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = 6 → (∀ y ∈ ys, y.1.Prime ∧ 99 ≤ y.1 ∧ y.2 = 1) →
    ys.Pairwise (fun x y => x.1 < y.1) →
    2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
    ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d ≠
      2 * (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) + 30

/-- Square-factor case: no `n = 3·5·13·19·23·31·q₁^a₁⋯q₆^a₆ < 10²¹` with primes
`99 ≤ q₁ < ⋯ < q₆`, all `aᵢ ≥ 1` and some `aᵢ ≥ 2`, has `σ(n) = 2n + 30`. -/
def H2 : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = 6 → (∀ y ∈ ys, y.1.Prime ∧ 99 ≤ y.1 ∧ 0 < y.2) →
    (∃ y ∈ ys, 2 ≤ y.2) → ys.Pairwise (fun x y => x.1 < y.1) →
    2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
    ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d ≠
      2 * (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) + 30

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 _ _ xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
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
  have hfacts := foldr_facts ys 99 hys
  have hysp : ∀ y ∈ ys, y.1.Prime ∧ 99 ≤ y.1 ∧ 0 < y.2 := by
    intro y hy
    exact ⟨hpr y (List.mem_append_right _ hy), (hfacts y hy).1, (hfacts y hy).2.1⟩
  have hpwys : ys.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).2.1
  have hn : n = 2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]
    ring
  have hσ := box_delta ys hlen hysp hpwys n (by rw [hn, pp_eq_map]) hlt hW hD
  rw [hn] at hσ hlt
  by_cases hall : ∀ y ∈ ys, y.2 = 1
  · exact h1 ys hlen (fun y hy => ⟨(hysp y hy).1, (hysp y hy).2.1, hall y hy⟩) hpwys hlt hσ
  · simp only [not_forall] at hall
    obtain ⟨y, hy, hy1⟩ := hall
    have := (hysp y hy).2.2
    exact h2 ys hlen hysp ⟨y, hy, by omega⟩ hpwys hlt hσ


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
