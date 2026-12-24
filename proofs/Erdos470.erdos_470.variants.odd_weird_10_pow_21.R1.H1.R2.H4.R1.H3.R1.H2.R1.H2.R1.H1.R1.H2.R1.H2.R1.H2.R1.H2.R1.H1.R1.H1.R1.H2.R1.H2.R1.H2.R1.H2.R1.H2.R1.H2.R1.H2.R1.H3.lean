import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and its child proofs.


-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @survexman

/-!
Box `n = 3·5·13·19·23·31·q₁^a₁⋯q₆^a₆ < 10²¹`, primes `121 ≤ q₁ < ⋯ < q₆` (step H3).

Proved here (`box_delta`): such an `n` that is weird with all proper divisors deficient has
`σ(n) = 2n + 30`. A kernel certificate lists the 63 proper divisors of `D = 2641665`; their subset
sums cover `[31, s(D) - 31]`. Size gives `q ≤ 10²¹ / (D·121⁵) < 14600` for every new prime, so the
cover lifts over all six prime powers at once (`lift_list`, step condition `93 + 31q ≤ s(D) + 1`).
`R = ∏ qᵢ^aᵢ` is a deficient proper divisor, hence `Δ = σ(n) - 2n ≤ s(D)σ(R) - D`, so `Δ ≥ 31`
gives a pseudoperfect witness. Below 31: `30 ∣ σ(D) = 5160960` and `15 ∣ n`, so `30 ∣ Δ > 0`,
leaving only `Δ = 30` (a genuine subset-sum hole of `D`'s divisors).

Left: the Diophantine equation `σ(n) = 2n + 30`, i.e. `172032·σ(R) = 176111·R + 1`, split into
squarefree `R` (H1: `172032·∏(qᵢ+1) = 176111·∏qᵢ + 1`) and `R` with a square factor (H2).

The sigmaPE lemmas, the interval-list subset-sum certifier, the prime-power lifting lemma and the
complement lemma are reused from bdolan02's box proofs (PRs 235310, 235023) as copied in merged
sibling closes-leaf proofs (PR #298130, #301210).
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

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

private lemma pp_ge : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 121 ≤ x.1 ∧ 0 < x.2) → 121 ^ l.length ≤ pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 := h (p, e) (List.mem_cons_self ..)
    have h2 : 121 ≤ p ^ e := le_trans h1.1 (Nat.le_self_pow (by simp at h1; omega) p)
    exact Nat.mul_le_mul h2 (pp_ge t (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private lemma pp_ge_mem : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, 121 ≤ x.1 ∧ 0 < x.2) →
    ∀ y ∈ l, y.1 * 121 ^ (l.length - 1) ≤ pp l
  | [], _, y, hy => by simp at hy
  | (p, e) :: t, h, y, hy => by
    rw [pp_cons, List.length_cons, Nat.add_sub_cancel]
    have h1 := h (p, e) (List.mem_cons_self ..)
    have hpe : p ≤ p ^ e := Nat.le_self_pow (by simp at h1; omega) p
    have h121 : 121 ≤ p ^ e := le_trans h1.1 hpe
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Nat.mul_le_mul hpe (pp_ge t (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    · have ih := pp_ge_mem t (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy'
      have hlen : 0 < t.length := List.length_pos_of_mem hy'
      have h3 : y.1 * 121 ^ t.length = 121 * (y.1 * 121 ^ (t.length - 1)) := by
        obtain ⟨k, hk⟩ : ∃ k, t.length = k + 1 := ⟨t.length - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]; ring
      rw [h3]; exact Nat.mul_le_mul h121 ih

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
    (hys : ∀ y ∈ ys, y.1.Prime ∧ 121 ≤ y.1 ∧ 0 < y.2)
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
  -- size: every new prime is below 14600
  have hRge : 121 ^ 6 ≤ pp ys := by
    have := pp_ge ys (fun x hx => ⟨(hys x hx).2.1, (hys x hx).2.2⟩)
    rwa [hlen] at this
  have hbound : ∀ y ∈ ys, y.1 ≤ 14600 := by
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
    obtain ⟨hzp, hz121, _⟩ := hys z hz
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
    have : 0 < 121 ^ 6 := by norm_num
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


/-- Squarefree case: no `n = 3·5·13·19·23·31·q₁⋯q₆ < 10²¹` with primes `121 ≤ q₁ < ⋯ < q₆`
has `σ(n) = 2n + 30` (equivalently `172032·∏(qᵢ+1) = 176111·∏qᵢ + 1`). -/
def H1 : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = 6 → (∀ y ∈ ys, y.1.Prime ∧ 121 ≤ y.1 ∧ y.2 = 1) →
    ys.Pairwise (fun x y => x.1 < y.1) →
    2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
    ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d ≠
      2 * (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) + 30

/-- Square-factor case: no `n = 3·5·13·19·23·31·q₁^a₁⋯q₆^a₆ < 10²¹` with primes
`121 ≤ q₁ < ⋯ < q₆`, all `aᵢ ≥ 1` and some `aᵢ ≥ 2`, has `σ(n) = 2n + 30`. -/
def H2 : Prop :=
  ∀ ys : List (ℕ × ℕ), ys.length = 6 → (∀ y ∈ ys, y.1.Prime ∧ 121 ≤ y.1 ∧ 0 < y.2) →
    (∃ y ∈ ys, 2 ≤ y.2) → ys.Pairwise (fun x y => x.1 < y.1) →
    2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
    ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d ≠
      2 * (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) + 30

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 xs ys ⟨hxs0, hys, hlen⟩ ⟨hpr, hpw⟩ n hlt hW hD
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
  have hfacts := foldr_facts ys 121 hys
  have hysp : ∀ y ∈ ys, y.1.Prime ∧ 121 ≤ y.1 ∧ 0 < y.2 := by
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


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1


namespace Child0

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @survexman

/-!
Squarefree case: `172032·∏(qᵢ+1) = 176111·∏qᵢ + 1` has no solution in primes
`99 ≤ q₁ < ⋯ < q₆` with `2641665·∏qᵢ < 10²¹`.

Branch and bound on the sorted primes, state `A = ∏(q+1)`, `Q = ∏q` of the chosen prefix:
(c) with a prime left, `172032·A ≤ 176111·Q`; (b) if the `m` remaining primes are `≥ t`,
`172032·A·(t+1)^m > 176111·Q·t^m`; (a) `2641665·Q·t^m < 10²¹`.  For the last two primes
`(d·q₅ - a)(d·q₆ - a) = d(a-1) + a²` with `a = 172032·A`, `d = 176111·Q - a`, so only a divisor
test per odd `q₅` remains.  The kernel walk is proved sound (`walk_ok`); the top two levels are
split into small `decide +kernel` segments (`cert_step`, `cert_seg`) to bound kernel memory.
-/

namespace E470H1

/-! ### Kernel walker -/

def MASK : ℕ := 28182220701789888395583957103943461995072211371276093773394817721037389106417790289438866172148017890126699187951566217096374886743849126609848603256611393349762448412894354026274823266364850803975048664927981519480733916067958742502208862794925131816984549797804572040263242686508704517650617466264343281664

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

lemma odd_of_prime99 {x : ℕ} (hx : x.Prime) (h : 99 ≤ x) : Odd x :=
  hx.odd_of_ne_two (by omega)

/-- Two primes left. -/
lemma two_ok {A Q lo x y : ℕ} (hx : x.Prime) (hlo : lo ≤ x) (h99 : 99 ≤ lo) (hxy : x < y)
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
    (fun q => Nat.blt q 99 || Nat.beq ((MASK >>> q) % 2) 1 || smallF q) = true := by
  decide +kernel

lemma smallF_dvd {q : ℕ} (h : smallF q = true) : ∃ p, 2 ≤ p ∧ p ≤ 31 ∧ p ∣ q := by
  simp only [smallF, Bool.or_eq_true] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h <;>
    exact ⟨_, by norm_num, by norm_num, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)⟩

lemma skip_false {q : ℕ} (hq : q.Prime) (h99 : 99 ≤ q) : skip q = false := by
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
    rs.Pairwise (· < ·) → 99 ≤ lo → 2641665*Q*rs.prod < 10^21 →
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

lemma cert_of_walk {m A Q lo : ℕ} (h99 : 99 ≤ lo) (hw : walk m A Q lo = true) :
    Cert m A Q lo := by
  intro rs hl hp hpw hlt
  subst hl
  exact walk_ok rs A Q lo hp hpw h99 hlt hw

lemma cert_step {m A Q lo E : ℕ} (h99 : 99 ≤ lo) (hE0 : 0 < E) (hE : stopQ (m+1) A Q E = true)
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

lemma cert_seg {m A Q lo hi f : ℕ} (h99 : 99 ≤ lo) (hlo : lo % 2 = 1)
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

/-! ### Divisor sums -/

def sPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sPE p e + p ^ (e + 1)

lemma sPE_eq_sum (p e : ℕ) : sPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sPE]
  | succ e ih => rw [sPE, Finset.sum_range_succ, ih]

lemma sum_div_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

lemma coprime_list {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun x => x.1 ^ x.2).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

lemma sum_div_list : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) →
    l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
      (l.map fun (x : ℕ × ℕ) => sPE x.1 x.2).prod
  | [], _, _ => by simp
  | x :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : x.1.Prime := hprimes x (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl : ∀ y ∈ tl, y.1.Prime := fun y hy => hprimes y (List.mem_cons_of_mem _ hy)
    have hcop : Nat.Coprime (x.1 ^ x.2) (tl.map fun y => y.1 ^ y.2).prod :=
      (coprime_list hp fun y hy => ⟨htl y hy, hpw'.1 y hy⟩).pow_left x.2
    rw [sum_div_mul hcop, Nat.sum_divisors_prime_pow hp, ← sPE_eq_sum,
      sum_div_list tl htl hpw'.2]

/-! ### The step -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_0 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 25 103 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_1 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 6 149 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_2 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 7 157 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_3 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 8 167 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_4 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 8 179 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_5 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_6 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_7 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_8 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 13 229 251 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_101_9 : PLift (segRun (fun x => skip x || walk 4 (102*(x+1)) (101*x) (x+2)) 41 251 329 = true) := ⟨by decide +kernel⟩

theorem c5_101 : Cert 5 102 101 103 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 102 101 329 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_101_8.down)
    (cert_seg (by norm_num) (by norm_num) seg_101_9.down))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_0 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 19 105 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_1 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 11 139 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_2 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 7 157 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_3 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 8 167 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_4 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 8 179 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_5 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_6 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_7 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_8 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 13 229 251 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_103_9 : PLift (segRun (fun x => skip x || walk 4 (104*(x+1)) (103*x) (x+2)) 40 251 327 = true) := ⟨by decide +kernel⟩

theorem c5_103 : Cert 5 104 103 105 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 104 103 327 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_103_8.down)
    (cert_seg (by norm_num) (by norm_num) seg_103_9.down))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_0 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 17 109 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_1 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 8 139 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_2 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 8 151 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_3 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 7 163 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_4 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 6 173 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_5 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_6 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 5 193 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_7 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 14 199 223 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_8 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 7 223 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_9 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 20 233 269 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_107_10 : PLift (segRun (fun x => skip x || walk 4 (108*(x+1)) (107*x) (x+2)) 30 269 325 = true) := ⟨by decide +kernel⟩

theorem c5_107 : Cert 5 108 107 109 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 108 107 325 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_107_9.down)
    (cert_seg (by norm_num) (by norm_num) seg_107_10.down)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_0 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 15 111 137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_1 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 8 137 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_2 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 6 149 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_3 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 7 157 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_4 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 8 167 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_5 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 8 179 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_6 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_7 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_8 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_9 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 13 229 251 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_109_10 : PLift (segRun (fun x => skip x || walk 4 (110*(x+1)) (109*x) (x+2)) 38 251 323 = true) := ⟨by decide +kernel⟩

theorem c5_109 : Cert 5 110 109 111 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 110 109 323 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_109_9.down)
    (cert_seg (by norm_num) (by norm_num) seg_109_10.down)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_0 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 13 115 137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_1 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 8 137 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_2 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 6 149 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_3 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_4 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_5 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_6 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_7 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 8 179 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_8 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_9 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_10 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_11 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 16 229 257 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_113_12 : PLift (segRun (fun x => skip x || walk 4 (114*(x+1)) (113*x) (x+2)) 34 257 321 = true) := ⟨by decide +kernel⟩

theorem c5_113 : Cert 5 114 113 115 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 114 113 321 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_10.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_113_11.down)
    (cert_seg (by norm_num) (by norm_num) seg_113_12.down)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_0 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 6 129 137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_1 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 3 137 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_2 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 7 139 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_3 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 3 149 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_4 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_5 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_6 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_7 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_8 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_9 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_10 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_11 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_12 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_13 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_14 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 22 229 269 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_127_15 : PLift (segRun (fun x => skip x || walk 4 (128*(x+1)) (127*x) (x+2)) 24 269 313 = true) := ⟨by decide +kernel⟩

theorem c5_127 : Cert 5 128 127 129 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 128 127 313 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_10.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_11.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_12.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_13.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_127_14.down)
    (cert_seg (by norm_num) (by norm_num) seg_127_15.down))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_0 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 133 139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_1 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 7 139 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_2 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 3 149 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_3 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_4 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_5 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_6 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_7 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_8 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_9 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_10 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_11 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_12 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_13 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 23 229 271 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_131_14 : PLift (segRun (fun x => skip x || walk 4 (132*(x+1)) (131*x) (x+2)) 22 271 311 = true) := ⟨by decide +kernel⟩

theorem c5_131 : Cert 5 132 131 133 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 132 131 311 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_10.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_11.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_12.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_131_13.down)
    (cert_seg (by norm_num) (by norm_num) seg_131_14.down)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_0 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 7 139 149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_1 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 3 149 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_2 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_3 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_4 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_5 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_6 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_7 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_8 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_9 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_10 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_11 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_137_12 : PLift (segRun (fun x => skip x || walk 4 (138*(x+1)) (137*x) (x+2)) 42 229 309 = true) := ⟨by decide +kernel⟩

theorem c5_137 : Cert 5 138 137 139 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 138 137 309 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_10.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_137_11.down)
    (cert_seg (by norm_num) (by norm_num) seg_137_12.down)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_0 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 7 141 151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_1 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_2 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_3 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_4 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_5 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_6 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_7 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_8 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_9 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_10 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 11 211 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_139_11 : PLift (segRun (fun x => skip x || walk 4 (140*(x+1)) (139*x) (x+2)) 41 229 307 = true) := ⟨by decide +kernel⟩

theorem c5_139 : Cert 5 140 139 141 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 140 139 307 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_9.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_139_10.down)
    (cert_seg (by norm_num) (by norm_num) seg_139_11.down))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_0 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 151 157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_1 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 157 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_2 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_3 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_4 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_5 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_6 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_7 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_8 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_9 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 13 211 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_149_10 : PLift (segRun (fun x => skip x || walk 4 (150*(x+1)) (149*x) (x+2)) 35 233 299 = true) := ⟨by decide +kernel⟩

theorem c5_149 : Cert 5 150 149 151 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 150 149 299 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_8.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_149_9.down)
    (cert_seg (by norm_num) (by norm_num) seg_149_10.down)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_0 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 7 153 163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_1 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 4 163 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_2 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_3 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_4 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_5 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 7 181 191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_6 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 5 191 197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_7 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 9 197 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_8 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 13 211 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_151_9 : PLift (segRun (fun x => skip x || walk 4 (152*(x+1)) (151*x) (x+2)) 34 233 297 = true) := ⟨by decide +kernel⟩

theorem c5_151 : Cert 5 152 151 153 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 152 151 297 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_6.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_7.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_151_8.down)
    (cert_seg (by norm_num) (by norm_num) seg_151_9.down))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_0 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 6 159 167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_1 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 5 167 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_2 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_3 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_4 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_5 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 5 193 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_6 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 17 199 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_157_7 : PLift (segRun (fun x => skip x || walk 4 (158*(x+1)) (157*x) (x+2)) 34 229 293 = true) := ⟨by decide +kernel⟩

theorem c5_157 : Cert 5 158 157 159 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 158 157 293 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_5.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_157_6.down)
    (cert_seg (by norm_num) (by norm_num) seg_157_7.down))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_0 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 6 165 173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_1 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 5 173 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_2 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_3 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_4 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 5 193 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_5 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 17 199 229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_163_6 : PLift (segRun (fun x => skip x || walk 4 (164*(x+1)) (163*x) (x+2)) 32 229 289 = true) := ⟨by decide +kernel⟩

theorem c5_163 : Cert 5 164 163 165 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 164 163 289 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_4.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_163_5.down)
    (cert_seg (by norm_num) (by norm_num) seg_163_6.down)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_0 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 7 169 179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_1 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 3 179 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_2 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_3 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 5 193 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_4 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 19 199 233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_167_5 : PLift (segRun (fun x => skip x || walk 4 (168*(x+1)) (167*x) (x+2)) 29 233 287 = true) := ⟨by decide +kernel⟩

theorem c5_167 : Cert 5 168 167 169 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 168 167 287 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_2.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_3.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_167_4.down)
    (cert_seg (by norm_num) (by norm_num) seg_167_5.down))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_173_0 : PLift (segRun (fun x => skip x || walk 4 (174*(x+1)) (173*x) (x+2)) 5 175 181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_173_1 : PLift (segRun (fun x => skip x || walk 4 (174*(x+1)) (173*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_173_2 : PLift (segRun (fun x => skip x || walk 4 (174*(x+1)) (173*x) (x+2)) 11 193 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_173_3 : PLift (segRun (fun x => skip x || walk 4 (174*(x+1)) (173*x) (x+2)) 38 211 283 = true) := ⟨by decide +kernel⟩

theorem c5_173 : Cert 5 174 173 175 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 174 173 283 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_173_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_173_1.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_173_2.down)
    (cert_seg (by norm_num) (by norm_num) seg_173_3.down))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_179_0 : PLift (segRun (fun x => skip x || walk 4 (180*(x+1)) (179*x) (x+2)) 8 181 193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_179_1 : PLift (segRun (fun x => skip x || walk 4 (180*(x+1)) (179*x) (x+2)) 11 193 211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_179_2 : PLift (segRun (fun x => skip x || walk 4 (180*(x+1)) (179*x) (x+2)) 37 211 281 = true) := ⟨by decide +kernel⟩

theorem c5_179 : Cert 5 180 179 181 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 180 179 281 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_179_0.down)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_179_1.down)
    (cert_seg (by norm_num) (by norm_num) seg_179_2.down)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_181_0 : PLift (segRun (fun x => skip x || walk 4 (182*(x+1)) (181*x) (x+2)) 10 183 199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_181_1 : PLift (segRun (fun x => skip x || walk 4 (182*(x+1)) (181*x) (x+2)) 42 199 279 = true) := ⟨by decide +kernel⟩

theorem c5_181 : Cert 5 182 181 183 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 182 181 279 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_181_0.down)
    (cert_seg (by norm_num) (by norm_num) seg_181_1.down))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_191_0 : PLift (segRun (fun x => skip x || walk 4 (192*(x+1)) (191*x) (x+2)) 19 193 227 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_191_1 : PLift (segRun (fun x => skip x || walk 4 (192*(x+1)) (191*x) (x+2)) 26 227 275 = true) := ⟨by decide +kernel⟩

theorem c5_191 : Cert 5 192 191 193 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 192 191 275 = true)
    (range_union (cert_seg (by norm_num) (by norm_num) seg_191_0.down)
    (cert_seg (by norm_num) (by norm_num) seg_191_1.down))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_193_0 : PLift (segRun (fun x => skip x || walk 4 (194*(x+1)) (193*x) (x+2)) 42 195 275 = true) := ⟨by decide +kernel⟩

theorem c5_193 : Cert 5 194 193 195 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 194 193 275 = true)
    (cert_seg (by norm_num) (by norm_num) seg_193_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_197_0 : PLift (segRun (fun x => skip x || walk 4 (198*(x+1)) (197*x) (x+2)) 39 199 273 = true) := ⟨by decide +kernel⟩

theorem c5_197 : Cert 5 198 197 199 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 198 197 273 = true)
    (cert_seg (by norm_num) (by norm_num) seg_197_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_199_0 : PLift (segRun (fun x => skip x || walk 4 (200*(x+1)) (199*x) (x+2)) 37 201 271 = true) := ⟨by decide +kernel⟩

theorem c5_199 : Cert 5 200 199 201 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 200 199 271 = true)
    (cert_seg (by norm_num) (by norm_num) seg_199_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_211_0 : PLift (segRun (fun x => skip x || walk 4 (212*(x+1)) (211*x) (x+2)) 29 213 267 = true) := ⟨by decide +kernel⟩

theorem c5_211 : Cert 5 212 211 213 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 212 211 267 = true)
    (cert_seg (by norm_num) (by norm_num) seg_211_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_223_0 : PLift (segRun (fun x => skip x || walk 4 (224*(x+1)) (223*x) (x+2)) 22 225 265 = true) := ⟨by decide +kernel⟩

theorem c5_223 : Cert 5 224 223 225 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 224 223 265 = true)
    (cert_seg (by norm_num) (by norm_num) seg_223_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_227_0 : PLift (segRun (fun x => skip x || walk 4 (228*(x+1)) (227*x) (x+2)) 19 229 263 = true) := ⟨by decide +kernel⟩

theorem c5_227 : Cert 5 228 227 229 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 228 227 263 = true)
    (cert_seg (by norm_num) (by norm_num) seg_227_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_229_0 : PLift (segRun (fun x => skip x || walk 4 (230*(x+1)) (229*x) (x+2)) 18 231 263 = true) := ⟨by decide +kernel⟩

theorem c5_229 : Cert 5 230 229 231 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 230 229 263 = true)
    (cert_seg (by norm_num) (by norm_num) seg_229_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_233_0 : PLift (segRun (fun x => skip x || walk 4 (234*(x+1)) (233*x) (x+2)) 15 235 261 = true) := ⟨by decide +kernel⟩

theorem c5_233 : Cert 5 234 233 235 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 234 233 261 = true)
    (cert_seg (by norm_num) (by norm_num) seg_233_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_239_0 : PLift (segRun (fun x => skip x || walk 4 (240*(x+1)) (239*x) (x+2)) 12 241 261 = true) := ⟨by decide +kernel⟩

theorem c5_239 : Cert 5 240 239 241 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 240 239 261 = true)
    (cert_seg (by norm_num) (by norm_num) seg_239_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_241_0 : PLift (segRun (fun x => skip x || walk 4 (242*(x+1)) (241*x) (x+2)) 10 243 259 = true) := ⟨by decide +kernel⟩

theorem c5_241 : Cert 5 242 241 243 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 242 241 259 = true)
    (cert_seg (by norm_num) (by norm_num) seg_241_0.down)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private noncomputable def seg_251_0 : PLift (segRun (fun x => skip x || walk 4 (252*(x+1)) (251*x) (x+2)) 4 253 257 = true) := ⟨by decide +kernel⟩

theorem c5_251 : Cert 5 252 251 253 :=
  cert_step (m := 4) (by norm_num) (by norm_num)
    (by decide +kernel : stopQ 5 252 251 257 = true)
    (cert_seg (by norm_num) (by norm_num) seg_251_0.down)

theorem top5 : ∀ x, 99 ≤ x → x < 257 → x.Prime → Cert 5 (1*(x+1)) (1*x) (x+2) := by
  intro x h1 h2 hp
  interval_cases x
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_101
  · exact absurd hp (by norm_num)
  · exact c5_103
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_107
  · exact absurd hp (by norm_num)
  · exact c5_109
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_113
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
  · exact c5_127
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_131
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_137
  · exact absurd hp (by norm_num)
  · exact c5_139
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_149
  · exact absurd hp (by norm_num)
  · exact c5_151
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_157
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_163
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_167
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_173
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_179
  · exact absurd hp (by norm_num)
  · exact c5_181
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_191
  · exact absurd hp (by norm_num)
  · exact c5_193
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_197
  · exact absurd hp (by norm_num)
  · exact c5_199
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
  · exact c5_211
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
  · exact c5_223
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_227
  · exact absurd hp (by norm_num)
  · exact c5_229
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_233
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_239
  · exact absurd hp (by norm_num)
  · exact c5_241
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact c5_251
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem cert6 : Cert 6 1 1 99 :=
  cert_step (m := 5) (by norm_num) (by norm_num) (by decide +kernel : stopQ 6 1 1 257 = true) top5

theorem h1_proof : ∀ ys : List (ℕ × ℕ), ys.length = 6 →
    (∀ y ∈ ys, y.1.Prime ∧ 99 ≤ y.1 ∧ y.2 = 1) →
    ys.Pairwise (fun x y => x.1 < y.1) →
    2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
    ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d ≠
      2 * (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) + 30 := by
  intro ys hlen hys hpw hlt
  have hbase_pp : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)).map
      fun x => x.1 ^ x.2).prod = 2641665 := by decide
  have hbase_ps : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)).map
      fun x => sPE x.1 x.2).prod = 5160960 := by decide
  have hprimes : ∀ x ∈ ([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)) ++ ys,
      x.1.Prime := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact (hys x hx).1
  have hpair : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)) ++ ys).Pairwise
      (fun x y => x.1 < y.1) := by
    refine List.pairwise_append.2 ⟨by decide, hpw, ?_⟩
    intro a ha b hb
    have hb99 := (hys b hb).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have key : ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d =
      5160960 * (ys.map fun x => sPE x.1 x.2).prod := by
    have := sum_div_list _ hprimes hpair
    rw [List.map_append, List.prod_append, hbase_pp, List.map_append, List.prod_append,
      hbase_ps] at this
    exact this
  have hP : (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod = (ys.map Prod.fst).prod := by
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [(hys x hx).2.2, pow_one]
  have hS : (ys.map fun x => sPE x.1 x.2).prod = prodS (ys.map Prod.fst) := by
    rw [prodS, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    rw [(hys x hx).2.2]
    simp [sPE, add_comm]
  rw [key, hS, hP]
  rw [hP] at hlt
  intro hcon
  have heq : 172032*1*prodS (ys.map Prod.fst) = 176111*1*(ys.map Prod.fst).prod + 1 := by
    omega
  refine cert6 (ys.map Prod.fst) (by rw [List.length_map, hlen]) ?_ (List.pairwise_map.2 hpw)
    (by simpa using hlt) heq
  intro r hr
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
  exact ⟨(hys y hy).1, (hys y hy).2.1⟩

end E470H1

theorem result : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro ys hlen hys hpw hlt
  exact E470H1.h1_proof ys hlen
    (fun y hy => ⟨(hys y hy).1, le_trans (by norm_num) (hys y hy).2.1, (hys y hy).2.2⟩) hpw hlt

end Child0

namespace Child1

/-!
Square-factor case of the 121-box. Every factor satisfies `q^a ≥ 121^a`, and the exponents sum to
at least 7 (six exponents ≥ 1, one ≥ 2), so `2641665·∏ qᵢ^aᵢ ≥ 2641665·121⁷ > 10²¹`, contradicting
the size hypothesis. No divisor-sum computation is needed.
-/

namespace E470B121H2

theorem pow_le_prod : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, 121 ≤ y.1) →
    121 ^ (ys.map Prod.snd).sum ≤ (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
  | [], _ => by simp
  | (q, a) :: tl, h => by
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hq : 121 ≤ q := h (q, a) (List.mem_cons_self ..)
    have ih := pow_le_prod tl fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hq a) ih

theorem len_le_sum : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, 0 < y.2) →
    ys.length ≤ (ys.map Prod.snd).sum
  | [], _ => by simp
  | (q, a) :: tl, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : 0 < a := h (q, a) (List.mem_cons_self ..)
    have ih := len_le_sum tl fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

theorem len_lt_sum : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, 0 < y.2) → (∃ y ∈ ys, 2 ≤ y.2) →
    ys.length + 1 ≤ (ys.map Prod.snd).sum
  | [], _, ⟨y, hy, _⟩ => by simp at hy
  | (q, a) :: tl, h, ⟨y, hy, h2⟩ => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : 0 < a := h (q, a) (List.mem_cons_self ..)
    have htl : ∀ y ∈ tl, 0 < y.2 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hy with rfl | hy'
    · have := len_le_sum tl htl
      simp at h2
      omega
    · have := len_lt_sum tl htl ⟨y, hy', h2⟩
      omega

end E470B121H2

theorem result : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro ys hlen hys hex _ hlt
  exfalso
  have h1 := E470B121H2.pow_le_prod ys fun y hy => (hys y hy).2.1
  have h2 := E470B121H2.len_lt_sum ys (fun y hy => (hys y hy).2.2) hex
  rw [hlen] at h2
  have h3 : 121 ^ 7 ≤ 121 ^ (ys.map Prod.snd).sum := Nat.pow_le_pow_right (by norm_num) h2
  have h4 : 2641665 * 121 ^ 7 ≤ 2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod :=
    Nat.mul_le_mul_left _ (h3.trans h1)
  have h5 : (10 : ℕ) ^ 21 ≤ 2641665 * 121 ^ 7 := by norm_num
  omega

end Child1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.main Child0.result Child1.result
