import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H2.R1.H3.R1.H2.R2.H3 via Erdos470Boxes symbolic prime-power interval lifting (erdos470_auto.py). -/

namespace Erdos470AutoBoxes
open ArithmeticFunction

private def LIMIT : ℕ := 10 ^ 21

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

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

private lemma nodup_of_ascB : ∀ {l : List ℕ}, ascB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (ascB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [ascB, Bool.and_eq_true] at h
      exact nodup_of_ascB h.2

private def gapRun (L : ℕ) : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + L ≤ U + 1) && gapRun L (U + x) V xs

private lemma validIvs_gapRun (L : ℕ) : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ),
    ValidIvs S0 [(L, U)] →
    l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun L U V l = true →
    ValidIvs (S0 ∪ l.toFinset) [(L, V)]
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun, decide_eq_true_eq] at hg
    intro iv hiv t h1 h2
    rw [List.mem_singleton] at hiv
    subst hiv
    obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 (by simp only at h2 ⊢; omega)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hx0 : x ∉ S0 := hdis x List.mem_cons_self
    have hstep : ValidIvs (insert x S0) [(L, U + x)] := by
      intro iv hiv t h1 h2
      rw [List.mem_singleton] at hiv
      subst hiv
      simp only at h1 h2
      by_cases htU : t ≤ U
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) t h1 htU
        exact ⟨Q, hQ.trans (Finset.subset_insert _ _), hs⟩
      · obtain ⟨Q, hQ, hs⟩ := h _ (List.mem_singleton_self _) (t - x) (by simp only; omega) (by simp only; omega)
        have hxQ : x ∉ Q := fun hm => hx0 (hQ hm)
        refine ⟨insert x Q, Finset.insert_subset_insert _ hQ, ?_⟩
        rw [Finset.sum_insert hxQ, hs]
        omega
    have hdis' : ∀ y ∈ xs, y ∉ insert x S0 := by
      intro y hy hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hx hy
      · exact hdis y (List.mem_cons_of_mem _ hy) hm
    have hv := validIvs_gapRun L xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2
    intro iv hiv t h1 h2
    obtain ⟨Q, hQ, hs⟩ := hv iv hiv t h1 h2
    refine ⟨Q, hQ.trans ?_, hs⟩
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hy ⊢
    tauto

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

private def properDivs (fs : List (ℕ × ℕ)) : List ℕ :=
  let d1 := (fs.map fun (p, e) => p ^ e).prod
  (fs.foldl (fun acc pe => mulPowAsc pe.1 acc pe.2) [1]).filter (fun d => decide (d < d1))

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

private def checkBoxGap (fs : List (ℕ × ℕ)) (L K_lo g : ℕ) : Bool :=
  let ds := properDivs fs
  let S := ds.sum
  let d1 := (fs.map fun (p, e) => p ^ e).prod
  let S_sig := (fs.map fun (p, e) => sigmaPE p e).prod
  let lo := ds.filter (fun d => decide (d ≤ K_lo))
  let hi := ds.filter (fun d => !decide (d ≤ K_lo))
  let ivs := subsetSumIvs lo.reverse
  let U := lo.sum - L
  ascB ds &&
  ds.all (fun d => decide (d1 % d = 0) && decide (d < d1)) &&
  decide (S + d1 = S_sig) &&
  decide (0 < L) &&
  decide (L ≤ U) &&
  decide (U ≤ S - L) &&
  decide (g = Nat.gcd S_sig (2 * d1)) &&
  decide (0 < g) &&
  ivs.any (fun iv => decide (iv.1 ≤ L) && decide (U ≤ iv.2)) &&
  gapRun L U (S - L) hi &&
  (List.range ((L + g - 1) / g)).all (fun k =>
    let t := g * (k + 1)
    decide (L ≤ t) || ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma box_cover_of_checkBoxGap {fs : List (ℕ × ℕ)} {L K_lo g : ℕ}
    (h : checkBoxGap fs L K_lo g = true) :
    let ds := properDivs fs
    let d1 := (fs.map fun (p, e) => p ^ e).prod
    let S := ds.sum
    let S_sig := (fs.map fun (p, e) => sigmaPE p e).prod
    0 < L ∧ 0 < g ∧ g = Nat.gcd S_sig (2 * d1) ∧ S + d1 = S_sig ∧
    (∀ d ∈ ds.toFinset, d ∣ d1 ∧ d < d1) ∧
    ∑ d ∈ ds.toFinset, d = S ∧
    (∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d = t) ∧
    (∀ t, 0 < t → t < L → g ∣ t → ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d = t) := by
  dsimp only
  simp only [checkBoxGap, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hasc, hall⟩, hsig⟩, hL⟩, hLU⟩, hUS⟩, hg_eq⟩, hg_pos⟩, hiv_lo⟩, hgap⟩, hsmall⟩
  set ds := properDivs fs
  set d1 := (fs.map fun (p, e) => p ^ e).prod
  set S := ds.sum
  set S_sig := (fs.map fun (p, e) => sigmaPE p e).prod
  set lo := ds.filter (fun d => decide (d ≤ K_lo))
  set hi := ds.filter (fun d => !decide (d ≤ K_lo))
  set ivs := subsetSumIvs lo.reverse
  set U := lo.sum - L
  have hnd_ds : ds.Nodup := nodup_of_ascB hasc
  have hnd_lo : lo.Nodup := hnd_ds.filter _
  have hnd_lo_rev : lo.reverse.Nodup := List.nodup_reverse.mpr hnd_lo
  have hnd_hi : hi.Nodup := hnd_ds.filter _
  have hds_div : ∀ d ∈ ds.toFinset, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact ⟨Nat.dvd_of_mod_eq_zero hmem.1, hmem.2⟩
  have hds_sum : ∑ d ∈ ds.toFinset, d = S := by
    rw [List.sum_toFinset _ hnd_ds]; simp [S]
  have hvalid_lo_rev : ValidIvs lo.reverse.toFinset ivs :=
    validIvs_subsetSumIvs lo.reverse hnd_lo_rev
  have hlo_eq : lo.reverse.toFinset = lo.toFinset := by
    ext x; simp
  have hvalid_lo : ValidIvs lo.toFinset [(L, U)] := by
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hiv_lo
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    intro j hj t ht1 ht2
    rw [List.mem_singleton] at hj; subst hj
    rw [← hlo_eq]
    exact hvalid_lo_rev iv hiv t (le_trans hcond.1 ht1) (le_trans ht2 hcond.2)
  have hdisj : ∀ x ∈ hi, x ∉ lo.toFinset := by
    intro x hx hmem
    have h1 := (List.mem_filter.mp hx).2
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hmem)).2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
    omega
  have hvalid_all : ValidIvs (lo.toFinset ∪ hi.toFinset) [(L, S - L)] :=
    validIvs_gapRun L hi lo.toFinset U (S - L) hvalid_lo hnd_hi hdisj hgap
  have hunion_sub : lo.toFinset ∪ hi.toFinset ⊆ ds.toFinset := by
    intro x hx
    dsimp only [lo, hi] at hx
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter] at hx ⊢
    rcases hx with hx | hx <;> exact hx.1
  have hlo_sub : lo.toFinset ⊆ ds.toFinset := fun x hx =>
    hunion_sub (Finset.mem_union_left _ hx)
  refine ⟨hL, hg_pos, hg_eq, hsig, hds_div, hds_sum, ?_, ?_⟩
  · intro t ht1 ht2
    obtain ⟨T, hT, hTs⟩ := hvalid_all (L, S - L) (List.mem_singleton_self _) t ht1 ht2
    exact ⟨T, hT.trans hunion_sub, hTs⟩
  · intro t ht0 htL hgt
    obtain ⟨m, rfl⟩ := hgt
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at ht0)
    set k := m - 1
    have hkt : g * (k + 1) = g * m := by congr 1; omega
    have hk_lt : k < (L + g - 1) / g := by
      rw [Nat.lt_div_iff_mul_lt hg_pos]
      have hmul_step : k * g + g = (k + 1) * g := by ring
      have : (k + 1) * g = g * m := by rw [mul_comm]; exact hkt
      omega
    have hck := List.all_eq_true.mp hsmall k (List.mem_range.mpr hk_lt)
    rw [hkt] at hck
    rcases Bool.or_eq_true_iff.mp hck with hge | hex
    · simp only [decide_eq_true_eq] at hge; omega
    · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hex
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rw [← hlo_eq] at hlo_sub
      obtain ⟨T, hT, hTs⟩ := hvalid_lo_rev iv hiv (g * m) hcond.1 hcond.2
      exact ⟨T, hT.trans hlo_sub, hTs⟩

namespace BoxClause0
private def chk_0 : PLift (checkBoxGap [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 1)] 3758 6485 66 = true) := ⟨by decide +kernel⟩
private def chk_1 : PLift (checkBoxGap [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 2)] 3758 6485 66 = true) := ⟨by decide +kernel⟩
private def chk_2 : PLift (checkBoxGap [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 2), (1303, 1)] 3758 6485 42 = true) := ⟨by decide +kernel⟩
lemma box :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1297, 1, false), (1303, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) 1305) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p0', e0'⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1', e1'⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2', e2'⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3', e3'⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p4', e4'⟩, xs5, hs4, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p5', e5'⟩, xs6, hs5, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases hs0 with ⟨_, rfl, he0_lo, he0_eq⟩
  have he0_val : e0' = 1 := (he0_eq rfl).symm
  subst he0_val
  rcases hs1 with ⟨_, rfl, he1_lo, he1_eq⟩
  have he1_val : e1' = 1 := (he1_eq rfl).symm
  subst he1_val
  rcases hs2 with ⟨_, rfl, he2_lo, he2_eq⟩
  have he2_val : e2' = 1 := (he2_eq rfl).symm
  subst he2_val
  rcases hs3 with ⟨_, rfl, he3_lo, he3_eq⟩
  have he3_val : e3' = 1 := (he3_eq rfl).symm
  subst he3_val
  rcases hs4 with ⟨_, rfl, he4_lo, he4_eq⟩
  change 1 ≤ e4' at he4_lo
  rcases hs5 with ⟨_, rfl, he5_lo, he5_eq⟩
  change 1 ≤ e5' at he5_lo
  rcases ys with _ | ⟨⟨q0, f0⟩, _ | ⟨⟨q1, f1⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hq0_lo, _, hq0_p, hq0_odd, hf0_pos, hq1_lo, _, hq1_p, hq1_odd, hf1_pos, _⟩
  have hn_eq : n = 1155 * 1297 ^ e4' * 1303 ^ e5' * q0 ^ f0 * q1 ^ f1 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hsig_ex_0 : sigmaPE 3 1 = 4 := by decide
  have hsig_ex_1 : sigmaPE 5 1 = 6 := by decide
  have hsig_ex_2 : sigmaPE 7 1 = 8 := by decide
  have hsig_ex_3 : sigmaPE 11 1 = 12 := by decide
  have hsig_eq : ∑ d ∈ n.divisors, d = 2304 * sigmaPE 1297 e4' * sigmaPE 1303 e5' * sigmaPE q0 f0 * sigmaPE q1 f1 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]; rw [h]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hsig_ex_0, hsig_ex_1, hsig_ex_2, hsig_ex_3]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ((by decide : 0 < 1155)) (pow_pos (by decide : 0 < 1297) e4')) (pow_pos (by decide : 0 < 1303) e5')) (pow_pos hq0_p.pos f0)) (pow_pos hq1_p.pos f1)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1; omega
  have hq0_lt : q0 < 1884 := by
    by_contra hge
    have hq_ex : (2304 : ℕ) * 1155 = 1155 * 2304 := Nat.mul_comm _ _
    have hq_sf_4 : sigmaPE 1297 e4' * (1297 - 1) < 1297 ^ e4' * 1297 := sigmaPE_mul_sub_lt_of_le (b := 1297) (by decide) le_rfl e4'
    have hq_sf_5 : sigmaPE 1303 e5' * (1303 - 1) < 1303 ^ e5' * 1303 := sigmaPE_mul_sub_lt_of_le (b := 1303) (by decide) le_rfl e5'
    have hq_b_0 : 1884 ≤ q0 := by omega
    have hq_sq_0 : sigmaPE q0 f0 * (1884 - 1) < q0 ^ f0 * 1884 := sigmaPE_mul_sub_lt_of_le (b := 1884) (by decide) hq_b_0 f0
    have hq_b_1 : 1886 ≤ q1 := by omega
    have hq_sq_1 : sigmaPE q1 f1 * (1886 - 1) < q1 ^ f1 * 1886 := sigmaPE_mul_sub_lt_of_le (b := 1886) (by decide) hq_b_1 f1
    have hqm_0 : (2304 * 1155) ≤ (1155 * 2304) := Nat.le_of_eq hq_ex
    have hqm_1 := Nat.mul_le_mul hqm_0 (Nat.le_of_lt hq_sf_4)
    have hqm_2 := Nat.mul_le_mul hqm_1 (Nat.le_of_lt hq_sf_5)
    have hqm_3 := Nat.mul_le_mul hqm_2 (Nat.le_of_lt hq_sq_0)
    have hqm_all : (2304 * sigmaPE 1297 e4' * sigmaPE 1303 e5' * sigmaPE q0 f0 * sigmaPE q1 f1) * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1)) < (1155 * 1297 ^ e4' * 1303 ^ e5' * q0 ^ f0 * q1 ^ f1) * (2304 * 1297 * 1303 * 1884 * 1886) := by
      have hpos_r : 0 < ((1155 * 2304) * (1297 ^ e4' * 1297) * (1303 ^ e5' * 1303) * (q0 ^ f0 * 1884)) := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ((by decide : 0 < 1155)) ((by decide : 0 < 2304))) (Nat.mul_pos (pow_pos (by decide : 0 < 1297) e4') ((by decide : 0 < 1297)))) (Nat.mul_pos (pow_pos (by decide : 0 < 1303) e5') ((by decide : 0 < 1303)))) (Nat.mul_pos (pow_pos hq0_p.pos f0) ((by decide : 0 < 1884)))
      have hlt_last : ((2304 * 1155) * (sigmaPE 1297 e4' * (1297 - 1)) * (sigmaPE 1303 e5' * (1303 - 1)) * (sigmaPE q0 f0 * (1884 - 1))) * (sigmaPE q1 f1 * (1886 - 1)) < ((1155 * 2304) * (1297 ^ e4' * 1297) * (1303 ^ e5' * 1303) * (q0 ^ f0 * 1884)) * (q1 ^ f1 * 1886) := by
        calc _ ≤ ((1155 * 2304) * (1297 ^ e4' * 1297) * (1303 ^ e5' * 1303) * (q0 ^ f0 * 1884)) * (sigmaPE q1 f1 * (1886 - 1)) := Nat.mul_le_mul_right _ hqm_3
          _ < _ := Nat.mul_lt_mul_of_pos_left hq_sq_1 hpos_r
      calc (2304 * sigmaPE 1297 e4' * sigmaPE 1303 e5' * sigmaPE q0 f0 * sigmaPE q1 f1) * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1))
          = ((2304 * 1155) * (sigmaPE 1297 e4' * (1297 - 1)) * (sigmaPE 1303 e5' * (1303 - 1)) * (sigmaPE q0 f0 * (1884 - 1))) * (sigmaPE q1 f1 * (1886 - 1)) := by ac_rfl
        _ < ((1155 * 2304) * (1297 ^ e4' * 1297) * (1303 ^ e5' * 1303) * (q0 ^ f0 * 1884)) * (q1 ^ f1 * 1886) := hlt_last
        _ = (1155 * 1297 ^ e4' * 1303 ^ e5' * q0 ^ f0 * q1 ^ f1) * (2304 * 1297 * 1303 * 1884 * 1886) := by ac_rfl
    have hconst : 2304 * 1297 * 1303 * 1884 * 1886 ≤ 2 * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1)) := by norm_num
    have hfin : (∑ d ∈ n.divisors, d) * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1)) < (2 * n) * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1)) := by
      calc (∑ d ∈ n.divisors, d) * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1))
          = (2304 * sigmaPE 1297 e4' * sigmaPE 1303 e5' * sigmaPE q0 f0 * sigmaPE q1 f1) * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1)) := by rw [hsig_eq]
        _ < (1155 * 1297 ^ e4' * 1303 ^ e5' * q0 ^ f0 * q1 ^ f1) * (2304 * 1297 * 1303 * 1884 * 1886) := hqm_all
        _ = n * (2304 * 1297 * 1303 * 1884 * 1886) := by rw [← hn_eq]
        _ ≤ n * (2 * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1))) := Nat.mul_le_mul_left _ hconst
        _ = (2 * n) * (1155 * (1297 - 1) * (1303 - 1) * (1884 - 1) * (1886 - 1)) := by ac_rfl
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hq1_lt : q1 < 3389 := by
    by_contra hge
    have hq_ex : (2304 : ℕ) * 1155 = 1155 * 2304 := Nat.mul_comm _ _
    have hq_sf_4 : sigmaPE 1297 e4' * (1297 - 1) < 1297 ^ e4' * 1297 := sigmaPE_mul_sub_lt_of_le (b := 1297) (by decide) le_rfl e4'
    have hq_sf_5 : sigmaPE 1303 e5' * (1303 - 1) < 1303 ^ e5' * 1303 := sigmaPE_mul_sub_lt_of_le (b := 1303) (by decide) le_rfl e5'
    have hq_b_0 : 1305 ≤ q0 := by omega
    have hq_sq_0 : sigmaPE q0 f0 * (1305 - 1) < q0 ^ f0 * 1305 := sigmaPE_mul_sub_lt_of_le (b := 1305) (by decide) hq_b_0 f0
    have hq_b_1 : 3389 ≤ q1 := by omega
    have hq_sq_1 : sigmaPE q1 f1 * (3389 - 1) < q1 ^ f1 * 3389 := sigmaPE_mul_sub_lt_of_le (b := 3389) (by decide) hq_b_1 f1
    have hqm_0 : (2304 * 1155) ≤ (1155 * 2304) := Nat.le_of_eq hq_ex
    have hqm_1 := Nat.mul_le_mul hqm_0 (Nat.le_of_lt hq_sf_4)
    have hqm_2 := Nat.mul_le_mul hqm_1 (Nat.le_of_lt hq_sf_5)
    have hqm_3 := Nat.mul_le_mul hqm_2 (Nat.le_of_lt hq_sq_0)
    have hqm_all : (2304 * sigmaPE 1297 e4' * sigmaPE 1303 e5' * sigmaPE q0 f0 * sigmaPE q1 f1) * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1)) < (1155 * 1297 ^ e4' * 1303 ^ e5' * q0 ^ f0 * q1 ^ f1) * (2304 * 1297 * 1303 * 1305 * 3389) := by
      have hpos_r : 0 < ((1155 * 2304) * (1297 ^ e4' * 1297) * (1303 ^ e5' * 1303) * (q0 ^ f0 * 1305)) := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ((by decide : 0 < 1155)) ((by decide : 0 < 2304))) (Nat.mul_pos (pow_pos (by decide : 0 < 1297) e4') ((by decide : 0 < 1297)))) (Nat.mul_pos (pow_pos (by decide : 0 < 1303) e5') ((by decide : 0 < 1303)))) (Nat.mul_pos (pow_pos hq0_p.pos f0) ((by decide : 0 < 1305)))
      have hlt_last : ((2304 * 1155) * (sigmaPE 1297 e4' * (1297 - 1)) * (sigmaPE 1303 e5' * (1303 - 1)) * (sigmaPE q0 f0 * (1305 - 1))) * (sigmaPE q1 f1 * (3389 - 1)) < ((1155 * 2304) * (1297 ^ e4' * 1297) * (1303 ^ e5' * 1303) * (q0 ^ f0 * 1305)) * (q1 ^ f1 * 3389) := by
        calc _ ≤ ((1155 * 2304) * (1297 ^ e4' * 1297) * (1303 ^ e5' * 1303) * (q0 ^ f0 * 1305)) * (sigmaPE q1 f1 * (3389 - 1)) := Nat.mul_le_mul_right _ hqm_3
          _ < _ := Nat.mul_lt_mul_of_pos_left hq_sq_1 hpos_r
      calc (2304 * sigmaPE 1297 e4' * sigmaPE 1303 e5' * sigmaPE q0 f0 * sigmaPE q1 f1) * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1))
          = ((2304 * 1155) * (sigmaPE 1297 e4' * (1297 - 1)) * (sigmaPE 1303 e5' * (1303 - 1)) * (sigmaPE q0 f0 * (1305 - 1))) * (sigmaPE q1 f1 * (3389 - 1)) := by ac_rfl
        _ < ((1155 * 2304) * (1297 ^ e4' * 1297) * (1303 ^ e5' * 1303) * (q0 ^ f0 * 1305)) * (q1 ^ f1 * 3389) := hlt_last
        _ = (1155 * 1297 ^ e4' * 1303 ^ e5' * q0 ^ f0 * q1 ^ f1) * (2304 * 1297 * 1303 * 1305 * 3389) := by ac_rfl
    have hconst : 2304 * 1297 * 1303 * 1305 * 3389 ≤ 2 * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1)) := by norm_num
    have hfin : (∑ d ∈ n.divisors, d) * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1)) < (2 * n) * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1)) := by
      calc (∑ d ∈ n.divisors, d) * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1))
          = (2304 * sigmaPE 1297 e4' * sigmaPE 1303 e5' * sigmaPE q0 f0 * sigmaPE q1 f1) * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1)) := by rw [hsig_eq]
        _ < (1155 * 1297 ^ e4' * 1303 ^ e5' * q0 ^ f0 * q1 ^ f1) * (2304 * 1297 * 1303 * 1305 * 3389) := hqm_all
        _ = n * (2304 * 1297 * 1303 * 1305 * 3389) := by rw [← hn_eq]
        _ ≤ n * (2 * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1))) := Nat.mul_le_mul_left _ hconst
        _ = (2 * n) * (1155 * (1297 - 1) * (1303 - 1) * (1305 - 1) * (3389 - 1)) := by ac_rfl
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have hqpow_lb_0 : 1305 ≤ q0 ^ f0 := le_trans (by omega : 1305 ≤ q0) (Nat.le_self_pow hf0_pos.ne' q0)
  have hqpow_lb_1 : 1307 ≤ q1 ^ f1 := le_trans (by omega : 1307 ≤ q1) (Nat.le_self_pow hf1_pos.ne' q1)
  have he4_ub : e4' ≤ 2 := by
    by_contra hgt
    have hpow : 1297 ^ 3 ≤ 1297 ^ e4' := Nat.pow_le_pow_right (by decide) (by omega)
    have hbig : 1155 * 1297 ^ 3 * 1303 ^ 1 * 1305 * 1307 ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_rfl) (hpow)) (Nat.pow_le_pow_right (by decide) he5_lo)) (hqpow_lb_0)) (hqpow_lb_1)
    have hlim : LIMIT ≤ 1155 * 1297 ^ 3 * 1303 ^ 1 * 1305 * 1307 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have he5_ub : e5' ≤ 2 := by
    by_contra hgt
    have hpow : 1303 ^ 3 ≤ 1303 ^ e5' := Nat.pow_le_pow_right (by decide) (by omega)
    have hbig : 1155 * 1297 ^ 1 * 1303 ^ 3 * 1305 * 1307 ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_rfl) (Nat.pow_le_pow_right (by decide) he4_lo)) (hpow)) (hqpow_lb_0)) (hqpow_lb_1)
    have hlim : LIMIT ≤ 1155 * 1297 ^ 1 * 1303 ^ 3 * 1305 * 1307 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have h_in_all : [e4', e5'] ∈ ((List.range' 1 2).flatMap (fun e => (((List.range' 1 2).flatMap (fun e => ([([] : List ℕ)]).map (fun rest => e :: rest)))).map (fun rest => e :: rest))) := by
    refine List.mem_flatMap.mpr ⟨e4', List.mem_range'_1.mpr ⟨he4_lo, by omega⟩, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    refine List.mem_flatMap.mpr ⟨e5', List.mem_range'_1.mpr ⟨he5_lo, by omega⟩, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    exact List.mem_singleton_self _
  have h_pred : 1970008425 * 1297 ^ e4' * 1303 ^ e5' < LIMIT := by
    have hle_n : 1155 * 1297 ^ e4' * 1303 ^ e5' * 1305 * 1307 ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_rfl) (le_rfl)) (le_rfl)) (hqpow_lb_0)) (hqpow_lb_1)
    have heq_p : 1970008425 * 1297 ^ e4' * 1303 ^ e5' = 1155 * 1297 ^ e4' * 1303 ^ e5' * 1305 * 1307 := by ring
    rw [heq_p]; exact lt_of_le_of_lt hle_n hn_lt
  have h_filter : (((List.range' 1 2).flatMap (fun e => (((List.range' 1 2).flatMap (fun e => ([([] : List ℕ)]).map (fun rest => e :: rest)))).map (fun rest => e :: rest)))).filter (fun v => decide (1970008425 * 1297 ^ (v.getD 0 0) * 1303 ^ (v.getD 1 0) < LIMIT)) = [[1, 1], [1, 2], [2, 1]] := by decide +kernel
  have h_live : [e4', e5'] ∈ ([[1, 1], [1, 2], [2, 1]] : List (List ℕ)) := by
    rw [← h_filter]; exact List.mem_filter.mpr ⟨h_in_all, decide_eq_true (by simpa [List.getD] using h_pred)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h_live
  rcases h_live with htup_0 | htup_1 | htup_2
  · 
    simp only [List.cons.injEq, and_true] at htup_0
    have heq_4 : e4' = 1 := htup_0.1
    subst heq_4
    have heq_5 : e5' = 1 := htup_0.2
    subst heq_5
    obtain ⟨hL_pos, hg_pos, hg_eq, hS_sig, hds_div, hds_sum, hA0_cov, hA0_small⟩ := box_cover_of_checkBoxGap chk_0.down
    set ds := properDivs [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 1)]
    set A0 := ds.toFinset
    set d1 := ([(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 1)].map fun (p, e) => p ^ e).prod
    set S_sig := ([(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 1)].map fun (p, e) => sigmaPE p e).prod
    have hd1_val : d1 = 1951939605 := by decide +kernel
    have hS_sig_val : S_sig = 3899731968 := by decide +kernel
    have hS0_val : ds.sum = 1947792363 := by clear * - hS_sig hd1_val hS_sig_val; omega
    have hn_d1 : n = d1 * (q0 ^ f0 * q1 ^ f1) := by rw [hn_eq, hd1_val]; ring
    have hq_pos : 0 < q0 ^ f0 * q1 ^ f1 := Nat.mul_pos (pow_pos hq0_p.pos f0) (pow_pos hq1_p.pos f1)
    have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
    have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
    have hA0_sub_n : A0 ⊆ n.properDivisors := by
      intro d hd; obtain ⟨hd_dvd, hd_lt⟩ := hds_div d hd
      rw [Nat.mem_properDivisors]; exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
    have hndvd_d1 : ∀ p, p.Prime → 1304 ≤ p → ¬ p ∣ d1 := by
      intro p hp hp_ge hd
      have hle : p ≤ 1303 := by
        have hle_list : ∀ x ∈ [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 1)], 0 < x.1 ∧ x.1 ≤ 1303 := by decide +kernel
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hd
        obtain ⟨⟨q, k⟩, hmem, rfl⟩ := List.mem_map.mp hz
        have hq := hle_list (q, k) hmem
        exact le_trans (Nat.le_of_dvd hq.1 (hp.dvd_of_dvd_pow hdz)) hq.2
      omega
    have hndvd_0 : ∀ d ∈ A0, ¬ q0 ∣ d := by
      intro d hd hdiv; exact hndvd_d1 q0 hq0_p (by omega) (dvd_trans hdiv (hds_div d hd).1)
    have hS_ge_0 : 1947792363 ≤ ∑ d ∈ A0, d := by
      rw [hds_sum, hS0_val]
    have hstep_0 : 2 * 3758 + q0 * 3758 ≤ (∑ d ∈ A0, d) + 1 := by
      clear * - hq0_lt hS_ge_0; omega
    obtain ⟨A1, hA1_el, hA1_sum_raw, hA1_cov⟩ := cover_mul_prime_pow_sym hL_pos (by clear * - hq0_lo; omega) hndvd_0 hstep_0
      (fun t ht1 ht2 => hA0_cov t ht1 (by rw [← hds_sum]; exact ht2)) f0
    have hA1_sum : ∑ d ∈ A1, d = ds.sum * sigmaPE q0 f0 := by rw [hA1_sum_raw, hds_sum]
    have hndvd_1 : ∀ d ∈ A1, ¬ q1 ∣ d := by
      intro d hd hdiv
      obtain ⟨x_0, hx_0_mem, j_0, _, rfl⟩ := hA1_el d hd
      have hq1_gt : ∀ k < 1, True := fun _ _ => trivial
      have hnq0 : ¬ q1 ∣ x_0 := fun h => hndvd_d1 q1 hq1_p (by omega) (dvd_trans h (hds_div x_0 hx_0_mem).1)
      have hnq_1 : ¬ q1 ∣ q0 ^ j_0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hq1_p hq0_p).mp (hq1_p.dvd_of_dvd_pow h); omega
      have hnd_1 : ¬ q1 ∣ x_0 * q0 ^ j_0 := fun h => by
        rcases hq1_p.dvd_mul.mp h with h1 | h2; exact hnq0 h1; exact hnq_1 h2
      exact hnd_1 hdiv
    have hS_ge_1 : 1947792363 ≤ ∑ d ∈ A1, d := by
      rw [hA1_sum, hS0_val]
      exact Nat.le_mul_of_pos_right 1947792363 (sigmaPE_pos q0 f0)
    have hstep_1 : 2 * 3758 + q1 * 3758 ≤ (∑ d ∈ A1, d) + 1 := by
      clear * - hq1_lt hS_ge_1; omega
    obtain ⟨A2, hA2_el, hA2_sum_raw, hA2_cov⟩ := cover_mul_prime_pow_sym hL_pos (by clear * - hq1_lo; omega) hndvd_1 hstep_1
      (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum_raw]; exact ht2)) f1
    have hA2_sum : ∑ d ∈ A2, d = ds.sum * (sigmaPE q0 f0 * sigmaPE q1 f1) := by rw [hA2_sum_raw, hA1_sum]; ring
    have hA2_sub_n : A2 ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨y_1, hy_1_mem, k_1, hk_1, rfl⟩ := hA2_el d hd
      obtain ⟨y_0, hy_0_mem, k_0, hk_0, rfl⟩ := hA1_el y_1 hy_1_mem
      obtain ⟨hx_dvd, hx_lt⟩ := hds_div y_0 hy_0_mem
      rw [Nat.mem_properDivisors]
      have hn_d1' : n = d1 * q0 ^ f0 * q1 ^ f1 := by rw [hn_d1]; ring
      refine ⟨?_, ?_⟩
      · rw [hn_d1']
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (hx_dvd) (Nat.pow_dvd_pow q0 hk_0)) (Nat.pow_dvd_pow q1 hk_1)
      · rw [hn_d1']
        have hlt_0 : y_0 * q0 ^ k_0 < d1 * q0 ^ f0 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hq0_p.pos k_0)) (Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hq0_p.pos hk_0))
        have hlt_1 : y_0 * q0 ^ k_0 * q1 ^ k_1 < d1 * q0 ^ f0 * q1 ^ f1 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_0 (pow_pos hq1_p.pos k_1)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1_p.pos hk_1))
        exact hlt_1
    have hS_pref_eq : 2304 * sigmaPE 1297 1 * sigmaPE 1303 1 = S_sig := by decide +kernel
    set Δ := (∑ d ∈ n.divisors, d) - 2 * n
    have hsig_d1' : ∑ d ∈ n.divisors, d = (ds.sum + d1) * (sigmaPE q0 f0 * sigmaPE q1 f1) := by
      rw [hsig_eq]; dsimp only [ds, d1]; rw [hS_sig, ← hS_pref_eq]; ring
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
    have hΔ_dvd : 66 ∣ Δ := by
      have hg_left : 66 ∣ S_sig := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
      have hg_right : 66 ∣ 2 * d1 := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
      have h1 : 66 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsig_eq]
        have hs_eq2 : 2304 * sigmaPE 1297 1 * sigmaPE 1303 1 * sigmaPE q0 f0 * sigmaPE q1 f1 = S_sig * (sigmaPE q0 f0 * sigmaPE q1 f1) := by rw [← hS_pref_eq]; ring
        rw [hs_eq2]; exact dvd_mul_of_dvd_left hg_left _
      have h2 : 66 ∣ 2 * n := by
        rw [hn_d1]; rw [show 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) = (2 * d1) * (q0 ^ f0 * q1 ^ f1) by ring]
        exact dvd_mul_of_dvd_left hg_right _
      exact Nat.dvd_sub h1 h2
    have htail_lt2 : sigmaPE q0 f0 * sigmaPE q1 f1 < 2 * (q0 ^ f0 * q1 ^ f1) := by
      have htl_0 : sigmaPE q0 f0 * (1305 - 1) < q0 ^ f0 * 1305 := sigmaPE_mul_sub_lt_of_le (b := 1305) (by decide) (by omega) f0
      have htl_1 : sigmaPE q1 f1 * (1307 - 1) < q1 ^ f1 * 1307 := sigmaPE_mul_sub_lt_of_le (b := 1307) (by decide) (by omega) f1
      have htm_0 : (sigmaPE q0 f0 * (1305 - 1)) ≤ (q0 ^ f0 * 1305) := Nat.le_of_lt htl_0
      have hpos_tr : 0 < ((q0 ^ f0 * 1305)) := Nat.mul_pos (pow_pos hq0_p.pos f0) ((by decide : 0 < 1305))
      have htm_all : (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := by
        have hlt_last : ((sigmaPE q0 f0 * (1305 - 1))) * (sigmaPE q1 f1 * (1307 - 1)) < ((q0 ^ f0 * 1305)) * (q1 ^ f1 * 1307) := by
          calc _ ≤ ((q0 ^ f0 * 1305)) * (sigmaPE q1 f1 * (1307 - 1)) := Nat.mul_le_mul_right _ htm_0
            _ < _ := Nat.mul_lt_mul_of_pos_left htl_1 hpos_tr
        calc (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1))
            = ((sigmaPE q0 f0 * (1305 - 1))) * (sigmaPE q1 f1 * (1307 - 1)) := by ac_rfl
          _ < ((q0 ^ f0 * 1305)) * (q1 ^ f1 * 1307) := hlt_last
          _ = (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := by ac_rfl
      have hc : 1305 * 1307 ≤ 2 * ((1305 - 1) * (1307 - 1)) := by norm_num
      have hfin : (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (2 * (q0 ^ f0 * q1 ^ f1)) * ((1305 - 1) * (1307 - 1)) := by
        calc (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := htm_all
          _ ≤ (q0 ^ f0 * q1 ^ f1) * (2 * ((1305 - 1) * (1307 - 1))) := Nat.mul_le_mul_left _ hc
          _ = (2 * (q0 ^ f0 * q1 ^ f1)) * ((1305 - 1) * (1307 - 1)) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right hfin
    have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
      by_cases hDel_big : 3758 ≤ Δ
      · have hkey : d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 ≤ 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) := by
          have h := Nat.mul_le_mul_left d1 (show sigmaPE q0 f0 * sigmaPE q1 f1 + 1 ≤ 2 * (q0 ^ f0 * q1 ^ f1) from htail_lt2)
          calc d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 = d1 * (sigmaPE q0 f0 * sigmaPE q1 f1 + 1) := by ring
            _ ≤ d1 * (2 * (q0 ^ f0 * q1 ^ f1)) := h
            _ = 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) := by ring
        have hsplitS : (ds.sum + d1) * (sigmaPE q0 f0 * sigmaPE q1 f1) = ds.sum * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) := by ring
        have hDel_hi : Δ ≤ (∑ d ∈ A2, d) - 3758 := by
          rw [hA2_sum]; dsimp only [Δ]; rw [hsig_d1', hsplitS, hn_d1]
          clear * - hkey hd1_val; omega
        obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big (by rw [← hA2_sum_raw]; exact hDel_hi)
        exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
      · obtain ⟨T, hT, hs⟩ := hA0_small Δ hΔ_pos (by omega) hΔ_dvd
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
    obtain ⟨T, hT, hTsum⟩ := hDel_cov
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)
  · 
    simp only [List.cons.injEq, and_true] at htup_1
    have heq_4 : e4' = 1 := htup_1.1
    subst heq_4
    have heq_5 : e5' = 2 := htup_1.2
    subst heq_5
    obtain ⟨hL_pos, hg_pos, hg_eq, hS_sig, hds_div, hds_sum, hA0_cov, hA0_small⟩ := box_cover_of_checkBoxGap chk_1.down
    set ds := properDivs [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 2)]
    set A0 := ds.toFinset
    set d1 := ([(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 2)].map fun (p, e) => p ^ e).prod
    set S_sig := ([(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 2)].map fun (p, e) => sigmaPE p e).prod
    have hd1_val : d1 = 2543377305315 := by decide +kernel
    have hS_sig_val : S_sig = 5081353744896 := by decide +kernel
    have hS0_val : ds.sum = 2537976439581 := by clear * - hS_sig hd1_val hS_sig_val; omega
    have hn_d1 : n = d1 * (q0 ^ f0 * q1 ^ f1) := by rw [hn_eq, hd1_val]; ring
    have hq_pos : 0 < q0 ^ f0 * q1 ^ f1 := Nat.mul_pos (pow_pos hq0_p.pos f0) (pow_pos hq1_p.pos f1)
    have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
    have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
    have hA0_sub_n : A0 ⊆ n.properDivisors := by
      intro d hd; obtain ⟨hd_dvd, hd_lt⟩ := hds_div d hd
      rw [Nat.mem_properDivisors]; exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
    have hndvd_d1 : ∀ p, p.Prime → 1304 ≤ p → ¬ p ∣ d1 := by
      intro p hp hp_ge hd
      have hle : p ≤ 1303 := by
        have hle_list : ∀ x ∈ [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 1), (1303, 2)], 0 < x.1 ∧ x.1 ≤ 1303 := by decide +kernel
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hd
        obtain ⟨⟨q, k⟩, hmem, rfl⟩ := List.mem_map.mp hz
        have hq := hle_list (q, k) hmem
        exact le_trans (Nat.le_of_dvd hq.1 (hp.dvd_of_dvd_pow hdz)) hq.2
      omega
    have hndvd_0 : ∀ d ∈ A0, ¬ q0 ∣ d := by
      intro d hd hdiv; exact hndvd_d1 q0 hq0_p (by omega) (dvd_trans hdiv (hds_div d hd).1)
    have hS_ge_0 : 2537976439581 ≤ ∑ d ∈ A0, d := by
      rw [hds_sum, hS0_val]
    have hstep_0 : 2 * 3758 + q0 * 3758 ≤ (∑ d ∈ A0, d) + 1 := by
      clear * - hq0_lt hS_ge_0; omega
    obtain ⟨A1, hA1_el, hA1_sum_raw, hA1_cov⟩ := cover_mul_prime_pow_sym hL_pos (by clear * - hq0_lo; omega) hndvd_0 hstep_0
      (fun t ht1 ht2 => hA0_cov t ht1 (by rw [← hds_sum]; exact ht2)) f0
    have hA1_sum : ∑ d ∈ A1, d = ds.sum * sigmaPE q0 f0 := by rw [hA1_sum_raw, hds_sum]
    have hndvd_1 : ∀ d ∈ A1, ¬ q1 ∣ d := by
      intro d hd hdiv
      obtain ⟨x_0, hx_0_mem, j_0, _, rfl⟩ := hA1_el d hd
      have hq1_gt : ∀ k < 1, True := fun _ _ => trivial
      have hnq0 : ¬ q1 ∣ x_0 := fun h => hndvd_d1 q1 hq1_p (by omega) (dvd_trans h (hds_div x_0 hx_0_mem).1)
      have hnq_1 : ¬ q1 ∣ q0 ^ j_0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hq1_p hq0_p).mp (hq1_p.dvd_of_dvd_pow h); omega
      have hnd_1 : ¬ q1 ∣ x_0 * q0 ^ j_0 := fun h => by
        rcases hq1_p.dvd_mul.mp h with h1 | h2; exact hnq0 h1; exact hnq_1 h2
      exact hnd_1 hdiv
    have hS_ge_1 : 2537976439581 ≤ ∑ d ∈ A1, d := by
      rw [hA1_sum, hS0_val]
      exact Nat.le_mul_of_pos_right 2537976439581 (sigmaPE_pos q0 f0)
    have hstep_1 : 2 * 3758 + q1 * 3758 ≤ (∑ d ∈ A1, d) + 1 := by
      clear * - hq1_lt hS_ge_1; omega
    obtain ⟨A2, hA2_el, hA2_sum_raw, hA2_cov⟩ := cover_mul_prime_pow_sym hL_pos (by clear * - hq1_lo; omega) hndvd_1 hstep_1
      (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum_raw]; exact ht2)) f1
    have hA2_sum : ∑ d ∈ A2, d = ds.sum * (sigmaPE q0 f0 * sigmaPE q1 f1) := by rw [hA2_sum_raw, hA1_sum]; ring
    have hA2_sub_n : A2 ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨y_1, hy_1_mem, k_1, hk_1, rfl⟩ := hA2_el d hd
      obtain ⟨y_0, hy_0_mem, k_0, hk_0, rfl⟩ := hA1_el y_1 hy_1_mem
      obtain ⟨hx_dvd, hx_lt⟩ := hds_div y_0 hy_0_mem
      rw [Nat.mem_properDivisors]
      have hn_d1' : n = d1 * q0 ^ f0 * q1 ^ f1 := by rw [hn_d1]; ring
      refine ⟨?_, ?_⟩
      · rw [hn_d1']
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (hx_dvd) (Nat.pow_dvd_pow q0 hk_0)) (Nat.pow_dvd_pow q1 hk_1)
      · rw [hn_d1']
        have hlt_0 : y_0 * q0 ^ k_0 < d1 * q0 ^ f0 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hq0_p.pos k_0)) (Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hq0_p.pos hk_0))
        have hlt_1 : y_0 * q0 ^ k_0 * q1 ^ k_1 < d1 * q0 ^ f0 * q1 ^ f1 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_0 (pow_pos hq1_p.pos k_1)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1_p.pos hk_1))
        exact hlt_1
    have hS_pref_eq : 2304 * sigmaPE 1297 1 * sigmaPE 1303 2 = S_sig := by decide +kernel
    set Δ := (∑ d ∈ n.divisors, d) - 2 * n
    have hsig_d1' : ∑ d ∈ n.divisors, d = (ds.sum + d1) * (sigmaPE q0 f0 * sigmaPE q1 f1) := by
      rw [hsig_eq]; dsimp only [ds, d1]; rw [hS_sig, ← hS_pref_eq]; ring
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
    have hΔ_dvd : 66 ∣ Δ := by
      have hg_left : 66 ∣ S_sig := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
      have hg_right : 66 ∣ 2 * d1 := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
      have h1 : 66 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsig_eq]
        have hs_eq2 : 2304 * sigmaPE 1297 1 * sigmaPE 1303 2 * sigmaPE q0 f0 * sigmaPE q1 f1 = S_sig * (sigmaPE q0 f0 * sigmaPE q1 f1) := by rw [← hS_pref_eq]; ring
        rw [hs_eq2]; exact dvd_mul_of_dvd_left hg_left _
      have h2 : 66 ∣ 2 * n := by
        rw [hn_d1]; rw [show 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) = (2 * d1) * (q0 ^ f0 * q1 ^ f1) by ring]
        exact dvd_mul_of_dvd_left hg_right _
      exact Nat.dvd_sub h1 h2
    have htail_lt2 : sigmaPE q0 f0 * sigmaPE q1 f1 < 2 * (q0 ^ f0 * q1 ^ f1) := by
      have htl_0 : sigmaPE q0 f0 * (1305 - 1) < q0 ^ f0 * 1305 := sigmaPE_mul_sub_lt_of_le (b := 1305) (by decide) (by omega) f0
      have htl_1 : sigmaPE q1 f1 * (1307 - 1) < q1 ^ f1 * 1307 := sigmaPE_mul_sub_lt_of_le (b := 1307) (by decide) (by omega) f1
      have htm_0 : (sigmaPE q0 f0 * (1305 - 1)) ≤ (q0 ^ f0 * 1305) := Nat.le_of_lt htl_0
      have hpos_tr : 0 < ((q0 ^ f0 * 1305)) := Nat.mul_pos (pow_pos hq0_p.pos f0) ((by decide : 0 < 1305))
      have htm_all : (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := by
        have hlt_last : ((sigmaPE q0 f0 * (1305 - 1))) * (sigmaPE q1 f1 * (1307 - 1)) < ((q0 ^ f0 * 1305)) * (q1 ^ f1 * 1307) := by
          calc _ ≤ ((q0 ^ f0 * 1305)) * (sigmaPE q1 f1 * (1307 - 1)) := Nat.mul_le_mul_right _ htm_0
            _ < _ := Nat.mul_lt_mul_of_pos_left htl_1 hpos_tr
        calc (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1))
            = ((sigmaPE q0 f0 * (1305 - 1))) * (sigmaPE q1 f1 * (1307 - 1)) := by ac_rfl
          _ < ((q0 ^ f0 * 1305)) * (q1 ^ f1 * 1307) := hlt_last
          _ = (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := by ac_rfl
      have hc : 1305 * 1307 ≤ 2 * ((1305 - 1) * (1307 - 1)) := by norm_num
      have hfin : (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (2 * (q0 ^ f0 * q1 ^ f1)) * ((1305 - 1) * (1307 - 1)) := by
        calc (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := htm_all
          _ ≤ (q0 ^ f0 * q1 ^ f1) * (2 * ((1305 - 1) * (1307 - 1))) := Nat.mul_le_mul_left _ hc
          _ = (2 * (q0 ^ f0 * q1 ^ f1)) * ((1305 - 1) * (1307 - 1)) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right hfin
    have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
      by_cases hDel_big : 3758 ≤ Δ
      · have hkey : d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 ≤ 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) := by
          have h := Nat.mul_le_mul_left d1 (show sigmaPE q0 f0 * sigmaPE q1 f1 + 1 ≤ 2 * (q0 ^ f0 * q1 ^ f1) from htail_lt2)
          calc d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 = d1 * (sigmaPE q0 f0 * sigmaPE q1 f1 + 1) := by ring
            _ ≤ d1 * (2 * (q0 ^ f0 * q1 ^ f1)) := h
            _ = 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) := by ring
        have hsplitS : (ds.sum + d1) * (sigmaPE q0 f0 * sigmaPE q1 f1) = ds.sum * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) := by ring
        have hDel_hi : Δ ≤ (∑ d ∈ A2, d) - 3758 := by
          rw [hA2_sum]; dsimp only [Δ]; rw [hsig_d1', hsplitS, hn_d1]
          clear * - hkey hd1_val; omega
        obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big (by rw [← hA2_sum_raw]; exact hDel_hi)
        exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
      · obtain ⟨T, hT, hs⟩ := hA0_small Δ hΔ_pos (by omega) hΔ_dvd
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
    obtain ⟨T, hT, hTsum⟩ := hDel_cov
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)
  · 
    simp only [List.cons.injEq, and_true] at htup_2
    have heq_4 : e4' = 2 := htup_2.1
    subst heq_4
    have heq_5 : e5' = 1 := htup_2.2
    subst heq_5
    obtain ⟨hL_pos, hg_pos, hg_eq, hS_sig, hds_div, hds_sum, hA0_cov, hA0_small⟩ := box_cover_of_checkBoxGap chk_2.down
    set ds := properDivs [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 2), (1303, 1)]
    set A0 := ds.toFinset
    set d1 := ([(3, 1), (5, 1), (7, 1), (11, 1), (1297, 2), (1303, 1)].map fun (p, e) => p ^ e).prod
    set S_sig := ([(3, 1), (5, 1), (7, 1), (11, 1), (1297, 2), (1303, 1)].map fun (p, e) => sigmaPE p e).prod
    have hd1_val : d1 = 2531665667685 := by decide +kernel
    have hS_sig_val : S_sig = 5057955366912 := by decide +kernel
    have hS0_val : ds.sum = 2526289699227 := by clear * - hS_sig hd1_val hS_sig_val; omega
    have hn_d1 : n = d1 * (q0 ^ f0 * q1 ^ f1) := by rw [hn_eq, hd1_val]; ring
    have hq_pos : 0 < q0 ^ f0 * q1 ^ f1 := Nat.mul_pos (pow_pos hq0_p.pos f0) (pow_pos hq1_p.pos f1)
    have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
    have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
    have hA0_sub_n : A0 ⊆ n.properDivisors := by
      intro d hd; obtain ⟨hd_dvd, hd_lt⟩ := hds_div d hd
      rw [Nat.mem_properDivisors]; exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
    have hndvd_d1 : ∀ p, p.Prime → 1304 ≤ p → ¬ p ∣ d1 := by
      intro p hp hp_ge hd
      have hle : p ≤ 1303 := by
        have hle_list : ∀ x ∈ [(3, 1), (5, 1), (7, 1), (11, 1), (1297, 2), (1303, 1)], 0 < x.1 ∧ x.1 ≤ 1303 := by decide +kernel
        obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hd
        obtain ⟨⟨q, k⟩, hmem, rfl⟩ := List.mem_map.mp hz
        have hq := hle_list (q, k) hmem
        exact le_trans (Nat.le_of_dvd hq.1 (hp.dvd_of_dvd_pow hdz)) hq.2
      omega
    have hndvd_0 : ∀ d ∈ A0, ¬ q0 ∣ d := by
      intro d hd hdiv; exact hndvd_d1 q0 hq0_p (by omega) (dvd_trans hdiv (hds_div d hd).1)
    have hS_ge_0 : 2526289699227 ≤ ∑ d ∈ A0, d := by
      rw [hds_sum, hS0_val]
    have hstep_0 : 2 * 3758 + q0 * 3758 ≤ (∑ d ∈ A0, d) + 1 := by
      clear * - hq0_lt hS_ge_0; omega
    obtain ⟨A1, hA1_el, hA1_sum_raw, hA1_cov⟩ := cover_mul_prime_pow_sym hL_pos (by clear * - hq0_lo; omega) hndvd_0 hstep_0
      (fun t ht1 ht2 => hA0_cov t ht1 (by rw [← hds_sum]; exact ht2)) f0
    have hA1_sum : ∑ d ∈ A1, d = ds.sum * sigmaPE q0 f0 := by rw [hA1_sum_raw, hds_sum]
    have hndvd_1 : ∀ d ∈ A1, ¬ q1 ∣ d := by
      intro d hd hdiv
      obtain ⟨x_0, hx_0_mem, j_0, _, rfl⟩ := hA1_el d hd
      have hq1_gt : ∀ k < 1, True := fun _ _ => trivial
      have hnq0 : ¬ q1 ∣ x_0 := fun h => hndvd_d1 q1 hq1_p (by omega) (dvd_trans h (hds_div x_0 hx_0_mem).1)
      have hnq_1 : ¬ q1 ∣ q0 ^ j_0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hq1_p hq0_p).mp (hq1_p.dvd_of_dvd_pow h); omega
      have hnd_1 : ¬ q1 ∣ x_0 * q0 ^ j_0 := fun h => by
        rcases hq1_p.dvd_mul.mp h with h1 | h2; exact hnq0 h1; exact hnq_1 h2
      exact hnd_1 hdiv
    have hS_ge_1 : 2526289699227 ≤ ∑ d ∈ A1, d := by
      rw [hA1_sum, hS0_val]
      exact Nat.le_mul_of_pos_right 2526289699227 (sigmaPE_pos q0 f0)
    have hstep_1 : 2 * 3758 + q1 * 3758 ≤ (∑ d ∈ A1, d) + 1 := by
      clear * - hq1_lt hS_ge_1; omega
    obtain ⟨A2, hA2_el, hA2_sum_raw, hA2_cov⟩ := cover_mul_prime_pow_sym hL_pos (by clear * - hq1_lo; omega) hndvd_1 hstep_1
      (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum_raw]; exact ht2)) f1
    have hA2_sum : ∑ d ∈ A2, d = ds.sum * (sigmaPE q0 f0 * sigmaPE q1 f1) := by rw [hA2_sum_raw, hA1_sum]; ring
    have hA2_sub_n : A2 ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨y_1, hy_1_mem, k_1, hk_1, rfl⟩ := hA2_el d hd
      obtain ⟨y_0, hy_0_mem, k_0, hk_0, rfl⟩ := hA1_el y_1 hy_1_mem
      obtain ⟨hx_dvd, hx_lt⟩ := hds_div y_0 hy_0_mem
      rw [Nat.mem_properDivisors]
      have hn_d1' : n = d1 * q0 ^ f0 * q1 ^ f1 := by rw [hn_d1]; ring
      refine ⟨?_, ?_⟩
      · rw [hn_d1']
        exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (hx_dvd) (Nat.pow_dvd_pow q0 hk_0)) (Nat.pow_dvd_pow q1 hk_1)
      · rw [hn_d1']
        have hlt_0 : y_0 * q0 ^ k_0 < d1 * q0 ^ f0 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hq0_p.pos k_0)) (Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hq0_p.pos hk_0))
        have hlt_1 : y_0 * q0 ^ k_0 * q1 ^ k_1 < d1 * q0 ^ f0 * q1 ^ f1 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_0 (pow_pos hq1_p.pos k_1)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1_p.pos hk_1))
        exact hlt_1
    have hS_pref_eq : 2304 * sigmaPE 1297 2 * sigmaPE 1303 1 = S_sig := by decide +kernel
    set Δ := (∑ d ∈ n.divisors, d) - 2 * n
    have hsig_d1' : ∑ d ∈ n.divisors, d = (ds.sum + d1) * (sigmaPE q0 f0 * sigmaPE q1 f1) := by
      rw [hsig_eq]; dsimp only [ds, d1]; rw [hS_sig, ← hS_pref_eq]; ring
    have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
    have hΔ_dvd : 42 ∣ Δ := by
      have hg_left : 42 ∣ S_sig := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
      have hg_right : 42 ∣ 2 * d1 := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
      have h1 : 42 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsig_eq]
        have hs_eq2 : 2304 * sigmaPE 1297 2 * sigmaPE 1303 1 * sigmaPE q0 f0 * sigmaPE q1 f1 = S_sig * (sigmaPE q0 f0 * sigmaPE q1 f1) := by rw [← hS_pref_eq]; ring
        rw [hs_eq2]; exact dvd_mul_of_dvd_left hg_left _
      have h2 : 42 ∣ 2 * n := by
        rw [hn_d1]; rw [show 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) = (2 * d1) * (q0 ^ f0 * q1 ^ f1) by ring]
        exact dvd_mul_of_dvd_left hg_right _
      exact Nat.dvd_sub h1 h2
    have htail_lt2 : sigmaPE q0 f0 * sigmaPE q1 f1 < 2 * (q0 ^ f0 * q1 ^ f1) := by
      have htl_0 : sigmaPE q0 f0 * (1305 - 1) < q0 ^ f0 * 1305 := sigmaPE_mul_sub_lt_of_le (b := 1305) (by decide) (by omega) f0
      have htl_1 : sigmaPE q1 f1 * (1307 - 1) < q1 ^ f1 * 1307 := sigmaPE_mul_sub_lt_of_le (b := 1307) (by decide) (by omega) f1
      have htm_0 : (sigmaPE q0 f0 * (1305 - 1)) ≤ (q0 ^ f0 * 1305) := Nat.le_of_lt htl_0
      have hpos_tr : 0 < ((q0 ^ f0 * 1305)) := Nat.mul_pos (pow_pos hq0_p.pos f0) ((by decide : 0 < 1305))
      have htm_all : (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := by
        have hlt_last : ((sigmaPE q0 f0 * (1305 - 1))) * (sigmaPE q1 f1 * (1307 - 1)) < ((q0 ^ f0 * 1305)) * (q1 ^ f1 * 1307) := by
          calc _ ≤ ((q0 ^ f0 * 1305)) * (sigmaPE q1 f1 * (1307 - 1)) := Nat.mul_le_mul_right _ htm_0
            _ < _ := Nat.mul_lt_mul_of_pos_left htl_1 hpos_tr
        calc (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1))
            = ((sigmaPE q0 f0 * (1305 - 1))) * (sigmaPE q1 f1 * (1307 - 1)) := by ac_rfl
          _ < ((q0 ^ f0 * 1305)) * (q1 ^ f1 * 1307) := hlt_last
          _ = (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := by ac_rfl
      have hc : 1305 * 1307 ≤ 2 * ((1305 - 1) * (1307 - 1)) := by norm_num
      have hfin : (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (2 * (q0 ^ f0 * q1 ^ f1)) * ((1305 - 1) * (1307 - 1)) := by
        calc (sigmaPE q0 f0 * sigmaPE q1 f1) * ((1305 - 1) * (1307 - 1)) < (q0 ^ f0 * q1 ^ f1) * (1305 * 1307) := htm_all
          _ ≤ (q0 ^ f0 * q1 ^ f1) * (2 * ((1305 - 1) * (1307 - 1))) := Nat.mul_le_mul_left _ hc
          _ = (2 * (q0 ^ f0 * q1 ^ f1)) * ((1305 - 1) * (1307 - 1)) := by ac_rfl
      exact Nat.lt_of_mul_lt_mul_right hfin
    have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
      by_cases hDel_big : 3758 ≤ Δ
      · have hkey : d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 ≤ 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) := by
          have h := Nat.mul_le_mul_left d1 (show sigmaPE q0 f0 * sigmaPE q1 f1 + 1 ≤ 2 * (q0 ^ f0 * q1 ^ f1) from htail_lt2)
          calc d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 = d1 * (sigmaPE q0 f0 * sigmaPE q1 f1 + 1) := by ring
            _ ≤ d1 * (2 * (q0 ^ f0 * q1 ^ f1)) := h
            _ = 2 * (d1 * (q0 ^ f0 * q1 ^ f1)) := by ring
        have hsplitS : (ds.sum + d1) * (sigmaPE q0 f0 * sigmaPE q1 f1) = ds.sum * (sigmaPE q0 f0 * sigmaPE q1 f1) + d1 * (sigmaPE q0 f0 * sigmaPE q1 f1) := by ring
        have hDel_hi : Δ ≤ (∑ d ∈ A2, d) - 3758 := by
          rw [hA2_sum]; dsimp only [Δ]; rw [hsig_d1', hsplitS, hn_d1]
          clear * - hkey hd1_val; omega
        obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big (by rw [← hA2_sum_raw]; exact hDel_hi)
        exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
      · obtain ⟨T, hT, hs⟩ := hA0_small Δ hΔ_pos (by omega) hΔ_dvd
        exact ⟨T, Finset.Subset.trans hT hA0_sub_n, hs⟩
    obtain ⟨T, hT, hTsum⟩ := hDel_cov
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)
end BoxClause0
end Erdos470AutoBoxes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H2_R1_H3_R1_H2_R2.H3]
  exact Erdos470AutoBoxes.BoxClause0.box
