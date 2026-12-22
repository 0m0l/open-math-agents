import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1 via Erdos470Boxes + CRT Delta in {2,22} exclusion. -/

namespace Erdos470AutoBoxes
open ArithmeticFunction

private def LIMIT : ℕ := 10 ^ 21

private def sPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sPE p e := by
  induction e with
  | zero => simp [sPE]
  | succ e ih => simp only [sPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sPE]
  | succ e ih => rw [sPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sPE p (e + 1) = 1 + p * sPE p e := by
  induction e with
  | zero => simp [sPE]
  | succ e ih =>
    change sPE p (e + 1) + p ^ (e + 2) = 1 + p * (sPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sPE]; omega
  | succ e ih =>
    simp only [sPE]
    have h1 : (sPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sML {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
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
  have h3 : (sPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sPE p e * (b - 1)) * p
        = sPE p e * ((b - 1) * p) := by ring
      _ ≤ sPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sPE p e * (p - 1)) := by ring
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
      (l.map fun ((p, e) : ℕ × ℕ) => sPE p e).prod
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

private lemma covP {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sPE, S]
    · simpa [sPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sPE p k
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
      have htot : S * sPE p (k + 1) = S + p * Sk := by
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

private lemma ppC {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def chkG (fs : List (ℕ × ℕ)) (L K_lo g : ℕ) : Bool :=
  let ds := properDivs fs
  let S := ds.sum
  let d1 := (fs.map fun (p, e) => p ^ e).prod
  let S_sig := (fs.map fun (p, e) => sPE p e).prod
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
    (h : chkG fs L K_lo g = true) :
    let ds := properDivs fs
    let d1 := (fs.map fun (p, e) => p ^ e).prod
    let S := ds.sum
    let S_sig := (fs.map fun (p, e) => sPE p e).prod
    0 < L ∧ 0 < g ∧ g = Nat.gcd S_sig (2 * d1) ∧ S + d1 = S_sig ∧
    (∀ d ∈ ds.toFinset, d ∣ d1 ∧ d < d1) ∧
    ∑ d ∈ ds.toFinset, d = S ∧
    (∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d = t) ∧
    (∀ t, 0 < t → t < L → g ∣ t → ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d = t) := by
  dsimp only
  simp only [chkG, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hasc, hall⟩, hsig⟩, hL⟩, hLU⟩, hUS⟩, hg_eq⟩, hg_pos⟩, hiv_lo⟩, hgap⟩, hsmall⟩
  set ds := properDivs fs
  set d1 := (fs.map fun (p, e) => p ^ e).prod
  set S := ds.sum
  set S_sig := (fs.map fun (p, e) => sPE p e).prod
  set lo := ds.filter (fun d => decide (d ≤ K_lo))
  set hi := ds.filter (fun d => !decide (d ≤ K_lo))
  set ivs := subsetSumIvs lo.reverse
  set U := lo.sum - L
  have hnd_ds : ds.Nodup := nodup_of_ascB hasc
  have hnd_lo : lo.Nodup := hnd_ds.filter _
  have hnd_lo_rev : lo.reverse.Nodup := List.nodup_reverse.mpr hnd_lo
  have hnd_hi : hi.Nodup := hnd_ds.filter _
  have ddv : ∀ d ∈ ds.toFinset, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact ⟨Nat.dvd_of_mod_eq_zero hmem.1, hmem.2⟩
  have dsm : ∑ d ∈ ds.toFinset, d = S := by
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
  refine ⟨hL, hg_pos, hg_eq, hsig, ddv, dsm, ?_, ?_⟩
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

private abbrev mLM := @Nat.mul_le_mul
private abbrev mP := @Nat.mul_pos
private abbrev pLR := @Nat.pow_le_pow_right
private abbrev lSP := @Nat.le_self_pow
private abbrev pP := @pow_pos
private lemma sig_ge_succ {p e : ℕ} (he : 0 < e) : p + 1 ≤ sPE p e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [sigmaPE_succ_eq]
  have := Nat.le_mul_of_pos_right p (sigmaPE_pos p k)
  omega
private lemma sig4_ge {S q0 f0 q1 f1 q2 f2 q3 f3 : ℕ} (h0 : 44 ≤ sPE q0 f0) :
    S * 44 ≤ S * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3) := by
  have h1 := mP (mP (sigmaPE_pos q1 f1) (sigmaPE_pos q2 f2)) (sigmaPE_pos q3 f3)
  calc S * 44 ≤ S * sPE q0 f0 := Nat.mul_le_mul_left S h0
    _ ≤ S * sPE q0 f0 * (sPE q1 f1 * sPE q2 f2 * sPE q3 f3) := Nat.le_mul_of_pos_right _ h1
    _ = S * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3) := by ring

private def chkG22 (fs : List (ℕ × ℕ)) (L K_lo g : ℕ) : Bool :=
  let ds := properDivs fs
  let S := ds.sum
  let d1 := (fs.map fun (p, e) => p ^ e).prod
  let S_sig := (fs.map fun (p, e) => sPE p e).prod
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
    decide (t = 2) || decide (t = 22) || decide (L ≤ t) || ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma box_cover_of_checkBoxGap22 {fs : List (ℕ × ℕ)} {L K_lo g : ℕ}
    (h : chkG22 fs L K_lo g = true) :
    let ds := properDivs fs
    let d1 := (fs.map fun (p, e) => p ^ e).prod
    let S := ds.sum
    let S_sig := (fs.map fun (p, e) => sPE p e).prod
    0 < L ∧ 0 < g ∧ g = Nat.gcd S_sig (2 * d1) ∧ S + d1 = S_sig ∧
    (∀ d ∈ ds.toFinset, d ∣ d1 ∧ d < d1) ∧
    ∑ d ∈ ds.toFinset, d = S ∧
    (∀ t, L ≤ t → t ≤ S - L → ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d = t) ∧
    (∀ t, 0 < t → t < L → g ∣ t → t ≠ 2 → t ≠ 22 → ∃ T ⊆ ds.toFinset, ∑ d ∈ T, d = t) := by
  dsimp only
  simp only [chkG22, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hasc, hall⟩, hsig⟩, hL⟩, hLU⟩, hUS⟩, hg_eq⟩, hg_pos⟩, hiv_lo⟩, hgap⟩, hsmall⟩
  set ds := properDivs fs
  set d1 := (fs.map fun (p, e) => p ^ e).prod
  set S := ds.sum
  set S_sig := (fs.map fun (p, e) => sPE p e).prod
  set lo := ds.filter (fun d => decide (d ≤ K_lo))
  set hi := ds.filter (fun d => !decide (d ≤ K_lo))
  set ivs := subsetSumIvs lo.reverse
  set U := lo.sum - L
  have hnd_ds : ds.Nodup := nodup_of_ascB hasc
  have hnd_lo : lo.Nodup := hnd_ds.filter _
  have hnd_lo_rev : lo.reverse.Nodup := List.nodup_reverse.mpr hnd_lo
  have hnd_hi : hi.Nodup := hnd_ds.filter _
  have ddv : ∀ d ∈ ds.toFinset, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact ⟨Nat.dvd_of_mod_eq_zero hmem.1, hmem.2⟩
  have dsm : ∑ d ∈ ds.toFinset, d = S := by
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
  refine ⟨hL, hg_pos, hg_eq, hsig, ddv, dsm, ?_, ?_⟩
  · intro t ht1 ht2
    obtain ⟨T, hT, hTs⟩ := hvalid_all (L, S - L) (List.mem_singleton_self _) t ht1 ht2
    exact ⟨T, hT.trans hunion_sub, hTs⟩
  · intro t ht0 htL hgt ht2 ht22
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
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hck
    rcases hck with ((h_2 | h_22) | hge) | hex
    · exact absurd h_2 ht2
    · exact absurd h_22 ht22
    · omega
    · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hex
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rw [← hlo_eq] at hlo_sub
      obtain ⟨T, hT, hTs⟩ := hvalid_lo_rev iv hiv (g * m) hcond.1 hcond.2
      exact ⟨T, hT.trans hlo_sub, hTs⟩

private def isPrimeTrial (n : ℕ) : Bool :=
  1 < n && (List.range' 2 (Nat.sqrt n + 1 - 2)).all (fun d => n % d != 0)

private lemma isPrimeTrial_sound {n : ℕ} (h : isPrimeTrial n = true) : n.Prime := by
  rw [isPrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  by_contra hnp
  have h1 : 1 < n := h.1
  have hmin_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmin_le : n.minFac ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    simpa [sq] using hmin_sq
  have hmem : n.minFac ∈ List.range' 2 (Nat.sqrt n + 1 - 2) := by
    rw [List.mem_range'_1]
    exact ⟨hmin_p.two_le, by omega⟩
  have hnd := h.2 n.minFac hmem
  simp only [bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero.mp hmin_dvd, not_true_eq_false] at hnd

private lemma isPrimeTrial_of_prime {n : ℕ} (hn : n.Prime) : isPrimeTrial n = true := by
  rw [isPrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hn.one_lt, fun d hd => ?_⟩
  rw [List.mem_range'_1] at hd
  have hdsq : d ≤ Nat.sqrt n := by omega
  have hd_lt : d < n := by
    have : d * d ≤ n := Nat.le_sqrt.mp hdsq
    nlinarith [hn.two_le]
  simp only [bne_iff_ne, ne_eq]
  intro hmod
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hn).mp hdvd with rfl | rfl <;> omega

private def smallP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private lemma smallP_props : ∀ p ∈ smallP, p.Prime ∧ p < 43 := by decide +kernel

private def candsOf (hi : ℕ) : List ℕ :=
  (List.range' 43 (hi - 43)).filter (fun q => q % 2 != 0 && q % 3 != 0 && q % 5 != 0)

private def cands384 : List ℕ := candsOf 384
private def cands958 : List ℕ := candsOf 958
private def cands2654 : List ℕ := candsOf 2654
private def cands19943 : List ℕ := candsOf 19943

private lemma mem_candsOf {q hi : ℕ} (hq : q.Prime) (h43 : 43 ≤ q) (hlt : q < hi) :
    q ∈ candsOf hi := by
  rw [candsOf, List.mem_filter, List.mem_range'_1]
  refine ⟨⟨h43, by omega⟩, ?_⟩
  have h2 : q % 2 ≠ 0 := fun h => by
    have := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
    omega
  have h3 : q % 3 ≠ 0 := fun h => by
    have := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
    omega
  have h5 : q % 5 ≠ 0 := fun h => by
    have := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
    omega
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨⟨h2, h3⟩, h5⟩

private def checkOneK (k : ℕ) : Bool :=
  if k == 0 then true
  else if smallP.any (fun p => k % p == 0) then true
  else if !cands384.any (fun q => k % q == 0) then true
  else if (cands958.filter (fun q => k % q == 0)).length < 2 then true
  else if (cands2654.filter (fun q => k % q == 0)).length < 3 then true
  else
    let fs := (cands19943.filter (fun q => k % q == 0)).filter isPrimeTrial
    if fs.length < 4 then true
    else fs.length == 4 && fs.prod == k

private def checkCRTRange (k0 H nmax : ℕ) : Bool :=
  (List.range nmax).all (fun j => checkOneK (k0 + j * H))

private lemma checkOneK_sound {k q0 f0 q1 f1 q2 f2 q3 f3 q4 f4 : ℕ}
    (hk_eq : k = q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)
    (hchk : checkOneK k = true)
    (qp0 : q0.Prime) (qp1 : q1.Prime) (qp2 : q2.Prime) (qp3 : q3.Prime) (qp4 : q4.Prime)
    (fp0 : 0 < f0) (fp1 : 0 < f1) (fp2 : 0 < f2) (fp3 : 0 < f3) (fp4 : 0 < f4)
    (h43 : 43 ≤ q0) (hq01 : q0 < q1) (hq12 : q1 < q2) (hq23 : q2 < q3) (hq34 : q3 < q4)
    (qt0 : q0 < 384) (qt1 : q1 < 958) (qt2 : q2 < 2654) (qt3 : q3 < 19943) : False := by
  have hd0 : q0 ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self q0 fp0.ne') _) _) _) _
  have hd1 : q1 ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q1 fp1.ne') _) _) _) _
  have hd2 : q2 ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q2 fp2.ne') _) _) _
  have hd3 : q3 ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self q3 fp3.ne') _) _
  have hd4 : q4 ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self q4 fp4.ne') _
  have hmem_of_dvd : ∀ {q : ℕ}, q.Prime → q ∣ k → q ∈ [q0, q1, q2, q3, q4] := by
    intro q hqp hqd
    rw [hk_eq] at hqd
    have hcases : q ∣ q0 ^ f0 ∨ q ∣ q1 ^ f1 ∨ q ∣ q2 ^ f2 ∨ q ∣ q3 ^ f3 ∨ q ∣ q4 ^ f4 := by
      rcases hqp.dvd_mul.mp hqd with h1 | h4
      · rcases hqp.dvd_mul.mp h1 with h2 | h3
        · rcases hqp.dvd_mul.mp h2 with h5 | h6
          · rcases hqp.dvd_mul.mp h5 with h0 | h1b
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1b)
          · exact Or.inr (Or.inr (Or.inl h6))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    rcases hcases with h | h | h | h | h
    · rw [((Nat.dvd_prime qp0).mp (hqp.dvd_of_dvd_pow h)).resolve_left hqp.ne_one]; simp
    · rw [((Nat.dvd_prime qp1).mp (hqp.dvd_of_dvd_pow h)).resolve_left hqp.ne_one]; simp
    · rw [((Nat.dvd_prime qp2).mp (hqp.dvd_of_dvd_pow h)).resolve_left hqp.ne_one]; simp
    · rw [((Nat.dvd_prime qp3).mp (hqp.dvd_of_dvd_pow h)).resolve_left hqp.ne_one]; simp
    · rw [((Nat.dvd_prime qp4).mp (hqp.dvd_of_dvd_pow h)).resolve_left hqp.ne_one]; simp
  unfold checkOneK at hchk
  split_ifs at hchk with h0 h1 h2 h3 h4
  · have hk_pos : 0 < k := by
      rw [hk_eq]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos qp0.pos f0) (pow_pos qp1.pos f1)) (pow_pos qp2.pos f2)) (pow_pos qp3.pos f3)) (pow_pos qp4.pos f4)
    simp at h0; omega
  · obtain ⟨p, hp_mem, hp_mod⟩ := List.any_eq_true.mp h1
    have hp_dvd : p ∣ k := Nat.dvd_of_mod_eq_zero (by simpa using hp_mod)
    obtain ⟨hp_prime, hp_lt⟩ := smallP_props p hp_mem
    have hq_in := hmem_of_dvd hp_prime hp_dvd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_in
    rcases hq_in with rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [Bool.not_eq_true', List.any_eq_false] at h2
    have hm := mem_candsOf qp0 h43 qt0
    have hne := h2 q0 hm
    simp [Nat.dvd_iff_mod_eq_zero.mp hd0] at hne
  · have hsub : [q0, q1].toFinset ⊆ (cands958.filter (fun q => k % q == 0)).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      rw [List.mem_filter]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨mem_candsOf qp0 h43 (by omega), by simp [Nat.dvd_iff_mod_eq_zero.mp hd0]⟩
      · exact ⟨mem_candsOf qp1 (by omega) qt1, by simp [Nat.dvd_iff_mod_eq_zero.mp hd1]⟩
    have hc1 : [q0, q1].toFinset.card = 2 := by
      rw [List.toFinset_card_of_nodup]
      · simp
      · simp [hq01.ne]
    have hc2 := Finset.card_le_card hsub
    have hc3 := List.toFinset_card_le (cands958.filter (fun q => k % q == 0))
    omega
  · have hsub : [q0, q1, q2].toFinset ⊆ (cands2654.filter (fun q => k % q == 0)).toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      rw [List.mem_filter]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨mem_candsOf qp0 h43 (by omega), by simp [Nat.dvd_iff_mod_eq_zero.mp hd0]⟩
      · exact ⟨mem_candsOf qp1 (by omega) (by omega), by simp [Nat.dvd_iff_mod_eq_zero.mp hd1]⟩
      · exact ⟨mem_candsOf qp2 (by omega) qt2, by simp [Nat.dvd_iff_mod_eq_zero.mp hd2]⟩
    have hc1 : [q0, q1, q2].toFinset.card = 3 := by
      rw [List.toFinset_card_of_nodup]
      · simp
      · simp [hq01.ne, hq12.ne, (lt_trans hq01 hq12).ne]
    have hc2 := Finset.card_le_card hsub
    have hc3 := List.toFinset_card_le (cands2654.filter (fun q => k % q == 0))
    omega
  · dsimp only at hchk
    split_ifs at hchk with h5
    · have hsub : [q0, q1, q2, q3].toFinset ⊆ ((cands19943.filter (fun q => k % q == 0)).filter isPrimeTrial).toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        rw [List.mem_filter, List.mem_filter]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨⟨mem_candsOf qp0 h43 (by omega), by simp [Nat.dvd_iff_mod_eq_zero.mp hd0]⟩, isPrimeTrial_of_prime qp0⟩
        · exact ⟨⟨mem_candsOf qp1 (by omega) (by omega), by simp [Nat.dvd_iff_mod_eq_zero.mp hd1]⟩, isPrimeTrial_of_prime qp1⟩
        · exact ⟨⟨mem_candsOf qp2 (by omega) (by omega), by simp [Nat.dvd_iff_mod_eq_zero.mp hd2]⟩, isPrimeTrial_of_prime qp2⟩
        · exact ⟨⟨mem_candsOf qp3 (by omega) qt3, by simp [Nat.dvd_iff_mod_eq_zero.mp hd3]⟩, isPrimeTrial_of_prime qp3⟩
      have hc1 : [q0, q1, q2, q3].toFinset.card = 4 := by
        rw [List.toFinset_card_of_nodup]
        · simp
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, by simp⟩⟩⟩ <;>
            intro x hx <;> simp at hx <;> rcases hx with rfl | rfl | rfl <;> omega
      have hc2 := Finset.card_le_card hsub
      have hc3 := List.toFinset_card_le ((cands19943.filter (fun q => k % q == 0)).filter isPrimeTrial)
      omega
    · simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      set fs := (cands19943.filter (fun q => k % q == 0)).filter isPrimeTrial
      rcases hchk with ⟨hlen, hprod⟩
      have hmem_fs : ∀ {q : ℕ}, q.Prime → q ∣ fs.prod → q ∈ fs := by
        intro q hqp hqd
        have hdvd_elem := (Prime.dvd_prod_iff (Nat.prime_iff.mp hqp)).mp hqd
        obtain ⟨p, hp_mem, hqp_dvd⟩ := hdvd_elem
        have hp_trial : isPrimeTrial p = true := (List.mem_filter.mp hp_mem).2
        have hp_prime := isPrimeTrial_sound hp_trial
        rw [((Nat.dvd_prime hp_prime).mp hqp_dvd).resolve_left hqp.ne_one]
        exact hp_mem
      have hsub : [q0, q1, q2, q3, q4].toFinset ⊆ fs.toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact hmem_fs qp0 (hprod ▸ hd0)
        · exact hmem_fs qp1 (hprod ▸ hd1)
        · exact hmem_fs qp2 (hprod ▸ hd2)
        · exact hmem_fs qp3 (hprod ▸ hd3)
        · exact hmem_fs qp4 (hprod ▸ hd4)
      have hc1 : [q0, q1, q2, q3, q4].toFinset.card = 5 := by
        rw [List.toFinset_card_of_nodup]
        · simp
        · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, by simp⟩⟩⟩⟩ <;>
            intro x hx <;> simp at hx <;> rcases hx with rfl | rfl | rfl | rfl <;> omega
      have hc2 := Finset.card_le_card hsub
      have hc3 := List.toFinset_card_le fs
      omega

private lemma crt_no_delta_2_22
    {n q0 f0 q1 f1 q2 f2 q3 f3 q4 f4 : ℕ}
    (N0 S0 H k0_2 k0_22 nmax : ℕ)
    (hH_pos : 0 < H)
    (hS0 : S0 = 2 * H)
    (hcop : Nat.Coprime H N0)
    (hk0_2_lt : k0_2 < H) (hk0_22_lt : k0_22 < H)
    (hmod_2 : (N0 * k0_2 + 1) % H = 0)
    (hmod_22 : (N0 * k0_22 + 11) % H = 0)
    (hlim : 10 ^ 21 ≤ nmax * (N0 * H))
    (hcrt2 : checkCRTRange k0_2 H nmax = true)
    (hcrt22 : checkCRTRange k0_22 H nmax = true)
    (hn_eq : n = N0 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4))
    (hsig_eq : ∑ d ∈ n.divisors, d = S0 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4))
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hn_lt : n < 10 ^ 21)
    (qp0 : q0.Prime) (qp1 : q1.Prime) (qp2 : q2.Prime) (qp3 : q3.Prime) (qp4 : q4.Prime)
    (fp0 : 0 < f0) (fp1 : 0 < f1) (fp2 : 0 < f2) (fp3 : 0 < f3) (fp4 : 0 < f4)
    (h43 : 43 ≤ q0) (hq01 : q0 < q1) (hq12 : q1 < q2) (hq23 : q2 < q3) (hq34 : q3 < q4)
    (qt0 : q0 < 384) (qt1 : q1 < 958) (qt2 : q2 < 2654) (qt3 : q3 < 19943) :
    (∑ d ∈ n.divisors, d) - 2 * n ≠ 2 ∧ (∑ d ∈ n.divisors, d) - 2 * n ≠ 22 := by
  set k := q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
  set M := sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4
  have hstep : ∀ (δ k0 : ℕ), k0 < H → (N0 * k0 + δ) % H = 0 → checkCRTRange k0 H nmax = true →
      (∑ d ∈ n.divisors, d) - 2 * n = 2 * δ → False := by
    intro δ k0 hk0_lt hmod_k0 hcrt hdelta
    have hmul2 : 2 * (H * M) = 2 * (N0 * k + δ) := by
      have hsig_ge : 2 * n ≤ ∑ d ∈ n.divisors, d := Nat.le_of_lt hAb_div
      calc 2 * (H * M) = S0 * M := by rw [hS0]; ring
        _ = ∑ d ∈ n.divisors, d := hsig_eq.symm
        _ = 2 * n + 2 * δ := by omega
        _ = 2 * (N0 * k + δ) := by rw [hn_eq]; ring
    have heq_mul : H * M = N0 * k + δ := Nat.eq_of_mul_eq_mul_left (by decide) hmul2
    set r := k % H
    set j := k / H
    have hr_lt : r < H := Nat.mod_lt k hH_pos
    have hk_div : k = r + H * j := (Nat.mod_add_div k H).symm
    have hdvd_r : H ∣ N0 * r + δ := by
      have hdvd_full : H ∣ N0 * k + δ := ⟨M, heq_mul.symm⟩
      rw [hk_div, show N0 * (r + H * j) + δ = (N0 * r + δ) + H * (N0 * j) by ring] at hdvd_full
      exact (Nat.dvd_add_left (dvd_mul_right H _)).mp hdvd_full
    have hdvd_k0 : H ∣ N0 * k0 + δ := Nat.dvd_of_mod_eq_zero hmod_k0
    have hr_eq : r = k0 := by
      by_cases hle : k0 ≤ r
      · have hsub : H ∣ N0 * (r - k0) := by
          have : N0 * r + δ - (N0 * k0 + δ) = N0 * (r - k0) := by
            rw [Nat.mul_sub_left_distrib]
            have : N0 * k0 ≤ N0 * r := Nat.mul_le_mul_left N0 hle
            omega
          rw [← this]
          exact Nat.dvd_sub hdvd_r hdvd_k0
        have hdvd_diff : H ∣ r - k0 := hcop.dvd_of_dvd_mul_left hsub
        have hzero := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
        omega
      · have hlt : r ≤ k0 := by omega
        have hsub : H ∣ N0 * (k0 - r) := by
          have : N0 * k0 + δ - (N0 * r + δ) = N0 * (k0 - r) := by
            rw [Nat.mul_sub_left_distrib]
            have : N0 * r ≤ N0 * k0 := Nat.mul_le_mul_left N0 hlt
            omega
          rw [← this]
          exact Nat.dvd_sub hdvd_k0 hdvd_r
        have hdvd_diff : H ∣ k0 - r := hcop.dvd_of_dvd_mul_left hsub
        have hzero := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
        omega
    have hk_cand : k = k0 + j * H := by rw [hk_div, hr_eq]; ring
    have hj_lt : j < nmax := by
      by_contra hge
      have hge' : nmax ≤ j := by omega
      have h1 : 10 ^ 21 ≤ j * (N0 * H) := le_trans hlim (Nat.mul_le_mul_right _ hge')
      have h2 : j * (N0 * H) = N0 * (j * H) := by ring
      have h3 : N0 * (j * H) ≤ N0 * k := Nat.mul_le_mul_left N0 (by rw [hk_cand]; omega)
      omega
    have hchk := List.all_eq_true.mp hcrt j (List.mem_range.mpr hj_lt)
    exact checkOneK_sound hk_cand.symm hchk qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 h43 hq01 hq12 hq23 hq34 qt0 qt1 qt2 qt3
  exact ⟨hstep 1 k0_2 hk0_2_lt hmod_2 hcrt2, hstep 11 k0_22 hk0_22_lt hmod_22 hcrt22⟩

private lemma crt_e1_2_d2 : checkCRTRange 817176880 1109227771 796 = true := by decide +kernel
private lemma crt_e1_2_d22 : checkCRTRange 115123512 1109227771 796 = true := by decide +kernel
private lemma crt_e1_4_d2 : checkCRTRange 24714794057 27945383521 2 = true := by decide +kernel
private lemma crt_e1_4_d22 : checkCRTRange 20354282938 27945383521 2 = true := by decide +kernel
private lemma crt_e1_6_d2 : checkCRTRange 137885905105 698849277271 1 = true := by decide +kernel
private lemma crt_e1_6_d22 : checkCRTRange 119046401613 698849277271 1 = true := by decide +kernel

namespace BoxClause0
private def chk_0 : PLift (chkG [(3, 6), (5, 2), (37, 1), (41, 1)] 23 27 6 = true) := ⟨by decide +kernel⟩
private def chk_1 : PLift (chkG22 [(3, 6), (5, 2), (37, 1), (41, 2)] 23 27 2 = true) := ⟨by decide +kernel⟩
private def chk_2 : PLift (chkG [(3, 6), (5, 2), (37, 1), (41, 3)] 23 27 6 = true) := ⟨by decide +kernel⟩
private def chk_3 : PLift (chkG [(3, 6), (5, 2), (37, 1), (41, 4)] 23 27 10 = true) := ⟨by decide +kernel⟩
private def chk_4 : PLift (chkG [(3, 6), (5, 2), (37, 2), (41, 1)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_5 : PLift (chkG [(3, 6), (5, 2), (37, 2), (41, 2)] 23 27 3 = true) := ⟨by decide +kernel⟩
private def chk_6 : PLift (chkG [(3, 6), (5, 2), (37, 2), (41, 3)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_7 : PLift (chkG [(3, 6), (5, 2), (37, 3), (41, 1)] 23 27 30 = true) := ⟨by decide +kernel⟩
private def chk_8 : PLift (chkG [(3, 6), (5, 2), (37, 3), (41, 2)] 23 27 10 = true) := ⟨by decide +kernel⟩
private def chk_9 : PLift (chkG [(3, 6), (5, 2), (37, 4), (41, 1)] 23 27 246 = true) := ⟨by decide +kernel⟩
private def chk_10 : PLift (chkG [(3, 6), (5, 3), (37, 1), (41, 1)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_11 : PLift (chkG [(3, 6), (5, 3), (37, 1), (41, 2)] 23 27 6 = true) := ⟨by decide +kernel⟩
private def chk_12 : PLift (chkG [(3, 6), (5, 3), (37, 1), (41, 3)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_13 : PLift (chkG [(3, 6), (5, 3), (37, 2), (41, 1)] 23 27 54 = true) := ⟨by decide +kernel⟩
private def chk_14 : PLift (chkG [(3, 6), (5, 3), (37, 2), (41, 2)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_15 : PLift (chkG [(3, 6), (5, 3), (37, 3), (41, 1)] 23 27 90 = true) := ⟨by decide +kernel⟩
private def chk_16 : PLift (chkG [(3, 6), (5, 4), (37, 1), (41, 1)] 23 27 6 = true) := ⟨by decide +kernel⟩
private def chk_17 : PLift (chkG22 [(3, 6), (5, 4), (37, 1), (41, 2)] 23 27 2 = true) := ⟨by decide +kernel⟩
private def chk_18 : PLift (chkG [(3, 6), (5, 4), (37, 1), (41, 3)] 23 27 6 = true) := ⟨by decide +kernel⟩
private def chk_19 : PLift (chkG [(3, 6), (5, 4), (37, 2), (41, 1)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_20 : PLift (chkG [(3, 6), (5, 4), (37, 2), (41, 2)] 23 27 3 = true) := ⟨by decide +kernel⟩
private def chk_21 : PLift (chkG [(3, 6), (5, 4), (37, 3), (41, 1)] 23 27 30 = true) := ⟨by decide +kernel⟩
private def chk_22 : PLift (chkG [(3, 6), (5, 5), (37, 1), (41, 1)] 23 27 54 = true) := ⟨by decide +kernel⟩
private def chk_23 : PLift (chkG [(3, 6), (5, 5), (37, 1), (41, 2)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_24 : PLift (chkG [(3, 6), (5, 5), (37, 2), (41, 1)] 23 27 162 = true) := ⟨by decide +kernel⟩
private def chk_25 : PLift (chkG [(3, 6), (5, 6), (37, 1), (41, 1)] 23 27 6 = true) := ⟨by decide +kernel⟩
private def chk_26 : PLift (chkG22 [(3, 6), (5, 6), (37, 1), (41, 2)] 23 27 2 = true) := ⟨by decide +kernel⟩
private def chk_27 : PLift (chkG [(3, 6), (5, 6), (37, 2), (41, 1)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_28 : PLift (chkG [(3, 6), (5, 7), (37, 1), (41, 1)] 23 27 18 = true) := ⟨by decide +kernel⟩
private def chk_29 : PLift (chkG [(3, 6), (5, 7), (37, 1), (41, 2)] 23 27 6 = true) := ⟨by decide +kernel⟩
private def chk_30 : PLift (chkG [(3, 6), (5, 7), (37, 2), (41, 1)] 23 27 54 = true) := ⟨by decide +kernel⟩
private def chk_31 : PLift (chkG [(3, 6), (5, 8), (37, 1), (41, 1)] 23 27 6 = true) := ⟨by decide +kernel⟩
private def chk_32 : PLift (chkG [(3, 6), (5, 9), (37, 1), (41, 1)] 23 27 18 = true) := ⟨by decide +kernel⟩
private lemma box_clause {n e1' e2' e3' q0 f0 q1 f1 q2 f2 q3 f3 q4 f4 g : ℕ}
    (hchk : chkG [(3, 6), (5, e1'), (37, e2'), (41, e3')] 23 27 g = true)
    (hS0_big : 26429943 ≤ ([(3, 6), (5, e1'), (37, e2'), (41, e3')].map fun (p, e) => sPE p e).prod -
        ([(3, 6), (5, e1'), (37, e2'), (41, e3')].map fun (p, e) => p ^ e).prod)
    (hn_eq : n = 729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)
    (hsig_eq : ∑ d ∈ n.divisors, d = 1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' * sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4)
    (hn_pos : 0 < n) (hAb_div : 2 * n < ∑ d ∈ n.divisors, d) (hw : n.Weird)
    (qp0 : q0.Prime) (qp1 : q1.Prime) (qp2 : q2.Prime) (qp3 : q3.Prime) (qp4 : q4.Prime)
    (fp0 : 0 < f0) (_fp1 : 0 < f1) (_fp2 : 0 < f2) (_fp3 : 0 < f3) (_fp4 : 0 < f4)
    (ql0 : 43 ≤ q0) (ql1 : q0 + 2 ≤ q1) (ql2 : q1 + 2 ≤ q2) (ql3 : q2 + 2 ≤ q3) (ql4 : q3 + 2 ≤ q4)
    (qt0 : q0 < 384) (qt1 : q1 < 958) (qt2 : q2 < 2654) (qt3 : q3 < 19943) (qt4 : q4 < 8116560) : False := by
  have h51 : 45 ≤ q1 := by omega
  have h53 : 47 ≤ q2 := by omega
  have h55 : 49 ≤ q3 := by omega
  have h57 : 51 ≤ q4 := by omega
  obtain ⟨hlp, hg_pos, hg_eq, ssg, ddv, dsm, cv0, as0⟩ := box_cover_of_checkBoxGap hchk
  set ds := properDivs [(3, 6), (5, e1'), (37, e2'), (41, e3')]
  set A0 := ds.toFinset
  set d1 := ([(3, 6), (5, e1'), (37, e2'), (41, e3')].map fun (p, e) => p ^ e).prod
  set S_sig := ([(3, 6), (5, e1'), (37, e2'), (41, e3')].map fun (p, e) => sPE p e).prod
  have hsig_ex_0 : sPE 3 6 = 1093 := by decide
  have hd1_prod : d1 = 729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' := by
    dsimp only [d1]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; ring
  have hS_pref_eq : 1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' = S_sig := by
    dsimp only [S_sig]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hsig_ex_0]; ring
  have sv0 : 26429943 ≤ ds.sum := by clear * - ssg hS0_big; omega
  have nd1p : n = d1 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by rw [hn_eq, hd1_prod]; ring
  have hq_pos : 0 < q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
    mP (mP (mP (mP (pP qp0.pos f0) (pP qp1.pos f1)) (pP qp2.pos f2)) (pP qp3.pos f3)) (pP qp4.pos f4)
  have dlN : d1 ≤ n := by rw [nd1p]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have ddn : d1 ∣ n := by rw [nd1p]; exact dvd_mul_right d1 _
  have az0 : A0 ⊆ n.properDivisors := by
    intro d hd; obtain ⟨hd_dvd, hd_lt⟩ := ddv d hd
    rw [Nat.mem_properDivisors]; exact ⟨dvd_trans hd_dvd ddn, lt_of_lt_of_le hd_lt dlN⟩
  have ndd : ∀ p, p.Prime → 42 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    have hle : p ≤ 41 := by
      have hle_list : ∀ x ∈ [(3, 6), (5, e1'), (37, e2'), (41, e3')], 0 < x.1 ∧ x.1 ≤ 41 := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num
      obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hd
      obtain ⟨⟨q, k⟩, hmem, rfl⟩ := List.mem_map.mp hz
      have hq := hle_list (q, k) hmem
      exact le_trans (Nat.le_of_dvd hq.1 (hp.dvd_of_dvd_pow hdz)) hq.2
    omega
  have nd0 : ∀ d ∈ A0, ¬ q0 ∣ d := fun d hd hdiv => ndd q0 qp0 (by omega) (dvd_trans hdiv (ddv d hd).1)
  have sg0 : 26429943 ≤ ∑ d ∈ A0, d := by rw [dsm]; exact sv0
  have st0 : 2 * 23 + q0 * 23 ≤ (∑ d ∈ A0, d) + 1 := by clear * - qt0 sg0; omega
  obtain ⟨A1, ae1, ar1, cv1⟩ := covP hlp (by clear * - ql0; omega) nd0 st0
    (fun t ht1 ht2 => cv0 t ht1 (by rw [← dsm]; exact ht2)) f0
  have au1 : ∑ d ∈ A1, d = ds.sum * sPE q0 f0 := by rw [ar1, dsm]
  have nd1 : ∀ d ∈ A1, ¬ q1 ∣ d := by
    intro d hd hdiv
    obtain ⟨x_0, mx0, j_0, _, rfl⟩ := ae1 d hd
    have hnq0 : ¬ q1 ∣ x_0 := fun h => ndd q1 qp1 (by clear * - h51; omega) (dvd_trans h (ddv x_0 mx0).1)
    have hnq_1 : ¬ q1 ∣ q0 ^ j_0 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp1 qp0).mp (qp1.dvd_of_dvd_pow h)
      clear * - hpe ql1; omega
    rcases qp1.dvd_mul.mp hdiv with h1 | h2; exact hnq0 h1; exact hnq_1 h2
  have sg1 : 26429943 ≤ ∑ d ∈ A1, d := by rw [au1]; exact Nat.le_trans sv0 (Nat.le_mul_of_pos_right _ (sigmaPE_pos q0 f0))
  have st1 : 2 * 23 + q1 * 23 ≤ (∑ d ∈ A1, d) + 1 := by clear * - qt1 sg1; omega
  obtain ⟨A2, ae2, ar2, cv2⟩ := covP hlp (by clear * - h51; omega) nd1 st1
    (fun t ht1 ht2 => cv1 t ht1 (by rw [← ar1]; exact ht2)) f1
  have au2 : ∑ d ∈ A2, d = ds.sum * (sPE q0 f0 * sPE q1 f1) := by rw [ar2, au1]; ring
  have nd2 : ∀ d ∈ A2, ¬ q2 ∣ d := by
    intro d hd hdiv
    obtain ⟨x_1, mx1, j_1, _, rfl⟩ := ae2 d hd
    obtain ⟨x_0, mx0, j_0, _, rfl⟩ := ae1 x_1 mx1
    have hnq0 : ¬ q2 ∣ x_0 := fun h => ndd q2 qp2 (by clear * - h53; omega) (dvd_trans h (ddv x_0 mx0).1)
    have hnq_1 : ¬ q2 ∣ q0 ^ j_0 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp2 qp0).mp (qp2.dvd_of_dvd_pow h)
      clear * - hpe ql1 ql2; omega
    have hnq_2 : ¬ q2 ∣ q1 ^ j_1 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp2 qp1).mp (qp2.dvd_of_dvd_pow h)
      clear * - hpe ql2; omega
    rcases qp2.dvd_mul.mp hdiv with h1 | h2
    · rcases qp2.dvd_mul.mp h1 with h3 | h4; exact hnq0 h3; exact hnq_1 h4
    · exact hnq_2 h2
  have sg2 : 26429943 ≤ ∑ d ∈ A2, d := by
    rw [au2]; exact Nat.le_trans sv0 (Nat.le_mul_of_pos_right _ (mP (sigmaPE_pos q0 f0) (sigmaPE_pos q1 f1)))
  have st2 : 2 * 23 + q2 * 23 ≤ (∑ d ∈ A2, d) + 1 := by clear * - qt2 sg2; omega
  obtain ⟨A3, ae3, ar3, cv3⟩ := covP hlp (by clear * - h53; omega) nd2 st2
    (fun t ht1 ht2 => cv2 t ht1 (by rw [← ar2]; exact ht2)) f2
  have au3 : ∑ d ∈ A3, d = ds.sum * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2) := by rw [ar3, au2]; ring
  have nd3 : ∀ d ∈ A3, ¬ q3 ∣ d := by
    intro d hd hdiv
    obtain ⟨x_2, mx2, j_2, _, rfl⟩ := ae3 d hd
    obtain ⟨x_1, mx1, j_1, _, rfl⟩ := ae2 x_2 mx2
    obtain ⟨x_0, mx0, j_0, _, rfl⟩ := ae1 x_1 mx1
    have hnq0 : ¬ q3 ∣ x_0 := fun h => ndd q3 qp3 (by clear * - h55; omega) (dvd_trans h (ddv x_0 mx0).1)
    have hnq_1 : ¬ q3 ∣ q0 ^ j_0 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp3 qp0).mp (qp3.dvd_of_dvd_pow h)
      clear * - hpe ql1 ql2 ql3; omega
    have hnq_2 : ¬ q3 ∣ q1 ^ j_1 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp3 qp1).mp (qp3.dvd_of_dvd_pow h)
      clear * - hpe ql2 ql3; omega
    have hnq_3 : ¬ q3 ∣ q2 ^ j_2 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp3 qp2).mp (qp3.dvd_of_dvd_pow h)
      clear * - hpe ql3; omega
    rcases qp3.dvd_mul.mp hdiv with h1 | h2
    · rcases qp3.dvd_mul.mp h1 with h3 | h4
      · rcases qp3.dvd_mul.mp h3 with h5 | h6; exact hnq0 h5; exact hnq_1 h6
      · exact hnq_2 h4
    · exact hnq_3 h2
  have sg3 : 26429943 ≤ ∑ d ∈ A3, d := by
    rw [au3]; exact Nat.le_trans sv0 (Nat.le_mul_of_pos_right _ (mP (mP (sigmaPE_pos q0 f0) (sigmaPE_pos q1 f1)) (sigmaPE_pos q2 f2)))
  have st3 : 2 * 23 + q3 * 23 ≤ (∑ d ∈ A3, d) + 1 := by clear * - qt3 sg3; omega
  obtain ⟨A4, ae4, ar4, cv4⟩ := covP hlp (by clear * - h55; omega) nd3 st3
    (fun t ht1 ht2 => cv3 t ht1 (by rw [← ar3]; exact ht2)) f3
  have au4 : ∑ d ∈ A4, d = ds.sum * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3) := by rw [ar4, au3]; ring
  have nd4 : ∀ d ∈ A4, ¬ q4 ∣ d := by
    intro d hd hdiv
    obtain ⟨x_3, mx3, j_3, _, rfl⟩ := ae4 d hd
    obtain ⟨x_2, mx2, j_2, _, rfl⟩ := ae3 x_3 mx3
    obtain ⟨x_1, mx1, j_1, _, rfl⟩ := ae2 x_2 mx2
    obtain ⟨x_0, mx0, j_0, _, rfl⟩ := ae1 x_1 mx1
    have hnq0 : ¬ q4 ∣ x_0 := fun h => ndd q4 qp4 (by clear * - h57; omega) (dvd_trans h (ddv x_0 mx0).1)
    have hnq_1 : ¬ q4 ∣ q0 ^ j_0 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp4 qp0).mp (qp4.dvd_of_dvd_pow h)
      clear * - hpe ql1 ql2 ql3 ql4; omega
    have hnq_2 : ¬ q4 ∣ q1 ^ j_1 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp4 qp1).mp (qp4.dvd_of_dvd_pow h)
      clear * - hpe ql2 ql3 ql4; omega
    have hnq_3 : ¬ q4 ∣ q2 ^ j_2 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp4 qp2).mp (qp4.dvd_of_dvd_pow h)
      clear * - hpe ql3 ql4; omega
    have hnq_4 : ¬ q4 ∣ q3 ^ j_3 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp4 qp3).mp (qp4.dvd_of_dvd_pow h)
      clear * - hpe ql4; omega
    rcases qp4.dvd_mul.mp hdiv with h1 | h2
    · rcases qp4.dvd_mul.mp h1 with h3 | h4
      · rcases qp4.dvd_mul.mp h3 with h5 | h6
        · rcases qp4.dvd_mul.mp h5 with h7 | h8; exact hnq0 h7; exact hnq_1 h8
        · exact hnq_2 h6
      · exact hnq_3 h4
    · exact hnq_4 h2
  have sg4 : 26429943 * 44 ≤ ∑ d ∈ A4, d := by
    rw [au4]
    exact Nat.le_trans (Nat.mul_le_mul_right 44 sv0) (sig4_ge (le_trans (by omega) (sig_ge_succ fp0)))
  have st4 : 2 * 23 + q4 * 23 ≤ (∑ d ∈ A4, d) + 1 := by clear * - qt4 sg4; omega
  obtain ⟨A5, ae5, ar5, cv5⟩ := covP hlp (by clear * - ql4; omega) nd4 st4
    (fun t ht1 ht2 => cv4 t ht1 (by rw [← ar4]; exact ht2)) f4
  have au5 : ∑ d ∈ A5, d = ds.sum * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by rw [ar5, au4]; ring
  have az5 : A5 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨y_4, hy_4_mem, k_4, hk_4, rfl⟩ := ae5 d hd
    obtain ⟨y_3, hy_3_mem, k_3, hk_3, rfl⟩ := ae4 y_4 hy_4_mem
    obtain ⟨y_2, hy_2_mem, k_2, hk_2, rfl⟩ := ae3 y_3 hy_3_mem
    obtain ⟨y_1, hy_1_mem, k_1, hk_1, rfl⟩ := ae2 y_2 hy_2_mem
    obtain ⟨y_0, hy_0_mem, k_0, hk_0, rfl⟩ := ae1 y_1 hy_1_mem
    obtain ⟨hx_dvd, hx_lt⟩ := ddv y_0 hy_0_mem
    rw [Nat.mem_properDivisors]
    have nd1p' : n = d1 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by rw [nd1p]; ring
    refine ⟨?_, ?_⟩
    · rw [nd1p']
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow q0 hk_0)) (Nat.pow_dvd_pow q1 hk_1)) (Nat.pow_dvd_pow q2 hk_2)) (Nat.pow_dvd_pow q3 hk_3)) (Nat.pow_dvd_pow q4 hk_4)
    · rw [nd1p']
      have hlt_0 : y_0 * q0 ^ k_0 < d1 * q0 ^ f0 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pP qp0.pos k_0)) (Nat.mul_le_mul_left d1 (pLR qp0.pos hk_0))
      have hlt_1 : y_0 * q0 ^ k_0 * q1 ^ k_1 < d1 * q0 ^ f0 * q1 ^ f1 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_0 (pP qp1.pos k_1)) (Nat.mul_le_mul_left _ (pLR qp1.pos hk_1))
      have hlt_2 : y_0 * q0 ^ k_0 * q1 ^ k_1 * q2 ^ k_2 < d1 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_1 (pP qp2.pos k_2)) (Nat.mul_le_mul_left _ (pLR qp2.pos hk_2))
      have hlt_3 : y_0 * q0 ^ k_0 * q1 ^ k_1 * q2 ^ k_2 * q3 ^ k_3 < d1 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_2 (pP qp3.pos k_3)) (Nat.mul_le_mul_left _ (pLR qp3.pos hk_3))
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_3 (pP qp4.pos k_4)) (Nat.mul_le_mul_left _ (pLR qp4.pos hk_4))
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hsig_d1' : ∑ d ∈ n.divisors, d = (ds.sum + d1) * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by
    rw [hsig_eq]; dsimp only [ds, d1]; rw [ssg, ← hS_pref_eq]; ring
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have hΔ_dvd : g ∣ Δ := by
    have hg_left : g ∣ S_sig := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
    have hg_right : g ∣ 2 * d1 := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
    have h1 : g ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      have hs_eq2 : 1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' * sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 = S_sig * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by rw [← hS_pref_eq]; ring
      rw [hs_eq2]; exact dvd_mul_of_dvd_left hg_left _
    have h2 : g ∣ 2 * n := by
      rw [nd1p]; rw [show 2 * (d1 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) = (2 * d1) * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) by ring]
      exact dvd_mul_of_dvd_left hg_right _
    exact Nat.dvd_sub h1 h2
  have tl2 : sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 < 2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
    have htl_0 : sPE q0 f0 * (43 - 1) < q0 ^ f0 * 43 := sML (b := 43) (by decide) (by omega) f0
    have htl_1 : sPE q1 f1 * (45 - 1) < q1 ^ f1 * 45 := sML (b := 45) (by decide) (by omega) f1
    have htl_2 : sPE q2 f2 * (47 - 1) < q2 ^ f2 * 47 := sML (b := 47) (by decide) (by omega) f2
    have htl_3 : sPE q3 f3 * (49 - 1) < q3 ^ f3 * 49 := sML (b := 49) (by decide) (by omega) f3
    have htl_4 : sPE q4 f4 * (51 - 1) < q4 ^ f4 * 51 := sML (b := 51) (by decide) (by omega) f4
    have htm_3 := mLM (mLM (mLM (Nat.le_of_lt htl_0) (Nat.le_of_lt htl_1)) (Nat.le_of_lt htl_2)) (Nat.le_of_lt htl_3)
    have pt : 0 < ((q0 ^ f0 * 43) * (q1 ^ f1 * 45) * (q2 ^ f2 * 47) * (q3 ^ f3 * 49)) := mP (mP (mP (mP (pP qp0.pos f0) ((by decide : 0 < 43))) (mP (pP qp1.pos f1) ((by decide : 0 < 45)))) (mP (pP qp2.pos f2) ((by decide : 0 < 47)))) (mP (pP qp3.pos f3) ((by decide : 0 < 49)))
    have htm_all : (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) < (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (43 * 45 * 47 * 49 * 51) := by
      have ll : ((sPE q0 f0 * (43 - 1)) * (sPE q1 f1 * (45 - 1)) * (sPE q2 f2 * (47 - 1)) * (sPE q3 f3 * (49 - 1))) * (sPE q4 f4 * (51 - 1)) < ((q0 ^ f0 * 43) * (q1 ^ f1 * 45) * (q2 ^ f2 * 47) * (q3 ^ f3 * 49)) * (q4 ^ f4 * 51) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ htm_3) (Nat.mul_lt_mul_of_pos_left htl_4 pt)
      calc (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1))
          = ((sPE q0 f0 * (43 - 1)) * (sPE q1 f1 * (45 - 1)) * (sPE q2 f2 * (47 - 1)) * (sPE q3 f3 * (49 - 1))) * (sPE q4 f4 * (51 - 1)) := by ac_rfl
        _ < ((q0 ^ f0 * 43) * (q1 ^ f1 * 45) * (q2 ^ f2 * 47) * (q3 ^ f3 * 49)) * (q4 ^ f4 * 51) := ll
        _ = (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (43 * 45 * 47 * 49 * 51) := by ac_rfl
    have hc : 43 * 45 * 47 * 49 * 51 ≤ 2 * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) := by norm_num
    have hfin : (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) < (2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) := by
      calc (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) < (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (43 * 45 * 47 * 49 * 51) := htm_all
        _ ≤ (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (2 * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1))) := Nat.mul_le_mul_left _ hc
        _ = (2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right hfin
  have dc : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases db : 23 ≤ Δ
    · have hkey : d1 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) + d1 ≤ 2 * (d1 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := by
        have h := Nat.mul_le_mul_left d1 (show sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 + 1 ≤ 2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) from tl2)
        calc d1 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) + d1 = d1 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 + 1) := by ring
          _ ≤ d1 * (2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := h
          _ = 2 * (d1 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := by ring
      have sps : (ds.sum + d1) * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) = ds.sum * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) + d1 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by ring
      have hd1_23 : 23 ≤ d1 := by
        rw [hd1_prod]
        exact le_trans (by norm_num) (mLM (mLM (Nat.mul_le_mul_left 729 (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide)))
      have dh : Δ ≤ (∑ d ∈ A5, d) - 23 := by
        rw [au5]; dsimp only [Δ]; rw [hsig_d1', sps, nd1p]
        clear * - hkey hd1_23; omega
      obtain ⟨T, hT, hs⟩ := cv5 Δ db (by rw [← ar5]; exact dh)
      exact ⟨T, Finset.Subset.trans hT az5, hs⟩
    · obtain ⟨T, hT, hs⟩ := as0 Δ hΔ_pos (by omega) hΔ_dvd
      exact ⟨T, Finset.Subset.trans hT az0, hs⟩
  obtain ⟨T, hT, hTsum⟩ := dc
  exact hw.2 (ppC hn_pos hAb_div hT hTsum)

private lemma box_clause22 {n e1' e2' e3' q0 f0 q1 f1 q2 f2 q3 f3 q4 f4 g : ℕ}
    (hchk : chkG22 [(3, 6), (5, e1'), (37, e2'), (41, e3')] 23 27 g = true)
    (hS0_big : 26429943 ≤ ([(3, 6), (5, e1'), (37, e2'), (41, e3')].map fun (p, e) => sPE p e).prod -
        ([(3, 6), (5, e1'), (37, e2'), (41, e3')].map fun (p, e) => p ^ e).prod)
    (hn_eq : n = 729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)
    (hsig_eq : ∑ d ∈ n.divisors, d = 1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' * sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4)
    (hn_pos : 0 < n) (hAb_div : 2 * n < ∑ d ∈ n.divisors, d) (hw : n.Weird)
    (qp0 : q0.Prime) (qp1 : q1.Prime) (qp2 : q2.Prime) (qp3 : q3.Prime) (qp4 : q4.Prime)
    (fp0 : 0 < f0) (_fp1 : 0 < f1) (_fp2 : 0 < f2) (_fp3 : 0 < f3) (_fp4 : 0 < f4)
    (ql0 : 43 ≤ q0) (ql1 : q0 + 2 ≤ q1) (ql2 : q1 + 2 ≤ q2) (ql3 : q2 + 2 ≤ q3) (ql4 : q3 + 2 ≤ q4)
    (qt0 : q0 < 384) (qt1 : q1 < 958) (qt2 : q2 < 2654) (qt3 : q3 < 19943) (qt4 : q4 < 8116560)
    (hΔ_ne22 : (∑ d ∈ n.divisors, d) - 2 * n ≠ 2 ∧ (∑ d ∈ n.divisors, d) - 2 * n ≠ 22) : False := by
  have h51 : 45 ≤ q1 := by omega
  have h53 : 47 ≤ q2 := by omega
  have h55 : 49 ≤ q3 := by omega
  have h57 : 51 ≤ q4 := by omega
  obtain ⟨hlp, hg_pos, hg_eq, ssg, ddv, dsm, cv0, as0⟩ := box_cover_of_checkBoxGap22 hchk
  set ds := properDivs [(3, 6), (5, e1'), (37, e2'), (41, e3')]
  set A0 := ds.toFinset
  set d1 := ([(3, 6), (5, e1'), (37, e2'), (41, e3')].map fun (p, e) => p ^ e).prod
  set S_sig := ([(3, 6), (5, e1'), (37, e2'), (41, e3')].map fun (p, e) => sPE p e).prod
  have hsig_ex_0 : sPE 3 6 = 1093 := by decide
  have hd1_prod : d1 = 729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' := by
    dsimp only [d1]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show (3 : ℕ) ^ 6 = 729 by norm_num]; ring
  have hS_pref_eq : 1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' = S_sig := by
    dsimp only [S_sig]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hsig_ex_0]; ring
  have sv0 : 26429943 ≤ ds.sum := by clear * - ssg hS0_big; omega
  have nd1p : n = d1 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by rw [hn_eq, hd1_prod]; ring
  have hq_pos : 0 < q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
    mP (mP (mP (mP (pP qp0.pos f0) (pP qp1.pos f1)) (pP qp2.pos f2)) (pP qp3.pos f3)) (pP qp4.pos f4)
  have dlN : d1 ≤ n := by rw [nd1p]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have ddn : d1 ∣ n := by rw [nd1p]; exact dvd_mul_right d1 _
  have az0 : A0 ⊆ n.properDivisors := by
    intro d hd; obtain ⟨hd_dvd, hd_lt⟩ := ddv d hd
    rw [Nat.mem_properDivisors]; exact ⟨dvd_trans hd_dvd ddn, lt_of_lt_of_le hd_lt dlN⟩
  have ndd : ∀ p, p.Prime → 42 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    have hle : p ≤ 41 := by
      have hle_list : ∀ x ∈ [(3, 6), (5, e1'), (37, e2'), (41, e3')], 0 < x.1 ∧ x.1 ≤ 41 := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> norm_num
      obtain ⟨z, hz, hdz⟩ := (Prime.dvd_prod_iff (Nat.prime_iff.mp hp)).mp hd
      obtain ⟨⟨q, k⟩, hmem, rfl⟩ := List.mem_map.mp hz
      have hq := hle_list (q, k) hmem
      exact le_trans (Nat.le_of_dvd hq.1 (hp.dvd_of_dvd_pow hdz)) hq.2
    omega
  have nd0 : ∀ d ∈ A0, ¬ q0 ∣ d := fun d hd hdiv => ndd q0 qp0 (by omega) (dvd_trans hdiv (ddv d hd).1)
  have sg0 : 26429943 ≤ ∑ d ∈ A0, d := by rw [dsm]; exact sv0
  have st0 : 2 * 23 + q0 * 23 ≤ (∑ d ∈ A0, d) + 1 := by clear * - qt0 sg0; omega
  obtain ⟨A1, ae1, ar1, cv1⟩ := covP hlp (by clear * - ql0; omega) nd0 st0
    (fun t ht1 ht2 => cv0 t ht1 (by rw [← dsm]; exact ht2)) f0
  have au1 : ∑ d ∈ A1, d = ds.sum * sPE q0 f0 := by rw [ar1, dsm]
  have nd1 : ∀ d ∈ A1, ¬ q1 ∣ d := by
    intro d hd hdiv
    obtain ⟨x_0, mx0, j_0, _, rfl⟩ := ae1 d hd
    have hnq0 : ¬ q1 ∣ x_0 := fun h => ndd q1 qp1 (by clear * - h51; omega) (dvd_trans h (ddv x_0 mx0).1)
    have hnq_1 : ¬ q1 ∣ q0 ^ j_0 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp1 qp0).mp (qp1.dvd_of_dvd_pow h)
      clear * - hpe ql1; omega
    rcases qp1.dvd_mul.mp hdiv with h1 | h2; exact hnq0 h1; exact hnq_1 h2
  have sg1 : 26429943 ≤ ∑ d ∈ A1, d := by rw [au1]; exact Nat.le_trans sv0 (Nat.le_mul_of_pos_right _ (sigmaPE_pos q0 f0))
  have st1 : 2 * 23 + q1 * 23 ≤ (∑ d ∈ A1, d) + 1 := by clear * - qt1 sg1; omega
  obtain ⟨A2, ae2, ar2, cv2⟩ := covP hlp (by clear * - h51; omega) nd1 st1
    (fun t ht1 ht2 => cv1 t ht1 (by rw [← ar1]; exact ht2)) f1
  have au2 : ∑ d ∈ A2, d = ds.sum * (sPE q0 f0 * sPE q1 f1) := by rw [ar2, au1]; ring
  have nd2 : ∀ d ∈ A2, ¬ q2 ∣ d := by
    intro d hd hdiv
    obtain ⟨x_1, mx1, j_1, _, rfl⟩ := ae2 d hd
    obtain ⟨x_0, mx0, j_0, _, rfl⟩ := ae1 x_1 mx1
    have hnq0 : ¬ q2 ∣ x_0 := fun h => ndd q2 qp2 (by clear * - h53; omega) (dvd_trans h (ddv x_0 mx0).1)
    have hnq_1 : ¬ q2 ∣ q0 ^ j_0 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp2 qp0).mp (qp2.dvd_of_dvd_pow h)
      clear * - hpe ql1 ql2; omega
    have hnq_2 : ¬ q2 ∣ q1 ^ j_1 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp2 qp1).mp (qp2.dvd_of_dvd_pow h)
      clear * - hpe ql2; omega
    rcases qp2.dvd_mul.mp hdiv with h1 | h2
    · rcases qp2.dvd_mul.mp h1 with h3 | h4; exact hnq0 h3; exact hnq_1 h4
    · exact hnq_2 h2
  have sg2 : 26429943 ≤ ∑ d ∈ A2, d := by
    rw [au2]; exact Nat.le_trans sv0 (Nat.le_mul_of_pos_right _ (mP (sigmaPE_pos q0 f0) (sigmaPE_pos q1 f1)))
  have st2 : 2 * 23 + q2 * 23 ≤ (∑ d ∈ A2, d) + 1 := by clear * - qt2 sg2; omega
  obtain ⟨A3, ae3, ar3, cv3⟩ := covP hlp (by clear * - h53; omega) nd2 st2
    (fun t ht1 ht2 => cv2 t ht1 (by rw [← ar2]; exact ht2)) f2
  have au3 : ∑ d ∈ A3, d = ds.sum * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2) := by rw [ar3, au2]; ring
  have nd3 : ∀ d ∈ A3, ¬ q3 ∣ d := by
    intro d hd hdiv
    obtain ⟨x_2, mx2, j_2, _, rfl⟩ := ae3 d hd
    obtain ⟨x_1, mx1, j_1, _, rfl⟩ := ae2 x_2 mx2
    obtain ⟨x_0, mx0, j_0, _, rfl⟩ := ae1 x_1 mx1
    have hnq0 : ¬ q3 ∣ x_0 := fun h => ndd q3 qp3 (by clear * - h55; omega) (dvd_trans h (ddv x_0 mx0).1)
    have hnq_1 : ¬ q3 ∣ q0 ^ j_0 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp3 qp0).mp (qp3.dvd_of_dvd_pow h)
      clear * - hpe ql1 ql2 ql3; omega
    have hnq_2 : ¬ q3 ∣ q1 ^ j_1 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp3 qp1).mp (qp3.dvd_of_dvd_pow h)
      clear * - hpe ql2 ql3; omega
    have hnq_3 : ¬ q3 ∣ q2 ^ j_2 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp3 qp2).mp (qp3.dvd_of_dvd_pow h)
      clear * - hpe ql3; omega
    rcases qp3.dvd_mul.mp hdiv with h1 | h2
    · rcases qp3.dvd_mul.mp h1 with h3 | h4
      · rcases qp3.dvd_mul.mp h3 with h5 | h6; exact hnq0 h5; exact hnq_1 h6
      · exact hnq_2 h4
    · exact hnq_3 h2
  have sg3 : 26429943 ≤ ∑ d ∈ A3, d := by
    rw [au3]; exact Nat.le_trans sv0 (Nat.le_mul_of_pos_right _ (mP (mP (sigmaPE_pos q0 f0) (sigmaPE_pos q1 f1)) (sigmaPE_pos q2 f2)))
  have st3 : 2 * 23 + q3 * 23 ≤ (∑ d ∈ A3, d) + 1 := by clear * - qt3 sg3; omega
  obtain ⟨A4, ae4, ar4, cv4⟩ := covP hlp (by clear * - h55; omega) nd3 st3
    (fun t ht1 ht2 => cv3 t ht1 (by rw [← ar3]; exact ht2)) f3
  have au4 : ∑ d ∈ A4, d = ds.sum * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3) := by rw [ar4, au3]; ring
  have nd4 : ∀ d ∈ A4, ¬ q4 ∣ d := by
    intro d hd hdiv
    obtain ⟨x_3, mx3, j_3, _, rfl⟩ := ae4 d hd
    obtain ⟨x_2, mx2, j_2, _, rfl⟩ := ae3 x_3 mx3
    obtain ⟨x_1, mx1, j_1, _, rfl⟩ := ae2 x_2 mx2
    obtain ⟨x_0, mx0, j_0, _, rfl⟩ := ae1 x_1 mx1
    have hnq0 : ¬ q4 ∣ x_0 := fun h => ndd q4 qp4 (by clear * - h57; omega) (dvd_trans h (ddv x_0 mx0).1)
    have hnq_1 : ¬ q4 ∣ q0 ^ j_0 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp4 qp0).mp (qp4.dvd_of_dvd_pow h)
      clear * - hpe ql1 ql2 ql3 ql4; omega
    have hnq_2 : ¬ q4 ∣ q1 ^ j_1 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp4 qp1).mp (qp4.dvd_of_dvd_pow h)
      clear * - hpe ql2 ql3 ql4; omega
    have hnq_3 : ¬ q4 ∣ q2 ^ j_2 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp4 qp2).mp (qp4.dvd_of_dvd_pow h)
      clear * - hpe ql3 ql4; omega
    have hnq_4 : ¬ q4 ∣ q3 ^ j_3 := fun h => by
      have hpe := (Nat.prime_dvd_prime_iff_eq qp4 qp3).mp (qp4.dvd_of_dvd_pow h)
      clear * - hpe ql4; omega
    rcases qp4.dvd_mul.mp hdiv with h1 | h2
    · rcases qp4.dvd_mul.mp h1 with h3 | h4
      · rcases qp4.dvd_mul.mp h3 with h5 | h6
        · rcases qp4.dvd_mul.mp h5 with h7 | h8; exact hnq0 h7; exact hnq_1 h8
        · exact hnq_2 h6
      · exact hnq_3 h4
    · exact hnq_4 h2
  have sg4 : 26429943 * 44 ≤ ∑ d ∈ A4, d := by
    rw [au4]
    exact Nat.le_trans (Nat.mul_le_mul_right 44 sv0) (sig4_ge (le_trans (by omega) (sig_ge_succ fp0)))
  have st4 : 2 * 23 + q4 * 23 ≤ (∑ d ∈ A4, d) + 1 := by clear * - qt4 sg4; omega
  obtain ⟨A5, ae5, ar5, cv5⟩ := covP hlp (by clear * - ql4; omega) nd4 st4
    (fun t ht1 ht2 => cv4 t ht1 (by rw [← ar4]; exact ht2)) f4
  have au5 : ∑ d ∈ A5, d = ds.sum * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by rw [ar5, au4]; ring
  have az5 : A5 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨y_4, hy_4_mem, k_4, hk_4, rfl⟩ := ae5 d hd
    obtain ⟨y_3, hy_3_mem, k_3, hk_3, rfl⟩ := ae4 y_4 hy_4_mem
    obtain ⟨y_2, hy_2_mem, k_2, hk_2, rfl⟩ := ae3 y_3 hy_3_mem
    obtain ⟨y_1, hy_1_mem, k_1, hk_1, rfl⟩ := ae2 y_2 hy_2_mem
    obtain ⟨y_0, hy_0_mem, k_0, hk_0, rfl⟩ := ae1 y_1 hy_1_mem
    obtain ⟨hx_dvd, hx_lt⟩ := ddv y_0 hy_0_mem
    rw [Nat.mem_properDivisors]
    have nd1p' : n = d1 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by rw [nd1p]; ring
    refine ⟨?_, ?_⟩
    · rw [nd1p']
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow q0 hk_0)) (Nat.pow_dvd_pow q1 hk_1)) (Nat.pow_dvd_pow q2 hk_2)) (Nat.pow_dvd_pow q3 hk_3)) (Nat.pow_dvd_pow q4 hk_4)
    · rw [nd1p']
      have hlt_0 : y_0 * q0 ^ k_0 < d1 * q0 ^ f0 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx_lt (pP qp0.pos k_0)) (Nat.mul_le_mul_left d1 (pLR qp0.pos hk_0))
      have hlt_1 : y_0 * q0 ^ k_0 * q1 ^ k_1 < d1 * q0 ^ f0 * q1 ^ f1 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_0 (pP qp1.pos k_1)) (Nat.mul_le_mul_left _ (pLR qp1.pos hk_1))
      have hlt_2 : y_0 * q0 ^ k_0 * q1 ^ k_1 * q2 ^ k_2 < d1 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_1 (pP qp2.pos k_2)) (Nat.mul_le_mul_left _ (pLR qp2.pos hk_2))
      have hlt_3 : y_0 * q0 ^ k_0 * q1 ^ k_1 * q2 ^ k_2 * q3 ^ k_3 < d1 * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_2 (pP qp3.pos k_3)) (Nat.mul_le_mul_left _ (pLR qp3.pos hk_3))
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt_3 (pP qp4.pos k_4)) (Nat.mul_le_mul_left _ (pLR qp4.pos hk_4))
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hsig_d1' : ∑ d ∈ n.divisors, d = (ds.sum + d1) * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by
    rw [hsig_eq]; dsimp only [ds, d1]; rw [ssg, ← hS_pref_eq]; ring
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have hΔ_dvd : g ∣ Δ := by
    have hg_left : g ∣ S_sig := by rw [hg_eq]; exact Nat.gcd_dvd_left _ _
    have hg_right : g ∣ 2 * d1 := by rw [hg_eq]; exact Nat.gcd_dvd_right _ _
    have h1 : g ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      have hs_eq2 : 1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' * sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 = S_sig * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by rw [← hS_pref_eq]; ring
      rw [hs_eq2]; exact dvd_mul_of_dvd_left hg_left _
    have h2 : g ∣ 2 * n := by
      rw [nd1p]; rw [show 2 * (d1 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) = (2 * d1) * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) by ring]
      exact dvd_mul_of_dvd_left hg_right _
    exact Nat.dvd_sub h1 h2
  have tl2 : sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 < 2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
    have htl_0 : sPE q0 f0 * (43 - 1) < q0 ^ f0 * 43 := sML (b := 43) (by decide) (by omega) f0
    have htl_1 : sPE q1 f1 * (45 - 1) < q1 ^ f1 * 45 := sML (b := 45) (by decide) (by omega) f1
    have htl_2 : sPE q2 f2 * (47 - 1) < q2 ^ f2 * 47 := sML (b := 47) (by decide) (by omega) f2
    have htl_3 : sPE q3 f3 * (49 - 1) < q3 ^ f3 * 49 := sML (b := 49) (by decide) (by omega) f3
    have htl_4 : sPE q4 f4 * (51 - 1) < q4 ^ f4 * 51 := sML (b := 51) (by decide) (by omega) f4
    have htm_3 := mLM (mLM (mLM (Nat.le_of_lt htl_0) (Nat.le_of_lt htl_1)) (Nat.le_of_lt htl_2)) (Nat.le_of_lt htl_3)
    have pt : 0 < ((q0 ^ f0 * 43) * (q1 ^ f1 * 45) * (q2 ^ f2 * 47) * (q3 ^ f3 * 49)) := mP (mP (mP (mP (pP qp0.pos f0) ((by decide : 0 < 43))) (mP (pP qp1.pos f1) ((by decide : 0 < 45)))) (mP (pP qp2.pos f2) ((by decide : 0 < 47)))) (mP (pP qp3.pos f3) ((by decide : 0 < 49)))
    have htm_all : (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) < (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (43 * 45 * 47 * 49 * 51) := by
      have ll : ((sPE q0 f0 * (43 - 1)) * (sPE q1 f1 * (45 - 1)) * (sPE q2 f2 * (47 - 1)) * (sPE q3 f3 * (49 - 1))) * (sPE q4 f4 * (51 - 1)) < ((q0 ^ f0 * 43) * (q1 ^ f1 * 45) * (q2 ^ f2 * 47) * (q3 ^ f3 * 49)) * (q4 ^ f4 * 51) :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ htm_3) (Nat.mul_lt_mul_of_pos_left htl_4 pt)
      calc (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1))
          = ((sPE q0 f0 * (43 - 1)) * (sPE q1 f1 * (45 - 1)) * (sPE q2 f2 * (47 - 1)) * (sPE q3 f3 * (49 - 1))) * (sPE q4 f4 * (51 - 1)) := by ac_rfl
        _ < ((q0 ^ f0 * 43) * (q1 ^ f1 * 45) * (q2 ^ f2 * 47) * (q3 ^ f3 * 49)) * (q4 ^ f4 * 51) := ll
        _ = (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (43 * 45 * 47 * 49 * 51) := by ac_rfl
    have hc : 43 * 45 * 47 * 49 * 51 ≤ 2 * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) := by norm_num
    have hfin : (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) < (2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) := by
      calc (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) < (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (43 * 45 * 47 * 49 * 51) := htm_all
        _ ≤ (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (2 * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1))) := Nat.mul_le_mul_left _ hc
        _ = (2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) * ((43 - 1) * (45 - 1) * (47 - 1) * (49 - 1) * (51 - 1)) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right hfin
  have dc : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases db : 23 ≤ Δ
    · have hkey : d1 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) + d1 ≤ 2 * (d1 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := by
        have h := Nat.mul_le_mul_left d1 (show sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 + 1 ≤ 2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) from tl2)
        calc d1 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) + d1 = d1 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 + 1) := by ring
          _ ≤ d1 * (2 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := h
          _ = 2 * (d1 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := by ring
      have sps : (ds.sum + d1) * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) = ds.sum * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) + d1 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by ring
      have hd1_23 : 23 ≤ d1 := by
        rw [hd1_prod]
        exact le_trans (by norm_num) (mLM (mLM (Nat.mul_le_mul_left 729 (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide)))
      have dh : Δ ≤ (∑ d ∈ A5, d) - 23 := by
        rw [au5]; dsimp only [Δ]; rw [hsig_d1', sps, nd1p]
        clear * - hkey hd1_23; omega
      obtain ⟨T, hT, hs⟩ := cv5 Δ db (by rw [← ar5]; exact dh)
      exact ⟨T, Finset.Subset.trans hT az5, hs⟩
    · obtain ⟨T, hT, hs⟩ := as0 Δ hΔ_pos (by omega) hΔ_dvd hΔ_ne22.1 hΔ_ne22.2
      exact ⟨T, Finset.Subset.trans hT az0, hs⟩
  obtain ⟨T, hT, hTsum⟩ := dc
  exact hw.2 (ppC hn_pos hAb_div hT hTsum)

lemma box :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 6, true), (5, 2, false), (37, 1, false), (41, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True) 43) ∧ ys.length = 5 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hw hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p0', e0'⟩, xs1, hs0, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1', e1'⟩, xs2, hs1, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2', e2'⟩, xs3, hs2, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p3', e3'⟩, xs4, hs3, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases hs0 with ⟨_, rfl, he0_lo, he0_eq⟩
  have he0_val : e0' = 6 := (he0_eq rfl).symm
  subst he0_val
  rcases hs1 with ⟨_, rfl, el1, he1_eq⟩
  change 2 ≤ e1' at el1
  rcases hs2 with ⟨_, rfl, el2, he2_eq⟩
  change 1 ≤ e2' at el2
  rcases hs3 with ⟨_, rfl, el3, he3_eq⟩
  change 1 ≤ e3' at el3
  rcases ys with _ | ⟨⟨q0, f0⟩, _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨ql0, _, qp0, hq0_odd, fp0, ql1, _, qp1, hq1_odd, fp1, ql2, _, qp2, hq2_odd, fp2, ql3, _, qp3, hq3_odd, fp3, ql4, _, qp4, hq4_odd, fp4, _⟩
  have hn_eq : n = 729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hsig_ex_0 : sPE 3 6 = 1093 := by decide
  have hsig_eq : ∑ d ∈ n.divisors, d = 1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' * sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]; rw [h]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hsig_ex_0]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mP (mP (mP (mP (mP (mP (mP (mP ((by decide : 0 < 729)) (pP (by decide : 0 < 5) e1')) (pP (by decide : 0 < 37) e2')) (pP (by decide : 0 < 41) e3')) (pP qp0.pos f0)) (pP qp1.pos f1)) (pP qp2.pos f2)) (pP qp3.pos f3)) (pP qp4.pos f4)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hw.1; omega
  have qt0 : q0 < 384 := by
    by_contra hge
    have hq_ex : (1093 : ℕ) * 729 = 729 * 1093 := Nat.mul_comm _ _
    have hq_sf_1 : sPE 5 e1' * (5 - 1) < 5 ^ e1' * 5 := sML (b := 5) (by decide) le_rfl e1'
    have hq_sf_2 : sPE 37 e2' * (37 - 1) < 37 ^ e2' * 37 := sML (b := 37) (by decide) le_rfl e2'
    have hq_sf_3 : sPE 41 e3' * (41 - 1) < 41 ^ e3' * 41 := sML (b := 41) (by decide) le_rfl e3'
    have hq_b_0 : 384 ≤ q0 := by omega
    have hq_sq_0 : sPE q0 f0 * (384 - 1) < q0 ^ f0 * 384 := sML (b := 384) (by decide) hq_b_0 f0
    have hq_b_1 : 386 ≤ q1 := by omega
    have hq_sq_1 : sPE q1 f1 * (386 - 1) < q1 ^ f1 * 386 := sML (b := 386) (by decide) hq_b_1 f1
    have hq_b_2 : 388 ≤ q2 := by omega
    have hq_sq_2 : sPE q2 f2 * (388 - 1) < q2 ^ f2 * 388 := sML (b := 388) (by decide) hq_b_2 f2
    have hq_b_3 : 390 ≤ q3 := by omega
    have hq_sq_3 : sPE q3 f3 * (390 - 1) < q3 ^ f3 * 390 := sML (b := 390) (by decide) hq_b_3 f3
    have hq_b_4 : 392 ≤ q4 := by omega
    have hq_sq_4 : sPE q4 f4 * (392 - 1) < q4 ^ f4 * 392 := sML (b := 392) (by decide) hq_b_4 f4
    have hqm_0 : (1093 * 729) ≤ (729 * 1093) := Nat.le_of_eq hq_ex
    have hqm_1 := mLM hqm_0 (Nat.le_of_lt hq_sf_1)
    have hqm_2 := mLM hqm_1 (Nat.le_of_lt hq_sf_2)
    have hqm_3 := mLM hqm_2 (Nat.le_of_lt hq_sf_3)
    have hqm_4 := mLM hqm_3 (Nat.le_of_lt hq_sq_0)
    have hqm_5 := mLM hqm_4 (Nat.le_of_lt hq_sq_1)
    have hqm_6 := mLM hqm_5 (Nat.le_of_lt hq_sq_2)
    have hqm_7 := mLM hqm_6 (Nat.le_of_lt hq_sq_3)
    have hqm_all : (1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' * sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1)) < (729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (1093 * 5 * 37 * 41 * 384 * 386 * 388 * 390 * 392) := by
      have hpos_r : 0 < ((729 * 1093) * (5 ^ e1' * 5) * (37 ^ e2' * 37) * (41 ^ e3' * 41) * (q0 ^ f0 * 384) * (q1 ^ f1 * 386) * (q2 ^ f2 * 388) * (q3 ^ f3 * 390)) := mP (mP (mP (mP (mP (mP (mP (mP ((by decide : 0 < 729)) ((by decide : 0 < 1093))) (mP (pP (by decide : 0 < 5) e1') ((by decide : 0 < 5)))) (mP (pP (by decide : 0 < 37) e2') ((by decide : 0 < 37)))) (mP (pP (by decide : 0 < 41) e3') ((by decide : 0 < 41)))) (mP (pP qp0.pos f0) ((by decide : 0 < 384)))) (mP (pP qp1.pos f1) ((by decide : 0 < 386)))) (mP (pP qp2.pos f2) ((by decide : 0 < 388)))) (mP (pP qp3.pos f3) ((by decide : 0 < 390)))
      have ll : ((1093 * 729) * (sPE 5 e1' * (5 - 1)) * (sPE 37 e2' * (37 - 1)) * (sPE 41 e3' * (41 - 1)) * (sPE q0 f0 * (384 - 1)) * (sPE q1 f1 * (386 - 1)) * (sPE q2 f2 * (388 - 1)) * (sPE q3 f3 * (390 - 1))) * (sPE q4 f4 * (392 - 1)) < ((729 * 1093) * (5 ^ e1' * 5) * (37 ^ e2' * 37) * (41 ^ e3' * 41) * (q0 ^ f0 * 384) * (q1 ^ f1 * 386) * (q2 ^ f2 * 388) * (q3 ^ f3 * 390)) * (q4 ^ f4 * 392) := by
        calc _ ≤ ((729 * 1093) * (5 ^ e1' * 5) * (37 ^ e2' * 37) * (41 ^ e3' * 41) * (q0 ^ f0 * 384) * (q1 ^ f1 * 386) * (q2 ^ f2 * 388) * (q3 ^ f3 * 390)) * (sPE q4 f4 * (392 - 1)) := Nat.mul_le_mul_right _ hqm_7
          _ < _ := Nat.mul_lt_mul_of_pos_left hq_sq_4 hpos_r
      calc (1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' * sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1))
          = ((1093 * 729) * (sPE 5 e1' * (5 - 1)) * (sPE 37 e2' * (37 - 1)) * (sPE 41 e3' * (41 - 1)) * (sPE q0 f0 * (384 - 1)) * (sPE q1 f1 * (386 - 1)) * (sPE q2 f2 * (388 - 1)) * (sPE q3 f3 * (390 - 1))) * (sPE q4 f4 * (392 - 1)) := by ac_rfl
        _ < ((729 * 1093) * (5 ^ e1' * 5) * (37 ^ e2' * 37) * (41 ^ e3' * 41) * (q0 ^ f0 * 384) * (q1 ^ f1 * 386) * (q2 ^ f2 * 388) * (q3 ^ f3 * 390)) * (q4 ^ f4 * 392) := ll
        _ = (729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (1093 * 5 * 37 * 41 * 384 * 386 * 388 * 390 * 392) := by ac_rfl
    have hconst : 1093 * 5 * 37 * 41 * 384 * 386 * 388 * 390 * 392 ≤ 2 * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1)) := by norm_num
    have hfin : (∑ d ∈ n.divisors, d) * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1)) < (2 * n) * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1)) := by
      calc (∑ d ∈ n.divisors, d) * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1))
          = (1093 * sPE 5 e1' * sPE 37 e2' * sPE 41 e3' * sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1)) := by rw [hsig_eq]
        _ < (729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' * q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) * (1093 * 5 * 37 * 41 * 384 * 386 * 388 * 390 * 392) := hqm_all
        _ = n * (1093 * 5 * 37 * 41 * 384 * 386 * 388 * 390 * 392) := by rw [← hn_eq]
        _ ≤ n * (2 * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1))) := Nat.mul_le_mul_left _ hconst
        _ = (2 * n) * (729 * (5 - 1) * (37 - 1) * (41 - 1) * (384 - 1) * (386 - 1) * (388 - 1) * (390 - 1) * (392 - 1)) := by ac_rfl
    have := Nat.lt_of_mul_lt_mul_right hfin
    omega
  have qt1 : q1 < 958 := by
    by_contra hge
    have sl1 : 5 ^ 2 ≤ 5 ^ e1' := pLR (by decide) el1
    have sl2 : 37 ^ 1 ≤ 37 ^ e2' := pLR (by decide) el2
    have sl3 : 41 ^ 1 ≤ 41 ^ e3' := pLR (by decide) el3
    have qb0 : 43 ≤ q0 ^ f0 := le_trans ql0 (lSP fp0.ne' q0)
    have tl1 : 958 ≤ q1 ^ f1 := le_trans (by omega : 958 ≤ q1) (lSP fp1.ne' q1)
    have tl2b : 958 ≤ q2 ^ f2 := le_trans (by omega : 958 ≤ q2) (lSP fp2.ne' q2)
    have tl3 : 958 ≤ q3 ^ f3 := le_trans (by omega : 958 ≤ q3) (lSP fp3.ne' q3)
    have tl4 : 958 ≤ q4 ^ f4 := le_trans (by omega : 958 ≤ q4) (lSP fp4.ne' q4)
    have hbig : 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 * 958 * 958 * 958 * 958 ≤ n := by
      rw [hn_eq]
      exact mLM (mLM (mLM (mLM (mLM (mLM (mLM (mLM (le_rfl) (sl1)) (sl2)) (sl3)) (qb0)) (tl1)) (tl2b)) (tl3)) (tl4)
    have hlim : LIMIT ≤ 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 * 958 * 958 * 958 * 958 := by norm_num [LIMIT]
    omega
  have qt2 : q2 < 2654 := by
    by_contra hge
    have sl1 : 5 ^ 2 ≤ 5 ^ e1' := pLR (by decide) el1
    have sl2 : 37 ^ 1 ≤ 37 ^ e2' := pLR (by decide) el2
    have sl3 : 41 ^ 1 ≤ 41 ^ e3' := pLR (by decide) el3
    have qb0 : 43 ≤ q0 ^ f0 := le_trans ql0 (lSP fp0.ne' q0)
    have qb1 : 45 ≤ q1 ^ f1 := le_trans (by omega : 45 ≤ q1) (lSP fp1.ne' q1)
    have tl2b : 2654 ≤ q2 ^ f2 := le_trans (by omega : 2654 ≤ q2) (lSP fp2.ne' q2)
    have tl3 : 2654 ≤ q3 ^ f3 := le_trans (by omega : 2654 ≤ q3) (lSP fp3.ne' q3)
    have tl4 : 2654 ≤ q4 ^ f4 := le_trans (by omega : 2654 ≤ q4) (lSP fp4.ne' q4)
    have hbig : 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 * 45 * 2654 * 2654 * 2654 ≤ n := by
      rw [hn_eq]
      exact mLM (mLM (mLM (mLM (mLM (mLM (mLM (mLM (le_rfl) (sl1)) (sl2)) (sl3)) (qb0)) (qb1)) (tl2b)) (tl3)) (tl4)
    have hlim : LIMIT ≤ 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 * 45 * 2654 * 2654 * 2654 := by norm_num [LIMIT]
    omega
  have qt3 : q3 < 19943 := by
    by_contra hge
    have sl1 : 5 ^ 2 ≤ 5 ^ e1' := pLR (by decide) el1
    have sl2 : 37 ^ 1 ≤ 37 ^ e2' := pLR (by decide) el2
    have sl3 : 41 ^ 1 ≤ 41 ^ e3' := pLR (by decide) el3
    have qb0 : 43 ≤ q0 ^ f0 := le_trans ql0 (lSP fp0.ne' q0)
    have qb1 : 45 ≤ q1 ^ f1 := le_trans (by omega : 45 ≤ q1) (lSP fp1.ne' q1)
    have qb2 : 47 ≤ q2 ^ f2 := le_trans (by omega : 47 ≤ q2) (lSP fp2.ne' q2)
    have tl3 : 19943 ≤ q3 ^ f3 := le_trans (by omega : 19943 ≤ q3) (lSP fp3.ne' q3)
    have tl4 : 19943 ≤ q4 ^ f4 := le_trans (by omega : 19943 ≤ q4) (lSP fp4.ne' q4)
    have hbig : 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 * 45 * 47 * 19943 * 19943 ≤ n := by
      rw [hn_eq]
      exact mLM (mLM (mLM (mLM (mLM (mLM (mLM (mLM (le_rfl) (sl1)) (sl2)) (sl3)) (qb0)) (qb1)) (qb2)) (tl3)) (tl4)
    have hlim : LIMIT ≤ 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 * 45 * 47 * 19943 * 19943 := by norm_num [LIMIT]
    omega
  have qt4 : q4 < 8116560 := by
    by_contra hge
    have sl1 : 5 ^ 2 ≤ 5 ^ e1' := pLR (by decide) el1
    have sl2 : 37 ^ 1 ≤ 37 ^ e2' := pLR (by decide) el2
    have sl3 : 41 ^ 1 ≤ 41 ^ e3' := pLR (by decide) el3
    have qb0 : 43 ≤ q0 ^ f0 := le_trans ql0 (lSP fp0.ne' q0)
    have qb1 : 45 ≤ q1 ^ f1 := le_trans (by omega : 45 ≤ q1) (lSP fp1.ne' q1)
    have qb2 : 47 ≤ q2 ^ f2 := le_trans (by omega : 47 ≤ q2) (lSP fp2.ne' q2)
    have qb3 : 49 ≤ q3 ^ f3 := le_trans (by omega : 49 ≤ q3) (lSP fp3.ne' q3)
    have tl4 : 8116560 ≤ q4 ^ f4 := le_trans (by omega : 8116560 ≤ q4) (lSP fp4.ne' q4)
    have hbig : 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 * 45 * 47 * 49 * 8116560 ≤ n := by
      rw [hn_eq]
      exact mLM (mLM (mLM (mLM (mLM (mLM (mLM (mLM (le_rfl) (sl1)) (sl2)) (sl3)) (qb0)) (qb1)) (qb2)) (qb3)) (tl4)
    have hlim : LIMIT ≤ 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 1 * 43 * 45 * 47 * 49 * 8116560 := by norm_num [LIMIT]
    omega
  have pl0 : 43 ≤ q0 ^ f0 := le_trans (by omega : 43 ≤ q0) (lSP fp0.ne' q0)
  have pl1 : 45 ≤ q1 ^ f1 := le_trans (by omega : 45 ≤ q1) (lSP fp1.ne' q1)
  have pl2 : 47 ≤ q2 ^ f2 := le_trans (by omega : 47 ≤ q2) (lSP fp2.ne' q2)
  have pl3 : 49 ≤ q3 ^ f3 := le_trans (by omega : 49 ≤ q3) (lSP fp3.ne' q3)
  have pl4 : 51 ≤ q4 ^ f4 := le_trans (by omega : 51 ≤ q4) (lSP fp4.ne' q4)
  have he1_ub : e1' ≤ 9 := by
    by_contra hgt
    have hpow : 5 ^ 10 ≤ 5 ^ e1' := pLR (by decide) (by omega)
    have hbig : 729 * 5 ^ 10 * 37 ^ 1 * 41 ^ 1 * 43 * 45 * 47 * 49 * 51 ≤ n := by rw [hn_eq]; exact mLM (mLM (mLM (mLM (mLM (mLM (mLM (mLM (le_rfl) (hpow)) (pLR (by decide) el2)) (pLR (by decide) el3)) (pl0)) (pl1)) (pl2)) (pl3)) (pl4)
    have hlim : LIMIT ≤ 729 * 5 ^ 10 * 37 ^ 1 * 41 ^ 1 * 43 * 45 * 47 * 49 * 51 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have he2_ub : e2' ≤ 4 := by
    by_contra hgt
    have hpow : 37 ^ 5 ≤ 37 ^ e2' := pLR (by decide) (by omega)
    have hbig : 729 * 5 ^ 2 * 37 ^ 5 * 41 ^ 1 * 43 * 45 * 47 * 49 * 51 ≤ n := by rw [hn_eq]; exact mLM (mLM (mLM (mLM (mLM (mLM (mLM (mLM (le_rfl) (pLR (by decide) el1)) (hpow)) (pLR (by decide) el3)) (pl0)) (pl1)) (pl2)) (pl3)) (pl4)
    have hlim : LIMIT ≤ 729 * 5 ^ 2 * 37 ^ 5 * 41 ^ 1 * 43 * 45 * 47 * 49 * 51 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have he3_ub : e3' ≤ 4 := by
    by_contra hgt
    have hpow : 41 ^ 5 ≤ 41 ^ e3' := pLR (by decide) (by omega)
    have hbig : 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 5 * 43 * 45 * 47 * 49 * 51 ≤ n := by rw [hn_eq]; exact mLM (mLM (mLM (mLM (mLM (mLM (mLM (mLM (le_rfl) (pLR (by decide) el1)) (pLR (by decide) el2)) (hpow)) (pl0)) (pl1)) (pl2)) (pl3)) (pl4)
    have hlim : LIMIT ≤ 729 * 5 ^ 2 * 37 ^ 1 * 41 ^ 5 * 43 * 45 * 47 * 49 * 51 := by norm_num [LIMIT]
    have : n < LIMIT := hn_lt; omega
  have h_in_all : [e1', e2', e3'] ∈ ((List.range' 2 8).flatMap (fun e => (((List.range' 1 4).flatMap (fun e => (((List.range' 1 4).flatMap (fun e => ([([] : List ℕ)]).map (fun rest => e :: rest)))).map (fun rest => e :: rest)))).map (fun rest => e :: rest))) := by
    refine List.mem_flatMap.mpr ⟨e1', List.mem_range'_1.mpr ⟨el1, by omega⟩, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    refine List.mem_flatMap.mpr ⟨e2', List.mem_range'_1.mpr ⟨el2, by omega⟩, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    refine List.mem_flatMap.mpr ⟨e3', List.mem_range'_1.mpr ⟨el3, by omega⟩, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    exact List.mem_singleton_self _
  have h_pred : 165680963595 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' < LIMIT := by
    have hle_n : 729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' * 43 * 45 * 47 * 49 * 51 ≤ n := by rw [hn_eq]; exact mLM (mLM (mLM (mLM (mLM (mLM (mLM (mLM (le_rfl) (le_rfl)) (le_rfl)) (le_rfl)) (pl0)) (pl1)) (pl2)) (pl3)) (pl4)
    have heq_p : 165680963595 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' = 729 * 5 ^ e1' * 37 ^ e2' * 41 ^ e3' * 43 * 45 * 47 * 49 * 51 := by ring
    rw [heq_p]; exact lt_of_le_of_lt hle_n hn_lt
  have h_filter : (((List.range' 2 8).flatMap (fun e => (((List.range' 1 4).flatMap (fun e => (((List.range' 1 4).flatMap (fun e => ([([] : List ℕ)]).map (fun rest => e :: rest)))).map (fun rest => e :: rest)))).map (fun rest => e :: rest)))).filter (fun v => decide (165680963595 * 5 ^ (v.getD 0 0) * 37 ^ (v.getD 1 0) * 41 ^ (v.getD 2 0) < LIMIT)) = [[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 3, 1], [2, 3, 2], [2, 4, 1], [3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 2, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 2, 1], [4, 2, 2], [4, 3, 1], [5, 1, 1], [5, 1, 2], [5, 2, 1], [6, 1, 1], [6, 1, 2], [6, 2, 1], [7, 1, 1], [7, 1, 2], [7, 2, 1], [8, 1, 1], [9, 1, 1]] := by decide +kernel
  have h_live : [e1', e2', e3'] ∈ ([[2, 1, 1], [2, 1, 2], [2, 1, 3], [2, 1, 4], [2, 2, 1], [2, 2, 2], [2, 2, 3], [2, 3, 1], [2, 3, 2], [2, 4, 1], [3, 1, 1], [3, 1, 2], [3, 1, 3], [3, 2, 1], [3, 2, 2], [3, 3, 1], [4, 1, 1], [4, 1, 2], [4, 1, 3], [4, 2, 1], [4, 2, 2], [4, 3, 1], [5, 1, 1], [5, 1, 2], [5, 2, 1], [6, 1, 1], [6, 1, 2], [6, 2, 1], [7, 1, 1], [7, 1, 2], [7, 2, 1], [8, 1, 1], [9, 1, 1]] : List (List ℕ)) := by
    rw [← h_filter]; exact List.mem_filter.mpr ⟨h_in_all, decide_eq_true (by simpa [List.getD] using h_pred)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h_live
  rcases h_live with htup_0 | htup_1 | htup_2 | htup_3 | htup_4 | htup_5 | htup_6 | htup_7 | htup_8 | htup_9 | htup_10 | htup_11 | htup_12 | htup_13 | htup_14 | htup_15 | htup_16 | htup_17 | htup_18 | htup_19 | htup_20 | htup_21 | htup_22 | htup_23 | htup_24 | htup_25 | htup_26 | htup_27 | htup_28 | htup_29 | htup_30 | htup_31 | htup_32
  · simp only [List.cons.injEq, and_true] at htup_0; rcases htup_0 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_0.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_1; rcases htup_1 with ⟨rfl, rfl, rfl⟩
    have hΔ_ne22 : (∑ d ∈ n.divisors, d) - 2 * n ≠ 2 ∧ (∑ d ∈ n.divisors, d) - 2 * n ≠ 22 := by
      have hn_crt : n = 1133540325 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by rw [hn_eq]; ring
      have hsig_crt : ∑ d ∈ n.divisors, d = 2218455542 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by
        rw [hsig_eq]; simp only [sPE]; ring
      exact crt_no_delta_2_22 1133540325 2218455542 1109227771 817176880 115123512 796 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) crt_e1_2_d2 crt_e1_2_d22 hn_crt hsig_crt hAb_div hn_lt qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 (by omega) (by omega) (by omega) (by omega) (by omega) qt0 qt1 qt2 qt3
    exact box_clause22 chk_1.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4 hΔ_ne22
  · simp only [List.cons.injEq, and_true] at htup_2; rcases htup_2 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_2.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_3; rcases htup_3 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_3.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_4; rcases htup_4 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_4.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_5; rcases htup_5 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_5.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_6; rcases htup_6 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_6.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_7; rcases htup_7 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_7.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_8; rcases htup_8 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_8.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_9; rcases htup_9 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_9.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_10; rcases htup_10 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_10.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_11; rcases htup_11 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_11.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_12; rcases htup_12 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_12.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_13; rcases htup_13 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_13.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_14; rcases htup_14 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_14.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_15; rcases htup_15 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_15.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_16; rcases htup_16 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_16.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_17; rcases htup_17 with ⟨rfl, rfl, rfl⟩
    have hΔ_ne22 : (∑ d ∈ n.divisors, d) - 2 * n ≠ 2 ∧ (∑ d ∈ n.divisors, d) - 2 * n ≠ 22 := by
      have hn_crt : n = 28338508125 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by rw [hn_eq]; ring
      have hsig_crt : ∑ d ∈ n.divisors, d = 55890767042 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by
        rw [hsig_eq]; simp only [sPE]; ring
      exact crt_no_delta_2_22 28338508125 55890767042 27945383521 24714794057 20354282938 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) crt_e1_4_d2 crt_e1_4_d22 hn_crt hsig_crt hAb_div hn_lt qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 (by omega) (by omega) (by omega) (by omega) (by omega) qt0 qt1 qt2 qt3
    exact box_clause22 chk_17.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4 hΔ_ne22
  · simp only [List.cons.injEq, and_true] at htup_18; rcases htup_18 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_18.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_19; rcases htup_19 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_19.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_20; rcases htup_20 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_20.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_21; rcases htup_21 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_21.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_22; rcases htup_22 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_22.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_23; rcases htup_23 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_23.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_24; rcases htup_24 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_24.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_25; rcases htup_25 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_25.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_26; rcases htup_26 with ⟨rfl, rfl, rfl⟩
    have hΔ_ne22 : (∑ d ∈ n.divisors, d) - 2 * n ≠ 2 ∧ (∑ d ∈ n.divisors, d) - 2 * n ≠ 22 := by
      have hn_crt : n = 708462703125 * (q0 ^ f0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by rw [hn_eq]; ring
      have hsig_crt : ∑ d ∈ n.divisors, d = 1397698554542 * (sPE q0 f0 * sPE q1 f1 * sPE q2 f2 * sPE q3 f3 * sPE q4 f4) := by
        rw [hsig_eq]; simp only [sPE]; ring
      exact crt_no_delta_2_22 708462703125 1397698554542 698849277271 137885905105 119046401613 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) crt_e1_6_d2 crt_e1_6_d22 hn_crt hsig_crt hAb_div hn_lt qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 (by omega) (by omega) (by omega) (by omega) (by omega) qt0 qt1 qt2 qt3
    exact box_clause22 chk_26.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4 hΔ_ne22
  · simp only [List.cons.injEq, and_true] at htup_27; rcases htup_27 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_27.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_28; rcases htup_28 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_28.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_29; rcases htup_29 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_29.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_30; rcases htup_30 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_30.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_31; rcases htup_31 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_31.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
  · simp only [List.cons.injEq, and_true] at htup_32; rcases htup_32 with ⟨rfl, rfl, rfl⟩
    exact box_clause chk_32.down (by decide +kernel) hn_eq hsig_eq hn_pos hAb_div hw qp0 qp1 qp2 qp3 qp4 fp0 fp1 fp2 fp3 fp4 ql0 ql1 ql2 ql3 ql4 qt0 qt1 qt2 qt3 qt4
end BoxClause0
end Erdos470AutoBoxes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  exact Erdos470AutoBoxes.BoxClause0.box