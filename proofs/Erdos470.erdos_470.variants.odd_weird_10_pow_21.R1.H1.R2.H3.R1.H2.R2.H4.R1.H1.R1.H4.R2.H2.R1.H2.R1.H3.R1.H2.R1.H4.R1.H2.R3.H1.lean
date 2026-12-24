import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R3

/-
Use the closure at 25. Below it, lift the central subset-sum interval
from 405p. With a single factor of five the final deficiency and excess
are multiples of six. With two or more factors of five, the size bound
controls the last prime. The small even excesses reduce to 22 (impossible
modulo eleven) and 2, checked by a deficient-prefix search with an extra
factor bound obtained by reducing the divisor sum modulo three.

Uses the interval and near-perfect search of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace FiveValuations

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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

/- ### Verified merged interval-list subset-sum certifier -/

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

private def Cov (N : ℕ) : Prop :=
  ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + 216 * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, 108 ≤ t → t + 108 ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, 108 ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < 108 * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : 108 ≤ x := by
        have h0 : p * 108 = 108 * p := Nat.mul_comm p 108
        have : p * 108 ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + 108 ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + 216) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, 108 ≤ t → t < 108 * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + 216 * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private def rootChk (m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 108 && Nat.ble (s - m - 108) iv.2)

private lemma root_ok {m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk m s l = true) : Cov m := by
  simp only [rootChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have hv := validIvs_subsetSumIvs l (nodup_of_nodupBool h1)
  have hsub : l.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp h2 d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1,h.2⟩
  intro t ht hu
  have := propsum hm
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T,hT,he⟩ := hv iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, he⟩

private lemma repeat_three {m : ℕ} (h5 : 5 ∣ m) (h35 : 35 ≤ m) (hnd : ¬ 3 ∣ m)
    (h0 : Cov (m * 3 ^ 4)) :
    ∀ e, 4 ≤ e → Cov (m * 3 ^ e)
  | 0, he => by omega
  | k+1, he => by
    by_cases hk : k+1 = 4
    · rw [hk]; exact h0
    have ih := repeat_three h5 h35 hnd h0 k (by omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero _))
    have hmp : 0 < m * 3 ^ k := by positivity
    have hmp' : 0 < m * 3 ^ (k+1) := by positivity
    have hdiv : m * 3 ^ k ∣ m * 3 ^ (k+1) := ⟨3, by rw [pow_succ, mul_assoc]⟩
    have hbig : m * 81 ≤ m * 3 ^ k :=
      Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 4 ≤ k))
    have h3 : 3 ∣ m * 3 ^ k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hprop := three_le_prop h3 hmp
    refine cov_lift (by decide) hnd hm 5 ih ?_ ?_ ?_
    · intro c hc
      interval_cases c
      · exact ⟨∅, Finset.empty_subset _, by decide⟩
      · exact ⟨{1}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩), by decide⟩
      · exact ⟨{5}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨h5,hm.ne'⟩), by decide⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono hdiv hmp'.ne'), hs⟩
    · have hh := propsum_mono (dvd_mul_right m (3 ^ k)) hmp.ne'
      have := propsum hm
      omega

private def Res (p n : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ 240 ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {m p n : ℕ} (hp : p.Prime) (hlo : 5 ≤ p) (hhi : p ≤ 79)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n)
    (h3 : 3 ∣ m) (h6 : 100000 ≤ m * p) (hc : Cov (m * p)) :
    ∀ k, 1 ≤ k → Cov (m * p ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hc
  | k + 2, _ => by
    have ih := repeat_prime hp hlo hhi hm hnd hd hres h3 h6 hc (k+1) (by omega)
    have hM : 0 < m * p ^ (k + 1) := by positivity
    have hprop := three_le_prop (dvd_mul_of_dvd_left h3 (p ^ (k + 1))) hM
    have hbig := h6.trans (Nat.mul_le_mul_left m (Nat.le_self_pow (by omega : k + 1 ≠ 0) p))
    refine cov_lift hp hnd hm 240 ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hres c hc
      exact ⟨R, fun d hd' => Nat.mem_divisors.mpr ⟨(hR d hd').trans hd,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨p, by rw [pow_succ _ (k+1), mul_assoc]⟩ (by positivity)), hs⟩
    · have hm3 := three_le_prop h3 hm
      have hb := propsum_mono (dvd_mul_right m (p ^ (k+1))) hM.ne'
      have := propsum hm
      exact le_trans (by omega) (Nat.mul_le_mul_right _ hlo)

private def hit (ivs : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  ivs.any (fun iv => Nat.ble iv.1 t && Nat.ble t iv.2)

private lemma hit_ok {l : List ℕ} (hl : nodupBool l = true) {t : ℕ}
    (h : hit (subsetSumIvs l) t = true) : ∃ R ⊆ l.toFinset, ∑ d ∈ R, d = t := by
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  exact validIvs_subsetSumIvs l (nodup_of_nodupBool hl) iv hiv t hc.1 hc.2

private def resChk (p : ℕ) (l : List ℕ) : Bool :=
  let ivs := subsetSumIvs l
  (List.range p).all (fun c => (List.range 3).any (fun j => hit ivs (c + p * j)))

private lemma res_ok {p m : ℕ} (hp : p ≤ 79) (l : List ℕ) (hn : nodupBool l = true)
    (hd : ∀ d ∈ l, d ∣ m) (h : resChk p l = true) : Res p m := by
  intro c hc
  have h0 := List.all_eq_true.mp h c (List.mem_range.mpr hc)
  obtain ⟨j,hj,ht⟩ := List.any_eq_true.mp h0
  obtain ⟨R,hR,hs⟩ := hit_ok hn ht
  refine ⟨R, fun d h => hd d (List.mem_toFinset.mp (hR h)),?_,?_⟩
  · have hj2 : j ≤ 2 := Nat.le_of_lt_succ (List.mem_range.mp hj)
    have hb := Nat.mul_le_mul hp hj2
    omega
  · rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

private def baseL : List ℕ := [405,135,81,45,27,15,9,5,3,1]

private lemma small_six {n t : ℕ} (hd : 405 ∣ n) (hb : 405 < n) (ht : t < 108) (h6 : 6 ∣ t) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  have chk : (List.range 18).all (fun j => hit (subsetSumIvs baseL) (6*j)) = true := by decide +kernel
  obtain ⟨j,rfl⟩ := h6
  obtain ⟨T,hT,h⟩ := hit_ok (l := baseL) (by decide) (List.all_eq_true.mp chk j (List.mem_range.mpr (by omega)))
  refine ⟨T, ?_, h⟩
  intro d h'
  have hdiv : ∀ d ∈ baseL, d ∣ 405 := by decide
  have hd' := hdiv d (List.mem_toFinset.mp (hT h'))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by decide) hd') hb⟩

private lemma approximate (j : ℕ) (h : j ≤ 110) :
    ∃ U ⊆ (405 : ℕ).properDivisors, (∑ d ∈ U, d) ≤ j ∧ j ≤ (∑ d ∈ U, d) + 1 := by
  have cert : ∀ i : Fin 111, (subsetSumIvs baseL.tail).any
      (fun iv => Nat.ble iv.1 iv.2 && Nat.ble iv.1 i.val && Nat.ble i.val (iv.2 + 1)) = true := by decide +kernel
  obtain ⟨iv,hiv,hl⟩ := List.any_eq_true.mp (cert ⟨j,by omega⟩)
  change (Nat.ble iv.1 iv.2 && Nat.ble iv.1 j && Nat.ble j (iv.2 + 1)) = true at hl
  simp only [Bool.and_eq_true, Nat.ble_eq] at hl
  have hv := validIvs_subsetSumIvs baseL.tail (by decide) iv hiv
  obtain ⟨U,hU,hs⟩ := hv (min j iv.2) (by omega) (by omega)
  have hsubl : ∀ d ∈ baseL.tail, 405 % d = 0 ∧ d < 405 := by decide
  refine ⟨U, ?_, by omega, by omega⟩
  intro d hd
  have hd' := hsubl d (List.mem_toFinset.mp (hU hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd'.1,hd'.2⟩

private lemma low_q {M q k t : ℕ} (hp : q.Prime) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hbig : 2*q + 216 ≤ ∑ d ∈ M.properDivisors, d)
    (ht : 108 ≤ t) (ht' : t < 108*q + (108 + 2*q)) :
    ∃ U ⊆ (M * q ^ (k + 1)).properDivisors, ∑ d ∈ U, d = t := by
  let j := (t - 108) / q
  have hj : j ≤ 110 := by
    apply Nat.le_of_lt_succ
    exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
  obtain ⟨U,hU,hlo,hhi⟩ := approximate j hj
  have hsub := hU.trans (prop_mono hd hM.ne')
  have hl : q * (∑ d ∈ U, d) ≤ t - 108 :=
    (Nat.mul_le_mul_left _ hlo).trans (Nat.mul_div_le _ _)
  have hh : t - 108 < q * (j + 1) := by
    rw [Nat.mul_succ]
    have hh := Nat.mod_add_div (t - 108) q
    have hm := Nat.mod_lt (t - 108) hp.pos
    unfold j
    omega
  have hupper := Nat.mul_le_mul_left q hhi
  rw [Nat.mul_add] at hupper
  obtain ⟨T,hT,hs⟩ := hcov (t - q * ∑ d ∈ U, d) (by omega) (by rw [Nat.mul_succ] at hh; omega)
  have hdis : Disjoint T (U.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro d ht hu
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    exact hnd ((dvd_mul_right q x).trans (Nat.mem_properDivisors.mp (hT ht)).1)
  refine ⟨T ∪ U.image (q * ·), ?_, ?_⟩
  · rw [(prop_eq (k := k) hp hnd hM).1]
    exact Finset.union_subset_union (hT.trans Nat.properDivisors_subset_divisors)
      (Finset.image_mono _ (hsub.trans (prop_mono (N := M * q ^ k) ⟨q ^ k, rfl⟩ (Nat.mul_ne_zero hM.ne' (pow_pos hp.pos _).ne'))))
  · rw [Finset.sum_union hdis, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      ← Finset.mul_sum, hs]
    omega

private lemma cov_qlift {M q : ℕ} (hq : q.Prime) (hq9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hd : 405 ∣ M)
    (hM : 0 < M) (hcov : Cov M) (hlarge : 10000 ≤ M) (hbig : 2 * q + 216 ≤ ∑ d ∈ M.properDivisors, d) :
    ∀ e, Cov (M * q ^ e)
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cov_qlift hq hq9 hnd hd hM hcov hlarge hbig k
    refine cov_lift hq hnd hM (108 + 2 * q) ih ?_ ?_ ?_
    · intro c hc
      have hlo : 108 < q * (108 / q + 1) := by
        rw [Nat.mul_succ]
        have := Nat.mod_add_div 108 q
        have := Nat.mod_lt 108 hq.pos
        omega
      have hhi := Nat.mul_div_le 108 q
      obtain ⟨T,hT,hs⟩ := hcov (c + q * (108 / q + 1)) (by omega) (by rw [Nat.mul_succ]; omega)
      refine ⟨T,hT.trans Nat.properDivisors_subset_divisors,by rw [Nat.mul_succ] at hs; omega,?_⟩
      rw [hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro t ht hlt
      exact low_q hq hnd hd hM hcov hbig ht hlt
    · have h1 := propsum_mono (d := M) (N := M * q ^ k) ⟨q ^ k, rfl⟩
        (Nat.mul_ne_zero hM.ne' (pow_pos hq.pos _).ne')
      have h2 := propsum hM
      have h3 := three_le_prop ((by decide : 3 ∣ 405).trans hd) hM
      have aux := Nat.mul_le_mul_right ((∑ d ∈ M.properDivisors, d) - 216) hq9
      rw [Nat.mul_sub, Nat.mul_sub] at aux
      have hx := Nat.mul_le_mul_left q (show 216 ≤ ∑ d ∈ M.properDivisors, d by omega)
      have hy := Nat.mul_le_mul_left q h1
      omega

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma root_test {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h79 : p ≤ 79)
    (l : List ℕ) (hr : rootChk (405*p) (726*(1+p)) l = true) (hs : resChk p baseL = true) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have hh : ∑ d ∈ (405*p).divisors, d = 726*(1+p) := by
    rw [show 405*p = 3 ^ 4 * 5 ^ 1 * p ^ 1 by ring,
      sig_mul_pow hp (no_prod hp (not_dvd_pow hp (by decide) (by omega)) (not_dvd_pow hp (by decide) (by omega))),
      sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
    rw [sigmaPE_succ_eq p 0]
    change 726 * (1 + p * 1) = _
    rw [mul_one]
  rw [show 5 * p * 3 ^ 4 = 405*p by ring]
  exact ⟨root_ok (by omega) hh l hr, res_ok h79 baseL (by decide) (by decide) hs⟩

private lemma root_cases {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (h15 : p < 25) :
    Cov (5 * p * 3 ^ 4) ∧ Res p 405 := by
  have wh : ∀ i ∈ Finset.Ico 11 25, Nat.Prime i → i = 11 ∨ i = 13 ∨ i = 17 ∨ i = 19 ∨ i = 23 := by decide
  have h7 : 7 ≤ p := by omega
  have h79 : p ≤ 79 := by omega
  rcases wh p (Finset.mem_Ico.mpr ⟨h11,h15⟩) hp with rfl|rfl|rfl|rfl|rfl
  · exact root_test hp h7 h79 [1485, 891, 495, 405, 297, 165, 135, 99, 81, 55, 45, 33, 27, 15, 11, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [1755, 1053, 585, 405, 351, 195, 135, 117, 81, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [2295, 1377, 765, 459, 405, 255, 153, 135, 85, 81, 51, 45, 27, 17, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [2565, 1539, 855, 513, 405, 285, 171, 135, 95, 81, 57, 45, 27, 19, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)
  · exact root_test hp h7 h79 [3105, 1863, 1035, 621, 405, 345, 207, 135, 115, 81, 69, 45, 27, 23, 15, 9, 5, 3, 1] (by decide +kernel) (by decide +kernel)

private lemma initial {e a p b : ℕ} (hp : p.Prime) (h7 : 11 ≤ p) (h15 : p < 25)
    (he : 7 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Cov (3 ^ e * 5 ^ a * p ^ b) ∧ 120000 ≤ 3 ^ e * 5 ^ a * p ^ b ∧ 405 ∣ 3 ^ e * 5 ^ a * p ^ b := by
  have h79 : p ≤ 79 := by omega
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have n3p : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq h3 hp).mp h)
  have n5p : ¬ 5 ∣ p := fun h => (by omega : 5 ≠ p) ((Nat.prime_dvd_prime_iff_eq h5 hp).mp h)
  have hp0 := hp.pos
  have he0 : 2187 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide : 0 < 3) he
  have ha0 := pow_ge_self (q := 5) (by decide) ha
  have hb0 := pow_ge_self hp.pos hb
  have h81 : 81 ∣ 3 ^ e := pow_dvd_pow 3 (by omega : 4 ≤ e)
  have h405 : 405 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul h81 (dvd_pow_self 5 (by omega : a ≠ 0))
  obtain ⟨hraw,hres⟩ := root_cases hp h7 h15
  have c3 := repeat_three (dvd_mul_right 5 p) (by omega) (no_prod h3 (by decide) n3p) hraw e (by omega)
  rw [show 5 * p * 3 ^ e = 3 ^ e * p * 5 by ring] at c3
  have rp : Res 5 81 := res_ok (by decide) [81,27,9,3,1] (by decide) (by decide) (by decide +kernel)
  have c5 := repeat_prime h5 le_rfl (by decide) (by positivity) (no_prod h5 (not_dvd_pow h5 h3 (by decide)) n5p)
    (dvd_mul_of_dvd_left h81 p) rp (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : e ≠ 0)) p)
    (by have := Nat.mul_le_mul he0 h7; omega) c3 a ha
  rw [show 3 ^ e * p * 5 ^ a = 3 ^ e * 5 ^ a * p by ring] at c5
  have hm := Nat.mul_le_mul he0 ha0
  have hm' := Nat.mul_le_mul hm h7
  exact ⟨repeat_prime hp (by omega) h79 (by positivity) (no_prod hp (not_dvd_pow hp h3 (by omega))
    (not_dvd_pow hp h5 (by omega))) h405 hres ((by decide : 3 ∣ 405).trans h405) (by omega) c5 b hb,
    le_trans (by omega) (Nat.mul_le_mul_left _ hb0), dvd_mul_of_dvd_left h405 _⟩

private lemma bound_sum {M : ℕ} (hd : 405 ∣ M) (hm : 0 < M) :
    M ≤ 2 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨d,rfl⟩ := (by decide : 15 ∣ 405).trans hd
  have h : ({3 * d,5 * d} : Finset ℕ) ⊆ (15 * d).properDivisors := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact Nat.mem_properDivisors.mpr ⟨⟨5, by ring⟩, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨3, by ring⟩, by omega⟩
  have ht := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) h
  rw [Finset.sum_pair (by omega)] at ht
  omega

private lemma advance {M q a : ℕ} (hM : Cov M) (hm : 10000 ≤ M) (hd : 405 ∣ M)
    (hq : q.Prime) (h9 : 9 ≤ q) (hnd : ¬ q ∣ M) (hbound : 4 * q + 432 ≤ M) : Cov (M * q ^ a) := by
  have pos : 0 < M := by omega
  have hs := bound_sum hd pos
  exact cov_qlift hq h9 hnd hd pos hM hm (by omega) a

private lemma last_prime {M q a : ℕ} (hm : 10000 ≤ M) (hd : 405 ∣ M) (hq : q.Prime)
    (hnd : ¬ q ∣ M) (hq9 : 9 ≤ q) (h6 : 6 ∣ ∑ d ∈ M.divisors, d) (hdef : M.Deficient)
    (hab : (M * q ^ a).Abundant) : 2 * q + 216 ≤ ∑ d ∈ M.properDivisors, d := by
  let S := ∑ d ∈ M.divisors, d
  have hsum := propsum (by omega : 0 < M)
  unfold Nat.Deficient at hdef
  have hgap : S + 6 ≤ 2 * M := by
    have h3 : 3 ∣ M := (by decide : 3 ∣ 405).trans hd
    have h6' : 6 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h3
    unfold S
    omega
  have pos : 0 < q ^ a := pow_pos hq.pos _
  have hsum' := propsum (Nat.mul_pos (by omega : 0 < M) pos)
  rw [sig_mul_pow hq hnd] at hsum'
  unfold Nat.Abundant at hab
  have hab' : 2 * M * q ^ a < S * sigmaPE q a := by
    unfold S
    rw [mul_assoc]
    omega
  have hs : 2 * M * (q - 1) < S * q := by
    exact Nat.lt_of_mul_lt_mul_right (calc 2 * M * (q - 1) * q ^ a = 2 * M * q ^ a * (q - 1) := by ring
      _ < S * sigmaPE q a * (q - 1) := Nat.mul_lt_mul_of_pos_right hab' (by have := hq.two_le; omega)
      _ = S * (sigmaPE q a * (q - 1)) := by ring
      _ ≤ S * (q * q ^ a) := Nat.mul_le_mul_left _ (sigmaPE_mul_sub_lt hq.pos a).le
      _ = S * q * q ^ a := by ring)
  have hu := Nat.mul_le_mul_right q hgap
  rw [Nat.add_mul] at hu
  rw [Nat.mul_sub, Nat.mul_one] at hs
  have hu' : 7 * M < 4 * S := by
    by_contra! hsmall
    have ha' := Nat.mul_le_mul_right q hsmall
    have hq' := Nat.mul_le_mul_left M hq9
    rw [Nat.mul_assoc, Nat.mul_assoc] at ha'
    rw [Nat.mul_assoc] at hs
    omega
  change (∑ d ∈ M.properDivisors, d) + M = S at hsum
  omega

private lemma five_once {n p : ℕ} (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hbig : 80000 < n) (h3 : 3 ^ 5 ∣ n) (hp : p.Prime) (hpd : p ∣ n)
    (h11 : 11 ≤ p) (h14 : p < 15) (h25 : 25 ∣ n) : False := by
  have hall : ∀ i ∈ Finset.Ico 11 15, Nat.Prime i → i = 11 ∨ i = 13 := by decide
  have h := hall p (Finset.mem_Ico.mpr ⟨h11,h14⟩) hp
  have hc : Nat.Coprime (3 ^ 5 * 5 ^ 2) p := by rcases h with rfl|rfl <;> decide
  have hd : 3 ^ 5 * 5 ^ 2 * p ∣ n := hc.mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime (3 ^ 5) (5 ^ 2)).mul_dvd_of_dvd_of_dvd h3 h25) hpd
  have hs := hdef _ (Nat.mem_properDivisors.mpr ⟨hd,by omega⟩)
  have ht := propsum (by omega : 0 < 3 ^ 5 * 5 ^ 2 * p)
  rw [show 3 ^ 5 * 5 ^ 2 * p = 3 ^ 5 * 5 ^ 2 * p ^ 1 by ring,
    sig_mul_pow hp (by rcases h with rfl|rfl <;> decide), sig_mul_pow (by decide) (by decide),
    sum_divisors_prime_pow_eq_sigmaPE (by decide), pow_one] at ht
  change (∑ d ∈ (3 ^ 5 * 5 ^ 2 * p).properDivisors, d) + 3 ^ 5 * 5 ^ 2 * p =
    364 * 31 * (1 + p ^ 1) at ht
  rw [pow_one] at ht
  unfold Nat.Deficient at hs
  omega

private lemma sig_all { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 7 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z) :
    ∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d =
      sigmaPE 3 e * sigmaPE 5 a * sigmaPE p b * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  exact s6

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma small_even {p n t : ℕ} (hp : p.Prime) (hp1 : 17 ≤ p) (hp2 : p < 25)
    (hd : 2025 * p ∣ n) (hb : 2025 * p < n) (ht : t < 108) (h2 : 2 ∣ t) (ht2 : t ≠ 2) (ht22 : t ≠ 22) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  let L := [81,75,45,27,25,15,9,5,3,1,p]
  have wh : ∀ i ∈ Finset.Ico 17 25, Nat.Prime i → i = 17 ∨ i = 19 ∨ i = 23 := by decide
  have h := wh p (Finset.mem_Ico.mpr ⟨hp1,hp2⟩) hp
  have hdiv : ∀ d ∈ L, d ∣ 2025 * p := by rcases h with rfl|rfl|rfl <;> unfold L <;> decide
  have nd : nodupBool L = true := by rcases h with rfl|rfl|rfl <;> unfold L <;> decide
  have chk : ∀ j ∈ Finset.range 54, 2*j ≠ 2 → 2*j ≠ 22 → hit (subsetSumIvs L) (2*j) = true := by
    rcases h with rfl|rfl|rfl <;> unfold L <;> decide +kernel
  obtain ⟨j,rfl⟩ := h2
  obtain ⟨T,hT,h'⟩ := hit_ok (l := L) nd (chk j (Finset.mem_range.mpr (by omega)) ht2 ht22)
  refine ⟨T, ?_, h'⟩
  intro d h''
  have hd' := hdiv d (List.mem_toFinset.mp (hT h''))
  exact Nat.mem_properDivisors.mpr ⟨hd'.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd') hb⟩

/- ### Near-perfect search: semantics -/

private def NB : ℕ := 10 ^ 21

private def Ds : List ℕ := [2]

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | u, s, _, [] => s = 2 * (19683 * u) + D ∧ 19683 * u < NB
  | u, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * sigmaPE q e < 2 * (19683 * (u * q ^ e))) ∧
      Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys

private def Good (k u s lo hi : ℕ) : Prop :=
  0 < u → s < 2 * (19683 * u) → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k →
    (∀ x ∈ ys.head?, x.1 < hi) → Sol D u s lo ys → False

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), Sol D u s lo ys →
    ∃ W T, s * W = 2 * (19683 * (u * T)) + D ∧ 19683 * (u * T) < NB ∧ lo ^ ys.length ≤ T ∧
      (∀ b, 2 ≤ b → b ≤ lo → W * (b - 1) ^ ys.length ≤ T * b ^ ys.length) ∧ 0 < T ∧
      (∀ x ∈ ys.head?, x.1 ≤ T)
  | [], u, s, lo, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, by simp, ?_, by norm_num, by simp⟩
    intro b _ _; simp
  | (q, e) :: ys, u, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨sigmaPE q e * W, q ^ e * T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc s * (sigmaPE q e * W) = s * sigmaPE q e * W := by ring
        _ = 2 * (19683 * (u * q ^ e * T)) + D := hW
        _ = 2 * (19683 * (u * (q ^ e * T))) + D := by ring
    · calc 19683 * (u * (q ^ e * T)) = 19683 * (u * q ^ e * T) := by ring
        _ < NB := hsz
    · have h1 : lo ^ ys.length ≤ (q + 2) ^ ys.length := Nat.pow_le_pow_left (by omega) _
      have h2 : lo ≤ q ^ e := le_trans hlo hqe
      calc lo ^ ((q, e) :: ys).length = lo * lo ^ ys.length := by
            simp [List.length_cons, pow_succ, Nat.mul_comm]
        _ ≤ q ^ e * T := Nat.mul_le_mul h2 (le_trans h1 hpow)
    · intro b hb hblo
      have hA : sigmaPE q e * (b - 1) < q ^ e * b := sigmaPE_mul_sub_lt_of_le hb (by omega) e
      have hB := hrat b hb (by omega)
      calc sigmaPE q e * W * (b - 1) ^ ((q, e) :: ys).length
          = (sigmaPE q e * (b - 1)) * (W * (b - 1) ^ ys.length) := by
            simp only [List.length_cons, pow_succ]; ring
        _ ≤ (q ^ e * b) * (T * b ^ ys.length) := Nat.mul_le_mul hA.le hB
        _ = q ^ e * T * b ^ ((q, e) :: ys).length := by
            simp only [List.length_cons, pow_succ]; ring
    · exact Nat.mul_pos (pow_pos hq.pos e) hT
    · intro x hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact le_trans hqe (Nat.le_mul_of_pos_right _ hT)

private lemma sol_lo {D u s lo lo' q e : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ((q, e) :: ys)) (hl : lo' ≤ q) : Sol D u s lo' ((q, e) :: ys) :=
  ⟨hl, h.2⟩

private lemma Ds_pos {D : ℕ} (hD : D ∈ Ds) : 0 < D := by
  simp only [Ds, List.mem_cons, List.mem_nil_iff, or_false] at hD
  omega

/- abundance and size consequences at a loop position q ≤ lo -/
private lemma sol_cond {D u s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D u s lo ys) :
    2 * (19683 * u) * (q - 1) ^ ys.length < s * q ^ ys.length ∧ 19683 * u * q ^ ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hpow, hrat, hT, _⟩ := sol_total D ys u s lo h
  have hr := hrat q hq hql
  have hqk : q ^ ys.length ≤ T := le_trans (Nat.pow_le_pow_left hql _) hpow
  constructor
  · have hpos : 0 < (q - 1) ^ ys.length := pow_pos (by omega) _
    have h1 : 2 * (19683 * (u * T)) * (q - 1) ^ ys.length < s * W * (q - 1) ^ ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * (q - 1) ^ ys.length ≤ s * (T * q ^ ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hr
    have h3 : T * (2 * (19683 * u) * (q - 1) ^ ys.length) < T * (s * q ^ ys.length) := by
      calc T * (2 * (19683 * u) * (q - 1) ^ ys.length)
          = 2 * (19683 * (u * T)) * (q - 1) ^ ys.length := by ring
        _ < s * (T * q ^ ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * q ^ ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · calc 19683 * u * q ^ ys.length ≤ 19683 * u * T := Nat.mul_le_mul_left _ hqk
      _ = 19683 * (u * T) := by ring
      _ < NB := hsz

/- the node filters are implied by a solution -/
private lemma sol_filter {D u s lo : ℕ} {ys : List (ℕ × ℕ)}
    (h : Sol D u s lo ys) : Nat.gcd s (2 * (19683 * u)) ∣ D := by
  obtain ⟨W,T,hW,-,-,-,-,-⟩ := sol_total D ys u s lo h
  let g := Nat.gcd s (2 * (19683 * u))
  have hs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [hW] at hs
  have hu : g ∣ 2 * (19683 * (u * T)) := by
    rw [show 2 * (19683 * (u * T)) = 2 * (19683 * u) * T by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right s (2 * (19683 * u))) T
  exact (Nat.dvd_add_right hu).mp hs

/- ### Near-perfect search: checker -/

private def wheelB (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0)

private def okB (u s : ℕ) : Bool :=
  (Ds.any fun D => Nat.beq (D % Nat.gcd s (2 * (19683 * u))) 0) && Nat.blt s (2 * (19683 * u))

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (u s lo D : ℕ) : Bool :=
  let m := 19683 * u
  let d := 2 * m - s
  let q0 := (s - D + d - 1) / d
  let qlo := if Nat.ble lo q0 then q0 else lo
  let qhi := (s - 1) / d + 1
  lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (u s lo : ℕ) : Bool :=
  Ds.all (lastD u s lo)

-- If the remaining exponents are all one, reduction mod 3 forces
-- every remaining prime to be 1 mod 3, since the target excess is two.
private lemma sol_extra (q : ℕ) (hq : 11 ≤ q) : ∀ (ys : List (ℕ × ℕ)) (u s lo : ℕ), q ≤ lo →
    Sol 2 u s lo ys → (s * 2 ^ ys.length) % 3 = 2 ∨ 19683 * u * q ^ (ys.length + 1) < NB
  | [], _, _, _, _, h => by
    left
    rw [List.length_nil, pow_zero, mul_one, h.1]
    omega
  | (p,e) :: ys, u, s, lo, hqlo, h => by
    obtain ⟨hlo,hp,he,_,ht⟩ := h
    have hqp : q ≤ p := le_trans hqlo hlo
    rw [List.length_cons]
    by_cases he1 : e = 1
    · subst e
      rcases sol_extra q hq ys _ _ _ (by omega) ht with heq|hlt
      · left
        rw [show sigmaPE p 1 = 1 + p by simp [sigmaPE],mul_right_comm] at heq
        have hne : p % 3 ≠ 0 := by
          intro h0
          exact (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0))
        have hr : p % 3 = 1 := by
          by_contra! h1
          have hb : (1 + p) % 3 = 0 := by omega
          rw [Nat.mul_mod, hb, mul_zero] at heq
          contradiction
        rw [pow_succ, ← mul_assoc, Nat.mul_mod]
        rw [Nat.mul_mod, show (1+p) % 3 = 2 by omega] at heq
        exact heq
      · right
        rw [pow_one] at hlt
        calc 19683 * u * q ^ (ys.length + 1 + 1) = 19683 * (u * q) * q ^ (ys.length + 1) := by ring
          _ ≤ 19683 * (u * p) * q ^ (ys.length + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqp))
          _ < NB := hlt
    · right
      obtain ⟨W,T,_,hsz,hpow,_,_,_⟩ := sol_total 2 ys _ _ _ ht
      have hp2 : q ^ 2 ≤ p ^ e := (Nat.pow_le_pow_left hqp 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
      have hT : q ^ ys.length ≤ T := (Nat.pow_le_pow_left (by omega : q ≤ p + 2) _).trans hpow
      calc 19683 * u * q ^ (ys.length + 1 + 1) = 19683 * (u * q ^ 2 * q ^ ys.length) := by ring
        _ ≤ 19683 * (u * p ^ e * T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) hT)
        _ < NB := hsz

private def condB (k u s q : ℕ) : Bool :=
  Nat.blt (2 * (19683 * u) * (q - 1) ^ k) (s * q ^ k) && Nat.blt (19683 * u * q ^ k) NB &&
    (Nat.beq ((s * 2 ^ k) % 3) 2 || Nat.blt (19683 * u * q ^ (k+1)) NB)

private def eLoop (k u s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (19683 * u * pe * q ^ (k - 1)) NB then
      (if okB (u * pe) (s * se) then next (u * pe) (s * se) (q + 2) else true) &&
        eLoop k u s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (k u s hi : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if Nat.blt q hi && condB k u s q then
      (if wheelB q then eLoop k u s next q 80 q (1 + q) else true) && qLoop k u s hi next f (q + 2)
    else true

private def skipB (sk : List (ℕ × ℕ × ℕ × ℕ)) (k u s lo : ℕ) : Bool :=
  sk.any fun x => Nat.beq x.1 k && Nat.beq x.2.1 u && Nat.beq x.2.2.1 s && Nat.beq x.2.2.2 lo

private def chkN (sk : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | 1, u, s, lo, _ => leafB u s lo
  | k + 2, u, s, lo, hi => qLoop (k + 2) u s hi
      (fun u' s' lo' => skipB sk (k + 1) u' s' lo' || chkN sk (k + 1) u' s' lo' NB) 1000000000 lo

/- ### Near-perfect search: soundness -/

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma okB_of {D u s : ℕ} (hD : D ∈ Ds) (hd : Nat.gcd s (2 * (19683 * u)) ∣ D)
    (hlt : s < 2 * (19683 * u)) : okB u s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq]
  exact ⟨List.any_eq_true.mpr ⟨D,hD,by simp only [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hd⟩, hlt⟩

private lemma wheelB_of {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) : wheelB q = true := by
  have hne : ∀ p, p.Prime → p ≤ 7 → q % p ≠ 0 := by
    intro p hp hp7 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by norm_num) (by norm_num)
  have h5 := hne 5 (by norm_num) (by norm_num)
  have h7 := hne 7 (by norm_num) (by norm_num)
  simp only [wheelB, beqF h3, beqF h5, beqF h7]; rfl

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → j ≤ e → lastE m s D q f pe se = true →
      s * sigmaPE q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe]; simp only [sigmaPE]; rw [pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * sigmaPE q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := sigmaPE_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := sigmaPE_ge_pow (r + 1) e'
  set Y := sigmaPE (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : sigmaPE (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    simp only [sigmaPE, Y, Z]; rw [pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma leaf_sound {u s lo hi : ℕ} (h : leafB u s lo = true) : Good 1 u s lo hi := by
  intro _ hdef D hD ys hlen _ hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD u s lo D = true := List.all_eq_true.mp h D hD
    have hD0 := Ds_pos hD
    have heq' : s * sigmaPE q e = 2 * (19683 * u) * q ^ e + D := by
      rw [heq]; ring
    have hsz' : 19683 * u * q ^ e < NB := by
      calc 19683 * u * q ^ e = 19683 * (u * q ^ e) := by ring
        _ < NB := hsz
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    simp only [lastD] at hD'
    have hq0 : (if Nat.ble lo ((s - D + (2 * (19683 * u) - s) - 1) / (2 * (19683 * u) - s)) = true then
        (s - D + (2 * (19683 * u) - s) - 1) / (2 * (19683 * u) - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz' 80 1 q (1 + q) (pow_one q).symm
      (by simp [sigmaPE]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {k' u s q : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k')
    (hq : q.Prime) (hu : 0 < u)
    (hnext : ∀ u' s', next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = sigmaPE q j → eLoop (k' + 1) u s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * sigmaPE q e < 2 * (19683 * (u * q ^ e)) →
        Sol D (u * q ^ e) (s * sigmaPE q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hpow, -, hT, hhd⟩ := sol_total D ys _ _ _ hsol
    subst hpe hse
    by_cases hb : Nat.blt (19683 * u * q ^ j * q ^ k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hpos : 0 < u * q ^ j := Nat.mul_pos hu (pow_pos hq.pos _)
        have hok := okB_of hD (sol_filter hsol) hdef
        have h1 := h.1
        rw [if_pos hok] at h1
        refine hnext _ _ h1 hpos hdef D hD ys hlen ?_ hsol
        intro x hx
        have hx1 := hhd x hx
        have : T ≤ 19683 * (u * q ^ j * T) := by
          have hp : 0 < 19683 * (u * q ^ j) := by positivity
          calc T = 1 * T := (one_mul T).symm
            _ ≤ 19683 * (u * q ^ j) * T := Nat.mul_le_mul_right T hp
            _ = 19683 * (u * q ^ j * T) := by ring
        omega
      · exact eLoop_sound hk hq hu hnext f (j + 1) (q ^ j * q) (sigmaPE q j + q ^ j * q)
          (by rw [pow_succ]) (by simp only [sigmaPE]; rw [pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : q ^ k' ≤ T := by
        rw [← hlen]; exact le_trans (Nat.pow_le_pow_left (by omega) _) hpow
      have h3 : 19683 * u * q ^ j * q ^ k' ≤ 19683 * (u * q ^ e * T) := by
        calc 19683 * u * q ^ j * q ^ k' ≤ 19683 * u * q ^ e * T :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
          _ = 19683 * (u * q ^ e * T) := by ring
      omega

private lemma qLoop_sound {k' u s hi : ℕ} {next : ℕ → ℕ → ℕ → Bool} (hk : 1 ≤ k') (hu : 0 < u)
    (hnext : ∀ q u' s', q % 2 = 1 → 11 ≤ q → next u' s' (q + 2) = true → Good k' u' s' (q + 2) NB) :
    ∀ (f q : ℕ), q % 2 = 1 → 11 ≤ q → qLoop (k' + 1) u s hi next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → (∀ x ∈ ys.head?, x.1 < hi) →
        Sol D u s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h11, h => by
    intro D hD ys hlen hhd hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    have hhd' : q1 < hi := hhd (q1, e1) (by simp)
    by_cases hb : (Nat.blt q hi && condB (k' + 1) u s q) = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheelB_of hq h11)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hk hq hu (hnext q · · hodd h11) 80 1 q (1 + q) (pow_one q).symm
          (by simp [sigmaPE]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hk hu hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen hhd
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      have hD0 := Ds_pos hD
      obtain ⟨c1, c2⟩ := sol_cond (lo := q) (q := q) hD0 (by omega) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      have hqh : q < hi := lt_of_le_of_lt hsol.1 hhd'
      have hD2 : D = 2 := by simpa [Ds] using hD
      subst D
      have hx := sol_extra q h11 _ _ _ _ le_rfl hsol
      rw [hlen] at hx
      simp only [condB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]
      exact ⟨hqh, ⟨c1, c2⟩, hx⟩

private lemma chkN_sound (sk : List (ℕ × ℕ × ℕ × ℕ))
    (hsk : ∀ x ∈ sk, Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) :
    ∀ (k u s lo hi : ℕ), chkN sk k u s lo hi = true → lo % 2 = 1 → 11 ≤ lo → Good k u s lo hi
  | 0, _, _, _, _, h, _, _ => by simp [chkN] at h
  | 1, u, s, lo, hi, h, _, _ => leaf_sound h
  | k + 2, u, s, lo, hi, h, hodd, h11 => by
    intro hu hdef D hD ys hlen hhd hsol
    refine qLoop_sound (k' := k + 1) (by omega) hu ?_ 1000000000 lo hodd h11 h D hD ys hlen hhd hsol
    intro q u' s' hq hq11 hn
    rcases Bool.or_eq_true_iff.mp hn with hskp | hc
    · obtain ⟨x, hx, hxe⟩ := List.any_eq_true.mp hskp
      simp only [Bool.and_eq_true, Nat.beq_eq] at hxe
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxe
      have := hsk x hx
      rw [h1, h2, h3, h4] at this
      exact this
    · exact chkN_sound sk hsk (k + 1) u' s' (q + 2) NB hc (by omega) (by omega)

private lemma good_split {k u s lo h hi : ℕ} (h1 : Good k u s lo h) (h2 : Good k u s h hi) :
    Good k u s lo hi := by
  intro hu hdef D hD ys hlen hhd hsol
  rcases ys with _ | ⟨⟨q, e⟩, ys⟩
  · exact h1 hu hdef D hD [] hlen (by simp) hsol
  · by_cases hq : q < h
    · exact h1 hu hdef D hD _ hlen (by simpa using hq) hsol
    · exact h2 hu hdef D hD _ hlen hhd (sol_lo hsol (by omega))

private lemma sk_nil : ∀ x ∈ ([] : List (ℕ × ℕ × ℕ × ℕ)), Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB := by simp

private lemma sk_cons {x : ℕ × ℕ × ℕ × ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (h : Good x.1 x.2.1 x.2.2.1 x.2.2.2 NB) (t : ∀ y ∈ l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB) :
    ∀ y ∈ x :: l, Good y.1 y.2.1 y.2.2.1 y.2.2.2 NB := List.forall_mem_cons.2 ⟨h, t⟩

private lemma good_of_okB {k u s lo hi : ℕ} (h : okB u s = false) : Good k u s lo hi := by
  intro _ hdef D hD ys _ _ hsol
  rw [okB_of hD (sol_filter hsol) hdef] at h
  cases h

/- ### Coverage of proper divisors -/

private theorem near0 : Good 3 49773025 1959272898484 85 NB :=
  (chkN_sound [] sk_nil 3 49773025 1959272898484 85 NB (by decide +kernel) rfl (by decide))

private theorem near1 : Good 3 57229225 2250930042988 91 NB :=
  (chkN_sound [] sk_nil 3 57229225 2250930042988 91 NB (by decide +kernel) rfl (by decide))

private theorem near2 : Good 2 34124130175 1343250300345536 465 NB :=
  (chkN_sound [] sk_nil 2 34124130175 1343250300345536 465 NB (by decide +kernel) rfl (by decide))

private theorem near3 : Good 2 35450770225 1395359148203768 483 NB :=
  (chkN_sound [] sk_nil 2 35450770225 1395359148203768 483 NB (by decide +kernel) rfl (by decide))

private theorem near4 : Good 2 35892983575 1412728764156512 489 NB :=
  (chkN_sound [] sk_nil 2 35892983575 1412728764156512 489 NB (by decide +kernel) rfl (by decide))

private theorem near5 : Good 2 36335196925 1430098380109256 495 NB :=
  (chkN_sound [] sk_nil 2 36335196925 1430098380109256 495 NB (by decide +kernel) rfl (by decide))

private theorem near6 : Good 2 38546263675 1516946459872976 525 NB :=
  (chkN_sound [] sk_nil 2 38546263675 1516946459872976 525 NB (by decide +kernel) rfl (by decide))

private theorem near7 : Good 2 39872903725 1569055307731208 543 NB :=
  (chkN_sound [] sk_nil 2 39872903725 1569055307731208 543 NB (by decide +kernel) rfl (by decide))

private theorem near8 : Good 2 40315117075 1586424923683952 549 NB :=
  (chkN_sound [] sk_nil 2 40315117075 1586424923683952 549 NB (by decide +kernel) rfl (by decide))

private theorem near9 : Good 2 42083970475 1655903387494928 573 NB :=
  (chkN_sound [] sk_nil 2 42083970475 1655903387494928 573 NB (by decide +kernel) rfl (by decide))

private theorem near10 : Good 2 44295037225 1742751467258648 603 NB :=
  (chkN_sound [] sk_nil 2 44295037225 1742751467258648 603 NB (by decide +kernel) rfl (by decide))

private theorem near11 : Good 2 44737250575 1760121083211392 609 NB :=
  (chkN_sound [] sk_nil 2 44737250575 1760121083211392 609 NB (by decide +kernel) rfl (by decide))

private theorem near12 : Good 2 49159384075 1933817242738832 669 NB :=
  (chkN_sound [] sk_nil 2 49159384075 1933817242738832 669 NB (by decide +kernel) rfl (by decide))

private theorem near13 : Good 2 49601597425 1951186858691576 675 NB :=
  (chkN_sound [] sk_nil 2 49601597425 1951186858691576 675 NB (by decide +kernel) rfl (by decide))

private theorem near14 : Good 2 50928237475 2003295706549808 693 NB :=
  (chkN_sound [] sk_nil 2 50928237475 2003295706549808 693 NB (by decide +kernel) rfl (by decide))

private theorem near15 : Good 2 51370450825 2020665322502552 699 NB :=
  (chkN_sound [] sk_nil 2 51370450825 2020665322502552 699 NB (by decide +kernel) rfl (by decide))

private theorem near16 : Good 2 51812664175 2038034938455296 705 NB :=
  (chkN_sound [] sk_nil 2 51812664175 2038034938455296 705 NB (by decide +kernel) rfl (by decide))

private theorem near17 : Good 3 73702225 2894935992124 103 NB :=
  (good_split (chkN_sound [(2, 34124130175, 1343250300345536, 465), (2, 35450770225, 1395359148203768, 483), (2, 35892983575, 1412728764156512, 489), (2, 36335196925, 1430098380109256, 495), (2, 38546263675, 1516946459872976, 525), (2, 39872903725, 1569055307731208, 543), (2, 40315117075, 1586424923683952, 549), (2, 42083970475, 1655903387494928, 573), (2, 44295037225, 1742751467258648, 603), (2, 44737250575, 1760121083211392, 609)] (sk_cons near2 (sk_cons near3 (sk_cons near4 (sk_cons near5 (sk_cons near6 (sk_cons near7 (sk_cons near8 (sk_cons near9 (sk_cons near10 (sk_cons near11 sk_nil)))))))))) 3 73702225 2894935992124 103 609 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 49159384075, 1933817242738832, 669), (2, 49601597425, 1951186858691576, 675), (2, 50928237475, 2003295706549808, 693), (2, 51370450825, 2020665322502552, 699), (2, 51812664175, 2038034938455296, 705)] (sk_cons near12 (sk_cons near13 (sk_cons near14 (sk_cons near15 (sk_cons near16 sk_nil))))) 3 73702225 2894935992124 609 717 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 73702225 2894935992124 717 NB (by decide +kernel) rfl (by decide))))

private theorem near18 : Good 2 340087975 13383634977856 459 NB :=
  (chkN_sound [] sk_nil 2 340087975 13383634977856 459 NB (by decide +kernel) rfl (by decide))

private theorem near19 : Good 2 158152815175 6223770149538656 463 NB :=
  (chkN_sound [] sk_nil 2 158152815175 6223770149538656 463 NB (by decide +kernel) rfl (by decide))

private theorem near20 : Good 3 744175 29221910432 105 NB :=
  (good_split (chkN_sound [(2, 340087975, 13383634977856, 459), (2, 158152815175, 6223770149538656, 463)] (sk_cons near18 (sk_cons near19 sk_nil)) 3 744175 29221910432 105 465 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 744175 29221910432 465 NB (by decide +kernel) rfl (by decide)))

private theorem near21 : Good 2 29861568025 1175517096425672 363 NB :=
  (chkN_sound [] sk_nil 2 29861568025 1175517096425672 363 NB (by decide +kernel) rfl (by decide))

private theorem near22 : Good 2 30357882175 1195000805206208 369 NB :=
  (chkN_sound [] sk_nil 2 30357882175 1195000805206208 369 NB (by decide +kernel) rfl (by decide))

private theorem near23 : Good 2 32343138775 1272935640328352 393 NB :=
  (chkN_sound [] sk_nil 2 32343138775 1272935640328352 393 NB (by decide +kernel) rfl (by decide))

private theorem near24 : Good 2 34824709525 1370354184231032 423 NB :=
  (chkN_sound [] sk_nil 2 34824709525 1370354184231032 423 NB (by decide +kernel) rfl (by decide))

private theorem near25 : Good 2 35817337825 1409321601792104 435 NB :=
  (chkN_sound [] sk_nil 2 35817337825 1409321601792104 435 NB (by decide +kernel) rfl (by decide))

private theorem near26 : Good 2 37802594425 1487256436914248 459 NB :=
  (chkN_sound [] sk_nil 2 37802594425 1487256436914248 459 NB (by decide +kernel) rfl (by decide))

private theorem near27 : Good 2 38298908575 1506740145694784 465 NB :=
  (chkN_sound [] sk_nil 2 38298908575 1506740145694784 465 NB (by decide +kernel) rfl (by decide))

private theorem near28 : Good 2 40284165175 1584674980816928 489 NB :=
  (chkN_sound [] sk_nil 2 40284165175 1584674980816928 489 NB (by decide +kernel) rfl (by decide))

private theorem near29 : Good 2 40780479325 1604158689597464 495 NB :=
  (chkN_sound [] sk_nil 2 40780479325 1604158689597464 495 NB (by decide +kernel) rfl (by decide))

private theorem near30 : Good 2 43262050075 1701577233500144 525 NB :=
  (chkN_sound [] sk_nil 2 43262050075 1701577233500144 525 NB (by decide +kernel) rfl (by decide))

private theorem near31 : Good 2 49714134025 1954865447647112 603 NB :=
  (chkN_sound [] sk_nil 2 49714134025 1954865447647112 603 NB (by decide +kernel) rfl (by decide))

private theorem near32 : Good 2 50210448175 1974349156427648 609 NB :=
  (chkN_sound [] sk_nil 2 50210448175 1974349156427648 609 NB (by decide +kernel) rfl (by decide))

private theorem near33 : Good 2 50706762325 1993832865208184 615 NB :=
  (chkN_sound [] sk_nil 2 50706762325 1993832865208184 615 NB (by decide +kernel) rfl (by decide))

private theorem near34 : Good 2 52195704775 2052283991549792 633 NB :=
  (chkN_sound [] sk_nil 2 52195704775 2052283991549792 633 NB (by decide +kernel) rfl (by decide))

private theorem near35 : Good 2 53188333075 2091251409110864 645 NB :=
  (chkN_sound [] sk_nil 2 53188333075 2091251409110864 645 NB (by decide +kernel) rfl (by decide))

private theorem near36 : Good 2 54677275525 2149702535452472 663 NB :=
  (chkN_sound [] sk_nil 2 54677275525 2149702535452472 663 NB (by decide +kernel) rfl (by decide))

private theorem near37 : Good 2 55173589675 2169186244233008 669 NB :=
  (chkN_sound [] sk_nil 2 55173589675 2169186244233008 669 NB (by decide +kernel) rfl (by decide))

private theorem near38 : Good 2 60136731175 2364023332038368 729 NB :=
  (chkN_sound [] sk_nil 2 60136731175 2364023332038368 729 NB (by decide +kernel) rfl (by decide))

private theorem near39 : Good 2 60633045325 2383507040818904 735 NB :=
  (chkN_sound [] sk_nil 2 60633045325 2383507040818904 735 NB (by decide +kernel) rfl (by decide))

private theorem near40 : Good 2 62121987775 2441958167160512 753 NB :=
  (chkN_sound [] sk_nil 2 62121987775 2441958167160512 753 NB (by decide +kernel) rfl (by decide))

private theorem near41 : Good 2 62618301925 2461441875941048 759 NB :=
  (chkN_sound [] sk_nil 2 62618301925 2461441875941048 759 NB (by decide +kernel) rfl (by decide))

private theorem near42 : Good 2 65099872675 2558860419843728 789 NB :=
  (chkN_sound [] sk_nil 2 65099872675 2558860419843728 789 NB (by decide +kernel) rfl (by decide))

private theorem near43 : Good 2 67085129275 2636795254965872 813 NB :=
  (chkN_sound [] sk_nil 2 67085129275 2636795254965872 813 NB (by decide +kernel) rfl (by decide))

private theorem near44 : Good 2 67581443425 2656278963746408 819 NB :=
  (chkN_sound [] sk_nil 2 67581443425 2656278963746408 819 NB (by decide +kernel) rfl (by decide))

private theorem near45 : Good 2 68077757575 2675762672526944 825 NB :=
  (chkN_sound [] sk_nil 2 68077757575 2675762672526944 825 NB (by decide +kernel) rfl (by decide))

private theorem near46 : Good 2 69566700025 2734213798868552 843 NB :=
  (chkN_sound [] sk_nil 2 69566700025 2734213798868552 843 NB (by decide +kernel) rfl (by decide))

private theorem near47 : Good 3 82719025 3247284796756 109 NB :=
  (good_split (chkN_sound [(2, 29861568025, 1175517096425672, 363), (2, 30357882175, 1195000805206208, 369), (2, 32343138775, 1272935640328352, 393), (2, 34824709525, 1370354184231032, 423), (2, 35817337825, 1409321601792104, 435), (2, 37802594425, 1487256436914248, 459), (2, 38298908575, 1506740145694784, 465), (2, 40284165175, 1584674980816928, 489), (2, 40780479325, 1604158689597464, 495), (2, 43262050075, 1701577233500144, 525)] (sk_cons near21 (sk_cons near22 (sk_cons near23 (sk_cons near24 (sk_cons near25 (sk_cons near26 (sk_cons near27 (sk_cons near28 (sk_cons near29 (sk_cons near30 sk_nil)))))))))) 3 82719025 3247284796756 109 525 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 49714134025, 1954865447647112, 603), (2, 50210448175, 1974349156427648, 609), (2, 50706762325, 1993832865208184, 615), (2, 52195704775, 2052283991549792, 633), (2, 53188333075, 2091251409110864, 645), (2, 54677275525, 2149702535452472, 663), (2, 55173589675, 2169186244233008, 669)] (sk_cons near31 (sk_cons near32 (sk_cons near33 (sk_cons near34 (sk_cons near35 (sk_cons near36 (sk_cons near37 sk_nil))))))) 3 82719025 3247284796756 525 671 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 60136731175, 2364023332038368, 729), (2, 60633045325, 2383507040818904, 735), (2, 62121987775, 2441958167160512, 753), (2, 62618301925, 2461441875941048, 759), (2, 65099872675, 2558860419843728, 789), (2, 67085129275, 2636795254965872, 813), (2, 67581443425, 2656278963746408, 819), (2, 68077757575, 2675762672526944, 825), (2, 69566700025, 2734213798868552, 843)] (sk_cons near38 (sk_cons near39 (sk_cons near40 (sk_cons near41 (sk_cons near42 (sk_cons near43 (sk_cons near44 (sk_cons near45 (sk_cons near46 sk_nil))))))))) 3 82719025 3247284796756 671 849 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 82719025 3247284796756 849 NB (by decide +kernel) rfl (by decide)))))

private theorem near48 : Good 2 28876135825 1136637344595896 315 NB :=
  (chkN_sound [] sk_nil 2 28876135825 1136637344595896 315 NB (by decide +kernel) rfl (by decide))

private theorem near49 : Good 2 30536744275 1201794899381648 333 NB :=
  (chkN_sound [] sk_nil 2 30536744275 1201794899381648 333 NB (by decide +kernel) rfl (by decide))

private theorem near50 : Good 2 31090280425 1223514084310232 339 NB :=
  (chkN_sound [] sk_nil 2 31090280425 1223514084310232 339 NB (by decide +kernel) rfl (by decide))

private theorem near51 : Good 2 33304425025 1310390824024568 363 NB :=
  (chkN_sound [] sk_nil 2 33304425025 1310390824024568 363 NB (by decide +kernel) rfl (by decide))

private theorem near52 : Good 2 36072105775 1418986748667488 393 NB :=
  (chkN_sound [] sk_nil 2 36072105775 1418986748667488 393 NB (by decide +kernel) rfl (by decide))

private theorem near53 : Good 2 36625641925 1440705933596072 399 NB :=
  (chkN_sound [] sk_nil 2 36625641925 1440705933596072 399 NB (by decide +kernel) rfl (by decide))

private theorem near54 : Good 2 38839786525 1527582673310408 423 NB :=
  (chkN_sound [] sk_nil 2 38839786525 1527582673310408 423 NB (by decide +kernel) rfl (by decide))

private theorem near55 : Good 2 39946858825 1571021043167576 435 NB :=
  (chkN_sound [] sk_nil 2 39946858825 1571021043167576 435 NB (by decide +kernel) rfl (by decide))

private theorem near56 : Good 2 42161003425 1657897782881912 459 NB :=
  (chkN_sound [] sk_nil 2 42161003425 1657897782881912 459 NB (by decide +kernel) rfl (by decide))

private theorem near57 : Good 2 42714539575 1679616967810496 465 NB :=
  (chkN_sound [] sk_nil 2 42714539575 1679616967810496 465 NB (by decide +kernel) rfl (by decide))

private theorem near58 : Good 2 48249901075 1896808817096336 525 NB :=
  (chkN_sound [] sk_nil 2 48249901075 1896808817096336 525 NB (by decide +kernel) rfl (by decide))

private theorem near59 : Good 2 49910509525 1961966371882088 543 NB :=
  (chkN_sound [] sk_nil 2 49910509525 1961966371882088 543 NB (by decide +kernel) rfl (by decide))

private theorem near60 : Good 2 50464045675 1983685556810672 549 NB :=
  (chkN_sound [] sk_nil 2 50464045675 1983685556810672 549 NB (by decide +kernel) rfl (by decide))

private theorem near61 : Good 2 52678190275 2070562296525008 573 NB :=
  (chkN_sound [] sk_nil 2 52678190275 2070562296525008 573 NB (by decide +kernel) rfl (by decide))

private theorem near62 : Good 2 55445871025 2179158221167928 603 NB :=
  (chkN_sound [] sk_nil 2 55445871025 2179158221167928 603 NB (by decide +kernel) rfl (by decide))

private theorem near63 : Good 2 55999407175 2200877406096512 609 NB :=
  (chkN_sound [] sk_nil 2 55999407175 2200877406096512 609 NB (by decide +kernel) rfl (by decide))

private theorem near64 : Good 2 56552943325 2222596591025096 615 NB :=
  (chkN_sound [] sk_nil 2 56552943325 2222596591025096 615 NB (by decide +kernel) rfl (by decide))

private theorem near65 : Good 2 58213551775 2287754145810848 633 NB :=
  (chkN_sound [] sk_nil 2 58213551775 2287754145810848 633 NB (by decide +kernel) rfl (by decide))

private theorem near66 : Good 2 59320624075 2331192515668016 645 NB :=
  (chkN_sound [] sk_nil 2 59320624075 2331192515668016 645 NB (by decide +kernel) rfl (by decide))

private theorem near67 : Good 2 60981232525 2396350070453768 663 NB :=
  (chkN_sound [] sk_nil 2 60981232525 2396350070453768 663 NB (by decide +kernel) rfl (by decide))

private theorem near68 : Good 2 64855985575 2548384364953856 705 NB :=
  (chkN_sound [] sk_nil 2 64855985575 2548384364953856 705 NB (by decide +kernel) rfl (by decide))

private theorem near69 : Good 2 67070130175 2635261104668192 729 NB :=
  (chkN_sound [] sk_nil 2 67070130175 2635261104668192 729 NB (by decide +kernel) rfl (by decide))

private theorem near70 : Good 2 67623666325 2656980289596776 735 NB :=
  (chkN_sound [] sk_nil 2 67623666325 2656980289596776 735 NB (by decide +kernel) rfl (by decide))

private theorem near71 : Good 2 69284274775 2722137844382528 753 NB :=
  (chkN_sound [] sk_nil 2 69284274775 2722137844382528 753 NB (by decide +kernel) rfl (by decide))

private theorem near72 : Good 2 69837810925 2743857029311112 759 NB :=
  (chkN_sound [] sk_nil 2 69837810925 2743857029311112 759 NB (by decide +kernel) rfl (by decide))

private theorem near73 : Good 2 72605491675 2852452953954032 789 NB :=
  (chkN_sound [] sk_nil 2 72605491675 2852452953954032 789 NB (by decide +kernel) rfl (by decide))

private theorem near74 : Good 3 92256025 3619864154764 115 NB :=
  (good_split (chkN_sound [(2, 28876135825, 1136637344595896, 315), (2, 30536744275, 1201794899381648, 333), (2, 31090280425, 1223514084310232, 339), (2, 33304425025, 1310390824024568, 363), (2, 36072105775, 1418986748667488, 393), (2, 36625641925, 1440705933596072, 399), (2, 38839786525, 1527582673310408, 423), (2, 39946858825, 1571021043167576, 435), (2, 42161003425, 1657897782881912, 459), (2, 42714539575, 1679616967810496, 465)] (sk_cons near48 (sk_cons near49 (sk_cons near50 (sk_cons near51 (sk_cons near52 (sk_cons near53 (sk_cons near54 (sk_cons near55 (sk_cons near56 (sk_cons near57 sk_nil)))))))))) 3 92256025 3619864154764 115 465 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 48249901075, 1896808817096336, 525), (2, 49910509525, 1961966371882088, 543), (2, 50464045675, 1983685556810672, 549), (2, 52678190275, 2070562296525008, 573), (2, 55445871025, 2179158221167928, 603), (2, 55999407175, 2200877406096512, 609), (2, 56552943325, 2222596591025096, 615), (2, 58213551775, 2287754145810848, 633), (2, 59320624075, 2331192515668016, 645), (2, 60981232525, 2396350070453768, 663)] (sk_cons near58 (sk_cons near59 (sk_cons near60 (sk_cons near61 (sk_cons near62 (sk_cons near63 (sk_cons near64 (sk_cons near65 (sk_cons near66 (sk_cons near67 sk_nil)))))))))) 3 92256025 3619864154764 465 663 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 64855985575, 2548384364953856, 705), (2, 67070130175, 2635261104668192, 729), (2, 67623666325, 2656980289596776, 735), (2, 69284274775, 2722137844382528, 753), (2, 69837810925, 2743857029311112, 759), (2, 72605491675, 2852452953954032, 789)] (sk_cons near68 (sk_cons near69 (sk_cons near70 (sk_cons near71 (sk_cons near72 (sk_cons near73 sk_nil)))))) 3 92256025 3619864154764 663 815 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 92256025 3619864154764 815 NB (by decide +kernel) rfl (by decide)))))

private theorem near75 : Good 2 221135575 8703633630208 243 NB :=
  (chkN_sound [] sk_nil 2 221135575 8703633630208 243 NB (by decide +kernel) rfl (by decide))

private theorem near76 : Good 2 226641025 8919426199552 249 NB :=
  (chkN_sound [] sk_nil 2 226641025 8919426199552 249 NB (by decide +kernel) rfl (by decide))

private theorem near77 : Good 2 57808142575 2274921231452672 253 NB :=
  (chkN_sound [] sk_nil 2 57808142575 2274921231452672 253 NB (by decide +kernel) rfl (by decide))

private theorem near78 : Good 2 60604911175 2384759649248768 259 NB :=
  (chkN_sound [] sk_nil 2 60604911175 2384759649248768 259 NB (by decide +kernel) rfl (by decide))

private theorem near79 : Good 2 63467745175 2497187577876992 265 NB :=
  (chkN_sound [] sk_nil 2 63467745175 2497187577876992 265 NB (by decide +kernel) rfl (by decide))

private theorem near80 : Good 2 66396644575 2612205017337344 271 NB :=
  (chkN_sound [] sk_nil 2 66396644575 2612205017337344 271 NB (by decide +kernel) rfl (by decide))

private theorem near81 : Good 2 254168275 9998389046272 279 NB :=
  (chkN_sound [] sk_nil 2 254168275 9998389046272 279 NB (by decide +kernel) rfl (by decide))

private theorem near82 : Good 2 72452639575 2850008428754432 283 NB :=
  (chkN_sound [] sk_nil 2 72452639575 2850008428754432 283 NB (by decide +kernel) rfl (by decide))

private theorem near83 : Good 2 259673725 10214181615616 285 NB :=
  (chkN_sound [] sk_nil 2 259673725 10214181615616 285 NB (by decide +kernel) rfl (by decide))

private theorem near84 : Good 2 78772896175 3098169883500032 295 NB :=
  (chkN_sound [] sk_nil 2 78772896175 3098169883500032 295 NB (by decide +kernel) rfl (by decide))

private theorem near85 : Good 2 95729682175 3763889959926272 325 NB :=
  (chkN_sound [] sk_nil 2 95729682175 3763889959926272 325 NB (by decide +kernel) rfl (by decide))

private theorem near86 : Good 2 303717325 11940522170368 333 NB :=
  (chkN_sound [] sk_nil 2 303717325 11940522170368 333 NB (by decide +kernel) rfl (by decide))

private theorem near87 : Good 2 309222775 12156314739712 339 NB :=
  (chkN_sound [] sk_nil 2 309222775 12156314739712 339 NB (by decide +kernel) rfl (by decide))

private theorem near88 : Good 2 110484288175 4343077216045568 349 NB :=
  (chkN_sound [] sk_nil 2 110484288175 4343077216045568 349 NB (by decide +kernel) rfl (by decide))

private theorem near89 : Good 2 114338103175 4494347807155712 355 NB :=
  (chkN_sound [] sk_nil 2 114338103175 4494347807155712 355 NB (by decide +kernel) rfl (by decide))

private theorem near90 : Good 2 118257983575 4648207909097984 361 NB :=
  (chkN_sound [] sk_nil 2 118257983575 4648207909097984 361 NB (by decide +kernel) rfl (by decide))

private theorem near91 : Good 2 331244575 13019485017088 363 NB :=
  (chkN_sound [] sk_nil 2 331244575 13019485017088 363 NB (by decide +kernel) rfl (by decide))

private theorem near92 : Good 2 336750025 13235277586432 369 NB :=
  (chkN_sound [] sk_nil 2 336750025 13235277586432 369 NB (by decide +kernel) rfl (by decide))

private theorem near93 : Good 2 130414017175 5125325279917568 379 NB :=
  (chkN_sound [] sk_nil 2 130414017175 5125325279917568 379 NB (by decide +kernel) rfl (by decide))

private theorem near94 : Good 2 134598159175 5289543425188352 385 NB :=
  (chkN_sound [] sk_nil 2 134598159175 5289543425188352 385 NB (by decide +kernel) rfl (by decide))

private theorem near95 : Good 2 195003956575 7660024799432192 463 NB :=
  (chkN_sound [] sk_nil 2 195003956575 7660024799432192 463 NB (by decide +kernel) rfl (by decide))

private theorem near96 : Good 2 424837225 16687958695936 465 NB :=
  (chkN_sound [] sk_nil 2 424837225 16687958695936 465 NB (by decide +kernel) rfl (by decide))

private theorem near97 : Good 2 200113014175 7860496096352768 469 NB :=
  (chkN_sound [] sk_nil 2 200113014175 7860496096352768 469 NB (by decide +kernel) rfl (by decide))

private theorem near98 : Good 2 210529325575 8269207222690304 481 NB :=
  (chkN_sound [] sk_nil 2 210529325575 8269207222690304 481 NB (by decide +kernel) rfl (by decide))

private theorem near99 : Good 2 441353575 17335336403968 483 NB :=
  (chkN_sound [] sk_nil 2 441353575 17335336403968 483 NB (by decide +kernel) rfl (by decide))

private theorem near100 : Good 3 917575 35965428224 129 NB :=
  (good_split (chkN_sound [(2, 221135575, 8703633630208, 243), (2, 226641025, 8919426199552, 249), (2, 57808142575, 2274921231452672, 253), (2, 60604911175, 2384759649248768, 259), (2, 63467745175, 2497187577876992, 265), (2, 66396644575, 2612205017337344, 271), (2, 254168275, 9998389046272, 279), (2, 72452639575, 2850008428754432, 283), (2, 259673725, 10214181615616, 285), (2, 78772896175, 3098169883500032, 295)] (sk_cons near75 (sk_cons near76 (sk_cons near77 (sk_cons near78 (sk_cons near79 (sk_cons near80 (sk_cons near81 (sk_cons near82 (sk_cons near83 (sk_cons near84 sk_nil)))))))))) 3 917575 35965428224 129 295 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 95729682175, 3763889959926272, 325), (2, 303717325, 11940522170368, 333), (2, 309222775, 12156314739712, 339), (2, 110484288175, 4343077216045568, 349), (2, 114338103175, 4494347807155712, 355), (2, 118257983575, 4648207909097984, 361), (2, 331244575, 13019485017088, 363), (2, 336750025, 13235277586432, 369), (2, 130414017175, 5125325279917568, 379), (2, 134598159175, 5289543425188352, 385)] (sk_cons near85 (sk_cons near86 (sk_cons near87 (sk_cons near88 (sk_cons near89 (sk_cons near90 (sk_cons near91 (sk_cons near92 (sk_cons near93 (sk_cons near94 sk_nil)))))))))) 3 917575 35965428224 295 385 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 195003956575, 7660024799432192, 463), (2, 424837225, 16687958695936, 465), (2, 200113014175, 7860496096352768, 469), (2, 210529325575, 8269207222690304, 481), (2, 441353575, 17335336403968, 483)] (sk_cons near95 (sk_cons near96 (sk_cons near97 (sk_cons near98 (sk_cons near99 sk_nil))))) 3 917575 35965428224 385 483 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 917575 35965428224 483 NB (by decide +kernel) rfl (by decide)))))

private theorem near101 : Good 2 27649374175 1088412762985856 225 NB :=
  (chkN_sound [] sk_nil 2 27649374175 1088412762985856 225 NB (by decide +kernel) rfl (by decide))

private theorem near102 : Good 2 29881162225 1175874502868648 243 NB :=
  (chkN_sound [] sk_nil 2 29881162225 1175874502868648 243 NB (by decide +kernel) rfl (by decide))

private theorem near103 : Good 2 30625091575 1205028416162912 249 NB :=
  (chkN_sound [] sk_nil 2 30625091575 1205028416162912 249 NB (by decide +kernel) rfl (by decide))

private theorem near104 : Good 2 34344738325 1350797982634232 279 NB :=
  (chkN_sound [] sk_nil 2 34344738325 1350797982634232 279 NB (by decide +kernel) rfl (by decide))

private theorem near105 : Good 2 35088667675 1379951895928496 285 NB :=
  (chkN_sound [] sk_nil 2 35088667675 1379951895928496 285 NB (by decide +kernel) rfl (by decide))

private theorem near106 : Good 2 38808314425 1525721462399816 315 NB :=
  (chkN_sound [] sk_nil 2 38808314425 1525721462399816 315 NB (by decide +kernel) rfl (by decide))

private theorem near107 : Good 2 41040102475 1613183202282608 333 NB :=
  (chkN_sound [] sk_nil 2 41040102475 1613183202282608 333 NB (by decide +kernel) rfl (by decide))

private theorem near108 : Good 2 41784031825 1642337115576872 339 NB :=
  (chkN_sound [] sk_nil 2 41784031825 1642337115576872 339 NB (by decide +kernel) rfl (by decide))

private theorem near109 : Good 2 44759749225 1758952768753928 363 NB :=
  (chkN_sound [] sk_nil 2 44759749225 1758952768753928 363 NB (by decide +kernel) rfl (by decide))

private theorem near110 : Good 2 45503678575 1788106682048192 369 NB :=
  (chkN_sound [] sk_nil 2 45503678575 1788106682048192 369 NB (by decide +kernel) rfl (by decide))

private theorem near111 : Good 2 48479395975 1904722335225248 393 NB :=
  (chkN_sound [] sk_nil 2 48479395975 1904722335225248 393 NB (by decide +kernel) rfl (by decide))

private theorem near112 : Good 2 49223325325 1933876248519512 399 NB :=
  (chkN_sound [] sk_nil 2 49223325325 1933876248519512 399 NB (by decide +kernel) rfl (by decide))

private theorem near113 : Good 2 52199042725 2050491901696568 423 NB :=
  (chkN_sound [] sk_nil 2 52199042725 2050491901696568 423 NB (by decide +kernel) rfl (by decide))

private theorem near114 : Good 2 53686901425 2108799728285096 435 NB :=
  (chkN_sound [] sk_nil 2 53686901425 2108799728285096 435 NB (by decide +kernel) rfl (by decide))

private theorem near115 : Good 2 59638336225 2342031034639208 483 NB :=
  (chkN_sound [] sk_nil 2 59638336225 2342031034639208 483 NB (by decide +kernel) rfl (by decide))

private theorem near116 : Good 2 60382265575 2371184947933472 489 NB :=
  (chkN_sound [] sk_nil 2 60382265575 2371184947933472 489 NB (by decide +kernel) rfl (by decide))

private theorem near117 : Good 2 61126194925 2400338861227736 495 NB :=
  (chkN_sound [] sk_nil 2 61126194925 2400338861227736 495 NB (by decide +kernel) rfl (by decide))

private theorem near118 : Good 2 67077629725 2633570167581848 543 NB :=
  (chkN_sound [] sk_nil 2 67077629725 2633570167581848 543 NB (by decide +kernel) rfl (by decide))

private theorem near119 : Good 2 67821559075 2662724080876112 549 NB :=
  (chkN_sound [] sk_nil 2 67821559075 2662724080876112 549 NB (by decide +kernel) rfl (by decide))

private theorem near120 : Good 2 70797276475 2779339734053168 573 NB :=
  (chkN_sound [] sk_nil 2 70797276475 2779339734053168 573 NB (by decide +kernel) rfl (by decide))

private theorem near121 : Good 3 123988225 4858985549044 133 NB :=
  (good_split (chkN_sound [(2, 27649374175, 1088412762985856, 225), (2, 29881162225, 1175874502868648, 243), (2, 30625091575, 1205028416162912, 249), (2, 34344738325, 1350797982634232, 279), (2, 35088667675, 1379951895928496, 285), (2, 38808314425, 1525721462399816, 315), (2, 41040102475, 1613183202282608, 333), (2, 41784031825, 1642337115576872, 339), (2, 44759749225, 1758952768753928, 363), (2, 45503678575, 1788106682048192, 369)] (sk_cons near101 (sk_cons near102 (sk_cons near103 (sk_cons near104 (sk_cons near105 (sk_cons near106 (sk_cons near107 (sk_cons near108 (sk_cons near109 (sk_cons near110 sk_nil)))))))))) 3 123988225 4858985549044 133 369 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 48479395975, 1904722335225248, 393), (2, 49223325325, 1933876248519512, 399), (2, 52199042725, 2050491901696568, 423), (2, 53686901425, 2108799728285096, 435), (2, 59638336225, 2342031034639208, 483), (2, 60382265575, 2371184947933472, 489), (2, 61126194925, 2400338861227736, 495), (2, 67077629725, 2633570167581848, 543), (2, 67821559075, 2662724080876112, 549), (2, 70797276475, 2779339734053168, 573)] (sk_cons near111 (sk_cons near112 (sk_cons near113 (sk_cons near114 (sk_cons near115 (sk_cons near116 (sk_cons near117 (sk_cons near118 (sk_cons near119 (sk_cons near120 sk_nil)))))))))) 3 123988225 4858985549044 369 573 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 123988225 4858985549044 573 NB (by decide +kernel) rfl (by decide))))

private theorem near122 : Good 2 28612871275 1126247269557872 213 NB :=
  (chkN_sound [] sk_nil 2 28612871275 1126247269557872 213 NB (by decide +kernel) rfl (by decide))

private theorem near123 : Good 2 30240143575 1189997115004544 225 NB :=
  (chkN_sound [] sk_nil 2 30240143575 1189997115004544 225 NB (by decide +kernel) rfl (by decide))

private theorem near124 : Good 2 32681052025 1285621883174552 243 NB :=
  (chkN_sound [] sk_nil 2 32681052025 1285621883174552 243 NB (by decide +kernel) rfl (by decide))

private theorem near125 : Good 2 33494688175 1317496805897888 249 NB :=
  (chkN_sound [] sk_nil 2 33494688175 1317496805897888 249 NB (by decide +kernel) rfl (by decide))

private theorem near126 : Good 2 37562868925 1476871419514568 279 NB :=
  (chkN_sound [] sk_nil 2 37562868925 1476871419514568 279 NB (by decide +kernel) rfl (by decide))

private theorem near127 : Good 2 38376505075 1508746342237904 285 NB :=
  (chkN_sound [] sk_nil 2 38376505075 1508746342237904 285 NB (by decide +kernel) rfl (by decide))

private theorem near128 : Good 2 42444685825 1668120955854584 315 NB :=
  (chkN_sound [] sk_nil 2 42444685825 1668120955854584 315 NB (by decide +kernel) rfl (by decide))

private theorem near129 : Good 2 44885594275 1763745724024592 333 NB :=
  (chkN_sound [] sk_nil 2 44885594275 1763745724024592 333 NB (by decide +kernel) rfl (by decide))

private theorem near130 : Good 2 45699230425 1795620646747928 339 NB :=
  (chkN_sound [] sk_nil 2 45699230425 1795620646747928 339 NB (by decide +kernel) rfl (by decide))

private theorem near131 : Good 2 48953775025 1923120337641272 363 NB :=
  (chkN_sound [] sk_nil 2 48953775025 1923120337641272 363 NB (by decide +kernel) rfl (by decide))

private theorem near132 : Good 2 49767411175 1954995260364608 369 NB :=
  (chkN_sound [] sk_nil 2 49767411175 1954995260364608 369 NB (by decide +kernel) rfl (by decide))

private theorem near133 : Good 2 57090136525 2241869564874632 423 NB :=
  (chkN_sound [] sk_nil 2 57090136525 2241869564874632 423 NB (by decide +kernel) rfl (by decide))

private theorem near134 : Good 2 58717408825 2305619410321304 435 NB :=
  (chkN_sound [] sk_nil 2 58717408825 2305619410321304 435 NB (by decide +kernel) rfl (by decide))

private theorem near135 : Good 2 61971953425 2433119101214648 459 NB :=
  (chkN_sound [] sk_nil 2 61971953425 2433119101214648 459 NB (by decide +kernel) rfl (by decide))

private theorem near136 : Good 2 62785589575 2464994023937984 465 NB :=
  (chkN_sound [] sk_nil 2 62785589575 2464994023937984 465 NB (by decide +kernel) rfl (by decide))

private theorem near137 : Good 3 135606025 5312487120556 139 NB :=
  (good_split (chkN_sound [(2, 28612871275, 1126247269557872, 213), (2, 30240143575, 1189997115004544, 225), (2, 32681052025, 1285621883174552, 243), (2, 33494688175, 1317496805897888, 249), (2, 37562868925, 1476871419514568, 279), (2, 38376505075, 1508746342237904, 285), (2, 42444685825, 1668120955854584, 315), (2, 44885594275, 1763745724024592, 333), (2, 45699230425, 1795620646747928, 339), (2, 48953775025, 1923120337641272, 363)] (sk_cons near122 (sk_cons near123 (sk_cons near124 (sk_cons near125 (sk_cons near126 (sk_cons near127 (sk_cons near128 (sk_cons near129 (sk_cons near130 (sk_cons near131 sk_nil)))))))))) 3 135606025 5312487120556 139 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 49767411175, 1954995260364608, 369), (2, 57090136525, 2241869564874632, 423), (2, 58717408825, 2305619410321304, 435), (2, 61971953425, 2433119101214648, 459), (2, 62785589575, 2464994023937984, 465)] (sk_cons near132 (sk_cons near133 (sk_cons near134 (sk_cons near135 (sk_cons near136 sk_nil))))) 3 135606025 5312487120556 363 477 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 135606025 5312487120556 477 NB (by decide +kernel) rfl (by decide))))

private theorem near138 : Good 2 30957629425 1218355293199352 195 NB :=
  (chkN_sound [] sk_nil 2 30957629425 1218355293199352 195 NB (by decide +kernel) rfl (by decide))

private theorem near139 : Good 2 33844869475 1331398567826096 213 NB :=
  (chkN_sound [] sk_nil 2 33844869475 1331398567826096 213 NB (by decide +kernel) rfl (by decide))

private theorem near140 : Good 2 35769696175 1406760750910592 225 NB :=
  (chkN_sound [] sk_nil 2 35769696175 1406760750910592 225 NB (by decide +kernel) rfl (by decide))

private theorem near141 : Good 2 38656936225 1519804025537336 243 NB :=
  (chkN_sound [] sk_nil 2 38656936225 1519804025537336 243 NB (by decide +kernel) rfl (by decide))

private theorem near142 : Good 2 39619349575 1557485117079584 249 NB :=
  (chkN_sound [] sk_nil 2 39619349575 1557485117079584 249 NB (by decide +kernel) rfl (by decide))

private theorem near143 : Good 2 44431416325 1745890574790824 279 NB :=
  (chkN_sound [] sk_nil 2 44431416325 1745890574790824 279 NB (by decide +kernel) rfl (by decide))

private theorem near144 : Good 2 45393829675 1783571666333072 285 NB :=
  (chkN_sound [] sk_nil 2 45393829675 1783571666333072 285 NB (by decide +kernel) rfl (by decide))

private theorem near145 : Good 2 50205896425 1971977124044312 315 NB :=
  (chkN_sound [] sk_nil 2 50205896425 1971977124044312 315 NB (by decide +kernel) rfl (by decide))

private theorem near146 : Good 2 54055549825 2122701490213304 339 NB :=
  (chkN_sound [] sk_nil 2 54055549825 2122701490213304 339 NB (by decide +kernel) rfl (by decide))

private theorem near147 : Good 2 57905203225 2273425856382296 363 NB :=
  (chkN_sound [] sk_nil 2 57905203225 2273425856382296 363 NB (by decide +kernel) rfl (by decide))

private theorem near148 : Good 2 63679683325 2499512405635784 399 NB :=
  (chkN_sound [] sk_nil 2 63679683325 2499512405635784 399 NB (by decide +kernel) rfl (by decide))

private theorem near149 : Good 2 69454163425 2725598954889272 435 NB :=
  (chkN_sound [] sk_nil 2 69454163425 2725598954889272 435 NB (by decide +kernel) rfl (by decide))

private theorem near150 : Good 2 73303816825 2876323321058264 459 NB :=
  (chkN_sound [] sk_nil 2 73303816825 2876323321058264 459 NB (by decide +kernel) rfl (by decide))

private theorem near151 : Good 2 74266230175 2914004412600512 465 NB :=
  (chkN_sound [] sk_nil 2 74266230175 2914004412600512 465 NB (by decide +kernel) rfl (by decide))

private theorem near152 : Good 3 160402225 6280181923708 151 NB :=
  (good_split (chkN_sound [(2, 30957629425, 1218355293199352, 195), (2, 33844869475, 1331398567826096, 213), (2, 35769696175, 1406760750910592, 225), (2, 38656936225, 1519804025537336, 243), (2, 39619349575, 1557485117079584, 249), (2, 44431416325, 1745890574790824, 279), (2, 45393829675, 1783571666333072, 285), (2, 50205896425, 1971977124044312, 315), (2, 54055549825, 2122701490213304, 339), (2, 57905203225, 2273425856382296, 363)] (sk_cons near138 (sk_cons near139 (sk_cons near140 (sk_cons near141 (sk_cons near142 (sk_cons near143 (sk_cons near144 (sk_cons near145 (sk_cons near146 (sk_cons near147 sk_nil)))))))))) 3 160402225 6280181923708 151 363 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 63679683325, 2499512405635784, 399), (2, 69454163425, 2725598954889272, 435), (2, 73303816825, 2876323321058264, 459), (2, 74266230175, 2914004412600512, 465)] (sk_cons near148 (sk_cons near149 (sk_cons near150 (sk_cons near151 sk_nil)))) 3 160402225 6280181923708 363 481 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 160402225 6280181923708 481 NB (by decide +kernel) rfl (by decide))))

private theorem near153 : Good 2 39799858975 1566265177244768 193 NB :=
  (chkN_sound [] sk_nil 2 39799858975 1566265177244768 193 NB (by decide +kernel) rfl (by decide))

private theorem near154 : Good 2 42339648775 1665947857246112 199 NB :=
  (chkN_sound [] sk_nil 2 42339648775 1665947857246112 199 NB (by decide +kernel) rfl (by decide))

private theorem near155 : Good 2 53284309975 2095429018383008 223 NB :=
  (chkN_sound [] sk_nil 2 53284309975 2095429018383008 223 NB (by decide +kernel) rfl (by decide))

private theorem near156 : Good 2 56216850775 2210486918950112 229 NB :=
  (chkN_sound [] sk_nil 2 56216850775 2210486918950112 229 NB (by decide +kernel) rfl (by decide))

private theorem near157 : Good 2 262924975 10335564935872 243 NB :=
  (chkN_sound [] sk_nil 2 262924975 10335564935872 243 NB (by decide +kernel) rfl (by decide))

private theorem near158 : Good 2 68732515975 2701468962350048 253 NB :=
  (chkN_sound [] sk_nil 2 68732515975 2701468962350048 253 NB (by decide +kernel) rfl (by decide))

private theorem near159 : Good 2 72057807775 2831902083482912 259 NB :=
  (chkN_sound [] sk_nil 2 72057807775 2831902083482912 259 NB (by decide +kernel) rfl (by decide))

private theorem near160 : Good 2 75461649775 2965410248728928 265 NB :=
  (chkN_sound [] sk_nil 2 75461649775 2965410248728928 265 NB (by decide +kernel) rfl (by decide))

private theorem near161 : Good 2 302200075 11873086992448 279 NB :=
  (chkN_sound [] sk_nil 2 302200075 11873086992448 279 NB (by decide +kernel) rfl (by decide))

private theorem near162 : Good 2 86144476975 3384385009145888 283 NB :=
  (chkN_sound [] sk_nil 2 86144476975 3384385009145888 283 NB (by decide +kernel) rfl (by decide))

private theorem near163 : Good 2 308745925 12129340668544 285 NB :=
  (chkN_sound [] sk_nil 2 308745925 12129340668544 285 NB (by decide +kernel) rfl (by decide))

private theorem near164 : Good 2 93659112775 3679076736656288 295 NB :=
  (chkN_sound [] sk_nil 2 93659112775 3679076736656288 295 NB (by decide +kernel) rfl (by decide))

private theorem near165 : Good 2 97534255975 3831035166581216 301 NB :=
  (chkN_sound [] sk_nil 2 97534255975 3831035166581216 301 NB (by decide +kernel) rfl (by decide))

private theorem near166 : Good 2 105520192975 4144177158770528 313 NB :=
  (chkN_sound [] sk_nil 2 105520192975 4144177158770528 313 NB (by decide +kernel) rfl (by decide))

private theorem near167 : Good 2 367658575 14435623753408 339 NB :=
  (chkN_sound [] sk_nil 2 367658575 14435623753408 339 NB (by decide +kernel) rfl (by decide))

private theorem near168 : Good 2 131363208775 5157404194054112 349 NB :=
  (chkN_sound [] sk_nil 2 131363208775 5157404194054112 349 NB (by decide +kernel) rfl (by decide))

private theorem near169 : Good 2 135945303775 5337038020997408 355 NB :=
  (chkN_sound [] sk_nil 2 135945303775 5337038020997408 355 NB (by decide +kernel) rfl (by decide))

private theorem near170 : Good 2 140605948975 5519746892053856 361 NB :=
  (chkN_sound [] sk_nil 2 140605948975 5519746892053856 361 NB (by decide +kernel) rfl (by decide))

private theorem near171 : Good 2 400387825 15716892133888 369 NB :=
  (chkN_sound [] sk_nil 2 400387825 15716892133888 369 NB (by decide +kernel) rfl (by decide))

private theorem near172 : Good 2 155059185775 6086323769902112 379 NB :=
  (chkN_sound [] sk_nil 2 155059185775 6086323769902112 379 NB (by decide +kernel) rfl (by decide))

private theorem near173 : Good 2 160034031775 6281332817411168 385 NB :=
  (chkN_sound [] sk_nil 2 160034031775 6281332817411168 385 NB (by decide +kernel) rfl (by decide))

private theorem near174 : Good 2 165087427975 6479416909033376 391 NB :=
  (chkN_sound [] sk_nil 2 165087427975 6479416909033376 391 NB (by decide +kernel) rfl (by decide))

private theorem near175 : Good 2 426571225 16741906838272 393 NB :=
  (chkN_sound [] sk_nil 2 426571225 16741906838272 393 NB (by decide +kernel) rfl (by decide))

private theorem near176 : Good 2 433117075 16998160514368 399 NB :=
  (chkN_sound [] sk_nil 2 433117075 16998160514368 399 NB (by decide +kernel) rfl (by decide))

private theorem near177 : Good 3 1090975 42708946016 153 NB :=
  (good_split (chkN_sound [(2, 39799858975, 1566265177244768, 193), (2, 42339648775, 1665947857246112, 199), (2, 53284309975, 2095429018383008, 223), (2, 56216850775, 2210486918950112, 229)] (sk_cons near153 (sk_cons near154 (sk_cons near155 (sk_cons near156 sk_nil)))) 3 1090975 42708946016 153 229 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 262924975, 10335564935872, 243), (2, 68732515975, 2701468962350048, 253), (2, 72057807775, 2831902083482912, 259), (2, 75461649775, 2965410248728928, 265), (2, 302200075, 11873086992448, 279), (2, 86144476975, 3384385009145888, 283), (2, 308745925, 12129340668544, 285), (2, 93659112775, 3679076736656288, 295), (2, 97534255975, 3831035166581216, 301), (2, 105520192975, 4144177158770528, 313)] (sk_cons near157 (sk_cons near158 (sk_cons near159 (sk_cons near160 (sk_cons near161 (sk_cons near162 (sk_cons near163 (sk_cons near164 (sk_cons near165 (sk_cons near166 sk_nil)))))))))) 3 1090975 42708946016 229 313 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 367658575, 14435623753408, 339), (2, 131363208775, 5157404194054112, 349), (2, 135945303775, 5337038020997408, 355), (2, 140605948975, 5519746892053856, 361), (2, 400387825, 15716892133888, 369), (2, 155059185775, 6086323769902112, 379), (2, 160034031775, 6281332817411168, 385), (2, 165087427975, 6479416909033376, 391), (2, 426571225, 16741906838272, 393), (2, 433117075, 16998160514368, 399)] (sk_cons near167 (sk_cons near168 (sk_cons near169 (sk_cons near170 (sk_cons near171 (sk_cons near172 (sk_cons near173 (sk_cons near174 (sk_cons near175 (sk_cons near176 sk_nil)))))))))) 3 1090975 42708946016 313 399 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1090975 42708946016 399 NB (by decide +kernel) rfl (by decide)))))

private theorem near178 : Good 2 33949212925 1336417430942792 175 NB :=
  (chkN_sound [] sk_nil 2 33949212925 1336417430942792 175 NB (by decide +kernel) rfl (by decide))

private theorem near179 : Good 2 36344907325 1430445671275544 181 NB :=
  (chkN_sound [] sk_nil 2 36344907325 1430445671275544 181 NB (by decide +kernel) rfl (by decide))

private theorem near180 : Good 2 41381310325 1628091434241272 193 NB :=
  (chkN_sound [] sk_nil 2 41381310325 1628091434241272 193 NB (by decide +kernel) rfl (by decide))

private theorem near181 : Good 2 44022018925 1731708956874248 199 NB :=
  (chkN_sound [] sk_nil 2 44022018925 1731708956874248 199 NB (by decide +kernel) rfl (by decide))

private theorem near182 : Good 2 55401567325 2178143321740232 223 NB :=
  (chkN_sound [] sk_nil 2 55401567325 2178143321740232 223 NB (by decide +kernel) rfl (by decide))

private theorem near183 : Good 2 58450632925 2297742981540248 229 NB :=
  (chkN_sound [] sk_nil 2 58450632925 2297742981540248 229 NB (by decide +kernel) rfl (by decide))

private theorem near184 : Good 2 61581369925 2420539068773672 235 NB :=
  (chkN_sound [] sk_nil 2 61581369925 2420539068773672 235 NB (by decide +kernel) rfl (by decide))

private theorem near185 : Good 2 64793778325 2546531583440504 241 NB :=
  (chkN_sound [] sk_nil 2 64793778325 2546531583440504 241 NB (by decide +kernel) rfl (by decide))

private theorem near186 : Good 2 273372325 10743547762288 243 NB :=
  (chkN_sound [] sk_nil 2 273372325 10743547762288 243 NB (by decide +kernel) rfl (by decide))

private theorem near187 : Good 2 280178275 11009916715072 249 NB :=
  (chkN_sound [] sk_nil 2 280178275 11009916715072 249 NB (by decide +kernel) rfl (by decide))

private theorem near188 : Good 2 78460125925 3082465916441912 265 NB :=
  (chkN_sound [] sk_nil 2 78460125925 3082465916441912 265 NB (by decide +kernel) rfl (by decide))

private theorem near189 : Good 2 82080891325 3224440568275784 271 NB :=
  (chkN_sound [] sk_nil 2 82080891325 3224440568275784 271 NB (by decide +kernel) rfl (by decide))

private theorem near190 : Good 2 314208025 12341761478992 279 NB :=
  (chkN_sound [] sk_nil 2 314208025 12341761478992 279 NB (by decide +kernel) rfl (by decide))

private theorem near191 : Good 2 89567436325 3517979154243752 283 NB :=
  (chkN_sound [] sk_nil 2 89567436325 3517979154243752 283 NB (by decide +kernel) rfl (by decide))

private theorem near192 : Good 2 321013975 12608130431776 285 NB :=
  (chkN_sound [] sk_nil 2 321013975 12608130431776 285 NB (by decide +kernel) rfl (by decide))

private theorem near193 : Good 2 97380666925 3824303449945352 295 NB :=
  (chkN_sound [] sk_nil 2 97380666925 3824303449945352 295 NB (by decide +kernel) rfl (by decide))

private theorem near194 : Good 2 113987184925 4475309170549448 319 NB :=
  (chkN_sound [] sk_nil 2 113987184925 4475309170549448 319 NB (by decide +kernel) rfl (by decide))

private theorem near195 : Good 2 118342992925 4646051669283992 325 NB :=
  (chkN_sound [] sk_nil 2 118342992925 4646051669283992 325 NB (by decide +kernel) rfl (by decide))

private theorem near196 : Good 2 375461575 14739082054048 333 NB :=
  (chkN_sound [] sk_nil 2 375461575 14739082054048 333 NB (by decide +kernel) rfl (by decide))

private theorem near197 : Good 2 382267525 15005451006832 339 NB :=
  (chkN_sound [] sk_nil 2 382267525 15005451006832 339 NB (by decide +kernel) rfl (by decide))

private theorem near198 : Good 2 136582938925 5360985938556248 349 NB :=
  (chkN_sound [] sk_nil 2 136582938925 5360985938556248 349 NB (by decide +kernel) rfl (by decide))

private theorem near199 : Good 2 141347103925 5547710574457832 355 NB :=
  (chkN_sound [] sk_nil 2 141347103925 5547710574457832 355 NB (by decide +kernel) rfl (by decide))

private theorem near200 : Good 2 443521075 17402771581888 393 NB :=
  (chkN_sound [] sk_nil 2 443521075 17402771581888 393 NB (by decide +kernel) rfl (by decide))

private theorem near201 : Good 2 450327025 17669140534672 399 NB :=
  (chkN_sound [] sk_nil 2 450327025 17669140534672 399 NB (by decide +kernel) rfl (by decide))

private theorem near202 : Good 2 182400594325 7156579049273192 403 NB :=
  (chkN_sound [] sk_nil 2 182400594325 7156579049273192 403 NB (by decide +kernel) rfl (by decide))

private theorem near203 : Good 2 199143231325 7812645779980184 421 NB :=
  (chkN_sound [] sk_nil 2 199143231325 7812645779980184 421 NB (by decide +kernel) rfl (by decide))

private theorem near204 : Good 2 477550825 18734616345808 423 NB :=
  (chkN_sound [] sk_nil 2 477550825 18734616345808 423 NB (by decide +kernel) rfl (by decide))

private theorem near205 : Good 3 1134325 44394825464 159 NB :=
  (good_split (chkN_sound [(2, 33949212925, 1336417430942792, 175), (2, 36344907325, 1430445671275544, 181), (2, 41381310325, 1628091434241272, 193), (2, 44022018925, 1731708956874248, 199), (2, 55401567325, 2178143321740232, 223), (2, 58450632925, 2297742981540248, 229), (2, 61581369925, 2420539068773672, 235), (2, 64793778325, 2546531583440504, 241), (2, 273372325, 10743547762288, 243), (2, 280178275, 11009916715072, 249)] (sk_cons near178 (sk_cons near179 (sk_cons near180 (sk_cons near181 (sk_cons near182 (sk_cons near183 (sk_cons near184 (sk_cons near185 (sk_cons near186 (sk_cons near187 sk_nil)))))))))) 3 1134325 44394825464 159 249 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 78460125925, 3082465916441912, 265), (2, 82080891325, 3224440568275784, 271), (2, 314208025, 12341761478992, 279), (2, 89567436325, 3517979154243752, 283), (2, 321013975, 12608130431776, 285), (2, 97380666925, 3824303449945352, 295)] (sk_cons near188 (sk_cons near189 (sk_cons near190 (sk_cons near191 (sk_cons near192 (sk_cons near193 sk_nil)))))) 3 1134325 44394825464 249 295 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 113987184925, 4475309170549448, 319), (2, 118342992925, 4646051669283992, 325), (2, 375461575, 14739082054048, 333), (2, 382267525, 15005451006832, 339), (2, 136582938925, 5360985938556248, 349), (2, 141347103925, 5547710574457832, 355)] (sk_cons near194 (sk_cons near195 (sk_cons near196 (sk_cons near197 (sk_cons near198 (sk_cons near199 sk_nil)))))) 3 1134325 44394825464 295 361 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 443521075, 17402771581888, 393), (2, 450327025, 17669140534672, 399), (2, 182400594325, 7156579049273192, 403), (2, 199143231325, 7812645779980184, 421), (2, 477550825, 18734616345808, 423)] (sk_cons near200 (sk_cons near201 (sk_cons near202 (sk_cons near203 (sk_cons near204 sk_nil))))) 3 1134325 44394825464 361 423 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1134325 44394825464 423 NB (by decide +kernel) rfl (by decide))))))

private theorem near206 : Good 2 32844178075 1292886337715984 169 NB :=
  (chkN_sound [] sk_nil 2 32844178075 1292886337715984 169 NB (by decide +kernel) rfl (by decide))

private theorem near207 : Good 2 35246635075 1387167459965936 175 NB :=
  (chkN_sound [] sk_nil 2 35246635075 1387167459965936 175 NB (by decide +kernel) rfl (by decide))

private theorem near208 : Good 2 37733884675 1484766392969552 181 NB :=
  (chkN_sound [] sk_nil 2 37733884675 1484766392969552 181 NB (by decide +kernel) rfl (by decide))

private theorem near209 : Good 2 42962761675 1689917691237776 193 NB :=
  (chkN_sound [] sk_nil 2 42962761675 1689917691237776 193 NB (by decide +kernel) rfl (by decide))

private theorem near210 : Good 2 45704389075 1797470056502384 199 NB :=
  (chkN_sound [] sk_nil 2 45704389075 1797470056502384 199 NB (by decide +kernel) rfl (by decide))

private theorem near211 : Good 2 60684415075 2384999044130384 229 NB :=
  (chkN_sound [] sk_nil 2 60684415075 2384999044130384 229 NB (by decide +kernel) rfl (by decide))

private theorem near212 : Good 2 63934798075 2512458273916976 235 NB :=
  (chkN_sound [] sk_nil 2 63934798075 2512458273916976 235 NB (by decide +kernel) rfl (by decide))

private theorem near213 : Good 2 67269973675 2643235314457232 241 NB :=
  (chkN_sound [] sk_nil 2 67269973675 2643235314457232 241 NB (by decide +kernel) rfl (by decide))

private theorem near214 : Good 2 283819675 11151530588704 243 NB :=
  (chkN_sound [] sk_nil 2 283819675 11151530588704 243 NB (by decide +kernel) rfl (by decide))

private theorem near215 : Good 2 290885725 11428014818176 249 NB :=
  (chkN_sound [] sk_nil 2 290885725 11428014818176 249 NB (by decide +kernel) rfl (by decide))

private theorem near216 : Good 2 81458602075 3199521584154896 265 NB :=
  (chkN_sound [] sk_nil 2 81458602075 3199521584154896 265 NB (by decide +kernel) rfl (by decide))

private theorem near217 : Good 2 85217740675 3346887678463472 271 NB :=
  (chkN_sound [] sk_nil 2 85217740675 3346887678463472 271 NB (by decide +kernel) rfl (by decide))

private theorem near218 : Good 2 326215975 12810435965536 279 NB :=
  (chkN_sound [] sk_nil 2 326215975 12810435965536 279 NB (by decide +kernel) rfl (by decide))

private theorem near219 : Good 2 92990395675 3651573299341616 283 NB :=
  (chkN_sound [] sk_nil 2 92990395675 3651573299341616 283 NB (by decide +kernel) rfl (by decide))

private theorem near220 : Good 2 333282025 13086920195008 285 NB :=
  (chkN_sound [] sk_nil 2 333282025 13086920195008 285 NB (by decide +kernel) rfl (by decide))

private theorem near221 : Good 2 101102221075 3969530163234416 295 NB :=
  (chkN_sound [] sk_nil 2 101102221075 3969530163234416 295 NB (by decide +kernel) rfl (by decide))

private theorem near222 : Good 2 105285322675 4133485311311312 301 NB :=
  (chkN_sound [] sk_nil 2 105285322675 4133485311311312 301 NB (by decide +kernel) rfl (by decide))

private theorem near223 : Good 2 118343383075 4645257620063984 319 NB :=
  (chkN_sound [] sk_nil 2 118343383075 4645257620063984 319 NB (by decide +kernel) rfl (by decide))

private theorem near224 : Good 2 389810425 15298794030784 333 NB :=
  (chkN_sound [] sk_nil 2 389810425 15298794030784 333 NB (by decide +kernel) rfl (by decide))

private theorem near225 : Good 2 396876475 15575278260256 339 NB :=
  (chkN_sound [] sk_nil 2 396876475 15575278260256 339 NB (by decide +kernel) rfl (by decide))

private theorem near226 : Good 2 141802669075 5564567683058384 349 NB :=
  (chkN_sound [] sk_nil 2 141802669075 5564567683058384 349 NB (by decide +kernel) rfl (by decide))

private theorem near227 : Good 2 167381770075 6566823014894384 379 NB :=
  (chkN_sound [] sk_nil 2 167381770075 6566823014894384 379 NB (by decide +kernel) rfl (by decide))

private theorem near228 : Good 2 172751968075 6777227513522576 385 NB :=
  (chkN_sound [] sk_nil 2 172751968075 6777227513522576 385 NB (by decide +kernel) rfl (by decide))

private theorem near229 : Good 2 178206958675 6990949822904432 391 NB :=
  (chkN_sound [] sk_nil 2 178206958675 6990949822904432 391 NB (by decide +kernel) rfl (by decide))

private theorem near230 : Good 2 460470925 18063636325504 393 NB :=
  (chkN_sound [] sk_nil 2 460470925 18063636325504 393 NB (by decide +kernel) rfl (by decide))

private theorem near231 : Good 2 467536975 18340120554976 399 NB :=
  (chkN_sound [] sk_nil 2 467536975 18340120554976 399 NB (by decide +kernel) rfl (by decide))

private theorem near232 : Good 2 189371317675 7428347873929136 403 NB :=
  (chkN_sound [] sk_nil 2 189371317675 7428347873929136 403 NB (by decide +kernel) rfl (by decide))

private theorem near233 : Good 2 206753800675 8109328531118672 421 NB :=
  (chkN_sound [] sk_nil 2 206753800675 8109328531118672 421 NB (by decide +kernel) rfl (by decide))

private theorem near234 : Good 2 495801175 19446057472864 423 NB :=
  (chkN_sound [] sk_nil 2 495801175 19446057472864 423 NB (by decide +kernel) rfl (by decide))

private theorem near235 : Good 2 509933275 19999025931808 435 NB :=
  (chkN_sound [] sk_nil 2 509933275 19999025931808 435 NB (by decide +kernel) rfl (by decide))

private theorem near236 : Good 2 224899417075 8820169485091184 439 NB :=
  (chkN_sound [] sk_nil 2 224899417075 8820169485091184 439 NB (by decide +kernel) rfl (by decide))

private theorem near237 : Good 3 1177675 46080704912 165 NB :=
  (good_split (chkN_sound [(2, 32844178075, 1292886337715984, 169), (2, 35246635075, 1387167459965936, 175), (2, 37733884675, 1484766392969552, 181), (2, 42962761675, 1689917691237776, 193), (2, 45704389075, 1797470056502384, 199), (2, 60684415075, 2384999044130384, 229), (2, 63934798075, 2512458273916976, 235), (2, 67269973675, 2643235314457232, 241), (2, 283819675, 11151530588704, 243), (2, 290885725, 11428014818176, 249)] (sk_cons near206 (sk_cons near207 (sk_cons near208 (sk_cons near209 (sk_cons near210 (sk_cons near211 (sk_cons near212 (sk_cons near213 (sk_cons near214 (sk_cons near215 sk_nil)))))))))) 3 1177675 46080704912 165 249 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 81458602075, 3199521584154896, 265), (2, 85217740675, 3346887678463472, 271), (2, 326215975, 12810435965536, 279), (2, 92990395675, 3651573299341616, 283), (2, 333282025, 13086920195008, 285), (2, 101102221075, 3969530163234416, 295), (2, 105285322675, 4133485311311312, 301)] (sk_cons near216 (sk_cons near217 (sk_cons near218 (sk_cons near219 (sk_cons near220 (sk_cons near221 (sk_cons near222 sk_nil))))))) 3 1177675 46080704912 249 303 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 118343383075, 4645257620063984, 319), (2, 389810425, 15298794030784, 333), (2, 396876475, 15575278260256, 339), (2, 141802669075, 5564567683058384, 349)] (sk_cons near223 (sk_cons near224 (sk_cons near225 (sk_cons near226 sk_nil)))) 3 1177675 46080704912 303 353 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 167381770075, 6566823014894384, 379), (2, 172751968075, 6777227513522576, 385), (2, 178206958675, 6990949822904432, 391), (2, 460470925, 18063636325504, 393), (2, 467536975, 18340120554976, 399), (2, 189371317675, 7428347873929136, 403), (2, 206753800675, 8109328531118672, 421), (2, 495801175, 19446057472864, 423), (2, 509933275, 19999025931808, 435), (2, 224899417075, 8820169485091184, 439)] (sk_cons near227 (sk_cons near228 (sk_cons near229 (sk_cons near230 (sk_cons near231 (sk_cons near232 (sk_cons near233 (sk_cons near234 (sk_cons near235 (sk_cons near236 sk_nil)))))))))) 3 1177675 46080704912 353 439 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1177675 46080704912 439 NB (by decide +kernel) rfl (by decide))))))

private theorem near238 : Good 2 36471142525 1434788496733592 183 NB :=
  (chkN_sound [] sk_nil 2 36471142525 1434788496733592 183 NB (by decide +kernel) rfl (by decide))

private theorem near239 : Good 2 38889118825 1529389936078664 195 NB :=
  (chkN_sound [] sk_nil 2 38889118825 1529389936078664 195 NB (by decide +kernel) rfl (by decide))

private theorem near240 : Good 2 42516083275 1671292095096272 213 NB :=
  (chkN_sound [] sk_nil 2 42516083275 1671292095096272 213 NB (by decide +kernel) rfl (by decide))

private theorem near241 : Good 2 44934059575 1765893534441344 225 NB :=
  (chkN_sound [] sk_nil 2 44934059575 1765893534441344 225 NB (by decide +kernel) rfl (by decide))

private theorem near242 : Good 2 48561024025 1907795693458952 243 NB :=
  (chkN_sound [] sk_nil 2 48561024025 1907795693458952 243 NB (by decide +kernel) rfl (by decide))

private theorem near243 : Good 2 49770012175 1955096413131488 249 NB :=
  (chkN_sound [] sk_nil 2 49770012175 1955096413131488 249 NB (by decide +kernel) rfl (by decide))

private theorem near244 : Good 2 57023941075 2238900731166704 285 NB :=
  (chkN_sound [] sk_nil 2 57023941075 2238900731166704 285 NB (by decide +kernel) rfl (by decide))

private theorem near245 : Good 2 66695846275 2617306488546992 333 NB :=
  (chkN_sound [] sk_nil 2 66695846275 2617306488546992 333 NB (by decide +kernel) rfl (by decide))

private theorem near246 : Good 2 67904834425 2664607208219528 339 NB :=
  (chkN_sound [] sk_nil 2 67904834425 2664607208219528 339 NB (by decide +kernel) rfl (by decide))

private theorem near247 : Good 2 72740787025 2853810086909672 363 NB :=
  (chkN_sound [] sk_nil 2 72740787025 2853810086909672 363 NB (by decide +kernel) rfl (by decide))

private theorem near248 : Good 3 201498025 7883453278756 169 NB :=
  (good_split (chkN_sound [(2, 36471142525, 1434788496733592, 183), (2, 38889118825, 1529389936078664, 195), (2, 42516083275, 1671292095096272, 213), (2, 44934059575, 1765893534441344, 225), (2, 48561024025, 1907795693458952, 243), (2, 49770012175, 1955096413131488, 249), (2, 57023941075, 2238900731166704, 285), (2, 66695846275, 2617306488546992, 333), (2, 67904834425, 2664607208219528, 339), (2, 72740787025, 2853810086909672, 363)] (sk_cons near238 (sk_cons near239 (sk_cons near240 (sk_cons near241 (sk_cons near242 (sk_cons near243 (sk_cons near244 (sk_cons near245 (sk_cons near246 (sk_cons near247 sk_nil)))))))))) 3 201498025 7883453278756 169 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 201498025 7883453278756 363 NB (by decide +kernel) rfl (by decide)))

private theorem near249 : Good 2 39138901525 1539417547035368 183 NB :=
  (chkN_sound [] sk_nil 2 39138901525 1539417547035368 183 NB (by decide +kernel) rfl (by decide))

private theorem near250 : Good 2 41733745825 1640917605081656 195 NB :=
  (chkN_sound [] sk_nil 2 41733745825 1640917605081656 195 NB (by decide +kernel) rfl (by decide))

private theorem near251 : Good 2 45626012275 1793167692151088 213 NB :=
  (chkN_sound [] sk_nil 2 45626012275 1793167692151088 213 NB (by decide +kernel) rfl (by decide))

private theorem near252 : Good 2 48220856575 1894667750197376 225 NB :=
  (chkN_sound [] sk_nil 2 48220856575 1894667750197376 225 NB (by decide +kernel) rfl (by decide))

private theorem near253 : Good 2 52113123025 2046917837266808 243 NB :=
  (chkN_sound [] sk_nil 2 52113123025 2046917837266808 243 NB (by decide +kernel) rfl (by decide))

private theorem near254 : Good 2 53410545175 2097667866289952 249 NB :=
  (chkN_sound [] sk_nil 2 53410545175 2097667866289952 249 NB (by decide +kernel) rfl (by decide))

private theorem near255 : Good 2 67682188825 2655918185544536 315 NB :=
  (chkN_sound [] sk_nil 2 67682188825 2655918185544536 315 NB (by decide +kernel) rfl (by decide))

private theorem near256 : Good 2 71574455275 2808168272613968 333 NB :=
  (chkN_sound [] sk_nil 2 71574455275 2808168272613968 333 NB (by decide +kernel) rfl (by decide))

private theorem near257 : Good 2 72871877425 2858918301637112 339 NB :=
  (chkN_sound [] sk_nil 2 72871877425 2858918301637112 339 NB (by decide +kernel) rfl (by decide))

private theorem near258 : Good 2 78061566025 3061918417729688 363 NB :=
  (chkN_sound [] sk_nil 2 78061566025 3061918417729688 363 NB (by decide +kernel) rfl (by decide))

private theorem near259 : Good 3 216237025 8458338170524 175 NB :=
  (good_split (chkN_sound [(2, 39138901525, 1539417547035368, 183), (2, 41733745825, 1640917605081656, 195), (2, 45626012275, 1793167692151088, 213), (2, 48220856575, 1894667750197376, 225), (2, 52113123025, 2046917837266808, 243), (2, 53410545175, 2097667866289952, 249), (2, 67682188825, 2655918185544536, 315), (2, 71574455275, 2808168272613968, 333), (2, 72871877425, 2858918301637112, 339), (2, 78061566025, 3061918417729688, 363)] (sk_cons near249 (sk_cons near250 (sk_cons near251 (sk_cons near252 (sk_cons near253 (sk_cons near254 (sk_cons near255 (sk_cons near256 (sk_cons near257 (sk_cons near258 sk_nil)))))))))) 3 216237025 8458338170524 175 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 216237025 8458338170524 363 NB (by decide +kernel) rfl (by decide)))

private theorem near260 : Good 2 41900816725 1647728558051576 183 NB :=
  (chkN_sound [] sk_nil 2 41900816725 1647728558051576 183 NB (by decide +kernel) rfl (by decide))

private theorem near261 : Good 2 44678771425 1756370001439592 195 NB :=
  (chkN_sound [] sk_nil 2 44678771425 1756370001439592 195 NB (by decide +kernel) rfl (by decide))

private theorem near262 : Good 2 48845703475 1919332166521616 213 NB :=
  (chkN_sound [] sk_nil 2 48845703475 1919332166521616 213 NB (by decide +kernel) rfl (by decide))

private theorem near263 : Good 2 51623658175 2027973609909632 225 NB :=
  (chkN_sound [] sk_nil 2 51623658175 2027973609909632 225 NB (by decide +kernel) rfl (by decide))

private theorem near264 : Good 2 55790590225 2190935774991656 243 NB :=
  (chkN_sound [] sk_nil 2 55790590225 2190935774991656 243 NB (by decide +kernel) rfl (by decide))

private theorem near265 : Good 2 65513431675 2571180826849712 285 NB :=
  (chkN_sound [] sk_nil 2 65513431675 2571180826849712 285 NB (by decide +kernel) rfl (by decide))

private theorem near266 : Good 2 72458318425 2842784435319752 315 NB :=
  (chkN_sound [] sk_nil 2 72458318425 2842784435319752 315 NB (by decide +kernel) rfl (by decide))

private theorem near267 : Good 2 76625250475 3005746600401776 333 NB :=
  (chkN_sound [] sk_nil 2 76625250475 3005746600401776 333 NB (by decide +kernel) rfl (by decide))

private theorem near268 : Good 2 78014227825 3060067322095784 339 NB :=
  (chkN_sound [] sk_nil 2 78014227825 3060067322095784 339 NB (by decide +kernel) rfl (by decide))

private theorem near269 : Good 2 83570137225 3277350208871816 363 NB :=
  (chkN_sound [] sk_nil 2 83570137225 3277350208871816 363 NB (by decide +kernel) rfl (by decide))

private theorem near270 : Good 3 231496225 9053453615668 181 NB :=
  (good_split (chkN_sound [(2, 41900816725, 1647728558051576, 183), (2, 44678771425, 1756370001439592, 195), (2, 48845703475, 1919332166521616, 213), (2, 51623658175, 2027973609909632, 225), (2, 55790590225, 2190935774991656, 243), (2, 65513431675, 2571180826849712, 285), (2, 72458318425, 2842784435319752, 315), (2, 76625250475, 3005746600401776, 333), (2, 78014227825, 3060067322095784, 339), (2, 83570137225, 3277350208871816, 363)] (sk_cons near260 (sk_cons near261 (sk_cons near262 (sk_cons near263 (sk_cons near264 (sk_cons near265 (sk_cons near266 (sk_cons near267 (sk_cons near268 (sk_cons near269 sk_nil)))))))))) 3 231496225 9053453615668 181 363 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 231496225 9053453615668 363 NB (by decide +kernel) rfl (by decide)))

private theorem near271 : Good 2 47707115725 1875396462227288 193 NB :=
  (chkN_sound [] sk_nil 2 47707115725 1875396462227288 193 NB (by decide +kernel) rfl (by decide))

private theorem near272 : Good 2 50751499525 1994753355386792 199 NB :=
  (chkN_sound [] sk_nil 2 50751499525 1994753355386792 199 NB (by decide +kernel) rfl (by decide))

private theorem near273 : Good 2 67385761525 2646767231900792 229 NB :=
  (chkN_sound [] sk_nil 2 67385761525 2646767231900792 229 NB (by decide +kernel) rfl (by decide))

private theorem near274 : Good 2 70995082525 2788215889346888 235 NB :=
  (chkN_sound [] sk_nil 2 70995082525 2788215889346888 235 NB (by decide +kernel) rfl (by decide))

private theorem near275 : Good 2 74698559725 2933346507507416 241 NB :=
  (chkN_sound [] sk_nil 2 74698559725 2933346507507416 241 NB (by decide +kernel) rfl (by decide))

private theorem near276 : Good 2 315161725 12375479067952 243 NB :=
  (chkN_sound [] sk_nil 2 315161725 12375479067952 243 NB (by decide +kernel) rfl (by decide))

private theorem near277 : Good 2 82387982725 3234653625971768 253 NB :=
  (chkN_sound [] sk_nil 2 82387982725 3234653625971768 253 NB (by decide +kernel) rfl (by decide))

private theorem near278 : Good 2 86373928525 3390830126275592 259 NB :=
  (chkN_sound [] sk_nil 2 86373928525 3390830126275592 259 NB (by decide +kernel) rfl (by decide))

private theorem near279 : Good 2 90454030525 3550688587293848 265 NB :=
  (chkN_sound [] sk_nil 2 90454030525 3550688587293848 265 NB (by decide +kernel) rfl (by decide))

private theorem near280 : Good 2 94628288725 3714229009026536 271 NB :=
  (chkN_sound [] sk_nil 2 94628288725 3714229009026536 271 NB (by decide +kernel) rfl (by decide))

private theorem near281 : Good 2 370086175 14523289484704 285 NB :=
  (chkN_sound [] sk_nil 2 370086175 14523289484704 285 NB (by decide +kernel) rfl (by decide))

private theorem near282 : Good 2 112266883525 4405210303101608 295 NB :=
  (chkN_sound [] sk_nil 2 112266883525 4405210303101608 295 NB (by decide +kernel) rfl (by decide))

private theorem near283 : Good 2 409317925 16057439782384 315 NB :=
  (chkN_sound [] sk_nil 2 409317925 16057439782384 315 NB (by decide +kernel) rfl (by decide))

private theorem near284 : Good 2 131411977525 5155102968607592 319 NB :=
  (chkN_sound [] sk_nil 2 131411977525 5155102968607592 319 NB (by decide +kernel) rfl (by decide))

private theorem near285 : Good 2 136433641525 5351781036770168 325 NB :=
  (chkN_sound [] sk_nil 2 136433641525 5351781036770168 325 NB (by decide +kernel) rfl (by decide))

private theorem near286 : Good 2 432856975 16977929960992 333 NB :=
  (chkN_sound [] sk_nil 2 432856975 16977929960992 333 NB (by decide +kernel) rfl (by decide))

private theorem near287 : Good 2 440703325 17284760020528 339 NB :=
  (chkN_sound [] sk_nil 2 440703325 17284760020528 339 NB (by decide +kernel) rfl (by decide))

private theorem near288 : Good 2 157461859525 6175312916564792 349 NB :=
  (chkN_sound [] sk_nil 2 157461859525 6175312916564792 349 NB (by decide +kernel) rfl (by decide))

private theorem near289 : Good 2 162954304525 6390400788299528 355 NB :=
  (chkN_sound [] sk_nil 2 162954304525 6390400788299528 355 NB (by decide +kernel) rfl (by decide))

private theorem near290 : Good 2 242924303725 9521601545864408 433 NB :=
  (chkN_sound [] sk_nil 2 242924303725 9521601545864408 433 NB (by decide +kernel) rfl (by decide))

private theorem near291 : Good 2 566244925 22194040973104 435 NB :=
  (chkN_sound [] sk_nil 2 566244925 22194040973104 435 NB (by decide +kernel) rfl (by decide))

private theorem near292 : Good 3 1307725 51138343256 183 NB :=
  (good_split (chkN_sound [(2, 47707115725, 1875396462227288, 193), (2, 50751499525, 1994753355386792, 199), (2, 67385761525, 2646767231900792, 229), (2, 70995082525, 2788215889346888, 235), (2, 74698559725, 2933346507507416, 241), (2, 315161725, 12375479067952, 243), (2, 82387982725, 3234653625971768, 253), (2, 86373928525, 3390830126275592, 259), (2, 90454030525, 3550688587293848, 265), (2, 94628288725, 3714229009026536, 271)] (sk_cons near271 (sk_cons near272 (sk_cons near273 (sk_cons near274 (sk_cons near275 (sk_cons near276 (sk_cons near277 (sk_cons near278 (sk_cons near279 (sk_cons near280 sk_nil)))))))))) 3 1307725 51138343256 183 271 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 370086175, 14523289484704, 285), (2, 112266883525, 4405210303101608, 295), (2, 409317925, 16057439782384, 315), (2, 131411977525, 5155102968607592, 319), (2, 136433641525, 5351781036770168, 325), (2, 432856975, 16977929960992, 333), (2, 440703325, 17284760020528, 339), (2, 157461859525, 6175312916564792, 349), (2, 162954304525, 6390400788299528, 355)] (sk_cons near281 (sk_cons near282 (sk_cons near283 (sk_cons near284 (sk_cons near285 (sk_cons near286 (sk_cons near287 (sk_cons near288 (sk_cons near289 sk_nil))))))))) 3 1307725 51138343256 271 357 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 242924303725, 9521601545864408, 433), (2, 566244925, 22194040973104, 435)] (sk_cons near290 (sk_cons near291 sk_nil)) 3 1307725 51138343256 357 441 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1307725 51138343256 441 NB (by decide +kernel) rfl (by decide)))))

private theorem near293 : Good 2 50870018425 1999048976220296 195 NB :=
  (chkN_sound [] sk_nil 2 50870018425 1999048976220296 195 NB (by decide +kernel) rfl (by decide))

private theorem near294 : Good 2 55614372475 2184527747209808 213 NB :=
  (chkN_sound [] sk_nil 2 55614372475 2184527747209808 213 NB (by decide +kernel) rfl (by decide))

private theorem near295 : Good 2 58777275175 2308180261202816 225 NB :=
  (chkN_sound [] sk_nil 2 58777275175 2308180261202816 225 NB (by decide +kernel) rfl (by decide))

private theorem near296 : Good 2 74591788675 2926442831167856 285 NB :=
  (chkN_sound [] sk_nil 2 74591788675 2926442831167856 285 NB (by decide +kernel) rfl (by decide))

private theorem near297 : Good 2 82499045425 3235574116150376 315 NB :=
  (chkN_sound [] sk_nil 2 82499045425 3235574116150376 315 NB (by decide +kernel) rfl (by decide))

private theorem near298 : Good 2 87243399475 3421052887139888 333 NB :=
  (chkN_sound [] sk_nil 2 87243399475 3421052887139888 333 NB (by decide +kernel) rfl (by decide))

private theorem near299 : Good 2 88824850825 3482879144136392 339 NB :=
  (chkN_sound [] sk_nil 2 88824850825 3482879144136392 339 NB (by decide +kernel) rfl (by decide))

private theorem near300 : Good 2 96732107575 3792010429118912 369 NB :=
  (chkN_sound [] sk_nil 2 96732107575 3792010429118912 369 NB (by decide +kernel) rfl (by decide))

private theorem near301 : Good 3 263575225 10304376166084 193 NB :=
  (good_split (chkN_sound [(2, 50870018425, 1999048976220296, 195), (2, 55614372475, 2184527747209808, 213), (2, 58777275175, 2308180261202816, 225), (2, 74591788675, 2926442831167856, 285), (2, 82499045425, 3235574116150376, 315), (2, 87243399475, 3421052887139888, 333), (2, 88824850825, 3482879144136392, 339), (2, 96732107575, 3792010429118912, 369)] (sk_cons near293 (sk_cons near294 (sk_cons near295 (sk_cons near296 (sk_cons near297 (sk_cons near298 (sk_cons near299 (sk_cons near300 sk_nil)))))))) 3 263575225 10304376166084 193 389 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 263575225 10304376166084 389 NB (by decide +kernel) rfl (by decide)))

private theorem near302 : Good 2 54116239825 2126275554643064 199 NB :=
  (chkN_sound [] sk_nil 2 54116239825 2126275554643064 199 NB (by decide +kernel) rfl (by decide))

private theorem near303 : Good 2 68105111425 2674429141883576 223 NB :=
  (chkN_sound [] sk_nil 2 68105111425 2674429141883576 223 NB (by decide +kernel) rfl (by decide))

private theorem near304 : Good 2 71853325825 2821279357081064 229 NB :=
  (chkN_sound [] sk_nil 2 71853325825 2821279357081064 229 NB (by decide +kernel) rfl (by decide))

private theorem near305 : Good 2 75701938825 2972054299633496 235 NB :=
  (chkN_sound [] sk_nil 2 75701938825 2972054299633496 235 NB (by decide +kernel) rfl (by decide))

private theorem near306 : Good 2 79650950425 3126753969540872 241 NB :=
  (chkN_sound [] sk_nil 2 79650950425 3126753969540872 241 NB (by decide +kernel) rfl (by decide))

private theorem near307 : Good 2 336056425 13191444720784 243 NB :=
  (chkN_sound [] sk_nil 2 336056425 13191444720784 243 NB (by decide +kernel) rfl (by decide))

private theorem near308 : Good 2 344422975 13518505333696 249 NB :=
  (chkN_sound [] sk_nil 2 344422975 13518505333696 249 NB (by decide +kernel) rfl (by decide))

private theorem near309 : Good 2 87850169425 3447927491420456 253 NB :=
  (chkN_sound [] sk_nil 2 87850169425 3447927491420456 253 NB (by decide +kernel) rfl (by decide))

private theorem near310 : Good 2 92100376825 3614401343392664 259 NB :=
  (chkN_sound [] sk_nil 2 92100376825 3614401343392664 259 NB (by decide +kernel) rfl (by decide))

private theorem near311 : Good 2 96450982825 3784799922719816 265 NB :=
  (chkN_sound [] sk_nil 2 96450982825 3784799922719816 265 NB (by decide +kernel) rfl (by decide))

private theorem near312 : Good 2 110105192425 4319544024830936 283 NB :=
  (chkN_sound [] sk_nil 2 110105192425 4319544024830936 283 NB (by decide +kernel) rfl (by decide))

private theorem near313 : Good 2 394622275 15480869011168 285 NB :=
  (chkN_sound [] sk_nil 2 394622275 15480869011168 285 NB (by decide +kernel) rfl (by decide))

private theorem near314 : Good 2 124662989425 4889610673136552 301 NB :=
  (chkN_sound [] sk_nil 2 124662989425 4889610673136552 301 NB (by decide +kernel) rfl (by decide))

private theorem near315 : Good 2 461554675 18097353914464 333 NB :=
  (chkN_sound [] sk_nil 2 461554675 18097353914464 333 NB (by decide +kernel) rfl (by decide))

private theorem near316 : Good 2 469921225 18424414527376 339 NB :=
  (chkN_sound [] sk_nil 2 469921225 18424414527376 339 NB (by decide +kernel) rfl (by decide))

private theorem near317 : Good 2 167901319825 6582476405569064 349 NB :=
  (chkN_sound [] sk_nil 2 167901319825 6582476405569064 349 NB (by decide +kernel) rfl (by decide))

private theorem near318 : Good 2 173757904825 6811745895220376 355 NB :=
  (chkN_sound [] sk_nil 2 173757904825 6811745895220376 355 NB (by decide +kernel) rfl (by decide))

private theorem near319 : Good 2 179714888425 7044940112226632 361 NB :=
  (chkN_sound [] sk_nil 2 179714888425 7044940112226632 361 NB (by decide +kernel) rfl (by decide))

private theorem near320 : Good 2 503387425 19732656979024 363 NB :=
  (chkN_sound [] sk_nil 2 503387425 19732656979024 363 NB (by decide +kernel) rfl (by decide))

private theorem near321 : Good 2 511753975 20059717591936 369 NB :=
  (chkN_sound [] sk_nil 2 511753975 20059717591936 369 NB (by decide +kernel) rfl (by decide))

private theorem near322 : Good 2 198188230825 7768071127375064 379 NB :=
  (chkN_sound [] sk_nil 2 198188230825 7768071127375064 379 NB (by decide +kernel) rfl (by decide))

private theorem near323 : Good 2 204546808825 8016964253801096 385 NB :=
  (chkN_sound [] sk_nil 2 204546808825 8016964253801096 385 NB (by decide +kernel) rfl (by decide))

private theorem near324 : Good 2 211005785425 8269782107582072 391 NB :=
  (chkN_sound [] sk_nil 2 211005785425 8269782107582072 391 NB (by decide +kernel) rfl (by decide))

private theorem near325 : Good 3 1394425 54510102152 195 NB :=
  (good_split (chkN_sound [(2, 54116239825, 2126275554643064, 199), (2, 68105111425, 2674429141883576, 223), (2, 71853325825, 2821279357081064, 229), (2, 75701938825, 2972054299633496, 235), (2, 79650950425, 3126753969540872, 241), (2, 336056425, 13191444720784, 243), (2, 344422975, 13518505333696, 249), (2, 87850169425, 3447927491420456, 253), (2, 92100376825, 3614401343392664, 259), (2, 96450982825, 3784799922719816, 265)] (sk_cons near302 (sk_cons near303 (sk_cons near304 (sk_cons near305 (sk_cons near306 (sk_cons near307 (sk_cons near308 (sk_cons near309 (sk_cons near310 (sk_cons near311 sk_nil)))))))))) 3 1394425 54510102152 195 265 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 110105192425, 4319544024830936, 283), (2, 394622275, 15480869011168, 285), (2, 124662989425, 4889610673136552, 301)] (sk_cons near312 (sk_cons near313 (sk_cons near314 sk_nil))) 3 1394425 54510102152 265 307 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 461554675, 18097353914464, 333), (2, 469921225, 18424414527376, 339), (2, 167901319825, 6582476405569064, 349), (2, 173757904825, 6811745895220376, 355), (2, 179714888425, 7044940112226632, 361), (2, 503387425, 19732656979024, 363), (2, 511753975, 20059717591936, 369), (2, 198188230825, 7768071127375064, 379), (2, 204546808825, 8016964253801096, 385), (2, 211005785425, 8269782107582072, 391)] (sk_cons near315 (sk_cons near316 (sk_cons near317 (sk_cons near318 (sk_cons near319 (sk_cons near320 (sk_cons near321 (sk_cons near322 (sk_cons near323 (sk_cons near324 sk_nil)))))))))) 3 1394425 54510102152 307 391 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1394425 54510102152 391 NB (by decide +kernel) rfl (by decide)))))

private theorem near326 : Good 2 59163350275 2323558853527472 213 NB :=
  (chkN_sound [] sk_nil 2 59163350275 2323558853527472 213 NB (by decide +kernel) rfl (by decide))

private theorem near327 : Good 2 62528090575 2455081052783744 225 NB :=
  (chkN_sound [] sk_nil 2 62528090575 2455081052783744 225 NB (by decide +kernel) rfl (by decide))

private theorem near328 : Good 2 79351792075 3112692049065104 285 NB :=
  (chkN_sound [] sk_nil 2 79351792075 3112692049065104 285 NB (by decide +kernel) rfl (by decide))

private theorem near329 : Good 2 92810753275 3638780846090192 333 NB :=
  (chkN_sound [] sk_nil 2 92810753275 3638780846090192 333 NB (by decide +kernel) rfl (by decide))

private theorem near330 : Good 2 94493123425 3704541945718328 339 NB :=
  (chkN_sound [] sk_nil 2 94493123425 3704541945718328 339 NB (by decide +kernel) rfl (by decide))

private theorem near331 : Good 2 102904974175 4033347443859008 369 NB :=
  (chkN_sound [] sk_nil 2 102904974175 4033347443859008 369 NB (by decide +kernel) rfl (by decide))

private theorem near332 : Good 3 280395025 10960183271356 199 NB :=
  (good_split (chkN_sound [(2, 59163350275, 2323558853527472, 213), (2, 62528090575, 2455081052783744, 225), (2, 79351792075, 3112692049065104, 285), (2, 92810753275, 3638780846090192, 333), (2, 94493123425, 3704541945718328, 339), (2, 102904974175, 4033347443859008, 369)] (sk_cons near326 (sk_cons near327 (sk_cons near328 (sk_cons near329 (sk_cons near330 (sk_cons near331 sk_nil)))))) 3 280395025 10960183271356 199 381 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 280395025 10960183271356 381 NB (by decide +kernel) rfl (by decide)))

private theorem near333 : Good 2 78554672275 3083047544851472 229 NB :=
  (chkN_sound [] sk_nil 2 78554672275 3083047544851472 229 NB (by decide +kernel) rfl (by decide))

private theorem near334 : Good 2 82762223275 3247811915063408 235 NB :=
  (chkN_sound [] sk_nil 2 82762223275 3247811915063408 235 NB (by decide +kernel) rfl (by decide))

private theorem near335 : Good 2 87079536475 3416865162591056 241 NB :=
  (chkN_sound [] sk_nil 2 87079536475 3416865162591056 241 NB (by decide +kernel) rfl (by decide))

private theorem near336 : Good 2 367398475 14415393200032 243 NB :=
  (chkN_sound [] sk_nil 2 367398475 14415393200032 243 NB (by decide +kernel) rfl (by decide))

private theorem near337 : Good 2 376545325 14772799643008 249 NB :=
  (chkN_sound [] sk_nil 2 376545325 14772799643008 249 NB (by decide +kernel) rfl (by decide))

private theorem near338 : Good 2 96043449475 3767838289593488 253 NB :=
  (chkN_sound [] sk_nil 2 96043449475 3767838289593488 253 NB (by decide +kernel) rfl (by decide))

private theorem near339 : Good 2 100690049275 3949758169068272 259 NB :=
  (chkN_sound [] sk_nil 2 100690049275 3949758169068272 259 NB (by decide +kernel) rfl (by decide))

private theorem near340 : Good 2 105446411275 4135966925858768 265 NB :=
  (chkN_sound [] sk_nil 2 105446411275 4135966925858768 265 NB (by decide +kernel) rfl (by decide))

private theorem near341 : Good 2 110312535475 4326464559964976 271 NB :=
  (chkN_sound [] sk_nil 2 110312535475 4326464559964976 271 NB (by decide +kernel) rfl (by decide))

private theorem near342 : Good 2 422279575 16559831857888 279 NB :=
  (chkN_sound [] sk_nil 2 422279575 16559831857888 279 NB (by decide +kernel) rfl (by decide))

private theorem near343 : Good 2 147448746475 5780036563548368 313 NB :=
  (chkN_sound [] sk_nil 2 147448746475 5780036563548368 313 NB (by decide +kernel) rfl (by decide))

private theorem near344 : Good 2 477160675 18704270515744 315 NB :=
  (chkN_sound [] sk_nil 2 477160675 18704270515744 315 NB (by decide +kernel) rfl (by decide))

private theorem near345 : Good 2 153192968275 6004845216180272 319 NB :=
  (chkN_sound [] sk_nil 2 153192968275 6004845216180272 319 NB (by decide +kernel) rfl (by decide))

private theorem near346 : Good 2 159046952275 6233942746127888 325 NB :=
  (chkN_sound [] sk_nil 2 159046952275 6233942746127888 325 NB (by decide +kernel) rfl (by decide))

private theorem near347 : Good 2 504601225 19776489844672 333 NB :=
  (chkN_sound [] sk_nil 2 504601225 19776489844672 333 NB (by decide +kernel) rfl (by decide))

private theorem near348 : Good 2 513748075 20133896287648 339 NB :=
  (chkN_sound [] sk_nil 2 513748075 20133896287648 339 NB (by decide +kernel) rfl (by decide))

private theorem near349 : Good 2 183560510275 7193221639075472 349 NB :=
  (chkN_sound [] sk_nil 2 183560510275 7193221639075472 349 NB (by decide +kernel) rfl (by decide))

private theorem near350 : Good 3 1524475 59567740496 213 NB :=
  (good_split (chkN_sound [(2, 78554672275, 3083047544851472, 229), (2, 82762223275, 3247811915063408, 235), (2, 87079536475, 3416865162591056, 241), (2, 367398475, 14415393200032, 243), (2, 376545325, 14772799643008, 249), (2, 96043449475, 3767838289593488, 253), (2, 100690049275, 3949758169068272, 259), (2, 105446411275, 4135966925858768, 265), (2, 110312535475, 4326464559964976, 271), (2, 422279575, 16559831857888, 279)] (sk_cons near333 (sk_cons near334 (sk_cons near335 (sk_cons near336 (sk_cons near337 (sk_cons near338 (sk_cons near339 (sk_cons near340 (sk_cons near341 (sk_cons near342 sk_nil)))))))))) 3 1524475 59567740496 213 279 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 147448746475, 5780036563548368, 313), (2, 477160675, 18704270515744, 315), (2, 153192968275, 6004845216180272, 319), (2, 159046952275, 6233942746127888, 325), (2, 504601225, 19776489844672, 333), (2, 513748075, 20133896287648, 339), (2, 183560510275, 7193221639075472, 349)] (sk_cons near343 (sk_cons near344 (sk_cons near345 (sk_cons near346 (sk_cons near347 (sk_cons near348 (sk_cons near349 sk_nil))))))) 3 1524475 59567740496 279 349 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1524475 59567740496 349 NB (by decide +kernel) rfl (by decide))))

private theorem near351 : Good 2 97746714325 3832429388884712 279 NB :=
  (chkN_sound [] sk_nil 2 97746714325 3832429388884712 279 NB (by decide +kernel) rfl (by decide))

private theorem near352 : Good 2 99863971675 3915143692241936 285 NB :=
  (chkN_sound [] sk_nil 2 99863971675 3915143692241936 285 NB (by decide +kernel) rfl (by decide))

private theorem near353 : Good 2 110450258425 4328715209028056 315 NB :=
  (chkN_sound [] sk_nil 2 110450258425 4328715209028056 315 NB (by decide +kernel) rfl (by decide))

private theorem near354 : Good 3 352876225 13785717226204 223 NB :=
  (good_split (chkN_sound [(2, 97746714325, 3832429388884712, 279), (2, 99863971675, 3915143692241936, 285), (2, 110450258425, 4328715209028056, 315)] (sk_cons near351 (sk_cons near352 (sk_cons near353 sk_nil))) 3 352876225 13785717226204 223 315 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 352876225 13785717226204 315 NB (by decide +kernel) rfl (by decide)))

private theorem near355 : Good 2 92031927175 3610272624624512 241 NB :=
  (chkN_sound [] sk_nil 2 92031927175 3610272624624512 241 NB (by decide +kernel) rfl (by decide))

private theorem near356 : Good 2 388293175 15231358852864 243 NB :=
  (chkN_sound [] sk_nil 2 388293175 15231358852864 243 NB (by decide +kernel) rfl (by decide))

private theorem near357 : Good 2 397960225 15608995849216 249 NB :=
  (chkN_sound [] sk_nil 2 397960225 15608995849216 249 NB (by decide +kernel) rfl (by decide))

private theorem near358 : Good 2 106416497575 4173329386185344 259 NB :=
  (chkN_sound [] sk_nil 2 106416497575 4173329386185344 259 NB (by decide +kernel) rfl (by decide))

private theorem near359 : Good 2 127219989175 4987514750320256 283 NB :=
  (chkN_sound [] sk_nil 2 127219989175 4987514750320256 283 NB (by decide +kernel) rfl (by decide))

private theorem near360 : Good 2 455962525 17874817827328 285 NB :=
  (chkN_sound [] sk_nil 2 455962525 17874817827328 285 NB (by decide +kernel) rfl (by decide))

private theorem near361 : Good 2 138317762575 5421797296125056 295 NB :=
  (chkN_sound [] sk_nil 2 138317762575 5421797296125056 295 NB (by decide +kernel) rfl (by decide))

private theorem near362 : Good 2 144040656175 5645736034961792 301 NB :=
  (chkN_sound [] sk_nil 2 144040656175 5645736034961792 301 NB (by decide +kernel) rfl (by decide))

private theorem near363 : Good 2 155834457175 6107208444503936 313 NB :=
  (chkN_sound [] sk_nil 2 155834457175 6107208444503936 313 NB (by decide +kernel) rfl (by decide))

private theorem near364 : Good 2 504297775 19763002809088 315 NB :=
  (chkN_sound [] sk_nil 2 504297775 19763002809088 315 NB (by decide +kernel) rfl (by decide))

private theorem near365 : Good 2 161905364575 6344742115209344 319 NB :=
  (chkN_sound [] sk_nil 2 161905364575 6344742115209344 319 NB (by decide +kernel) rfl (by decide))

private theorem near366 : Good 2 168092276575 6586807429870976 325 NB :=
  (chkN_sound [] sk_nil 2 168092276575 6586807429870976 325 NB (by decide +kernel) rfl (by decide))

private theorem near367 : Good 2 533298925 20895913798144 333 NB :=
  (chkN_sound [] sk_nil 2 533298925 20895913798144 333 NB (by decide +kernel) rfl (by decide))

private theorem near368 : Good 2 542965975 21273550794496 339 NB :=
  (chkN_sound [] sk_nil 2 542965975 21273550794496 339 NB (by decide +kernel) rfl (by decide))

private theorem near369 : Good 3 1611175 62939499392 225 NB :=
  (good_split (chkN_sound [(2, 92031927175, 3610272624624512, 241), (2, 388293175, 15231358852864, 243), (2, 397960225, 15608995849216, 249), (2, 106416497575, 4173329386185344, 259)] (sk_cons near355 (sk_cons near356 (sk_cons near357 (sk_cons near358 sk_nil)))) 3 1611175 62939499392 225 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 127219989175, 4987514750320256, 283), (2, 455962525, 17874817827328, 285), (2, 138317762575, 5421797296125056, 295), (2, 144040656175, 5645736034961792, 301), (2, 155834457175, 6107208444503936, 313), (2, 504297775, 19763002809088, 315), (2, 161905364575, 6344742115209344, 319), (2, 168092276575, 6586807429870976, 325), (2, 533298925, 20895913798144, 333), (2, 542965975, 21273550794496, 339)] (sk_cons near359 (sk_cons near360 (sk_cons near361 (sk_cons near362 (sk_cons near363 (sk_cons near364 (sk_cons near365 (sk_cons near366 (sk_cons near367 (sk_cons near368 sk_nil)))))))))) 3 1611175 62939499392 259 339 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1611175 62939499392 339 NB (by decide +kernel) rfl (by decide))))

private theorem near370 : Good 2 105360058075 4130120295933104 285 NB :=
  (chkN_sound [] sk_nil 2 105360058075 4130120295933104 285 NB (by decide +kernel) rfl (by decide))

private theorem near371 : Good 2 123230315275 4828168796654192 333 NB :=
  (chkN_sound [] sk_nil 2 123230315275 4828168796654192 333 NB (by decide +kernel) rfl (by decide))

private theorem near372 : Good 2 125464097425 4915424859244328 339 NB :=
  (chkN_sound [] sk_nil 2 125464097425 4915424859244328 339 NB (by decide +kernel) rfl (by decide))

private theorem near373 : Good 2 134399226025 5264449109604872 363 NB :=
  (chkN_sound [] sk_nil 2 134399226025 5264449109604872 363 NB (by decide +kernel) rfl (by decide))

private theorem near374 : Good 2 136633008175 5351705172195008 369 NB :=
  (chkN_sound [] sk_nil 2 136633008175 5351705172195008 369 NB (by decide +kernel) rfl (by decide))

private theorem near375 : Good 3 372297025 14542677098356 229 NB :=
  (good_split (chkN_sound [(2, 105360058075, 4130120295933104, 285), (2, 123230315275, 4828168796654192, 333), (2, 125464097425, 4915424859244328, 339), (2, 134399226025, 5264449109604872, 363), (2, 136633008175, 5351705172195008, 369)] (sk_cons near370 (sk_cons near371 (sk_cons near372 (sk_cons near373 (sk_cons near374 sk_nil))))) 3 372297025 14542677098356 229 369 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 372297025 14542677098356 369 NB (by decide +kernel) rfl (by decide)))

private theorem near376 : Good 2 122770501825 4810438402499576 315 NB :=
  (chkN_sound [] sk_nil 2 122770501825 4810438402499576 315 NB (by decide +kernel) rfl (by decide))

private theorem near377 : Good 2 129830786275 5086196017929488 333 NB :=
  (chkN_sound [] sk_nil 2 129830786275 5086196017929488 333 NB (by decide +kernel) rfl (by decide))

private theorem near378 : Good 2 132184214425 5178115223072792 339 NB :=
  (chkN_sound [] sk_nil 2 132184214425 5178115223072792 339 NB (by decide +kernel) rfl (by decide))

private theorem near379 : Good 2 141597927025 5545792043646008 363 NB :=
  (chkN_sound [] sk_nil 2 141597927025 5545792043646008 363 NB (by decide +kernel) rfl (by decide))

private theorem near380 : Good 2 143951355175 5637711248789312 369 NB :=
  (chkN_sound [] sk_nil 2 143951355175 5637711248789312 369 NB (by decide +kernel) rfl (by decide))

private theorem near381 : Good 3 392238025 15319867523884 235 NB :=
  (good_split (chkN_sound [(2, 122770501825, 4810438402499576, 315), (2, 129830786275, 5086196017929488, 333), (2, 132184214425, 5178115223072792, 339), (2, 141597927025, 5545792043646008, 363), (2, 143951355175, 5637711248789312, 369)] (sk_cons near376 (sk_cons near377 (sk_cons near378 (sk_cons near379 (sk_cons near380 sk_nil))))) 3 392238025 15319867523884 235 377 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 392238025 15319867523884 377 NB (by decide +kernel) rfl (by decide)))

private theorem near382 : Good 3 412699225 16117288502788 241 NB :=
  (chkN_sound [] sk_nil 3 412699225 16117288502788 241 NB (by decide +kernel) rfl (by decide))

private theorem near383 : Good 2 120438792025 4721245264423688 265 NB :=
  (chkN_sound [] sk_nil 2 120438792025 4721245264423688 265 NB (by decide +kernel) rfl (by decide))

private theorem near384 : Good 2 125996782225 4938700110903416 271 NB :=
  (chkN_sound [] sk_nil 2 125996782225 4938700110903416 271 NB (by decide +kernel) rfl (by decide))

private theorem near385 : Good 2 482319325 18903204290608 279 NB :=
  (chkN_sound [] sk_nil 2 482319325 18903204290608 279 NB (by decide +kernel) rfl (by decide))

private theorem near386 : Good 2 137488867225 5388297185613848 283 NB :=
  (chkN_sound [] sk_nil 2 137488867225 5388297185613848 283 NB (by decide +kernel) rfl (by decide))

private theorem near387 : Good 2 492766675 19311187117024 285 NB :=
  (chkN_sound [] sk_nil 2 492766675 19311187117024 285 NB (by decide +kernel) rfl (by decide))

private theorem near388 : Good 2 155667256225 6099411252056936 301 NB :=
  (chkN_sound [] sk_nil 2 155667256225 6099411252056936 301 NB (by decide +kernel) rfl (by decide))

private theorem near389 : Good 3 1741225 67997137736 243 NB :=
  (good_split (chkN_sound [(2, 120438792025, 4721245264423688, 265), (2, 125996782225, 4938700110903416, 271), (2, 482319325, 18903204290608, 279), (2, 137488867225, 5388297185613848, 283), (2, 492766675, 19311187117024, 285), (2, 155667256225, 6099411252056936, 301)] (sk_cons near383 (sk_cons near384 (sk_cons near385 (sk_cons near386 (sk_cons near387 (sk_cons near388 sk_nil)))))) 3 1741225 67997137736 243 305 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1741225 67997137736 305 NB (by decide +kernel) rfl (by decide)))

private theorem near390 : Good 2 505034725 19789976880256 285 NB :=
  (chkN_sound [] sk_nil 2 505034725 19789976880256 285 NB (by decide +kernel) rfl (by decide))

private theorem near391 : Good 2 159542789575 6250636324421984 301 NB :=
  (chkN_sound [] sk_nil 2 159542789575 6250636324421984 301 NB (by decide +kernel) rfl (by decide))

private theorem near392 : Good 2 558571975 21880467395776 315 NB :=
  (chkN_sound [] sk_nil 2 558571975 21880467395776 315 NB (by decide +kernel) rfl (by decide))

private theorem near393 : Good 2 179330157175 7024535913267488 319 NB :=
  (chkN_sound [] sk_nil 2 179330157175 7024535913267488 319 NB (by decide +kernel) rfl (by decide))

private theorem near394 : Good 2 186182925175 7292536797357152 325 NB :=
  (chkN_sound [] sk_nil 2 186182925175 7292536797357152 325 NB (by decide +kernel) rfl (by decide))

private theorem near395 : Good 2 590694325 23134761705088 333 NB :=
  (chkN_sound [] sk_nil 2 590694325 23134761705088 333 NB (by decide +kernel) rfl (by decide))

private theorem near396 : Good 3 1784575 69683017184 249 NB :=
  (good_split (chkN_sound [(2, 505034725, 19789976880256, 285), (2, 159542789575, 6250636324421984, 301), (2, 558571975, 21880467395776, 315), (2, 179330157175, 7024535913267488, 319), (2, 186182925175, 7292536797357152, 325), (2, 590694325, 23134761705088, 333)] (sk_cons near390 (sk_cons near391 (sk_cons near392 (sk_cons near393 (sk_cons near394 (sk_cons near395 sk_nil)))))) 3 1784575 69683017184 249 337 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 1784575 69683017184 337 NB (by decide +kernel) rfl (by decide)))

private theorem near397 : Good 3 455182225 17772822120724 253 NB :=
  (chkN_sound [] sk_nil 3 455182225 17772822120724 253 NB (by decide +kernel) rfl (by decide))

private theorem near398 : Good 3 477204025 18630934759756 259 NB :=
  (chkN_sound [] sk_nil 3 477204025 18630934759756 259 NB (by decide +kernel) rfl (by decide))

private theorem near399 : Good 3 2001325 78112414424 279 NB :=
  (chkN_sound [] sk_nil 3 2001325 78112414424 279 NB (by decide +kernel) rfl (by decide))

private theorem near400 : Good 3 570493225 22265690849644 283 NB :=
  (chkN_sound [] sk_nil 3 570493225 22265690849644 283 NB (by decide +kernel) rfl (by decide))

private theorem near401 : Good 3 2044675 79798293872 285 NB :=
  (chkN_sound [] sk_nil 3 2044675 79798293872 285 NB (by decide +kernel) rfl (by decide))

private theorem near402 : Good 3 620259025 24204452214844 295 NB :=
  (chkN_sound [] sk_nil 3 620259025 24204452214844 295 NB (by decide +kernel) rfl (by decide))

private theorem near403 : Good 3 698809225 27264323412964 313 NB :=
  (chkN_sound [] sk_nil 3 698809225 27264323412964 313 NB (by decide +kernel) rfl (by decide))

private theorem near404 : Good 3 2261425 88227691112 315 NB :=
  (chkN_sound [] sk_nil 3 2261425 88227691112 315 NB (by decide +kernel) rfl (by decide))

private theorem near405 : Good 3 726033025 28324741585756 319 NB :=
  (chkN_sound [] sk_nil 3 726033025 28324741585756 319 NB (by decide +kernel) rfl (by decide))

private theorem near406 : Good 4 7225 280979908 19 NB :=
  (good_split (chkN_sound [(3, 49773025, 1959272898484, 85), (3, 57229225, 2250930042988, 91), (3, 73702225, 2894935992124, 103), (3, 744175, 29221910432, 105), (3, 82719025, 3247284796756, 109), (3, 92256025, 3619864154764, 115), (3, 917575, 35965428224, 129), (3, 123988225, 4858985549044, 133), (3, 135606025, 5312487120556, 139), (3, 160402225, 6280181923708, 151)] (sk_cons near0 (sk_cons near1 (sk_cons near17 (sk_cons near20 (sk_cons near47 (sk_cons near74 (sk_cons near100 (sk_cons near121 (sk_cons near137 (sk_cons near152 sk_nil)))))))))) 4 7225 280979908 19 151 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 1090975, 42708946016, 153), (3, 1134325, 44394825464, 159), (3, 1177675, 46080704912, 165), (3, 201498025, 7883453278756, 169), (3, 216237025, 8458338170524, 175), (3, 231496225, 9053453615668, 181), (3, 1307725, 51138343256, 183), (3, 263575225, 10304376166084, 193), (3, 1394425, 54510102152, 195), (3, 280395025, 10960183271356, 199)] (sk_cons near177 (sk_cons near205 (sk_cons near237 (sk_cons near248 (sk_cons near259 (sk_cons near270 (sk_cons near292 (sk_cons near301 (sk_cons near325 (sk_cons near332 sk_nil)))))))))) 4 7225 280979908 151 199 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 1524475, 59567740496, 213), (3, 352876225, 13785717226204, 223), (3, 1611175, 62939499392, 225), (3, 372297025, 14542677098356, 229), (3, 392238025, 15319867523884, 235), (3, 412699225, 16117288502788, 241), (3, 1741225, 67997137736, 243), (3, 1784575, 69683017184, 249), (3, 455182225, 17772822120724, 253), (3, 477204025, 18630934759756, 259)] (sk_cons near350 (sk_cons near354 (sk_cons near369 (sk_cons near375 (sk_cons near381 (sk_cons near382 (sk_cons near389 (sk_cons near396 (sk_cons near397 (sk_cons near398 sk_nil)))))))))) 4 7225 280979908 199 259 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(3, 2001325, 78112414424, 279), (3, 570493225, 22265690849644, 283), (3, 2044675, 79798293872, 285), (3, 620259025, 24204452214844, 295), (3, 698809225, 27264323412964, 313), (3, 2261425, 88227691112, 315), (3, 726033025, 28324741585756, 319)] (sk_cons near399 (sk_cons near400 (sk_cons near401 (sk_cons near402 (sk_cons near403 (sk_cons near404 (sk_cons near405 sk_nil))))))) 4 7225 280979908 259 321 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 7225 280979908 321 NB (by decide +kernel) rfl (by decide))))))

private theorem near407 : Good 2 61775412025 2431417104319808 285 NB :=
  (chkN_sound [] sk_nil 2 61775412025 2431417104319808 285 NB (by decide +kernel) rfl (by decide))

private theorem near408 : Good 2 67014316225 2636888972290496 309 NB :=
  (chkN_sound [] sk_nil 2 67014316225 2636888972290496 309 NB (by decide +kernel) rfl (by decide))

private theorem near409 : Good 2 68324042275 2688256939283168 315 NB :=
  (chkN_sound [] sk_nil 2 68324042275 2688256939283168 315 NB (by decide +kernel) rfl (by decide))

private theorem near410 : Good 2 72253220425 2842360840261184 333 NB :=
  (chkN_sound [] sk_nil 2 72253220425 2842360840261184 333 NB (by decide +kernel) rfl (by decide))

private theorem near411 : Good 2 73562946475 2893728807253856 339 NB :=
  (chkN_sound [] sk_nil 2 73562946475 2893728807253856 339 NB (by decide +kernel) rfl (by decide))

private theorem near412 : Good 2 78801850675 3099200675224544 363 NB :=
  (chkN_sound [] sk_nil 2 78801850675 3099200675224544 363 NB (by decide +kernel) rfl (by decide))

private theorem near413 : Good 2 80111576725 3150568642217216 369 NB :=
  (chkN_sound [] sk_nil 2 80111576725 3150568642217216 369 NB (by decide +kernel) rfl (by decide))

private theorem near414 : Good 2 81421302775 3201936609209888 375 NB :=
  (chkN_sound [] sk_nil 2 81421302775 3201936609209888 375 NB (by decide +kernel) rfl (by decide))

private theorem near415 : Good 2 86660206975 3407408477180576 399 NB :=
  (chkN_sound [] sk_nil 2 86660206975 3407408477180576 399 NB (by decide +kernel) rfl (by decide))

private theorem near416 : Good 2 91899111175 3612880345151264 423 NB :=
  (chkN_sound [] sk_nil 2 91899111175 3612880345151264 423 NB (by decide +kernel) rfl (by decide))

private theorem near417 : Good 2 114164454025 4486135784026688 525 NB :=
  (chkN_sound [] sk_nil 2 114164454025 4486135784026688 525 NB (by decide +kernel) rfl (by decide))

private theorem near418 : Good 2 118093632175 4640239685004704 543 NB :=
  (chkN_sound [] sk_nil 2 118093632175 4640239685004704 543 NB (by decide +kernel) rfl (by decide))

private theorem near419 : Good 2 119403358225 4691607651997376 549 NB :=
  (chkN_sound [] sk_nil 2 119403358225 4691607651997376 549 NB (by decide +kernel) rfl (by decide))

private theorem near420 : Good 2 124642262425 4897079519968064 573 NB :=
  (chkN_sound [] sk_nil 2 124642262425 4897079519968064 573 NB (by decide +kernel) rfl (by decide))

private theorem near421 : Good 2 125951988475 4948447486960736 579 NB :=
  (chkN_sound [] sk_nil 2 125951988475 4948447486960736 579 NB (by decide +kernel) rfl (by decide))

private theorem near422 : Good 3 218287675 8561327832112 69 NB :=
  (good_split (chkN_sound [(2, 61775412025, 2431417104319808, 285), (2, 67014316225, 2636888972290496, 309), (2, 68324042275, 2688256939283168, 315), (2, 72253220425, 2842360840261184, 333), (2, 73562946475, 2893728807253856, 339), (2, 78801850675, 3099200675224544, 363), (2, 80111576725, 3150568642217216, 369), (2, 81421302775, 3201936609209888, 375), (2, 86660206975, 3407408477180576, 399), (2, 91899111175, 3612880345151264, 423)] (sk_cons near407 (sk_cons near408 (sk_cons near409 (sk_cons near410 (sk_cons near411 (sk_cons near412 (sk_cons near413 (sk_cons near414 (sk_cons near415 (sk_cons near416 sk_nil)))))))))) 3 218287675 8561327832112 69 423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 114164454025, 4486135784026688, 525), (2, 118093632175, 4640239685004704, 543), (2, 119403358225, 4691607651997376, 549), (2, 124642262425, 4897079519968064, 573), (2, 125951988475, 4948447486960736, 579)] (sk_cons near417 (sk_cons near418 (sk_cons near419 (sk_cons near420 (sk_cons near421 sk_nil))))) 3 218287675 8561327832112 423 603 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 218287675 8561327832112 603 NB (by decide +kernel) rfl (by decide))))

private theorem near423 : Good 2 57318433825 2254650864962672 243 NB :=
  (chkN_sound [] sk_nil 2 57318433825 2254650864962672 243 NB (by decide +kernel) rfl (by decide))

private theorem near424 : Good 2 65880523525 2590053472973648 279 NB :=
  (chkN_sound [] sk_nil 2 65880523525 2590053472973648 279 NB (by decide +kernel) rfl (by decide))

private theorem near425 : Good 2 67307538475 2645953907642144 285 NB :=
  (chkN_sound [] sk_nil 2 67307538475 2645953907642144 285 NB (by decide +kernel) rfl (by decide))

private theorem near426 : Good 2 73015598275 2869555646316128 309 NB :=
  (chkN_sound [] sk_nil 2 73015598275 2869555646316128 309 NB (by decide +kernel) rfl (by decide))

private theorem near427 : Good 2 74442613225 2925456080984624 315 NB :=
  (chkN_sound [] sk_nil 2 74442613225 2925456080984624 315 NB (by decide +kernel) rfl (by decide))

private theorem near428 : Good 2 78723658075 3093157384990112 333 NB :=
  (chkN_sound [] sk_nil 2 78723658075 3093157384990112 333 NB (by decide +kernel) rfl (by decide))

private theorem near429 : Good 2 80150673025 3149057819658608 339 NB :=
  (chkN_sound [] sk_nil 2 80150673025 3149057819658608 339 NB (by decide +kernel) rfl (by decide))

private theorem near430 : Good 2 85858732825 3372659558332592 363 NB :=
  (chkN_sound [] sk_nil 2 85858732825 3372659558332592 363 NB (by decide +kernel) rfl (by decide))

private theorem near431 : Good 2 87285747775 3428559993001088 369 NB :=
  (chkN_sound [] sk_nil 2 87285747775 3428559993001088 369 NB (by decide +kernel) rfl (by decide))

private theorem near432 : Good 2 88712762725 3484460427669584 375 NB :=
  (chkN_sound [] sk_nil 2 88712762725 3484460427669584 375 NB (by decide +kernel) rfl (by decide))

private theorem near433 : Good 2 92993807575 3652161731675072 393 NB :=
  (chkN_sound [] sk_nil 2 92993807575 3652161731675072 393 NB (by decide +kernel) rfl (by decide))

private theorem near434 : Good 2 108690972025 4267066513028528 459 NB :=
  (chkN_sound [] sk_nil 2 108690972025 4267066513028528 459 NB (by decide +kernel) rfl (by decide))

private theorem near435 : Good 2 110117986975 4322966947697024 465 NB :=
  (chkN_sound [] sk_nil 2 110117986975 4322966947697024 465 NB (by decide +kernel) rfl (by decide))

private theorem near436 : Good 2 115826046775 4546568686371008 489 NB :=
  (chkN_sound [] sk_nil 2 115826046775 4546568686371008 489 NB (by decide +kernel) rfl (by decide))

private theorem near437 : Good 2 124388136475 4881971294381984 525 NB :=
  (chkN_sound [] sk_nil 2 124388136475 4881971294381984 525 NB (by decide +kernel) rfl (by decide))

private theorem near438 : Good 2 128669181325 5049672598387472 543 NB :=
  (chkN_sound [] sk_nil 2 128669181325 5049672598387472 543 NB (by decide +kernel) rfl (by decide))

private theorem near439 : Good 3 237835825 9316739111416 75 NB :=
  (good_split (chkN_sound [(2, 57318433825, 2254650864962672, 243)] (sk_cons near423 sk_nil) 3 237835825 9316739111416 75 247 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 65880523525, 2590053472973648, 279), (2, 67307538475, 2645953907642144, 285), (2, 73015598275, 2869555646316128, 309), (2, 74442613225, 2925456080984624, 315), (2, 78723658075, 3093157384990112, 333), (2, 80150673025, 3149057819658608, 339), (2, 85858732825, 3372659558332592, 363), (2, 87285747775, 3428559993001088, 369), (2, 88712762725, 3484460427669584, 375), (2, 92993807575, 3652161731675072, 393)] (sk_cons near424 (sk_cons near425 (sk_cons near426 (sk_cons near427 (sk_cons near428 (sk_cons near429 (sk_cons near430 (sk_cons near431 (sk_cons near432 (sk_cons near433 sk_nil)))))))))) 3 237835825 9316739111416 247 393 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 108690972025, 4267066513028528, 459), (2, 110117986975, 4322966947697024, 465), (2, 115826046775, 4546568686371008, 489), (2, 124388136475, 4881971294381984, 525), (2, 128669181325, 5049672598387472, 543)] (sk_cons near434 (sk_cons near435 (sk_cons near436 (sk_cons near437 (sk_cons near438 sk_nil))))) 3 237835825 9316739111416 393 547 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 237835825 9316739111416 547 NB (by decide +kernel) rfl (by decide)))))

private theorem near440 : Good 2 40135609975 1579313181264896 129 NB :=
  (chkN_sound [] sk_nil 2 40135609975 1579313181264896 129 NB (by decide +kernel) rfl (by decide))

private theorem near441 : Good 2 49616462725 1949464708123856 159 NB :=
  (chkN_sound [] sk_nil 2 49616462725 1949464708123856 159 NB (by decide +kernel) rfl (by decide))

private theorem near442 : Good 2 51512633275 2023495013495648 165 NB :=
  (chkN_sound [] sk_nil 2 51512633275 2023495013495648 165 NB (by decide +kernel) rfl (by decide))

private theorem near443 : Good 2 70474338775 2763798067213568 225 NB :=
  (chkN_sound [] sk_nil 2 70474338775 2763798067213568 225 NB (by decide +kernel) rfl (by decide))

private theorem near444 : Good 2 76162850425 2985888983328944 243 NB :=
  (chkN_sound [] sk_nil 2 76162850425 2985888983328944 243 NB (by decide +kernel) rfl (by decide))

private theorem near445 : Good 2 78059020975 3059919288700736 249 NB :=
  (chkN_sound [] sk_nil 2 78059020975 3059919288700736 249 NB (by decide +kernel) rfl (by decide))

private theorem near446 : Good 2 85643703175 3356040510187904 273 NB :=
  (chkN_sound [] sk_nil 2 85643703175 3356040510187904 273 NB (by decide +kernel) rfl (by decide))

private theorem near447 : Good 2 87539873725 3430070815559696 279 NB :=
  (chkN_sound [] sk_nil 2 87539873725 3430070815559696 279 NB (by decide +kernel) rfl (by decide))

private theorem near448 : Good 2 89436044275 3504101120931488 285 NB :=
  (chkN_sound [] sk_nil 2 89436044275 3504101120931488 285 NB (by decide +kernel) rfl (by decide))

private theorem near449 : Good 2 97020726475 3800222342418656 309 NB :=
  (chkN_sound [] sk_nil 2 97020726475 3800222342418656 309 NB (by decide +kernel) rfl (by decide))

private theorem near450 : Good 3 316028425 12338384228632 99 NB :=
  (good_split (chkN_sound [(2, 40135609975, 1579313181264896, 129), (2, 49616462725, 1949464708123856, 159), (2, 51512633275, 2023495013495648, 165), (2, 70474338775, 2763798067213568, 225), (2, 76162850425, 2985888983328944, 243), (2, 78059020975, 3059919288700736, 249), (2, 85643703175, 3356040510187904, 273), (2, 87539873725, 3430070815559696, 279), (2, 89436044275, 3504101120931488, 285), (2, 97020726475, 3800222342418656, 309)] (sk_cons near440 (sk_cons near441 (sk_cons near442 (sk_cons near443 (sk_cons near444 (sk_cons near445 (sk_cons near446 (sk_cons near447 (sk_cons near448 (sk_cons near449 sk_nil)))))))))) 3 316028425 12338384228632 99 309 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 316028425 12338384228632 309 NB (by decide +kernel) rfl (by decide)))

private theorem near451 : Good 2 42618225025 1676005825015808 129 NB :=
  (chkN_sound [] sk_nil 2 42618225025 1676005825015808 129 NB (by decide +kernel) rfl (by decide))

private theorem near452 : Good 2 52685522275 2068819690253888 159 NB :=
  (chkN_sound [] sk_nil 2 52685522275 2068819690253888 159 NB (by decide +kernel) rfl (by decide))

private theorem near453 : Good 2 64766278975 2540196328539584 195 NB :=
  (chkN_sound [] sk_nil 2 64766278975 2540196328539584 195 NB (by decide +kernel) rfl (by decide))

private theorem near454 : Good 2 70806657325 2775884647682432 213 NB :=
  (chkN_sound [] sk_nil 2 70806657325 2775884647682432 213 NB (by decide +kernel) rfl (by decide))

private theorem near455 : Good 2 74833576225 2933010193777664 225 NB :=
  (chkN_sound [] sk_nil 2 74833576225 2933010193777664 225 NB (by decide +kernel) rfl (by decide))

private theorem near456 : Good 2 80873954575 3168698512920512 243 NB :=
  (chkN_sound [] sk_nil 2 80873954575 3168698512920512 243 NB (by decide +kernel) rfl (by decide))

private theorem near457 : Good 2 90941251825 3561512378158592 273 NB :=
  (chkN_sound [] sk_nil 2 90941251825 3561512378158592 273 NB (by decide +kernel) rfl (by decide))

private theorem near458 : Good 2 92954711275 3640075151206208 279 NB :=
  (chkN_sound [] sk_nil 2 92954711275 3640075151206208 279 NB (by decide +kernel) rfl (by decide))

private theorem near459 : Good 2 94968170725 3718637924253824 285 NB :=
  (chkN_sound [] sk_nil 2 94968170725 3718637924253824 285 NB (by decide +kernel) rfl (by decide))

private theorem near460 : Good 2 103022008525 4032889016444288 309 NB :=
  (chkN_sound [] sk_nil 2 103022008525 4032889016444288 309 NB (by decide +kernel) rfl (by decide))

private theorem near461 : Good 3 335576575 13093795507936 105 NB :=
  (good_split (chkN_sound [(2, 42618225025, 1676005825015808, 129), (2, 52685522275, 2068819690253888, 159), (2, 64766278975, 2540196328539584, 195), (2, 70806657325, 2775884647682432, 213), (2, 74833576225, 2933010193777664, 225), (2, 80873954575, 3168698512920512, 243), (2, 90941251825, 3561512378158592, 273), (2, 92954711275, 3640075151206208, 279), (2, 94968170725, 3718637924253824, 285), (2, 103022008525, 4032889016444288, 309)] (sk_cons near451 (sk_cons near452 (sk_cons near453 (sk_cons near454 (sk_cons near455 (sk_cons near456 (sk_cons near457 (sk_cons near458 (sk_cons near459 (sk_cons near460 sk_nil)))))))))) 3 335576575 13093795507936 105 309 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 335576575 13093795507936 309 NB (by decide +kernel) rfl (by decide)))

private theorem near462 : Good 3 413769175 16115440625152 129 NB :=
  (good_split (chkN_sound [] sk_nil 3 413769175 16115440625152 129 199 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 413769175 16115440625152 199 NB (by decide +kernel) rfl (by decide)))

private theorem near463 : Good 3 511509925 19892497021672 159 NB :=
  (chkN_sound [] sk_nil 3 511509925 19892497021672 159 NB (by decide +kernel) rfl (by decide))

private theorem near464 : Good 4 3258025 125901879884 21 NB :=
  (chkN_sound [(3, 218287675, 8561327832112, 69), (3, 237835825, 9316739111416, 75), (3, 316028425, 12338384228632, 99), (3, 335576575, 13093795507936, 105), (3, 413769175, 16115440625152, 129), (3, 511509925, 19892497021672, 159)] (sk_cons near422 (sk_cons near439 (sk_cons near450 (sk_cons near461 (sk_cons near462 (sk_cons near463 sk_nil)))))) 4 3258025 125901879884 21 NB (by decide +kernel) rfl (by decide))

private theorem near465 : Good 2 6291436675 247665571885424 285 NB :=
  (good_split (chkN_sound [] sk_nil 2 6291436675 247665571885424 285 2005 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6291436675 247665571885424 2005 NB (by decide +kernel) rfl (by decide)))

private theorem near466 : Good 2 6824986075 268595056833488 309 NB :=
  (good_split (chkN_sound [] sk_nil 2 6824986075 268595056833488 309 2029 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6824986075 268595056833488 2029 NB (by decide +kernel) rfl (by decide)))

private theorem near467 : Good 2 6958373425 273827428070504 315 NB :=
  (good_split (chkN_sound [] sk_nil 2 6958373425 273827428070504 315 2035 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6958373425 273827428070504 2035 NB (by decide +kernel) rfl (by decide)))

private theorem near468 : Good 2 7358535475 289524541781552 333 NB :=
  (good_split (chkN_sound [] sk_nil 2 7358535475 289524541781552 333 1981 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7358535475 289524541781552 1981 NB (by decide +kernel) rfl (by decide)))

private theorem near469 : Good 2 7491922825 294756913018568 339 NB :=
  (good_split (chkN_sound [] sk_nil 2 7491922825 294756913018568 339 1927 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 7491922825 294756913018568 1927 NB (by decide +kernel) rfl (by decide)))

private theorem near470 : Good 2 8025472225 315686397966632 363 NB :=
  (good_split (chkN_sound [] sk_nil 2 8025472225 315686397966632 363 1723 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8025472225 315686397966632 1723 NB (by decide +kernel) rfl (by decide)))

private theorem near471 : Good 2 8292246925 326151140440664 375 NB :=
  (good_split (chkN_sound [] sk_nil 2 8292246925 326151140440664 375 1687 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8292246925 326151140440664 1687 NB (by decide +kernel) rfl (by decide)))

private theorem near472 : Good 2 8692408975 341848254151712 393 NB :=
  (good_split (chkN_sound [] sk_nil 2 8692408975 341848254151712 393 1635 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8692408975 341848254151712 1635 NB (by decide +kernel) rfl (by decide)))

private theorem near473 : Good 2 8825796325 347080625388728 399 NB :=
  (good_split (chkN_sound [] sk_nil 2 8825796325 347080625388728 399 1603 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 8825796325 347080625388728 1603 NB (by decide +kernel) rfl (by decide)))

private theorem near474 : Good 2 9359345725 368010110336792 423 NB :=
  (good_split (chkN_sound [] sk_nil 2 9359345725 368010110336792 423 1569 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9359345725 368010110336792 1569 NB (by decide +kernel) rfl (by decide)))

private theorem near475 : Good 2 9626120425 378474852810824 435 NB :=
  (good_split (chkN_sound [] sk_nil 2 9626120425 378474852810824 435 1543 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 9626120425 378474852810824 1543 NB (by decide +kernel) rfl (by decide)))

private theorem near476 : Good 2 10159669825 399404337758888 459 NB :=
  (chkN_sound [] sk_nil 2 10159669825 399404337758888 459 NB (by decide +kernel) rfl (by decide))

private theorem near477 : Good 2 10293057175 404636708995904 465 NB :=
  (chkN_sound [] sk_nil 2 10293057175 404636708995904 465 NB (by decide +kernel) rfl (by decide))

private theorem near478 : Good 2 10693219225 420333822706952 483 NB :=
  (chkN_sound [] sk_nil 2 10693219225 420333822706952 483 NB (by decide +kernel) rfl (by decide))

private theorem near479 : Good 2 10826606575 425566193943968 489 NB :=
  (chkN_sound [] sk_nil 2 10826606575 425566193943968 489 NB (by decide +kernel) rfl (by decide))

private theorem near480 : Good 2 10959993925 430798565180984 495 NB :=
  (chkN_sound [] sk_nil 2 10959993925 430798565180984 495 NB (by decide +kernel) rfl (by decide))

private theorem near481 : Good 2 11626930675 456960421366064 525 NB :=
  (chkN_sound [] sk_nil 2 11626930675 456960421366064 525 NB (by decide +kernel) rfl (by decide))

private theorem near482 : Good 2 12027092725 472657535077112 543 NB :=
  (chkN_sound [] sk_nil 2 12027092725 472657535077112 543 NB (by decide +kernel) rfl (by decide))

private theorem near483 : Good 2 12160480075 477889906314128 549 NB :=
  (chkN_sound [] sk_nil 2 12160480075 477889906314128 549 NB (by decide +kernel) rfl (by decide))

private theorem near484 : Good 2 12694029475 498819391262192 573 NB :=
  (chkN_sound [] sk_nil 2 12694029475 498819391262192 573 NB (by decide +kernel) rfl (by decide))

private theorem near485 : Good 2 12827416825 504051762499208 579 NB :=
  (chkN_sound [] sk_nil 2 12827416825 504051762499208 579 NB (by decide +kernel) rfl (by decide))

private theorem near486 : Good 2 13627740925 535445989921304 615 NB :=
  (chkN_sound [] sk_nil 2 13627740925 535445989921304 615 NB (by decide +kernel) rfl (by decide))

private theorem near487 : Good 2 14027902975 551143103632352 633 NB :=
  (chkN_sound [] sk_nil 2 14027902975 551143103632352 633 NB (by decide +kernel) rfl (by decide))

private theorem near488 : Good 2 16162100575 634861043424608 729 NB :=
  (chkN_sound [] sk_nil 2 16162100575 634861043424608 729 NB (by decide +kernel) rfl (by decide))

private theorem near489 : Good 2 16295487925 640093414661624 735 NB :=
  (chkN_sound [] sk_nil 2 16295487925 640093414661624 735 NB (by decide +kernel) rfl (by decide))

private theorem near490 : Good 2 16829037325 661022899609688 759 NB :=
  (chkN_sound [] sk_nil 2 16829037325 661022899609688 759 NB (by decide +kernel) rfl (by decide))

private theorem near491 : Good 3 22231225 872061872836 43 NB :=
  (good_split (chkN_sound [(2, 6291436675, 247665571885424, 285), (2, 6824986075, 268595056833488, 309), (2, 6958373425, 273827428070504, 315), (2, 7358535475, 289524541781552, 333), (2, 7491922825, 294756913018568, 339), (2, 8025472225, 315686397966632, 363), (2, 8292246925, 326151140440664, 375), (2, 8692408975, 341848254151712, 393), (2, 8825796325, 347080625388728, 399), (2, 9359345725, 368010110336792, 423)] (sk_cons near465 (sk_cons near466 (sk_cons near467 (sk_cons near468 (sk_cons near469 (sk_cons near470 (sk_cons near471 (sk_cons near472 (sk_cons near473 (sk_cons near474 sk_nil)))))))))) 3 22231225 872061872836 43 423 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 9626120425, 378474852810824, 435), (2, 10159669825, 399404337758888, 459), (2, 10293057175, 404636708995904, 465), (2, 10693219225, 420333822706952, 483), (2, 10826606575, 425566193943968, 489), (2, 10959993925, 430798565180984, 495), (2, 11626930675, 456960421366064, 525), (2, 12027092725, 472657535077112, 543), (2, 12160480075, 477889906314128, 549), (2, 12694029475, 498819391262192, 573)] (sk_cons near475 (sk_cons near476 (sk_cons near477 (sk_cons near478 (sk_cons near479 (sk_cons near480 (sk_cons near481 (sk_cons near482 (sk_cons near483 (sk_cons near484 sk_nil)))))))))) 3 22231225 872061872836 423 573 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 12827416825, 504051762499208, 579), (2, 13627740925, 535445989921304, 615), (2, 14027902975, 551143103632352, 633)] (sk_cons near485 (sk_cons near486 (sk_cons near487 sk_nil))) 3 22231225 872061872836 573 649 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 3 22231225 872061872836 649 689 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 16162100575, 634861043424608, 729), (2, 16295487925, 640093414661624, 735), (2, 16829037325, 661022899609688, 759)] (sk_cons near488 (sk_cons near489 (sk_cons near490 sk_nil))) 3 22231225 872061872836 689 779 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 22231225 872061872836 779 NB (by decide +kernel) rfl (by decide)))))))

private theorem near492 : Good 2 22069708075 868674851331056 199 NB :=
  (chkN_sound [] sk_nil 2 22069708075 868674851331056 199 NB (by decide +kernel) rfl (by decide))

private theorem near493 : Good 2 126814525 4988416609792 225 NB :=
  (chkN_sound [] sk_nil 2 126814525 4988416609792 225 NB (by decide +kernel) rfl (by decide))

private theorem near494 : Good 2 29303254075 1152613743183056 229 NB :=
  (chkN_sound [] sk_nil 2 29303254075 1152613743183056 229 NB (by decide +kernel) rfl (by decide))

private theorem near495 : Good 2 30872797075 1214211780427184 235 NB :=
  (chkN_sound [] sk_nil 2 30872797075 1214211780427184 235 NB (by decide +kernel) rfl (by decide))

private theorem near496 : Good 2 32483284675 1277413237295888 241 NB :=
  (chkN_sound [] sk_nil 2 32483284675 1277413237295888 241 NB (by decide +kernel) rfl (by decide))

private theorem near497 : Good 2 137050675 5389271515936 243 NB :=
  (chkN_sound [] sk_nil 2 137050675 5389271515936 243 NB (by decide +kernel) rfl (by decide))

private theorem near498 : Good 2 140462725 5522889817984 249 NB :=
  (chkN_sound [] sk_nil 2 140462725 5522889817984 249 NB (by decide +kernel) rfl (by decide))

private theorem near499 : Good 2 37560415075 1476638125649456 259 NB :=
  (chkN_sound [] sk_nil 2 37560415075 1476638125649456 259 NB (by decide +kernel) rfl (by decide))

private theorem near500 : Good 2 39334681075 1546253261016464 265 NB :=
  (chkN_sound [] sk_nil 2 39334681075 1546253261016464 265 NB (by decide +kernel) rfl (by decide))

private theorem near501 : Good 2 41149891675 1617471816008048 271 NB :=
  (chkN_sound [] sk_nil 2 41149891675 1617471816008048 271 NB (by decide +kernel) rfl (by decide))

private theorem near502 : Good 2 44903146675 1764719184864944 283 NB :=
  (chkN_sound [] sk_nil 2 44903146675 1764719184864944 283 NB (by decide +kernel) rfl (by decide))

private theorem near503 : Good 2 48820180075 1918380232220144 295 NB :=
  (chkN_sound [] sk_nil 2 48820180075 1918380232220144 295 NB (by decide +kernel) rfl (by decide))

private theorem near504 : Good 2 50840113675 1997615885334608 301 NB :=
  (chkN_sound [] sk_nil 2 50840113675 1997615885334608 301 NB (by decide +kernel) rfl (by decide))

private theorem near505 : Good 2 174583225 6859072838464 309 NB :=
  (chkN_sound [] sk_nil 2 174583225 6859072838464 309 NB (by decide +kernel) rfl (by decide))

private theorem near506 : Good 2 55002814675 2160897450437264 313 NB :=
  (chkN_sound [] sk_nil 2 55002814675 2160897450437264 313 NB (by decide +kernel) rfl (by decide))

private theorem near507 : Good 2 177995275 6992691140512 315 NB :=
  (chkN_sound [] sk_nil 2 177995275 6992691140512 315 NB (by decide +kernel) rfl (by decide))

private theorem near508 : Good 2 57145582075 2244943362425456 319 NB :=
  (chkN_sound [] sk_nil 2 57145582075 2244943362425456 319 NB (by decide +kernel) rfl (by decide))

private theorem near509 : Good 2 59329294075 2330592694038224 325 NB :=
  (chkN_sound [] sk_nil 2 59329294075 2330592694038224 325 NB (by decide +kernel) rfl (by decide))

private theorem near510 : Good 2 188231425 7393546046656 333 NB :=
  (chkN_sound [] sk_nil 2 188231425 7393546046656 333 NB (by decide +kernel) rfl (by decide))

private theorem near511 : Good 2 70862023075 2782890646470704 355 NB :=
  (chkN_sound [] sk_nil 2 70862023075 2782890646470704 355 NB (by decide +kernel) rfl (by decide))

private theorem near512 : Good 2 73291402675 2878160495830928 361 NB :=
  (chkN_sound [] sk_nil 2 73291402675 2878160495830928 361 NB (by decide +kernel) rfl (by decide))

private theorem near513 : Good 2 205291675 8061637556896 363 NB :=
  (chkN_sound [] sk_nil 2 205291675 8061637556896 363 NB (by decide +kernel) rfl (by decide))

private theorem near514 : Good 2 212115775 8328874160992 375 NB :=
  (chkN_sound [] sk_nil 2 212115775 8328874160992 375 NB (by decide +kernel) rfl (by decide))

private theorem near515 : Good 2 80825209075 3173590561659056 379 NB :=
  (chkN_sound [] sk_nil 2 80825209075 3173590561659056 379 NB (by decide +kernel) rfl (by decide))

private theorem near516 : Good 2 83418367075 3275274089517584 385 NB :=
  (chkN_sound [] sk_nil 2 83418367075 3275274089517584 385 NB (by decide +kernel) rfl (by decide))

private theorem near517 : Good 2 86052469675 3378561037000688 391 NB :=
  (chkN_sound [] sk_nil 2 86052469675 3378561037000688 391 NB (by decide +kernel) rfl (by decide))

private theorem near518 : Good 2 222351925 8729729067136 393 NB :=
  (chkN_sound [] sk_nil 2 222351925 8729729067136 393 NB (by decide +kernel) rfl (by decide))

private theorem near519 : Good 2 225763975 8863347369184 399 NB :=
  (chkN_sound [] sk_nil 2 225763975 8863347369184 399 NB (by decide +kernel) rfl (by decide))

private theorem near520 : Good 2 91443508675 3589945190840624 403 NB :=
  (chkN_sound [] sk_nil 2 91443508675 3589945190840624 403 NB (by decide +kernel) rfl (by decide))

private theorem near521 : Good 2 246236275 9665057181472 435 NB :=
  (chkN_sound [] sk_nil 2 246236275 9665057181472 435 NB (by decide +kernel) rfl (by decide))

private theorem near522 : Good 2 108599296075 4262579723350256 439 NB :=
  (chkN_sound [] sk_nil 2 108599296075 4262579723350256 439 NB (by decide +kernel) rfl (by decide))

private theorem near523 : Good 2 111601900075 4380297447454544 445 NB :=
  (chkN_sound [] sk_nil 2 111601900075 4380297447454544 445 NB (by decide +kernel) rfl (by decide))

private theorem near524 : Good 2 114645448675 4499618591183408 451 NB :=
  (chkN_sound [] sk_nil 2 114645448675 4499618591183408 451 NB (by decide +kernel) rfl (by decide))

private theorem near525 : Good 2 259884475 10199530389664 459 NB :=
  (chkN_sound [] sk_nil 2 259884475 10199530389664 459 NB (by decide +kernel) rfl (by decide))

private theorem near526 : Good 2 120855379675 4743071137514864 463 NB :=
  (chkN_sound [] sk_nil 2 120855379675 4743071137514864 463 NB (by decide +kernel) rfl (by decide))

private theorem near527 : Good 2 263296525 10333148691712 465 NB :=
  (chkN_sound [] sk_nil 2 263296525 10333148691712 465 NB (by decide +kernel) rfl (by decide))

private theorem near528 : Good 2 124021762075 4867202540117456 469 NB :=
  (chkN_sound [] sk_nil 2 124021762075 4867202540117456 469 NB (by decide +kernel) rfl (by decide))

private theorem near529 : Good 2 273532675 10734003597856 483 NB :=
  (chkN_sound [] sk_nil 2 273532675 10734003597856 483 NB (by decide +kernel) rfl (by decide))

private theorem near530 : Good 2 276944725 10867621899904 489 NB :=
  (chkN_sound [] sk_nil 2 276944725 10867621899904 489 NB (by decide +kernel) rfl (by decide))

private theorem near531 : Good 3 568675 22269717008 45 NB :=
  (good_split (chkN_sound [(2, 22069708075, 868674851331056, 199), (2, 126814525, 4988416609792, 225), (2, 29303254075, 1152613743183056, 229), (2, 30872797075, 1214211780427184, 235), (2, 32483284675, 1277413237295888, 241), (2, 137050675, 5389271515936, 243), (2, 140462725, 5522889817984, 249), (2, 37560415075, 1476638125649456, 259), (2, 39334681075, 1546253261016464, 265), (2, 41149891675, 1617471816008048, 271)] (sk_cons near492 (sk_cons near493 (sk_cons near494 (sk_cons near495 (sk_cons near496 (sk_cons near497 (sk_cons near498 (sk_cons near499 (sk_cons near500 (sk_cons near501 sk_nil)))))))))) 3 568675 22269717008 45 271 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 44903146675, 1764719184864944, 283), (2, 48820180075, 1918380232220144, 295), (2, 50840113675, 1997615885334608, 301), (2, 174583225, 6859072838464, 309), (2, 55002814675, 2160897450437264, 313), (2, 177995275, 6992691140512, 315), (2, 57145582075, 2244943362425456, 319), (2, 59329294075, 2330592694038224, 325), (2, 188231425, 7393546046656, 333)] (sk_cons near502 (sk_cons near503 (sk_cons near504 (sk_cons near505 (sk_cons near506 (sk_cons near507 (sk_cons near508 (sk_cons near509 (sk_cons near510 sk_nil))))))))) 3 568675 22269717008 271 337 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 70862023075, 2782890646470704, 355), (2, 73291402675, 2878160495830928, 361), (2, 205291675, 8061637556896, 363), (2, 212115775, 8328874160992, 375), (2, 80825209075, 3173590561659056, 379), (2, 83418367075, 3275274089517584, 385), (2, 86052469675, 3378561037000688, 391), (2, 222351925, 8729729067136, 393), (2, 225763975, 8863347369184, 399), (2, 91443508675, 3589945190840624, 403)] (sk_cons near511 (sk_cons near512 (sk_cons near513 (sk_cons near514 (sk_cons near515 (sk_cons near516 (sk_cons near517 (sk_cons near518 (sk_cons near519 (sk_cons near520 sk_nil)))))))))) 3 568675 22269717008 337 403 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 246236275, 9665057181472, 435), (2, 108599296075, 4262579723350256, 439), (2, 111601900075, 4380297447454544, 445), (2, 114645448675, 4499618591183408, 451), (2, 259884475, 10199530389664, 459), (2, 120855379675, 4743071137514864, 463), (2, 263296525, 10333148691712, 465), (2, 124021762075, 4867202540117456, 469), (2, 273532675, 10734003597856, 483), (2, 276944725, 10867621899904, 489)] (sk_cons near521 (sk_cons near522 (sk_cons near523 (sk_cons near524 (sk_cons near525 (sk_cons near526 (sk_cons near527 (sk_cons near528 (sk_cons near529 (sk_cons near530 sk_nil)))))))))) 3 568675 22269717008 403 489 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 568675 22269717008 489 NB (by decide +kernel) rfl (by decide))))))

private theorem near532 : Good 2 4411317775 173634958991648 153 NB :=
  (good_split (chkN_sound [] sk_nil 2 4411317775 173634958991648 153 1873 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4411317775 173634958991648 1873 NB (by decide +kernel) rfl (by decide)))

private theorem near533 : Good 2 4586601925 180488970530792 159 NB :=
  (good_split (chkN_sound [] sk_nil 2 4586601925 180488970530792 159 1879 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4586601925 180488970530792 1879 3203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4586601925 180488970530792 3203 NB (by decide +kernel) rfl (by decide))))

private theorem near534 : Good 2 4761886075 187342982069936 165 NB :=
  (good_split (chkN_sound [] sk_nil 2 4761886075 187342982069936 165 1779 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4761886075 187342982069936 1779 2743 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4761886075 187342982069936 2743 NB (by decide +kernel) rfl (by decide))))

private theorem near535 : Good 2 5287738525 207905016687368 183 NB :=
  (good_split (chkN_sound [] sk_nil 2 5287738525 207905016687368 183 1435 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 5287738525 207905016687368 1435 NB (by decide +kernel) rfl (by decide)))

private theorem near536 : Good 2 5638306825 221613039765656 195 NB :=
  (chkN_sound [] sk_nil 2 5638306825 221613039765656 195 NB (by decide +kernel) rfl (by decide))

private theorem near537 : Good 2 6164159275 242175074383088 213 NB :=
  (chkN_sound [] sk_nil 2 6164159275 242175074383088 213 NB (by decide +kernel) rfl (by decide))

private theorem near538 : Good 2 6514727575 255883097461376 225 NB :=
  (chkN_sound [] sk_nil 2 6514727575 255883097461376 225 NB (by decide +kernel) rfl (by decide))

private theorem near539 : Good 2 7215864175 283299143617952 249 NB :=
  (chkN_sound [] sk_nil 2 7215864175 283299143617952 249 NB (by decide +kernel) rfl (by decide))

private theorem near540 : Good 2 8092284925 317569201313672 279 NB :=
  (chkN_sound [] sk_nil 2 8092284925 317569201313672 279 NB (by decide +kernel) rfl (by decide))

private theorem near541 : Good 2 8267569075 324423212852816 285 NB :=
  (chkN_sound [] sk_nil 2 8267569075 324423212852816 285 NB (by decide +kernel) rfl (by decide))

private theorem near542 : Good 2 10546263025 413525362861688 363 NB :=
  (chkN_sound [] sk_nil 2 10546263025 413525362861688 363 NB (by decide +kernel) rfl (by decide))

private theorem near543 : Good 2 10896831325 427233385939976 375 NB :=
  (chkN_sound [] sk_nil 2 10896831325 427233385939976 375 NB (by decide +kernel) rfl (by decide))

private theorem near544 : Good 2 11422683775 447795420557408 393 NB :=
  (chkN_sound [] sk_nil 2 11422683775 447795420557408 393 NB (by decide +kernel) rfl (by decide))

private theorem near545 : Good 2 11597967925 454649432096552 399 NB :=
  (chkN_sound [] sk_nil 2 11597967925 454649432096552 399 NB (by decide +kernel) rfl (by decide))

private theorem near546 : Good 2 12299104525 482065478253128 423 NB :=
  (chkN_sound [] sk_nil 2 12299104525 482065478253128 423 NB (by decide +kernel) rfl (by decide))

private theorem near547 : Good 3 29214025 1142335256524 49 NB :=
  (good_split (chkN_sound [(2, 4411317775, 173634958991648, 153), (2, 4586601925, 180488970530792, 159), (2, 4761886075, 187342982069936, 165), (2, 5287738525, 207905016687368, 183), (2, 5638306825, 221613039765656, 195), (2, 6164159275, 242175074383088, 213), (2, 6514727575, 255883097461376, 225), (2, 7215864175, 283299143617952, 249), (2, 8092284925, 317569201313672, 279), (2, 8267569075, 324423212852816, 285)] (sk_cons near532 (sk_cons near533 (sk_cons near534 (sk_cons near535 (sk_cons near536 (sk_cons near537 (sk_cons near538 (sk_cons near539 (sk_cons near540 (sk_cons near541 sk_nil)))))))))) 3 29214025 1142335256524 49 285 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 10546263025, 413525362861688, 363), (2, 10896831325, 427233385939976, 375), (2, 11422683775, 447795420557408, 393), (2, 11597967925, 454649432096552, 399), (2, 12299104525, 482065478253128, 423)] (sk_cons near542 (sk_cons near543 (sk_cons near544 (sk_cons near545 (sk_cons near546 sk_nil))))) 3 29214025 1142335256524 285 423 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 29214025 1142335256524 423 NB (by decide +kernel) rfl (by decide))))

private theorem near548 : Good 2 4717926175 185478399400448 129 NB :=
  (good_split (chkN_sound [] sk_nil 2 4717926175 185478399400448 129 1345 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4717926175 185478399400448 1345 NB (by decide +kernel) rfl (by decide)))

private theorem near549 : Good 2 5609502775 220255599288032 153 NB :=
  (chkN_sound [] sk_nil 2 5609502775 220255599288032 153 NB (by decide +kernel) rfl (by decide))

private theorem near550 : Good 2 5832396925 228949899259928 159 NB :=
  (chkN_sound [] sk_nil 2 5832396925 228949899259928 159 NB (by decide +kernel) rfl (by decide))

private theorem near551 : Good 2 7169761825 281115699091304 195 NB :=
  (chkN_sound [] sk_nil 2 7169761825 281115699091304 195 NB (by decide +kernel) rfl (by decide))

private theorem near552 : Good 2 8284232575 324587198950784 225 NB :=
  (chkN_sound [] sk_nil 2 8284232575 324587198950784 225 NB (by decide +kernel) rfl (by decide))

private theorem near553 : Good 2 8952915025 350670098866472 243 NB :=
  (chkN_sound [] sk_nil 2 8952915025 350670098866472 243 NB (by decide +kernel) rfl (by decide))

private theorem near554 : Good 2 9175809175 359364398838368 249 NB :=
  (chkN_sound [] sk_nil 2 9175809175 359364398838368 249 NB (by decide +kernel) rfl (by decide))

private theorem near555 : Good 3 37149025 1449049995316 55 NB :=
  (good_split (chkN_sound [(2, 4717926175, 185478399400448, 129), (2, 5609502775, 220255599288032, 153), (2, 5832396925, 228949899259928, 159), (2, 7169761825, 281115699091304, 195), (2, 8284232575, 324587198950784, 225), (2, 8952915025, 350670098866472, 243), (2, 9175809175, 359364398838368, 249)] (sk_cons near548 (sk_cons near549 (sk_cons near550 (sk_cons near551 (sk_cons near552 (sk_cons near553 (sk_cons near554 sk_nil))))))) 3 37149025 1449049995316 55 277 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 37149025 1449049995316 277 NB (by decide +kernel) rfl (by decide)))

private theorem near556 : Good 2 4465513825 175636196742776 99 NB :=
  (good_split (chkN_sound [] sk_nil 2 4465513825 175636196742776 99 1533 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4465513825 175636196742776 1533 NB (by decide +kernel) rfl (by decide)))

private theorem near557 : Good 2 4741731175 186389433278048 105 NB :=
  (good_split (chkN_sound [] sk_nil 2 4741731175 186389433278048 105 1329 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4741731175 186389433278048 1329 NB (by decide +kernel) rfl (by decide)))

private theorem near558 : Good 2 7227687325 283168562095496 159 NB :=
  (chkN_sound [] sk_nil 2 7227687325 283168562095496 159 NB (by decide +kernel) rfl (by decide))

private theorem near559 : Good 2 7503904675 293921798630768 165 NB :=
  (chkN_sound [] sk_nil 2 7503904675 293921798630768 165 NB (by decide +kernel) rfl (by decide))

private theorem near560 : Good 2 8884991425 347687981307128 195 NB :=
  (chkN_sound [] sk_nil 2 8884991425 347687981307128 195 NB (by decide +kernel) rfl (by decide))

private theorem near561 : Good 2 9713643475 379947690912944 213 NB :=
  (chkN_sound [] sk_nil 2 9713643475 379947690912944 213 NB (by decide +kernel) rfl (by decide))

private theorem near562 : Good 2 10266078175 401454163983488 225 NB :=
  (chkN_sound [] sk_nil 2 10266078175 401454163983488 225 NB (by decide +kernel) rfl (by decide))

private theorem near563 : Good 2 11094730225 433713873589304 243 NB :=
  (chkN_sound [] sk_nil 2 11094730225 433713873589304 243 NB (by decide +kernel) rfl (by decide))

private theorem near564 : Good 2 11370947575 444467110124576 249 NB :=
  (chkN_sound [] sk_nil 2 11370947575 444467110124576 249 NB (by decide +kernel) rfl (by decide))

private theorem near565 : Good 3 46036225 1792206089212 61 NB :=
  (chkN_sound [(2, 4465513825, 175636196742776, 99), (2, 4741731175, 186389433278048, 105), (2, 7227687325, 283168562095496, 159), (2, 7503904675, 293921798630768, 165), (2, 8884991425, 347687981307128, 195), (2, 9713643475, 379947690912944, 213), (2, 10266078175, 401454163983488, 225), (2, 11094730225, 433713873589304, 243), (2, 11370947575, 444467110124576, 249)] (sk_cons near556 (sk_cons near557 (sk_cons near558 (sk_cons near559 (sk_cons near560 (sk_cons near561 (sk_cons near562 (sk_cons near563 (sk_cons near564 sk_nil))))))))) 3 46036225 1792206089212 61 NB (by decide +kernel) rfl (by decide))

private theorem near566 : Good 2 6104170675 239988593076848 85 NB :=
  (good_split (chkN_sound [] sk_nil 2 6104170675 239988593076848 85 1383 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 6104170675 239988593076848 1383 NB (by decide +kernel) rfl (by decide)))

private theorem near567 : Good 2 7018600075 275713268197136 91 NB :=
  (chkN_sound [] sk_nil 2 7018600075 275713268197136 91 NB (by decide +kernel) rfl (by decide))

private theorem near568 : Good 2 85949275 3372849866848 99 NB :=
  (chkN_sound [] sk_nil 2 85949275 3372849866848 99 NB (by decide +kernel) rfl (by decide))

private theorem near569 : Good 2 91265725 3579350879104 105 NB :=
  (chkN_sound [] sk_nil 2 91265725 3579350879104 105 NB (by decide +kernel) rfl (by decide))

private theorem near570 : Good 2 11314291675 443392090149008 115 NB :=
  (chkN_sound [] sk_nil 2 11314291675 443392090149008 115 NB (by decide +kernel) rfl (by decide))

private theorem near571 : Good 2 112531525 4405354928128 129 NB :=
  (chkN_sound [] sk_nil 2 112531525 4405354928128 129 NB (by decide +kernel) rfl (by decide))

private theorem near572 : Good 2 16630741675 650719106454032 139 NB :=
  (chkN_sound [] sk_nil 2 16630741675 650719106454032 139 NB (by decide +kernel) rfl (by decide))

private theorem near573 : Good 2 19671751075 769250687488976 151 NB :=
  (chkN_sound [] sk_nil 2 19671751075 769250687488976 151 NB (by decide +kernel) rfl (by decide))

private theorem near574 : Good 2 133797325 5231358977152 153 NB :=
  (chkN_sound [] sk_nil 2 133797325 5231358977152 153 NB (by decide +kernel) rfl (by decide))

private theorem near575 : Good 2 34387684675 1342497497511632 199 NB :=
  (chkN_sound [] sk_nil 2 34387684675 1342497497511632 199 NB (by decide +kernel) rfl (by decide))

private theorem near576 : Good 2 186961825 7296369099712 213 NB :=
  (chkN_sound [] sk_nil 2 186961825 7296369099712 213 NB (by decide +kernel) rfl (by decide))

private theorem near577 : Good 3 886075 34416835376 69 NB :=
  (good_split (chkN_sound [(2, 6104170675, 239988593076848, 85), (2, 7018600075, 275713268197136, 91), (2, 85949275, 3372849866848, 99), (2, 91265725, 3579350879104, 105), (2, 11314291675, 443392090149008, 115), (2, 112531525, 4405354928128, 129), (2, 16630741675, 650719106454032, 139), (2, 19671751075, 769250687488976, 151), (2, 133797325, 5231358977152, 153)] (sk_cons near566 (sk_cons near567 (sk_cons near568 (sk_cons near569 (sk_cons near570 (sk_cons near571 (sk_cons near572 (sk_cons near573 (sk_cons near574 sk_nil))))))))) 3 886075 34416835376 69 153 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [(2, 34387684675, 1342497497511632, 199), (2, 186961825, 7296369099712, 213)] (sk_cons near575 (sk_cons near576 sk_nil)) 3 886075 34416835376 153 221 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 886075 34416835376 221 NB (by decide +kernel) rfl (by decide))))

private theorem near578 : Good 2 4866707425 191500333331384 75 NB :=
  (good_split (chkN_sound [] sk_nil 2 4866707425 191500333331384 75 1795 (by decide +kernel) rfl (by decide))
    (good_split (chkN_sound [] sk_nil 2 4866707425 191500333331384 1795 2987 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 2 4866707425 191500333331384 2987 NB (by decide +kernel) rfl (by decide))))

private theorem near579 : Good 2 10066750975 393352036032032 153 NB :=
  (chkN_sound [] sk_nil 2 10066750975 393352036032032 153 NB (by decide +kernel) rfl (by decide))

private theorem near580 : Good 2 10466754325 408879090085928 159 NB :=
  (chkN_sound [] sk_nil 2 10466754325 408879090085928 159 NB (by decide +kernel) rfl (by decide))

private theorem near581 : Good 2 10866757675 424406144139824 165 NB :=
  (chkN_sound [] sk_nil 2 10866757675 424406144139824 165 NB (by decide +kernel) rfl (by decide))

private theorem near582 : Good 2 12066767725 470987306301512 183 NB :=
  (chkN_sound [] sk_nil 2 12066767725 470987306301512 183 NB (by decide +kernel) rfl (by decide))

private theorem near583 : Good 3 66667225 2587842342316 73 NB :=
  (good_split (chkN_sound [(2, 4866707425, 191500333331384, 75), (2, 10066750975, 393352036032032, 153), (2, 10466754325, 408879090085928, 159), (2, 10866757675, 424406144139824, 165), (2, 12066767725, 470987306301512, 183)] (sk_cons near578 (sk_cons near579 (sk_cons near580 (sk_cons near581 (sk_cons near582 sk_nil))))) 3 66667225 2587842342316 73 203 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 66667225 2587842342316 203 NB (by decide +kernel) rfl (by decide)))

private theorem near584 : Good 2 6650812825 261164057171864 85 NB :=
  (chkN_sound [] sk_nil 2 6650812825 261164057171864 85 NB (by decide +kernel) rfl (by decide))

private theorem near585 : Good 2 9848300425 385884595015304 103 NB :=
  (chkN_sound [] sk_nil 2 9848300425 385884595015304 103 NB (by decide +kernel) rfl (by decide))

private theorem near586 : Good 2 99438775 3895175956672 105 NB :=
  (chkN_sound [] sk_nil 2 99438775 3895175956672 105 NB (by decide +kernel) rfl (by decide))

private theorem near587 : Good 2 11053150825 432851428185176 109 NB :=
  (chkN_sound [] sk_nil 2 11053150825 432851428185176 109 NB (by decide +kernel) rfl (by decide))

private theorem near588 : Good 2 12327511825 482514921632744 115 NB :=
  (chkN_sound [] sk_nil 2 12327511825 482514921632744 115 NB (by decide +kernel) rfl (by decide))

private theorem near589 : Good 2 122608975 4794062715904 129 NB :=
  (chkN_sound [] sk_nil 2 122608975 4794062715904 129 NB (by decide +kernel) rfl (by decide))

private theorem near590 : Good 2 16567658425 647685363641624 133 NB :=
  (chkN_sound [] sk_nil 2 16567658425 647685363641624 133 NB (by decide +kernel) rfl (by decide))

private theorem near591 : Good 2 21433400425 837125748149768 151 NB :=
  (chkN_sound [] sk_nil 2 21433400425 837125748149768 151 NB (by decide +kernel) rfl (by decide))

private theorem near592 : Good 2 145779175 5692949475136 153 NB :=
  (chkN_sound [] sk_nil 2 145779175 5692949475136 153 NB (by decide +kernel) rfl (by decide))

private theorem near593 : Good 2 151571725 5917671164944 159 NB :=
  (chkN_sound [] sk_nil 2 151571725 5917671164944 159 NB (by decide +kernel) rfl (by decide))

private theorem near594 : Good 3 965425 37453614968 75 NB :=
  (good_split (chkN_sound [(2, 6650812825, 261164057171864, 85), (2, 9848300425, 385884595015304, 103), (2, 99438775, 3895175956672, 105), (2, 11053150825, 432851428185176, 109), (2, 12327511825, 482514921632744, 115), (2, 122608975, 4794062715904, 129), (2, 16567658425, 647685363641624, 133), (2, 21433400425, 837125748149768, 151), (2, 145779175, 5692949475136, 153), (2, 151571725, 5917671164944, 159)] (sk_cons near584 (sk_cons near585 (sk_cons near586 (sk_cons near587 (sk_cons near588 (sk_cons near589 (sk_cons near590 (sk_cons near591 (sk_cons near592 (sk_cons near593 sk_nil)))))))))) 3 965425 37453614968 75 159 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 965425 37453614968 159 NB (by decide +kernel) rfl (by decide)))

private theorem near595 : Good 3 91107025 3529244015836 85 NB :=
  (chkN_sound [] sk_nil 3 91107025 3529244015836 85 NB (by decide +kernel) rfl (by decide))

private theorem near596 : Good 3 104755225 4054606885252 91 NB :=
  (chkN_sound [] sk_nil 3 104755225 4054606885252 91 NB (by decide +kernel) rfl (by decide))

private theorem near597 : Good 2 201403525 7836915867088 159 NB :=
  (chkN_sound [] sk_nil 2 201403525 7836915867088 159 NB (by decide +kernel) rfl (by decide))

private theorem near598 : Good 2 209100475 8134520267104 165 NB :=
  (chkN_sound [] sk_nil 2 209100475 8134520267104 165 NB (by decide +kernel) rfl (by decide))

private theorem near599 : Good 3 1282825 49600733336 99 NB :=
  (chkN_sound [(2, 201403525, 7836915867088, 159), (2, 209100475, 8134520267104, 165)] (sk_cons near597 (sk_cons near598 sk_nil)) 3 1282825 49600733336 99 NB (by decide +kernel) rfl (by decide))

private theorem near600 : Good 3 1362175 52637512928 105 NB :=
  (chkN_sound [] sk_nil 3 1362175 52637512928 105 NB (by decide +kernel) rfl (by decide))

private theorem near601 : Good 4 13225 506129932 25 NB :=
  (good_split (chkN_sound [(3, 22231225, 872061872836, 43), (3, 568675, 22269717008, 45), (3, 29214025, 1142335256524, 49), (3, 37149025, 1449049995316, 55), (3, 46036225, 1792206089212, 61), (3, 886075, 34416835376, 69), (3, 66667225, 2587842342316, 73), (3, 965425, 37453614968, 75), (3, 91107025, 3529244015836, 85), (3, 104755225, 4054606885252, 91)] (sk_cons near491 (sk_cons near531 (sk_cons near547 (sk_cons near555 (sk_cons near565 (sk_cons near577 (sk_cons near583 (sk_cons near594 (sk_cons near595 (sk_cons near596 sk_nil)))))))))) 4 13225 506129932 25 91 (by decide +kernel) rfl (by decide))
    (chkN_sound [(3, 1282825, 49600733336, 99), (3, 1362175, 52637512928, 105)] (sk_cons near599 (sk_cons near600 sk_nil)) 4 13225 506129932 91 NB (by decide +kernel) rfl (by decide)))

private theorem near602 : Good 4 6996025 267764699884 25 NB :=
  (chkN_sound [] sk_nil 4 6996025 267764699884 25 NB (by decide +kernel) rfl (by decide))

private theorem nearLo2 : Good 5 25 915244 11 25 :=
  chkN_sound [(4, 7225, 280979908, 19), (4, 3258025, 125901879884, 21), (4, 13225, 506129932, 25), (4, 6996025, 267764699884, 25)] (sk_cons near406 (sk_cons near464 (sk_cons near601 (sk_cons near602 sk_nil))))
    5 25 915244 11 25 (by decide +kernel) rfl (by decide)

private theorem near604 : Good 3 24135625 943589460968 75 NB :=
  (chkN_sound [] sk_nil 3 24135625 943589460968 75 NB (by decide +kernel) rfl (by decide))

private theorem near605 : Good 2 507921664375 19916776293755264 225 NB :=
  (chkN_sound [] sk_nil 2 507921664375 19916776293755264 225 NB (by decide +kernel) rfl (by decide))

private theorem near606 : Good 3 2277675625 88914179882836 85 NB :=
  (good_split (chkN_sound [(2, 507921664375, 19916776293755264, 225)] (sk_cons near605 sk_nil) 3 2277675625 88914179882836 85 257 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2277675625 88914179882836 257 NB (by decide +kernel) rfl (by decide)))

private theorem near607 : Good 2 631150230625 24720284210528984 243 NB :=
  (chkN_sound [] sk_nil 2 631150230625 24720284210528984 243 NB (by decide +kernel) rfl (by decide))

private theorem near608 : Good 2 646863514375 25333183819054496 249 NB :=
  (chkN_sound [] sk_nil 2 646863514375 25333183819054496 249 NB (by decide +kernel) rfl (by decide))

private theorem near609 : Good 3 2618880625 102149934754252 91 NB :=
  (good_split (chkN_sound [(2, 631150230625, 24720284210528984, 243), (2, 646863514375, 25333183819054496, 249)] (sk_cons near607 (sk_cons near608 sk_nil)) 3 2618880625 102149934754252 91 261 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 2618880625 102149934754252 261 NB (by decide +kernel) rfl (by decide)))

private theorem near610 : Good 2 5227511875 204937429955104 165 NB :=
  (chkN_sound [] sk_nil 2 5227511875 204937429955104 165 NB (by decide +kernel) rfl (by decide))

private theorem near611 : Good 2 894417660625 35060545562502152 169 NB :=
  (chkN_sound [] sk_nil 2 894417660625 35060545562502152 169 NB (by decide +kernel) rfl (by decide))

private theorem near612 : Good 2 959841735625 37617264963039608 175 NB :=
  (chkN_sound [] sk_nil 2 959841735625 37617264963039608 175 NB (by decide +kernel) rfl (by decide))

private theorem near613 : Good 2 1027574895625 40263956893801256 181 NB :=
  (chkN_sound [] sk_nil 2 1027574895625 40263956893801256 181 NB (by decide +kernel) rfl (by decide))

private theorem near614 : Good 3 32070625 1249618475336 99 NB :=
  (good_split (chkN_sound [(2, 5227511875, 204937429955104, 165), (2, 894417660625, 35060545562502152, 169), (2, 959841735625, 37617264963039608, 175), (2, 1027574895625, 40263956893801256, 181)] (sk_cons near610 (sk_cons near611 (sk_cons near612 (sk_cons near613 sk_nil)))) 3 32070625 1249618475336 99 187 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 3 32070625 1249618475336 187 NB (by decide +kernel) rfl (by decide)))

private theorem near615 : Good 2 752113354375 29428158060312704 225 NB :=
  (chkN_sound [] sk_nil 2 752113354375 29428158060312704 225 NB (by decide +kernel) rfl (by decide))

private theorem near616 : Good 2 812822055625 31792920761587832 243 NB :=
  (chkN_sound [] sk_nil 2 812822055625 31792920761587832 243 NB (by decide +kernel) rfl (by decide))

private theorem near617 : Good 3 3372705625 131375705626396 103 NB :=
  (chkN_sound [(2, 752113354375, 29428158060312704, 225), (2, 812822055625, 31792920761587832, 243)] (sk_cons near615 (sk_cons near616 sk_nil)) 3 3372705625 131375705626396 103 NB (by decide +kernel) rfl (by decide))

private theorem near618 : Good 3 34054375 1326125728928 105 NB :=
  (chkN_sound [] sk_nil 3 34054375 1326125728928 105 NB (by decide +kernel) rfl (by decide))

private theorem near619 : Good 3 3785325625 147365721627124 109 NB :=
  (chkN_sound [] sk_nil 3 3785325625 147365721627124 109 NB (by decide +kernel) rfl (by decide))

private theorem near620 : Good 3 4221750625 164273824670956 115 NB :=
  (chkN_sound [] sk_nil 3 4221750625 164273824670956 115 NB (by decide +kernel) rfl (by decide))

private theorem near621 : Good 3 41989375 1632154743296 129 NB :=
  (chkN_sound [] sk_nil 3 41989375 1632154743296 129 NB (by decide +kernel) rfl (by decide))

private theorem near622 : Good 3 5673855625 220506656061076 133 NB :=
  (chkN_sound [] sk_nil 3 5673855625 220506656061076 133 NB (by decide +kernel) rfl (by decide))

private theorem near623 : Good 4 330625 12751208932 25 NB :=
  (good_split (chkN_sound [(3, 24135625, 943589460968, 75), (3, 2277675625, 88914179882836, 85), (3, 2618880625, 102149934754252, 91), (3, 32070625, 1249618475336, 99), (3, 3372705625, 131375705626396, 103), (3, 34054375, 1326125728928, 105), (3, 3785325625, 147365721627124, 109), (3, 4221750625, 164273824670956, 115), (3, 41989375, 1632154743296, 129), (3, 5673855625, 220506656061076, 133)] (sk_cons near604 (sk_cons near606 (sk_cons near609 (sk_cons near614 (sk_cons near617 (sk_cons near618 (sk_cons near619 (sk_cons near620 (sk_cons near621 (sk_cons near622 sk_nil)))))))))) 4 330625 12751208932 25 133 (by decide +kernel) rfl (by decide))
    (chkN_sound [] sk_nil 4 330625 12751208932 133 NB (by decide +kernel) rfl (by decide)))

private theorem nearLo4 : Good 5 625 23058244 11 25 :=
  chkN_sound [(4, 330625, 12751208932, 25)] (sk_cons near623 sk_nil)
    5 625 23058244 11 25 (by decide +kernel) rfl (by decide)

private theorem nearLo6 : Good 5 15625 576633244 11 25 :=
  chkN_sound [] sk_nil
    5 15625 576633244 11 25 (by decide +kernel) rfl (by decide)

private theorem nearLo8 : Good 5 390625 14416008244 11 25 :=
  chkN_sound [] sk_nil
    5 390625 14416008244 11 25 (by decide +kernel) rfl (by decide)

private theorem nearLo10 : Good 5 9765625 360400383244 11 25 :=
  chkN_sound [] sk_nil
    5 9765625 360400383244 11 25 (by decide +kernel) rfl (by decide)

private theorem nearLo12 : Good 5 244140625 9010009758244 11 25 :=
  chkN_sound [] sk_nil
    5 244140625 9010009758244 11 25 (by decide +kernel) rfl (by decide)

private theorem nearLo14 : Good 5 6103515625 225250244133244 11 25 :=
  chkN_sound [] sk_nil
    5 6103515625 225250244133244 11 25 (by decide +kernel) rfl (by decide)
private lemma checked {a : ℕ} (ha : 1 ≤ a)
    (h : 3^9*5^a*(11*13*17*19*21) < 10^21) :
    Good 5 (5^a) (sigmaPE 3 9 * sigmaPE 5 a) 11 25 := by
  have ha' : a ≤ 15 := by
    by_contra! hn
    have h0 : 3^9*5^16*(11*13*17*19*21) ≤ 3^9*5^a*(11*13*17*19*21) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 5) hn))
    omega
  interval_cases a
  · exact good_of_okB (by decide +kernel)
  · exact nearLo2
  · exact good_of_okB (by decide +kernel)
  · exact nearLo4
  · exact good_of_okB (by decide +kernel)
  · exact nearLo6
  · exact good_of_okB (by decide +kernel)
  · exact nearLo8
  · exact good_of_okB (by decide +kernel)
  · exact nearLo10
  · exact good_of_okB (by decide +kernel)
  · exact nearLo12
  · exact good_of_okB (by decide +kernel)
  · exact nearLo14
  · exact good_of_okB (by decide +kernel)

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) : m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) : ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

set_option maxHeartbeats 1500000 in
private lemma exclude { e a p b r c x i y j z k t : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp11 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 9) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k < 10^21) (hp25 : p < 25)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hgap : (∑ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = 2 * (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) + t)
    (hD : t ∈ Ds) : False := by
  have h5 : Nat.Prime 5 := by decide
  have h3 : Nat.Prime 3 := by decide
  have s0 := sum_divisors_prime_pow_eq_sigmaPE h3 e
  have s1 := congrArg (· * sigmaPE 5 a) s0
  rw [← sig_mul_pow h5 (not_dvd_pow h5 h3 (by omega))] at s1
  have s2 := congrArg (· * sigmaPE p b) s1
  rw [← sig_mul_pow hp (no_prod hp (not_dvd_pow hp h3 (by omega)) (not_dvd_pow hp h5 (by omega)))] at s2
  have s3 := congrArg (· * sigmaPE r c) s2
  rw [← sig_mul_pow hr (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))] at s3
  have s4 := congrArg (· * sigmaPE x i) s3
  rw [← sig_mul_pow hx (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))] at s4
  have s5 := congrArg (· * sigmaPE y j) s4
  rw [← sig_mul_pow hy (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))] at s5
  have s6 := congrArg (· * sigmaPE z k) s5
  rw [← sig_mul_pow hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))] at s6
  have hx17 : 17 ≤ x := by
    by_contra! h
    have hh : x = 15 ∨ x = 16 := by omega
    rcases hh with rfl|rfl
    · exact (by decide : ¬ Nat.Prime 15) hx
    · exact (by decide : ¬ Nat.Prime 16) hx
  have p0 := hp.pos; have r0 := hr.pos; have x0 := hx.pos; have y0 := hy.pos; have z0 := hz.pos
  have lb0 : 11 ≤ p ^ b := le_trans (hp11) (pow_ge_self hp.pos hb)
  have lb1 : 13 ≤ r ^ c := le_trans (by omega) (pow_ge_self hr.pos hc)
  have lb2 : 17 ≤ x ^ i := le_trans (hx17) (pow_ge_self hx.pos hi)
  have lb3 : 19 ≤ y ^ j := le_trans (by omega) (pow_ge_self hy.pos hj)
  have lb4 : 21 ≤ z ^ k := le_trans (by omega) (pow_ge_self hz.pos hk)
  have hlow : 3^e*5^a*(11*13*17*19*21) < 10^21 := by
    have hh := Nat.mul_le_mul_left (3^e*5^a) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul lb0 lb1) lb2) lb3) lb4)
    exact lt_of_le_of_lt hh (by simpa only [mul_assoc] using hn)
  have hg := checked ha (by rw [he] at hlow; exact hlow)
  have heq : 19683 * 5^a = 3^e * 5^a := by rw [he]; rfl
  rw [← he] at hg
  have m0 : 3 ^ e * 5 ^ a ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * (p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ p ^ b) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < r ^ c)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))))
  have hd0 := def_sig (by positivity) (hdef _ m0)
  rw [s1] at hd0
  have m1 : 3 ^ e * 5 ^ a * p ^ b ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * (r ^ c * x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ r ^ c) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < x ^ i)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)))
  have hd1 := def_sig (by positivity) (hdef _ m1)
  rw [s2] at hd1
  have m2 : 3 ^ e * 5 ^ a * p ^ b * r ^ c ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * (x ^ i * y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ x ^ i) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < y ^ j)) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl))
  have hd2 := def_sig (by positivity) (hdef _ m2)
  rw [s3] at hd2
  have m3 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * (y ^ j * z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    exact le_trans (by omega : 2 ≤ y ^ j) (le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < z ^ k)) le_rfl)
  have hd3 := def_sig (by positivity) (hdef _ m3)
  rw [s4] at hd3
  have m4 : 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors := by
    rw [show 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k = 3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * (z ^ k) by ring]
    refine mem_prop_mul (by positivity) ?_
    omega
  have hd4 := def_sig (by positivity) (hdef _ m4)
  rw [s5] at hd4
  rw [s6] at hgap
  refine hg (by positivity) (by rw [heq]; exact hd0) t hD [(p,b),(r,c),(x,i),(y,j),(z,k)] rfl ?_
    ⟨hp11,hp,hb,fun _ => ?_,hpr,hr,hc,fun _ => ?_,hrx,hx,hi,fun _ => ?_,hxy,hy,hj,
      fun _ => ?_,hyz,hz,hk,fun h => absurd rfl h,?_,?_⟩
  · intro w hw
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw
    exact hp25
  · rw [← heq] at hd1
    simpa only [mul_assoc] using hd1
  · rw [← heq] at hd2
    simpa only [mul_assoc] using hd2
  · rw [← heq] at hd3
    simpa only [mul_assoc] using hd3
  · rw [← heq] at hd4
    simpa only [mul_assoc] using hd4
  · rw [← heq] at hgap
    simpa only [mul_assoc] using hgap
  · rw [← heq] at hn
    simpa only [NB, mul_assoc] using hn

set_option maxHeartbeats 2500000 in
private lemma close { e a p b r c x i y j z k : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hp1 : 11 ≤ p) (hpr : p + 2 ≤ r) (hrx : r + 2 ≤ x) (hxy : x + 2 ≤ y) (hyz : y + 2 ≤ z)
    (he : e = 9) (h25 : p < 25) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hn : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k) < 10^21)
    (hdef : ∀ d ∈ (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).properDivisors, d.Deficient)
    (hw : (3 ^ e * 5 ^ a * p ^ b * r ^ c * x ^ i * y ^ j * z ^ k).Weird) : False := by
  have x17 : 17 ≤ x := prime_gap hx (a := 15) (by omega) (by decide)
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  let A := 3 ^ e * 5 ^ a * p ^ b
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  change D * z ^ k < 10^21 at hn
  obtain ⟨cA,mA,dA⟩ := initial hp hp1 h25 (by omega : 7 ≤ e) ha hb
  change 120000 ≤ A at mA
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have mB : 1560000 ≤ B := le_trans (Nat.mul_le_mul mA (by omega : 13 ≤ r)) lb
  have mC : 26500000 ≤ C := le_trans (by decide : 26500000 ≤ 1560000 * 17) ((Nat.mul_le_mul mB (by omega : 17 ≤ x)).trans lc)
  have mD : 503500000 ≤ D := le_trans (Nat.mul_le_mul mC (by omega : 19 ≤ y)) ld
  have dB : 405 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 405 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 405 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 405 ∣ N := dvd_mul_of_dvd_left dD _
  have nr : ¬ r ∣ A := (no_prod hr (no_prod hr (not_dvd_pow hr h3 (by omega)) (not_dvd_pow hr h5 (by omega))) (not_dvd_pow hr hp (by omega)))
  have nx : ¬ x ∣ B := (no_prod hx (no_prod hx (no_prod hx (not_dvd_pow hx h3 (by omega)) (not_dvd_pow hx h5 (by omega))) (not_dvd_pow hx hp (by omega))) (not_dvd_pow hx hr (by omega)))
  have ny : ¬ y ∣ C := (no_prod hy (no_prod hy (no_prod hy (no_prod hy (not_dvd_pow hy h3 (by omega)) (not_dvd_pow hy h5 (by omega))) (not_dvd_pow hy hp (by omega))) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega)))
  have nz : ¬ z ∣ D := (no_prod hz (no_prod hz (no_prod hz (no_prod hz (no_prod hz (not_dvd_pow hz h3 (by omega)) (not_dvd_pow hz h5 (by omega))) (not_dvd_pow hz hp (by omega))) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega)))
  have hn' : D * z < 10 ^ 21 := lt_of_le_of_lt ln hn
  have hnr : r < 10000 := by
    by_contra! hl
    have h1 : 120000 * 10000 ≤ B := (Nat.mul_le_mul mA hl).trans lb
    have h2 := (Nat.mul_le_mul h1 (by omega : 10000 ≤ x)).trans lc
    have h3' := (Nat.mul_le_mul h2 (by omega : 10000 ≤ y)).trans ld
    have := Nat.mul_le_mul h3' (by omega : 10000 ≤ z)
    omega
  have hnx : x < 100000 := by
    by_contra! hl
    have h1 := (Nat.mul_le_mul mB hl).trans lc
    have h2 := (Nat.mul_le_mul h1 (by omega : 100000 ≤ y)).trans ld
    have := Nat.mul_le_mul h2 (by omega : 100000 ≤ z)
    omega
  have hny : y < 6400000 := by
    by_contra! hl
    have h1 := (Nat.mul_le_mul mC hl).trans ld
    have := Nat.mul_le_mul h1 (by omega : 6400000 ≤ z)
    omega
  have cB : Cov B := advance cA (by omega) dA hr (by omega) nr (by omega)
  have cC : Cov C := advance cB (by omega) dB hx (by omega) nx (by omega)
  have cD : Cov D := advance cC (by omega) dC hy (by omega) ny (by omega)
  have hD : D.Deficient := by
    have hd : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
    exact hdef D (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,hd⟩)
  have hN : 80000 < N := lt_of_lt_of_le (by omega : 80000 < D) (Nat.le_mul_of_pos_right D (pow_pos hz.pos k))
  by_cases ha1 : a = 1
  · have h6 : 6 ∣ ∑ d ∈ D.divisors, d := by
      have h := sig_all (e := e) (a := a) (b := b) (c := c) (i := i) (j := j) (k := 0)
        hp hr hx hy hz (by omega) hpr hrx hxy hyz
      simp only [pow_zero, mul_one, sigmaPE] at h
      unfold D C B A
      rw [h]
      have hd : 6 ∣ sigmaPE 5 a := by rw [ha1]; decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _) _) _
    have hlast := last_prime (by omega : 10000 ≤ D) dD hz nz (by omega) h6 hD hw.1
    have cN : Cov N := cov_qlift hz (by omega) nz dD (by omega) cD (by omega) hlast k
    have h6s : 6 ∣ ∑ d ∈ N.divisors, d := by
      unfold N
      rw [sig_mul_pow hz nz]
      exact dvd_mul_of_dvd_left h6 _
    have hs := propsum (by omega : 0 < N)
    have ha' := hw.1
    unfold Nat.Abundant at ha'
    have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
    let t := (∑ d ∈ N.divisors, d) - 2 * N
    have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
      by_cases hi' : 108 ≤ t
      · exact cN t hi' (by unfold t; omega)
      · have hd : 6 ∣ t := Nat.dvd_sub h6s (Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 405).trans dN))
        exact small_six dN (by omega) (by omega) hd
    obtain ⟨T,hT,heq⟩ := ht
    exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

  have hdA : A ∣ N := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right A (r ^ c)) (x ^ i)) (y ^ j)) (z ^ k)
  have hd3 : 3 ^ 5 ∣ A := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 5 ≤ e)) _) _
  have hd5 : 25 ∣ A := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega : 2 ≤ a)) _) _
  have hdp : p ∣ A := dvd_mul_of_dvd_right (dvd_pow_self p (by omega : b ≠ 0)) _
  have hp17 : 17 ≤ p := by
    have hp15 : 15 ≤ p := by
      by_contra! h15
      exact five_once hdef hN (hd3.trans hdA) hp (hdp.trans hdA) hp1 h15 (hd5.trans hdA)
    exact prime_gap hp hp15 (by decide)
  have largeD : 76768128675 ≤ D := by
    have h0 : 19683 ≤ 3^e := by rw [he]; decide
    have h1 : 25 ≤ 5^a := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega : 2 ≤ a)
    have h2 : 17 ≤ p^b := hp17.trans (pow_ge_self hp.pos hb)
    have h3' := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) (by omega : 19 ≤ r)).trans lb
    have h4' := (Nat.mul_le_mul h3' (by omega : 21 ≤ x)).trans lc
    exact (Nat.mul_le_mul h4' (by omega : 23 ≤ y)).trans ld
  have hbound : z < 16000000000 := by
    by_contra! hz'
    have := Nat.mul_le_mul largeD hz'
    omega
  have cN : Cov N := advance cD (by omega) dD hz (by omega) nz (by omega)
  have hsig : 22 ∣ ∑ d ∈ N.divisors, d := by
    unfold N D C B A
    rw [sig_all hp hr hx hy hz (by omega) hpr hrx hxy hyz]
    have hd : 22 ∣ sigmaPE 3 e := by rw [he]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _) _) _
  have hn11 : ¬ 11 ∣ N := by
    have h11 : Nat.Prime 11 := by decide
    have ha' : ¬ 11 ∣ A := no_prod h11 (no_prod h11 (not_dvd_pow h11 h3 (by decide))
      (not_dvd_pow h11 h5 (by decide))) (not_dvd_pow h11 hp (by omega))
    have hb' : ¬ 11 ∣ B := no_prod h11 ha' (not_dvd_pow h11 hr (by omega))
    have hc' : ¬ 11 ∣ C := no_prod h11 hb' (not_dvd_pow h11 hx (by omega))
    exact no_prod h11 (no_prod h11 hc' (not_dvd_pow h11 hy (by omega))) (not_dvd_pow h11 hz (by omega))
  have hs := propsum (by omega : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  have hab : 2 * N < ∑ d ∈ N.divisors, d := by omega
  let t := (∑ d ∈ N.divisors, d) - 2 * N
  have ht : ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hi' : 108 ≤ t
    · exact cN t hi' (by unfold t; omega)
    have hd : 2025 * p ∣ N := by
      have hd' : 2025 ∣ 3 ^ e * 5 ^ a := Nat.mul_dvd_mul (pow_dvd_pow 3 (by omega : 4 ≤ e))
        (pow_dvd_pow 5 (by omega : 2 ≤ a))
      exact (Nat.mul_dvd_mul hd' (dvd_pow_self p (by omega : b ≠ 0))).trans hdA
    have ht2 : t ≠ 2 := by
      intro h
      have hg : (∑ d ∈ N.divisors, d) = 2 * N + 2 := by unfold t at h; omega
      exact exclude hp hr hx hy hz hp1 hpr hrx hxy hyz he ha hb hc hi hj hk hn h25 hdef hg (by decide)
    exact small_even hp hp17 h25 hd (by omega) (by omega) (by unfold t; omega) ht2 (by unfold t; omega)
  obtain ⟨T,hT,heq⟩ := ht
  exact hw.2 (pseudoperfect_of_complement (by omega) hab hT heq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H1.lean
-- Use the sorted support argument of OddWeirdCover.sorted_support for the first two primes.
private lemma support {n : ℕ} (hn : n ≠ 0) (ho : Odd n) (hcard : n.primeFactors.card = 7)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) :
    ∃ u q r s t, n.primeFactors.sort = [3,5,u,q,r,s,t] := by
  have info (p : ℕ) (hp : p ∈ n.primeFactors.sort) :
      p.Prime ∧ Odd p := by
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hd := Nat.dvd_of_mem_primeFactors hm
    exact ⟨Nat.prime_of_mem_primeFactors hm, ho.of_dvd_nat hd⟩
  have hlen : n.primeFactors.sort.length = 7 := by simpa using hcard
  have hmem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors.sort := by
    simpa using (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩ : p ∈ n.primeFactors)
  have m3 := hmem (by decide) h3
  have m5 := hmem (by decide) h5
  have ord : n.primeFactors.sort.Pairwise (· < ·) := n.primeFactors.sortedLT_sort.pairwise
  generalize n.primeFactors.sort = L at info hlen m3 m5 ord ⊢
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨q, _ | ⟨r, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  obtain ⟨ha,ord⟩ := List.pairwise_cons.mp ord
  obtain ⟨hb,_⟩ := List.pairwise_cons.mp ord
  have hab := ha b (by simp)
  have a3 : a = 3 := by
    obtain ⟨hp, k,hk⟩ := info a (by simp)
    have := hp.two_le
    rcases List.mem_cons.mp m3 with h | h
    · exact h.symm
    · have := ha 3 h
      omega
  subst a
  have b5 : b = 5 := by
    obtain ⟨hp, k,hk⟩ := info b (by simp)
    rcases List.mem_cons.mp ((List.mem_cons.mp m5).resolve_left (by decide)) with h | h
    · exact h.symm
    · have := hb 5 h
      omega
  exact ⟨c,q,r,s,t, by rw [b5]⟩

end FiveValuations

open FiveValuations

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R3.H1 := by
  intro hclose n hn ho ha hdef h3 hc h5 h7 he
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  obtain ⟨u,q,r,s,t,hsort⟩ := support hn0 ho hc h3 h5
  have hi (p : ℕ) (hp : p ∈ [3,5,u,q,r,s,t]) : p.Prime ∧ Odd p ∧ 0 < n.factorization p := by
    rw [← hsort] at hp
    have hm : p ∈ n.primeFactors := by simpa using hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hd' := Nat.dvd_of_mem_primeFactors hm
    exact ⟨hp', ho.of_dvd_nat hd', hp'.factorization_pos_of_dvd hn0 hd'⟩
  have horder := n.primeFactors.sortedLT_sort.pairwise
  rw [hsort] at horder
  have tail : [5,u,q,r,s,t].Pairwise (· < ·) := (List.pairwise_cons.mp horder).2
  obtain ⟨hlu,htu⟩ := List.pairwise_cons.mp tail
  obtain ⟨hl0,ht0⟩ := List.pairwise_cons.mp htu
  have h5u := hlu u (by simp)
  obtain ⟨pu,ou,eu⟩ := hi u (by simp)
  have ⟨_,hu⟩ := ou
  obtain ⟨hl1,ht1⟩ := List.pairwise_cons.mp ht0
  obtain ⟨hl2,ht2⟩ := List.pairwise_cons.mp ht1
  obtain ⟨hl3,_⟩ := List.pairwise_cons.mp ht2
  have huq := hl0 q (by simp)
  have hqr := hl1 r (by simp)
  have hrs := hl2 s (by simp)
  have hst := hl3 t (by simp)
  obtain ⟨pq,oq,eq⟩ := hi q (by simp)
  obtain ⟨pr,orr,er⟩ := hi r (by simp)
  obtain ⟨ps,os,es⟩ := hi s (by simp)
  obtain ⟨pt,ot,et⟩ := hi t (by simp)
  have ⟨_,hq⟩ := oq
  have ⟨_,hr⟩ := orr
  have ⟨_,hs⟩ := os
  have ⟨_,ht⟩ := ot
  have hprod : 3 ^ n.factorization 3 * 5 ^ n.factorization 5 * u ^ n.factorization u *
      q ^ n.factorization q * r ^ n.factorization r * s ^ n.factorization s * t ^ n.factorization t = n := by
    have h := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have h' : (n.primeFactors.sort.map (fun p => p ^ n.factorization p)).prod = n := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      exact h
    rw [hsort] at h'
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at h'
    simpa only [mul_one, mul_assoc] using h'
  have hne : u ≠ 7 := by
    intro hu7
    have hm : 7 ∈ n.primeFactors.sort := by rw [hsort,hu7]; simp
    exact h7 (Nat.dvd_of_mem_primeFactors (by simpa using hm : 7 ∈ n.primeFactors))
  have h11 : 11 ≤ u := prime_gap pu (a := 8) (by omega) (by decide)
  by_contra hw
  by_cases h25 : 25 ≤ u
  · let xs := [(3,n.factorization 3),(5,n.factorization 5)]
    let ys := [(u,n.factorization u),(q,n.factorization q),(r,n.factorization r),
        (s,n.factorization s),(t,n.factorization t)]
    have hN : ((xs ++ ys).map fun pe => pe.1 ^ pe.2).prod = n := by
      simpa [xs,ys,mul_assoc] using hprod
    apply hclose xs ys
    · refine ⟨List.Forall₂.cons ⟨Nat.prime_three, rfl, by change 9 ≤ n.factorization 3; omega, fun _ => he.symm⟩
        (List.Forall₂.cons ⟨(by decide : Nat.Prime 5), rfl, (hi 5 (by simp)).2.2, by simp⟩ List.Forall₂.nil), ?_, rfl⟩
      exact ⟨h25, by change 2 < u; omega, pu, ou, eu,
        by change u + 2 ≤ q; omega, by change 2 < q; omega, pq, oq, eq,
        by change q + 2 ≤ r; omega, by change 2 < r; omega, pr, orr, er,
        by change r + 2 ≤ s; omega, by change 2 < s; omega, ps, os, es,
        by change s + 2 ≤ t; omega, by change 2 < t; omega, pt, ot, et, trivial⟩
    · constructor
      · intro x hx
        simp only [xs, ys, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.prime_three
        · exact (by decide : Nat.Prime 5)
        · exact pu
        · exact pq
        · exact pr
        · exact ps
        · exact pt
      · simpa [xs,ys,List.pairwise_cons] using horder
    · rw [hN]; exact hn
    · rw [hN]; exact ⟨ha,hw⟩
    · rw [hN]; exact hdef
  exact close pu pq pr ps pt h11 (by omega) (by omega) (by omega) (by omega)
    he (by omega) (hi 5 (by simp)).2.2 eu eq er es et (by rw [hprod]; exact hn)
    (by rw [hprod]; exact hdef) (by rw [hprod]; exact ⟨ha,hw⟩)
