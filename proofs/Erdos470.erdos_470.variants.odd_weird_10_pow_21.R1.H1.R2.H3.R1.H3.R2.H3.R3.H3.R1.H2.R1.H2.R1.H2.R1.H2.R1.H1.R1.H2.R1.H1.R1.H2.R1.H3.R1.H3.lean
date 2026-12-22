import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H3.
Single bounded closes clause [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (37, 1, false), (43, 1, false)] 45 2 (10^21).
Base M0 = 3 * 5^2 * 13 * 23 * 37 * 43 = 35678175 has 95 proper divisors covering [36, 33983997] (ratio > 0.95) and all small targets < 36 except {2, 7, 10, 11, 12, 35}.
Lifts one-sided coverage [36, U] (preserving 95 * M <= 100 * U) across (5, 13, 23, 37, 43) via a unified lift_slot theorem, then across p1^a1 (< 291) and p2^a2 via covers1_mul_prime_pow
(with large-p2 fallback e2 = 1 using m1.divisors + k * p2 for k <= 76 from M0.divisors), closing all Delta >= 36 using 100 * sigma(n) < 207 * n.
Using 4 = sigmaPE 3 1 | sigma(n) forces Delta % 4 = 2, eliminating (7, 11, 12, 35), and Delta in {2, 10} is closed via mod 3/13/23/37/43 constraints, primitive abundance (hPrim on m1 and m1*p2), and a 2405-node dynamic sentinel cert.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.lean (via repo)
-/

namespace Erdos470Boxes37H3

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

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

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

namespace Box37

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

-- One-sided coverage [36, U]
private def Covers1 (A : Finset ℕ) (U : ℕ) : Prop :=
  ∀ t, 36 ≤ t → t ≤ U → ∃ T ⊆ A, ∑ d ∈ T, d = t

private def gapRun36 : ℕ → ℕ → List ℕ → Bool
  | U, V, [] => decide (V ≤ U)
  | U, V, x :: xs => decide (x + 36 ≤ U + 1) && gapRun36 (U + x) V xs

private lemma covers1_gapRun36 : ∀ (l : List ℕ) (S0 : Finset ℕ) (U V : ℕ),
    Covers1 S0 U → l.Nodup → (∀ x ∈ l, x ∉ S0) → gapRun36 U V l = true →
    Covers1 (S0 ∪ l.toFinset) V
  | [], S0, U, V, h, _, _, hg => by
    simp only [gapRun36, decide_eq_true_eq] at hg
    intro t h1 h2
    obtain ⟨Q, hQ, hs⟩ := h t h1 (le_trans h2 hg)
    exact ⟨Q, hQ.trans Finset.subset_union_left, hs⟩
  | x :: xs, S0, U, V, h, hnd, hdis, hg => by
    simp only [gapRun36, Bool.and_eq_true, decide_eq_true_eq] at hg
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
    have hv := covers1_gapRun36 xs (insert x S0) (U + x) V hstep hnd' hdis' hg.2
    intro t h1 h2
    obtain ⟨Q, hQ, hs⟩ := hv t h1 h2
    refine ⟨Q, hQ.trans ?_, hs⟩
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hy ⊢
    tauto

private def gapRunScaled (c : ℕ) : ℕ → ℕ → List ℕ → Bool
  | u, v, [] => decide (v ≤ u)
  | u, v, x :: xs => decide (x + c ≤ u) && gapRunScaled c (u + x) v xs

private lemma gapRun36_of_scaled (c k : ℕ) (hck : 36 ≤ c * k) :
    ∀ (l : List ℕ) (u v : ℕ), gapRunScaled c u v l = true →
    gapRun36 (u * k) (v * k) (l.map (· * k)) = true
  | [], u, v, h => by
    simp only [gapRunScaled, decide_eq_true_eq] at h
    simp only [List.map_nil, gapRun36, decide_eq_true_eq]
    exact Nat.mul_le_mul_right k h
  | x :: xs, u, v, h => by
    simp only [gapRunScaled, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.map_cons, gapRun36, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · have h1 : x * k + c * k ≤ u * k := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right k h.1
      omega
    · have h2 := gapRun36_of_scaled c k hck xs (u + x) v h.2
      rw [Nat.add_mul] at h2
      exact h2

private lemma covers1_mono {A : Finset ℕ} {U V : ℕ} (h : Covers1 A U) (hVU : V ≤ U) :
    Covers1 A V := fun t h1 h2 => h t h1 (le_trans h2 hVU)

private lemma covers1_mul_prime_pow {M U p : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ M.properDivisors) (_hM_pos : 0 < M)
    (hp : p.Prime) (hp_ndvd : ¬ p ∣ M)
    (hstep : 36 * (p + 1) ≤ U + 1) (hcov : Covers1 A U) :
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
      · set q := (t - 36) / p
        set r := 36 + (t - 36) % p
        have hr_lo : 36 ≤ r := by dsimp only [r]; omega
        have hr_hi : r ≤ U := by
          have hmod : (t - 36) % p < p := Nat.mod_lt _ hp_pos
          dsimp only [r]; omega
        have hq_lo : 36 ≤ q := by
          have : 36 * p ≤ t - 36 := by omega
          exact (Nat.le_div_iff_mul_le hp_pos).mpr this
        have hq_hi : q ≤ U * p ^ k := by
          have h1 : t - 36 < (U * p ^ k) * p := by
            rw [pow_succ, ← mul_assoc] at ht2; omega
          have h2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] : t - 36 < p * (U * p ^ k))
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
        have hdm : ((t - 36) / p) * p + (t - 36) % p = t - 36 := by
          rw [mul_comm]; exact Nat.div_add_mod (t - 36) p
        dsimp only [r, q]; omega

-- Base M0 = 3 * 5^2 * 13 * 23 * 37 * 43 = 35678175
private def divsM0 : List ℕ := [1, 3, 5, 13, 15, 23, 25, 37, 39, 43, 65, 69, 75, 111, 115, 129, 185, 195, 215, 299, 325, 345, 481, 555, 559, 575, 645, 851, 897, 925, 975, 989, 1075, 1443, 1495, 1591, 1677, 1725, 2405, 2553, 2775, 2795, 2967, 3225, 4255, 4485, 4773, 4945, 7215, 7475, 7955, 8385, 11063, 12025, 12765, 12857, 13975, 14835, 20683, 21275, 22425, 23865, 24725, 33189, 36075, 36593, 38571, 39775, 41925, 55315, 62049, 63825, 64285, 74175, 103415, 109779, 119325, 165945, 182965, 192855, 276575, 310245, 321425, 475709, 517075, 548895, 829725, 914825, 964275, 1427127, 1551225, 2378545, 2744475, 7135635, 11892725]

private def checkBaseM0 : Bool :=
  let ds := divsM0
  let lo := ds.filter (fun d => decide (d ≤ 500))
  let hi := ds.filter (fun d => !decide (d ≤ 500))
  let ivs := subsetSumIvs lo.reverse
  let U := lo.sum - 36
  ascB ds &&
  ds.all (fun d => decide (35678175 % d = 0) && decide (d < 35678175)) &&
  decide (36 ≤ U) &&
  ivs.any (fun iv => decide (iv.1 ≤ 36) && decide (U ≤ iv.2)) &&
  gapRun36 U 33983997 hi &&
  (List.range 36).all (fun t =>
    decide (t = 2) || decide (t = 7) || decide (t = 10) || decide (t = 11) || decide (t = 12) || decide (t = 35) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma baseM0_ok : checkBaseM0 = true := by decide +kernel

private lemma baseM0_covers :
    ∃ A0 ⊆ (35678175 : ℕ).properDivisors,
      Covers1 A0 33983997 ∧
      (∀ t < 36, t ≠ 2 → t ≠ 7 → t ≠ 10 → t ≠ 11 → t ≠ 12 → t ≠ 35 → ∃ T ⊆ A0, ∑ d ∈ T, d = t) := by
  have hck := baseM0_ok
  dsimp only [checkBaseM0] at hck
  set L0 := divsM0
  set lo := L0.filter (fun d => decide (d ≤ 500))
  set hi := L0.filter (fun d => !decide (d ≤ 500))
  set ivs0 := subsetSumIvs lo.reverse
  set U0 := lo.sum - 36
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
  have hcov_full := covers1_gapRun36 hi lo.toFinset U0 33983997 hcov_lo hnd_hi hdisj_hi hgap
  refine ⟨A0, ?_, ?_, ?_⟩
  · intro d hd
    have hpair' := List.all_eq_true.mp hall_div d (List.mem_toFinset.mp hd)
    rw [Bool.and_eq_true] at hpair'
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'.1), of_decide_eq_true hpair'.2⟩
  · intro t ht1 ht2
    obtain ⟨T, hT, hs⟩ := hcov_full t ht1 ht2
    exact ⟨T, hT.trans (Finset.union_subset hlo_sub_A0 hhi_sub_A0), hs⟩
  · intro t ht h2 h7 h10 h11 h12 h35
    have hck_t := List.all_eq_true.mp hsmall_all t (List.mem_range.mpr ht)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hck_t
    rcases hck_t with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | hcov)
    · exact absurd rfl h2
    · exact absurd rfl h7
    · exact absurd rfl h10
    · exact absurd rfl h11
    · exact absurd rfl h12
    · exact absurd rfl h35
    · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hcov
      rw [Bool.and_eq_true] at hcond
      obtain ⟨T, hT, hs⟩ := hvalid_lo iv hiv t (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
      exact ⟨T, hT.trans hlo_sub_A0, hs⟩

-- Unified prime-slot lifting theorem for p in {5, 13, 23, 37, 43}
private lemma lift_slot {p e_min c Mp u_lo u_hi : ℕ} {Dp seqp : List ℕ}
    (hp : p.Prime) (hp_ndvd : ¬ p ∣ Mp) (hMp_pos : 0 < Mp) (hck : 36 ≤ c * p ^ e_min)
    (hseq_nd : seqp.Nodup) (hDp_div : ∀ d ∈ Dp, d ∣ Mp ∧ d < Mp)
    (hseq_mem : ∀ x ∈ seqp, (∃ d ∈ Dp, x = p * d) ∨ x = Mp)
    (hgap_sc : gapRunScaled c u_lo u_hi seqp = true)
    (hlo_rat : 100 * u_lo ≤ 95 * Mp) (hhi_rat : 95 * (Mp * p) ≤ 100 * u_hi)
    {s : ℕ} (hs_pos : 0 < s) (hs_ndvd : ¬ p ∣ s)
    (hbase : ∃ A ⊆ (Mp * s * p ^ e_min).properDivisors, ∃ U,
      95 * (Mp * s * p ^ e_min) ≤ 100 * U ∧ Covers1 A U) :
    ∀ e : ℕ, e_min ≤ e →
      ∃ A ⊆ (Mp * s * p ^ e).properDivisors, ∃ U,
        95 * (Mp * s * p ^ e) ≤ 100 * U ∧ Covers1 A U := by
  intro e he
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  induction j with
  | zero => simpa using hbase
  | succ j ih =>
    obtain ⟨A, hA_sub, U, hU_rat, hA_cov⟩ := ih (by omega)
    set ec := e_min + j
    set M := Mp * s * p ^ ec
    set k := s * p ^ ec
    have hk_pos : 0 < k := Nat.mul_pos hs_pos (pow_pos hp.pos ec)
    have hM_eq : M = Mp * k := by dsimp only [M, k]; ring
    have hck_full : 36 ≤ c * k := by
      have h1 : p ^ e_min ≤ p ^ ec := Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : p ^ e_min ≤ k := le_trans h1 (Nat.le_mul_of_pos_left _ hs_pos)
      exact le_trans hck (Nat.mul_le_mul_left c h2)
    have hU_lo : u_lo * k ≤ U := by
      have h1 : (100 * u_lo) * k ≤ (95 * Mp) * k := Nat.mul_le_mul_right k hlo_rat
      have h2 : (95 * Mp) * k ≤ 100 * U := by
        calc (95 * Mp) * k = 95 * (Mp * k) := by ring
          _ = 95 * M := by rw [← hM_eq]
          _ ≤ 100 * U := hU_rat
      have h3 : 100 * (u_lo * k) ≤ 100 * U := by
        calc 100 * (u_lo * k) = (100 * u_lo) * k := by ring
          _ ≤ 100 * U := le_trans h1 h2
      omega
    have hcov_lo : Covers1 A (u_lo * k) := covers1_mono hA_cov hU_lo
    set L := seqp.map (· * k)
    have hL_nd : L.Nodup := hseq_nd.map (fun a b h => Nat.eq_of_mul_eq_mul_right hk_pos h)
    have hL_disj : ∀ x ∈ L, x ∉ A := by
      intro x hx hxA
      have hM_div := Nat.mem_properDivisors.mp (hA_sub hxA)
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases hseq_mem y hy with ⟨d, _, rfl⟩ | rfl
      · have hppow : p ^ (ec + 1) ∣ p * d * k := by
          dsimp only [k]; rw [pow_succ']; exact ⟨d * s, by ring⟩
        have hdvdM : p ^ (ec + 1) ∣ (Mp * s) * p ^ ec := by
          have : Mp * s * p ^ ec = (Mp * s) * p ^ ec := by ring
          exact dvd_trans hppow hM_div.1
        have hp_div : p ∣ Mp * s := by
          rw [pow_succ'] at hdvdM
          exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos ec)).mp hdvdM
        rcases hp.dvd_mul.mp hp_div with hMp | hs
        · exact hp_ndvd hMp
        · exact hs_ndvd hs
      · rw [← hM_eq] at hM_div; exact lt_irrefl M hM_div.2
    have hgap := gapRun36_of_scaled c k hck_full seqp u_lo u_hi hgap_sc
    have hcov_new := covers1_gapRun36 L A (u_lo * k) (u_hi * k) hcov_lo hL_nd hL_disj hgap
    have hMp_succ : Mp * s * p ^ (e_min + (j + 1)) = p * M := by
      dsimp only [M, ec]; rw [show e_min + (j + 1) = (e_min + j) + 1 by omega, pow_succ]; ring
    refine ⟨A ∪ L.toFinset, ?_, u_hi * k, ?_, hcov_new⟩
    · intro x hx
      rw [hMp_succ, Nat.mem_properDivisors]
      rcases Finset.mem_union.mp hx with hxA | hxL
      · have hm := Nat.mem_properDivisors.mp (hA_sub hxA)
        exact ⟨dvd_mul_of_dvd_right hm.1 p, lt_of_lt_of_le hm.2 (Nat.le_mul_of_pos_left M hp.pos)⟩
      · rcases List.mem_map.mp (List.mem_toFinset.mp hxL) with ⟨y, hy, rfl⟩
        rcases hseq_mem y hy with ⟨d, hd, rfl⟩ | rfl
        · obtain ⟨hd_dvd, hd_lt⟩ := hDp_div d hd
          refine ⟨?_, ?_⟩
          · rw [hM_eq]; calc p * d * k = p * (d * k) := by ring
              _ ∣ p * (Mp * k) := Nat.mul_dvd_mul_left p (Nat.mul_dvd_mul_right hd_dvd _)
          · rw [hM_eq]; calc p * d * k = p * (d * k) := by ring
              _ < p * (Mp * k) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hd_lt hk_pos) hp.pos
        · rw [hM_eq]
          exact ⟨dvd_mul_left _ p, lt_mul_of_one_lt_left (Nat.mul_pos hMp_pos hk_pos) hp.one_lt⟩
    · rw [hMp_succ, hM_eq]
      calc 95 * (p * (Mp * k)) = (95 * (Mp * p)) * k := by ring
        _ ≤ (100 * u_hi) * k := Nat.mul_le_mul_right k hhi_rat
        _ = 100 * (u_hi * k) := by ring

private def D5p : List ℕ := [1, 3, 13, 23, 37, 39, 43, 69, 111, 129, 299, 481, 559, 851, 897, 989, 1443, 1591, 1677, 2553, 2967, 4773, 11063, 12857, 20683, 33189, 36593, 38571, 62049, 109779, 475709]
private def seq5 : List ℕ := [5, 15, 65, 115, 185, 195, 215, 345, 555, 645, 1495, 2405, 2795, 4255, 4485, 4945, 7215, 7955, 8385, 12765, 14835, 23865, 55315, 64285, 103415, 165945, 182965, 192855, 310245, 548895, 1427127, 2378545]
private def D13p : List ℕ := [1, 3, 5, 15, 23, 25, 37, 43, 69, 75, 111, 115, 129, 185, 215, 345, 555, 575, 645, 851, 925, 989, 1075, 1591, 1725, 2553, 2775, 2967, 3225, 4255, 4773, 4945, 7955, 12765, 14835, 21275, 23865, 24725, 36593, 39775, 63825, 74175, 109779, 119325, 182965, 548895, 914825]
private def seq13 : List ℕ := [13, 39, 65, 195, 299, 325, 481, 559, 897, 975, 1443, 1495, 1677, 2405, 2795, 4485, 7215, 7475, 8385, 11063, 12025, 12857, 13975, 20683, 22425, 33189, 36075, 38571, 41925, 55315, 62049, 64285, 103415, 165945, 192855, 276575, 310245, 321425, 475709, 517075, 829725, 964275, 1427127, 1551225, 2378545, 2744475, 7135635, 11892725]
private def D23p : List ℕ := [1, 3, 5, 13, 15, 25, 37, 39, 43, 65, 75, 111, 129, 185, 195, 215, 325, 481, 555, 559, 645, 925, 975, 1075, 1443, 1591, 1677, 2405, 2775, 2795, 3225, 4773, 7215, 7955, 8385, 12025, 13975, 20683, 23865, 36075, 39775, 41925, 62049, 103415, 119325, 310245, 517075]
private def seq23 : List ℕ := [23, 69, 115, 299, 345, 575, 851, 897, 989, 1495, 1725, 2553, 2967, 4255, 4485, 4945, 7475, 11063, 12765, 12857, 14835, 21275, 22425, 24725, 33189, 36593, 38571, 55315, 63825, 64285, 74175, 109779, 165945, 182965, 192855, 276575, 321425, 475709, 548895, 829725, 914825, 964275, 1427127, 1551225, 2378545, 2744475, 7135635, 11892725]
private def D37p : List ℕ := [1, 3, 5, 13, 15, 23, 25, 39, 43, 65, 69, 75, 115, 129, 195, 215, 299, 325, 345, 559, 575, 645, 897, 975, 989, 1075, 1495, 1677, 1725, 2795, 2967, 3225, 4485, 4945, 7475, 8385, 12857, 13975, 14835, 22425, 24725, 38571, 41925, 64285, 74175, 192855, 321425]
private def seq37 : List ℕ := [37, 111, 185, 481, 555, 851, 925, 1443, 1591, 2405, 2553, 2775, 4255, 4773, 7215, 7955, 11063, 12025, 12765, 20683, 21275, 23865, 33189, 36075, 36593, 39775, 55315, 62049, 63825, 103415, 109779, 119325, 165945, 182965, 276575, 310245, 475709, 517075, 548895, 829725, 914825, 964275, 1427127, 1551225, 2378545, 2744475, 7135635, 11892725]
private def D43p : List ℕ := [1, 3, 5, 13, 15, 23, 25, 37, 39, 65, 69, 75, 111, 115, 185, 195, 299, 325, 345, 481, 555, 575, 851, 897, 925, 975, 1443, 1495, 1725, 2405, 2553, 2775, 4255, 4485, 7215, 7475, 11063, 12025, 12765, 21275, 22425, 33189, 36075, 55315, 63825, 165945, 276575]
private def seq43 : List ℕ := [43, 129, 215, 559, 645, 989, 1075, 1591, 1677, 2795, 2967, 3225, 4773, 4945, 7955, 8385, 12857, 13975, 14835, 20683, 23865, 24725, 36593, 38571, 39775, 41925, 62049, 64285, 74175, 103415, 109779, 119325, 182965, 192855, 310245, 321425, 475709, 517075, 548895, 829725, 914825, 964275, 1427127, 1551225, 2378545, 2744475, 7135635, 11892725]

private lemma seq5_props :
    seq5.Nodup ∧ (∀ d ∈ D5p, d ∣ 1427127 ∧ d < 1427127) ∧
    (∀ x ∈ seq5, (∃ d ∈ D5p, x = 5 * d) ∨ x = 1427127) ∧
    gapRunScaled 2 1355770 6883102 seq5 = true := by decide +kernel

private lemma seq13_props :
    seq13.Nodup ∧ (∀ d ∈ D13p, d ∣ 2744475 ∧ d < 2744475) ∧
    (∀ x ∈ seq13, (∃ d ∈ D13p, x = 13 * d) ∨ x = 2744475) ∧
    gapRunScaled 3 2607251 34359887 seq13 = true := by decide +kernel

private lemma seq23_props :
    seq23.Nodup ∧ (∀ d ∈ D23p, d ∣ 1551225 ∧ d < 1551225) ∧
    (∀ x ∈ seq23, (∃ d ∈ D23p, x = 23 * d) ∨ x = 1551225) ∧
    gapRunScaled 2 1473663 34106329 seq23 = true := by decide +kernel

private lemma seq37_props :
    seq37.Nodup ∧ (∀ d ∈ D37p, d ∣ 964275 ∧ d < 964275) ∧
    (∀ x ∈ seq37, (∃ d ∈ D37p, x = 37 * d) ∨ x = 964275) ∧
    gapRunScaled 1 916061 34031153 seq37 = true := by decide +kernel

private lemma seq43_props :
    seq43.Nodup ∧ (∀ d ∈ D43p, d ∣ 829725 ∧ d < 829725) ∧
    (∀ x ∈ seq43, (∃ d ∈ D43p, x = 43 * d) ∨ x = 829725) ∧
    gapRunScaled 1 788238 34018764 seq43 = true := by decide +kernel

private lemma lift_prefix (e5 e13 e23 e37 e43 : ℕ)
    (he5 : 2 ≤ e5) (he13 : 1 ≤ e13) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37) (he43 : 1 ≤ e43) :
    ∃ A ⊆ (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43).properDivisors, ∃ U,
      95 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43) ≤ 100 * U ∧ Covers1 A U := by
  have hstep5 : ∃ A ⊆ (1427127 * 1 * 5 ^ e5).properDivisors, ∃ U,
      95 * (1427127 * 1 * 5 ^ e5) ≤ 100 * U ∧ Covers1 A U := by
    apply lift_slot (p := 5) (e_min := 2) (c := 2) (Mp := 1427127) (u_lo := 1355770) (u_hi := 6883102)
      (Dp := D5p) (seqp := seq5) (by decide) (by decide) (by decide) (by decide)
      seq5_props.1 seq5_props.2.1 seq5_props.2.2.1 seq5_props.2.2.2 (by decide) (by decide) (by decide) (by decide)
      (by
        obtain ⟨A0, hsub, hcov, _⟩ := baseM0_covers
        refine ⟨A0, ?_, 33983997, ?_, hcov⟩
        · simpa [show (1427127 * 1 * 5 ^ 2 : ℕ) = 35678175 by decide] using hsub
        · norm_num) e5 he5
  have hstep13 : ∃ A ⊆ (2744475 * 5 ^ (e5 - 2) * 13 ^ e13).properDivisors, ∃ U,
      95 * (2744475 * 5 ^ (e5 - 2) * 13 ^ e13) ≤ 100 * U ∧ Covers1 A U := by
    have hnd13 : ¬ 13 ∣ 5 ^ (e5 - 2) := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) (by decide : Nat.Prime 5)).mp
        ((by decide : Nat.Prime 13).dvd_of_dvd_pow h)
      omega
    apply lift_slot (p := 13) (e_min := 1) (c := 3) (Mp := 2744475) (u_lo := 2607251) (u_hi := 34359887)
      (Dp := D13p) (seqp := seq13) (by decide) (by decide) (by decide) (by decide)
      seq13_props.1 seq13_props.2.1 seq13_props.2.2.1 seq13_props.2.2.2 (by decide) (by decide)
      (pow_pos (by decide) _) hnd13
      (by
        obtain ⟨A, hsub, U, hrat, hcov⟩ := hstep5
        have heq : 2744475 * 5 ^ (e5 - 2) * 13 ^ 1 = 1427127 * 1 * 5 ^ e5 := by
          have h5 : 5 ^ e5 = 5 ^ (e5 - 2) * 5 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel he5]
          rw [h5]; ring
        rw [heq]; exact ⟨A, hsub, U, hrat, hcov⟩) e13 he13
  have hstep23 : ∃ A ⊆ (1551225 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1)) * 23 ^ e23).properDivisors, ∃ U,
      95 * (1551225 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1)) * 23 ^ e23) ≤ 100 * U ∧ Covers1 A U := by
    have hnd23 : ¬ 23 ∣ 5 ^ (e5 - 2) * 13 ^ (e13 - 1) := fun h => by
      have hp23 : Nat.Prime 23 := by decide
      rcases hp23.dvd_mul.mp h with h5 | h13
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp23 (by decide : Nat.Prime 5)).mp (hp23.dvd_of_dvd_pow h5)) (by decide)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp23 (by decide : Nat.Prime 13)).mp (hp23.dvd_of_dvd_pow h13)) (by decide)
    apply lift_slot (p := 23) (e_min := 1) (c := 2) (Mp := 1551225) (u_lo := 1473663) (u_hi := 34106329)
      (Dp := D23p) (seqp := seq23) (by decide) (by decide) (by decide) (by decide)
      seq23_props.1 seq23_props.2.1 seq23_props.2.2.1 seq23_props.2.2.2 (by decide) (by decide)
      (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) hnd23
      (by
        obtain ⟨A, hsub, U, hrat, hcov⟩ := hstep13
        have heq : 1551225 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1)) * 23 ^ 1 = 2744475 * 5 ^ (e5 - 2) * 13 ^ e13 := by
          have h13 : 13 ^ e13 = 13 ^ (e13 - 1) * 13 := by rw [← pow_succ, Nat.sub_add_cancel he13]
          rw [h13]; ring
        rw [heq]; exact ⟨A, hsub, U, hrat, hcov⟩) e23 he23
  have hstep37 : ∃ A ⊆ (964275 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1)) * 37 ^ e37).properDivisors, ∃ U,
      95 * (964275 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1)) * 37 ^ e37) ≤ 100 * U ∧ Covers1 A U := by
    have hnd37 : ¬ 37 ∣ 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) := fun h => by
      have hp37 : Nat.Prime 37 := by decide
      rcases hp37.dvd_mul.mp h with h1 | h23
      · rcases hp37.dvd_mul.mp h1 with h5 | h13
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp37 (by decide : Nat.Prime 5)).mp (hp37.dvd_of_dvd_pow h5)) (by decide)
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp37 (by decide : Nat.Prime 13)).mp (hp37.dvd_of_dvd_pow h13)) (by decide)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp37 (by decide : Nat.Prime 23)).mp (hp37.dvd_of_dvd_pow h23)) (by decide)
    apply lift_slot (p := 37) (e_min := 1) (c := 1) (Mp := 964275) (u_lo := 916061) (u_hi := 34031153)
      (Dp := D37p) (seqp := seq37) (by decide) (by decide) (by decide) (by decide)
      seq37_props.1 seq37_props.2.1 seq37_props.2.2.1 seq37_props.2.2.2 (by decide) (by decide)
      (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _)) hnd37
      (by
        obtain ⟨A, hsub, U, hrat, hcov⟩ := hstep23
        have heq : 964275 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1)) * 37 ^ 1 =
            1551225 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1)) * 23 ^ e23 := by
          have h23 : 23 ^ e23 = 23 ^ (e23 - 1) * 23 := by rw [← pow_succ, Nat.sub_add_cancel he23]
          rw [h23]; ring
        rw [heq]; exact ⟨A, hsub, U, hrat, hcov⟩) e37 he37
  have hstep43 : ∃ A ⊆ (829725 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 37 ^ (e37 - 1)) * 43 ^ e43).properDivisors, ∃ U,
      95 * (829725 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 37 ^ (e37 - 1)) * 43 ^ e43) ≤ 100 * U ∧ Covers1 A U := by
    have hnd43 : ¬ 43 ∣ 5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 37 ^ (e37 - 1) := fun h => by
      have hp43 : Nat.Prime 43 := by decide
      rcases hp43.dvd_mul.mp h with h1 | h37
      · rcases hp43.dvd_mul.mp h1 with h2 | h23
        · rcases hp43.dvd_mul.mp h2 with h5 | h13
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp43 (by decide : Nat.Prime 5)).mp (hp43.dvd_of_dvd_pow h5)) (by decide)
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp43 (by decide : Nat.Prime 13)).mp (hp43.dvd_of_dvd_pow h13)) (by decide)
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp43 (by decide : Nat.Prime 23)).mp (hp43.dvd_of_dvd_pow h23)) (by decide)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp43 (by decide : Nat.Prime 37)).mp (hp43.dvd_of_dvd_pow h37)) (by decide)
    apply lift_slot (p := 43) (e_min := 1) (c := 1) (Mp := 829725) (u_lo := 788238) (u_hi := 34018764)
      (Dp := D43p) (seqp := seq43) (by decide) (by decide) (by decide) (by decide)
      seq43_props.1 seq43_props.2.1 seq43_props.2.2.1 seq43_props.2.2.2 (by decide) (by decide)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos (by decide) _)) hnd43
      (by
        obtain ⟨A, hsub, U, hrat, hcov⟩ := hstep37
        have heq : 829725 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 37 ^ (e37 - 1)) * 43 ^ 1 =
            964275 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1)) * 37 ^ e37 := by
          have h37 : 37 ^ e37 = 37 ^ (e37 - 1) * 37 := by rw [← pow_succ, Nat.sub_add_cancel he37]
          rw [h37]; ring
        rw [heq]; exact ⟨A, hsub, U, hrat, hcov⟩) e43 he43
  obtain ⟨A, hsub, U, hrat, hcov⟩ := hstep43
  have heq : 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 =
      829725 * (5 ^ (e5 - 2) * 13 ^ (e13 - 1) * 23 ^ (e23 - 1) * 37 ^ (e37 - 1)) * 43 ^ e43 := by
    have h5 : 5 ^ e5 = 5 ^ (e5 - 2) * 25 := by rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_add, Nat.sub_add_cancel he5]
    have h13 : 13 ^ e13 = 13 ^ (e13 - 1) * 13 := by rw [← pow_succ, Nat.sub_add_cancel he13]
    have h23 : 23 ^ e23 = 23 ^ (e23 - 1) * 23 := by rw [← pow_succ, Nat.sub_add_cancel he23]
    have h37 : 37 ^ e37 = 37 ^ (e37 - 1) * 37 := by rw [← pow_succ, Nat.sub_add_cancel he37]
    rw [h5, h13, h23, h37]; ring
  rw [heq]; exact ⟨A, hsub, U, hrat, hcov⟩

-- Abundancy & prime-list helpers
private def primes291 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

private lemma primes291_asc : ascB primes291 = true := by decide +kernel
private lemma primes291_ge2 : ∀ x ∈ primes291, 2 ≤ x := by decide

private lemma mem_primes291 {p : ℕ} (_hp : p.Prime) (hlo : 47 ≤ p) (hhi : p < 291) :
    p ∈ primes291 := by
  interval_cases p <;> simp_all [primes291] <;> norm_num at _hp

private lemma prime_gap_47 {p : ℕ} (hp : p.Prime) (h : 45 ≤ p) : 47 ≤ p := by
  by_contra hlt
  have : p = 45 ∨ p = 46 := by omega
  rcases this with rfl | rfl <;> exact absurd hp (by decide)

private lemma prime_gap_53 {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) : 53 ≤ p := by
  by_contra hlt
  interval_cases p <;> exact absurd hp (by decide)

private lemma p1_lt_291 {e5 e13 e23 e37 e43 p1 a1 p2 a2 : ℕ}
    (hp12 : p1 + 2 ≤ p2)
    (hAb : 2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) <
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2) :
    p1 < 291 := by
  by_contra hge
  have h5 := sigmaPE_mul_sub_lt_of_le (p := 5) (b := 5) (by decide) le_rfl e5
  have h13 := sigmaPE_mul_sub_lt_of_le (p := 13) (b := 13) (by decide) le_rfl e13
  have h23 := sigmaPE_mul_sub_lt_of_le (p := 23) (b := 23) (by decide) le_rfl e23
  have h37 := sigmaPE_mul_sub_lt_of_le (p := 37) (b := 37) (by decide) le_rfl e37
  have h43 := sigmaPE_mul_sub_lt_of_le (p := 43) (b := 43) (by decide) le_rfl e43
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 291) (by decide) (by omega) a1
  have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 293) (by decide) (by omega) a2
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt h5 h13) h23) h37) h43) h1) h2
  have hcap : 4 * 5 * 13 * 23 * 37 * 43 * 291 * 293 ≤
      2 * 3 * 4 * 12 * 22 * 36 * 42 * 290 * 292 := by norm_num
  have hL : (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2) * (4 * 12 * 22 * 36 * 42 * 290 * 292) <
      (2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)) *
        (4 * 12 * 22 * 36 * 42 * 290 * 292) := by
    calc (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
            sigmaPE p1 a1 * sigmaPE p2 a2) * (4 * 12 * 22 * 36 * 42 * 290 * 292)
        = 4 * ((((((sigmaPE 5 e5 * 4 * (sigmaPE 13 e13 * 12)) * (sigmaPE 23 e23 * 22)) *
            (sigmaPE 37 e37 * 36)) * (sigmaPE 43 e43 * 42)) * (sigmaPE p1 a1 * 290)) * (sigmaPE p2 a2 * 292)) := by ring
      _ < 4 * ((((((5 ^ e5 * 5 * (13 ^ e13 * 13)) * (23 ^ e23 * 23)) *
            (37 ^ e37 * 37)) * (43 ^ e43 * 43)) * (p1 ^ a1 * 291)) * (p2 ^ a2 * 293)) :=
          Nat.mul_lt_mul_of_pos_left hm (by decide)
      _ = (4 * 5 * 13 * 23 * 37 * 43 * 291 * 293) *
            (5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ (2 * 3 * 4 * 12 * 22 * 36 * 42 * 290 * 292) *
            (5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ hcap
      _ = (2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)) *
            (4 * 12 * 22 * 36 * 42 * 290 * 292) := by ring
  have hpos : 0 < 4 * 12 * 22 * 36 * 42 * 290 * 292 := by decide
  exact absurd hL (not_lt.mpr (le_of_lt (Nat.mul_lt_mul_of_pos_right hAb hpos)))

private lemma sigma_lt_207_100 {e5 e13 e23 e37 e43 p1 a1 p2 a2 : ℕ}
    (hp1 : 47 ≤ p1) (hp2 : 53 ≤ p2) :
    100 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2) <
      207 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) := by
  have h5 := sigmaPE_mul_sub_lt_of_le (p := 5) (b := 5) (by decide) le_rfl e5
  have h13 := sigmaPE_mul_sub_lt_of_le (p := 13) (b := 13) (by decide) le_rfl e13
  have h23 := sigmaPE_mul_sub_lt_of_le (p := 23) (b := 23) (by decide) le_rfl e23
  have h37 := sigmaPE_mul_sub_lt_of_le (p := 37) (b := 37) (by decide) le_rfl e37
  have h43 := sigmaPE_mul_sub_lt_of_le (p := 43) (b := 43) (by decide) le_rfl e43
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 47) (by decide) hp1 a1
  have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 53) (by decide) hp2 a2
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt h5 h13) h23) h37) h43) h1) h2
  have hcap : 100 * 4 * 5 * 13 * 23 * 37 * 43 * 47 * 53 ≤
      207 * 3 * 4 * 12 * 22 * 36 * 42 * 46 * 52 := by norm_num
  have hL : (100 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2)) * (4 * 12 * 22 * 36 * 42 * 46 * 52) <
      (207 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)) *
        (4 * 12 * 22 * 36 * 42 * 46 * 52) := by
    calc (100 * (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
            sigmaPE p1 a1 * sigmaPE p2 a2)) * (4 * 12 * 22 * 36 * 42 * 46 * 52)
        = (100 * 4) * ((((((sigmaPE 5 e5 * 4 * (sigmaPE 13 e13 * 12)) * (sigmaPE 23 e23 * 22)) *
            (sigmaPE 37 e37 * 36)) * (sigmaPE 43 e43 * 42)) * (sigmaPE p1 a1 * 46)) * (sigmaPE p2 a2 * 52)) := by ring
      _ < (100 * 4) * ((((((5 ^ e5 * 5 * (13 ^ e13 * 13)) * (23 ^ e23 * 23)) *
            (37 ^ e37 * 37)) * (43 ^ e43 * 43)) * (p1 ^ a1 * 47)) * (p2 ^ a2 * 53)) :=
          Nat.mul_lt_mul_of_pos_left hm (by decide)
      _ = (100 * 4 * 5 * 13 * 23 * 37 * 43 * 47 * 53) *
            (5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ (207 * 3 * 4 * 12 * 22 * 36 * 42 * 46 * 52) *
            (5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ hcap
      _ = (207 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)) *
            (4 * 12 * 22 * 36 * 42 * 46 * 52) := by ring
  exact Nat.lt_of_mul_lt_mul_right hL

-- Modular helper and Delta in {2, 10} dynamic sentinel checker (2405 nodes)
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

private lemma ab_pow_1 {m1 s1 p2 a2 b : ℕ} (hs1 : 0 < s1) (hb : 2 ≤ b) (hp2 : b ≤ p2)
    (h : s1 * b ≤ 2 * m1 * (b - 1)) :
    s1 * sigmaPE p2 a2 < 2 * (m1 * p2 ^ a2) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := b) hb hp2 a2
  have hmul : (s1 * sigmaPE p2 a2) * (b - 1) < (2 * (m1 * p2 ^ a2)) * (b - 1) := by
    calc (s1 * sigmaPE p2 a2) * (b - 1) = s1 * (sigmaPE p2 a2 * (b - 1)) := by ring
      _ < s1 * (p2 ^ a2 * b) := Nat.mul_lt_mul_of_pos_left h1 hs1
      _ = (s1 * b) * p2 ^ a2 := by ring
      _ ≤ (2 * m1 * (b - 1)) * p2 ^ a2 := Nat.mul_le_mul_right _ h
      _ = (2 * (m1 * p2 ^ a2)) * (b - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma ab_pow_2 {m0 s0 p1 a1 p2 a2 b : ℕ} (hs0 : 0 < s0) (hb : 2 ≤ b) (hp1 : b ≤ p1) (hp12 : p1 + 2 ≤ p2)
    (h : s0 * b * (b + 2) ≤ 2 * m0 * (b - 1) * (b + 1)) :
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (m0 * p1 ^ a1 * p2 ^ a2) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := b) hb hp1 a1
  have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := b + 2) (by omega) (by omega) a2
  have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hmul : (s0 * sigmaPE p1 a1 * sigmaPE p2 a2) * ((b - 1) * (b + 1)) <
      (2 * (m0 * p1 ^ a1 * p2 ^ a2)) * ((b - 1) * (b + 1)) := by
    calc (s0 * sigmaPE p1 a1 * sigmaPE p2 a2) * ((b - 1) * (b + 1))
        = s0 * ((sigmaPE p1 a1 * (b - 1)) * (sigmaPE p2 a2 * (b + 2 - 1))) := by
          have : b + 2 - 1 = b + 1 := by omega
          rw [this]; ring
      _ < s0 * ((p1 ^ a1 * b) * (p2 ^ a2 * (b + 2))) := Nat.mul_lt_mul_of_pos_left hm hs0
      _ = (s0 * b * (b + 2)) * (p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ (2 * m0 * (b - 1) * (b + 1)) * (p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_right _ h
      _ = (2 * (m0 * p1 ^ a1 * p2 ^ a2)) * ((b - 1) * (b + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private def modBad (sa : ℕ) : Bool :=
  decide (sa % 3 = 0) || decide (sa % 13 = 0) || decide (sa % 23 = 0) ||
  decide (sa % 37 = 0) || decide (sa % 43 = 0)

private def checkA2Ge2Loop (m1 s1 p2 pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if decide (LIMIT ≤ m1 * pa) then true
    else
      decide (s1 * sa ≠ 2 * (m1 * pa) + 2) &&
      decide (s1 * sa ≠ 2 * (m1 * pa) + 10) &&
      checkA2Ge2Loop m1 s1 p2 (pa * p2) (sa * p2 + 1) fuel

private def checkA2Ge2 (m1 s1 p1 : ℕ) : Bool :=
  let D := 2 * m1 - s1
  let p2 := s1 / D + 1
  if decide (p2 < p1 + 2) || decide (p2 % 2 = 0) || decide (LIMIT ≤ m1 * p2 * p2) then true
  else checkA2Ge2Loop m1 s1 p2 (p2 * p2) (1 + p2 + p2 * p2) 12

private def checkA2_1 (m1 s1 p1 delta : ℕ) : Bool :=
  let D := 2 * m1 - s1
  if (s1 - delta) % D != 0 then true
  else
    let q := (s1 - delta) / D
    decide (q < p1 + 2) || decide (LIMIT ≤ m1 * q) ||
    decide (q % 2 = 0) || decide (q % 3 = 2) || decide (q % 13 = 12) ||
    decide (q % 23 = 22) || decide (q % 37 = 36) || decide (q % 43 = 42) ||
    (decide (delta = 2) && decide (q % 5 = 4))

private def checkM1 (m1 s1 p1 : ℕ) : Bool :=
  if decide (2 * m1 ≤ s1) then true
  else checkA2_1 m1 s1 p1 2 && checkA2_1 m1 s1 p1 10 && checkA2Ge2 m1 s1 p1

private def checkPow1 (m0 s0 p1 pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m1 := m0 * pa
    if decide (LIMIT ≤ m1 * (p1 + 2)) then true
    else
      (if modBad sa then true
       else
         let s1 := s0 * sa
         if decide (s1 * (p1 + 2) ≤ 2 * m1 * (p1 + 1)) then true
         else checkM1 m1 s1 p1) &&
      checkPow1 m0 s0 p1 (pa * p1) (sa * p1 + 1) fuel

private def checkP1 (m0 s0 : ℕ) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if decide (291 ≤ p1) then true
    else if decide (LIMIT ≤ m0 * p1 * (p1 + 2)) || decide (s0 * p1 * (p1 + 2) ≤ 2 * m0 * (p1 - 1) * (p1 + 1)) then true
    else checkPow1 m0 s0 p1 p1 (1 + p1) 10 && checkP1 m0 s0 rest

private def checkSlot (p minRest : ℕ) (next : ℕ → ℕ → Bool) (m_cur s_cur pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if decide (LIMIT ≤ m_cur * pa * minRest) then true
    else
      (if modBad sa then true else next (m_cur * pa) (s_cur * sa)) &&
      checkSlot p minRest next m_cur s_cur (pa * p) (sa * p + 1) fuel

private def checkE43 (m0 s0 : ℕ) : Bool :=
  checkSlot 43 (47 * 53) (fun m s => checkP1 m s primes291) m0 s0 43 44 18

private def checkE37 (m0 s0 : ℕ) : Bool :=
  checkSlot 37 (43 * 47 * 53) checkE43 m0 s0 37 38 18

private def checkE23 (m0 s0 : ℕ) : Bool :=
  checkSlot 23 (37 * 43 * 47 * 53) checkE37 m0 s0 23 24 18

private def checkE13 (m0 s0 : ℕ) : Bool :=
  checkSlot 13 (23 * 37 * 43 * 47 * 53) checkE23 m0 s0 13 14 18

private def checkE5 : Bool :=
  checkSlot 5 (13 * 23 * 37 * 43 * 47 * 53) checkE13 3 4 25 31 18

private lemma checkE5_ok : checkE5 = true := by decide +kernel

private lemma checkA2Ge2Loop_sound {m1 s1 p2 : ℕ} :
    ∀ (fuel k pa sa : ℕ), pa = p2 ^ k → sa = sigmaPE p2 k →
    checkA2Ge2Loop m1 s1 p2 pa sa fuel = true →
    ∀ {a2 Δ : ℕ}, k ≤ a2 → (Δ = 2 ∨ Δ = 10) →
    m1 * p2 ^ a2 < LIMIT → s1 * sigmaPE p2 a2 = 2 * (m1 * p2 ^ a2) + Δ → 0 < p2 → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _ => by simp [checkA2Ge2Loop] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a2, Δ, hka, hΔ, hn, heq, hp2_pos => by
    unfold checkA2Ge2Loop at hchk
    by_cases hstop : decide (LIMIT ≤ m1 * pa) = true
    · have hsz : LIMIT ≤ m1 * p2 ^ k := hpa ▸ of_decide_eq_true hstop
      have hle : m1 * p2 ^ k ≤ m1 * p2 ^ a2 := Nat.mul_le_mul_left m1 (Nat.pow_le_pow_right hp2_pos hka)
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true, Bool.and_eq_true] at hchk
      by_cases hka_eq : a2 = k
      · subst hka_eq; rw [hpa, hsa] at hchk
        rcases hΔ with rfl | rfl
        · exact (of_decide_eq_true hchk.1.1) heq
        · exact (of_decide_eq_true hchk.1.2) heq
      · exact checkA2Ge2Loop_sound fuel (k + 1) (pa * p2) (sa * p2 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hΔ hn heq hp2_pos

private lemma checkA2_1_sound {m1 s1 p1 p2 delta : ℕ}
    (hchk : checkA2_1 m1 s1 p1 delta = true)
    (hdef : s1 < 2 * m1) (heq : s1 * (p2 + 1) = 2 * m1 * p2 + delta)
    (hp12 : p1 + 2 ≤ p2) (hn : m1 * p2 < LIMIT)
    (hodd : p2 % 2 = 1) (hm3 : p2 % 3 ≠ 2) (hm13 : p2 % 13 ≠ 12) (hm23 : p2 % 23 ≠ 22)
    (hm37 : p2 % 37 ≠ 36) (hm43 : p2 % 43 ≠ 42) (hm5 : delta = 2 → p2 % 5 ≠ 4) : False := by
  unfold checkA2_1 at hchk
  set D := 2 * m1 - s1
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hDp2 : D * p2 = s1 - delta := by
    have h1 : D * p2 + s1 * p2 = 2 * m1 * p2 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h2 : s1 * p2 + s1 = 2 * m1 * p2 + delta := by linarith
    omega
  have hmod0 : (s1 - delta) % D = 0 := by rw [← hDp2, Nat.mul_mod_right]
  have hdiv : (s1 - delta) / D = p2 := by rw [← hDp2, Nat.mul_div_right _ hD_pos]
  have hchk' : (if ((s1 - delta) % D != 0) = true then true
      else
        let q := (s1 - delta) / D
        decide (q < p1 + 2) || decide (LIMIT ≤ m1 * q) ||
        decide (q % 2 = 0) || decide (q % 3 = 2) || decide (q % 13 = 12) ||
        decide (q % 23 = 22) || decide (q % 37 = 36) || decide (q % 43 = 42) ||
        (decide (delta = 2) && decide (q % 5 = 4))) = true := hchk
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hchk'
  rcases hchk' with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | ⟨hd, h5m⟩)
  · omega
  · omega
  · omega
  · exact hm3 h4
  · exact hm13 h5
  · exact hm23 h6
  · exact hm37 h7
  · exact hm43 h8
  · exact hm5 hd h5m

private lemma checkM1_sound {m1 s1 p1 p2 a2 Δ : ℕ}
    (hchk : checkM1 m1 s1 p1 = true)
    (hdef : s1 < 2 * m1) (hdef_p2 : 2 ≤ a2 → s1 * (p2 + 1) < 2 * m1 * p2)
    (hp12 : p1 + 2 ≤ p2) (hp2_2 : 2 ≤ p2) (hodd : p2 % 2 = 1) (ha2 : 0 < a2)
    (hn : m1 * p2 ^ a2 < LIMIT) (hab : 2 * (m1 * p2 ^ a2) < s1 * sigmaPE p2 a2)
    (hΔ : Δ = 2 ∨ Δ = 10) (heq : s1 * sigmaPE p2 a2 = 2 * (m1 * p2 ^ a2) + Δ)
    (hm2_a1 : a2 = 1 → p2 % 3 ≠ 2 ∧ p2 % 13 ≠ 12 ∧ p2 % 23 ≠ 22 ∧ p2 % 37 ≠ 36 ∧ p2 % 43 ≠ 42 ∧
      (Δ = 2 → p2 % 5 ≠ 4)) : False := by
  unfold checkM1 at hchk
  rw [show decide (2 * m1 ≤ s1) = false by simp; omega] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  by_cases ha2_1 : a2 = 1
  · subst ha2_1
    have hsp1 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    rw [hsp1, pow_one] at heq
    have hm := hm2_a1 rfl
    rcases hΔ with rfl | rfl
    · exact checkA2_1_sound hchk.1.1 hdef (by linarith) hp12 (by simpa using hn) hodd
        hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2
    · exact checkA2_1_sound hchk.1.2 hdef (by linarith) hp12 (by simpa using hn) hodd
        hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 (fun h => absurd h (by decide))
  · have ha2_ge2 : 2 ≤ a2 := by omega
    have hlt_low : s1 * (p2 + 1) < 2 * m1 * p2 := hdef_p2 ha2_ge2
    have hsp_lt : sigmaPE p2 a2 * (p2 - 1) < p2 ^ a2 * p2 := sigmaPE_mul_sub_lt_of_le hp2_2 le_rfl a2
    have hs1_pos : 0 < s1 := by
      by_cases h0 : s1 = 0
      · subst h0; simp at hab
      · omega
    have hmul_ab : (2 * m1 * (p2 - 1)) * p2 ^ a2 < (s1 * p2) * p2 ^ a2 := by
      calc (2 * m1 * (p2 - 1)) * p2 ^ a2 = 2 * (m1 * p2 ^ a2) * (p2 - 1) := by ring
        _ < (s1 * sigmaPE p2 a2) * (p2 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = s1 * (sigmaPE p2 a2 * (p2 - 1)) := by ring
        _ < s1 * (p2 ^ a2 * p2) := Nat.mul_lt_mul_of_pos_left hsp_lt hs1_pos
        _ = (s1 * p2) * p2 ^ a2 := by ring
    have hlt_hi : 2 * m1 * (p2 - 1) < s1 * p2 := Nat.lt_of_mul_lt_mul_right hmul_ab
    set D := 2 * m1 - s1
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hD_lo : s1 < D * p2 := by
      have : D * p2 + s1 * p2 = 2 * m1 * p2 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      linarith
    have hD_hi : D * p2 < s1 + D := by
      have : D * p2 + s1 * p2 = 2 * m1 * p2 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have : 2 * m1 * (p2 - 1) + 2 * m1 = 2 * m1 * p2 := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hp2_eq : p2 = s1 / D + 1 := by
      have hdm : D * (s1 / D) + s1 % D = s1 := Nat.div_add_mod s1 D
      have hrm : s1 % D < D := Nat.mod_lt s1 hD_pos
      have h1 : D * (s1 / D) < D * p2 := by omega
      have h2 : D * p2 < D * (s1 / D + 2) := by rw [Nat.mul_add]; omega
      have h1' := Nat.lt_of_mul_lt_mul_left h1
      have h2' := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hge2 := hchk.2
    unfold checkA2Ge2 at hge2
    dsimp only [D] at hp2_eq
    have hchk2' : (if decide (p2 < p1 + 2) || decide (p2 % 2 = 0) || decide (LIMIT ≤ m1 * p2 * p2) then true
        else checkA2Ge2Loop m1 s1 p2 (p2 * p2) (1 + p2 + p2 * p2) 12) = true := by
      simpa only [← hp2_eq] using hge2
    have hsq_lt : m1 * p2 * p2 < LIMIT := by
      have : p2 * p2 ≤ p2 ^ a2 := by
        calc p2 * p2 = p2 ^ 2 := by ring
          _ ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) ha2_ge2
      have : m1 * p2 * p2 ≤ m1 * p2 ^ a2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left m1 this
      omega
    have hcond_f : (decide (p2 < p1 + 2) || decide (p2 % 2 = 0) || decide (LIMIT ≤ m1 * p2 * p2)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hcond_f] at hchk2'
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk2'
    exact checkA2Ge2Loop_sound 12 2 (p2 * p2) (1 + p2 + p2 * p2)
      (by ring) (by simp [sigmaPE]; ring) hchk2' ha2_ge2 hΔ hn heq (by omega)

private lemma modBad_false {x : ℕ}
    (h : x % 3 ≠ 0 ∧ x % 13 ≠ 0 ∧ x % 23 ≠ 0 ∧ x % 37 ≠ 0 ∧ x % 43 ≠ 0) :
    modBad x = false := by
  unfold modBad
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩

private lemma checkPow1_sound {m0 s0 p1 : ℕ} (hs0 : 0 < s0) (hp1_2 : 2 ≤ p1) :
    ∀ (fuel k pa sa : ℕ), pa = p1 ^ k → sa = sigmaPE p1 k →
    checkPow1 m0 s0 p1 pa sa fuel = true →
    ∀ {a1 p2 a2 Δ : ℕ}, k ≤ a1 →
    (sigmaPE p1 a1 % 3 ≠ 0 ∧ sigmaPE p1 a1 % 13 ≠ 0 ∧ sigmaPE p1 a1 % 23 ≠ 0 ∧
      sigmaPE p1 a1 % 37 ≠ 0 ∧ sigmaPE p1 a1 % 43 ≠ 0) →
    s0 * sigmaPE p1 a1 < 2 * (m0 * p1 ^ a1) →
    (2 ≤ a2 → s0 * sigmaPE p1 a1 * (p2 + 1) < 2 * (m0 * p1 ^ a1) * p2) →
    p1 + 2 ≤ p2 → 2 ≤ p2 → p2 % 2 = 1 → 0 < a2 →
    m0 * p1 ^ a1 * p2 ^ a2 < LIMIT →
    2 * (m0 * p1 ^ a1 * p2 ^ a2) < s0 * sigmaPE p1 a1 * sigmaPE p2 a2 →
    (Δ = 2 ∨ Δ = 10) →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (m0 * p1 ^ a1 * p2 ^ a2) + Δ →
    (a2 = 1 → p2 % 3 ≠ 2 ∧ p2 % 13 ≠ 12 ∧ p2 % 23 ≠ 22 ∧ p2 % 37 ≠ 36 ∧ p2 % 43 ≠ 42 ∧
      (Δ = 2 → p2 % 5 ≠ 4)) → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkPow1] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a1, p2, a2, Δ, hka, hmod, hdef, hdef2, hp12, hp2_2, hodd, ha2, hn, hab, hΔ, heq, hm2 => by
    unfold checkPow1 at hchk
    by_cases hstop : decide (LIMIT ≤ m0 * pa * (p1 + 2)) = true
    · have hsz : LIMIT ≤ m0 * p1 ^ k * (p1 + 2) := hpa ▸ of_decide_eq_true hstop
      have hle : m0 * p1 ^ k * (p1 + 2) ≤ m0 * p1 ^ a1 * p2 ^ a2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m0 (Nat.pow_le_pow_right (by omega) hka))
          (le_trans hp12 (by simpa using Nat.pow_le_pow_right (by omega) ha2))
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hka_eq : a1 = k
      · subst hka_eq
        have h1 := hchk.1
        rw [hpa, hsa, modBad_false hmod] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        by_cases hrat : decide (s0 * sigmaPE p1 a1 * (p1 + 2) ≤ 2 * (m0 * p1 ^ a1) * (p1 + 1)) = true
        · have hlt := ab_pow_1 (m1 := m0 * p1 ^ a1) (s1 := s0 * sigmaPE p1 a1) (p2 := p2) (a2 := a2)
            (b := p1 + 2) (Nat.mul_pos hs0 (sigmaPE_pos p1 a1)) (by omega) hp12
            (by have := of_decide_eq_true hrat; simpa [Nat.add_sub_cancel] using this)
          omega
        · rw [if_neg hrat] at h1
          exact checkM1_sound h1 hdef hdef2 hp12 hp2_2 hodd ha2 hn hab hΔ heq hm2
      · exact checkPow1_sound hs0 hp1_2 fuel (k + 1) (pa * p1) (sa * p1 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hmod hdef hdef2 hp12 hp2_2 hodd ha2 hn hab hΔ heq hm2

private lemma checkP1_sound {m0 s0 : ℕ} (hs0 : 0 < s0) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, 2 ≤ x) →
    checkP1 m0 s0 L = true →
    ∀ {p1 a1 p2 a2 Δ : ℕ}, p1 ∈ L → p1 < 291 → 0 < a1 →
    (sigmaPE p1 a1 % 3 ≠ 0 ∧ sigmaPE p1 a1 % 13 ≠ 0 ∧ sigmaPE p1 a1 % 23 ≠ 0 ∧
      sigmaPE p1 a1 % 37 ≠ 0 ∧ sigmaPE p1 a1 % 43 ≠ 0) →
    s0 * sigmaPE p1 a1 < 2 * (m0 * p1 ^ a1) →
    (2 ≤ a2 → s0 * sigmaPE p1 a1 * (p2 + 1) < 2 * (m0 * p1 ^ a1) * p2) →
    p1 + 2 ≤ p2 → 2 ≤ p2 → p2 % 2 = 1 → 0 < a2 →
    m0 * p1 ^ a1 * p2 ^ a2 < LIMIT →
    2 * (m0 * p1 ^ a1 * p2 ^ a2) < s0 * sigmaPE p1 a1 * sigmaPE p2 a2 →
    (Δ = 2 ∨ Δ = 10) →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 = 2 * (m0 * p1 ^ a1 * p2 ^ a2) + Δ →
    (a2 = 1 → p2 % 3 ≠ 2 ∧ p2 % 13 ≠ 12 ∧ p2 % 23 ≠ 22 ∧ p2 % 37 ≠ 36 ∧ p2 % 43 ≠ 42 ∧
      (Δ = 2 → p2 % 5 ≠ 4)) → False
  | [], _, _, _, _, _, _, _, _, hp1, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hp1
  | c :: rest, hasc, hge2, hchk, p1, a1, p2, a2, Δ, hp1, hp1_lt, ha1, hmod, hdef, hdef2, hp12, hp2_2, hodd, ha2, hn, hab, hΔ, heq, hm2 => by
    have hc_le : c ≤ p1 := by
      rcases List.mem_cons.mp hp1 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p1 hr)
    have hc2 : 2 ≤ c := hge2 c List.mem_cons_self
    unfold checkP1 at hchk
    by_cases h291 : decide (291 ≤ c) = true
    · have := of_decide_eq_true h291; omega
    · rw [if_neg h291] at hchk
      by_cases hstop : (decide (LIMIT ≤ m0 * c * (c + 2)) ||
          decide (s0 * c * (c + 2) ≤ 2 * m0 * (c - 1) * (c + 1))) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
        rcases hstop with hsize | hr
        · have hle : m0 * c * (c + 2) ≤ m0 * p1 ^ a1 * p2 ^ a2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left m0 (le_trans hc_le (by simpa using Nat.pow_le_pow_right (by omega) ha1)))
              (le_trans (by omega : c + 2 ≤ p2) (by simpa using Nat.pow_le_pow_right (by omega) ha2))
          exact absurd (lt_of_le_of_lt (le_trans hsize hle) hn) (lt_irrefl _)
        · have hlt := ab_pow_2 (a1 := a1) (a2 := a2) hs0 hc2 hc_le hp12 hr
          omega
      · rw [if_neg hstop, Bool.and_eq_true] at hchk
        rcases List.mem_cons.mp hp1 with rfl | hr
        · exact checkPow1_sound hs0 hc2 10 1 p1 (1 + p1) (pow_one p1).symm (by simp [sigmaPE])
            hchk.1 ha1 hmod hdef hdef2 hp12 hp2_2 hodd ha2 hn hab hΔ heq hm2
        · exact checkP1_sound hs0 rest (ascB_tail hasc)
            (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
            hchk.2 hr hp1_lt ha1 hmod hdef hdef2 hp12 hp2_2 hodd ha2 hn hab hΔ heq hm2

private lemma checkSlot_sound {p minRest : ℕ} {next : ℕ → ℕ → Bool}
    (hp_pos : 0 < p) :
    ∀ (fuel k pa sa m_cur s_cur : ℕ), pa = p ^ k → sa = sigmaPE p k →
    checkSlot p minRest next m_cur s_cur pa sa fuel = true →
    ∀ {e rest : ℕ}, k ≤ e → minRest ≤ rest →
    m_cur * p ^ e * rest < LIMIT →
    (sigmaPE p e % 3 ≠ 0 ∧ sigmaPE p e % 13 ≠ 0 ∧ sigmaPE p e % 23 ≠ 0 ∧
      sigmaPE p e % 37 ≠ 0 ∧ sigmaPE p e % 43 ≠ 0) →
    next (m_cur * p ^ e) (s_cur * sigmaPE p e) = true
  | 0, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _ => by simp [checkSlot] at hchk
  | fuel + 1, k, pa, sa, m_cur, s_cur, hpa, hsa, hchk, e, rest, hke, hrest, hsz, hmod => by
    unfold checkSlot at hchk
    by_cases hstop : decide (LIMIT ≤ m_cur * pa * minRest) = true
    · have h1 : LIMIT ≤ m_cur * p ^ k * minRest := hpa ▸ of_decide_eq_true hstop
      have h2 : m_cur * p ^ k * minRest ≤ m_cur * p ^ e * rest :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m_cur (Nat.pow_le_pow_right hp_pos hke)) hrest
      exact absurd (lt_of_le_of_lt (le_trans h1 h2) hsz) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hke_eq : e = k
      · subst hke_eq
        have h1 := hchk.1
        rw [hpa, hsa, modBad_false hmod] at h1
        simpa using h1
      · exact checkSlot_sound hp_pos fuel (k + 1) (pa * p) (sa * p + 1) m_cur s_cur
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hrest hsz hmod

-- Primitive abundance deficiency helpers for m1 and m1 * p2
private lemma m1_and_m1p2_deficient {e5 e13 e23 e37 e43 p1 a1 p2 a2 n : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_ge : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (ha2 : 0 < a2)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)
    (hPrim : ∀ d ∈ n.properDivisors, d.Deficient) :
    (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1)) ∧
    (2 ≤ a2 →
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * (p2 + 1) <
      2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1) * p2) := by
  refine ⟨?_, ?_⟩
  · let ml : List (ℕ × ℕ) := [(3, 1), (5, e5), (13, e13), (23, e23), (37, e37), (43, e43), (p1, a1)]
    let m := (ml.map fun ((p, k) : ℕ × ℕ) => p ^ k).prod
    have hm_eq : m = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 := by
      dsimp only [m, ml]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm_pos : 0 < m := by
      rw [hm_eq]; have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 13) e13
      have h3 := pow_pos (by decide : 0 < 23) e23; have h4 := pow_pos (by decide : 0 < 37) e37
      have h5 := pow_pos (by decide : 0 < 43) e43; have h6 := pow_pos hp1_p.pos a1; positivity
    have hm_mem : m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq, ← hm_eq]
      exact ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm_pos (one_lt_pow₀ hp2_p.one_lt (by omega))⟩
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
      · simp; decide
      · exact hp1_p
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
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 := by
      have h := sum_divisors_eq_prod_sigmaPE ml hm_pr hm_pw
      dsimp only [m]; rw [h]; dsimp only [ml]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3 : sigmaPE 3 1 = 4 := by decide
      rw [h3]; ring
    rw [hm_sig, hm_eq] at hm_div; exact hm_div
  · intro ha2_ge2
    let ml : List (ℕ × ℕ) := [(3, 1), (5, e5), (13, e13), (23, e23), (37, e37), (43, e43), (p1, a1), (p2, 1)]
    let m := (ml.map fun ((p, k) : ℕ × ℕ) => p ^ k).prod
    have hm_eq : m = (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1) * p2 := by
      dsimp only [m, ml]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm_pos : 0 < m := by
      rw [hm_eq]; have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 13) e13
      have h3 := pow_pos (by decide : 0 < 23) e23; have h4 := pow_pos (by decide : 0 < 37) e37
      have h5 := pow_pos (by decide : 0 < 43) e43; have h6 := pow_pos hp1_p.pos a1
      have h7 := hp2_p.pos; positivity
    have hm_mem : m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq, hm_eq]
      refine ⟨Nat.mul_dvd_mul_left _ (by simpa using Nat.pow_dvd_pow p2 ha2), ?_⟩
      have hp2_lt : p2 < p2 ^ a2 := by
        calc p2 < p2 * p2 := by nlinarith [hp2_p.two_le]
          _ = p2 ^ 2 := by ring
          _ ≤ p2 ^ a2 := Nat.pow_le_pow_right hp2_p.pos ha2_ge2
      exact Nat.mul_lt_mul_of_pos_left hp2_lt (by
        have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 13) e13
        have h3 := pow_pos (by decide : 0 < 23) e23; have h4 := pow_pos (by decide : 0 < 37) e37
        have h5 := pow_pos (by decide : 0 < 43) e43; have h6 := pow_pos hp1_p.pos a1; positivity)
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
      · simp; decide
      · exact hp1_p
      · exact hp2_p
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
        4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
          sigmaPE p1 a1 * (p2 + 1) := by
      have h := sum_divisors_eq_prod_sigmaPE ml hm_pr hm_pw
      dsimp only [m]; rw [h]; dsimp only [ml]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3 : sigmaPE 3 1 = 4 := by decide
      have h2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
      rw [h3, h2]; ring
    rw [hm_sig, hm_eq] at hm_div; linarith

private lemma refute_delta_2_10
    {e5 e13 e23 e37 e43 p1 a1 p2 a2 n Δ : ℕ}
    (he5_lo : 2 ≤ e5) (he13_lo : 1 ≤ e13) (he23_lo : 1 ≤ e23) (he37_lo : 1 ≤ e37) (he43_lo : 1 ≤ e43)
    (hp1_lo : 47 ≤ p1) (hp1_lt : p1 < 291) (hp12 : p1 + 2 ≤ p2)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp2_odd : Odd p2)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2)
    (hn_lt : n < LIMIT)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hsig_add : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hΔ : Δ = 2 ∨ Δ = 10)
    (hPrim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have h3_n : 3 ∣ n := by rw [hn_eq]; exact ⟨5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2, by ring⟩
  have h5_n : 5 ∣ n := by
    have : 5 ∣ 5 ^ e5 := dvd_pow_self 5 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) he5_lo))
    rw [hn_eq]; rcases this with ⟨q, hq⟩; exact ⟨3 * q * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2, by rw [hq]; ring⟩
  have h13_n : 13 ∣ n := by
    have : 13 ∣ 13 ^ e13 := dvd_pow_self 13 (Nat.ne_of_gt he13_lo)
    rw [hn_eq]; rcases this with ⟨q, hq⟩; exact ⟨3 * 5 ^ e5 * q * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2, by rw [hq]; ring⟩
  have h23_n : 23 ∣ n := by
    have : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (Nat.ne_of_gt he23_lo)
    rw [hn_eq]; rcases this with ⟨q, hq⟩; exact ⟨3 * 5 ^ e5 * 13 ^ e13 * q * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2, by rw [hq]; ring⟩
  have h37_n : 37 ∣ n := by
    have : 37 ∣ 37 ^ e37 := dvd_pow_self 37 (Nat.ne_of_gt he37_lo)
    rw [hn_eq]; rcases this with ⟨q, hq⟩; exact ⟨3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * q * 43 ^ e43 * p1 ^ a1 * p2 ^ a2, by rw [hq]; ring⟩
  have h43_n : 43 ∣ n := by
    have : 43 ∣ 43 ^ e43 := dvd_pow_self 43 (Nat.ne_of_gt he43_lo)
    rw [hn_eq]; rcases this with ⟨q, hq⟩; exact ⟨3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * q * p1 ^ a1 * p2 ^ a2, by rw [hq]; ring⟩
  have hn3 : ¬ (3 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h3_n (by rcases hΔ with rfl | rfl <;> decide) hsig_add
  have hn13 : ¬ (13 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h13_n (by rcases hΔ with rfl | rfl <;> decide) hsig_add
  have hn23 : ¬ (23 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h23_n (by rcases hΔ with rfl | rfl <;> decide) hsig_add
  have hn37 : ¬ (37 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h37_n (by rcases hΔ with rfl | rfl <;> decide) hsig_add
  have hn43 : ¬ (43 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h43_n (by rcases hΔ with rfl | rfl <;> decide) hsig_add
  have hndvd_fac : ∀ {x : ℕ}, x ∣ ∑ d ∈ n.divisors, d →
      x % 3 ≠ 0 ∧ x % 13 ≠ 0 ∧ x % 23 ≠ 0 ∧ x % 37 ≠ 0 ∧ x % 43 ≠ 0 := fun hx =>
    ⟨fun h => hn3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx),
     fun h => hn13 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx),
     fun h => hn23 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx),
     fun h => hn37 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx),
     fun h => hn43 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx)⟩
  have hd_5 : sigmaPE 5 e5 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨4 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
  have hd_13 : sigmaPE 13 e13 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨4 * sigmaPE 5 e5 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
  have hd_23 : sigmaPE 23 e23 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
  have hd_37 : sigmaPE 37 e37 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 43 e43 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
  have hd_43 : sigmaPE 43 e43 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
  have hd_1 : sigmaPE p1 a1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p2 a2, by ring⟩
  have hd_2 : sigmaPE p2 a2 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1, by ring⟩
  have hp1_pow : 47 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have hp12_49 : 49 ≤ p2 := le_trans (Nat.add_le_add_right hp1_lo 2) hp12
  have hp12_53 : 53 ≤ p2 := prime_gap_53 hp2_p hp12_49
  have hp2_pow53 : 53 ≤ p2 ^ a2 := le_trans hp12_53 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have hm2_a1 : a2 = 1 → p2 % 3 ≠ 2 ∧ p2 % 13 ≠ 12 ∧ p2 % 23 ≠ 22 ∧ p2 % 37 ≠ 36 ∧ p2 % 43 ≠ 42 ∧
      (Δ = 2 → p2 % 5 ≠ 4) := by
    intro ha2_1
    have hd2_1 := ha2_1 ▸ hd_2
    have hsp : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    rw [hsp] at hd2_1
    have hm := hndvd_fac hd2_1
    refine ⟨fun h => hm.1 (by rw [Nat.add_mod, h]), fun h => hm.2.1 (by rw [Nat.add_mod, h]),
      fun h => hm.2.2.1 (by rw [Nat.add_mod, h]), fun h => hm.2.2.2.1 (by rw [Nat.add_mod, h]),
      fun h => hm.2.2.2.2 (by rw [Nat.add_mod, h]), ?_⟩
    intro hΔ2
    have hn5 : ¬ (5 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h5_n (by subst hΔ2; decide) hsig_add
    have h5nd : ¬ (5 ∣ p2 + 1) := fun h => hn5 (dvd_trans h hd2_1)
    intro h
    exact h5nd (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h]))
  have hc5 := checkSlot_sound (by decide : 0 < 5) 18 2 25 31 3 4 (by decide) (by decide) checkE5_ok he5_lo
    (show 13 * 23 * 37 * 43 * 47 * 53 ≤ 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 13) he13_lo)
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he23_lo))
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he37_lo))
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo))
        hp1_pow) hp2_pow53)
    (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring) (hndvd_fac hd_5)
  have hc13 := checkSlot_sound (by decide : 0 < 13) 18 1 13 14 (3 * 5 ^ e5) (4 * sigmaPE 5 e5) rfl (by decide)
    (show checkSlot 13 (23 * 37 * 43 * 47 * 53) checkE23 (3 * 5 ^ e5) (4 * sigmaPE 5 e5) 13 14 18 = true from hc5) he13_lo
    (show 23 * 37 * 43 * 47 * 53 ≤ 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 23) he23_lo)
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he37_lo))
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo))
        hp1_pow) hp2_pow53)
    (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring) (hndvd_fac hd_13)
  have hc23 := checkSlot_sound (by decide : 0 < 23) 18 1 23 24
    (3 * 5 ^ e5 * 13 ^ e13) (4 * sigmaPE 5 e5 * sigmaPE 13 e13) rfl (by decide)
    (show checkSlot 23 (37 * 43 * 47 * 53) checkE37 (3 * 5 ^ e5 * 13 ^ e13) (4 * sigmaPE 5 e5 * sigmaPE 13 e13) 23 24 18 = true from hc13) he23_lo
    (show 37 * 43 * 47 * 53 ≤ 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 37) he37_lo)
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo))
        hp1_pow) hp2_pow53)
    (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring) (hndvd_fac hd_23)
  have hc37 := checkSlot_sound (by decide : 0 < 37) 18 1 37 38
    (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23) (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23) rfl (by decide)
    (show checkSlot 37 (43 * 47 * 53) checkE43 (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23) (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23) 37 38 18 = true from hc23) he37_lo
    (show 43 * 47 * 53 ≤ 43 ^ e43 * p1 ^ a1 * p2 ^ a2 by
      exact Nat.mul_le_mul (Nat.mul_le_mul
        (by simpa using Nat.pow_le_pow_right (by decide : 0 < 43) he43_lo)
        hp1_pow) hp2_pow53)
    (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring) (hndvd_fac hd_37)
  have hc43 := checkSlot_sound (by decide : 0 < 43) 18 1 43 44
    (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37)
    (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37) rfl (by decide)
    (show checkSlot 43 (47 * 53) (fun m s => checkP1 m s primes291) (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37)
      (4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37) 43 44 18 = true from hc37) he43_lo
    (show 47 * 53 ≤ p1 ^ a1 * p2 ^ a2 from Nat.mul_le_mul hp1_pow hp2_pow53)
    (by rw [hn_eq] at hn_lt; convert hn_lt using 1; ring) (hndvd_fac hd_43)
  have hdef_pair := m1_and_m1p2_deficient hp1_p hp2_p hp1_lo hp12 ha2 hn_eq hPrim
  have hm1 := mem_primes291 hp1_p hp1_lo hp1_lt
  have hs0_pos : 0 < 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 := by
    have h1 := sigmaPE_pos 5 e5; have h2 := sigmaPE_pos 13 e13; have h3 := sigmaPE_pos 23 e23
    have h4 := sigmaPE_pos 37 e37; have h5 := sigmaPE_pos 43 e43; positivity
  exact checkP1_sound hs0_pos primes291 primes291_asc primes291_ge2 hc43
    hm1 hp1_lt ha1 (hndvd_fac hd_1) hdef_pair.1 hdef_pair.2 hp12 hp2_p.two_le (Nat.odd_iff.mp hp2_odd) ha2
    (by rw [hn_eq] at hn_lt; exact hn_lt)
    (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
    hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm2_a1

lemma box : Closes [(3, 1, true), (5, 2, false), (13, 1, false), (23, 1, false), (37, 1, false), (43, 1, false)] 45 2 (10 ^ 21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p23', e23⟩, xs4, h23, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p37', e37⟩, xs5, h37, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p43', e43⟩, xs6, h43, hxs6, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs6 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, he5_lo, _⟩
  rcases h13 with ⟨_, rfl, he13_lo, _⟩
  rcases h23 with ⟨_, rfl, he23_lo, _⟩
  rcases h37 with ⟨_, rfl, he37_lo, _⟩
  rcases h43 with ⟨_, rfl, he43_lo, _⟩
  change 2 ≤ e5 at he5_lo
  change 1 ≤ e13 at he13_lo
  change 1 ≤ e23 at he23_lo
  change 1 ≤ e37 at he37_lo
  change 1 ≤ e43 at he43_lo
  have he3 : e3 = 1 := (he3_eq rfl).symm
  subst he3
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | _⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_ge45, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos, _⟩
  have hp1_lo : 47 ≤ p1 := prime_gap_47 hp1_p hp1_ge45
  have hp2_lo : 53 ≤ p2 := prime_gap_53 hp2_p (by omega)
  have hn_eq : n = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3 : sigmaPE 3 1 = 4 := by decide
    rw [h3]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 13) e13
    have h3 := pow_pos (by decide : 0 < 23) e23; have h4 := pow_pos (by decide : 0 < 37) e37
    have h5 := pow_pos (by decide : 0 < 43) e43
    have h6 := pow_pos hp1_p.pos a1; have h7 := pow_pos hp2_p.pos a2; positivity
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact (((((((by decide : Odd 3).mul (Odd.pow (by decide : Odd 5))).mul
      (Odd.pow (by decide : Odd 13))).mul (Odd.pow (by decide : Odd 23))).mul
      (Odd.pow (by decide : Odd 37))).mul (Odd.pow (by decide : Odd 43))).mul
      (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2) <
      4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
        sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 291 := p1_lt_291 hp12 hAb_raw
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n with hΔ_def
  have hsig_add : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 36 ≤ Δ
    · set d0 := 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 with hd0_def
      obtain ⟨A0, hA0_sub, U0, hU0_rat, hA0_cov⟩ := lift_prefix e5 e13 e23 e37 e43 he5_lo he13_lo he23_lo he37_lo he43_lo
      have hd0_pos : 0 < d0 := by
        rw [hd0_def]; have h1 := pow_pos (by decide : 0 < 5) e5; have h2 := pow_pos (by decide : 0 < 13) e13
        have h3 := pow_pos (by decide : 0 < 23) e23; have h4 := pow_pos (by decide : 0 < 37) e37
        have h5 := pow_pos (by decide : 0 < 43) e43; positivity
      have hd0_ge : 35678175 ≤ d0 := by
        rw [hd0_def]
        calc 35678175 = 3 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1 * 37 ^ 1 * 43 ^ 1 := by decide
          _ ≤ 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3
              (Nat.pow_le_pow_right (by decide) he5_lo)) (Nat.pow_le_pow_right (by decide) he13_lo))
              (Nat.pow_le_pow_right (by decide) he23_lo)) (Nat.pow_le_pow_right (by decide) he37_lo))
              (Nat.pow_le_pow_right (by decide) he43_lo)
      have hndvd_d0 : ∀ p, p.Prime → 47 ≤ p → ¬ p ∣ d0 := by
        intro p hp hpg hd
        rw [hd0_def] at hd
        rcases hp.dvd_mul.mp hd with h1 | h43
        · rcases hp.dvd_mul.mp h1 with h2 | h37
          · rcases hp.dvd_mul.mp h2 with h3 | h23
            · rcases hp.dvd_mul.mp h3 with h4 | h13
              · rcases hp.dvd_mul.mp h4 with h3p | h5
                · have := Nat.le_of_dvd (by decide) h3p; omega
                · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5); omega
              · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h13); omega
            · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h23); omega
          · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h37); omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h43); omega
      have hU0_ge : 33894267 ≤ U0 := by omega
      have hst1 : 36 * (p1 + 1) ≤ U0 + 1 := by omega
      obtain ⟨A1, hA1_sub, hA1_cov⟩ := covers1_mul_prime_pow hA0_sub hd0_pos hp1_p (hndvd_d0 p1 hp1_p hp1_lo)
        hst1 hA0_cov a1 ha1_pos
      set m1 := d0 * p1 ^ a1 with hm1_def
      set U1 := U0 * p1 ^ a1 with hU1_def
      have hm1_pos : 0 < m1 := Nat.mul_pos hd0_pos (pow_pos hp1_p.pos a1)
      have hU1_rat : 95 * m1 ≤ 100 * U1 := by
        rw [hm1_def, hU1_def]
        calc 95 * (d0 * p1 ^ a1) = (95 * d0) * p1 ^ a1 := by ring
          _ ≤ (100 * U0) * p1 ^ a1 := Nat.mul_le_mul_right _ hU0_rat
          _ = 100 * (U0 * p1 ^ a1) := by ring
      have hnd2 : ¬ p2 ∣ m1 := by
        intro h; rcases hp2_p.dvd_mul.mp h with h0 | h1
        · exact hndvd_d0 p2 hp2_p (by omega) h0
        · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow h1); omega
      have hm1_ge : 1676874225 ≤ m1 := by
        have hp1_1 : 47 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
        calc 1676874225 = 35678175 * 47 := by decide
          _ ≤ d0 * p1 ^ a1 := Nat.mul_le_mul hd0_ge hp1_1
      have hU1_ge : 1593030514 ≤ U1 := by omega
      by_cases hstep2 : 36 * (p2 + 1) ≤ U1 + 1
      · obtain ⟨A2, hA2_sub, hA2_cov⟩ := covers1_mul_prime_pow hA1_sub hm1_pos hp2_p hnd2 hstep2 hA1_cov a2 ha2_pos
        have hn_m1 : n = m1 * p2 ^ a2 := by rw [hn_eq, hm1_def, hd0_def]
        have hU2_rat : 95 * n ≤ 100 * (U1 * p2 ^ a2) := by
          rw [hn_m1]
          calc 95 * (m1 * p2 ^ a2) = (95 * m1) * p2 ^ a2 := by ring
            _ ≤ (100 * U1) * p2 ^ a2 := Nat.mul_le_mul_right _ hU1_rat
            _ = 100 * (U1 * p2 ^ a2) := by ring
        have hsig_207 : 100 * (∑ d ∈ n.divisors, d) < 207 * n := by
          rw [hsig_eq, hn_eq]; exact sigma_lt_207_100 hp1_lo hp2_lo
        have hDel_le : Δ ≤ U1 * p2 ^ a2 := by omega
        obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_le
        exact ⟨T, hT.trans (by rwa [← hn_m1] at hA2_sub), hs⟩
      · -- Large p2 fallback: p2 > U1 / 36 => a2 = 1 and sigma(m1) even
        have hp2_big : 44250847 ≤ p2 := by omega
        have ha2_one : a2 = 1 := by
          by_contra hne
          have ha2_2 : 2 ≤ a2 := by omega
          have hsq : 44250847 ^ 2 ≤ p2 ^ a2 :=
            (Nat.pow_le_pow_left hp2_big 2).trans (Nat.pow_le_pow_right hp2_p.pos ha2_2)
          have hle : 1676874225 * 44250847 ^ 2 ≤ n := by
            have : n = m1 * p2 ^ a2 := by rw [hn_eq, hm1_def, hd0_def]
            rw [this]; exact Nat.mul_le_mul hm1_ge hsq
          have hcap : LIMIT ≤ 1676874225 * 44250847 ^ 2 := by norm_num [LIMIT]
          exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
        have hn_m1p2 : n = m1 * p2 := by rw [hn_eq, hm1_def, hd0_def, ha2_one, pow_one]
        have hA1_n : A1 ⊆ n.properDivisors := fun x hx => by
          have hm := Nat.mem_properDivisors.mp (hA1_sub hx)
          rw [Nat.mem_properDivisors, hn_m1p2]
          exact ⟨dvd_mul_of_dvd_left hm.1 p2, lt_of_lt_of_le hm.2 (Nat.le_mul_of_pos_right m1 hp2_p.pos)⟩
        by_cases hΔ_U1 : Δ ≤ U1
        · obtain ⟨T, hT, hs⟩ := hA1_cov Δ hDel_big hΔ_U1
          exact ⟨T, hT.trans hA1_n, hs⟩
        · have hΔ_gt_U1 : U1 < Δ := Nat.lt_of_not_ge hΔ_U1
          have hdef_pair := m1_and_m1p2_deficient hp1_p hp2_p hp1_lo hp12 ha2_pos hn_eq hPrim
          have hsig_m1_eq : ∑ d ∈ m1.divisors, d =
              4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
                sigmaPE p1 a1 := by
            let ml : List (ℕ × ℕ) := [(3, 1), (5, e5), (13, e13), (23, e23), (37, e37), (43, e43), (p1, a1)]
            have hm_eq' : m1 = (ml.map fun ((p, k) : ℕ × ℕ) => p ^ k).prod := by
              rw [hm1_def, hd0_def]; dsimp only [ml]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
            have hm_pr : ∀ x ∈ ml, x.1.Prime := by
              intro x hx; simp only [ml, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp; decide
              · simp; decide
              · simp; decide
              · simp; decide
              · simp; decide
              · simp; decide
              · exact hp1_p
            have hm_pw : ml.Pairwise (fun x y => x.1 < y.1) := by
              simp only [ml, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
                      ⟨by omega, by omega, by omega, by omega, by omega⟩,
                      ⟨by omega, by omega, by omega, by omega⟩,
                      ⟨by omega, by omega, by omega⟩,
                      ⟨by omega, by omega⟩,
                      by omega,
                      ⟨fun _ h => False.elim h, List.Pairwise.nil⟩⟩
            have h := sum_divisors_eq_prod_sigmaPE ml hm_pr hm_pw
            rw [← hm_eq'] at h; rw [h]; dsimp only [ml]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
            have h3 : sigmaPE 3 1 = 4 := by decide
            rw [h3]; ring
          have hm1_eq' : m1 = 3 * 5 ^ e5 * 13 ^ e13 * 23 ^ e23 * 37 ^ e37 * 43 ^ e43 * p1 ^ a1 := by
            rw [hm1_def, hd0_def]
          have hsig_m1_lt : ∑ d ∈ m1.divisors, d < 2 * m1 := by
            rw [hsig_m1_eq, hm1_eq']; exact hdef_pair.1
          have hsig_m1_even : (∑ d ∈ m1.divisors, d) % 2 = 0 := by
            rw [hsig_m1_eq]
            have : 2 ∣ 4 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1 :=
              ⟨2 * sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 * sigmaPE p1 a1, by ring⟩
            exact Nat.mod_eq_zero_of_dvd this
          have hD_ge2 : 2 ≤ 2 * m1 - ∑ d ∈ m1.divisors, d := by omega
          have hsig_n_m1p2 : ∑ d ∈ n.divisors, d = (∑ d ∈ m1.divisors, d) * (p2 + 1) := by
            rw [hsig_eq, hsig_m1_eq, ha2_one, show sigmaPE p2 1 = p2 + 1 by simp [sigmaPE]; ring]
          have hΔ_lin : Δ + (2 * m1 - ∑ d ∈ m1.divisors, d) * p2 = ∑ d ∈ m1.divisors, d := by
            have h1 : 2 * n = 2 * m1 * p2 := by rw [hn_m1p2]; ring
            have h3 : (2 * m1 - ∑ d ∈ m1.divisors, d) * p2 = 2 * m1 * p2 - (∑ d ∈ m1.divisors, d) * p2 :=
              Nat.sub_mul _ _ _
            have h4 : (∑ d ∈ m1.divisors, d) * p2 ≤ 2 * m1 * p2 := Nat.mul_le_mul_right p2 (le_of_lt hsig_m1_lt)
            have h5 : (∑ d ∈ m1.divisors, d) * (p2 + 1) = (∑ d ∈ m1.divisors, d) * p2 + ∑ d ∈ m1.divisors, d := by ring
            omega
          have hΔ_ub : Δ + 2 * p2 < 2 * m1 := by
            have : 2 * p2 ≤ (2 * m1 - ∑ d ∈ m1.divisors, d) * p2 := Nat.mul_le_mul_right p2 hD_ge2
            omega
          have hp2_ndvd_A1 : ∀ x ∈ A1, ¬ p2 ∣ x := fun x hx hpx =>
            hnd2 (dvd_trans hpx (Nat.mem_properDivisors.mp (hA1_sub hx)).1)
          by_cases h2p2 : 2 * p2 + 36 ≤ U1
          · obtain ⟨AM0, hAM0_sub, hAM0_cov, hAM0_sm⟩ := baseM0_covers
            have hM0_dvd_m1 : 35678175 ∣ m1 := by
              rw [hm1_def, hd0_def]
              have h5 : 5 ^ 2 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5_lo
              have h13 : 13 ^ 1 ∣ 13 ^ e13 := Nat.pow_dvd_pow 13 he13_lo
              have h23 : 23 ^ 1 ∣ 23 ^ e23 := Nat.pow_dvd_pow 23 he23_lo
              have h37 : 37 ^ 1 ∣ 37 ^ e37 := Nat.pow_dvd_pow 37 he37_lo
              have h43 : 43 ^ 1 ∣ 43 ^ e43 := Nat.pow_dvd_pow 43 he43_lo
              have hm : 35678175 = 3 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1 * 37 ^ 1 * 43 ^ 1 := by decide
              rw [hm]
              exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
                (Nat.mul_dvd_mul_left 3 h5) h13) h23) h37) h43) _
            have hm0_cov_le76 : ∀ k ≤ 76, k ≠ 2 → k ≠ 7 → k ≠ 10 → k ≠ 11 → k ≠ 12 → k ≠ 35 →
                ∃ t ⊆ AM0, ∑ d ∈ t, d = k := by
              intro k hk h2 h7 h10 h11 h12 h35
              by_cases hk36 : k < 36
              · exact hAM0_sm k hk36 h2 h7 h10 h11 h12 h35
              · exact hAM0_cov k (by omega) (by omega)
            have hp2_mul_sub : ∀ t ⊆ AM0, t.image (· * p2) ⊆ n.properDivisors := by
              intro t ht x hx
              rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
              have hy_div := Nat.mem_properDivisors.mp (hAM0_sub (ht hy))
              rw [Nat.mem_properDivisors, hn_m1p2]
              exact ⟨mul_dvd_mul (dvd_trans hy_div.1 hM0_dvd_m1) dvd_rfl,
                Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hy_div.2 (Nat.le_of_dvd hm1_pos hM0_dvd_m1)) hp2_p.pos⟩
            have hA1_ndvd_p2 : ∀ x ∈ A1, p2 ∣ x → False := hp2_ndvd_A1
            set q := (Δ - 36) / p2
            have hq_mul_le : q * p2 ≤ Δ - 36 := Nat.div_mul_le_self (Δ - 36) p2
            have hq_mul_gt : Δ - 36 < (q + 1) * p2 := by
              have hlt := Nat.lt_div_mul_add (a := Δ - 36) (b := p2) hp2_p.pos
              have : (q + 1) * p2 = q * p2 + p2 := by ring
              rw [this]; exact hlt
            by_cases h4p2 : 4 * p2 + 36 ≤ U1
            · have hq_le76 : q ≤ 76 := by
                have h95 : 95 * (Δ - 36) < 77 * (95 * p2) := by omega
                have hmul : q * (95 * p2) < 77 * (95 * p2) := by
                  calc q * (95 * p2) = 95 * (q * p2) := by ring
                    _ ≤ 95 * (Δ - 36) := Nat.mul_le_mul_left 95 hq_mul_le
                    _ < 77 * (95 * p2) := h95
                exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)
              set k := if q = 10 ∨ q = 11 ∨ q = 12 then 9 else if q = 2 ∨ q = 7 ∨ q = 35 then q - 1 else q
              have hk_le : k ≤ 76 := by
                by_cases hA : q = 10 ∨ q = 11 ∨ q = 12 <;> by_cases hB : q = 2 ∨ q = 7 ∨ q = 35 <;>
                  simp only [k, hA, hB, ↓reduceIte] <;> omega
              have hk_ne : k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 35 := by
                by_cases hA : q = 10 ∨ q = 11 ∨ q = 12 <;> by_cases hB : q = 2 ∨ q = 7 ∨ q = 35 <;>
                  simp only [k, hA, hB, ↓reduceIte] <;> omega
              have hk_lo : k ≤ q := by
                by_cases hA : q = 10 ∨ q = 11 ∨ q = 12 <;> by_cases hB : q = 2 ∨ q = 7 ∨ q = 35 <;>
                  simp only [k, hA, hB, ↓reduceIte] <;> omega
              have hk_hi : q ≤ k + 3 := by
                by_cases hA : q = 10 ∨ q = 11 ∨ q = 12 <;> by_cases hB : q = 2 ∨ q = 7 ∨ q = 35 <;>
                  simp only [k, hA, hB, ↓reduceIte] <;> omega
              have hk_mul_le : k * p2 ≤ Δ - 36 := le_trans (Nat.mul_le_mul_right p2 hk_lo) hq_mul_le
              have hrem_lo : 36 ≤ Δ - k * p2 := by omega
              have hrem_hi : Δ - k * p2 ≤ U1 := by
                have : (q + 1) * p2 ≤ (k + 4) * p2 := Nat.mul_le_mul_right p2 (by omega)
                have : (k + 4) * p2 = k * p2 + 4 * p2 := by ring
                omega
              obtain ⟨t, htM0, htsum⟩ := hm0_cov_le76 k hk_le hk_ne.1 hk_ne.2.1 hk_ne.2.2.1 hk_ne.2.2.2.1 hk_ne.2.2.2.2.1 hk_ne.2.2.2.2.2
              obtain ⟨s, hs1, hssum⟩ := hA1_cov (Δ - k * p2) hrem_lo hrem_hi
              set tp := t.image (· * p2)
              have hdisj : Disjoint s tp := by
                rw [Finset.disjoint_left]
                intro x hxs hxtp
                rcases Finset.mem_image.mp hxtp with ⟨y, _, rfl⟩
                exact hA1_ndvd_p2 (y * p2) (hs1 hxs) (dvd_mul_left p2 y)
              refine ⟨s ∪ tp, Finset.union_subset (hs1.trans hA1_n) (hp2_mul_sub t htM0), ?_⟩
              rw [Finset.sum_union hdisj, hssum, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp2_p.pos h),
                ← Finset.sum_mul, htsum]
              omega
            · have hq_le8 : q ≤ 8 := by
                have h95 : 95 * (Δ - 36) < 9 * (95 * p2) := by omega
                have hmul : q * (95 * p2) < 9 * (95 * p2) := by
                  calc q * (95 * p2) = 95 * (q * p2) := by ring
                    _ ≤ 95 * (Δ - 36) := Nat.mul_le_mul_left 95 hq_mul_le
                    _ < 9 * (95 * p2) := h95
                exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)
              set k := if q = 2 ∨ q = 7 then q - 1 else q
              have hk_le : k ≤ 76 := by by_cases hA : q = 2 ∨ q = 7 <;> simp only [k, hA, ↓reduceIte] <;> omega
              have hk_ne : k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 35 := by
                by_cases hA : q = 2 ∨ q = 7 <;> simp only [k, hA, ↓reduceIte] <;> omega
              have hk_lo : k ≤ q := by by_cases hA : q = 2 ∨ q = 7 <;> simp only [k, hA, ↓reduceIte] <;> omega
              have hk_hi : q ≤ k + 1 := by by_cases hA : q = 2 ∨ q = 7 <;> simp only [k, hA, ↓reduceIte] <;> omega
              have hk_mul_le : k * p2 ≤ Δ - 36 := le_trans (Nat.mul_le_mul_right p2 hk_lo) hq_mul_le
              have hrem_lo : 36 ≤ Δ - k * p2 := by omega
              have hrem_hi : Δ - k * p2 ≤ U1 := by
                have : (q + 1) * p2 ≤ (k + 2) * p2 := Nat.mul_le_mul_right p2 (by omega)
                have : (k + 2) * p2 = k * p2 + 2 * p2 := by ring
                omega
              obtain ⟨t, htM0, htsum⟩ := hm0_cov_le76 k hk_le hk_ne.1 hk_ne.2.1 hk_ne.2.2.1 hk_ne.2.2.2.1 hk_ne.2.2.2.2.1 hk_ne.2.2.2.2.2
              obtain ⟨s, hs1, hssum⟩ := hA1_cov (Δ - k * p2) hrem_lo hrem_hi
              set tp := t.image (· * p2)
              have hdisj : Disjoint s tp := by
                rw [Finset.disjoint_left]
                intro x hxs hxtp
                rcases Finset.mem_image.mp hxtp with ⟨y, _, rfl⟩
                exact hA1_ndvd_p2 (y * p2) (hs1 hxs) (dvd_mul_left p2 y)
              refine ⟨s ∪ tp, Finset.union_subset (hs1.trans hA1_n) (hp2_mul_sub t htM0), ?_⟩
              rw [Finset.sum_union hdisj, hssum, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp2_p.pos h),
                ← Finset.sum_mul, htsum]
              omega
          · -- Subcase U1 < 2 * p2 + 36: single divisor p2 puts Δ - p2 into [36, U1]
            have h2p2_gt : U1 < 2 * p2 + 36 := Nat.lt_of_not_ge h2p2
            have hrem_lo : 36 ≤ Δ - p2 := by omega
            have hrem_hi : Δ - p2 ≤ U1 := by omega
            obtain ⟨s, hs1, hssum⟩ := hA1_cov (Δ - p2) hrem_lo hrem_hi
            have hp2_notin : p2 ∉ s := fun hmem => hp2_ndvd_A1 p2 (hs1 hmem) dvd_rfl
            have hp2_mem_n : p2 ∈ n.properDivisors := by
              rw [Nat.mem_properDivisors, hn_m1p2]
              exact ⟨dvd_mul_left p2 m1, lt_mul_of_one_lt_left hp2_p.pos (by omega : 1 < m1)⟩
            refine ⟨insert p2 s, Finset.insert_subset_iff.mpr ⟨hp2_mem_n, hs1.trans hA1_n⟩, ?_⟩
            rw [Finset.sum_insert hp2_notin, hssum]; omega
    · -- Small Delta < 36: 4 | sigma(n) => Delta % 4 = 2 => Delta in (2, 10) or baseM0_covers
      have hsig_div4 : 4 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsig_eq]
        exact ⟨sigmaPE 5 e5 * sigmaPE 13 e13 * sigmaPE 23 e23 * sigmaPE 37 e37 * sigmaPE 43 e43 *
          sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
      have hΔ_mod4 : Δ % 4 = 2 := by
        rcases hsig_div4 with ⟨w, hw⟩
        rcases hn_odd with ⟨u, hu⟩
        omega
      by_cases h2_10 : Δ = 2 ∨ Δ = 10
      · exact False.elim (refute_delta_2_10 he5_lo he13_lo he23_lo he37_lo he43_lo hp1_lo hp1_lt hp12
          hp1_p hp2_p hp2_odd ha1_pos ha2_pos hn_eq hsig_eq hn_lt hAb_div hsig_add h2_10 hPrim)
      · obtain ⟨A0, hA0_sub, _, hA0_small⟩ := baseM0_covers
        obtain ⟨T, hT, hs⟩ := hA0_small Δ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        have hM0_dvd : 35678175 ∣ n := by
          rw [hn_eq]
          have hm : 35678175 = 3 * 5 ^ 2 * 13 ^ 1 * 23 ^ 1 * 37 ^ 1 * 43 ^ 1 := by decide
          rw [hm]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
            (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 5 he5_lo)) (Nat.pow_dvd_pow 13 he13_lo))
            (Nat.pow_dvd_pow 23 he23_lo)) (Nat.pow_dvd_pow 37 he37_lo)) (Nat.pow_dvd_pow 43 he43_lo)) _) _
        have hM0_le : 35678175 ≤ n := Nat.le_of_dvd hn_pos hM0_dvd
        have hA0_n : A0 ⊆ n.properDivisors := fun d hd => by
          have hm := Nat.mem_properDivisors.mp (hA0_sub hd)
          rw [Nat.mem_properDivisors]
          exact ⟨dvd_trans hm.1 hM0_dvd, lt_of_lt_of_le hm.2 hM0_le⟩
        exact ⟨T, hT.trans hA0_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Box37

end Erdos470Boxes37H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 :=
  Erdos470Boxes37H3.Box37.box
