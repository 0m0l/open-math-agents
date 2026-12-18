import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.
Single bounded closes clause [(3, 2, true), (5, 2, false), (29, 2, true)] 45 5 (10^21).
Base M0 = 3^2 * 5^2 * 29^2 = 189225 has 26 proper divisors covering [37, 161751] (ratio > 0.85) and all small targets < 37 except {2, 7, 11, 22, 36}.
Lifts one-sided coverage [37, U] (preserving 85 * M <= 100 * U) across arbitrary e5 >= 2 via seq5,
then across all 5 coprime prime powers p1^a1..p5^a5 via covers1_mul_prime_pow (since p5 < 10^9 and 37*(p5+1) <= U4+1), closing all Delta >= 37 using 100 * sigma(n) < 205 * n.
Eliminates odd Delta in {7, 11} and Delta = 36 directly by size (> 10^21 from parity constraints on sigma(n)),
and Delta in {2, 22} via mod 3/5/29 constraints, primitive abundance (hPrim on m4 and m4*p5), and 5 e5-split sentinel certificates (1742 nodes).
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.lean (via repo)
-/

namespace Erdos470Boxes29H2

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

namespace Box29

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

-- Base M0 = 3^2 * 5^2 * 29^2 = 189225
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
  (mulPowAsc 29 (mulPowAsc 5 [1, 3, 9] 2) 2).filter (fun d => decide (d < 189225))

private def checkBaseM0 : Bool :=
  let ds := divsM0
  let lo := ds.filter (fun d => decide (d ≤ 1000))
  let hi := ds.filter (fun d => !decide (d ≤ 1000))
  let ivs := subsetSumIvs lo.reverse
  let U := lo.sum - 37
  ascB ds &&
  ds.all (fun d => decide (189225 % d = 0) && decide (d < 189225)) &&
  decide (37 ≤ U) &&
  ivs.any (fun iv => decide (iv.1 ≤ 37) && decide (U ≤ iv.2)) &&
  gapRun37 U 161751 hi &&
  (List.range 37).all (fun t =>
    decide (t = 2) || decide (t = 7) || decide (t = 11) || decide (t = 22) || decide (t = 36) ||
    ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private lemma baseM0_ok : checkBaseM0 = true := by decide +kernel

private def D5p : List ℕ := [1, 3, 9, 29, 87, 261, 841, 2523]
private def seq5 : List ℕ := [5, 15, 45, 145, 435, 1305, 4205, 7569, 12615]

private lemma seq5_props :
    seq5.Nodup ∧
    (∀ d ∈ D5p, d ∣ 7569 ∧ d < 7569) ∧
    (∀ x ∈ seq5, (∃ d ∈ D5p, x = 5 * d) ∨ x = 7569) ∧
    gapRunScaled 2 6433 32772 seq5 = true := by decide +kernel

private lemma baseM0_covers :
    ∃ A0 ⊆ (189225 : ℕ).properDivisors,
      Covers1 A0 161751 ∧
      (∀ t < 37, t ≠ 2 → t ≠ 7 → t ≠ 11 → t ≠ 22 → t ≠ 36 → ∃ T ⊆ A0, ∑ d ∈ T, d = t) := by
  have hck := baseM0_ok
  dsimp only [checkBaseM0] at hck
  set L0 := divsM0
  set lo := L0.filter (fun d => decide (d ≤ 1000))
  set hi := L0.filter (fun d => !decide (d ≤ 1000))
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
  have hcov_full := covers1_gapRun37 hi lo.toFinset U0 161751 hcov_lo hnd_hi hdisj_hi hgap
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
    ∃ A ⊆ (9 * 5 ^ e5 * 29 ^ 2).properDivisors, ∃ U,
      85 * (9 * 5 ^ e5 * 29 ^ 2) ≤ 100 * U ∧ Covers1 A U := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he5
  induction k with
  | zero =>
    obtain ⟨A0, hsub, hcov, _⟩ := baseM0_covers
    exact ⟨A0, hsub, 161751, by norm_num, hcov⟩
  | succ k ih =>
    obtain ⟨A, hA_sub, U, hU_rat, hA_cov⟩ := ih (by omega)
    set e := 2 + k
    set M := 9 * 5 ^ e * 29 ^ 2
    have hM_eq : M = 7569 * 5 ^ e := by dsimp only [M]; ring
    have h5e_ge : 25 ≤ 5 ^ e := by
      have : 5 ^ 2 ≤ 5 ^ e := Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
      omega
    have hU_lo : 6433 * 5 ^ e ≤ U := by rw [hM_eq] at hU_rat; omega
    have hcov_lo : Covers1 A (6433 * 5 ^ e) := covers1_mono hA_cov hU_lo
    set L := seq5.map (· * 5 ^ e)
    have hL_nd : L.Nodup := seq5_props.1.map (fun a b h => Nat.eq_of_mul_eq_mul_right (pow_pos (by decide) e) h)
    have hL_disj : ∀ x ∈ L, x ∉ A := by
      intro x hx hxA
      have hM_div := Nat.mem_properDivisors.mp (hA_sub hxA)
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases seq5_props.2.2.1 y hy with ⟨d, _, rfl⟩ | rfl
      · have h5pow : 5 ^ (e + 1) ∣ 5 * d * 5 ^ e := by
          rw [pow_succ']; exact ⟨d, by ring⟩
        have hdvdM : 5 ^ (e + 1) ∣ 7569 * 5 ^ e := by
          rw [← hM_eq]; exact dvd_trans h5pow hM_div.1
        have h5_7569 : 5 ∣ 7569 := by
          rw [pow_succ'] at hdvdM
          exact (Nat.mul_dvd_mul_iff_right (pow_pos (by decide : 0 < 5) e)).mp
            (show 5 * 5 ^ e ∣ 7569 * 5 ^ e from hdvdM)
        exact absurd h5_7569 (by decide)
      · rw [← hM_eq] at hM_div; exact lt_irrefl M hM_div.2
    have hgap := gapRun37_of_scaled 2 (5 ^ e) (by omega) seq5 6433 32772 seq5_props.2.2.2
    have hcov_new := covers1_gapRun37 L A (6433 * 5 ^ e) (32772 * 5 ^ e) hcov_lo hL_nd hL_disj hgap
    have hM5 : 9 * 5 ^ (2 + (k + 1)) * 29 ^ 2 = 5 * M := by
      dsimp only [M, e]; rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ]; ring
    refine ⟨A ∪ L.toFinset, ?_, 32772 * 5 ^ e, ?_, hcov_new⟩
    · intro x hx
      rw [hM5, Nat.mem_properDivisors]
      rcases Finset.mem_union.mp hx with hxA | hxL
      · have hm := Nat.mem_properDivisors.mp (hA_sub hxA)
        exact ⟨dvd_mul_of_dvd_right hm.1 5, lt_of_lt_of_le hm.2 (Nat.le_mul_of_pos_left M (by decide))⟩
      · rcases List.mem_map.mp (List.mem_toFinset.mp hxL) with ⟨y, hy, rfl⟩
        rcases seq5_props.2.2.1 y hy with ⟨d, hd, rfl⟩ | rfl
        · obtain ⟨hd_dvd, hd_lt⟩ := seq5_props.2.1 d hd
          refine ⟨?_, ?_⟩
          · rw [hM_eq]; calc 5 * d * 5 ^ e = 5 * (d * 5 ^ e) := by ring
              _ ∣ 5 * (7569 * 5 ^ e) := Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_right hd_dvd _)
          · rw [hM_eq]; calc 5 * d * 5 ^ e = 5 * (d * 5 ^ e) := by ring
              _ < 5 * (7569 * 5 ^ e) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hd_lt (pow_pos (by decide) e)) (by decide)
        · rw [hM_eq]
          exact ⟨dvd_mul_left _ 5, lt_mul_of_one_lt_left (Nat.mul_pos (by decide) (pow_pos (by decide) e)) (by decide)⟩
    · rw [hM5, hM_eq]; omega

-- Abundancy & prime-list helpers
private def primes210 : List ℕ := [47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

private lemma primes210_asc : ascB primes210 = true := by decide +kernel
private lemma primes210_lt : ∀ x ∈ primes210, x < 210 := by decide
private lemma primes210_ge2 : ∀ x ∈ primes210, 2 ≤ x := by decide

private lemma mem_primes210 {p : ℕ} (_hp : p.Prime) (hlo : 47 ≤ p) (hhi : p < 210) :
    p ∈ primes210 := by
  interval_cases p <;> simp_all [primes210] <;> norm_num at _hp

private lemma prime_gap_47 {p : ℕ} (hp : p.Prime) (h : 45 ≤ p) : 47 ≤ p := by
  by_contra hlt
  have : p = 45 ∨ p = 46 := by omega
  rcases this with rfl | rfl <;> exact absurd hp (by decide)

private lemma prime_gap_53 {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) : 53 ≤ p := by
  by_contra hlt
  interval_cases p <;> exact absurd hp (by decide)

private lemma prime_gap_59 {p : ℕ} (hp : p.Prime) (h : 55 ≤ p) : 59 ≤ p := by
  by_contra hlt
  interval_cases p <;> exact absurd hp (by decide)

private lemma prime_gap_61 {p : ℕ} (_hp : p.Prime) (h : 61 ≤ p) : 61 ≤ p := h

private lemma prime_gap_67 {p : ℕ} (hp : p.Prime) (h : 63 ≤ p) : 67 ≤ p := by
  by_contra hlt
  interval_cases p <;> exact absurd hp (by decide)

private lemma prod_lt_from_ab_5 {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 b1 b2 b3 b4 b5 : ℕ}
    (hb1 : 2 ≤ b1) (hp1 : b1 ≤ p1) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) (hp4 : b4 ≤ p4) (hp5 : b5 ≤ p5)
    (hb12 : b1 + 2 ≤ b2) (hb23 : b2 + 2 ≤ b3) (hb34 : b3 + 2 ≤ b4) (hb45 : b4 + 2 ≤ b5)
    (hcap : 13 * 5 * 871 * b1 * b2 * b3 * b4 * b5 ≤ 2 * 9 * 4 * 841 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) :
    ¬ (2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by
  intro hAb
  have h5 := sigmaPE_mul_sub_lt_of_le (p := 5) (b := 5) (by decide) le_rfl e5
  have h1 := sigmaPE_mul_sub_lt_of_le hb1 hp1 a1
  have h2 := sigmaPE_mul_sub_lt_of_le (by omega) hp2 a2
  have h3 := sigmaPE_mul_sub_lt_of_le (by omega) hp3 a3
  have h4 := sigmaPE_mul_sub_lt_of_le (by omega) hp4 a4
  have h6 := sigmaPE_mul_sub_lt_of_le (by omega) hp5 a5
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt h5 h1) h2) h3) h4) h6
  have hpos : 0 < 4 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1) := by
    have : 1 ≤ b1 - 1 := by omega
    have : 1 ≤ b2 - 1 := by omega
    have : 1 ≤ b3 - 1 := by omega
    have : 1 ≤ b4 - 1 := by omega
    have : 1 ≤ b5 - 1 := by omega
    positivity
  have hL : (13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) *
      (4 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) <
      (2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) *
      (4 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) := by
    calc (13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) *
          (4 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1))
        = (13 * 871) * (((((sigmaPE 5 e5 * 4 * (sigmaPE p1 a1 * (b1 - 1))) * (sigmaPE p2 a2 * (b2 - 1))) *
            (sigmaPE p3 a3 * (b3 - 1))) * (sigmaPE p4 a4 * (b4 - 1))) * (sigmaPE p5 a5 * (b5 - 1))) := by ring
      _ < (13 * 871) * (((((5 ^ e5 * 5 * (p1 ^ a1 * b1)) * (p2 ^ a2 * b2)) *
            (p3 ^ a3 * b3)) * (p4 ^ a4 * b4)) * (p5 ^ a5 * b5)) := by
          exact Nat.mul_lt_mul_of_pos_left hm (by decide)
      _ = (13 * 5 * 871 * b1 * b2 * b3 * b4 * b5) *
            (5 ^ e5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
      _ ≤ (2 * 9 * 4 * 841 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) *
            (5 ^ e5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := Nat.mul_le_mul_right _ hcap
      _ = (2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) *
            (4 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (b5 - 1)) := by ring
  exact absurd hL (not_lt.mpr (le_of_lt (Nat.mul_lt_mul_of_pos_right hAb hpos)))

private lemma p1_lt_71 {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hAb : 2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    p1 < 71 := by
  by_contra hge
  exact prod_lt_from_ab_5 (b1 := 71) (b2 := 73) (b3 := 75) (b4 := 77) (b5 := 79)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) hAb

private lemma p2_lt_87 {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 47 ≤ p1) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hAb : 2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    p2 < 87 := by
  by_contra hge
  exact prod_lt_from_ab_5 (b1 := 47) (b2 := 87) (b3 := 89) (b4 := 91) (b5 := 93)
    (by decide) hp1 (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) hAb

private lemma p3_lt_111 {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 47 ≤ p1) (hp2 : 53 ≤ p2) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hAb : 2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    p3 < 111 := by
  by_contra hge
  exact prod_lt_from_ab_5 (b1 := 47) (b2 := 53) (b3 := 111) (b4 := 113) (b5 := 115)
    (by decide) hp1 hp2 (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) hAb

private lemma p4_lt_210 {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 47 ≤ p1) (hp2 : 53 ≤ p2) (hp3 : 59 ≤ p3) (hp45 : p4 + 2 ≤ p5)
    (hAb : 2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    p4 < 210 := by
  by_contra hge
  exact prod_lt_from_ab_5 (b1 := 47) (b2 := 53) (b3 := 59) (b4 := 210) (b5 := 212)
    (by decide) hp1 hp2 hp3 (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) hAb

private lemma sigma_lt_205_100 {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 47 ≤ p1) (hp2 : 53 ≤ p2) (hp3 : 59 ≤ p3) (hp4 : 61 ≤ p4) (hp5 : 67 ≤ p5) :
    100 * (13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) <
      205 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have h5 := sigmaPE_mul_sub_lt_of_le (p := 5) (b := 5) (by decide) le_rfl e5
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p1) (b := 47) (by decide) hp1 a1
  have h2 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := 53) (by decide) hp2 a2
  have h3 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := 59) (by decide) hp3 a3
  have h4 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := 61) (by decide) hp4 a4
  have h6 := sigmaPE_mul_sub_lt_of_le (p := p5) (b := 67) (by decide) hp5 a5
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt h5 h1) h2) h3) h4) h6
  have hcap : 100 * 13 * 5 * 871 * 47 * 53 * 59 * 61 * 67 ≤ 205 * 9 * 4 * 841 * 46 * 52 * 58 * 60 * 66 := by
    norm_num
  have hL : (100 * (13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)) *
      (4 * 46 * 52 * 58 * 60 * 66) <
      (205 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) *
      (4 * 46 * 52 * 58 * 60 * 66) := by
    calc (100 * (13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)) *
          (4 * 46 * 52 * 58 * 60 * 66)
        = (100 * 13 * 871) * (((((sigmaPE 5 e5 * 4 * (sigmaPE p1 a1 * 46)) * (sigmaPE p2 a2 * 52)) *
            (sigmaPE p3 a3 * 58)) * (sigmaPE p4 a4 * 60)) * (sigmaPE p5 a5 * 66)) := by ring
      _ < (100 * 13 * 871) * (((((5 ^ e5 * 5 * (p1 ^ a1 * 47)) * (p2 ^ a2 * 53)) *
            (p3 ^ a3 * 59)) * (p4 ^ a4 * 61)) * (p5 ^ a5 * 67)) := by
          exact Nat.mul_lt_mul_of_pos_left hm (by decide)
      _ = (100 * 13 * 5 * 871 * 47 * 53 * 59 * 61 * 67) *
            (5 ^ e5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
      _ ≤ (205 * 9 * 4 * 841 * 46 * 52 * 58 * 60 * 66) *
            (5 ^ e5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := Nat.mul_le_mul_right _ hcap
      _ = (205 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) *
            (4 * 46 * 52 * 58 * 60 * 66) := by ring
  exact Nat.lt_of_mul_lt_mul_right hL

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

-- Delta in (2, 22) sentinel checker (5 e5 splits, 1742 nodes total)
private def checkA5Ge2Loop (m4 s4 p5 pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if decide (LIMIT ≤ m4 * pa) then true
    else
      decide (s4 * sa ≠ 2 * (m4 * pa) + 2) &&
      decide (s4 * sa ≠ 2 * (m4 * pa) + 22) &&
      checkA5Ge2Loop m4 s4 p5 (pa * p5) (sa * p5 + 1) fuel

private def checkA5Ge2 (m4 s4 p4 : ℕ) : Bool :=
  let D := 2 * m4 - s4
  let p5 := s4 / D + 1
  if decide (p5 < p4 + 2) || decide (p5 % 2 = 0) || decide (LIMIT ≤ m4 * p5 * p5) then true
  else checkA5Ge2Loop m4 s4 p5 (p5 * p5) (1 + p5 + p5 * p5) 12

private def checkA5_1 (m4 s4 p4 delta : ℕ) : Bool :=
  let D := 2 * m4 - s4
  if (s4 - delta) % D != 0 then true
  else
    let q := (s4 - delta) / D
    decide (q < p4 + 2) || decide (LIMIT ≤ m4 * q) ||
    decide (q % 2 = 0) || decide (q % 3 = 2) || decide (q % 5 = 4) || decide (q % 29 = 28)

private def checkM4 (m4 s4 p4 : ℕ) : Bool :=
  if decide (2 * m4 ≤ s4) then true
  else checkA5_1 m4 s4 p4 2 && checkA5_1 m4 s4 p4 22 && checkA5Ge2 m4 s4 p4

private def checkPow4 (m3 s3 p4 pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m4 := m3 * pa
    if decide (LIMIT ≤ m4 * (p4 + 2)) then true
    else
      (if decide (sa % 3 = 0) || decide (sa % 5 = 0) || decide (sa % 29 = 0) then true
       else
         let s4 := s3 * sa
         if decide (s4 * (p4 + 2) ≤ 2 * m4 * (p4 + 1)) then true
         else checkM4 m4 s4 p4) &&
      checkPow4 m3 s3 p4 (pa * p4) (sa * p4 + 1) fuel

private def checkP4 (m3 s3 : ℕ) : List ℕ → Bool
  | [] => true
  | p4 :: rest =>
    if decide (LIMIT ≤ m3 * p4 * (p4 + 2)) || decide (s3 * p4 * (p4 + 2) ≤ 2 * m3 * (p4 - 1) * (p4 + 1)) then true
    else checkPow4 m3 s3 p4 p4 (1 + p4) 8 && checkP4 m3 s3 rest

private def checkPow3 (m2 s2 p3 : ℕ) (rest : List ℕ) (pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m3 := m2 * pa
    if decide (LIMIT ≤ m3 * (p3 + 2) * (p3 + 4)) then true
    else
      (if decide (sa % 3 = 0) || decide (sa % 5 = 0) || decide (sa % 29 = 0) then true
       else
         let s3 := s2 * sa
         if decide (s3 * (p3 + 2) * (p3 + 4) ≤ 2 * m3 * (p3 + 1) * (p3 + 3)) then true
         else checkP4 m3 s3 rest) &&
      checkPow3 m2 s2 p3 rest (pa * p3) (sa * p3 + 1) fuel

private def checkP3 (m2 s2 : ℕ) : List ℕ → Bool
  | [] => false
  | p3 :: rest =>
    if decide (111 ≤ p3) then true
    else if decide (LIMIT ≤ m2 * p3 * (p3 + 2) * (p3 + 4)) ||
            decide (s2 * p3 * (p3 + 2) * (p3 + 4) ≤ 2 * m2 * (p3 - 1) * (p3 + 1) * (p3 + 3)) then true
    else checkPow3 m2 s2 p3 rest p3 (1 + p3) 8 && checkP3 m2 s2 rest

private def checkPow2 (m1 s1 p2 : ℕ) (rest : List ℕ) (pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m2 := m1 * pa
    if decide (LIMIT ≤ m2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) then true
    else
      (if decide (sa % 3 = 0) || decide (sa % 5 = 0) || decide (sa % 29 = 0) then true
       else
         let s2 := s1 * sa
         if decide (s2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤ 2 * m2 * (p2 + 1) * (p2 + 3) * (p2 + 5)) then true
         else checkP3 m2 s2 rest) &&
      checkPow2 m1 s1 p2 rest (pa * p2) (sa * p2 + 1) fuel

private def checkP2 (m1 s1 : ℕ) : List ℕ → Bool
  | [] => false
  | p2 :: rest =>
    if decide (87 ≤ p2) then true
    else if decide (LIMIT ≤ m1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) ||
            decide (s1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤ 2 * m1 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5)) then true
    else checkPow2 m1 s1 p2 rest p2 (1 + p2) 8 && checkP2 m1 s1 rest

private def checkPow1 (m0 s0 p1 : ℕ) (rest : List ℕ) (pa sa : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let m1 := m0 * pa
    if decide (LIMIT ≤ m1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8)) then true
    else
      (if decide (sa % 3 = 0) || decide (sa % 5 = 0) || decide (sa % 29 = 0) then true
       else
         let s1 := s0 * sa
         if decide (s1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ≤
             2 * m1 * (p1 + 1) * (p1 + 3) * (p1 + 5) * (p1 + 7)) then true
         else checkP2 m1 s1 rest) &&
      checkPow1 m0 s0 p1 rest (pa * p1) (sa * p1 + 1) fuel

private def checkP1 (m0 s0 : ℕ) : List ℕ → Bool
  | [] => false
  | p1 :: rest =>
    if decide (71 ≤ p1) then true
    else checkPow1 m0 s0 p1 rest p1 (1 + p1) 8 && checkP1 m0 s0 rest

private def cert_e5_2  : PLift (checkP1 (9 * 5 ^ 2  * 841) (13 * sigmaPE 5 2  * 871) primes210 = true) := ⟨by decide +kernel⟩
private def cert_e5_4  : PLift (checkP1 (9 * 5 ^ 4  * 841) (13 * sigmaPE 5 4  * 871) primes210 = true) := ⟨by decide +kernel⟩
private def cert_e5_6  : PLift (checkP1 (9 * 5 ^ 6  * 841) (13 * sigmaPE 5 6  * 871) primes210 = true) := ⟨by decide +kernel⟩
private def cert_e5_8  : PLift (checkP1 (9 * 5 ^ 8  * 841) (13 * sigmaPE 5 8  * 871) primes210 = true) := ⟨by decide +kernel⟩
private def cert_e5_10 : PLift (checkP1 (9 * 5 ^ 10 * 841) (13 * sigmaPE 5 10 * 871) primes210 = true) := ⟨by decide +kernel⟩

private lemma ab_pow_1 {m4 s4 p5 a5 b : ℕ} (hs4 : 0 < s4) (hb : 2 ≤ b) (hp5 : b ≤ p5)
    (h : s4 * b ≤ 2 * m4 * (b - 1)) :
    s4 * sigmaPE p5 a5 < 2 * (m4 * p5 ^ a5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p5) (b := b) hb hp5 a5
  have hmul : (s4 * sigmaPE p5 a5) * (b - 1) < (2 * (m4 * p5 ^ a5)) * (b - 1) := by
    calc (s4 * sigmaPE p5 a5) * (b - 1) = s4 * (sigmaPE p5 a5 * (b - 1)) := by ring
      _ < s4 * (p5 ^ a5 * b) := Nat.mul_lt_mul_of_pos_left h1 hs4
      _ = (s4 * b) * p5 ^ a5 := by ring
      _ ≤ (2 * m4 * (b - 1)) * p5 ^ a5 := Nat.mul_le_mul_right _ h
      _ = (2 * (m4 * p5 ^ a5)) * (b - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma ab_pow_2 {m3 s3 p4 a4 p5 a5 b : ℕ} (hs3 : 0 < s3) (hb : 2 ≤ b) (hp4 : b ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (h : s3 * b * (b + 2) ≤ 2 * m3 * (b - 1) * (b + 1)) :
    s3 * sigmaPE p4 a4 * sigmaPE p5 a5 < 2 * (m3 * p4 ^ a4 * p5 ^ a5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := b) hb hp4 a4
  have h2 := sigmaPE_mul_sub_lt_of_le (p := p5) (b := b + 2) (by omega) (by omega) a5
  have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hmul : (s3 * sigmaPE p4 a4 * sigmaPE p5 a5) * ((b - 1) * (b + 1)) <
      (2 * (m3 * p4 ^ a4 * p5 ^ a5)) * ((b - 1) * (b + 1)) := by
    calc (s3 * sigmaPE p4 a4 * sigmaPE p5 a5) * ((b - 1) * (b + 1))
        = s3 * ((sigmaPE p4 a4 * (b - 1)) * (sigmaPE p5 a5 * (b + 2 - 1))) := by
          have : b + 2 - 1 = b + 1 := by omega
          rw [this]; ring
      _ < s3 * ((p4 ^ a4 * b) * (p5 ^ a5 * (b + 2))) := Nat.mul_lt_mul_of_pos_left hm hs3
      _ = (s3 * b * (b + 2)) * (p4 ^ a4 * p5 ^ a5) := by ring
      _ ≤ (2 * m3 * (b - 1) * (b + 1)) * (p4 ^ a4 * p5 ^ a5) := Nat.mul_le_mul_right _ h
      _ = (2 * (m3 * p4 ^ a4 * p5 ^ a5)) * ((b - 1) * (b + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma ab_pow_3 {m2 s2 p3 a3 p4 a4 p5 a5 b : ℕ} (hs2 : 0 < s2) (hb : 2 ≤ b)
    (hp3 : b ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (h : s2 * b * (b + 2) * (b + 4) ≤ 2 * m2 * (b - 1) * (b + 1) * (b + 3)) :
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 < 2 * (m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := b) hb hp3 a3
  have h2 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := b + 2) (by omega) (by omega) a4
  have h3 := sigmaPE_mul_sub_lt_of_le (p := p5) (b := b + 4) (by omega) (by omega) a5
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
  have hmul : (s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) * ((b - 1) * (b + 1) * (b + 3)) <
      (2 * (m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) * ((b - 1) * (b + 1) * (b + 3)) := by
    calc (s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) * ((b - 1) * (b + 1) * (b + 3))
        = s2 * (((sigmaPE p3 a3 * (b - 1)) * (sigmaPE p4 a4 * (b + 2 - 1))) * (sigmaPE p5 a5 * (b + 4 - 1))) := by
          have hb1 : b + 2 - 1 = b + 1 := by omega
          have hb2 : b + 4 - 1 = b + 3 := by omega
          rw [hb1, hb2]; ring
      _ < s2 * (((p3 ^ a3 * b) * (p4 ^ a4 * (b + 2))) * (p5 ^ a5 * (b + 4))) := Nat.mul_lt_mul_of_pos_left hm hs2
      _ = (s2 * b * (b + 2) * (b + 4)) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
      _ ≤ (2 * m2 * (b - 1) * (b + 1) * (b + 3)) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := Nat.mul_le_mul_right _ h
      _ = (2 * (m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) * ((b - 1) * (b + 1) * (b + 3)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma ab_pow_4 {m1 s1 p2 a2 p3 a3 p4 a4 p5 a5 b : ℕ} (hs1 : 0 < s1) (hb : 2 ≤ b)
    (hp2 : b ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (h : s1 * b * (b + 2) * (b + 4) * (b + 6) ≤ 2 * m1 * (b - 1) * (b + 1) * (b + 3) * (b + 5)) :
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 <
      2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (p := p2) (b := b) hb hp2 a2
  have h2 := sigmaPE_mul_sub_lt_of_le (p := p3) (b := b + 2) (by omega) (by omega) a3
  have h3 := sigmaPE_mul_sub_lt_of_le (p := p4) (b := b + 4) (by omega) (by omega) a4
  have h4 := sigmaPE_mul_sub_lt_of_le (p := p5) (b := b + 6) (by omega) (by omega) a5
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4
  have hmul : (s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) *
        ((b - 1) * (b + 1) * (b + 3) * (b + 5)) <
      (2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) * ((b - 1) * (b + 1) * (b + 3) * (b + 5)) := by
    calc (s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) *
          ((b - 1) * (b + 1) * (b + 3) * (b + 5))
        = s1 * ((((sigmaPE p2 a2 * (b - 1)) * (sigmaPE p3 a3 * (b + 2 - 1))) *
            (sigmaPE p4 a4 * (b + 4 - 1))) * (sigmaPE p5 a5 * (b + 6 - 1))) := by
          have hb1 : b + 2 - 1 = b + 1 := by omega
          have hb2 : b + 4 - 1 = b + 3 := by omega
          have hb3 : b + 6 - 1 = b + 5 := by omega
          rw [hb1, hb2, hb3]; ring
      _ < s1 * ((((p2 ^ a2 * b) * (p3 ^ a3 * (b + 2))) * (p4 ^ a4 * (b + 4))) * (p5 ^ a5 * (b + 6))) :=
          Nat.mul_lt_mul_of_pos_left hm hs1
      _ = (s1 * b * (b + 2) * (b + 4) * (b + 6)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
      _ ≤ (2 * m1 * (b - 1) * (b + 1) * (b + 3) * (b + 5)) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
          Nat.mul_le_mul_right _ h
      _ = (2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) * ((b - 1) * (b + 1) * (b + 3) * (b + 5)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma checkA5Ge2Loop_sound {m4 s4 p5 : ℕ} :
    ∀ (fuel k pa sa : ℕ), pa = p5 ^ k → sa = sigmaPE p5 k →
    checkA5Ge2Loop m4 s4 p5 pa sa fuel = true →
    ∀ {a5 Δ : ℕ}, k ≤ a5 → (Δ = 2 ∨ Δ = 22) →
    m4 * p5 ^ a5 < LIMIT → s4 * sigmaPE p5 a5 = 2 * (m4 * p5 ^ a5) + Δ → 0 < p5 → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _ => by simp [checkA5Ge2Loop] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a5, Δ, hka, hΔ, hn, heq, hp5_pos => by
    unfold checkA5Ge2Loop at hchk
    by_cases hstop : decide (LIMIT ≤ m4 * pa) = true
    · have hsz : LIMIT ≤ m4 * p5 ^ k := hpa ▸ of_decide_eq_true hstop
      have hle : m4 * p5 ^ k ≤ m4 * p5 ^ a5 := Nat.mul_le_mul_left m4 (Nat.pow_le_pow_right hp5_pos hka)
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true, Bool.and_eq_true] at hchk
      by_cases hka_eq : a5 = k
      · subst hka_eq; rw [hpa, hsa] at hchk
        rcases hΔ with rfl | rfl
        · exact (of_decide_eq_true hchk.1.1) heq
        · exact (of_decide_eq_true hchk.1.2) heq
      · exact checkA5Ge2Loop_sound fuel (k + 1) (pa * p5) (sa * p5 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hΔ hn heq hp5_pos

private lemma checkA5_1_sound {m4 s4 p4 p5 delta : ℕ}
    (hchk : checkA5_1 m4 s4 p4 delta = true)
    (hdef : s4 < 2 * m4) (heq : s4 * (p5 + 1) = 2 * m4 * p5 + delta)
    (hp45 : p4 + 2 ≤ p5) (hn : m4 * p5 < LIMIT)
    (hodd : p5 % 2 = 1) (hm3 : p5 % 3 ≠ 2) (hm5 : p5 % 5 ≠ 4) (hm29 : p5 % 29 ≠ 28) : False := by
  unfold checkA5_1 at hchk
  set D := 2 * m4 - s4
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have hDp5 : D * p5 = s4 - delta := by
    have h1 : D * p5 + s4 * p5 = 2 * m4 * p5 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h2 : s4 * p5 + s4 = 2 * m4 * p5 + delta := by linarith
    omega
  have hmod0 : (s4 - delta) % D = 0 := by rw [← hDp5, Nat.mul_mod_right]
  have hdiv : (s4 - delta) / D = p5 := by rw [← hDp5, Nat.mul_div_right _ hD_pos]
  have hchk' : (if ((s4 - delta) % D != 0) = true then true
      else
        let q := (s4 - delta) / D
        decide (q < p4 + 2) || decide (LIMIT ≤ m4 * q) ||
        decide (q % 2 = 0) || decide (q % 3 = 2) || decide (q % 5 = 4) || decide (q % 29 = 28)) = true := hchk
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv, Bool.or_eq_true,
    decide_eq_true_eq] at hchk'
  rcases hchk' with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · omega
  · omega
  · omega
  · exact hm3 h4
  · exact hm5 h5
  · exact hm29 h6

private lemma checkM4_sound {m4 s4 p4 p5 a5 Δ : ℕ}
    (hchk : checkM4 m4 s4 p4 = true)
    (hdef : s4 < 2 * m4) (hdef_p5 : 2 ≤ a5 → s4 * (p5 + 1) < 2 * m4 * p5)
    (hp45 : p4 + 2 ≤ p5) (hp5_2 : 2 ≤ p5) (hodd : p5 % 2 = 1) (ha5 : 0 < a5)
    (hn : m4 * p5 ^ a5 < LIMIT) (hab : 2 * (m4 * p5 ^ a5) < s4 * sigmaPE p5 a5)
    (hΔ : Δ = 2 ∨ Δ = 22) (heq : s4 * sigmaPE p5 a5 = 2 * (m4 * p5 ^ a5) + Δ)
    (hm5_a1 : a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) : False := by
  unfold checkM4 at hchk
  rw [show decide (2 * m4 ≤ s4) = false by simp; omega] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  by_cases ha5_1 : a5 = 1
  · subst ha5_1
    have hsp1 : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
    rw [hsp1, pow_one] at heq
    have hm := hm5_a1 rfl
    rcases hΔ with rfl | rfl
    · exact checkA5_1_sound hchk.1.1 hdef (by linarith) hp45 (by simpa using hn) hodd hm.1 hm.2.1 hm.2.2
    · exact checkA5_1_sound hchk.1.2 hdef (by linarith) hp45 (by simpa using hn) hodd hm.1 hm.2.1 hm.2.2
  · have ha5_ge2 : 2 ≤ a5 := by omega
    have hlt_low : s4 * (p5 + 1) < 2 * m4 * p5 := hdef_p5 ha5_ge2
    have hsp_lt : sigmaPE p5 a5 * (p5 - 1) < p5 ^ a5 * p5 := sigmaPE_mul_sub_lt_of_le hp5_2 le_rfl a5
    have hs4_pos : 0 < s4 := by
      by_cases h0 : s4 = 0
      · subst h0; simp at hab
      · omega
    have hmul_ab : (2 * m4 * (p5 - 1)) * p5 ^ a5 < (s4 * p5) * p5 ^ a5 := by
      calc (2 * m4 * (p5 - 1)) * p5 ^ a5 = 2 * (m4 * p5 ^ a5) * (p5 - 1) := by ring
        _ < (s4 * sigmaPE p5 a5) * (p5 - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = s4 * (sigmaPE p5 a5 * (p5 - 1)) := by ring
        _ < s4 * (p5 ^ a5 * p5) := Nat.mul_lt_mul_of_pos_left hsp_lt hs4_pos
        _ = (s4 * p5) * p5 ^ a5 := by ring
    have hlt_hi : 2 * m4 * (p5 - 1) < s4 * p5 := Nat.lt_of_mul_lt_mul_right hmul_ab
    set D := 2 * m4 - s4
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hD_lo : s4 < D * p5 := by
      have : D * p5 + s4 * p5 = 2 * m4 * p5 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      linarith
    have hD_hi : D * p5 < s4 + D := by
      have : D * p5 + s4 * p5 = 2 * m4 * p5 := by rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have : 2 * m4 * (p5 - 1) + 2 * m4 = 2 * m4 * p5 := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hp5_eq : p5 = s4 / D + 1 := by
      have hdm : D * (s4 / D) + s4 % D = s4 := Nat.div_add_mod s4 D
      have hrm : s4 % D < D := Nat.mod_lt s4 hD_pos
      have h1 : D * (s4 / D) < D * p5 := by omega
      have h2 : D * p5 < D * (s4 / D + 2) := by rw [Nat.mul_add]; omega
      have h1' := Nat.lt_of_mul_lt_mul_left h1
      have h2' := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hge2 := hchk.2
    unfold checkA5Ge2 at hge2
    dsimp only [D] at hp5_eq
    have hchk2' : (if decide (p5 < p4 + 2) || decide (p5 % 2 = 0) || decide (LIMIT ≤ m4 * p5 * p5) then true
        else checkA5Ge2Loop m4 s4 p5 (p5 * p5) (1 + p5 + p5 * p5) 12) = true := by
      simpa only [← hp5_eq] using hge2
    have hsq_lt : m4 * p5 * p5 < LIMIT := by
      have : p5 * p5 ≤ p5 ^ a5 := by
        calc p5 * p5 = p5 ^ 2 := by ring
          _ ≤ p5 ^ a5 := Nat.pow_le_pow_right (by omega) ha5_ge2
      have : m4 * p5 * p5 ≤ m4 * p5 ^ a5 := by rw [mul_assoc]; exact Nat.mul_le_mul_left m4 this
      omega
    have hcond_f : (decide (p5 < p4 + 2) || decide (p5 % 2 = 0) || decide (LIMIT ≤ m4 * p5 * p5)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hcond_f] at hchk2'
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk2'
    exact checkA5Ge2Loop_sound 12 2 (p5 * p5) (1 + p5 + p5 * p5)
      (by ring) (by simp [sigmaPE]; ring) hchk2' ha5_ge2 hΔ hn heq (by omega)

private lemma checkPow4_sound {m3 s3 p4 : ℕ} (hs3 : 0 < s3) (hp4_2 : 2 ≤ p4) :
    ∀ (fuel k pa sa : ℕ), pa = p4 ^ k → sa = sigmaPE p4 k →
    checkPow4 m3 s3 p4 pa sa fuel = true →
    ∀ {a4 p5 a5 Δ : ℕ}, k ≤ a4 →
    (sigmaPE p4 a4 % 3 ≠ 0 ∧ sigmaPE p4 a4 % 5 ≠ 0 ∧ sigmaPE p4 a4 % 29 ≠ 0) →
    s3 * sigmaPE p4 a4 < 2 * (m3 * p4 ^ a4) →
    (2 ≤ a5 → s3 * sigmaPE p4 a4 * (p5 + 1) < 2 * (m3 * p4 ^ a4) * p5) →
    p4 + 2 ≤ p5 → 2 ≤ p5 → p5 % 2 = 1 → 0 < a5 →
    m3 * p4 ^ a4 * p5 ^ a5 < LIMIT →
    2 * (m3 * p4 ^ a4 * p5 ^ a5) < s3 * sigmaPE p4 a4 * sigmaPE p5 a5 →
    (Δ = 2 ∨ Δ = 22) →
    s3 * sigmaPE p4 a4 * sigmaPE p5 a5 = 2 * (m3 * p4 ^ a4 * p5 ^ a5) + Δ →
    (a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkPow4] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a4, p5, a5, Δ, hka, hmod, hdef, hdef5, hp45, hp5_2, hodd, ha5, hn, hab, hΔ, heq, hm5 => by
    unfold checkPow4 at hchk
    by_cases hstop : decide (LIMIT ≤ m3 * pa * (p4 + 2)) = true
    · have hsz : LIMIT ≤ m3 * p4 ^ k * (p4 + 2) := hpa ▸ of_decide_eq_true hstop
      have hle : m3 * p4 ^ k * (p4 + 2) ≤ m3 * p4 ^ a4 * p5 ^ a5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m3 (Nat.pow_le_pow_right (by omega) hka))
          (le_trans hp45 (by simpa using Nat.pow_le_pow_right (by omega) ha5))
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hka_eq : a4 = k
      · subst hka_eq
        have h1 := hchk.1
        rw [hpa, hsa] at h1
        have hmf : (decide (sigmaPE p4 a4 % 3 = 0) || decide (sigmaPE p4 a4 % 5 = 0) ||
            decide (sigmaPE p4 a4 % 29 = 0)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
        rw [hmf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        by_cases hrat : decide (s3 * sigmaPE p4 a4 * (p4 + 2) ≤ 2 * (m3 * p4 ^ a4) * (p4 + 1)) = true
        · have hlt := ab_pow_1 (m4 := m3 * p4 ^ a4) (s4 := s3 * sigmaPE p4 a4) (p5 := p5) (a5 := a5)
            (b := p4 + 2) (Nat.mul_pos hs3 (sigmaPE_pos p4 a4)) (by omega) hp45
            (by have := of_decide_eq_true hrat; simpa [Nat.add_sub_cancel] using this)
          omega
        · rw [if_neg hrat] at h1
          exact checkM4_sound h1 hdef hdef5 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5
      · exact checkPow4_sound hs3 hp4_2 fuel (k + 1) (pa * p4) (sa * p4 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hmod hdef hdef5 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5

private lemma checkP4_sound {m3 s3 : ℕ} (hs3 : 0 < s3) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, 2 ≤ x) →
    checkP4 m3 s3 L = true →
    ∀ {p4 a4 p5 a5 Δ : ℕ}, p4 ∈ L → 0 < a4 →
    (sigmaPE p4 a4 % 3 ≠ 0 ∧ sigmaPE p4 a4 % 5 ≠ 0 ∧ sigmaPE p4 a4 % 29 ≠ 0) →
    s3 * sigmaPE p4 a4 < 2 * (m3 * p4 ^ a4) →
    (2 ≤ a5 → s3 * sigmaPE p4 a4 * (p5 + 1) < 2 * (m3 * p4 ^ a4) * p5) →
    p4 + 2 ≤ p5 → 2 ≤ p5 → p5 % 2 = 1 → 0 < a5 →
    m3 * p4 ^ a4 * p5 ^ a5 < LIMIT →
    2 * (m3 * p4 ^ a4 * p5 ^ a5) < s3 * sigmaPE p4 a4 * sigmaPE p5 a5 →
    (Δ = 2 ∨ Δ = 22) →
    s3 * sigmaPE p4 a4 * sigmaPE p5 a5 = 2 * (m3 * p4 ^ a4 * p5 ^ a5) + Δ →
    (a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) → False
  | [], _, _, _, _, _, _, _, _, hp4, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hp4
  | c :: rest, hasc, hge2, hchk, p4, a4, p5, a5, Δ, hp4, ha4, hmod, hdef, hdef5, hp45, hp5_2, hodd, ha5, hn, hab, hΔ, heq, hm5 => by
    have hc_le : c ≤ p4 := by
      rcases List.mem_cons.mp hp4 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p4 hr)
    have hc2 : 2 ≤ c := hge2 c List.mem_cons_self
    unfold checkP4 at hchk
    by_cases hstop : (decide (LIMIT ≤ m3 * c * (c + 2)) ||
        decide (s3 * c * (c + 2) ≤ 2 * m3 * (c - 1) * (c + 1))) = true
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
      rcases hstop with hsize | hr
      · have hle : m3 * c * (c + 2) ≤ m3 * p4 ^ a4 * p5 ^ a5 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left m3 (le_trans hc_le (by simpa using Nat.pow_le_pow_right (by omega) ha4)))
            (le_trans (by omega : c + 2 ≤ p5) (by simpa using Nat.pow_le_pow_right (by omega) ha5))
        exact absurd (lt_of_le_of_lt (le_trans hsize hle) hn) (lt_irrefl _)
      · have hlt := ab_pow_2 (a4 := a4) (a5 := a5) hs3 hc2 hc_le hp45 hr
        omega
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hp4 with rfl | hr
      · exact checkPow4_sound hs3 hc2 8 1 p4 (1 + p4) (pow_one p4).symm (by simp [sigmaPE])
          hchk.1 ha4 hmod hdef hdef5 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5
      · exact checkP4_sound hs3 rest (ascB_tail hasc)
          (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
          hchk.2 hr ha4 hmod hdef hdef5 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5

private lemma checkPow3_sound {m2 s2 p3 : ℕ} {rest : List ℕ} (hs2 : 0 < s2) (hp3_2 : 2 ≤ p3)
    (hasc : ascB rest = true) (hge2 : ∀ x ∈ rest, 2 ≤ x) :
    ∀ (fuel k pa sa : ℕ), pa = p3 ^ k → sa = sigmaPE p3 k →
    checkPow3 m2 s2 p3 rest pa sa fuel = true →
    ∀ {a3 p4 a4 p5 a5 Δ : ℕ}, k ≤ a3 → p4 ∈ rest → 0 < a4 →
    (sigmaPE p3 a3 % 3 ≠ 0 ∧ sigmaPE p3 a3 % 5 ≠ 0 ∧ sigmaPE p3 a3 % 29 ≠ 0) →
    (sigmaPE p4 a4 % 3 ≠ 0 ∧ sigmaPE p4 a4 % 5 ≠ 0 ∧ sigmaPE p4 a4 % 29 ≠ 0) →
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (m2 * p3 ^ a3 * p4 ^ a4) →
    (2 ≤ a5 → s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) < 2 * (m2 * p3 ^ a3 * p4 ^ a4) * p5) →
    p3 + 2 ≤ p4 → p4 + 2 ≤ p5 → 2 ≤ p5 → p5 % 2 = 1 → 0 < a5 →
    m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT →
    2 * (m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) < s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 →
    (Δ = 2 ∨ Δ = 22) →
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 = 2 * (m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ →
    (a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkPow3] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a3, p4, a4, p5, a5, Δ, hka, hp4, ha4, hmod3, hmod4, hdef, hdef5, hp34, hp45, hp5_2, hodd, ha5, hn, hab, hΔ, heq, hm5 => by
    unfold checkPow3 at hchk
    by_cases hstop : decide (LIMIT ≤ m2 * pa * (p3 + 2) * (p3 + 4)) = true
    · have hsz : LIMIT ≤ m2 * p3 ^ k * (p3 + 2) * (p3 + 4) := hpa ▸ of_decide_eq_true hstop
      have hle : m2 * p3 ^ k * (p3 + 2) * (p3 + 4) ≤ m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m2 (Nat.pow_le_pow_right (by omega) hka))
          (le_trans hp34 (by simpa using Nat.pow_le_pow_right (by omega) ha4)))
          (le_trans (by omega : p3 + 4 ≤ p5) (by simpa using Nat.pow_le_pow_right (by omega) ha5))
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hka_eq : a3 = k
      · subst hka_eq
        have h1 := hchk.1
        rw [hpa, hsa] at h1
        have hmf : (decide (sigmaPE p3 a3 % 3 = 0) || decide (sigmaPE p3 a3 % 5 = 0) ||
            decide (sigmaPE p3 a3 % 29 = 0)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
        rw [hmf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hs3_pos : 0 < s2 * sigmaPE p3 a3 := Nat.mul_pos hs2 (sigmaPE_pos p3 a3)
        by_cases hrat : decide (s2 * sigmaPE p3 a3 * (p3 + 2) * (p3 + 4) ≤ 2 * (m2 * p3 ^ a3) * (p3 + 1) * (p3 + 3)) = true
        · have hlt := ab_pow_2 (a4 := a4) (a5 := a5) hs3_pos (b := p3 + 2) (by omega) hp34 hp45
            (by have := of_decide_eq_true hrat; simpa [Nat.add_sub_cancel] using this)
          omega
        · rw [if_neg hrat] at h1
          exact checkP4_sound hs3_pos rest hasc hge2 h1 hp4 ha4 hmod4 hdef hdef5 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5
      · exact checkPow3_sound hs2 hp3_2 hasc hge2 fuel (k + 1) (pa * p3) (sa * p3 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hp4 ha4 hmod3 hmod4 hdef hdef5 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5

private lemma checkP3_sound {m2 s2 : ℕ} (hs2 : 0 < s2) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, 2 ≤ x) →
    checkP3 m2 s2 L = true →
    ∀ {p3 a3 p4 a4 p5 a5 Δ : ℕ}, p3 ∈ L → p3 < 111 → p4 ∈ L → 0 < a3 → 0 < a4 →
    (sigmaPE p3 a3 % 3 ≠ 0 ∧ sigmaPE p3 a3 % 5 ≠ 0 ∧ sigmaPE p3 a3 % 29 ≠ 0) →
    (sigmaPE p4 a4 % 3 ≠ 0 ∧ sigmaPE p4 a4 % 5 ≠ 0 ∧ sigmaPE p4 a4 % 29 ≠ 0) →
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (m2 * p3 ^ a3 * p4 ^ a4) →
    (2 ≤ a5 → s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) < 2 * (m2 * p3 ^ a3 * p4 ^ a4) * p5) →
    p3 + 2 ≤ p4 → p4 + 2 ≤ p5 → 2 ≤ p5 → p5 % 2 = 1 → 0 < a5 →
    m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT →
    2 * (m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) < s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 →
    (Δ = 2 ∨ Δ = 22) →
    s2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 = 2 * (m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ →
    (a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) → False
  | [], _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkP3] at hchk
  | c :: rest, hasc, hge2, hchk, p3, a3, p4, a4, p5, a5, Δ, hp3, hp3_lt, hp4, ha3, ha4, hmod3, hmod4, hdef, hdef5, hp34, hp45, hp5_2, hodd, ha5, hn, hab, hΔ, heq, hm5 => by
    have hc_le : c ≤ p3 := by
      rcases List.mem_cons.mp hp3 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p3 hr)
    have hc2 : 2 ≤ c := hge2 c List.mem_cons_self
    unfold checkP3 at hchk
    by_cases h111 : decide (111 ≤ c) = true
    · have := of_decide_eq_true h111; omega
    · rw [if_neg h111] at hchk
      by_cases hstop : (decide (LIMIT ≤ m2 * c * (c + 2) * (c + 4)) ||
          decide (s2 * c * (c + 2) * (c + 4) ≤ 2 * m2 * (c - 1) * (c + 1) * (c + 3))) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
        rcases hstop with hsize | hr
        · have hle : m2 * c * (c + 2) * (c + 4) ≤ m2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m2 (le_trans hc_le (by simpa using Nat.pow_le_pow_right (by omega) ha3)))
              (le_trans (by omega : c + 2 ≤ p4) (by simpa using Nat.pow_le_pow_right (by omega) ha4)))
              (le_trans (by omega : c + 4 ≤ p5) (by simpa using Nat.pow_le_pow_right (by omega) ha5))
          exact absurd (lt_of_le_of_lt (le_trans hsize hle) hn) (lt_irrefl _)
        · have hlt := ab_pow_3 (a3 := a3) (a4 := a4) (a5 := a5) hs2 hc2 hc_le hp34 hp45 hr
          omega
      · rw [if_neg hstop, Bool.and_eq_true] at hchk
        have hp4' : p4 ∈ rest := by
          rcases List.mem_cons.mp hp4 with rfl | hr
          · omega
          · exact hr
        rcases List.mem_cons.mp hp3 with rfl | hr
        · exact checkPow3_sound hs2 hc2 (ascB_tail hasc)
            (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
            8 1 p3 (1 + p3) (pow_one p3).symm (by simp [sigmaPE])
            hchk.1 ha3 hp4' ha4 hmod3 hmod4 hdef hdef5 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5
        · exact checkP3_sound hs2 rest (ascB_tail hasc)
            (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
            hchk.2 hr hp3_lt hp4' ha3 ha4 hmod3 hmod4 hdef hdef5 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5

private lemma checkPow2_sound {m1 s1 p2 : ℕ} {rest : List ℕ} (hs1 : 0 < s1) (hp2_2 : 2 ≤ p2)
    (hasc : ascB rest = true) (hge2 : ∀ x ∈ rest, 2 ≤ x) :
    ∀ (fuel k pa sa : ℕ), pa = p2 ^ k → sa = sigmaPE p2 k →
    checkPow2 m1 s1 p2 rest pa sa fuel = true →
    ∀ {a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}, k ≤ a2 → p3 ∈ rest → p3 < 111 → p4 ∈ rest → 0 < a3 → 0 < a4 →
    (sigmaPE p2 a2 % 3 ≠ 0 ∧ sigmaPE p2 a2 % 5 ≠ 0 ∧ sigmaPE p2 a2 % 29 ≠ 0) →
    (sigmaPE p3 a3 % 3 ≠ 0 ∧ sigmaPE p3 a3 % 5 ≠ 0 ∧ sigmaPE p3 a3 % 29 ≠ 0) →
    (sigmaPE p4 a4 % 3 ≠ 0 ∧ sigmaPE p4 a4 % 5 ≠ 0 ∧ sigmaPE p4 a4 % 29 ≠ 0) →
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) →
    (2 ≤ a5 → s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5) →
    p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 → 2 ≤ p5 → p5 % 2 = 1 → 0 < a5 →
    m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT →
    2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 →
    (Δ = 2 ∨ Δ = 22) →
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ →
    (a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkPow2] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a2, p3, a3, p4, a4, p5, a5, Δ, hka, hp3, hp3_lt, hp4, ha3, ha4, hmod2, hmod3, hmod4, hdef, hdef5, hp23, hp34, hp45, hp5_2, hodd, ha5, hn, hab, hΔ, heq, hm5 => by
    unfold checkPow2 at hchk
    by_cases hstop : decide (LIMIT ≤ m1 * pa * (p2 + 2) * (p2 + 4) * (p2 + 6)) = true
    · have hsz : LIMIT ≤ m1 * p2 ^ k * (p2 + 2) * (p2 + 4) * (p2 + 6) := hpa ▸ of_decide_eq_true hstop
      have hle : m1 * p2 ^ k * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤ m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 (Nat.pow_le_pow_right (by omega) hka))
          (le_trans hp23 (by simpa using Nat.pow_le_pow_right (by omega) ha3)))
          (le_trans (by omega : p2 + 4 ≤ p4) (by simpa using Nat.pow_le_pow_right (by omega) ha4)))
          (le_trans (by omega : p2 + 6 ≤ p5) (by simpa using Nat.pow_le_pow_right (by omega) ha5))
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hka_eq : a2 = k
      · subst hka_eq
        have h1 := hchk.1
        rw [hpa, hsa] at h1
        have hmf : (decide (sigmaPE p2 a2 % 3 = 0) || decide (sigmaPE p2 a2 % 5 = 0) ||
            decide (sigmaPE p2 a2 % 29 = 0)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
        rw [hmf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hs2_pos : 0 < s1 * sigmaPE p2 a2 := Nat.mul_pos hs1 (sigmaPE_pos p2 a2)
        by_cases hrat : decide (s1 * sigmaPE p2 a2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤
            2 * (m1 * p2 ^ a2) * (p2 + 1) * (p2 + 3) * (p2 + 5)) = true
        · have hlt := ab_pow_3 (a3 := a3) (a4 := a4) (a5 := a5) hs2_pos (b := p2 + 2) (by omega) hp23 hp34 hp45
            (by have := of_decide_eq_true hrat; simpa [Nat.add_sub_cancel] using this)
          omega
        · rw [if_neg hrat] at h1
          exact checkP3_sound hs2_pos rest hasc hge2 h1 hp3 hp3_lt hp4 ha3 ha4 hmod3 hmod4 hdef hdef5 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5
      · exact checkPow2_sound hs1 hp2_2 hasc hge2 fuel (k + 1) (pa * p2) (sa * p2 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hp3 hp3_lt hp4 ha3 ha4 hmod2 hmod3 hmod4 hdef hdef5 hp23 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5

private lemma checkP2_sound {m1 s1 : ℕ} (hs1 : 0 < s1) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, 2 ≤ x) →
    checkP2 m1 s1 L = true →
    ∀ {p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}, p2 ∈ L → p2 < 87 → p3 ∈ L → p3 < 111 → p4 ∈ L → 0 < a2 → 0 < a3 → 0 < a4 →
    (sigmaPE p2 a2 % 3 ≠ 0 ∧ sigmaPE p2 a2 % 5 ≠ 0 ∧ sigmaPE p2 a2 % 29 ≠ 0) →
    (sigmaPE p3 a3 % 3 ≠ 0 ∧ sigmaPE p3 a3 % 5 ≠ 0 ∧ sigmaPE p3 a3 % 29 ≠ 0) →
    (sigmaPE p4 a4 % 3 ≠ 0 ∧ sigmaPE p4 a4 % 5 ≠ 0 ∧ sigmaPE p4 a4 % 29 ≠ 0) →
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) →
    (2 ≤ a5 → s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5) →
    p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 → 2 ≤ p5 → p5 % 2 = 1 → 0 < a5 →
    m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT →
    2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 →
    (Δ = 2 ∨ Δ = 22) →
    s1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ →
    (a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) → False
  | [], _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkP2] at hchk
  | c :: rest, hasc, hge2, hchk, p2, a2, p3, a3, p4, a4, p5, a5, Δ, hp2, hp2_lt, hp3, hp3_lt, hp4, ha2, ha3, ha4, hmod2, hmod3, hmod4, hdef, hdef5, hp23, hp34, hp45, hp5_2, hodd, ha5, hn, hab, hΔ, heq, hm5 => by
    have hc_le : c ≤ p2 := by
      rcases List.mem_cons.mp hp2 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p2 hr)
    have hc2 : 2 ≤ c := hge2 c List.mem_cons_self
    unfold checkP2 at hchk
    by_cases h87 : decide (87 ≤ c) = true
    · have := of_decide_eq_true h87; omega
    · rw [if_neg h87] at hchk
      by_cases hstop : (decide (LIMIT ≤ m1 * c * (c + 2) * (c + 4) * (c + 6)) ||
          decide (s1 * c * (c + 2) * (c + 4) * (c + 6) ≤ 2 * m1 * (c - 1) * (c + 1) * (c + 3) * (c + 5))) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
        rcases hstop with hsize | hr
        · have hle : m1 * c * (c + 2) * (c + 4) * (c + 6) ≤ m1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1
              (le_trans hc_le (by simpa using Nat.pow_le_pow_right (by omega) ha2)))
              (le_trans (by omega : c + 2 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega) ha3)))
              (le_trans (by omega : c + 4 ≤ p4) (by simpa using Nat.pow_le_pow_right (by omega) ha4)))
              (le_trans (by omega : c + 6 ≤ p5) (by simpa using Nat.pow_le_pow_right (by omega) ha5))
          exact absurd (lt_of_le_of_lt (le_trans hsize hle) hn) (lt_irrefl _)
        · have hlt := ab_pow_4 (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) hs1 hc2 hc_le hp23 hp34 hp45 hr
          omega
      · rw [if_neg hstop, Bool.and_eq_true] at hchk
        have hp3' : p3 ∈ rest := by
          rcases List.mem_cons.mp hp3 with rfl | hr
          · omega
          · exact hr
        have hp4' : p4 ∈ rest := by
          rcases List.mem_cons.mp hp4 with rfl | hr
          · omega
          · exact hr
        rcases List.mem_cons.mp hp2 with rfl | hr
        · exact checkPow2_sound hs1 hc2 (ascB_tail hasc)
            (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
            8 1 p2 (1 + p2) (pow_one p2).symm (by simp [sigmaPE])
            hchk.1 ha2 hp3' hp3_lt hp4' ha3 ha4 hmod2 hmod3 hmod4 hdef hdef5 hp23 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5
        · exact checkP2_sound hs1 rest (ascB_tail hasc)
            (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
            hchk.2 hr hp2_lt hp3' hp3_lt hp4' ha2 ha3 ha4 hmod2 hmod3 hmod4 hdef hdef5 hp23 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5

private lemma checkPow1_sound {m0 s0 p1 : ℕ} {rest : List ℕ} (hs0 : 0 < s0) (hp1_2 : 2 ≤ p1)
    (hasc : ascB rest = true) (hge2 : ∀ x ∈ rest, 2 ≤ x) :
    ∀ (fuel k pa sa : ℕ), pa = p1 ^ k → sa = sigmaPE p1 k →
    checkPow1 m0 s0 p1 rest pa sa fuel = true →
    ∀ {a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}, k ≤ a1 → p2 ∈ rest → p2 < 87 → p3 ∈ rest → p3 < 111 → p4 ∈ rest → 0 < a2 → 0 < a3 → 0 < a4 →
    (sigmaPE p1 a1 % 3 ≠ 0 ∧ sigmaPE p1 a1 % 5 ≠ 0 ∧ sigmaPE p1 a1 % 29 ≠ 0) →
    (sigmaPE p2 a2 % 3 ≠ 0 ∧ sigmaPE p2 a2 % 5 ≠ 0 ∧ sigmaPE p2 a2 % 29 ≠ 0) →
    (sigmaPE p3 a3 % 3 ≠ 0 ∧ sigmaPE p3 a3 % 5 ≠ 0 ∧ sigmaPE p3 a3 % 29 ≠ 0) →
    (sigmaPE p4 a4 % 3 ≠ 0 ∧ sigmaPE p4 a4 % 5 ≠ 0 ∧ sigmaPE p4 a4 % 29 ≠ 0) →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) →
    (2 ≤ a5 → s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5) →
    p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 → 2 ≤ p5 → p5 % 2 = 1 → 0 < a5 →
    m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT →
    2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 →
    (Δ = 2 ∨ Δ = 22) →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ →
    (a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) → False
  | 0, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkPow1] at hchk
  | fuel + 1, k, pa, sa, hpa, hsa, hchk, a1, p2, a2, p3, a3, p4, a4, p5, a5, Δ, hka, hp2, hp2_lt, hp3, hp3_lt, hp4, ha2, ha3, ha4, hmod1, hmod2, hmod3, hmod4, hdef, hdef5, hp12, hp23, hp34, hp45, hp5_2, hodd, ha5, hn, hab, hΔ, heq, hm5 => by
    unfold checkPow1 at hchk
    by_cases hstop : decide (LIMIT ≤ m0 * pa * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8)) = true
    · have hsz : LIMIT ≤ m0 * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) := hpa ▸ of_decide_eq_true hstop
      have hle : m0 * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ≤
          m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m0
          (Nat.pow_le_pow_right (by omega) hka))
          (le_trans hp12 (by simpa using Nat.pow_le_pow_right (by omega) ha2)))
          (le_trans (by omega : p1 + 4 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega) ha3)))
          (le_trans (by omega : p1 + 6 ≤ p4) (by simpa using Nat.pow_le_pow_right (by omega) ha4)))
          (le_trans (by omega : p1 + 8 ≤ p5) (by simpa using Nat.pow_le_pow_right (by omega) ha5))
      exact absurd (lt_of_le_of_lt (le_trans hsz hle) hn) (lt_irrefl _)
    · rw [if_neg hstop, Bool.and_eq_true] at hchk
      by_cases hka_eq : a1 = k
      · subst hka_eq
        have h1 := hchk.1
        rw [hpa, hsa] at h1
        have hmf : (decide (sigmaPE p1 a1 % 3 = 0) || decide (sigmaPE p1 a1 % 5 = 0) ||
            decide (sigmaPE p1 a1 % 29 = 0)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; tauto
        rw [hmf] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        have hs1_pos : 0 < s0 * sigmaPE p1 a1 := Nat.mul_pos hs0 (sigmaPE_pos p1 a1)
        by_cases hrat : decide (s0 * sigmaPE p1 a1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ≤
            2 * (m0 * p1 ^ a1) * (p1 + 1) * (p1 + 3) * (p1 + 5) * (p1 + 7)) = true
        · have hlt := ab_pow_4 (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) hs1_pos (b := p1 + 2) (by omega) hp12 hp23 hp34 hp45
            (by have := of_decide_eq_true hrat; simpa [Nat.add_sub_cancel] using this)
          omega
        · rw [if_neg hrat] at h1
          exact checkP2_sound hs1_pos rest hasc hge2 h1 hp2 hp2_lt hp3 hp3_lt hp4 ha2 ha3 ha4 hmod2 hmod3 hmod4 hdef hdef5 hp23 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5
      · exact checkPow1_sound hs0 hp1_2 hasc hge2 fuel (k + 1) (pa * p1) (sa * p1 + 1)
          (by rw [hpa, pow_succ]) (by rw [hsa, sigmaPE_step])
          hchk.2 (by omega) hp2 hp2_lt hp3 hp3_lt hp4 ha2 ha3 ha4 hmod1 hmod2 hmod3 hmod4 hdef hdef5 hp12 hp23 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5

private lemma checkP1_sound {m0 s0 : ℕ} (hs0 : 0 < s0) :
    ∀ (L : List ℕ), ascB L = true → (∀ x ∈ L, 2 ≤ x) →
    checkP1 m0 s0 L = true →
    ∀ {p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}, p1 ∈ L → p1 < 71 → p2 ∈ L → p2 < 87 → p3 ∈ L → p3 < 111 → p4 ∈ L →
    0 < a1 → 0 < a2 → 0 < a3 → 0 < a4 →
    (sigmaPE p1 a1 % 3 ≠ 0 ∧ sigmaPE p1 a1 % 5 ≠ 0 ∧ sigmaPE p1 a1 % 29 ≠ 0) →
    (sigmaPE p2 a2 % 3 ≠ 0 ∧ sigmaPE p2 a2 % 5 ≠ 0 ∧ sigmaPE p2 a2 % 29 ≠ 0) →
    (sigmaPE p3 a3 % 3 ≠ 0 ∧ sigmaPE p3 a3 % 5 ≠ 0 ∧ sigmaPE p3 a3 % 29 ≠ 0) →
    (sigmaPE p4 a4 % 3 ≠ 0 ∧ sigmaPE p4 a4 % 5 ≠ 0 ∧ sigmaPE p4 a4 % 29 ≠ 0) →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) →
    (2 ≤ a5 → s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5) →
    p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 → 2 ≤ p5 → p5 % 2 = 1 → 0 < a5 →
    m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT →
    2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 →
    (Δ = 2 ∨ Δ = 22) →
    s0 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (m0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ →
    (a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28) → False
  | [], _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkP1] at hchk
  | c :: rest, hasc, hge2, hchk, p1, a1, p2, a2, p3, a3, p4, a4, p5, a5, Δ, hp1, hp1_lt, hp2, hp2_lt, hp3, hp3_lt, hp4, ha1, ha2, ha3, ha4, hmod1, hmod2, hmod3, hmod4, hdef, hdef5, hp12, hp23, hp34, hp45, hp5_2, hodd, ha5, hn, hab, hΔ, heq, hm5 => by
    have hc_le : c ≤ p1 := by
      rcases List.mem_cons.mp hp1 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (ascB_lt hasc p1 hr)
    have hc2 : 2 ≤ c := hge2 c List.mem_cons_self
    unfold checkP1 at hchk
    by_cases h71 : decide (71 ≤ c) = true
    · have := of_decide_eq_true h71; omega
    · rw [if_neg h71, Bool.and_eq_true] at hchk
      have hp2' : p2 ∈ rest := by
        rcases List.mem_cons.mp hp2 with rfl | hr
        · omega
        · exact hr
      have hp3' : p3 ∈ rest := by
        rcases List.mem_cons.mp hp3 with rfl | hr
        · omega
        · exact hr
      have hp4' : p4 ∈ rest := by
        rcases List.mem_cons.mp hp4 with rfl | hr
        · omega
        · exact hr
      rcases List.mem_cons.mp hp1 with rfl | hr
      · exact checkPow1_sound hs0 hc2 (ascB_tail hasc)
          (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
          8 1 p1 (1 + p1) (pow_one p1).symm (by simp [sigmaPE])
          hchk.1 ha1 hp2' hp2_lt hp3' hp3_lt hp4' ha2 ha3 ha4 hmod1 hmod2 hmod3 hmod4 hdef hdef5 hp12 hp23 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5
      · exact checkP1_sound hs0 rest (ascB_tail hasc)
          (fun x hx => hge2 x (List.mem_cons_of_mem _ hx))
          hchk.2 hr hp1_lt hp2' hp2_lt hp3' hp3_lt hp4' ha1 ha2 ha3 ha4 hmod1 hmod2 hmod3 hmod4 hdef hdef5 hp12 hp23 hp34 hp45 hp5_2 hodd ha5 hn hab hΔ heq hm5

-- Primitive abundance deficiency helpers for m4 and m4 * p5
private lemma m4_and_m4p5_deficient {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 n : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_ge : 47 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha5 : 0 < a5)
    (hn_eq : n = 9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hPrim : ∀ d ∈ n.properDivisors, d.Deficient) :
    (13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) ∧
    (2 ≤ a5 →
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5) := by
  refine ⟨?_, ?_⟩
  · let ml : List (ℕ × ℕ) := [(3, 2), (5, e5), (29, 2), (p1, a1), (p2, a2), (p3, a3), (p4, a4)]
    let m := (ml.map fun ((p, k) : ℕ × ℕ) => p ^ k).prod
    have hm_eq : m = 9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [m, ml]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm_pos : 0 < m := by
      rw [hm_eq]; have h1 := pow_pos (by decide : 0 < 5) e5
      have h2 := pow_pos hp1_p.pos a1; have h3 := pow_pos hp2_p.pos a2
      have h4 := pow_pos hp3_p.pos a3; have h5 := pow_pos hp4_p.pos a4; positivity
    have hm_mem : m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq, ← hm_eq]
      exact ⟨dvd_mul_right m _, lt_mul_of_one_lt_right hm_pos (one_lt_pow₀ hp5_p.one_lt (by omega))⟩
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
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
      · exact hp4_p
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
        13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      have h := sum_divisors_eq_prod_sigmaPE ml hm_pr hm_pw
      dsimp only [m]; rw [h]; dsimp only [ml]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3 : sigmaPE 3 2 = 13 := by decide
      have h29 : sigmaPE 29 2 = 871 := by decide
      rw [h3, h29]; ring
    rw [hm_sig, hm_eq] at hm_div; exact hm_div
  · intro ha5_ge2
    let ml : List (ℕ × ℕ) := [(3, 2), (5, e5), (29, 2), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, 1)]
    let m := (ml.map fun ((p, k) : ℕ × ℕ) => p ^ k).prod
    have hm_eq : m = (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5 := by
      dsimp only [m, ml]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hm_pos : 0 < m := by
      rw [hm_eq]; have h1 := pow_pos (by decide : 0 < 5) e5
      have h2 := pow_pos hp1_p.pos a1; have h3 := pow_pos hp2_p.pos a2
      have h4 := pow_pos hp3_p.pos a3; have h5 := pow_pos hp4_p.pos a4
      have h6 := hp5_p.pos; positivity
    have hm_mem : m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_eq, hm_eq]
      refine ⟨Nat.mul_dvd_mul_left _ (by simpa using Nat.pow_dvd_pow p5 ha5), ?_⟩
      have hp5_lt : p5 < p5 ^ a5 := by
        calc p5 < p5 * p5 := by nlinarith [hp5_p.two_le]
          _ = p5 ^ 2 := by ring
          _ ≤ p5 ^ a5 := Nat.pow_le_pow_right hp5_p.pos ha5_ge2
      exact Nat.mul_lt_mul_of_pos_left hp5_lt (by
        have h1 := pow_pos (by decide : 0 < 5) e5
        have h2 := pow_pos hp1_p.pos a1; have h3 := pow_pos hp2_p.pos a2
        have h4 := pow_pos hp3_p.pos a3; have h5 := pow_pos hp4_p.pos a4; positivity)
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
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
      · exact hp4_p
      · exact hp5_p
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
        13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) := by
      have h := sum_divisors_eq_prod_sigmaPE ml hm_pr hm_pw
      dsimp only [m]; rw [h]; dsimp only [ml]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have h3 : sigmaPE 3 2 = 13 := by decide
      have h29 : sigmaPE 29 2 = 871 := by decide
      have h5 : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
      rw [h3, h29, h5]; ring
    rw [hm_sig, hm_eq] at hm_div; linarith

private lemma refute_delta_36
    {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 n : ℕ}
    (he5_lo : 2 ≤ e5)
    (hp1_lo : 47 ≤ p1) (hp2_lo : 53 ≤ p2) (hp3_lo : 59 ≤ p3) (hp4_lo : 61 ≤ p4) (hp5_lo : 67 ≤ p5)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3) (hp4_odd : Odd p4) (hp5_odd : Odd p5)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) (ha5 : 0 < a5)
    (hn_eq : n = 9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hn_lt : n < LIMIT)
    (hn_odd : Odd n)
    (hsig_add : ∑ d ∈ n.divisors, d = 2 * n + 36) : False := by
  have hn4 : ¬ (4 ∣ ∑ d ∈ n.divisors, d) := by
    intro h4
    rcases hn_odd with ⟨u, hu⟩
    rcases h4 with ⟨w, hw⟩
    omega
  have hnot_two_odd : ∀ {x y : ℕ}, x * y ∣ ∑ d ∈ n.divisors, d → 2 ∣ x → ¬ (2 ∣ y) := by
    intro x y hxy hx hy
    exact hn4 (dvd_trans (Nat.mul_dvd_mul hx hy) hxy)
  have hodd_even : ∀ {p e : ℕ}, Odd p → e % 2 = 1 → 2 ∣ sigmaPE p e := by
    intro p e hp he
    have := sigmaPE_mod_two hp e
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h12 : ¬ (a1 % 2 = 1 ∧ a2 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩) (hodd_even hp1_odd h) (hodd_even hp2_odd h')
  have h13 : ¬ (a1 % 2 = 1 ∧ a3 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩) (hodd_even hp1_odd h) (hodd_even hp3_odd h')
  have h14 : ¬ (a1 % 2 = 1 ∧ a4 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩) (hodd_even hp1_odd h) (hodd_even hp4_odd h')
  have h15 : ¬ (a1 % 2 = 1 ∧ a5 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩) (hodd_even hp1_odd h) (hodd_even hp5_odd h')
  have h23 : ¬ (a2 % 2 = 1 ∧ a3 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩) (hodd_even hp2_odd h) (hodd_even hp3_odd h')
  have h24 : ¬ (a2 % 2 = 1 ∧ a4 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩) (hodd_even hp2_odd h) (hodd_even hp4_odd h')
  have h25 : ¬ (a2 % 2 = 1 ∧ a5 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩) (hodd_even hp2_odd h) (hodd_even hp5_odd h')
  have h34 : ¬ (a3 % 2 = 1 ∧ a4 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p5 a5, by ring⟩) (hodd_even hp3_odd h) (hodd_even hp4_odd h')
  have h35 : ¬ (a3 % 2 = 1 ∧ a5 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4, by ring⟩) (hodd_even hp3_odd h) (hodd_even hp5_odd h')
  have h45 : ¬ (a4 % 2 = 1 ∧ a5 % 2 = 1) := fun ⟨h, h'⟩ => hnot_two_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩) (hodd_even hp4_odd h) (hodd_even hp5_odd h')
  have hb5 : 9 * 5 ^ 2 * 841 ≤ 9 * 5 ^ e5 * 841 :=
    Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) he5_lo))
  have h1_1 : 47 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have h2_1 : 53 ≤ p2 ^ a2 := le_trans hp2_lo (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have h3_1 : 59 ≤ p3 ^ a3 := le_trans hp3_lo (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
  have h4_1 : 61 ≤ p4 ^ a4 := le_trans hp4_lo (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4)
  have h5_1 : 67 ≤ p5 ^ a5 := le_trans hp5_lo (by simpa using Nat.pow_le_pow_right hp5_p.pos ha5)
  have hkill : 9 * 5 ^ 2 * 841 * (47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67) ≤ n → False := by
    intro hle
    have hcap : LIMIT ≤ 9 * 5 ^ 2 * 841 * (47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67) := by norm_num [LIMIT]
    exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
  have hprod : 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    rcases Nat.mod_two_eq_zero_or_one a1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one a2 with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one a3 with h3 | h3 <;>
    rcases Nat.mod_two_eq_zero_or_one a4 with h4 | h4 <;>
    rcases Nat.mod_two_eq_zero_or_one a5 with h5 | h5
    · have q1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ a1))
      have q2 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ a2))
      have q3 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ a3))
      have q4 := le_trans (Nat.pow_le_pow_left hp4_lo 2) (Nat.pow_le_pow_right hp4_p.pos (by omega : 2 ≤ a4))
      calc 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ≤ 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 := le_rfl
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q1 q2) q3) q4) h5_1
    · have q1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ a1))
      have q2 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ a2))
      have q3 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ a3))
      have q4 := le_trans (Nat.pow_le_pow_left hp4_lo 2) (Nat.pow_le_pow_right hp4_p.pos (by omega : 2 ≤ a4))
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q1 q2) q3) q4) h5_1
    · have q1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ a1))
      have q2 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ a2))
      have q3 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ a3))
      have q5 := le_trans (Nat.pow_le_pow_left hp5_lo 2) (Nat.pow_le_pow_right hp5_p.pos (by omega : 2 ≤ a5))
      calc 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ≤ 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 * 67 ^ 2 := by norm_num
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q1 q2) q3) h4_1) q5
    · exact False.elim (h45 ⟨h4, h5⟩)
    · have q1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ a1))
      have q2 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ a2))
      have q4 := le_trans (Nat.pow_le_pow_left hp4_lo 2) (Nat.pow_le_pow_right hp4_p.pos (by omega : 2 ≤ a4))
      have q5 := le_trans (Nat.pow_le_pow_left hp5_lo 2) (Nat.pow_le_pow_right hp5_p.pos (by omega : 2 ≤ a5))
      calc 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ≤ 47 ^ 2 * 53 ^ 2 * 59 * 61 ^ 2 * 67 ^ 2 := by norm_num
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q1 q2) h3_1) q4) q5
    · exact False.elim (h35 ⟨h3, h5⟩)
    · exact False.elim (h34 ⟨h3, h4⟩)
    · exact False.elim (h34 ⟨h3, h4⟩)
    · have q1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos (by omega : 2 ≤ a1))
      have q3 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ a3))
      have q4 := le_trans (Nat.pow_le_pow_left hp4_lo 2) (Nat.pow_le_pow_right hp4_p.pos (by omega : 2 ≤ a4))
      have q5 := le_trans (Nat.pow_le_pow_left hp5_lo 2) (Nat.pow_le_pow_right hp5_p.pos (by omega : 2 ≤ a5))
      calc 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ≤ 47 ^ 2 * 53 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 := by norm_num
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul q1 h2_1) q3) q4) q5
    · exact False.elim (h25 ⟨h2, h5⟩)
    · exact False.elim (h24 ⟨h2, h4⟩)
    · exact False.elim (h24 ⟨h2, h4⟩)
    · exact False.elim (h23 ⟨h2, h3⟩)
    · exact False.elim (h23 ⟨h2, h3⟩)
    · exact False.elim (h23 ⟨h2, h3⟩)
    · exact False.elim (h23 ⟨h2, h3⟩)
    · have q2 := le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos (by omega : 2 ≤ a2))
      have q3 := le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos (by omega : 2 ≤ a3))
      have q4 := le_trans (Nat.pow_le_pow_left hp4_lo 2) (Nat.pow_le_pow_right hp4_p.pos (by omega : 2 ≤ a4))
      have q5 := le_trans (Nat.pow_le_pow_left hp5_lo 2) (Nat.pow_le_pow_right hp5_p.pos (by omega : 2 ≤ a5))
      calc 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ≤ 47 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 := by norm_num
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_1 q2) q3) q4) q5
    · exact False.elim (h15 ⟨h1, h5⟩)
    · exact False.elim (h14 ⟨h1, h4⟩)
    · exact False.elim (h14 ⟨h1, h4⟩)
    · exact False.elim (h13 ⟨h1, h3⟩)
    · exact False.elim (h13 ⟨h1, h3⟩)
    · exact False.elim (h13 ⟨h1, h3⟩)
    · exact False.elim (h13 ⟨h1, h3⟩)
    · exact False.elim (h12 ⟨h1, h2⟩)
    · exact False.elim (h12 ⟨h1, h2⟩)
    · exact False.elim (h12 ⟨h1, h2⟩)
    · exact False.elim (h12 ⟨h1, h2⟩)
    · exact False.elim (h12 ⟨h1, h2⟩)
    · exact False.elim (h12 ⟨h1, h2⟩)
    · exact False.elim (h12 ⟨h1, h2⟩)
    · exact False.elim (h12 ⟨h1, h2⟩)
  exact hkill (by rw [hn_eq]; calc 9 * 5 ^ 2 * 841 * (47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67)
      ≤ (9 * 5 ^ e5 * 841) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := Nat.mul_le_mul hb5 hprod
    _ = 9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by ring)

private lemma refute_delta_2_22
    {e5 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 n Δ : ℕ}
    (he5_lo : 2 ≤ e5)
    (hp1_lo : 47 ≤ p1) (hp2_lo : 53 ≤ p2) (hp3_lo : 59 ≤ p3) (hp4_lo : 61 ≤ p4) (hp5_lo : 67 ≤ p5)
    (hp1_lt : p1 < 71) (hp2_lt : p2 < 87) (hp3_lt : p3 < 111) (hp4_lt : p4 < 210)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp5_odd : Odd p5)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) (ha5 : 0 < a5)
    (hn_eq : n = 9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hn_lt : n < LIMIT)
    (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hsig_add : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (hΔ : Δ = 2 ∨ Δ = 22)
    (hPrim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have h3_n : 3 ∣ n := by rw [hn_eq]; exact ⟨3 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
  have h5_n : 5 ∣ n := by
    have : 5 ∣ 5 ^ e5 := dvd_pow_self 5 (by omega)
    rw [hn_eq]; rcases this with ⟨q, hq⟩; exact ⟨9 * q * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hq]; ring⟩
  have h29_n : 29 ∣ n := by rw [hn_eq]; exact ⟨9 * 5 ^ e5 * 29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
  have hn3 : ¬ (3 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h3_n (by omega) hsig_add
  have hn5 : ¬ (5 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h5_n (by omega) hsig_add
  have hn29 : ¬ (29 ∣ ∑ d ∈ n.divisors, d) := dvd_sigma_mod_ne h29_n (by omega) hsig_add
  have hndvd_fac : ∀ {x : ℕ}, x ∣ ∑ d ∈ n.divisors, d →
      x % 3 ≠ 0 ∧ x % 5 ≠ 0 ∧ x % 29 ≠ 0 := fun hx =>
    ⟨fun h => hn3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx),
     fun h => hn5 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx),
     fun h => hn29 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hx)⟩
  have hd_5 : sigmaPE 5 e5 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hd_1 : sigmaPE p1 a1 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hd_2 : sigmaPE p2 a2 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hd_3 : sigmaPE p3 a3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hd_4 : sigmaPE p4 a4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩
  have hd_5p : sigmaPE p5 a5 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  have he5_ev : e5 % 2 = 0 := by
    by_contra ho; exact hn3 (dvd_trans (sigmaPE_mod3_odd (by decide : 5 % 3 = 2) (by omega)) hd_5)
  have h1_pow : 47 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1)
  have h2_pow : 53 ≤ p2 ^ a2 := le_trans hp2_lo (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2)
  have h3_pow : 59 ≤ p3 ^ a3 := le_trans hp3_lo (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3)
  have h4_pow : 61 ≤ p4 ^ a4 := le_trans hp4_lo (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4)
  have h5_pow : 67 ≤ p5 ^ a5 := le_trans hp5_lo (by simpa using Nat.pow_le_pow_right hp5_p.pos ha5)
  have he5_lt12 : e5 < 12 := by
    by_contra hge
    have hle : 9 * 5 ^ 12 * 841 * 47 * 53 * 59 * 61 * 67 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega))))
        h1_pow) h2_pow) h3_pow) h4_pow) h5_pow
    have hcap : LIMIT ≤ 9 * 5 ^ 12 * 841 * 47 * 53 * 59 * 61 * 67 := by norm_num [LIMIT]
    exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
  have hdef_pair := m4_and_m4p5_deficient hp1_p hp2_p hp3_p hp4_p hp5_p hp1_lo hp12 hp23 hp34 hp45 ha5 hn_eq hPrim
  have hm1 := mem_primes210 hp1_p hp1_lo (by omega)
  have hm2 := mem_primes210 hp2_p (by omega) (by omega)
  have hm3 := mem_primes210 hp3_p (by omega) (by omega)
  have hm4 := mem_primes210 hp4_p (by omega) hp4_lt
  have hmod1 := hndvd_fac hd_1
  have hmod2 := hndvd_fac hd_2
  have hmod3 := hndvd_fac hd_3
  have hmod4 := hndvd_fac hd_4
  have hm5_a1 : a5 = 1 → p5 % 3 ≠ 2 ∧ p5 % 5 ≠ 4 ∧ p5 % 29 ≠ 28 := by
    intro ha5_1
    have hm := hndvd_fac (ha5_1 ▸ hd_5p)
    have hsp : sigmaPE p5 1 = p5 + 1 := by simp [sigmaPE]; ring
    rw [hsp] at hm; omega
  have hodd5 : p5 % 2 = 1 := Nat.odd_iff.mp hp5_odd
  have he5_cases : e5 = 2 ∨ e5 = 4 ∨ e5 = 6 ∨ e5 = 8 ∨ e5 = 10 := by omega
  rcases he5_cases with rfl | rfl | rfl | rfl | rfl
  · exact checkP1_sound (by decide) primes210 primes210_asc primes210_ge2 cert_e5_2.down
      hm1 hp1_lt hm2 hp2_lt hm3 hp3_lt hm4 ha1 ha2 ha3 ha4 hmod1 hmod2 hmod3 hmod4 hdef_pair.1 hdef_pair.2 hp12 hp23 hp34 hp45
      hp5_p.two_le hodd5 ha5 (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
      hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm5_a1
  · exact checkP1_sound (by decide) primes210 primes210_asc primes210_ge2 cert_e5_4.down
      hm1 hp1_lt hm2 hp2_lt hm3 hp3_lt hm4 ha1 ha2 ha3 ha4 hmod1 hmod2 hmod3 hmod4 hdef_pair.1 hdef_pair.2 hp12 hp23 hp34 hp45
      hp5_p.two_le hodd5 ha5 (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
      hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm5_a1
  · exact checkP1_sound (by decide) primes210 primes210_asc primes210_ge2 cert_e5_6.down
      hm1 hp1_lt hm2 hp2_lt hm3 hp3_lt hm4 ha1 ha2 ha3 ha4 hmod1 hmod2 hmod3 hmod4 hdef_pair.1 hdef_pair.2 hp12 hp23 hp34 hp45
      hp5_p.two_le hodd5 ha5 (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
      hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm5_a1
  · exact checkP1_sound (by decide) primes210 primes210_asc primes210_ge2 cert_e5_8.down
      hm1 hp1_lt hm2 hp2_lt hm3 hp3_lt hm4 ha1 ha2 ha3 ha4 hmod1 hmod2 hmod3 hmod4 hdef_pair.1 hdef_pair.2 hp12 hp23 hp34 hp45
      hp5_p.two_le hodd5 ha5 (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
      hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm5_a1
  · exact checkP1_sound (by decide) primes210 primes210_asc primes210_ge2 cert_e5_10.down
      hm1 hp1_lt hm2 hp2_lt hm3 hp3_lt hm4 ha1 ha2 ha3 ha4 hmod1 hmod2 hmod3 hmod4 hdef_pair.1 hdef_pair.2 hp12 hp23 hp34 hp45
      hp5_p.two_le hodd5 ha5 (by rw [hn_eq] at hn_lt; exact hn_lt) (by rw [hsig_eq, hn_eq] at hAb_div; exact hAb_div)
      hΔ (by rw [hsig_eq, hn_eq] at hsig_add; exact hsig_add) hm5_a1

lemma box : Closes [(3, 2, true), (5, 2, false), (29, 2, true)] 45 5 (10 ^ 21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p29', e29⟩, xs3, h29, hxs3, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, he5_lo, _⟩
  rcases h29 with ⟨_, rfl, _, he29_eq⟩
  change 2 ≤ e5 at he5_lo
  have he3 : e3 = 2 := (he3_eq rfl).symm
  have he29 : e29 = 2 := (he29_eq rfl).symm
  subst he3; subst he29
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | ⟨⟨p5, a5⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_ge45, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, hp4_odd, ha4_pos,
    hp45, _, hp5_p, hp5_odd, ha5_pos, _⟩
  have hp1_lo : 47 ≤ p1 := prime_gap_47 hp1_p hp1_ge45
  have hp2_lo : 53 ≤ p2 := prime_gap_53 hp2_p (by omega)
  have hp3_lo : 59 ≤ p3 := prime_gap_59 hp3_p (by omega)
  have hp4_lo : 61 ≤ p4 := prime_gap_61 hp4_p (by omega)
  have hp5_lo : 67 ≤ p5 := prime_gap_67 hp5_p (by omega)
  have hn_eq : n = 9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3 : sigmaPE 3 2 = 13 := by decide
    have h29 : sigmaPE 29 2 = 871 := by decide
    rw [h3, h29]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 5) e5
    have h2 := pow_pos hp1_p.pos a1; have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3; have h5 := pow_pos hp4_p.pos a4
    have h6 := pow_pos hp5_p.pos a5; positivity
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact (((((((by decide : Odd 9).mul (Odd.pow (by decide : Odd 5))).mul (by decide : Odd 841)).mul
      (Odd.pow hp1_odd)).mul (Odd.pow hp2_odd)).mul
      (Odd.pow hp3_odd)).mul (Odd.pow hp4_odd)).mul (Odd.pow hp5_odd)
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hAb_raw : 2 * (9 * 5 ^ e5 * 841 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hp1_lt : p1 < 71 := p1_lt_71 hp12 hp23 hp34 hp45 hAb_raw
  have hp2_lt : p2 < 87 := p2_lt_87 hp1_lo hp23 hp34 hp45 hAb_raw
  have hp3_lt : p3 < 111 := p3_lt_111 hp1_lo hp2_lo hp34 hp45 hAb_raw
  have hp4_lt : p4 < 210 := p4_lt_210 hp1_lo hp2_lo hp3_lo hp45 hAb_raw
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n with hΔ_def
  have hsig_add : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 37 ≤ Δ
    · set d0 := 9 * 5 ^ e5 * 29 ^ 2 with hd0_def
      obtain ⟨A0, hA0_sub, U0, hU0_rat, hA0_cov⟩ := lift_e5 e5 he5_lo
      have hd0_pos : 0 < d0 := by
        rw [hd0_def]; have h1 := pow_pos (by decide : 0 < 5) e5; positivity
      have hd0_ge : 189225 ≤ d0 := by
        rw [hd0_def]
        have h5 : 5 ^ 2 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide : 0 < 5) he5_lo
        calc 189225 = 9 * 5 ^ 2 * 29 ^ 2 := by decide
          _ ≤ 9 * 5 ^ e5 * 29 ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 h5)
      have hndvd_d0 : ∀ p, p.Prime → 47 ≤ p → ¬ p ∣ d0 := by
        intro p hp hpg hd
        rw [hd0_def] at hd
        rcases hp.dvd_mul.mp hd with h1 | h29
        · rcases hp.dvd_mul.mp h1 with h9 | h5
          · have := Nat.le_of_dvd (by decide) h9; omega
          · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5); omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h29); omega
      have h1_pow : 47 ≤ p1 ^ a1 := le_trans hp1_lo (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
      have h2_pow : 53 ≤ p2 ^ a2 := le_trans hp2_lo (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
      have h3_pow : 59 ≤ p3 ^ a3 := le_trans hp3_lo (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
      have h4_pow : 61 ≤ p4 ^ a4 := le_trans hp4_lo (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
      have h5_pow : 67 ≤ p5 ^ a5 := le_trans hp5_lo (by simpa using Nat.pow_le_pow_right hp5_p.pos ha5_pos)
      have hp5_lt : p5 < 1000000000 := by
        by_contra hge
        have hle : 189225 * 47 * 53 * 59 * 61 * 1000000000 ≤ n := by
          have hn' : n = d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by rw [hn_eq, hd0_def]; ring
          rw [hn']
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd0_ge h1_pow) h2_pow) h3_pow) h4_pow)
            (le_trans (by omega : 1000000000 ≤ p5) (by simpa using Nat.pow_le_pow_right hp5_p.pos ha5_pos))
        have hcap : LIMIT ≤ 189225 * 47 * 53 * 59 * 61 * 1000000000 := by norm_num [LIMIT]
        exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
      have hU0_ge : 160841 ≤ U0 := by omega
      obtain ⟨A1, hA1_sub, hA1_cov⟩ := covers1_mul_prime_pow hA0_sub hd0_pos hp1_p (hndvd_d0 p1 hp1_p hp1_lo)
        (by omega) hA0_cov a1 ha1_pos
      have hU1_rat : 85 * (d0 * p1 ^ a1) ≤ 100 * (U0 * p1 ^ a1) := by
        calc 85 * (d0 * p1 ^ a1) = (85 * d0) * p1 ^ a1 := by ring
          _ ≤ (100 * U0) * p1 ^ a1 := Nat.mul_le_mul_right _ hU0_rat
          _ = 100 * (U0 * p1 ^ a1) := by ring
      have hnd2 : ¬ p2 ∣ d0 * p1 ^ a1 := by
        intro h; rcases hp2_p.dvd_mul.mp h with h0 | h1
        · exact hndvd_d0 p2 hp2_p (by omega) h0
        · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow h1); omega
      obtain ⟨A2, hA2_sub, hA2_cov⟩ := covers1_mul_prime_pow hA1_sub (Nat.mul_pos hd0_pos (pow_pos hp1_p.pos a1))
        hp2_p hnd2 (by have : 160841 * 47 ≤ U0 * p1 ^ a1 := Nat.mul_le_mul hU0_ge h1_pow; omega) hA1_cov a2 ha2_pos
      have hU2_rat : 85 * (d0 * p1 ^ a1 * p2 ^ a2) ≤ 100 * (U0 * p1 ^ a1 * p2 ^ a2) := by
        calc 85 * (d0 * p1 ^ a1 * p2 ^ a2) = (85 * (d0 * p1 ^ a1)) * p2 ^ a2 := by ring
          _ ≤ (100 * (U0 * p1 ^ a1)) * p2 ^ a2 := Nat.mul_le_mul_right _ hU1_rat
          _ = 100 * (U0 * p1 ^ a1 * p2 ^ a2) := by ring
      have hnd3 : ¬ p3 ∣ d0 * p1 ^ a1 * p2 ^ a2 := by
        intro h; rcases hp3_p.dvd_mul.mp h with h01 | h2
        · rcases hp3_p.dvd_mul.mp h01 with h0 | h1
          · exact hndvd_d0 p3 hp3_p (by omega) h0
          · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow h1); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow h2); omega
      have hst3 : 37 * (p3 + 1) ≤ U0 * p1 ^ a1 * p2 ^ a2 + 1 := by
        have h1 : 160841 * 47 * 53 ≤ U0 * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul (Nat.mul_le_mul hU0_ge h1_pow) h2_pow
        omega
      obtain ⟨A3, hA3_sub, hA3_cov⟩ := covers1_mul_prime_pow hA2_sub
        (Nat.mul_pos (Nat.mul_pos hd0_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos a2))
        hp3_p hnd3 hst3 hA2_cov a3 ha3_pos
      have hU3_rat : 85 * (d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) ≤ 100 * (U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
        calc 85 * (d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) = (85 * (d0 * p1 ^ a1 * p2 ^ a2)) * p3 ^ a3 := by ring
          _ ≤ (100 * (U0 * p1 ^ a1 * p2 ^ a2)) * p3 ^ a3 := Nat.mul_le_mul_right _ hU2_rat
          _ = 100 * (U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      have hnd4 : ¬ p4 ∣ d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
        intro h; rcases hp4_p.dvd_mul.mp h with h012 | h3
        · rcases hp4_p.dvd_mul.mp h012 with h01 | h2
          · rcases hp4_p.dvd_mul.mp h01 with h0 | h1
            · exact hndvd_d0 p4 hp4_p (by omega) h0
            · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp (hp4_p.dvd_of_dvd_pow h1); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow h2); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow h3); omega
      have hst4 : 37 * (p4 + 1) ≤ U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 + 1 := by
        have h1 : 160841 * 47 * 53 * 59 ≤ U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU0_ge h1_pow) h2_pow) h3_pow
        omega
      obtain ⟨A4, hA4_sub, hA4_cov⟩ := covers1_mul_prime_pow hA3_sub
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd0_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos a2)) (pow_pos hp3_p.pos a3))
        hp4_p hnd4 hst4 hA3_cov a4 ha4_pos
      have hU4_rat : 85 * (d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) ≤
          100 * (U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
        calc 85 * (d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
            = (85 * (d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * p4 ^ a4 := by ring
          _ ≤ (100 * (U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * p4 ^ a4 := Nat.mul_le_mul_right _ hU3_rat
          _ = 100 * (U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
      have hnd5 : ¬ p5 ∣ d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        intro h; rcases hp5_p.dvd_mul.mp h with h0123 | h4
        · rcases hp5_p.dvd_mul.mp h0123 with h012 | h3
          · rcases hp5_p.dvd_mul.mp h012 with h01 | h2
            · rcases hp5_p.dvd_mul.mp h01 with h0 | h1
              · exact hndvd_d0 p5 hp5_p (by omega) h0
              · have := (Nat.prime_dvd_prime_iff_eq hp5_p hp1_p).mp (hp5_p.dvd_of_dvd_pow h1); omega
            · have := (Nat.prime_dvd_prime_iff_eq hp5_p hp2_p).mp (hp5_p.dvd_of_dvd_pow h2); omega
          · have := (Nat.prime_dvd_prime_iff_eq hp5_p hp3_p).mp (hp5_p.dvd_of_dvd_pow h3); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp5_p hp4_p).mp (hp5_p.dvd_of_dvd_pow h4); omega
      have hst5 : 37 * (p5 + 1) ≤ U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 + 1 := by
        have h1 : 160841 * 47 * 53 * 59 * 61 ≤ U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU0_ge h1_pow) h2_pow) h3_pow) h4_pow
        omega
      obtain ⟨A5, hA5_sub, hA5_cov⟩ := covers1_mul_prime_pow hA4_sub
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd0_pos (pow_pos hp1_p.pos a1))
          (pow_pos hp2_p.pos a2)) (pow_pos hp3_p.pos a3)) (pow_pos hp4_p.pos a4))
        hp5_p hnd5 hst5 hA4_cov a5 ha5_pos
      have hn_d0 : n = d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by rw [hn_eq, hd0_def]; ring
      have hU5_rat : 85 * n ≤ 100 * (U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
        rw [hn_d0]
        calc 85 * (d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
            = (85 * (d0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * p5 ^ a5 := by ring
          _ ≤ (100 * (U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * p5 ^ a5 := Nat.mul_le_mul_right _ hU4_rat
          _ = 100 * (U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
      have hsig_205 : 100 * (∑ d ∈ n.divisors, d) < 205 * n := by
        rw [hsig_eq, hn_eq]
        exact sigma_lt_205_100 hp1_lo hp2_lo hp3_lo hp4_lo hp5_lo
      have hDel_le : Δ ≤ U0 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by omega
      obtain ⟨T, hT, hs⟩ := hA5_cov Δ hDel_big hDel_le
      exact ⟨T, hT.trans (by rwa [← hn_d0] at hA5_sub), hs⟩
    · -- Small Delta < 37
      have hΔ_even : Δ % 2 = 0 := by
        have hsig_even : (∑ d ∈ n.divisors, d) % 2 = 0 := by
          by_contra hodd_s
          have hev : ∀ p e, Odd p → sigmaPE p e ∣ ∑ d ∈ n.divisors, d → 2 ∣ e := by
            intro p e hp hdvd
            have hne : sigmaPE p e % 2 ≠ 0 := fun h0 => by
              have : 2 ∣ ∑ d ∈ n.divisors, d := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hdvd; omega
            have := sigmaPE_mod_two hp e; omega
          have ha1_2 : 2 ≤ a1 := by
            have := hev p1 a1 hp1_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩); omega
          have ha2_2 : 2 ≤ a2 := by
            have := hev p2 a2 hp2_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩); omega
          have ha3_2 : 2 ≤ a3 := by
            have := hev p3 a3 hp3_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩); omega
          have ha4_2 : 2 ≤ a4 := by
            have := hev p4 a4 hp4_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩); omega
          have ha5_2 : 2 ≤ a5 := by
            have := hev p5 a5 hp5_odd (by rw [hsig_eq]; exact ⟨13 * sigmaPE 5 e5 * 871 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩); omega
          have hle : 9 * 5 ^ 2 * 841 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 ≤ n := by
            rw [hn_eq]
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_right 841 (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) he5_lo)))
              (le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right hp1_p.pos ha1_2)))
              (le_trans (Nat.pow_le_pow_left hp2_lo 2) (Nat.pow_le_pow_right hp2_p.pos ha2_2)))
              (le_trans (Nat.pow_le_pow_left hp3_lo 2) (Nat.pow_le_pow_right hp3_p.pos ha3_2)))
              (le_trans (Nat.pow_le_pow_left hp4_lo 2) (Nat.pow_le_pow_right hp4_p.pos ha4_2)))
              (le_trans (Nat.pow_le_pow_left hp5_lo 2) (Nat.pow_le_pow_right hp5_p.pos ha5_2))
          have hcap : LIMIT ≤ 9 * 5 ^ 2 * 841 * 47 ^ 2 * 53 ^ 2 * 59 ^ 2 * 61 ^ 2 * 67 ^ 2 := by norm_num [LIMIT]
          exact absurd (lt_of_le_of_lt (le_trans hcap hle) hn_lt) (lt_irrefl _)
        omega
      by_cases h36 : Δ = 36
      · exact False.elim (refute_delta_36 he5_lo hp1_lo hp2_lo hp3_lo hp4_lo hp5_lo
          hp1_p hp2_p hp3_p hp4_p hp5_p hp1_odd hp2_odd hp3_odd hp4_odd hp5_odd
          ha1_pos ha2_pos ha3_pos ha4_pos ha5_pos hn_eq hsig_eq hn_lt hn_odd (h36 ▸ hsig_add))
      by_cases h2_22 : Δ = 2 ∨ Δ = 22
      · exact False.elim (refute_delta_2_22 he5_lo hp1_lo hp2_lo hp3_lo hp4_lo hp5_lo
          hp1_lt hp2_lt hp3_lt hp4_lt hp12 hp23 hp34 hp45
          hp1_p hp2_p hp3_p hp4_p hp5_p hp5_odd ha1_pos ha2_pos ha3_pos ha4_pos ha5_pos
          hn_eq hsig_eq hn_lt hAb_div hsig_add h2_22 hPrim)
      obtain ⟨A0, hA0_sub, _, hA0_small⟩ := baseM0_covers
      obtain ⟨T, hT, hs⟩ := hA0_small Δ (by omega) (by omega) (by omega) (by omega) (by omega) h36
      have hM0_dvd : 189225 ∣ n := by
        rw [hn_eq]
        have h5 : 5 ^ 2 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5_lo
        have hm : 189225 = 9 * 5 ^ 2 * 841 := by decide
        rw [hm]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left 9 h5) 841) _) _) _) _) _
      have hM0_le : 189225 ≤ n := Nat.le_of_dvd hn_pos hM0_dvd
      have hA0_n : A0 ⊆ n.properDivisors := fun d hd => by
        have hm := Nat.mem_properDivisors.mp (hA0_sub hd)
        rw [Nat.mem_properDivisors]
        exact ⟨dvd_trans hm.1 hM0_dvd, lt_of_lt_of_le hm.2 hM0_le⟩
      exact ⟨T, hT.trans hA0_n, hs⟩
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Box29

end Erdos470Boxes29H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 :=
  Erdos470Boxes29H2.Box29.box
