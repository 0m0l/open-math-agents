import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1.H4.R1.H1.R1.H2.R1.H2
via one-sided divisor-subset-sum coverage lifting from BASE = 3^2*5^3*11^2*223 and pure modular/AM-GM refutation of Delta in {2, 7, 22}. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H4.R2.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean (via repo)

namespace Erdos470B223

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

private def BASE : ℕ := 30355875
private def UBASE : ℕ := 30062278

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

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

/- ### Part 3: Verified merged interval-list subset-sum certifier -/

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

/- ### Part 4: One-sided divisor-subset-sum coverage (threshold 23) and multiplicative lifting -/

private def Covers (k U : ℕ) : Prop :=
  ∀ t, 23 ≤ t → t ≤ U → ∃ T ⊆ k.properDivisors, ∑ d ∈ T, d = t

private lemma properDivisors_subset_mul {k q : ℕ} (hq : 1 ≤ q) :
    k.properDivisors ⊆ (k * q).properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  refine ⟨dvd_mul_of_dvd_left hd.1 q, lt_of_lt_of_le hd.2 (Nat.le_mul_of_pos_right k hq)⟩

private lemma covers_mul_with_coprime_block {k U q : ℕ} {D : Finset ℕ} {lo : ℕ}
    (hk : 0 < k) (hq : 2 ≤ q)
    (hcov : Covers k U)
    (hD_sub : ∀ d ∈ D, d ∣ k ∧ ¬ q ∣ d)
    (hD_cov : ∀ r, lo ≤ r → r < lo + q → ∃ T ⊆ D, ∑ d ∈ T, d = r)
    (hU : 23 * q + lo + q ≤ U) :
    Covers (k * q) (U * q) := by
  intro t ht1 ht2
  by_cases hlow : t ≤ U
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_mul (by omega)), hs⟩
  · set r0 := (t - lo) % q
    set r := lo + r0
    have hr0_lt : r0 < q := Nat.mod_lt _ (by omega)
    have hr_lo : lo ≤ r := by omega
    have hr_hi : r < lo + q := by omega
    have hq_dvd : q ∣ (t - r) := by
      have hsub : t - r = t - lo - r0 := by omega
      rw [hsub]
      exact ⟨(t - lo) / q, by
        have hdm := Nat.div_add_mod (t - lo) q
        dsimp only [r0]; omega⟩
    set m' := (t - r) / q
    have hqm : q * m' = t - r := Nat.mul_div_cancel' hq_dvd
    have hm'_lo : 23 ≤ m' := by
      have h1 : 23 * q ≤ t - r := by omega
      have h2 : q * 23 ≤ q * m' := by rw [hqm]; linarith
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    have hm'_hi : m' ≤ U := by
      have h2 : q * m' ≤ q * U := by
        rw [hqm]
        have hsub : t - r ≤ t := Nat.sub_le t r
        linarith
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    obtain ⟨T1, hT1, hs1⟩ := hcov m' hm'_lo hm'_hi
    obtain ⟨T2, hT2, hs2⟩ := hD_cov r hr_lo hr_hi
    let T1' := T1.image (· * q)
    have hinj : ∀ x ∈ T1, ∀ y ∈ T1, x * q = y * q → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
    have hdisj : Disjoint T1' T2 := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd1
      exact (hD_sub (x * q) (hT2 hd2)).2 (dvd_mul_left q x)
    have hT1'_sub : T1' ⊆ (k * q).properDivisors := by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      have hxm := Nat.mem_properDivisors.mp (hT1 hx)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_right hxm.1 q, Nat.mul_lt_mul_of_pos_right hxm.2 (by omega)⟩
    have hT2_sub : T2 ⊆ (k * q).properDivisors := by
      intro d hd
      have hdm := hD_sub d (hT2 hd)
      rw [Nat.mem_properDivisors]
      have hd_le : d ≤ k := Nat.le_of_dvd hk hdm.1
      have hk_lt : k < k * q := by nlinarith
      exact ⟨dvd_mul_of_dvd_left hdm.1 q, lt_of_le_of_lt hd_le hk_lt⟩
    have hT1'_sum : ∑ d ∈ T1', d = q * m' := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hs1]; ring
    refine ⟨T1' ∪ T2, Finset.union_subset hT1'_sub hT2_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT1'_sum, hs2]; omega

private lemma covers_mul_pow_with_block {k U q : ℕ} {D : Finset ℕ} {lo : ℕ}
    (hk : 0 < k) (hq : 2 ≤ q)
    (hcov : Covers k U)
    (hD_sub : ∀ d ∈ D, d ∣ k ∧ ¬ q ∣ d)
    (hD_cov : ∀ r, lo ≤ r → r < lo + q → ∃ T ⊆ D, ∑ d ∈ T, d = r)
    (hU : 23 * q + lo + q ≤ U) :
    ∀ e : ℕ, Covers (k * q ^ e) (U * q ^ e)
  | 0 => by simpa using hcov
  | e + 1 => by
    have ih := covers_mul_pow_with_block hk hq hcov hD_sub hD_cov hU e
    have hq_pow_pos : 0 < q ^ e := pow_pos (by omega) e
    have hD_sub' : ∀ d ∈ D, d ∣ k * q ^ e ∧ ¬ q ∣ d := fun d hd =>
      ⟨dvd_mul_of_dvd_left (hD_sub d hd).1 _, (hD_sub d hd).2⟩
    have hU' : 23 * q + lo + q ≤ U * q ^ e :=
      le_trans hU (Nat.le_mul_of_pos_right U hq_pow_pos)
    have hstep := covers_mul_with_coprime_block (Nat.mul_pos hk hq_pow_pos) hq ih hD_sub' hD_cov hU'
    simpa [mul_assoc, pow_succ] using hstep

private lemma covers_mul_coprime_pow {k U q : ℕ}
    (hk : 0 < k) (hq : 2 ≤ q) (hndvd : ¬ q ∣ k)
    (hcov : Covers k U)
    (hU : 23 * q + 23 + q ≤ U)
    (e : ℕ) :
    Covers (k * q ^ e) (U * q ^ e) := by
  refine covers_mul_pow_with_block hk hq hcov (D := k.properDivisors) (lo := 23) ?_ ?_ hU e
  · intro d hd
    have hdm := Nat.mem_properDivisors.mp hd
    exact ⟨hdm.1, fun h => hndvd (dvd_trans h hdm.1)⟩
  · intro r hr1 hr2
    exact hcov r hr1 (by omega)

/- ### Part 5: Four tiny kernel certificates for BASE, sub5, sub11, sub223 -/

private def baseB : List ℕ := [
  10118625, 6071175, 3372875, 2759625, 2023725, 1214235, 919875, 674575, 551925,
  404745, 306625, 250875, 242847, 183975, 136125, 134915, 110385, 83625,
  80949, 61325, 50175, 45375, 36795, 27875, 27225, 26983, 22077,
  16725, 15125, 12375, 12265, 10035, 9075, 7359, 5575, 5445,
  4125, 3345, 3025, 2475, 2453, 2007, 1815, 1375, 1125,
  1115, 1089, 825, 669, 605, 495, 375, 363, 275,
  225, 223, 165, 125, 121, 99, 75, 55, 45,
  33, 25, 15, 11, 9, 5, 3, 1]
private def sub5 : List ℕ := [
  33, 11, 9, 3, 1]
private def sub11 : List ℕ := [
  25, 15, 9, 5, 3, 1]
private def sub223 : List ℕ := [
  75, 55, 45, 33, 25, 15, 11, 9, 5, 3, 1]

private def smallGood : List ℕ := [1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]

private def checkBaseB : Bool :=
  let ivs := subsetSumIvs baseB
  nodupBool baseB &&
  baseB.all (fun d => decide (BASE % d = 0) && decide (d < BASE)) &&
  ivs.any (fun iv => decide (iv.1 ≤ 23) && decide (UBASE ≤ iv.2)) &&
  smallGood.all (fun t => ivs.any (fun iv => decide (iv.1 ≤ t) && decide (t ≤ iv.2)))

private def checkSubQ (q lo : ℕ) (L : List ℕ) : Bool :=
  nodupBool L &&
  L.all (fun d => decide (BASE % d = 0) && decide (d % q ≠ 0)) &&
  (subsetSumIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (lo + q ≤ iv.2))

private lemma ok_baseB : checkBaseB = true := by decide +kernel
private lemma ok_sub5 : checkSubQ 5 42 sub5 = true := by decide +kernel
private lemma ok_sub11 : checkSubQ 11 23 sub11 = true := by decide +kernel
private lemma ok_sub223 : checkSubQ 223 23 sub223 = true := by decide +kernel

private lemma baseB_spec :
    Covers BASE UBASE ∧
    (∀ t ∈ smallGood, ∃ T ⊆ BASE.properDivisors, ∑ d ∈ T, d = t) := by
  have hck := ok_baseB
  dsimp only [checkBaseB] at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨hnd_b, hall⟩, hiv_any⟩, hsmall_all⟩
  have hnd := nodup_of_nodupBool hnd_b
  have hval := validIvs_subsetSumIvs baseB hnd
  have hsub : baseB.toFinset ⊆ BASE.properDivisors := by
    intro d hd
    have hmem := List.mem_toFinset.mp hd
    have hp := List.all_eq_true.mp hall d hmem
    rw [Bool.and_eq_true] at hp
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hp.1), of_decide_eq_true hp.2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hiv_any
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ 23 := of_decide_eq_true hcond.1
    have hhi : UBASE ≤ iv.2 := of_decide_eq_true hcond.2
    intro t ht1 ht2
    obtain ⟨T, hT, hs⟩ := hval iv hiv t (le_trans hlo ht1) (le_trans ht2 hhi)
    exact ⟨T, Finset.Subset.trans hT hsub, hs⟩
  · intro t ht
    have hck_t := List.all_eq_true.mp hsmall_all t ht
    obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hck_t
    rw [Bool.and_eq_true] at hcond
    obtain ⟨T, hT, hs⟩ := hval iv hiv t (of_decide_eq_true hcond.1) (of_decide_eq_true hcond.2)
    exact ⟨T, Finset.Subset.trans hT hsub, hs⟩

private lemma subQ_spec {q lo : ℕ} {L : List ℕ} (hck : checkSubQ q lo L = true) :
    (∀ d ∈ L.toFinset, d ∣ BASE ∧ ¬ q ∣ d) ∧
    (∀ r, lo ≤ r → r < lo + q → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = r) := by
  dsimp only [checkSubQ] at hck
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨hnd_b, hall⟩, hiv_any⟩
  have hnd := nodup_of_nodupBool hnd_b
  have hval := validIvs_subsetSumIvs L hnd
  refine ⟨?_, ?_⟩
  · intro d hd
    have hmem := List.mem_toFinset.mp hd
    have hp := List.all_eq_true.mp hall d hmem
    rw [Bool.and_eq_true] at hp
    refine ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hp.1), fun h => ?_⟩
    have hne : d % q ≠ 0 := of_decide_eq_true hp.2
    exact hne (Nat.mod_eq_zero_of_dvd h)
  · obtain ⟨iv, hiv, hcond⟩ := List.any_eq_true.mp hiv_any
    rw [Bool.and_eq_true] at hcond
    have hlo : iv.1 ≤ lo := of_decide_eq_true hcond.1
    have hhi : lo + q ≤ iv.2 := of_decide_eq_true hcond.2
    intro r hr1 hr2
    exact hval iv hiv r (le_trans hlo hr1) (by omega)

/- ### Part 6: Abundancy upper bound, modular/AM-GM refutation of Delta in {2, 7, 22} -/

private lemma sigma_lt_204_100 {b c d p1 e1 p2 e2 p3 e3 p4 e4 : ℕ}
    (hp1 : 227 ≤ p1) (hp2 : 229 ≤ p2) (hp3 : 233 ≤ p3) (hp4 : 239 ≤ p4) :
    100 * (13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
      sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4) <
    204 * (9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
  have h1 := sigmaPE_mul_sub_lt_of_le (b := 5) (by decide) le_rfl b
  have h2 := sigmaPE_mul_sub_lt_of_le (b := 11) (by decide) le_rfl c
  have h3 := sigmaPE_mul_sub_lt_of_le (b := 223) (by decide) le_rfl d
  have h4 := sigmaPE_mul_sub_lt_of_le (b := 227) (by decide) hp1 e1
  have h5 := sigmaPE_mul_sub_lt_of_le (b := 229) (by decide) hp2 e2
  have h6 := sigmaPE_mul_sub_lt_of_le (b := 233) (by decide) hp3 e3
  have h7 := sigmaPE_mul_sub_lt_of_le (b := 239) (by decide) hp4 e4
  have hm := Nat.mul_lt_mul_of_lt_of_lt
    (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4) h5) h6) h7
  have hconst : 100 * (13 * 5 * 11 * 223 * 227 * 229 * 233 * 239) ≤
      204 * (9 * 4 * 10 * 222 * 226 * 228 * 232 * 238) := by norm_num
  set n := 9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4
  set s := 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
    sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4
  have hfin : (100 * s) * (9 * 4 * 10 * 222 * 226 * 228 * 232 * 238) <
      (204 * n) * (9 * 4 * 10 * 222 * 226 * 228 * 232 * 238) := by
    calc (100 * s) * (9 * 4 * 10 * 222 * 226 * 228 * 232 * 238)
        = (100 * 13 * 9) * ((((((sigmaPE 5 b * 4) * (sigmaPE 11 c * 10)) *
            (sigmaPE 223 d * 222)) * (sigmaPE p1 e1 * 226)) * (sigmaPE p2 e2 * 228)) *
            (sigmaPE p3 e3 * 232) * (sigmaPE p4 e4 * 238)) := by dsimp only [s]; ring
      _ < (100 * 13 * 9) * ((((((5 ^ b * 5) * (11 ^ c * 11)) *
            (223 ^ d * 223)) * (p1 ^ e1 * 227)) * (p2 ^ e2 * 229)) *
            (p3 ^ e3 * 233) * (p4 ^ e4 * 239)) := Nat.mul_lt_mul_of_pos_left hm (by decide)
      _ = n * (100 * (13 * 5 * 11 * 223 * 227 * 229 * 233 * 239)) := by dsimp only [n]; ring
      _ ≤ n * (204 * (9 * 4 * 10 * 222 * 226 * 228 * 232 * 238)) := Nat.mul_le_mul_left n hconst
      _ = (204 * n) * (9 * 4 * 10 * 222 * 226 * 228 * 232 * 238) := by ring
  exact Nat.lt_of_mul_lt_mul_right hfin

private lemma am_gm_3 (x y z : ℕ) : 27 * x * y * z ≤ (x + y + z) ^ 3 := by
  zify
  have h2 : 2 * ((x + y + z : ℤ) ^ 3 - 27 * x * y * z) =
      ((x : ℤ) - y) ^ 2 * (x + y + 7 * z) + ((y : ℤ) - z) ^ 2 * (y + z + 7 * x) +
      ((z : ℤ) - x) ^ 2 * (z + x + 7 * y) := by ring
  nlinarith [sq_nonneg ((x : ℤ) - y), sq_nonneg ((y : ℤ) - z), sq_nonneg ((z : ℤ) - x),
    mul_nonneg (sq_nonneg ((x : ℤ) - y)) (show (0 : ℤ) ≤ x + y + 7 * z by positivity),
    mul_nonneg (sq_nonneg ((y : ℤ) - z)) (show (0 : ℤ) ≤ y + z + 7 * x by positivity),
    mul_nonneg (sq_nonneg ((z : ℤ) - x)) (show (0 : ℤ) ≤ z + x + 7 * y by positivity)]

private lemma sigmaPE_ratio_ge_one (p e : ℕ) (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ sigmaPE p e := by
  cases e with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp [sigmaPE]
    | succ j _ =>
      simp only [sigmaPE]
      have hpow1 : (p + 1) * p ^ (j + 1) = p ^ (j + 2) + p ^ (j + 1) := by ring
      have hpow2 : p ^ (j + 1) ≤ sigmaPE p (j + 1) := sigmaPE_ge_pow p (j + 1)
      linarith

private lemma sigmaPE_ratio_mono (p k e : ℕ) (hke : k ≤ e) :
    sigmaPE p k * p ^ (e - k) ≤ sigmaPE p e := by
  induction e with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; simp [sigmaPE]
  | succ j ih =>
    by_cases hkj : k = j + 1
    · subst hkj; simp
    · have hle : k ≤ j := by omega
      have hsub : j + 1 - k = (j - k) + 1 := by omega
      rw [hsub, pow_succ, ← mul_assoc]
      have h1 : sigmaPE p k * p ^ (j - k) * p ≤ sigmaPE p j * p := Nat.mul_le_mul_right p (ih hle)
      have h2 : sigmaPE p (j + 1) = 1 + p * sigmaPE p j := sigmaPE_succ_eq p j
      linarith

private lemma sigmaPE_mod3_of_mod3_2 {p : ℕ} (hp : p % 3 = 2) :
    ∀ e : ℕ, sigmaPE p e % 3 = if e % 2 = 0 then 1 else 0
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    have ih := sigmaPE_mod3_of_mod3_2 hp e
    rw [sigmaPE_succ_eq, Nat.add_mod, Nat.mul_mod, hp, ih]
    split_ifs <;> omega

private lemma prime_ge227 {p : ℕ} (hp : p.Prime) (h : 225 ≤ p) : 227 ≤ p := by
  by_contra hlt
  have hall : ∀ k ∈ Finset.Ico 225 227, ¬ k.Prime := by decide +kernel
  exact hall p (Finset.mem_Ico.mpr ⟨h, by omega⟩) hp

private lemma prime_ge233 {p : ℕ} (hp : p.Prime) (h : 231 ≤ p) : 233 ≤ p := by
  by_contra hlt
  have hall : ∀ k ∈ Finset.Ico 231 233, ¬ k.Prime := by decide +kernel
  exact hall p (Finset.mem_Ico.mpr ⟨h, by omega⟩) hp

private lemma prime_ge239 {p : ℕ} (hp : p.Prime) (h : 235 ≤ p) : 239 ≤ p := by
  by_contra hlt
  have hall : ∀ k ∈ Finset.Ico 235 239, ¬ k.Prime := by decide +kernel
  exact hall p (Finset.mem_Ico.mpr ⟨h, by omega⟩) hp

/- ### Part 7: Main theorem -/

private lemma refute_delta_2_22 {b c d p1 e1 p2 e2 p3 e3' p4 e4 : ℕ}
    (hb_lo : 3 ≤ b) (hc_lo : 2 ≤ c) (hd_lo : 1 ≤ d)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_ge : 227 ≤ p1) (hp2_ge : 229 ≤ p2) (hp3_ge : 233 ≤ p3) (hp4_ge : 239 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (he1_pos : 0 < e1) (he2_pos : 0 < e2) (he3_pos : 0 < e3') (he4_pos : 0 < e4)
    (hn_lt : 9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 < LIMIT)
    (hm3_sig_lt : 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
      sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' <
      2 * (9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3'))
    (h2_or_22 : 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' * sigmaPE p4 e4 =
        2 * (9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) + 2 ∨
      13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' * sigmaPE p4 e4 =
        2 * (9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) + 22) :
    False := by
  set n := 9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4
  set s := 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
    sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' * sigmaPE p4 e4
  have hp1_pow : p1 ≤ p1 ^ e1 := by simpa using Nat.pow_le_pow_right hp1_p.pos he1_pos
  have hp2_pow : p2 ≤ p2 ^ e2 := by simpa using Nat.pow_le_pow_right hp2_p.pos he2_pos
  have hp3_pow : p3 ≤ p3 ^ e3' := by simpa using Nat.pow_le_pow_right hp3_p.pos he3_pos
  have hp4_pow : p4 ≤ p4 ^ e4 := by simpa using Nat.pow_le_pow_right hp4_p.pos he4_pos
  have h3_n : 3 ∣ n := by
    dsimp only [n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _) _) _) _
  have h3_ndvd_sig : ¬ 3 ∣ s := by
    intro h3s
    rcases h3_n with ⟨u, hu⟩
    rcases h3s with ⟨v, hv⟩
    rcases h2_or_22 with h2 | h22 <;> omega
  have h3_ndvd_5 : ¬ 3 ∣ sigmaPE 5 b := fun h => h3_ndvd_sig (by
    dsimp only [s]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 13) _) _) _) _) _) _)
  have h3_ndvd_11 : ¬ 3 ∣ sigmaPE 11 c := fun h => h3_ndvd_sig (by
    dsimp only [s]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _) _)
  have h3_ndvd_223 : ¬ 3 ∣ sigmaPE 223 d := fun h => h3_ndvd_sig (by
    dsimp only [s]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)
  have h3_ndvd_p1 : ¬ 3 ∣ sigmaPE p1 e1 := fun h => h3_ndvd_sig (by
    dsimp only [s]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h _) _) _) _)
  have h3_ndvd_p2 : ¬ 3 ∣ sigmaPE p2 e2 := fun h => h3_ndvd_sig (by
    dsimp only [s]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have h3_ndvd_p3 : ¬ 3 ∣ sigmaPE p3 e3' := fun h => h3_ndvd_sig (by
    dsimp only [s]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have h3_ndvd_p4 : ¬ 3 ∣ sigmaPE p4 e4 := fun h => h3_ndvd_sig (by
    dsimp only [s]; exact dvd_mul_of_dvd_right h _)
  have hb_even : b % 2 = 0 := by
    have hm := sigmaPE_mod3_of_mod3_2 (p := 5) (by decide) b
    by_contra hodd
    rw [if_neg hodd] at hm
    exact h3_ndvd_5 (Nat.dvd_of_mod_eq_zero hm)
  have hb_ge4 : 4 ≤ b := by omega
  have hc_even : c % 2 = 0 := by
    have hm := sigmaPE_mod3_of_mod3_2 (p := 11) (by decide) c
    by_contra hodd
    rw [if_neg hodd] at hm
    exact h3_ndvd_11 (Nat.dvd_of_mod_eq_zero hm)
  have hd_eq1 : d = 1 := by
    by_contra hne
    by_cases hd2 : d = 2
    · rw [hd2] at h3_ndvd_223
      exact h3_ndvd_223 (by decide)
    · have hd3 : 223 ^ 3 ≤ 223 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have h5p : 5 ^ 3 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hb_lo
      have h11p : 11 ^ 2 ≤ 11 ^ c := Nat.pow_le_pow_right (by decide) hc_lo
      have hle : 9 * 5 ^ 3 * 11 ^ 2 * 223 ^ 3 * 227 * 229 * 233 * 239 ≤ n := by
        dsimp only [n]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5p) h11p) hd3)
          (le_trans hp1_ge hp1_pow)) (le_trans hp2_ge hp2_pow))
          (le_trans hp3_ge hp3_pow)) (le_trans hp4_ge hp4_pow)
      have hlim : LIMIT ≤ 9 * 5 ^ 3 * 11 ^ 2 * 223 ^ 3 * 227 * 229 * 233 * 239 := by norm_num [LIMIT]
      omega
  -- Lower bound sigma(m0)/m0 > 199288/100000 since b >= 4, c >= 2, d = 1
  have hs0_lo : 199288 * (9 * 5 ^ b * 11 ^ c * 223 ^ d) <
      100000 * (13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d) := by
    have h5m := sigmaPE_ratio_mono 5 4 b hb_ge4
    have h11m := sigmaPE_ratio_mono 11 2 c hc_lo
    have h5p : 5 ^ b = 625 * 5 ^ (b - 4) := by
      have : b = (b - 4) + 4 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have h11p : 11 ^ c = 121 * 11 ^ (c - 2) := by
      have : c = (c - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hconst : 199288 * (9 * 625 * 121 * 223) < 100000 * (13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 223 1) := by
      decide
    have hpos : 0 < 5 ^ (b - 4) * 11 ^ (c - 2) := by positivity
    have hm_le := Nat.mul_le_mul h5m h11m
    calc 199288 * (9 * 5 ^ b * 11 ^ c * 223 ^ d)
        = (199288 * (9 * 625 * 121 * 223)) * (5 ^ (b - 4) * 11 ^ (c - 2)) := by
          rw [h5p, h11p, hd_eq1]; ring
      _ < (100000 * (13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 223 1)) * (5 ^ (b - 4) * 11 ^ (c - 2)) :=
          Nat.mul_lt_mul_of_pos_right hconst hpos
      _ = (100000 * 13 * sigmaPE 223 1) * ((sigmaPE 5 4 * 5 ^ (b - 4)) * (sigmaPE 11 2 * 11 ^ (c - 2))) := by ring
      _ ≤ (100000 * 13 * sigmaPE 223 1) * (sigmaPE 5 b * sigmaPE 11 c) := Nat.mul_le_mul_left _ hm_le
      _ = 100000 * (13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d) := by rw [hd_eq1]; ring
  have hprod_lt : 199288 * ((p1 + 1) * (p2 + 1) * (p3 + 1)) < 200000 * (p1 * p2 * p3) := by
    have hp1r := sigmaPE_ratio_ge_one p1 e1 he1_pos
    have hp2r := sigmaPE_ratio_ge_one p2 e2 he2_pos
    have hp3r := sigmaPE_ratio_ge_one p3 e3' he3_pos
    have hpr := Nat.mul_le_mul (Nat.mul_le_mul hp1r hp2r) hp3r
    have hp1_s : p1 ^ e1 = p1 * p1 ^ (e1 - 1) := by cases e1 with | zero => omega | succ k => simp [pow_succ']
    have hp2_s : p2 ^ e2 = p2 * p2 ^ (e2 - 1) := by cases e2 with | zero => omega | succ k => simp [pow_succ']
    have hp3_s : p3 ^ e3' = p3 * p3 ^ (e3' - 1) := by cases e3' with | zero => omega | succ k => simp [pow_succ']
    set m0 := 9 * 5 ^ b * 11 ^ c * 223 ^ d
    set Q := m0 * (p1 ^ (e1 - 1) * p2 ^ (e2 - 1) * p3 ^ (e3' - 1))
    have hQ_pos : 0 < Q := by
      dsimp only [Q, m0]
      have h1 := pow_pos hp1_p.pos (e1 - 1)
      have h2 := pow_pos hp2_p.pos (e2 - 1)
      have h3 := pow_pos hp3_p.pos (e3' - 1)
      positivity
    have hbig : (199288 * ((p1 + 1) * (p2 + 1) * (p3 + 1))) * Q < (200000 * (p1 * p2 * p3)) * Q := by
      calc (199288 * ((p1 + 1) * (p2 + 1) * (p3 + 1))) * Q
          = (199288 * m0) * (((p1 + 1) * p1 ^ (e1 - 1)) * ((p2 + 1) * p2 ^ (e2 - 1)) * ((p3 + 1) * p3 ^ (e3' - 1))) := by
            dsimp only [Q]; ring
        _ < (100000 * (13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d)) *
              (((p1 + 1) * p1 ^ (e1 - 1)) * ((p2 + 1) * p2 ^ (e2 - 1)) * ((p3 + 1) * p3 ^ (e3' - 1))) :=
            Nat.mul_lt_mul_of_pos_right hs0_lo (by
              have h1 := pow_pos hp1_p.pos (e1 - 1)
              have h2 := pow_pos hp2_p.pos (e2 - 1)
              have h3 := pow_pos hp3_p.pos (e3' - 1)
              positivity)
        _ ≤ (100000 * (13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d)) *
              (sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3') := Nat.mul_le_mul_left _ hpr
        _ = 100000 * (13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
              sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3') := by ring
        _ < 100000 * (2 * (m0 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3')) := Nat.mul_lt_mul_of_pos_left hm3_sig_lt (by decide)
        _ = (200000 * (p1 * p2 * p3)) * Q := by
            dsimp only [Q]; rw [hp1_s, hp2_s, hp3_s]; ring
    exact Nat.lt_of_mul_lt_mul_right hbig
  have hp123_gt : 835 ^ 3 < p1 * p2 * p3 := by
    have hsum_lt : 199288 * (p1 * p2 + p1 * p3 + p2 * p3) < 712 * (p1 * p2 * p3) := by
      have hexp : (p1 + 1) * (p2 + 1) * (p3 + 1) =
          p1 * p2 * p3 + (p1 * p2 + p1 * p3 + p2 * p3) + (p1 + p2 + p3 + 1) := by ring
      rw [hexp] at hprod_lt; omega
    have hcube : (199288 * (p1 * p2 + p1 * p3 + p2 * p3)) ^ 3 < (712 * (p1 * p2 * p3)) ^ 3 :=
      Nat.pow_lt_pow_left hsum_lt (by decide)
    have ham := am_gm_3 (p1 * p2) (p1 * p3) (p2 * p3)
    have ham2 : 27 * (p1 * p2 * p3) ^ 2 ≤ (p1 * p2 + p1 * p3 + p2 * p3) ^ 3 := by
      calc 27 * (p1 * p2 * p3) ^ 2 = 27 * (p1 * p2) * (p1 * p3) * (p2 * p3) := by ring
        _ ≤ (p1 * p2 + p1 * p3 + p2 * p3) ^ 3 := ham
    have hconst : 712 ^ 3 * 835 ^ 3 < 27 * 199288 ^ 3 := by norm_num
    by_contra hle
    have h1 : (27 * 199288 ^ 3) * (p1 * p2 * p3) ^ 2 ≤ (199288 * (p1 * p2 + p1 * p3 + p2 * p3)) ^ 3 := by
      calc (27 * 199288 ^ 3) * (p1 * p2 * p3) ^ 2 = 199288 ^ 3 * (27 * (p1 * p2 * p3) ^ 2) := by ring
        _ ≤ 199288 ^ 3 * (p1 * p2 + p1 * p3 + p2 * p3) ^ 3 := Nat.mul_le_mul_left _ ham2
        _ = (199288 * (p1 * p2 + p1 * p3 + p2 * p3)) ^ 3 := by ring
    have h2 : (712 * (p1 * p2 * p3)) ^ 3 ≤ (712 ^ 3 * 835 ^ 3) * (p1 * p2 * p3) ^ 2 := by
      calc (712 * (p1 * p2 * p3)) ^ 3 = (712 ^ 3 * (p1 * p2 * p3)) * (p1 * p2 * p3) ^ 2 := by ring
        _ ≤ (712 ^ 3 * 835 ^ 3) * (p1 * p2 * p3) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h3 : (27 * 199288 ^ 3) * (p1 * p2 * p3) ^ 2 < (712 ^ 3 * 835 ^ 3) * (p1 * p2 * p3) ^ 2 :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le hcube h2)
    have := Nat.lt_of_mul_lt_mul_right h3
    omega
  have hp4_gt : 835 < p4 := by
    by_contra hle
    have h1 : p1 * p2 * p3 ≤ 835 ^ 3 := by
      calc p1 * p2 * p3 ≤ 835 * 835 * 835 :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ = 835 ^ 3 := by ring
    omega
  have hp1234_gt : 835 ^ 4 < p1 * p2 * p3 * p4 := by
    calc 835 ^ 4 = 835 ^ 3 * 835 := by ring
      _ < (p1 * p2 * p3) * p4 := Nat.mul_lt_mul_of_lt_of_lt hp123_gt hp4_gt
  have hb_eq4 : b = 4 := by
    by_contra hne
    have hb6 : 6 ≤ b := by omega
    have h5p : 5 ^ 6 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hb6
    have h11p : 11 ^ 2 ≤ 11 ^ c := Nat.pow_le_pow_right (by decide) hc_lo
    have hle : 9 * 5 ^ 6 * 11 ^ 2 * 223 * 835 ^ 4 ≤ n := by
      dsimp only [n]; rw [hd_eq1, pow_one]
      have hA : 9 * 5 ^ 6 * 11 ^ 2 * 223 ≤ 9 * 5 ^ b * 11 ^ c * 223 :=
        Nat.mul_le_mul_right 223 (Nat.mul_le_mul (Nat.mul_le_mul_left 9 h5p) h11p)
      have hB : 835 ^ 4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
        le_trans (le_of_lt hp1234_gt)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_pow hp2_pow) hp3_pow) hp4_pow)
      calc 9 * 5 ^ 6 * 11 ^ 2 * 223 * 835 ^ 4
          ≤ (9 * 5 ^ b * 11 ^ c * 223) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) := Nat.mul_le_mul hA hB
        _ = 9 * 5 ^ b * 11 ^ c * 223 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by ring
    have hlim : LIMIT ≤ 9 * 5 ^ 6 * 11 ^ 2 * 223 * 835 ^ 4 := by norm_num [LIMIT]
    omega
  have hc_eq2 : c = 2 := by
    by_contra hne
    have hc4 : 4 ≤ c := by omega
    have h11p : 11 ^ 4 ≤ 11 ^ c := Nat.pow_le_pow_right (by decide) hc4
    have hle : 9 * 5 ^ 4 * 11 ^ 4 * 223 * 835 ^ 4 ≤ n := by
      dsimp only [n]; rw [hb_eq4, hd_eq1, pow_one]
      have hA : 9 * 5 ^ 4 * 11 ^ 4 * 223 ≤ 9 * 5 ^ 4 * 11 ^ c * 223 :=
        Nat.mul_le_mul_right 223 (Nat.mul_le_mul_left (9 * 5 ^ 4) h11p)
      have hB : 835 ^ 4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
        le_trans (le_of_lt hp1234_gt)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_pow hp2_pow) hp3_pow) hp4_pow)
      calc 9 * 5 ^ 4 * 11 ^ 4 * 223 * 835 ^ 4
          ≤ (9 * 5 ^ 4 * 11 ^ c * 223) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) := Nat.mul_le_mul hA hB
        _ = 9 * 5 ^ 4 * 11 ^ c * 223 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by ring
    have hlim : LIMIT ≤ 9 * 5 ^ 4 * 11 ^ 4 * 223 * 835 ^ 4 := by norm_num [LIMIT]
    omega
  have h_all_e1 : e1 = 1 ∧ e2 = 1 ∧ e3' = 1 ∧ e4 = 1 := by
    have hmul_lim : 9 * 5 ^ 4 * 11 ^ 2 * 223 * 227 * 835 ^ 4 < n → False := by
      intro hlt
      have hlim : LIMIT ≤ 9 * 5 ^ 4 * 11 ^ 2 * 223 * 227 * 835 ^ 4 := by norm_num [LIMIT]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hne
      have h1 : p1 * 227 ≤ p1 ^ e1 := by
        calc p1 * 227 ≤ p1 * p1 := Nat.mul_le_mul_left p1 hp1_ge
          _ = p1 ^ 2 := by ring
          _ ≤ p1 ^ e1 := Nat.pow_le_pow_right hp1_p.pos (by omega)
      apply hmul_lim; dsimp only [n]; rw [hb_eq4, hc_eq2, hd_eq1, pow_one]
      have hB : 227 * 835 ^ 4 < p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by
        calc 227 * 835 ^ 4 < 227 * (p1 * p2 * p3 * p4) := Nat.mul_lt_mul_of_pos_left hp1234_gt (by decide)
          _ = (p1 * 227) * p2 * p3 * p4 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hp2_pow) hp3_pow) hp4_pow
      calc 9 * 5 ^ 4 * 11 ^ 2 * 223 * 227 * 835 ^ 4
          = (9 * 5 ^ 4 * 11 ^ 2 * 223) * (227 * 835 ^ 4) := by ring
        _ < (9 * 5 ^ 4 * 11 ^ 2 * 223) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) :=
            Nat.mul_lt_mul_of_pos_left hB (by decide)
        _ = 9 * 5 ^ 4 * 11 ^ 2 * 223 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by ring
    · by_contra hne
      have h2 : p2 * 227 ≤ p2 ^ e2 := by
        calc p2 * 227 ≤ p2 * p2 := Nat.mul_le_mul_left p2 (by omega)
          _ = p2 ^ 2 := by ring
          _ ≤ p2 ^ e2 := Nat.pow_le_pow_right hp2_p.pos (by omega)
      apply hmul_lim; dsimp only [n]; rw [hb_eq4, hc_eq2, hd_eq1, pow_one]
      have hB : 227 * 835 ^ 4 < p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by
        calc 227 * 835 ^ 4 < 227 * (p1 * p2 * p3 * p4) := Nat.mul_lt_mul_of_pos_left hp1234_gt (by decide)
          _ = p1 * (p2 * 227) * p3 * p4 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_pow h2) hp3_pow) hp4_pow
      calc 9 * 5 ^ 4 * 11 ^ 2 * 223 * 227 * 835 ^ 4
          = (9 * 5 ^ 4 * 11 ^ 2 * 223) * (227 * 835 ^ 4) := by ring
        _ < (9 * 5 ^ 4 * 11 ^ 2 * 223) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) :=
            Nat.mul_lt_mul_of_pos_left hB (by decide)
        _ = 9 * 5 ^ 4 * 11 ^ 2 * 223 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by ring
    · by_contra hne
      have h3 : p3 * 227 ≤ p3 ^ e3' := by
        calc p3 * 227 ≤ p3 * p3 := Nat.mul_le_mul_left p3 (by omega)
          _ = p3 ^ 2 := by ring
          _ ≤ p3 ^ e3' := Nat.pow_le_pow_right hp3_p.pos (by omega)
      apply hmul_lim; dsimp only [n]; rw [hb_eq4, hc_eq2, hd_eq1, pow_one]
      have hB : 227 * 835 ^ 4 < p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by
        calc 227 * 835 ^ 4 < 227 * (p1 * p2 * p3 * p4) := Nat.mul_lt_mul_of_pos_left hp1234_gt (by decide)
          _ = p1 * p2 * (p3 * 227) * p4 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_pow hp2_pow) h3) hp4_pow
      calc 9 * 5 ^ 4 * 11 ^ 2 * 223 * 227 * 835 ^ 4
          = (9 * 5 ^ 4 * 11 ^ 2 * 223) * (227 * 835 ^ 4) := by ring
        _ < (9 * 5 ^ 4 * 11 ^ 2 * 223) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) :=
            Nat.mul_lt_mul_of_pos_left hB (by decide)
        _ = 9 * 5 ^ 4 * 11 ^ 2 * 223 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by ring
    · by_contra hne
      have h4 : p4 * 227 ≤ p4 ^ e4 := by
        calc p4 * 227 ≤ p4 * p4 := Nat.mul_le_mul_left p4 (by omega)
          _ = p4 ^ 2 := by ring
          _ ≤ p4 ^ e4 := Nat.pow_le_pow_right hp4_p.pos (by omega)
      apply hmul_lim; dsimp only [n]; rw [hb_eq4, hc_eq2, hd_eq1, pow_one]
      have hB : 227 * 835 ^ 4 < p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by
        calc 227 * 835 ^ 4 < 227 * (p1 * p2 * p3 * p4) := Nat.mul_lt_mul_of_pos_left hp1234_gt (by decide)
          _ = p1 * p2 * p3 * (p4 * 227) := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_pow hp2_pow) hp3_pow) h4
      calc 9 * 5 ^ 4 * 11 ^ 2 * 223 * 227 * 835 ^ 4
          = (9 * 5 ^ 4 * 11 ^ 2 * 223) * (227 * 835 ^ 4) := by ring
        _ < (9 * 5 ^ 4 * 11 ^ 2 * 223) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) :=
            Nat.mul_lt_mul_of_pos_left hB (by decide)
        _ = 9 * 5 ^ 4 * 11 ^ 2 * 223 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by ring
  rcases h_all_e1 with ⟨he1_1, he2_1, he3_1, he4_1⟩
  have h11_n : 11 ∣ n := by
    dsimp only [n]; rw [hc_eq2]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 11 ∣ 11 ^ 2) _) _) _) _) _) _
  have h11_sig : 11 ∣ s := by
    dsimp only [s]; rw [hb_eq4]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 11 ∣ sigmaPE 5 4) 13) _) _) _) _) _) _
  have hDel22 : s = 2 * n + 22 := by
    rcases h2_or_22 with h2 | h22
    · rcases h11_n with ⟨u, hu⟩
      rcases h11_sig with ⟨v, hv⟩
      omega
    · exact h22
  have hp_mod3_1 : ∀ p, p.Prime → 227 ≤ p → ¬ 3 ∣ sigmaPE p 1 → (sigmaPE p 1) % 3 = 2 := by
    intro p hp hp_ge hnd
    have h3_ndvd_p : ¬ 3 ∣ p := by
      intro h3p
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p
      omega
    have hp_m3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := fun h => h3_ndvd_p (Nat.dvd_of_mod_eq_zero h)
      omega
    have hsig1 : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
    rw [hsig1] at hnd ⊢
    rcases hp_m3 with h1 | h2
    · omega
    · exfalso; exact hnd (Nat.dvd_of_mod_eq_zero (by omega))
  have hm1 := hp_mod3_1 p1 hp1_p hp1_ge (by rwa [he1_1] at h3_ndvd_p1)
  have hm2 := hp_mod3_1 p2 hp2_p (by omega) (by rwa [he2_1] at h3_ndvd_p2)
  have hm3 := hp_mod3_1 p3 hp3_p (by omega) (by rwa [he3_1] at h3_ndvd_p3)
  have hm4 := hp_mod3_1 p4 hp4_p (by omega) (by rwa [he4_1] at h3_ndvd_p4)
  have hsig_m3 : s % 3 = 2 := by
    dsimp only [s]; rw [hb_eq4, hc_eq2, hd_eq1, he1_1, he2_1, he3_1, he4_1]
    have hpref : (13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 223 1) % 3 = 2 := by decide
    have hstep : (13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 223 1 *
        sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 1) % 3 =
        ((((((13 * sigmaPE 5 4 * sigmaPE 11 2 * sigmaPE 223 1) % 3) * (sigmaPE p1 1 % 3)) % 3 *
          (sigmaPE p2 1 % 3)) % 3 * (sigmaPE p3 1 % 3)) % 3 * (sigmaPE p4 1 % 3)) % 3 := by
      simp [Nat.mul_mod]
    rw [hstep, hpref, hm1, hm2, hm3, hm4]
  rcases h3_n with ⟨u, hu⟩
  omega

lemma box_main :
    Closes [(3, 2, true), (5, 3, false), (11, 2, false), (223, 1, false)] 225 4 (10 ^ 21) := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', b⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p11', c⟩, xs3, h11, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p223', d⟩, xs4, h223, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, hb_lo, _⟩
  rcases h11 with ⟨_, rfl, hc_lo, _⟩
  rcases h223 with ⟨_, rfl, hd_lo, _⟩
  change 3 ≤ b at hb_lo
  change 2 ≤ c at hc_lo
  change 1 ≤ d at hd_lo
  have he3 : e3 = 2 := (he3_eq rfl).symm
  subst he3
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3'⟩, _ | ⟨⟨p4, e4⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hp1_225, _, hp1_p, hp1_odd, he1_pos,
    hp12, _, hp2_p, hp2_odd, he2_pos,
    hp23, _, hp3_p, hp3_odd, he3_pos,
    hp34, _, hp4_p, hp4_odd, he4_pos, _⟩
  have hp1_ge : 227 ≤ p1 := prime_ge227 hp1_p hp1_225
  have hp2_ge : 229 ≤ p2 := by omega
  have hp3_ge : 233 ≤ p3 := prime_ge233 hp3_p (by omega)
  have hp4_ge : 239 ≤ p4 := prime_ge239 hp4_p (by omega)
  have hn_eq : n = 9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ x ∈ n.divisors, x =
      13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' * sigmaPE p4 e4 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 2 = 13 := by decide
    rw [hc]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos (by decide : 0 < 5) b
    have h2 := pow_pos (by decide : 0 < 11) c
    have h3 := pow_pos (by decide : 0 < 223) d
    have h4 := pow_pos hp1_p.pos e1
    have h5 := pow_pos hp2_p.pos e2
    have h6 := pow_pos hp3_p.pos e3'
    have h7 := pow_pos hp4_p.pos e4
    positivity
  have hAb_div : 2 * n < ∑ x ∈ n.divisors, x := by
    have hsplit : ∑ x ∈ n.divisors, x = (∑ x ∈ n.properDivisors, x) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ x ∈ n.properDivisors, x := hweird.1
    omega
  -- Express m0 = BASE * 5^(b-3) * 11^(c-2) * 223^(d-1)
  have hb_pow : 5 ^ b = 125 * 5 ^ (b - 3) := by
    have : b = (b - 3) + 3 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hc_pow : 11 ^ c = 121 * 11 ^ (c - 2) := by
    have : c = (c - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hd_pow : 223 ^ d = 223 * 223 ^ (d - 1) := by
    cases d with | zero => omega | succ k => simp [pow_succ']
  set m0 := 9 * 5 ^ b * 11 ^ c * 223 ^ d
  set K_tail := 5 ^ (b - 3) * 11 ^ (c - 2) * 223 ^ (d - 1)
  have hK_pos : 0 < K_tail := by dsimp only [K_tail]; positivity
  have hm0_eq : m0 = BASE * 5 ^ (b - 3) * 11 ^ (c - 2) * 223 ^ (d - 1) := by
    dsimp only [m0, BASE]; rw [hb_pow, hc_pow, hd_pow]; ring
  have hm0_K : m0 = BASE * K_tail := by rw [hm0_eq]; dsimp only [K_tail]; ring
  have hm0_ge_BASE : BASE ≤ m0 := by rw [hm0_K]; exact Nat.le_mul_of_pos_right BASE hK_pos
  have hp1_pow : p1 ≤ p1 ^ e1 := by simpa using Nat.pow_le_pow_right hp1_p.pos he1_pos
  have hp2_pow : p2 ≤ p2 ^ e2 := by simpa using Nat.pow_le_pow_right hp2_p.pos he2_pos
  have hp3_pow : p3 ≤ p3 ^ e3' := by simpa using Nat.pow_le_pow_right hp3_p.pos he3_pos
  have hp4_pow : p4 ≤ p4 ^ e4 := by simpa using Nat.pow_le_pow_right hp4_p.pos he4_pos
  -- Elementary product upper bounds on p1, p2, p3, p4 from n < 10^21
  have hp1_lt : p1 < 2396 := by
    by_contra hge
    have h1 : BASE * 2396 ^ 4 ≤ n := by
      rw [hn_eq]
      have hprod : 2396 ^ 4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by
        have a1 : 2396 ≤ p1 ^ e1 := le_trans (by omega) hp1_pow
        have a2 : 2396 ≤ p2 ^ e2 := le_trans (by omega) hp2_pow
        have a3 : 2396 ≤ p3 ^ e3' := le_trans (by omega) hp3_pow
        have a4 : 2396 ≤ p4 ^ e4 := le_trans (by omega) hp4_pow
        calc 2396 ^ 4 = 2396 * 2396 * 2396 * 2396 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3) a4
      have h0 : BASE * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) ≤
          m0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) := Nat.mul_le_mul_right _ hm0_ge_BASE
      have hEq : m0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) =
          9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by dsimp only [m0]; ring
      rw [← hEq]; exact le_trans (Nat.mul_le_mul_left BASE hprod) h0
    have h2 : LIMIT ≤ BASE * 2396 ^ 4 := by norm_num [LIMIT, BASE]
    have : n < LIMIT := hn_lt
    omega
  have hp2_lt : p2 < 5256 := by
    by_contra hge
    have h1 : BASE * 227 * 5256 ^ 3 ≤ n := by
      rw [hn_eq]
      have a1 : 227 ≤ p1 ^ e1 := le_trans hp1_ge hp1_pow
      have a2 : 5256 ≤ p2 ^ e2 := le_trans (by omega) hp2_pow
      have a3 : 5256 ≤ p3 ^ e3' := le_trans (by omega) hp3_pow
      have a4 : 5256 ≤ p4 ^ e4 := le_trans (by omega) hp4_pow
      have hprod : 227 * 5256 ^ 3 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by
        calc 227 * 5256 ^ 3 = 227 * 5256 * 5256 * 5256 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3) a4
      have hEq : m0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) =
          9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by dsimp only [m0]; ring
      rw [← hEq, mul_assoc]
      exact Nat.mul_le_mul hm0_ge_BASE hprod
    have h2 : LIMIT ≤ BASE * 227 * 5256 ^ 3 := by norm_num [LIMIT, BASE]
    have : n < LIMIT := hn_lt
    omega
  have hp3_lt : p3 < 25174 := by
    by_contra hge
    have h1 : BASE * 227 * 229 * 25174 ^ 2 ≤ n := by
      rw [hn_eq]
      have a1 : 227 ≤ p1 ^ e1 := le_trans hp1_ge hp1_pow
      have a2 : 229 ≤ p2 ^ e2 := le_trans hp2_ge hp2_pow
      have a3 : 25174 ≤ p3 ^ e3' := le_trans (by omega) hp3_pow
      have a4 : 25174 ≤ p4 ^ e4 := le_trans (by omega) hp4_pow
      have hprod : 227 * 229 * 25174 ^ 2 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by
        calc 227 * 229 * 25174 ^ 2 = 227 * 229 * 25174 * 25174 := by ring
          _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3) a4
      have hEq : m0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) =
          9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by dsimp only [m0]; ring
      rw [← hEq]
      calc BASE * 227 * 229 * 25174 ^ 2 = BASE * (227 * 229 * 25174 ^ 2) := by ring
        _ ≤ m0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) := Nat.mul_le_mul hm0_ge_BASE hprod
    have h2 : LIMIT ≤ BASE * 227 * 229 * 25174 ^ 2 := by norm_num [LIMIT, BASE]
    have : n < LIMIT := hn_lt
    omega
  have hp4_lt : p4 < 2719819 := by
    by_contra hge
    have h1 : BASE * 227 * 229 * 233 * 2719819 ≤ n := by
      rw [hn_eq]
      have a1 : 227 ≤ p1 ^ e1 := le_trans hp1_ge hp1_pow
      have a2 : 229 ≤ p2 ^ e2 := le_trans hp2_ge hp2_pow
      have a3 : 233 ≤ p3 ^ e3' := le_trans hp3_ge hp3_pow
      have a4 : 2719819 ≤ p4 ^ e4 := le_trans (by omega) hp4_pow
      have hprod : 227 * 229 * 233 * 2719819 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3) a4
      have hEq : m0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) =
          9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4 := by dsimp only [m0]; ring
      rw [← hEq]
      calc BASE * 227 * 229 * 233 * 2719819 = BASE * (227 * 229 * 233 * 2719819) := by ring
        _ ≤ m0 * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) := Nat.mul_le_mul hm0_ge_BASE hprod
    have h2 : LIMIT ≤ BASE * 227 * 229 * 233 * 2719819 := by norm_num [LIMIT, BASE]
    have : n < LIMIT := hn_lt
    omega
  -- Lift Covers BASE UBASE through 5^(b-3), 11^(c-2), 223^(d-1), p1^e1, p2^e2, p3^e3', p4^e4
  obtain ⟨hc_base, hsmall_cov⟩ := baseB_spec
  have hsub5 := subQ_spec ok_sub5
  have hsub11 := subQ_spec ok_sub11
  have hsub223 := subQ_spec ok_sub223
  have hc1 := covers_mul_pow_with_block (by decide : 0 < BASE) (by decide : 2 ≤ 5)
    hc_base hsub5.1 hsub5.2 (by decide) (b - 3)
  have hB1_pos : 0 < BASE * 5 ^ (b - 3) := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have hc2 := covers_mul_pow_with_block hB1_pos (by decide : 2 ≤ 11) hc1
    (fun x hx => ⟨dvd_mul_of_dvd_left (hsub11.1 x hx).1 _, (hsub11.1 x hx).2⟩) hsub11.2
    (le_trans (by decide : 23 * 11 + 23 + 11 ≤ UBASE) (Nat.le_mul_of_pos_right UBASE (pow_pos (by decide) _))) (c - 2)
  have hB2_pos : 0 < BASE * 5 ^ (b - 3) * 11 ^ (c - 2) := Nat.mul_pos hB1_pos (pow_pos (by decide) _)
  have hc3 := covers_mul_pow_with_block hB2_pos (by decide : 2 ≤ 223) hc2
    (fun x hx => ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hsub223.1 x hx).1 _) _, (hsub223.1 x hx).2⟩) hsub223.2
    (le_trans (by decide : 23 * 223 + 23 + 223 ≤ UBASE)
      (le_trans (Nat.le_mul_of_pos_right UBASE (pow_pos (by decide) _))
        (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)))) (d - 1)
  set U0 := UBASE * K_tail
  have hc_m0 : Covers m0 U0 := by
    have hU0 : U0 = UBASE * 5 ^ (b - 3) * 11 ^ (c - 2) * 223 ^ (d - 1) := by dsimp only [U0, K_tail]; ring
    rw [hm0_eq, hU0]; exact hc3
  have hm0_pos : 0 < m0 := by rw [hm0_K]; exact Nat.mul_pos (by decide) hK_pos
  have hU0_ge : UBASE ≤ U0 := Nat.le_mul_of_pos_right UBASE hK_pos
  have hndvd_m0 : ∀ p, p.Prime → 227 ≤ p → ¬ p ∣ m0 := by
    intro p hp hp_ge hdiv
    dsimp only [m0] at hdiv
    rcases hp.dvd_mul.mp hdiv with h1 | h223
    · rcases hp.dvd_mul.mp h1 with h2 | h11
      · rcases hp.dvd_mul.mp h2 with h9 | h5
        · have := Nat.le_of_dvd (by decide) h9; omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5); omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h11); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h223); omega
  set m1 := m0 * p1 ^ e1
  set U1 := U0 * p1 ^ e1
  have hc_m1 : Covers m1 U1 :=
    covers_mul_coprime_pow hm0_pos (by omega) (hndvd_m0 p1 hp1_p hp1_ge) hc_m0
      (by dsimp only [UBASE] at hU0_ge; omega) e1
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (pow_pos hp1_p.pos e1)
  have hU1_ge : UBASE * 227 ≤ U1 := Nat.mul_le_mul hU0_ge (le_trans hp1_ge hp1_pow)
  have hndvd_m1 : ∀ p, p.Prime → p1 < p → ¬ p ∣ m1 := by
    intro p hp hgt hdiv
    rcases hp.dvd_mul.mp hdiv with hA | hB
    · exact hndvd_m0 p hp (by omega) hA
    · have := (Nat.prime_dvd_prime_iff_eq hp hp1_p).mp (hp.dvd_of_dvd_pow hB); omega
  set m2 := m1 * p2 ^ e2
  set U2 := U1 * p2 ^ e2
  have hc_m2 : Covers m2 U2 :=
    covers_mul_coprime_pow hm1_pos (by omega) (hndvd_m1 p2 hp2_p (by omega)) hc_m1
      (by dsimp only [UBASE] at hU1_ge; omega) e2
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos hp2_p.pos e2)
  have hU2_ge : UBASE * 227 * 229 ≤ U2 := Nat.mul_le_mul hU1_ge (le_trans hp2_ge hp2_pow)
  have hndvd_m2 : ∀ p, p.Prime → p2 < p → ¬ p ∣ m2 := by
    intro p hp hgt hdiv
    rcases hp.dvd_mul.mp hdiv with hA | hB
    · exact hndvd_m1 p hp (by omega) hA
    · have := (Nat.prime_dvd_prime_iff_eq hp hp2_p).mp (hp.dvd_of_dvd_pow hB); omega
  set m3 := m2 * p3 ^ e3'
  set U3 := U2 * p3 ^ e3'
  have hc_m3 : Covers m3 U3 :=
    covers_mul_coprime_pow hm2_pos (by clear * - hp3_ge; omega) (hndvd_m2 p3 hp3_p (by clear * - hp23; omega)) hc_m2
      (by clear * - hp3_lt hU2_ge; dsimp only [UBASE] at hU2_ge; omega) e3'
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp3_p.pos e3')
  have hU3_ge : UBASE * 227 * 229 * 233 ≤ U3 := Nat.mul_le_mul hU2_ge (le_trans hp3_ge hp3_pow)
  have hndvd_m3 : ¬ p4 ∣ m3 := by
    intro hdiv
    rcases hp4_p.dvd_mul.mp hdiv with hA | hB
    · exact hndvd_m2 p4 hp4_p (by clear * - hp23 hp34; omega) hA
    · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hB); clear * - this hp34; omega
  have hn_m3 : n = m3 * p4 ^ e4 := hn_eq
  set Un := U3 * p4 ^ e4
  have hc_n : Covers n Un := by
    rw [hn_m3]
    exact covers_mul_coprime_pow hm3_pos (by clear * - hp4_ge; omega) hndvd_m3 hc_m3
      (by clear * - hp4_lt hU3_ge; dsimp only [UBASE] at hU3_ge; omega) e4
  have hUn_ratio : 99 * n ≤ 100 * Un := by
    have hconst : 99 * BASE ≤ 100 * UBASE := by norm_num [BASE, UBASE]
    calc 99 * n = (99 * BASE) * (K_tail * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) := by
          rw [hn_m3]; dsimp only [m3, m2, m1]; rw [hm0_K]; ring
      _ ≤ (100 * UBASE) * (K_tail * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) := Nat.mul_le_mul_right _ hconst
      _ = 100 * Un := by dsimp only [Un, U3, U2, U1, U0]; ring
  -- Bound Δ = sigma(n) - 2*n < 0.04 * n <= 0.99 * n <= Un
  set Δ := (∑ x ∈ n.divisors, x) - 2 * n
  have hsig_ub : 100 * (∑ x ∈ n.divisors, x) < 204 * n := by
    rw [hsig_eq, hn_eq]; exact sigma_lt_204_100 hp1_ge hp2_ge hp3_ge hp4_ge
  have hDel_le_Un : Δ ≤ Un := by
    have h1 : 100 * Δ < 4 * n := by clear * - hsig_ub; dsimp only [Δ]; omega
    clear * - h1 hUn_ratio; omega
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ x ∈ T, x = Δ := by
    by_cases hDel_big : 23 ≤ Δ
    · exact hc_n Δ hDel_big hDel_le_Un
    · by_cases hmem : Δ ∈ smallGood
      · obtain ⟨T, hT, hs⟩ := hsmall_cov Δ hmem
        have hB_sub : BASE.properDivisors ⊆ n.properDivisors := by
          intro x hx
          have hxm := Nat.mem_properDivisors.mp hx
          have hB_dvd : BASE ∣ n := by
            rw [hn_m3]; dsimp only [m3, m2, m1]; rw [hm0_K]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_left (dvd_mul_right BASE _) _) _) _) _
          have hB_le : BASE ≤ n := Nat.le_of_dvd hn_pos hB_dvd
          rw [Nat.mem_properDivisors]
          exact ⟨dvd_trans hxm.1 hB_dvd, lt_of_lt_of_le hxm.2 hB_le⟩
        exact ⟨T, Finset.Subset.trans hT hB_sub, hs⟩
      · exfalso
        have hcases : Δ = 2 ∨ Δ = 7 ∨ Δ = 22 := by
          have hpos : 0 < Δ := by dsimp only [Δ]; omega
          have hlt : Δ < 23 := by omega
          have hnot : ∀ k ∈ Finset.Ico 1 23, k ∉ smallGood → k = 2 ∨ k = 7 ∨ k = 22 := by decide +kernel
          exact hnot Δ (Finset.mem_Ico.mpr ⟨hpos, hlt⟩) hmem
        -- First rule out Δ = 7: at least one of d, e1, e2, e3', e4 is 1, so 2 | sigma(n), hence 2 | Δ
        have hnot7 : Δ ≠ 7 := by
          intro h7
          have h2_sig : 2 ∣ ∑ x ∈ n.divisors, x := by
            have h1_exists : d = 1 ∨ e1 = 1 := by
              by_contra hboth
              push Not at hboth
              have hd2 : 223 ≤ 223 ^ (d - 1) := by
                have h1 : 1 ≤ d - 1 := by clear * - hd_lo hboth; omega
                simpa using Nat.pow_le_pow_right (by decide : 0 < 223) h1
              have he12 : 227 * 227 ≤ p1 ^ e1 := by
                have h2 : 2 ≤ e1 := by clear * - he1_pos hboth; omega
                calc 227 * 227 = 227 ^ 2 := by ring
                  _ ≤ p1 ^ 2 := Nat.pow_le_pow_left hp1_ge 2
                  _ ≤ p1 ^ e1 := Nat.pow_le_pow_right hp1_p.pos h2
              have hle : BASE * 223 * (227 * 227) * 229 * 233 * 239 ≤ n := by
                rw [hn_m3]; dsimp only [m3, m2, m1]; rw [hm0_K]
                have hK211 : 223 ≤ K_tail := by
                  dsimp only [K_tail]
                  exact le_trans hd2 (Nat.le_mul_of_pos_left _ (by positivity))
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (Nat.mul_le_mul_left BASE hK211) he12) (le_trans hp2_ge hp2_pow))
                  (le_trans hp3_ge hp3_pow)) (le_trans hp4_ge hp4_pow)
              have hlim : LIMIT ≤ BASE * 223 * (227 * 227) * 229 * 233 * 239 := by norm_num [LIMIT, BASE]
              have : n < LIMIT := hn_lt
              clear * - hle hlim this; omega
            rw [hsig_eq]
            rcases h1_exists with hd1 | he1_1
            · rw [hd1]
              have h224 : 2 ∣ sigmaPE 223 1 := by decide
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h224 _) _) _) _) _
            · rw [he1_1]
              have h2p : 2 ∣ sigmaPE p1 1 := by
                rcases hp1_odd with ⟨t, ht⟩
                refine ⟨t + 1, ?_⟩
                simp [sigmaPE]; clear * - ht; omega
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right h2p _) _) _) _
          rcases h2_sig with ⟨w, hw⟩
          have hadd : Δ + 2 * n = 2 * w := by dsimp only [Δ]; omega
          omega
        -- Remaining cases: Δ = 2 ∨ Δ = 22: use m3 deficiency + standalone refute_delta_2_22!
        have h2_or_22_raw : 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
              sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' * sigmaPE p4 e4 =
              2 * (9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) + 2 ∨
            13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
              sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' * sigmaPE p4 e4 =
              2 * (9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3' * p4 ^ e4) + 22 := by
          rw [← hsig_eq, ← hn_eq]
          have h222 : Δ = 2 ∨ Δ = 22 := by rcases hcases with h | h | h <;> [exact Or.inl h; exact absurd h hnot7; exact Or.inr h]
          rcases h222 with h2 | h22
          · left; clear * - h2 hAb_div; dsimp only [Δ] at h2; omega
          · right; clear * - h22 hAb_div; dsimp only [Δ] at h22; omega
        have hm3_prop : m3 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors, hn_m3]
          refine ⟨dvd_mul_right m3 _, ?_⟩
          have hp4_2 : 2 ≤ p4 ^ e4 := le_trans (by decide : 2 ≤ 239) (le_trans hp4_ge hp4_pow)
          calc m3 = m3 * 1 := (mul_one m3).symm
            _ < m3 * p4 ^ e4 := Nat.mul_lt_mul_of_pos_left (by clear * - hp4_2; omega) hm3_pos
        have hm3_def : m3.Deficient := hPrim m3 hm3_prop
        have hm3_sig : ∑ x ∈ m3.divisors, x =
            13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
              sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' := by
          have hm3_list : m3 = ([(3,2),(5,b),(11,c),(223,d),(p1,e1),(p2,e2),(p3,e3')].map fun (p, e) => p ^ e).prod := by
            dsimp only [m3, m2, m1, m0]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
          rw [hm3_list]
          have hpr3 : ∀ x ∈ [(3,2),(5,b),(11,c),(223,d),(p1,e1),(p2,e2),(p3,e3')], x.1.Prime := by
            intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · dsimp only; norm_num
            · dsimp only; norm_num
            · dsimp only; norm_num
            · dsimp only; norm_num
            · exact hp1_p
            · exact hp2_p
            · exact hp3_p
          have hpw3 : [(3,2),(5,b),(11,c),(223,d),(p1,e1),(p2,e2),(p3,e3')].Pairwise (fun x y => x.1 < y.1) := by
            simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq, List.Pairwise.nil, and_true, false_implies, forall_const]
            exact ⟨⟨by decide, by decide, by decide, by clear * - hp1_ge; omega, by clear * - hp2_ge; omega, by clear * - hp3_ge; omega⟩,
              ⟨by decide, by decide, by clear * - hp1_ge; omega, by clear * - hp2_ge; omega, by clear * - hp3_ge; omega⟩,
              ⟨by decide, by clear * - hp1_ge; omega, by clear * - hp2_ge; omega, by clear * - hp3_ge; omega⟩,
              ⟨by clear * - hp1_ge; omega, by clear * - hp2_ge; omega, by clear * - hp3_ge; omega⟩,
              ⟨by clear * - hp12; omega, by clear * - hp12 hp23; omega⟩, by clear * - hp23; omega⟩
          rw [sum_divisors_eq_prod_sigmaPE _ hpr3 hpw3]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
          have hc : sigmaPE 3 2 = 13 := by decide
          rw [hc]; ring
        have hm3_sig_lt : 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
            sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' <
            2 * (9 * 5 ^ b * 11 ^ c * 223 ^ d * p1 ^ e1 * p2 ^ e2 * p3 ^ e3') := by
          have hsplit : ∑ x ∈ m3.divisors, x = (∑ x ∈ m3.properDivisors, x) + m3 := by
            rw [← Nat.insert_self_properDivisors hm3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
          have hdef : ∑ x ∈ m3.properDivisors, x < m3 := hm3_def
          rw [hm3_sig] at hsplit
          have hlt2 : 13 * sigmaPE 5 b * sigmaPE 11 c * sigmaPE 223 d *
              sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3' < 2 * m3 := by
            clear * - hsplit hdef; omega
          exact hlt2
        exact refute_delta_2_22 hb_lo hc_lo hd_lo hp1_p hp2_p hp3_p hp4_p hp1_ge hp2_ge hp3_ge hp4_ge
          hp12 hp23 hp34 he1_pos he2_pos he3_pos he4_pos (by rw [← hn_eq]; exact hn_lt) hm3_sig_lt h2_or_22_raw
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470B223

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 :=
  Erdos470B223.box_main
